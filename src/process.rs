use anyhow::{bail, Context, Result};
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

/// Non-temporary host-derived variables that may be retained for `cargo metadata` / `cargo hax`.
/// Every variable in this list is ALSO bound verbatim into `ExtractCacheKeyInput.retained_cargo_env`
/// via `canonical_retained_cargo_env` so no observable host configuration change can ever hit a
/// stale extraction cache entry. `HOME`, `XDG_DATA_HOME`, `XDG_CACHE_HOME`, `CARGO_HOME`, and
/// `TMPDIR` are NEVER inherited from the host — they always point to isolated per-run temp dirs.
const RETAINED_CARGO_ENV_KEYS: &[&str] = &["PATH", "RUSTUP_HOME", "RUSTUP_TOOLCHAIN"];

/// Maximum bytes buffered per subprocess output stream (stdout or stderr).
/// Bytes beyond this cap are drained and discarded so a runaway child cannot OOM the verifier
/// or block indefinitely on a full OS pipe buffer.
pub const MAX_STREAM_CAPTURE_BYTES: usize = 64 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct CommandOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub timed_out: bool,
}

impl CommandOutput {
    pub fn combined(&self) -> String {
        match (self.stdout.trim(), self.stderr.trim()) {
            ("", "") => String::new(),
            (out, "") => out.to_string(),
            ("", err) => err.to_string(),
            (out, err) => format!("{out}\n{err}"),
        }
    }
}

pub fn run_with_timeout(
    program: &Path,
    args: &[String],
    cwd: Option<&Path>,
    env: &BTreeMap<String, String>,
    timeout_secs: u64,
) -> Result<CommandOutput> {
    let (out, _) = run_command_impl(
        program,
        args,
        cwd,
        env,
        false,
        Duration::from_secs(timeout_secs),
        None,
    )?;
    Ok(out)
}

/// Execute a subprocess with timeout while also recording the elapsed millisecond offset when
/// `marker` first appears on stdout or stderr (used to separate `comparator` vs `nanoda` time).
pub fn run_with_timeout_and_marker(
    program: &Path,
    args: &[String],
    cwd: Option<&Path>,
    env: &BTreeMap<String, String>,
    timeout_secs: u64,
    marker: &str,
) -> Result<(CommandOutput, Option<u64>)> {
    run_command_impl(
        program,
        args,
        cwd,
        env,
        false,
        Duration::from_secs(timeout_secs),
        Some(marker),
    )
}

/// Execute a subprocess after `env_clear()`, injecting ONLY the explicit `env` map.
/// Prevents arbitrary host environment variables (such as user flags, `BONUS`, `HOME`,
/// `XDG_*`, or uncontrolled `RUSTFLAGS`/`CARGO_*` overrides) from leaking into deterministic
/// metadata/extraction steps.
pub fn run_with_clean_env_timeout(
    program: &Path,
    args: &[String],
    cwd: Option<&Path>,
    env: &BTreeMap<String, String>,
    timeout_secs: u64,
) -> Result<CommandOutput> {
    let (out, _) = run_command_impl(
        program,
        args,
        cwd,
        env,
        true,
        Duration::from_secs(timeout_secs),
        None,
    )?;
    Ok(out)
}

/// Return the canonical map of all non-temporary host-derived variables retained for isolated
/// `cargo metadata` / `cargo hax` subprocesses. Used BOTH to build the subprocess env AND as an
/// explicit field of `ExtractCacheKeyInput` so every observable retained value is key-bound.
pub fn canonical_retained_cargo_env(
    base_env: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut retained = BTreeMap::new();
    for &key in RETAINED_CARGO_ENV_KEYS {
        if let Some(val) = base_env.get(key) {
            if !val.is_empty() {
                retained.insert(key.to_string(), val.clone());
            }
        }
    }
    if !retained.contains_key("RUSTUP_HOME") {
        if let Some(home) = base_env.get("HOME") {
            let candidate = Path::new(home).join(".rustup");
            if candidate.is_dir() {
                retained.insert(
                    "RUSTUP_HOME".to_string(),
                    candidate.to_string_lossy().into_owned(),
                );
            }
        }
    }
    if let Some(hax_tools) = resolve_hax_tools_dir(base_env) {
        retained.insert(
            "HAX_TOOLS_DIR".to_string(),
            hax_tools.to_string_lossy().into_owned(),
        );
    }
    retained
}

fn resolve_hax_tools_dir(base_env: &BTreeMap<String, String>) -> Option<PathBuf> {
    if let Some(val) = base_env.get("HAX_TOOLS_DIR") {
        let p = PathBuf::from(val);
        if p.is_dir() {
            return Some(p);
        }
    }
    let xdg_cache = base_env.get("XDG_CACHE_HOME")?;
    let candidate = Path::new(xdg_cache).join("hax").join("tools");
    candidate.is_dir().then_some(candidate)
}

/// Build a deterministic, minimal whitelist environment for `cargo metadata` and `cargo hax`
/// subprocesses executed under `env_clear()`.
/// - `HOME`, `XDG_DATA_HOME`, `XDG_CACHE_HOME`, `CARGO_HOME`, `TMPDIR` ALWAYS point to fresh
///   isolated subdirs inside `temp_root` (completely decoupled from host user dirs).
/// - If a `hax/tools` directory is configured, a regular filesystem symlink is created at
///   `<temp_root>/_iso_xdg_cache/hax/tools` (not an OS read-only mount) so `cargo-hax` locates
///   `charon`/`aeneas` without exposing arbitrary host cache directories.
/// - Every remaining non-temp variable (`PATH`, `RUSTUP_HOME`, `RUSTUP_TOOLCHAIN`) comes strictly
///   from `canonical_retained_cargo_env(base_env)` and is bound into `ExtractCacheKeyInput`.
/// - The canonical parent directory of `temp_root` (`isolated_temp_parent`) is also bound into
///   `ExtractCacheKeyInput` so changing host `TMPDIR` never reuses stale cache entries.
pub fn build_isolated_cargo_env(
    base_env: &BTreeMap<String, String>,
    temp_root: &Path,
    target_dir: &Path,
    validated_cfgs: &[String],
) -> Result<BTreeMap<String, String>> {
    let iso_home = temp_root.join("_iso_home");
    let iso_xdg_data = temp_root.join("_iso_xdg_data");
    let iso_xdg_cache = temp_root.join("_iso_xdg_cache");
    let iso_cargo_home = temp_root.join("_iso_cargo_home");
    let iso_tmp = temp_root.join("_iso_tmp");
    for dir in [
        &iso_home,
        &iso_xdg_data,
        &iso_xdg_cache,
        &iso_cargo_home,
        &iso_tmp,
    ] {
        fs::create_dir_all(dir)
            .with_context(|| format!("failed to create isolated env dir {}", dir.display()))?;
    }

    let retained = canonical_retained_cargo_env(base_env);
    if let Some(hax_tools_str) = retained.get("HAX_TOOLS_DIR") {
        link_isolated_hax_tools(&iso_xdg_cache, Path::new(hax_tools_str))?;
    }

    let mut env = BTreeMap::new();
    for &key in RETAINED_CARGO_ENV_KEYS {
        if let Some(val) = retained.get(key) {
            env.insert(key.to_string(), val.clone());
        }
    }
    env.insert("HOME".to_string(), iso_home.to_string_lossy().into_owned());
    env.insert(
        "XDG_DATA_HOME".to_string(),
        iso_xdg_data.to_string_lossy().into_owned(),
    );
    env.insert(
        "XDG_CACHE_HOME".to_string(),
        iso_xdg_cache.to_string_lossy().into_owned(),
    );
    env.insert(
        "CARGO_HOME".to_string(),
        iso_cargo_home.to_string_lossy().into_owned(),
    );
    env.insert("TMPDIR".to_string(), iso_tmp.to_string_lossy().into_owned());
    env.insert(
        "CARGO_TARGET_DIR".to_string(),
        target_dir.to_string_lossy().into_owned(),
    );
    env.insert("CARGO_NET_OFFLINE".to_string(), "true".to_string());
    env.insert("CARGO_BUILD_JOBS".to_string(), "2".to_string());
    env.insert("CARGO_TERM_COLOR".to_string(), "never".to_string());
    env.insert("LC_ALL".to_string(), "C.UTF-8".to_string());
    env.insert("LANG".to_string(), "C.UTF-8".to_string());
    if !validated_cfgs.is_empty() {
        let mut encoded_parts = Vec::with_capacity(validated_cfgs.len() * 2);
        for flag in validated_cfgs {
            encoded_parts.push("--cfg".to_string());
            encoded_parts.push(flag.clone());
        }
        env.insert(
            "CARGO_ENCODED_RUSTFLAGS".to_string(),
            encoded_parts.join("\x1f"),
        );
    }
    Ok(env)
}

fn link_isolated_hax_tools(iso_xdg_cache: &Path, hax_tools_src: &Path) -> Result<()> {
    #[cfg(unix)]
    {
        let hax_dir = iso_xdg_cache.join("hax");
        fs::create_dir_all(&hax_dir)
            .with_context(|| format!("failed to create {}", hax_dir.display()))?;
        let link_path = hax_dir.join("tools");
        if let Ok(meta) = fs::symlink_metadata(&link_path) {
            if meta.file_type().is_symlink() {
                if fs::read_link(&link_path).ok().as_deref() == Some(hax_tools_src) {
                    return Ok(());
                }
                fs::remove_file(&link_path)?;
            } else {
                bail!(
                    "unexpected non-symlink at isolated hax tools path {}",
                    link_path.display()
                );
            }
        }
        std::os::unix::fs::symlink(hax_tools_src, &link_path).with_context(|| {
            format!(
                "failed to symlink isolated hax tools {} -> {}",
                link_path.display(),
                hax_tools_src.display()
            )
        })?;
    }
    #[cfg(not(unix))]
    let _ = (iso_xdg_cache, hax_tools_src);
    Ok(())
}

const MARKER_UNSET: u64 = u64::MAX;

fn run_command_impl(
    program: &Path,
    args: &[String],
    cwd: Option<&Path>,
    env: &BTreeMap<String, String>,
    clear_env: bool,
    timeout: Duration,
    marker: Option<&str>,
) -> Result<(CommandOutput, Option<u64>)> {
    let mut cmd = Command::new(program);
    if clear_env {
        cmd.env_clear();
    }
    cmd.args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    for (k, v) in env {
        cmd.env(k, v);
    }
    configure_process_group(&mut cmd);

    let started = Instant::now();
    let mut child = cmd
        .spawn()
        .with_context(|| format!("failed to spawn `{}`", program.display()))?;

    let marker_hit_ms = Arc::new(AtomicU64::new(MARKER_UNSET));
    let marker_owned = marker.map(str::to_string);
    let stdout_handle = spawn_reader_with_marker(
        child.stdout.take(),
        marker_owned.clone(),
        started,
        Arc::clone(&marker_hit_ms),
    );
    let stderr_handle = spawn_reader_with_marker(
        child.stderr.take(),
        marker_owned,
        started,
        Arc::clone(&marker_hit_ms),
    );

    let (exit_code, timed_out) = wait_with_deadline(&mut child, timeout)?;
    let stdout = join_reader(stdout_handle);
    let stderr = join_reader(stderr_handle);
    let hit = marker_hit_ms.load(Ordering::Relaxed);
    let marker_offset_ms = (hit != MARKER_UNSET).then_some(hit);

    Ok((
        CommandOutput {
            exit_code,
            stdout,
            stderr,
            timed_out,
        },
        marker_offset_ms,
    ))
}

fn spawn_reader_with_marker<R: Read + Send + 'static>(
    pipe: Option<R>,
    marker: Option<String>,
    started: Instant,
    hit_ms: Arc<AtomicU64>,
) -> thread::JoinHandle<String> {
    thread::spawn(move || match pipe {
        Some(reader) => read_bounded_with_marker(
            reader,
            MAX_STREAM_CAPTURE_BYTES,
            marker.as_deref(),
            started,
            &hit_ms,
        ),
        None => String::new(),
    })
}

fn read_bounded_with_marker<R: Read>(
    mut reader: R,
    max_bytes: usize,
    marker: Option<&str>,
    started: Instant,
    hit_ms: &AtomicU64,
) -> String {
    let Some(needle) = marker else {
        return read_bounded_to_string(reader, max_bytes);
    };
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut dropped: u64 = 0;
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => record_chunk_and_marker(
                &chunk[..n],
                max_bytes,
                needle,
                started,
                hit_ms,
                &mut buf,
                &mut dropped,
            ),
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    format_captured_bytes(&buf, max_bytes, dropped)
}

fn record_chunk_and_marker(
    slice: &[u8],
    max_bytes: usize,
    needle: &str,
    started: Instant,
    hit_ms: &AtomicU64,
    buf: &mut Vec<u8>,
    dropped: &mut u64,
) {
    let remaining = max_bytes.saturating_sub(buf.len());
    let take = slice.len().min(remaining);
    buf.extend_from_slice(&slice[..take]);
    *dropped = dropped.saturating_add((slice.len() - take) as u64);
    if hit_ms.load(Ordering::Relaxed) == MARKER_UNSET
        && String::from_utf8_lossy(buf).contains(needle)
    {
        let ms = started.elapsed().as_millis() as u64;
        let _ = hit_ms.compare_exchange(MARKER_UNSET, ms, Ordering::Relaxed, Ordering::Relaxed);
    }
}

fn format_captured_bytes(buf: &[u8], max_bytes: usize, dropped_bytes: u64) -> String {
    let mut text = String::from_utf8_lossy(buf).into_owned();
    if dropped_bytes > 0 {
        if !text.is_empty() && !text.ends_with('\n') {
            text.push('\n');
        }
        text.push_str(&format!(
            "[output truncated: exceeded {max_bytes} byte capture limit; discarded {dropped_bytes} additional bytes]"
        ));
    }
    text
}

fn configure_process_group(cmd: &mut Command) {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    #[cfg(not(unix))]
    let _ = cmd;
}

fn kill_process_tree(child: &mut Child) {
    #[cfg(unix)]
    {
        let pgid = rustix::process::Pid::from_child(child);
        if !pgid.is_init() {
            let _ = rustix::process::kill_process_group(pgid, rustix::process::Signal::KILL);
        }
    }
    let _ = child.kill();
}

#[cfg(test)]
fn spawn_reader_with_limit<R: Read + Send + 'static>(
    pipe: Option<R>,
    max_bytes: usize,
) -> thread::JoinHandle<String> {
    thread::spawn(move || match pipe {
        Some(reader) => read_bounded_to_string(reader, max_bytes),
        None => String::new(),
    })
}

fn read_bounded_to_string<R: Read>(mut reader: R, max_bytes: usize) -> String {
    let mut buf = Vec::new();
    let _ = reader.by_ref().take(max_bytes as u64).read_to_end(&mut buf);
    let dropped_bytes = drain_remaining(&mut reader);
    format_captured_bytes(&buf, max_bytes, dropped_bytes)
}

fn drain_remaining<R: Read>(reader: &mut R) -> u64 {
    let mut discard = [0u8; 8192];
    let mut dropped: u64 = 0;
    loop {
        match reader.read(&mut discard) {
            Ok(0) => break,
            Ok(n) => dropped = dropped.saturating_add(n as u64),
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    dropped
}

fn join_reader(handle: thread::JoinHandle<String>) -> String {
    handle.join().unwrap_or_default()
}

fn wait_with_deadline(child: &mut Child, timeout: Duration) -> Result<(i32, bool)> {
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().context("failed to poll child process")? {
            return Ok((status.code().unwrap_or(-1), false));
        }
        if start.elapsed() >= timeout {
            kill_process_tree(child);
            let _ = child.wait();
            return Ok((-1, true));
        }
        thread::sleep(Duration::from_millis(25));
    }
}

pub fn tail_chars(text: &str, max_bytes: usize) -> String {
    if text.len() <= max_bytes {
        return text.to_string();
    }
    let mut start = text.len() - max_bytes;
    while start < text.len() && !text.is_char_boundary(start) {
        start += 1;
    }
    text[start..].to_string()
}

pub fn require_exit_zero(output: &CommandOutput, label: &str) -> Result<()> {
    if output.timed_out {
        bail!("{label} timed out");
    }
    if output.exit_code != 0 {
        bail!("{label} exited with code {}", output.exit_code);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn bounded_reader_preserves_output_within_limit() {
        let exact = "a".repeat(64);
        let captured = read_bounded_to_string(Cursor::new(exact.as_bytes()), 64);
        assert_eq!(captured, exact);
        assert!(!captured.contains("[output truncated:"));
    }

    #[test]
    fn bounded_reader_caps_and_drains_oversized_stream() {
        let prefix = "hello\n";
        let overflow = "x".repeat(20_000);
        let payload = format!("{prefix}{overflow}");
        let limit = 16;

        let handle = spawn_reader_with_limit(Some(Cursor::new(payload.into_bytes())), limit);
        let captured = join_reader(handle);

        let expected_dropped = prefix.len() + overflow.len() - limit;
        assert!(captured.starts_with("hello\nxxxxxxxxxx"));
        assert!(
            captured.contains(&format!(
                "[output truncated: exceeded {limit} byte capture limit; discarded {expected_dropped} additional bytes]"
            )),
            "captured was: {captured}"
        );
        assert!(captured.len() < limit + 160);
    }

    #[cfg(unix)]
    #[test]
    fn timeout_kills_entire_process_group_including_grandchildren() {
        let dir = tempfile::tempdir().unwrap();
        let pid_file = dir.path().join("grandchild.pid");
        let script = format!(
            "sleep 60 & echo $! > \"{}.tmp\" && mv \"{}.tmp\" \"{}\" && wait",
            pid_file.display(),
            pid_file.display(),
            pid_file.display()
        );
        let args = vec!["-c".to_string(), script];
        let env = BTreeMap::new();

        let started = Instant::now();
        let (out, _) = run_command_impl(
            Path::new("/bin/sh"),
            &args,
            None,
            &env,
            false,
            Duration::from_millis(400),
            None,
        )
        .unwrap();
        let elapsed = started.elapsed();

        assert!(out.timed_out, "expected command to time out");
        assert_eq!(out.exit_code, -1);
        assert!(
            elapsed < Duration::from_secs(5),
            "timed-out process tree hung readers for {elapsed:?}"
        );

        let raw_pid: i32 = fs::read_to_string(&pid_file)
            .expect("grandchild pid file should have been written before timeout")
            .trim()
            .parse()
            .expect("valid grandchild pid");
        let grandchild_pid = rustix::process::Pid::from_raw(raw_pid).expect("non-zero pid");

        let deadline = Instant::now() + Duration::from_secs(2);
        while Instant::now() < deadline {
            if matches!(
                rustix::process::test_kill_process(grandchild_pid),
                Err(rustix::io::Errno::SRCH)
            ) {
                return;
            }
            thread::sleep(Duration::from_millis(20));
        }
        panic!("grandchild process {raw_pid} survived process-group timeout cleanup");
    }

    #[test]
    fn tail_chars_handles_short_ascii_and_multibyte_boundaries() {
        assert_eq!(tail_chars("hello", 10), "hello");
        assert_eq!(tail_chars("hello", 5), "hello");
        assert_eq!(tail_chars("abcdef", 3), "def");
        // "a😀b" is 1 + 4 + 1 = 6 bytes; slicing last 3 bytes lands inside '😀' and advances to 'b'.
        assert_eq!(tail_chars("a😀b", 3), "b");
        assert_eq!(tail_chars("a😀b", 5), "😀b");
    }

    #[test]
    fn require_exit_zero_checks_timeout_and_exit_code() {
        let ok_out = CommandOutput {
            exit_code: 0,
            stdout: "ok".to_string(),
            stderr: String::new(),
            timed_out: false,
        };
        assert!(require_exit_zero(&ok_out, "step").is_ok());

        let timeout_out = CommandOutput {
            exit_code: -1,
            stdout: String::new(),
            stderr: String::new(),
            timed_out: true,
        };
        let err = require_exit_zero(&timeout_out, "step").unwrap_err();
        assert!(err.to_string().contains("timed out"));

        let fail_out = CommandOutput {
            exit_code: 7,
            stdout: String::new(),
            stderr: "boom".to_string(),
            timed_out: false,
        };
        let err = require_exit_zero(&fail_out, "step").unwrap_err();
        assert!(err.to_string().contains("exited with code 7"));
    }

    #[cfg(unix)]
    #[test]
    fn link_isolated_hax_tools_handles_create_idempotent_replace_and_non_symlink() {
        let dir = tempfile::tempdir().unwrap();
        let iso_cache = dir.path().join("iso_cache");
        let tools_a = dir.path().join("tools_a");
        let tools_b = dir.path().join("tools_b");
        fs::create_dir_all(&iso_cache).unwrap();
        fs::create_dir_all(&tools_a).unwrap();
        fs::create_dir_all(&tools_b).unwrap();

        link_isolated_hax_tools(&iso_cache, &tools_a).unwrap();
        let link_path = iso_cache.join("hax").join("tools");
        assert_eq!(fs::read_link(&link_path).unwrap(), tools_a);

        // Idempotent when already pointing to the same target.
        link_isolated_hax_tools(&iso_cache, &tools_a).unwrap();
        assert_eq!(fs::read_link(&link_path).unwrap(), tools_a);

        // Replaces symlink when pointing to a different target.
        link_isolated_hax_tools(&iso_cache, &tools_b).unwrap();
        assert_eq!(fs::read_link(&link_path).unwrap(), tools_b);

        // Fails closed when a non-symlink occupies the path.
        fs::remove_file(&link_path).unwrap();
        fs::create_dir_all(&link_path).unwrap();
        let err = link_isolated_hax_tools(&iso_cache, &tools_a).unwrap_err();
        assert!(err.to_string().contains("unexpected non-symlink"));
    }

    #[cfg(unix)]
    #[test]
    fn run_with_timeout_and_marker_records_first_marker_offset() {
        let env = BTreeMap::new();
        let args = vec![
            "-c".to_string(),
            "echo before; echo 'Running nanoda kernel'; echo after".to_string(),
        ];
        let (out, offset) = run_with_timeout_and_marker(
            Path::new("/bin/sh"),
            &args,
            None,
            &env,
            10,
            "Running nanoda kernel",
        )
        .unwrap();
        assert_eq!(out.exit_code, 0);
        assert!(offset.is_some());

        let (_, none_off) = run_with_timeout_and_marker(
            Path::new("/bin/sh"),
            &args,
            None,
            &env,
            10,
            "NEVER_MATCHES",
        )
        .unwrap();
        assert!(none_off.is_none());
    }
}
