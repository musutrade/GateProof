use super::*;

pub(super) fn strict_rel_slash(root: &Path, path: &Path) -> Result<String, WorkspacePrepError> {
    let rel = path.strip_prefix(root).map_err(|_| {
        let msg = format!("file {} escaped isolated workspace root", path.display());
        WorkspacePrepError::escape(path.display().to_string(), msg)
    })?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        parts.push(validate_rel_component(comp, path)?);
    }
    if parts.is_empty() {
        let msg = format!(
            "empty relative path in isolated workspace: {}",
            path.display()
        );
        return Err(WorkspacePrepError::resolution(
            Some(path.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(parts.join("/"))
}

fn validate_rel_component<'a>(
    comp: Component<'a>,
    path: &Path,
) -> Result<&'a str, WorkspacePrepError> {
    let Component::Normal(seg) = comp else {
        let msg = format!("unsafe path component in {}", path.display());
        return Err(WorkspacePrepError::escape(path.display().to_string(), msg));
    };
    let Some(s) = seg.to_str() else {
        let msg = format!(
            "non-UTF-8 path segment forbidden in isolated workspace: {}",
            path.display()
        );
        return Err(WorkspacePrepError::resolution(
            Some(path.display().to_string()),
            msg.clone(),
            msg,
        ));
    };
    if is_invalid_rel_segment(s) {
        let msg = format!("invalid path segment `{s}` in isolated workspace");
        return Err(WorkspacePrepError::resolution(
            Some(path.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(s)
}

fn is_invalid_rel_segment(s: &str) -> bool {
    s.is_empty() || s.contains(['/', '\\', '\0'])
}

pub(super) fn copy_crate_dir_safe(
    crate_root: &Path,
    src: &Path,
    dst: &Path,
    ws_root: &Path,
    extra_files: Option<&BTreeSet<PathBuf>>,
) -> Result<(), WorkspacePrepError> {
    fs::create_dir_all(dst).map_err(|e| {
        let msg = format!("failed to create directory {}: {e}", dst.display());
        WorkspacePrepError::resolution(Some(dst.display().to_string()), msg.clone(), msg)
    })?;
    let entries = fs::read_dir(src).map_err(|e| {
        let msg = format!("failed to read directory {}: {e}", src.display());
        WorkspacePrepError::resolution(Some(src.display().to_string()), msg.clone(), msg)
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            let msg = format!("failed to read entry in {}: {e}", src.display());
            WorkspacePrepError::resolution(Some(src.display().to_string()), msg.clone(), msg)
        })?;
        copy_crate_dir_entry(crate_root, &entry, dst, ws_root, extra_files)?;
    }
    Ok(())
}

fn copy_crate_dir_entry(
    crate_root: &Path,
    entry: &fs::DirEntry,
    dst: &Path,
    ws_root: &Path,
    extra_files: Option<&BTreeSet<PathBuf>>,
) -> Result<(), WorkspacePrepError> {
    let name = entry.file_name();
    let name_str = name.to_string_lossy();
    let src_path = entry.path();
    let dst_path = dst.join(&name);
    let rel_in_crate = src_path.strip_prefix(crate_root).unwrap_or(&src_path);
    let ft = entry.file_type().map_err(|e| {
        let msg = format!("failed to stat {}: {e}", src_path.display());
        WorkspacePrepError::resolution(Some(src_path.display().to_string()), msg.clone(), msg)
    })?;
    if ft.is_symlink() {
        return copy_crate_symlink_safe(&src_path, &dst_path, rel_in_crate, ws_root, extra_files);
    }
    if ft.is_dir() {
        if !should_skip_dir(&name_str, &src_path) {
            copy_crate_dir_safe(crate_root, &src_path, &dst_path, ws_root, extra_files)?;
        }
        return Ok(());
    }
    if ft.is_file() {
        copy_regular_crate_file(&src_path, &dst_path, rel_in_crate, extra_files)?;
    }
    Ok(())
}

fn copy_regular_crate_file(
    src_path: &Path,
    dst_path: &Path,
    rel_in_crate: &Path,
    extra_files: Option<&BTreeSet<PathBuf>>,
) -> Result<(), WorkspacePrepError> {
    if should_skip_copied_file(rel_in_crate, src_path, extra_files) {
        return Ok(());
    }
    fs::copy(src_path, dst_path).map_err(|e| {
        let msg = format!("failed to copy {}: {e}", src_path.display());
        WorkspacePrepError::resolution(Some(src_path.display().to_string()), msg.clone(), msg)
    })?;
    Ok(())
}

pub(super) fn copy_crate_symlink_safe(
    src_path: &Path,
    dst_path: &Path,
    rel_in_crate: &Path,
    ws_root: &Path,
    extra_files: Option<&BTreeSet<PathBuf>>,
) -> Result<(), WorkspacePrepError> {
    let target = validate_symlink_stays_inside(src_path, ws_root, &src_path.display().to_string())?;
    if target.is_dir() {
        return Err(WorkspacePrepError::escape(
            src_path.display().to_string(),
            format!(
                "directory symlink `{}` inside workspace crate is disallowed",
                src_path.display()
            ),
        ));
    }
    if should_skip_copied_file(rel_in_crate, src_path, extra_files) {
        return Ok(());
    }
    fs::copy(&target, dst_path).map_err(|e| {
        let msg = format!("failed to copy symlink target {}: {e}", src_path.display());
        WorkspacePrepError::resolution(Some(src_path.display().to_string()), msg.clone(), msg)
    })?;
    Ok(())
}

/// Skip pure GateProbes proof/contract metadata files under `proofs/` (`*.lean`,
/// `formal-contract.toml`, `tool-lock.json`) from being copied into the isolated Rust
/// extraction workspace unless explicitly referenced by a Rust `#[path]` module.
/// This keeps the set of copied build inputs strictly equal to `rust_sources_closure_sha256`
/// while preserving Layer 1 extract cache reuse on Lean-only helper/spec edits and strict/critical
/// `rust_sources_closure_sha256` parity.
pub(super) fn should_skip_copied_file(
    rel_in_crate: &Path,
    orig_path: &Path,
    extra_files: Option<&BTreeSet<PathBuf>>,
) -> bool {
    if extra_files.is_some_and(|set| set.contains(orig_path)) {
        return false;
    }
    let under_proofs = matches!(
        rel_in_crate.components().next(),
        Some(Component::Normal(seg)) if seg == "proofs"
    );
    if !under_proofs {
        return false;
    }
    if rel_in_crate.extension().and_then(|e| e.to_str()) == Some("lean") {
        return true;
    }
    matches!(
        rel_in_crate.file_name().and_then(|n| n.to_str()),
        Some("formal-contract.toml" | "tool-lock.json")
    )
}

pub(super) fn should_skip_dir(name: &str, full_path: &Path) -> bool {
    if SKIP_DIRS.contains(&name) {
        return true;
    }
    if name == "reports"
        && full_path.parent().and_then(|p| p.file_name()) == Some(".harness-gate".as_ref())
    {
        return true;
    }
    name == "lean" && full_path.parent().and_then(|p| p.file_name()) == Some("proofs".as_ref())
}

pub(super) fn validate_path_within_workspace(
    base_dir: &Path,
    raw_rel: &str,
    ws_root: &Path,
    label: &str,
    must_exist: bool,
) -> Result<PathBuf, WorkspacePrepError> {
    let lexical = resolve_lexical_within_workspace(base_dir, raw_rel, ws_root, label)?;
    let exists = walk_path_components_inside(&lexical, raw_rel, ws_root, label, must_exist)?;
    if !exists || !must_exist {
        return Ok(lexical);
    }
    canonicalize_existing_within_workspace(&lexical, raw_rel, ws_root, label)
}

fn resolve_lexical_within_workspace(
    base_dir: &Path,
    raw_rel: &str,
    ws_root: &Path,
    label: &str,
) -> Result<PathBuf, WorkspacePrepError> {
    if raw_rel.is_empty() || raw_rel.contains('\0') {
        return Err(WorkspacePrepError::escape(
            raw_rel,
            format!("invalid empty/NUL path in `{label}`"),
        ));
    }
    let joined = if Path::new(raw_rel).is_absolute() {
        PathBuf::from(raw_rel)
    } else {
        base_dir.join(raw_rel)
    };
    let Some(lexical) = normalize_lexical(&joined) else {
        return Err(WorkspacePrepError::escape(
            raw_rel,
            format!("path `{raw_rel}` in `{label}` escapes filesystem root"),
        ));
    };
    if !lexical.starts_with(ws_root) {
        return Err(WorkspacePrepError::escape(
            raw_rel,
            format!(
                "path `{raw_rel}` in `{label}` escapes workspace root {} (zero out-of-workspace reads allowed)",
                ws_root.display()
            ),
        ));
    }
    Ok(lexical)
}

fn walk_path_components_inside(
    lexical: &Path,
    raw_rel: &str,
    ws_root: &Path,
    label: &str,
    must_exist: bool,
) -> Result<bool, WorkspacePrepError> {
    let rel = lexical.strip_prefix(ws_root).unwrap_or(Path::new(""));
    let mut cur = ws_root.to_path_buf();
    for comp in rel.components() {
        cur.push(comp);
        if !inspect_ws_path_component(&cur, lexical, raw_rel, ws_root, label, must_exist)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn inspect_ws_path_component(
    cur: &Path,
    lexical: &Path,
    raw_rel: &str,
    ws_root: &Path,
    label: &str,
    must_exist: bool,
) -> Result<bool, WorkspacePrepError> {
    match fs::symlink_metadata(cur) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if must_exist {
                return Err(WorkspacePrepError::missing_dep(
                    raw_rel,
                    format!(
                        "missing workspace dependency/path `{raw_rel}` in `{label}` (expected {})",
                        lexical.display()
                    ),
                ));
            }
            Ok(false)
        }
        Err(e) => {
            let msg = format!("failed to inspect {} in `{label}`: {e}", cur.display());
            Err(WorkspacePrepError::resolution(
                Some(cur.display().to_string()),
                msg.clone(),
                msg,
            ))
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                validate_symlink_stays_inside(cur, ws_root, label)?;
            }
            Ok(true)
        }
    }
}

fn canonicalize_existing_within_workspace(
    lexical: &Path,
    raw_rel: &str,
    ws_root: &Path,
    label: &str,
) -> Result<PathBuf, WorkspacePrepError> {
    let canon = fs::canonicalize(lexical).map_err(|e| {
        WorkspacePrepError::missing_dep(
            raw_rel,
            format!("failed to resolve `{raw_rel}` in `{label}`: {e}"),
        )
    })?;
    if !canon.starts_with(ws_root) {
        return Err(WorkspacePrepError::escape(
            raw_rel,
            format!(
                "resolved path `{}` in `{label}` escapes workspace root {}",
                canon.display(),
                ws_root.display()
            ),
        ));
    }
    Ok(canon)
}

pub(super) fn validate_existing_file_inside(
    path: &Path,
    ws_root: &Path,
    label: &str,
) -> Result<PathBuf, WorkspacePrepError> {
    let rel = path.strip_prefix(ws_root).map_err(|_| {
        WorkspacePrepError::escape(
            path.display().to_string(),
            format!(
                "path {} in `{label}` is outside workspace root",
                path.display()
            ),
        )
    })?;
    let rel_s = rel.to_string_lossy().replace('\\', "/");
    let canon = validate_path_within_workspace(ws_root, &rel_s, ws_root, label, true)?;
    if !canon.is_file() {
        return Err(WorkspacePrepError::missing_dep(
            rel_s,
            format!("expected regular file {} for `{label}`", canon.display()),
        ));
    }
    Ok(canon)
}

pub(super) fn validate_symlink_stays_inside(
    link_path: &Path,
    ws_root: &Path,
    label: &str,
) -> Result<PathBuf, WorkspacePrepError> {
    check_symlink_lexical_target(link_path, ws_root, label)?;
    let canon = fs::canonicalize(link_path).map_err(|e| {
        WorkspacePrepError::escape(
            link_path.display().to_string(),
            format!(
                "broken or cyclic symlink `{}` ({label}): {e}",
                link_path.display()
            ),
        )
    })?;
    if !canon.starts_with(ws_root) {
        return Err(WorkspacePrepError::escape(
            link_path.display().to_string(),
            format!(
                "symlink `{}` ({label}) resolves outside workspace root {}",
                link_path.display(),
                ws_root.display()
            ),
        ));
    }
    Ok(canon)
}

fn check_symlink_lexical_target(
    link_path: &Path,
    ws_root: &Path,
    label: &str,
) -> Result<(), WorkspacePrepError> {
    let raw_target = fs::read_link(link_path).map_err(|e| {
        WorkspacePrepError::escape(
            link_path.display().to_string(),
            format!(
                "failed to inspect symlink {} ({label}): {e}",
                link_path.display()
            ),
        )
    })?;
    let joined = if raw_target.is_absolute() {
        raw_target.clone()
    } else {
        link_path.parent().unwrap_or(ws_root).join(&raw_target)
    };
    let Some(lex) = normalize_lexical(&joined) else {
        return Err(WorkspacePrepError::escape(
            link_path.display().to_string(),
            format!(
                "symlink `{}` ({label}) targets `{}` escaping filesystem root",
                link_path.display(),
                raw_target.display()
            ),
        ));
    };
    if !lex.starts_with(ws_root) {
        return Err(WorkspacePrepError::escape(
            link_path.display().to_string(),
            format!(
                "symlink `{}` ({label}) points outside workspace root {} (target `{}`)",
                link_path.display(),
                ws_root.display(),
                raw_target.display()
            ),
        ));
    }
    Ok(())
}

pub(super) fn verify_no_escaping_symlinks_between(
    ws_root: &Path,
    raw_path: &Path,
) -> Result<(), WorkspacePrepError> {
    let Some(lex) = normalize_lexical(raw_path) else {
        return Ok(());
    };
    let Ok(rel) = lex.strip_prefix(ws_root) else {
        return Ok(());
    };
    let mut cur = ws_root.to_path_buf();
    for comp in rel.components() {
        cur.push(comp);
        if let Ok(meta) = fs::symlink_metadata(&cur) {
            if meta.file_type().is_symlink() {
                validate_symlink_stays_inside(&cur, ws_root, "manifest path")?;
            }
        }
    }
    Ok(())
}

pub(super) fn read_toml_file(path: &Path) -> Result<toml::Value, WorkspacePrepError> {
    read_toml_file_with_bytes(path).map(|(_, v)| v)
}

pub(super) fn read_toml_file_with_bytes(
    path: &Path,
) -> Result<(Vec<u8>, toml::Value), WorkspacePrepError> {
    let bytes = fs::read(path).map_err(|e| {
        let msg = format!("failed to read {}: {e}", path.display());
        WorkspacePrepError::missing_dep(path.display().to_string(), msg)
    })?;
    let raw = std::str::from_utf8(&bytes).map_err(|e| {
        let msg = format!("non-UTF-8 Cargo.toml at {}: {e}", path.display());
        WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
    })?;
    let val = toml::from_str(raw).map_err(|e| {
        let msg = format!("invalid Cargo.toml at {}: {e}", path.display());
        WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
    })?;
    Ok((bytes, val))
}

pub(super) fn normalize_lexical(path: &Path) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    return None;
                }
            }
            Component::Normal(seg) => out.push(seg),
        }
    }
    Some(out)
}

pub(super) fn rel_slash(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

pub(super) fn glob_matches_rel(pattern: &str, rel: &str) -> bool {
    let pat = pattern.trim_end_matches('/');
    let path = rel.trim_end_matches('/');
    if pat == path {
        return true;
    }
    let pat_segs: Vec<&str> = pat.split('/').collect();
    let path_segs: Vec<&str> = path.split('/').collect();
    match_segments(&pat_segs, &path_segs)
}

pub(super) fn glob_could_match_descendant(pattern: &str, rel: &str) -> bool {
    let pat_segs: Vec<&str> = pattern.trim_end_matches('/').split('/').collect();
    let path_segs: Vec<&str> = rel.trim_end_matches('/').split('/').collect();
    if pat_segs.contains(&"**") {
        return true;
    }
    if path_segs.len() >= pat_segs.len() {
        return false;
    }
    path_segs
        .iter()
        .zip(pat_segs.iter())
        .all(|(s, p)| wildcard_match(p, s))
}

pub(super) fn match_segments(pat: &[&str], path: &[&str]) -> bool {
    match (pat.first(), path.first()) {
        (None, None) => true,
        (Some(&"**"), _) => {
            match_segments(&pat[1..], path) || (!path.is_empty() && match_segments(pat, &path[1..]))
        }
        (Some(p), Some(s)) => wildcard_match(p, s) && match_segments(&pat[1..], &path[1..]),
        _ => false,
    }
}

pub(super) fn wildcard_match(pat: &str, text: &str) -> bool {
    let (p, t) = (pat.as_bytes(), text.as_bytes());
    let (mut pi, mut ti) = (0usize, 0usize);
    let (mut star_pi, mut star_ti) = (None, 0usize);
    while ti < t.len() {
        if !advance_wildcard_step(p, t[ti], &mut pi, &mut ti, &mut star_pi, &mut star_ti) {
            return false;
        }
    }
    p[pi..].iter().all(|&b| b == b'*')
}

fn advance_wildcard_step(
    p: &[u8],
    ch: u8,
    pi: &mut usize,
    ti: &mut usize,
    star_pi: &mut Option<usize>,
    star_ti: &mut usize,
) -> bool {
    if p.get(*pi).is_some_and(|&pb| pb == b'?' || pb == ch) {
        *pi += 1;
        *ti += 1;
        return true;
    }
    if p.get(*pi) == Some(&b'*') {
        *star_pi = Some(*pi);
        *pi += 1;
        *star_ti = *ti;
        return true;
    }
    if let Some(sp) = *star_pi {
        *pi = sp + 1;
        *star_ti += 1;
        *ti = *star_ti;
        return true;
    }
    false
}
