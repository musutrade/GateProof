use super::*;

pub(super) fn run_mod_path_worklist(
    crate_dir: &Path,
    ws_root: &Path,
    mut pending: BTreeSet<(PathBuf, bool)>,
    extra_files: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let mut visited: BTreeSet<(PathBuf, bool)> = BTreeSet::new();
    while let Some((file_path, is_mod_rs)) = pending.pop_first() {
        if !visited.insert((file_path.clone(), is_mod_rs)) {
            continue;
        }
        let scan = precheck_single_rust_file_paths(crate_dir, ws_root, &file_path, is_mod_rs)?;
        extra_files.extend(scan.extra_files);
        enqueue_discovered_mods(scan.discovered_mods, &visited, &mut pending);
    }
    Ok(())
}

fn enqueue_discovered_mods(
    discovered: Vec<(PathBuf, bool)>,
    visited: &BTreeSet<(PathBuf, bool)>,
    pending: &mut BTreeSet<(PathBuf, bool)>,
) {
    for (mod_file, mod_is_root) in discovered {
        if mod_file.is_file() && !visited.contains(&(mod_file.clone(), mod_is_root)) {
            pending.insert((mod_file, mod_is_root));
        }
    }
}

pub(super) fn is_statically_possible_root_file(
    crate_dir: &Path,
    file_path: &Path,
    parsed: &toml::Value,
) -> bool {
    if file_path.file_name().and_then(|n| n.to_str()) == Some("mod.rs") {
        return true;
    }
    let Ok(rel) = file_path.strip_prefix(crate_dir) else {
        return false;
    };
    let comps: Vec<&str> = rel
        .components()
        .filter_map(|c| c.as_os_str().to_str())
        .collect();
    is_auto_root_components(&comps, parsed.get("package"))
}

fn is_auto_root_components(comps: &[&str], pkg: Option<&toml::Value>) -> bool {
    match comps {
        ["build.rs"] | ["src", "lib.rs"] | ["src", "main.rs"] => true,
        ["src", "bin", _] | ["src", "bin", _, "main.rs"] => pkg_auto_enabled(pkg, "autobins"),
        ["examples", _] | ["examples", _, "main.rs"] => pkg_auto_enabled(pkg, "autoexamples"),
        ["tests", _] | ["tests", _, "main.rs"] => pkg_auto_enabled(pkg, "autotests"),
        ["benches", _] | ["benches", _, "main.rs"] => pkg_auto_enabled(pkg, "autobenches"),
        _ => false,
    }
}

pub(super) fn pkg_auto_enabled(pkg: Option<&toml::Value>, key: &str) -> bool {
    pkg.and_then(|p| p.get(key))
        .and_then(toml::Value::as_bool)
        .unwrap_or(true)
}

pub(super) fn collect_crate_rs_paths(
    crate_dir: &Path,
    cur: &Path,
    out: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let entries = fs::read_dir(cur).map_err(|e| {
        let msg = format!("failed to read directory {}: {e}", cur.display());
        WorkspacePrepError::resolution(Some(cur.display().to_string()), msg.clone(), msg)
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| {
            let msg = format!("failed to read entry in {}: {e}", cur.display());
            WorkspacePrepError::resolution(Some(cur.display().to_string()), msg.clone(), msg)
        })?;
        visit_crate_rs_entry(crate_dir, &entry, out)?;
    }
    Ok(())
}

fn visit_crate_rs_entry(
    crate_dir: &Path,
    entry: &fs::DirEntry,
    out: &mut BTreeSet<PathBuf>,
) -> Result<(), WorkspacePrepError> {
    let path = entry.path();
    let name = entry.file_name();
    let name_str = name.to_string_lossy();
    let ft = entry.file_type().map_err(|e| {
        let msg = format!("failed to stat {}: {e}", path.display());
        WorkspacePrepError::resolution(Some(path.display().to_string()), msg.clone(), msg)
    })?;
    if ft.is_dir() && !should_skip_dir(&name_str, &path) {
        return collect_crate_rs_paths(crate_dir, &path, out);
    }
    if is_rs_file_or_symlink(&ft, &path) {
        out.insert(path);
    }
    Ok(())
}

fn is_rs_file_or_symlink(ft: &fs::FileType, path: &Path) -> bool {
    (ft.is_file() || ft.is_symlink()) && path.extension().and_then(|e| e.to_str()) == Some("rs")
}

pub(super) struct SingleFilePathScan {
    pub(super) extra_files: Vec<PathBuf>,
    pub(super) discovered_mods: Vec<(PathBuf, bool)>,
}

pub(super) fn precheck_single_rust_file_paths(
    crate_dir: &Path,
    ws_root: &Path,
    file_path: &Path,
    is_mod_rs: bool,
) -> Result<SingleFilePathScan, WorkspacePrepError> {
    let raw = fs::read_to_string(file_path).map_err(|e| {
        let msg = format!("failed to read Rust source {}: {e}", file_path.display());
        WorkspacePrepError::resolution(Some(file_path.display().to_string()), msg.clone(), msg)
    })?;
    let Some((tokens, parsed)) = parse_rust_tokens_and_file(&raw, file_path)? else {
        return Ok(SingleFilePathScan {
            extra_files: Vec::new(),
            discovered_mods: Vec::new(),
        });
    };
    let mut token_mod_spans = BTreeSet::new();
    collect_token_stream_mod_spans(tokens, &mut token_mod_spans);

    let parent_dir = file_path.parent().unwrap_or(crate_dir);
    let inline_child_base = compute_inline_child_base(file_path, parent_dir, is_mod_rs);
    let mut extra_files = Vec::new();
    let mut discovered_mods = Vec::new();
    let mut visited_mod_spans = BTreeSet::new();
    let mut walker = PathAttrWalker {
        crate_dir,
        ws_root,
        source_file: file_path,
        extra_files: &mut extra_files,
        discovered_mods: &mut discovered_mods,
        visited_mod_spans: &mut visited_mod_spans,
        error: None,
    };
    let scope = ModDirScope {
        attr_base: parent_dir,
        inline_child_base: &inline_child_base,
    };
    walker.walk_items(&parsed.items, scope)?;
    verify_all_mod_tokens_visited(file_path, &token_mod_spans, &visited_mod_spans)?;
    Ok(SingleFilePathScan {
        extra_files,
        discovered_mods,
    })
}

fn compute_inline_child_base(file_path: &Path, parent_dir: &Path, is_mod_rs: bool) -> PathBuf {
    if is_mod_rs {
        return parent_dir.to_path_buf();
    }
    match file_path.file_stem() {
        Some(stem) => parent_dir.join(stem),
        None => parent_dir.to_path_buf(),
    }
}

pub(super) fn parse_rust_tokens_and_file(
    raw: &str,
    file_path: &Path,
) -> Result<Option<(proc_macro2::TokenStream, syn::File)>, WorkspacePrepError> {
    let tokens: proc_macro2::TokenStream = match raw.parse() {
        Ok(ts) => ts,
        Err(err) => {
            return fail_closed_on_mod_keywords(
                raw,
                file_path,
                format!(
                    "failed to tokenize Rust source {} to verify `mod`/`#[path]` attributes: {err}",
                    file_path.display()
                ),
            );
        }
    };
    match syn::parse2::<syn::File>(tokens.clone()) {
        Ok(f) => Ok(Some((tokens, f))),
        Err(err) => fail_closed_on_mod_keywords(
            raw,
            file_path,
            format!(
                "failed to parse Rust source {} to verify `#[path]` / `#[cfg_attr]` attributes: {err}",
                file_path.display()
            ),
        ),
    }
}

fn fail_closed_on_mod_keywords<T>(
    raw: &str,
    file_path: &Path,
    msg: String,
) -> Result<Option<T>, WorkspacePrepError> {
    if contains_mod_or_path_keyword(raw) {
        return Err(WorkspacePrepError::resolution(
            Some(file_path.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(None)
}

fn contains_mod_or_path_keyword(raw: &str) -> bool {
    for kw in ["path", "cfg_attr", "mod"] {
        if raw.contains(kw) {
            return true;
        }
    }
    false
}

pub(super) fn collect_token_stream_mod_spans(
    stream: proc_macro2::TokenStream,
    out: &mut BTreeSet<(usize, usize)>,
) {
    for tt in stream {
        match tt {
            proc_macro2::TokenTree::Ident(id) if id == "mod" => {
                let sp = id.span().start();
                out.insert((sp.line, sp.column));
            }
            proc_macro2::TokenTree::Group(g) => {
                collect_token_stream_mod_spans(g.stream(), out);
            }
            _ => {}
        }
    }
}

pub(super) fn verify_all_mod_tokens_visited(
    file_path: &Path,
    token_mod_spans: &BTreeSet<(usize, usize)>,
    visited_mod_spans: &BTreeSet<(usize, usize)>,
) -> Result<(), WorkspacePrepError> {
    if let Some(&(line, col)) = token_mod_spans
        .iter()
        .find(|sp| !visited_mod_spans.contains(sp))
    {
        let msg = format!(
            "unverified `mod` declaration at {}:{}:{} (for example inside a macro or unsupported syntax position); failing closed so `#[path]`/`#[cfg_attr]` cannot bypass workspace precheck",
            file_path.display(),
            line,
            col
        );
        return Err(WorkspacePrepError::resolution(
            Some(file_path.display().to_string()),
            msg.clone(),
            msg,
        ));
    }
    Ok(())
}
