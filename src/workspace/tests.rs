#![cfg(test)]

use super::*;
use serde_json::json;
#[cfg(unix)]
use std::os::unix::fs::symlink;

fn canonical_tempdir() -> (TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    (dir, root)
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn parse_toml(raw: &str) -> toml::Value {
    toml::from_str(raw).unwrap()
}

#[test]
fn path_walker_traverses_all_ast_constructs_and_catches_hidden_escapes() {
    let (_tmp, root) = canonical_tempdir();
    let crate_dir = root.join("pkg");
    let src_dir = crate_dir.join("src");
    write_file(&src_dir.join("ok.rs"), "pub const X: usize = 1;\n");
    write_file(&src_dir.join("nested/mod.rs"), "pub const Y: usize = 2;\n");
    write_file(&src_dir.join("sibling.rs"), "pub const Z: usize = 3;\n");
    write_file(&root.join("outside.rs"), "pub const BAD: usize = 9;\n");

    let rich_valid = r#"
        #[path = "ok.rs"]
        mod ok_mod;
        mod nested;
        mod sibling;

        #[cfg_attr(feature = "a", path = "ok.rs")]
        mod cond_mod;

        const C: [u8; { mod in_const {} 1 }] = [0; { 1 }];
        static S: &str = { mod in_static {} "hi" };
        type Alias<T: Copy + 'static = u8, const N: usize = { mod in_const_param {} 1 }>
            where T: Clone = ([T; N], *const T, &'static [T], (T,), fn(u8) -> u8);

        struct Named<T> where T: Iterator<Item = u8> {
            a: Box<dyn Fn(u8) -> u8>,
            b: [u8; { mod in_field {} 1 }],
        }
        struct TupleS(Option<u8>, [u8; { mod in_tuple_field {} 1 }]);
        struct UnitS;

        union MyUnion {
            x: [u8; { mod in_union {} 1 }],
            y: u8,
        }

        enum MyEnum {
            Unit = { mod in_disc {} 1 },
            Tuple([u8; { mod in_enum_tuple {} 1 }]),
            Struct { f: [u8; { mod in_enum_struct {} 1 }] },
        }

        trait MyTrait<T>: Copy {
            const K: usize = { mod in_trait_const {} 1 };
            type Assoc: Clone = u8;
            fn required(&self, x: u8) -> u8;
            fn defaulted(&self, x: u8) -> u8 {
                mod in_trait_default {}
                x
            }
        }

        trait MyAlias<T> = Copy + Clone;

        extern "C" {
            static EXT_S: u8;
            type ExtT;
            fn ext_fn(a: u8) -> u8;
        }

        impl<T: Copy> MyTrait<T> for Named<T> {
            const K: usize = { mod in_impl_const {} 2 };
            type Assoc = [u8; { mod in_impl_type {} 1 }];
            fn required(&self, x: u8) -> u8 {
                mod in_impl_fn {}
                x
            }
        }

        fn assoc_and_qself<T>(
            x: <T as MyTrait<u8>>::Assoc,
            y: impl Iterator<Item = u8>,
            z: Box<dyn MyTrait<u8, Assoc = u8>>,
        ) -> u8 {
            let _ = (x, y, z);
            0
        }

        async fn exprs_and_pats(mut v: Vec<u8>) -> Result<u8, ()> {
            let (a, [b, c], ref d, e @ (1 | 2)) = (1u8, [2u8, 3u8], 4u8, 1u8) else {
                mod in_let_else {}
                return Ok(0);
            };
            let _ = (a, b, c, d, e);
            let _u = unsafe { mod in_unsafe {} 1u8 };
            let _a = async { mod in_async {} 1u8 }.await;
            let _k = const { mod in_const_expr {} 1u8 };
            let _closure = |p: u8| -> u8 {
                mod in_closure {}
                p + 1
            };
            loop {
                mod in_loop {}
                break;
            }
            while false {
                mod in_while {}
            }
            for item in 0..2 {
                mod in_for {}
                let _ = item;
            }
            if let Some(val) = Some(1u8) {
                mod in_if {}
                let _ = val;
            } else {
                mod in_else {}
            }
            let _m = match 1u8 {
                const { 1 } => 1,
                x if { mod in_guard {} x > 0 } => x,
                _ => 0,
            };
            let _arr = [1u8, 2u8];
            let _rep = [0u8; 2];
            let _tup = (1u8, 2u8);
            let _call = assoc_and_qself::<u8>(0, std::iter::empty(), todo!());
            let _mcall = v.iter().copied().collect::<Vec<u8>>();
            let _st = Named { a: todo!(), b: [0] };
            let mut st2 = Named { a: todo!(), .._st };
            st2.b[0] = (1u8 + 2u8) as u8;
            let _r = &st2.b;
            let _raw = &raw const st2.b;
            let _un = !true;
            let _p = (1u8);
            let _q = Ok::<u8, ()>(1)?;
            let _path = <u8 as Default>::default();
            if false {
                return Ok(0);
            }
            Ok(0)
        }
    "#;
    let file_path = src_dir.join("lib.rs");
    write_file(&file_path, rich_valid);

    let scan = precheck_single_rust_file_paths(&crate_dir, &root, &file_path, true).unwrap();
    assert!(scan.extra_files.contains(&src_dir.join("ok.rs")));
    assert!(scan
        .discovered_mods
        .contains(&(src_dir.join("ok.rs"), true)));
    assert!(scan
        .discovered_mods
        .contains(&(src_dir.join("nested/mod.rs"), true)));
    assert!(scan
        .discovered_mods
        .contains(&(src_dir.join("sibling.rs"), false)));

    // Verify hidden escaping #[path] is rejected across diverse AST positions.
    let escape_snippets = [
        r#"trait T { fn f() { #[path = "../../outside.rs"] mod bad; } }"#,
        r#"struct S([u8; { #[path = "../../outside.rs"] mod bad; 1 }]);"#,
        r#"union U { a: [u8; { #[path = "../../outside.rs"] mod bad; 1 }] }"#,
        r#"enum E { A = { #[path = "../../outside.rs"] mod bad; 1 } }"#,
        r#"impl S { const X: usize = { #[path = "../../outside.rs"] mod bad; 1 }; }"#,
        r#"fn f(x: u8) { match x { y if { #[path = "../../outside.rs"] mod bad; y > 0 } => {} _ => {} } }"#,
        r#"fn f() { let Some(_) = None::<u8> else { #[path = "../../outside.rs"] mod bad; return; }; }"#,
        r#"fn f() { let _ = || { #[path = "../../outside.rs"] mod bad; }; }"#,
        r#"fn f() { #[path = "../../outside.rs"] mod bad1; #[path = "../../outside.rs"] mod bad2; }"#,
    ];
    for (idx, snippet) in escape_snippets.iter().enumerate() {
        let p = src_dir.join(format!("esc_{idx}.rs"));
        write_file(&p, snippet);
        let err = precheck_single_rust_file_paths(&crate_dir, &root, &p, false)
            .err()
            .unwrap_or_else(|| panic!("snippet {idx} must fail closed"));
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
    }

    // Exercise PathAttrWalker directly on AST nodes not easily written in stable surface syntax
    // (TryBlock, Yield, Type::Group, Expr::Group, Pat::Paren, Pat::Path, AssocConst, Constraint).
    let mut extra_files = Vec::new();
    let mut discovered_mods = Vec::new();
    let mut visited_mod_spans = BTreeSet::new();
    let mut walker = PathAttrWalker {
        crate_dir: &crate_dir,
        ws_root: &root,
        source_file: &file_path,
        extra_files: &mut extra_files,
        discovered_mods: &mut discovered_mods,
        visited_mod_spans: &mut visited_mod_spans,
        error: None,
    };
    let scope = ModDirScope {
        attr_base: &src_dir,
        inline_child_base: &src_dir,
    };
    let synthetic_items: syn::File = syn::parse_str(
        r#"
        fn g<T: Foo<BAR<u8> = { 1 }, Baz<u8>: Copy>>() {
            let (p) = 1;
            let std::option::Option::None = None::<u8> else { return; };
            let _ = try { 1u8 };
            let _ = yield 1u8;
        }
        "#,
    )
    .unwrap();
    walker.walk_items(&synthetic_items.items, scope).unwrap();
}

#[test]
fn mod_scan_token_and_parse_fail_closed_and_auto_roots() {
    let (_tmp, root) = canonical_tempdir();
    let crate_dir = root.join("crate_a");
    let f = crate_dir.join("src/bad.rs");

    // Unclosed delimiter WITHOUT keywords returns Ok(None)
    assert!(parse_rust_tokens_and_file("fn broken( {", &f)
        .unwrap()
        .is_none());
    // Unclosed delimiter WITH `mod` or `path` or `cfg_attr` fails closed
    for kw in ["mod", "path", "cfg_attr"] {
        let err = parse_rust_tokens_and_file(&format!("/* {kw} */ fn broken( {{"), &f)
            .err()
            .unwrap();
        assert_eq!(err.category, RootCauseCategory::WorkspaceResolutionError);
    }
    // Valid tokens, invalid syn::File WITHOUT keywords returns Ok(None)
    assert!(parse_rust_tokens_and_file("fn 123() {}", &f)
        .unwrap()
        .is_none());
    // Valid tokens, invalid syn::File WITH keyword fails closed
    let err = parse_rust_tokens_and_file("mod 123;", &f).err().unwrap();
    assert_eq!(err.category, RootCauseCategory::WorkspaceResolutionError);

    // Macro-hidden `mod` triggers verify_all_mod_tokens_visited failure
    write_file(&f, "my_macro!(mod hidden;);\n");
    let err = precheck_single_rust_file_paths(&crate_dir, &root, &f, false)
        .err()
        .unwrap();
    assert_eq!(err.category, RootCauseCategory::WorkspaceResolutionError);

    // Auto root detection respects autobins / autoexamples / autotests / autobenches
    let parsed_disabled = parse_toml(
        r#"
        [package]
        name = "p"
        autobins = false
        autoexamples = false
        autotests = false
        autobenches = false
        "#,
    );
    let parsed_default = parse_toml("[package]\nname = \"p\"\n");
    assert!(is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("src/sub/mod.rs"),
        &parsed_disabled
    ));
    assert!(is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("build.rs"),
        &parsed_disabled
    ));
    assert!(!is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("src/bin/a.rs"),
        &parsed_disabled
    ));
    assert!(is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("src/bin/a.rs"),
        &parsed_default
    ));
    assert!(is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("examples/ex/main.rs"),
        &parsed_default
    ));
    assert!(!is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("tests/t.rs"),
        &parsed_disabled
    ));
    assert!(is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("benches/b.rs"),
        &parsed_default
    ));
    assert!(!is_statically_possible_root_file(
        &crate_dir,
        &crate_dir.join("src/helper.rs"),
        &parsed_default
    ));
    assert!(!is_statically_possible_root_file(
        &crate_dir,
        &root.join("other/src/lib.rs"),
        &parsed_default
    ));
}

#[test]
fn path_attrs_cfg_attr_depth_malformed_ambiguous_and_symlink_walk() {
    let parse_attrs = |src: &str| -> Vec<syn::Attribute> {
        let item: syn::ItemMod = syn::parse_str(src).unwrap();
        item.attrs
    };

    // Valid nested cfg_attr and raw idents
    let ok = extract_mod_path_attr_values(
        &parse_attrs(
            r#"#[r#path = "a.rs"] #[r#cfg_attr(foo, cfg_attr(bar, path = "b.rs", doc = "ok"))] mod m;"#,
        ),
        "test",
    )
    .unwrap();
    assert_eq!(ok.unconditional, vec!["a.rs"]);
    assert_eq!(ok.conditional, vec!["b.rs"]);

    // Qualified / ambiguous attribute rejected both top-level and inside cfg_attr
    for bad in [
        r#"#[core::path = "a.rs"] mod m;"#,
        r#"#[cfg_attr(foo, core::path = "a.rs")] mod m;"#,
        r#"#[cfg_attr = "bad"] mod m;"#,
        r#"#[cfg_attr()] mod m;"#,
        r#"#[cfg_attr(foo, ???)] mod m;"#,
        r#"#[path = 123] mod m;"#,
        r#"#[path("a.rs")] mod m;"#,
    ] {
        let err = extract_mod_path_attr_values(&parse_attrs(bad), "test")
            .err()
            .unwrap();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
    }

    // Depth limit exceeded on nested cfg_attr
    let mut nested = r#"path = "a.rs""#.to_string();
    for _ in 0..=MAX_CFG_ATTR_DEPTH {
        nested = format!("cfg_attr(a, {nested})");
    }
    let deep_src = format!("#[{nested}] mod m;");
    let err = extract_mod_path_attr_values(&parse_attrs(&deep_src), "test")
        .err()
        .unwrap();
    assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
    assert!(err.message.contains("depth limit"));

    // Directory symlink tree precheck + rs collection
    let (_tmp, root) = canonical_tempdir();
    let ws = root.join("ws");
    let crate_dir = ws.join("pkg");
    write_file(&crate_dir.join("src/lib.rs"), "pub fn f() {}\n");
    write_file(&crate_dir.join("target/gen.rs"), "pub fn g() {}\n");
    #[cfg(unix)]
    {
        symlink(crate_dir.join("src/lib.rs"), crate_dir.join("src/link.rs")).unwrap();
        precheck_dir_tree_symlinks(&crate_dir, &ws).unwrap();
        let mut rs = BTreeSet::new();
        collect_crate_rs_paths(&crate_dir, &crate_dir, &mut rs).unwrap();
        assert!(rs.contains(&crate_dir.join("src/lib.rs")));
        assert!(rs.contains(&crate_dir.join("src/link.rs")));
        assert!(!rs.contains(&crate_dir.join("target/gen.rs")));

        write_file(&root.join("outside.rs"), "");
        symlink(root.join("outside.rs"), crate_dir.join("src/escape.rs")).unwrap();
        let err = precheck_dir_tree_symlinks(&crate_dir, &ws).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
    }
}

#[test]
fn manifest_explicit_workspace_enclosing_and_member_globs() {
    let (_tmp, root) = canonical_tempdir();
    let ws = root.join("ws");
    write_file(
        &ws.join("Cargo.toml"),
        r#"
        [workspace]
        members = ["crates/*", "nested/sub-*"]
        exclude = ["crates/ignored"]
        "#,
    );
    write_file(
        &ws.join("crates/alpha/Cargo.toml"),
        "[package]\nname = \"alpha\"\nversion = \"0.1.0\"\nworkspace = \"../..\"\n",
    );
    write_file(
        &ws.join("crates/ignored/Cargo.toml"),
        "[package]\nname = \"ignored\"\nversion = \"0.1.0\"\n",
    );
    write_file(
        &ws.join("nested/sub-1/Cargo.toml"),
        "[package]\nname = \"sub1\"\nversion = \"0.1.0\"\n",
    );
    write_file(
        &ws.join("target/fake/Cargo.toml"),
        "[package]\nname = \"t\"\n",
    );

    // 1. Explicit package.workspace = "../.." works
    let (resolved_ws, is_ws, _) =
        resolve_explicit_package_workspace(&ws.join("crates/alpha"), "../..").unwrap();
    assert!(is_ws);
    assert_eq!(resolved_ws, ws);

    // 2. Explicit package.workspace pointing outside (not enclosing) is rejected
    let other_ws = root.join("other");
    write_file(&other_ws.join("Cargo.toml"), "[workspace]\nmembers = []\n");
    let err =
        resolve_explicit_package_workspace(&ws.join("crates/alpha"), "../../../other").unwrap_err();
    assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);

    // 3. Explicit package.workspace without [workspace] section fails with resolution error
    write_file(
        &ws.join("crates/Cargo.toml"),
        "[package]\nname = \"not_ws\"\nversion = \"0.1.0\"\n",
    );
    let err = resolve_explicit_package_workspace(&ws.join("crates/alpha"), "..").unwrap_err();
    assert_eq!(err.category, RootCauseCategory::WorkspaceResolutionError);
    fs::remove_file(ws.join("crates/Cargo.toml")).unwrap();

    // 4. Glob member expansion skips excluded + target dirs
    let ws_toml = read_toml_file(&ws.join("Cargo.toml")).unwrap();
    let members = expand_workspace_members(&ws, &ws_toml).unwrap();
    assert!(members.contains(&ws.join("crates/alpha")));
    assert!(members.contains(&ws.join("nested/sub-1")));
    assert!(!members.contains(&ws.join("crates/ignored")));

    // 5. resolve_target_manifest_safe finds member via glob and rejects missing/unspecified
    let found =
        resolve_target_manifest_safe(&ws, &ws.join("Cargo.toml"), &ws_toml, Some("sub1")).unwrap();
    assert_eq!(found, ws.join("nested/sub-1/Cargo.toml"));

    let err =
        resolve_target_manifest_safe(&ws, &ws.join("Cargo.toml"), &ws_toml, None).unwrap_err();
    assert_eq!(err.category, RootCauseCategory::WorkspaceResolutionError);

    let err = resolve_target_manifest_safe(&ws, &ws.join("Cargo.toml"), &ws_toml, Some("ghost"))
        .unwrap_err();
    assert_eq!(err.category, RootCauseCategory::MissingWorkspaceDependency);

    // Single crate manifest with mismatched --package fails
    let alpha_toml = read_toml_file(&ws.join("crates/alpha/Cargo.toml")).unwrap();
    let err = resolve_target_manifest_safe(
        &ws,
        &ws.join("crates/alpha/Cargo.toml"),
        &alpha_toml,
        Some("other"),
    )
    .unwrap_err();
    assert_eq!(err.category, RootCauseCategory::WorkspaceResolutionError);

    // 6. static_glob_prefix & member pattern validation
    assert_eq!(
        static_glob_prefix("crates/sub/*").as_deref(),
        Some("crates/sub")
    );
    assert_eq!(static_glob_prefix("*"), None);
    for bad in ["", "/abs/path", "../escape", "crates/../escape"] {
        let err = validate_member_pattern_within_workspace(&ws, bad, "members", false).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
    }

    // 7. manifest_uses_workspace_or_parent_dep and is_dir_in_workspace
    let ws_val = ws_toml.get("workspace").unwrap();
    let inherited_pkg = parse_toml("[package]\nname = \"x\"\nversion.workspace = true\n");
    let inherited_dep = parse_toml("[dependencies]\na = { workspace = true }\n");
    let parent_dep = parse_toml("[dev-dependencies]\na = { path = \"../a\" }\n");
    let standalone = parse_toml("[package]\nname = \"x\"\nversion = \"0.1.0\"\n");
    assert!(manifest_uses_workspace_or_parent_dep(&inherited_pkg));
    assert!(manifest_uses_workspace_or_parent_dep(&inherited_dep));
    assert!(manifest_uses_workspace_or_parent_dep(&parent_dep));
    assert!(!manifest_uses_workspace_or_parent_dep(&standalone));
    assert!(!is_dir_in_workspace(
        &ws,
        ws_val,
        &ws.join("crates/ignored"),
        &inherited_dep
    ));
    assert!(is_dir_in_workspace(
        &ws,
        ws_val,
        &ws.join("other/unlisted"),
        &inherited_dep
    ));
    assert!(!is_dir_in_workspace(
        &ws,
        ws_val,
        &ws.join("other/unlisted"),
        &standalone
    ));
}

#[test]
fn manifest_lockfile_optional_root_files_and_symlinks() {
    let (_tmp, root) = canonical_tempdir();
    let ws = root.join("ws");
    write_file(
        &ws.join("Cargo.toml"),
        "[package]\nname = \"p\"\nversion = \"0.1.0\"\n",
    );

    // No lockfile initially
    let (has, sha) = inspect_lockfile_present(&ws).unwrap();
    assert!(!has && sha.is_none());
    check_optional_root_files(&ws).unwrap();

    // Regular lockfile & optional files
    write_file(&ws.join("Cargo.lock"), "version = 3\n");
    write_file(&ws.join("rust-toolchain.toml"), "[toolchain]\n");
    let (has, sha) = inspect_lockfile_present(&ws).unwrap();
    assert!(has && sha.is_some());
    check_optional_root_files(&ws).unwrap();

    // Directory passed as manifest path is rejected
    let err = precheck_raw_manifest_entry_before_read(&ws).unwrap_err();
    assert_eq!(err.category, RootCauseCategory::MissingWorkspaceDependency);

    // Patch / replace git override rejected; valid local path accepted
    write_file(
        &ws.join("patched/Cargo.toml"),
        "[package]\nname = \"q\"\nversion = \"0.1.0\"\n",
    );
    let ok_patch = parse_toml("[patch.crates-io]\nq = { path = \"patched\" }\n");
    let mut q = VecDeque::new();
    precheck_patch_and_replace(&ws, &ws, &ok_patch, Some(&mut q), true).unwrap();
    assert_eq!(q.len(), 1);

    let git_replace =
        parse_toml("[replace]\n\"foo:0.1.0\" = { git = \"https://example.com/a\" }\n");
    let err = precheck_patch_and_replace(&ws, &ws, &git_replace, None, true).unwrap_err();
    assert_eq!(err.category, RootCauseCategory::UnsupportedDependency);

    #[cfg(unix)]
    {
        write_file(&root.join("ext.lock"), "bad");
        fs::remove_file(ws.join("Cargo.lock")).unwrap();
        symlink(root.join("ext.lock"), ws.join("Cargo.lock")).unwrap();
        let err = inspect_lockfile_present(&ws).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);

        fs::remove_file(ws.join("rust-toolchain.toml")).unwrap();
        symlink(root.join("ext.lock"), ws.join("rust-toolchain.toml")).unwrap();
        let err = check_optional_root_files(&ws).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);

        // Escaping symlink in glob member scan fails closed
        let glob_ws = root.join("glob_ws");
        fs::create_dir_all(glob_ws.join("crates")).unwrap();
        symlink(&root, glob_ws.join("crates/esc")).unwrap();
        let mut out = Vec::new();
        let err = collect_dirs_matching_glob(&glob_ws, &glob_ws, "crates/*", &mut out).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
    }
}

#[test]
fn paths_validation_copy_symlinks_and_glob_matching() {
    let (_tmp, root) = canonical_tempdir();
    let ws = root.join("ws");
    let crate_dir = ws.join("pkg");
    write_file(&crate_dir.join("src/lib.rs"), "pub fn a() {}\n");
    write_file(
        &crate_dir.join("proofs/spec.lean"),
        "theorem t : True := trivial\n",
    );
    write_file(&crate_dir.join("proofs/formal-contract.toml"), "");
    write_file(&crate_dir.join("proofs/tool-lock.json"), "{}");
    write_file(&crate_dir.join("proofs/lean/lakefile.lean"), "");
    write_file(&crate_dir.join("proofs/keep.inc"), "1");
    write_file(&crate_dir.join(".harness-gate/reports/r.json"), "{}");

    // strict_rel_slash edge cases
    assert_eq!(
        strict_rel_slash(&ws, &crate_dir.join("src/lib.rs")).unwrap(),
        "pkg/src/lib.rs"
    );
    assert_eq!(
        strict_rel_slash(&ws, &root.join("outside"))
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceBoundaryEscape
    );
    assert_eq!(
        strict_rel_slash(&ws, &ws).unwrap_err().category,
        RootCauseCategory::WorkspaceResolutionError
    );

    // validate_path_within_workspace edge cases
    assert_eq!(
        validate_path_within_workspace(&crate_dir, "", &ws, "lbl", false)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceBoundaryEscape
    );
    assert_eq!(
        validate_path_within_workspace(&crate_dir, "a\0b", &ws, "lbl", false)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceBoundaryEscape
    );
    assert_eq!(
        validate_path_within_workspace(&crate_dir, "/etc/passwd", &ws, "lbl", false)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceBoundaryEscape
    );
    assert_eq!(
        validate_path_within_workspace(&crate_dir, "missing.rs", &ws, "lbl", true)
            .unwrap_err()
            .category,
        RootCauseCategory::MissingWorkspaceDependency
    );
    assert_eq!(
        validate_path_within_workspace(&crate_dir, "missing.rs", &ws, "lbl", false).unwrap(),
        crate_dir.join("missing.rs")
    );
    assert_eq!(
        validate_existing_file_inside(&crate_dir, &ws, "lbl")
            .unwrap_err()
            .category,
        RootCauseCategory::MissingWorkspaceDependency
    );

    // copy_crate_dir_safe skips proofs/*.lean, formal-contract.toml, tool-lock.json, proofs/lean,
    // and .harness-gate/reports, while copying regular files & extra_files overrides.
    let dst = root.join("dst");
    #[cfg(unix)]
    symlink(crate_dir.join("src/lib.rs"), crate_dir.join("src/alias.rs")).unwrap();
    let mut extra = BTreeSet::new();
    extra.insert(crate_dir.join("proofs/spec.lean"));
    copy_crate_dir_safe(&crate_dir, &crate_dir, &dst, &ws, Some(&extra)).unwrap();
    assert!(dst.join("src/lib.rs").is_file());
    assert!(dst.join("proofs/spec.lean").is_file());
    assert!(dst.join("proofs/keep.inc").is_file());
    assert!(!dst.join("proofs/formal-contract.toml").exists());
    assert!(!dst.join("proofs/tool-lock.json").exists());
    assert!(!dst.join("proofs/lean").exists());
    assert!(!dst.join(".harness-gate/reports").exists());
    #[cfg(unix)]
    {
        assert!(dst.join("src/alias.rs").is_file());
        assert!(!fs::symlink_metadata(dst.join("src/alias.rs"))
            .unwrap()
            .file_type()
            .is_symlink());

        // Directory symlink inside crate is disallowed
        let bad_dir_link = crate_dir.join("src/dirlink");
        symlink(crate_dir.join("proofs"), &bad_dir_link).unwrap();
        let err = copy_crate_symlink_safe(
            &bad_dir_link,
            &dst.join("dirlink"),
            Path::new("src/dirlink"),
            &ws,
            None,
        )
        .unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
        fs::remove_file(&bad_dir_link).unwrap();

        // Broken symlink fails closed
        let broken = crate_dir.join("src/broken");
        symlink(crate_dir.join("src/nonexistent"), &broken).unwrap();
        let err = validate_symlink_stays_inside(&broken, &ws, "broken").unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
        fs::remove_file(&broken).unwrap();
    }

    // Glob & wildcard matching including backtracking and `**`
    assert!(wildcard_match("a*b*c", "axxbxxbc"));
    assert!(!wildcard_match("a*b*c", "axxbxxbd"));
    assert!(wildcard_match("pkg-?***", "pkg-1"));
    assert!(glob_matches_rel("crates/**/leaf", "crates/a/b/leaf"));
    assert!(glob_matches_rel("crates/**/leaf", "crates/leaf"));
    assert!(!glob_matches_rel("crates/*/leaf", "crates/a/b/leaf"));
    assert!(glob_could_match_descendant("crates/**/leaf", "crates/a/b"));
    assert!(glob_could_match_descendant("crates/*/leaf", "crates/a"));
    assert!(!glob_could_match_descendant("crates/*/leaf", "crates/a/b"));
}

#[test]
fn build_flags_metadata_errors_features_and_copy_helpers() {
    // 1. validate_build_flags valid & invalid inputs
    let valid = validate_build_flags(
        &["feat_1".into(), "dep/sub+2.0".into()],
        &["custom_flag".into(), "my_key=\"val-1.0/a:b\"".into()],
    )
    .unwrap();
    assert_eq!(valid.len(), 2);

    for bad_feat in ["", " lead", "-flag", "a..b", "bad$char"] {
        let err = validate_build_flags(&[bad_feat.into()], &[]).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::UnsupportedFeatureOrCfg);
    }
    for bad_cfg in [
        "",
        " space",
        "-flag",
        "1bad",
        "test",
        "hax",
        "feature=\"a\"",
        "k=unquoted",
        "k=\"bad space\"",
        "=val",
    ] {
        let err = validate_build_flags(&[], &[bad_cfg.into()]).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::UnsupportedFeatureOrCfg);
    }

    // 2. classify_cargo_metadata_failure categories & exit codes
    let e_lock = classify_cargo_metadata_failure("Cargo.lock needs to be updated", 101, true);
    assert_eq!(e_lock.category, RootCauseCategory::LockfileError);
    assert_eq!(e_lock.exit_code, Some(101));

    let e_feat = classify_cargo_metadata_failure("Package does not have feature `foo`", 101, true);
    assert_eq!(e_feat.category, RootCauseCategory::UnsupportedFeatureOrCfg);

    let e_off = classify_cargo_metadata_failure("no matching package named `serde`", 101, false);
    assert_eq!(e_off.category, RootCauseCategory::UnsupportedDependency);

    let e_res = classify_cargo_metadata_failure("unexpected internal error", 2, false);
    assert_eq!(e_res.category, RootCauseCategory::WorkspaceResolutionError);
    assert_eq!(e_res.exit_code, Some(2));

    // 3. extract_metadata_tables & is_only_inactive_optional_dep error/edge paths
    assert_eq!(
        extract_metadata_tables(&json!({})).unwrap_err().category,
        RootCauseCategory::WorkspaceResolutionError
    );
    assert_eq!(
        extract_metadata_tables(&json!({"packages": []}))
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );
    assert!(
        !is_only_inactive_optional_dep(None, &["dependencies"], "a", &BTreeSet::new(), None)
            .unwrap()
    );
    let opt_manifest = parse_toml("[dependencies]\na = { path = \"a\", optional = true }\n");
    assert!(is_only_inactive_optional_dep(
        Some(&opt_manifest),
        &["dependencies"],
        "a",
        &BTreeSet::new(),
        None
    )
    .unwrap());
    let mut enabled = BTreeSet::new();
    enabled.insert("a".to_string());
    assert!(!is_only_inactive_optional_dep(
        Some(&opt_manifest),
        &["dependencies"],
        "a",
        &enabled,
        None
    )
    .unwrap());

    // 4. Edition & default-features parsing edge cases
    assert_eq!(
        resolve_pkg_edition_year(&parse_toml("[package]\nname=\"a\"\n"), None).unwrap(),
        2015
    );
    assert_eq!(
        resolve_pkg_edition_year(&parse_toml("[package]\nedition=\"2024\"\n"), None).unwrap(),
        2024
    );
    assert_eq!(
        resolve_pkg_edition_year(&parse_toml("[package]\nedition=\"2012\"\n"), None)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );
    assert_eq!(
        resolve_pkg_edition_year(&parse_toml("[package]\nedition=123\n"), None)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );
    assert_eq!(
        resolve_pkg_edition_year(&parse_toml("[package]\nedition.workspace=true\n"), None)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );
    assert_eq!(
        get_default_features_flag(&parse_toml(
            "default-features=false\ndefault_features=true\n"
        ))
        .unwrap_err()
        .category,
        RootCauseCategory::WorkspaceResolutionError
    );
    assert_eq!(
        get_default_features_flag(&parse_toml("default-features=\"no\"\n"))
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );

    // 5. expand_pkg_features handles dep:, weak dep?/feat, and strong dep/feat
    let feat_manifest = parse_toml(
        r#"
        [dependencies]
        opt_a = { path = "a", optional = true }
        opt_b = { path = "b", optional = true }
        [features]
        f1 = ["dep:opt_a", "opt_b?/sub"]
        f2 = ["opt_b/sub2"]
        "#,
    );
    let init: BTreeSet<String> = ["f1".to_string()].into_iter().collect();
    let (active, dep_enables, dep_reqs) = expand_pkg_features(&feat_manifest, &init);
    assert!(active.contains("f1"));
    assert!(dep_enables.contains("opt_a"));
    assert!(!dep_enables.contains("opt_b"));
    assert!(dep_reqs["opt_b"].contains("sub"));

    let init2: BTreeSet<String> = ["f2".to_string()].into_iter().collect();
    let (active2, dep_enables2, _) = expand_pkg_features(&feat_manifest, &init2);
    assert!(dep_enables2.contains("opt_b"));
    assert!(active2.contains("opt_b"));

    // 6. precheck_package_file_paths & target arrays & collect_all_regular_files_under
    let (_tmp, root) = canonical_tempdir();
    let ws = root.join("ws");
    let pkg = ws.join("pkg");
    write_file(&pkg.join("build.rs"), "fn main() {}\n");
    write_file(&pkg.join("src/custom_lib.rs"), "");
    write_file(&pkg.join("src/bin_main.rs"), "fn main() {}\n");
    let pkg_toml = parse_toml(
        r#"
        [package]
        name = "pkg"
        [lib]
        path = "src/custom_lib.rs"
        [[bin]]
        name = "b"
        path = "src/bin_main.rs"
        "#,
    );
    let extra = precheck_package_file_paths(&ws, &pkg, &pkg_toml).unwrap();
    assert!(extra.contains(&pkg.join("build.rs")));
    assert!(extra.contains(&pkg.join("src/custom_lib.rs")));
    assert!(extra.contains(&pkg.join("src/bin_main.rs")));

    let mut digests = BTreeMap::new();
    collect_all_regular_files_under(&ws, &ws, &mut digests).unwrap();
    assert!(digests.contains_key("pkg/build.rs"));
    #[cfg(unix)]
    {
        symlink(pkg.join("build.rs"), pkg.join("bad_link")).unwrap();
        let err = collect_all_regular_files_under(&ws, &ws, &mut BTreeMap::new()).unwrap_err();
        assert_eq!(err.category, RootCauseCategory::WorkspaceBoundaryEscape);
    }

    // 7. kahn_topo_sort cycle rejection
    let pkg_meta = |id: &str, name: &str| MetadataPackage {
        id: id.into(),
        name: name.into(),
        crate_ident: name.into(),
        has_lib_target: true,
        manifest_path: ws.join(format!("{name}/Cargo.toml")),
        crate_dir: ws.join(name),
        rel_dir: name.into(),
        target_src_paths: BTreeSet::new(),
        resolved_features: Vec::new(),
        resolved_dep_enables: BTreeSet::new(),
    };
    let pa = pkg_meta("a", "a");
    let pb = pkg_meta("b", "b");
    let set: BTreeSet<String> = ["a".into(), "b".into()].into_iter().collect();
    let map: BTreeMap<&str, &MetadataPackage> = [("a", &pa), ("b", &pb)].into_iter().collect();
    let mut in_deg: BTreeMap<String, usize> =
        [("a".into(), 1), ("b".into(), 1)].into_iter().collect();
    let deps: BTreeMap<String, Vec<String>> = [
        ("a".into(), vec!["b".into()]),
        ("b".into(), vec!["a".into()]),
    ]
    .into_iter()
    .collect();
    let err = kahn_topo_sort(&set, &map, &mut in_deg, &deps).unwrap_err();
    assert_eq!(err.category, RootCauseCategory::WorkspaceResolutionError);
}

#[test]
fn metadata_package_target_src_dag_and_lex_symlink_edge_cases() {
    let (_tmp, root) = canonical_tempdir();
    let ws = root.join("ws");
    let pkg_dir = ws.join("pkg");
    let manifest = pkg_dir.join("Cargo.toml");
    let lib_rs = pkg_dir.join("src/lib.rs");
    write_file(
        &manifest,
        "[package]\nname = \"pkg\"\nversion = \"0.1.0\"\n",
    );
    write_file(&lib_rs, "pub fn x() {}\n");
    let outside_manifest = root.join("outside/Cargo.toml");
    let outside_src = root.join("outside/lib.rs");
    write_file(
        &outside_manifest,
        "[package]\nname = \"out\"\nversion = \"0.1.0\"\n",
    );
    write_file(&outside_src, "pub fn y() {}\n");

    let located = LocatedWorkspace {
        ws_root: ws.clone(),
        is_workspace: false,
        ws_parsed: None,
        target_manifest: manifest.clone(),
        manifest_sha256: String::new(),
        has_lockfile: false,
        cargo_lock_sha256: None,
    };

    // 1. parse_metadata_package / resolve_pkg_manifest_and_dir error & success branches
    let node_val = json!({"features": ["b", "a", "a"]});
    let ext_pkg = json!({"id": "p", "name": "ext", "source": "registry+https://crates.io"});
    assert_eq!(
        parse_metadata_package(&located, &ws, &ext_pkg, &node_val)
            .unwrap_err()
            .category,
        RootCauseCategory::UnsupportedDependency
    );
    let no_mp = json!({"id": "p", "name": "pkg"});
    assert_eq!(
        parse_metadata_package(&located, &ws, &no_mp, &node_val)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );
    let missing_mp =
        json!({"id": "p", "name": "pkg", "manifest_path": ws.join("missing/Cargo.toml")});
    assert_eq!(
        parse_metadata_package(&located, &ws, &missing_mp, &node_val)
            .unwrap_err()
            .category,
        RootCauseCategory::MissingWorkspaceDependency
    );
    let escape_mp = json!({"id": "p", "name": "pkg", "manifest_path": outside_manifest});
    assert_eq!(
        parse_metadata_package(&located, &ws, &escape_mp, &node_val)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceBoundaryEscape
    );
    let valid_pkg = json!({
        "id": "p1",
        "name": "my-pkg",
        "manifest_path": manifest,
        "targets": [{"kind": ["lib"], "name": "my-lib", "src_path": lib_rs}]
    });
    let parsed_pkg = parse_metadata_package(&located, &ws, &valid_pkg, &node_val).unwrap();
    assert_eq!(parsed_pkg.crate_ident, "my_lib");
    assert!(parsed_pkg.has_lib_target);
    assert_eq!(parsed_pkg.resolved_features, vec!["a", "b"]);
    assert!(parsed_pkg.target_src_paths.contains(&lib_rs));

    // 2. extract_metadata_target_src_paths edge cases (no targets, missing src, escaping src)
    assert!(extract_metadata_target_src_paths(&located, &ws, &json!({}))
        .unwrap()
        .is_empty());
    let mixed_targets = json!({
        "targets": [
            {"kind": ["lib"]},
            {"kind": ["lib"], "src_path": ws.join("nonexistent.rs")},
            {"kind": ["lib"], "src_path": lib_rs}
        ]
    });
    let srcs = extract_metadata_target_src_paths(&located, &ws, &mixed_targets).unwrap();
    assert_eq!(srcs.len(), 1);
    let esc_targets = json!({"targets": [{"kind": ["lib"], "src_path": outside_src}]});
    assert_eq!(
        extract_metadata_target_src_paths(&located, &ws, &esc_targets)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceBoundaryEscape
    );

    // 3. find_target_package_id missing manifest_path, mismatch, match, and not found
    let pkgs_arr = vec![
        json!({"id": "no_mp"}),
        json!({"id": "other", "manifest_path": outside_manifest}),
        json!({"id": "target_id", "manifest_path": manifest}),
    ];
    assert_eq!(
        find_target_package_id(&pkgs_arr, &manifest).unwrap(),
        "target_id"
    );
    assert_eq!(
        find_target_package_id(&pkgs_arr[..2], &manifest)
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );

    // 4. build_normal_dep_dag missing metadata, bin-only dep, and valid edge
    let bin_only = MetadataPackage {
        id: "bin_id".into(),
        name: "bin_pkg".into(),
        crate_ident: "bin_pkg".into(),
        has_lib_target: false,
        manifest_path: manifest.clone(),
        crate_dir: pkg_dir.clone(),
        rel_dir: "pkg".into(),
        target_src_paths: BTreeSet::new(),
        resolved_features: Vec::new(),
        resolved_dep_enables: BTreeSet::new(),
    };
    let set_missing: BTreeSet<String> = ["ghost".into()].into_iter().collect();
    assert_eq!(
        build_normal_dep_dag(&set_missing, &BTreeMap::new(), &BTreeMap::new())
            .unwrap_err()
            .category,
        RootCauseCategory::WorkspaceResolutionError
    );
    let set_bin: BTreeSet<String> = ["bin_id".into()].into_iter().collect();
    let map_bin: BTreeMap<&str, &MetadataPackage> = [("bin_id", &bin_only)].into_iter().collect();
    assert_eq!(
        build_normal_dep_dag(&set_bin, &BTreeMap::new(), &map_bin)
            .unwrap_err()
            .category,
        RootCauseCategory::UnsupportedDependency
    );
    let set_ok: BTreeSet<String> = ["p1".into()].into_iter().collect();
    let map_ok: BTreeMap<&str, &MetadataPackage> = [("p1", &parsed_pkg)].into_iter().collect();
    let (in_deg, _) = build_normal_dep_dag(&set_ok, &BTreeMap::new(), &map_ok).unwrap();
    assert_eq!(in_deg.get("p1"), Some(&0));

    // 5. verify_no_escaping_symlinks_between_lex non-existent, outside, internal & escaping symlinks
    verify_no_escaping_symlinks_between_lex(&ws, &ws, &root.join("outside/Cargo.toml")).unwrap();
    verify_no_escaping_symlinks_between_lex(&ws, &ws, &ws.join("missing/sub/Cargo.toml")).unwrap();
    #[cfg(unix)]
    {
        let internal_link = ws.join("pkg_link");
        symlink(&pkg_dir, &internal_link).unwrap();
        verify_no_escaping_symlinks_between_lex(&ws, &ws, &internal_link.join("Cargo.toml"))
            .unwrap();

        let escape_link = ws.join("esc_link");
        symlink(root.join("outside"), &escape_link).unwrap();
        assert_eq!(
            verify_no_escaping_symlinks_between_lex(&ws, &ws, &escape_link.join("Cargo.toml"))
                .unwrap_err()
                .category,
            RootCauseCategory::WorkspaceBoundaryEscape
        );
    }
}
