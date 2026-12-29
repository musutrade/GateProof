use super::inventory::CallsiteDependencyGraph;
use super::roles::CallsiteObligationSpec;
use super::SUBMODULE_LAYOUT_VERSION;
use crate::runtime::RuntimeProfile;
use anyhow::{bail, Result};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecModuleDecl {
    pub name: String,
    pub file: PathBuf,
    #[serde(default)]
    pub imports: Vec<String>,
    #[serde(default)]
    pub functions: Vec<String>,
    #[serde(default)]
    pub theorems: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanSubmoduleUnit {
    pub module_name: String,
    pub source_rel_path: String,
    pub olean_rel_path: String,
    pub layer_depth: usize,
    pub imports: Vec<String>,
    pub functions: Vec<String>,
    pub theorems: Vec<String>,
    pub callsite_obligation_ids: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanSubmoduleLayout {
    pub layout_version: String,
    pub out_dir_rel: String,
    pub root_module: String,
    pub modules: Vec<LeanSubmoduleUnit>,
}

#[derive(Debug, Clone)]
pub struct RenderedSubmoduleSet {
    pub layout: LeanSubmoduleLayout,
    pub submodule_files: Vec<(String, String)>,
    pub root_solution_lean: String,
}

/// Validate declared `[[spec_modules]]` for unique module names, safe Lean identifiers,
/// acyclic imports, and valid theorem references.
pub fn validate_spec_modules(
    modules: &[SpecModuleDecl],
    known_theorems: &BTreeSet<&str>,
) -> Result<()> {
    let seen_names = validate_spec_module_decls(modules, known_theorems)?;
    validate_spec_module_imports(modules, &seen_names)?;
    topo_order_spec_modules(modules)?;
    Ok(())
}

fn validate_spec_module_decls(
    modules: &[SpecModuleDecl],
    known_theorems: &BTreeSet<&str>,
) -> Result<BTreeSet<String>> {
    let mut seen_names = BTreeSet::new();
    for m in modules {
        validate_lean_module_ident(&m.name)?;
        if !seen_names.insert(m.name.clone()) {
            bail!("duplicate spec_module `{}` in formal contract", m.name);
        }
        for thm in &m.theorems {
            if !known_theorems.contains(thm.as_str()) {
                bail!(
                    "spec_module `{}` references unknown theorem `{thm}`",
                    m.name
                );
            }
        }
    }
    Ok(seen_names)
}

fn validate_spec_module_imports(
    modules: &[SpecModuleDecl],
    seen_names: &BTreeSet<String>,
) -> Result<()> {
    for m in modules {
        for dep in &m.imports {
            if dep == "Challenge" || dep.starts_with("Challenge.") {
                bail!(
                    "spec_module `{}` must not import Challenge module `{dep}`",
                    m.name
                );
            }
            if !seen_names.contains(dep) {
                bail!(
                    "spec_module `{}` imports unknown spec_module `{dep}`",
                    m.name
                );
            }
        }
    }
    Ok(())
}

fn validate_lean_module_ident(name: &str) -> Result<()> {
    if name.is_empty()
        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        || !name.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
    {
        bail!(
            "spec_module name `{name}` must start with an ASCII letter and contain only `[A-Za-z0-9_]`"
        );
    }
    Ok(())
}

fn topo_order_spec_modules(modules: &[SpecModuleDecl]) -> Result<Vec<(usize, usize)>> {
    let by_name: BTreeMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    let mut depth_memo: BTreeMap<usize, usize> = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    for idx in 0..modules.len() {
        compute_module_depth(idx, modules, &by_name, &mut visiting, &mut depth_memo)?;
    }
    let mut ordered: Vec<(usize, usize)> =
        depth_memo.into_iter().map(|(idx, d)| (d, idx)).collect();
    ordered.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| modules[a.1].name.cmp(&modules[b.1].name))
    });
    Ok(ordered)
}

fn compute_module_depth(
    idx: usize,
    modules: &[SpecModuleDecl],
    by_name: &BTreeMap<&str, usize>,
    visiting: &mut BTreeSet<usize>,
    memo: &mut BTreeMap<usize, usize>,
) -> Result<usize> {
    if let Some(&d) = memo.get(&idx) {
        return Ok(d);
    }
    if !visiting.insert(idx) {
        bail!(
            "cyclic import detected in spec_modules involving `{}`",
            modules[idx].name
        );
    }
    let mut max_dep_depth: Option<usize> = None;
    for dep in &modules[idx].imports {
        if let Some(&dep_idx) = by_name.get(dep.as_str()) {
            let dd = compute_module_depth(dep_idx, modules, by_name, visiting, memo)?;
            max_dep_depth = Some(max_dep_depth.map_or(dd + 1, |cur| cur.max(dd + 1)));
        }
    }
    visiting.remove(&idx);
    let depth = max_dep_depth.unwrap_or(0);
    memo.insert(idx, depth);
    Ok(depth)
}

/// Plan a deterministic leaf-to-entry Lean `.olean` sub-module layout from either explicit
/// `[[spec_modules]]` declarations or multi-file `[lean].specs` + callsite dependency graph.
pub fn plan_lean_submodule_layout(
    spec_modules: &[SpecModuleDecl],
    spec_file_stems: &[String],
    callsites: &[CallsiteObligationSpec],
    dep_graph: Option<&CallsiteDependencyGraph>,
) -> Result<LeanSubmoduleLayout> {
    let units = if !spec_modules.is_empty() {
        plan_explicit_spec_modules(spec_modules, callsites)?
    } else {
        plan_layered_spec_files(spec_file_stems, callsites, dep_graph)
    };
    Ok(LeanSubmoduleLayout {
        layout_version: SUBMODULE_LAYOUT_VERSION.to_string(),
        out_dir_rel: "out".to_string(),
        root_module: "Solution".to_string(),
        modules: units,
    })
}

fn plan_explicit_spec_modules(
    spec_modules: &[SpecModuleDecl],
    callsites: &[CallsiteObligationSpec],
) -> Result<Vec<LeanSubmoduleUnit>> {
    let ordered = topo_order_spec_modules(spec_modules)?;
    let mut units = Vec::with_capacity(ordered.len());
    for (depth, idx) in ordered {
        let decl = &spec_modules[idx];
        let mut imports = vec!["Model".to_string()];
        for imp in &decl.imports {
            imports.push(format!("Solution.{imp}"));
        }
        let ob_ids = collect_module_obligation_ids(&decl.functions, &decl.theorems, callsites);
        units.push(LeanSubmoduleUnit {
            module_name: format!("Solution.{}", decl.name),
            source_rel_path: format!("Solution/{}.lean", decl.name),
            olean_rel_path: format!("out/Solution/{}.olean", decl.name),
            layer_depth: depth,
            imports,
            functions: decl.functions.clone(),
            theorems: decl.theorems.clone(),
            callsite_obligation_ids: ob_ids,
        });
    }
    Ok(units)
}

fn plan_layered_spec_files(
    spec_file_stems: &[String],
    callsites: &[CallsiteObligationSpec],
    dep_graph: Option<&CallsiteDependencyGraph>,
) -> Vec<LeanSubmoduleUnit> {
    let mut units = Vec::with_capacity(spec_file_stems.len());
    let mut prev_mod_names: Vec<String> = Vec::new();
    let all_funcs: Vec<String> = dep_graph
        .map(|g| g.function_callees.keys().cloned().collect())
        .unwrap_or_default();

    for (idx, stem) in spec_file_stems.iter().enumerate() {
        let safe = sanitize_submodule_stem(stem, idx);
        let mod_name = format!("Solution.{safe}");
        let mut imports = vec!["Model".to_string()];
        imports.extend(prev_mod_names.iter().cloned());
        let ob_ids = if idx + 1 == spec_file_stems.len() {
            callsites.iter().map(|c| c.obligation_id.clone()).collect()
        } else {
            Vec::new()
        };
        let funcs = if idx + 1 == spec_file_stems.len() {
            all_funcs.clone()
        } else {
            Vec::new()
        };
        units.push(LeanSubmoduleUnit {
            module_name: mod_name.clone(),
            source_rel_path: format!("Solution/{safe}.lean"),
            olean_rel_path: format!("out/Solution/{safe}.olean"),
            layer_depth: idx,
            imports,
            functions: funcs,
            theorems: Vec::new(),
            callsite_obligation_ids: ob_ids,
        });
        prev_mod_names.push(mod_name);
    }
    units
}

fn collect_module_obligation_ids(
    functions: &[String],
    theorems: &[String],
    callsites: &[CallsiteObligationSpec],
) -> Vec<String> {
    let fn_set: BTreeSet<&str> = functions.iter().map(String::as_str).collect();
    let thm_set: BTreeSet<&str> = theorems.iter().map(String::as_str).collect();
    callsites
        .iter()
        .filter(|c| {
            fn_set.contains(c.caller.as_str())
                || thm_set.contains(c.theorem.as_str())
                || c.callee_theorem
                    .as_deref()
                    .is_some_and(|ct| thm_set.contains(ct))
        })
        .map(|c| c.obligation_id.clone())
        .collect()
}

fn sanitize_submodule_stem(stem: &str, idx: usize) -> String {
    let mut out = format!("Mod{idx}_");
    for ch in stem.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out
}

/// Render all Lean sub-module source files (`Solution/<SubMod>.lean`) plus root `Solution.lean`
/// importing `Model` and every sub-module in topological order.
pub fn render_submodule_files(
    layout: LeanSubmoduleLayout,
    unit_bodies: &[String],
    profile: RuntimeProfile,
) -> Result<RenderedSubmoduleSet> {
    if layout.modules.len() != unit_bodies.len() {
        bail!(
            "submodule layout has {} units but received {} spec bodies",
            layout.modules.len(),
            unit_bodies.len()
        );
    }
    let mut submodule_files = Vec::with_capacity(layout.modules.len());
    for (unit, body) in layout.modules.iter().zip(unit_bodies.iter()) {
        let src = render_single_submodule_source(&unit.imports, body, profile);
        submodule_files.push((unit.source_rel_path.clone(), src));
    }
    let root_solution_lean = render_root_solution_source(&layout.modules);
    Ok(RenderedSubmoduleSet {
        layout,
        submodule_files,
        root_solution_lean,
    })
}

fn render_single_submodule_source(
    imports: &[String],
    body: &str,
    profile: RuntimeProfile,
) -> String {
    let mut header: Vec<String> = imports.iter().map(|m| format!("import {m}")).collect();
    if profile == RuntimeProfile::AeneasCore {
        header.push("open CoreModels Aeneas".to_string());
        header.push("open Aeneas.Std hiding namespace core alloc".to_string());
        header.push("open RustM ControlFlow Error".to_string());
        header.push("open Std.Do".to_string());
    }
    let trimmed = body.trim();
    if trimmed.is_empty() {
        format!("{}\n", header.join("\n"))
    } else {
        format!("{}\n\n{trimmed}\n", header.join("\n"))
    }
}

fn render_root_solution_source(units: &[LeanSubmoduleUnit]) -> String {
    let mut lines = vec!["import Model".to_string()];
    for u in units {
        lines.push(format!("import {}", u.module_name));
    }
    lines.push(String::new());
    lines.join("\n")
}
