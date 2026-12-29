use super::llbc_walk::{
    ArgOrigin, CallKind, LlbcCallsiteWalk, LlbcRawCallsite, UnsupportedCallReason,
    UnsupportedCallRecord,
};
use super::translation::{TranslationFunction, TranslationJson};
use super::{build_function_callers_map, BRANCH_PATH_SIGNATURE_VERSION, CALLSITE_INVENTORY_SCHEMA};
use crate::diagnostics::SourceSpan;
use crate::extract::ExtractedLeanDecl;
use crate::runtime::sha256_bytes;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CallsiteAnchor {
    pub caller_def_path: String,
    pub callee_def_path: String,
    pub branch_path_signature: String,
    pub ordinal_in_branch: usize,
}

impl CallsiteAnchor {
    pub fn canonical_key(&self) -> String {
        format!(
            "{} -> {} @ {}#{}",
            self.caller_def_path,
            self.callee_def_path,
            self.branch_path_signature,
            self.ordinal_in_branch
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteRecord {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub obligation_id: Option<String>,
    pub anchor: CallsiteAnchor,
    pub caller_lean_name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callee_lean_name: Option<String>,
    pub call_kind: CallKind,
    pub arg_origins: Vec<ArgOrigin>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result_binding: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub llbc_stmt_id: Option<u64>,
    pub can_panic: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteFunctionEntry {
    pub def_id: u64,
    pub rust_def_path: String,
    pub lean_name: String,
    pub lean_file: String,
    pub is_opaque: bool,
    pub can_fail: bool,
    pub can_diverge: bool,
    pub is_rec: bool,
    pub has_panic_path: bool,
    pub has_loop: bool,
    pub param_names: Vec<Option<String>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MappingLossStep {
    LlbcToTranslation,
    TranslationToLean,
    AmbiguousLeanTarget,
    OpaqueLocalFunction,
    RecursiveFunctionFlag,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MappingLossRecord {
    pub step: MappingLossStep,
    pub symbol: String,
    pub detail: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteDependencyGraph {
    pub entries: Vec<String>,
    pub function_callees: BTreeMap<String, BTreeSet<String>>,
    pub function_callers: BTreeMap<String, BTreeSet<String>>,
    pub callsite_anchors: BTreeMap<String, CallsiteAnchor>,
    pub theorem_functions: BTreeMap<String, BTreeSet<String>>,
    pub theorem_deps: BTreeMap<String, BTreeSet<String>>,
    pub helper_modules: Vec<String>,
    pub model_deps: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallsiteInventory {
    pub schema: String,
    pub branch_path_signature_version: String,
    pub translation_json_schema_version: String,
    pub translation_json_sha256: String,
    pub aeneas_version: String,
    pub crate_name: String,
    pub inventory_sha256: String,
    pub functions: Vec<CallsiteFunctionEntry>,
    pub callsites: Vec<CallsiteRecord>,
    pub unsupported_calls: Vec<UnsupportedCallRecord>,
    pub mapping_errors: Vec<MappingLossRecord>,
    pub dependency_graph: CallsiteDependencyGraph,
}

pub struct CallsiteInventoryInput<'a> {
    pub llbc_walk: &'a LlbcCallsiteWalk,
    pub translation: &'a TranslationJson,
    pub extracted_decls: &'a [ExtractedLeanDecl],
    pub entries: &'a [String],
    pub function_theorems: &'a BTreeMap<String, Vec<String>>,
    pub helper_modules: &'a [String],
    pub model_deps: &'a [String],
}

/// Build the per-callsite inventory by joining Charon LLBC call statements, Aeneas
/// `translation.json`, and pre-simplification extracted Lean declarations.
/// Never substitutes `baseline_approved` or `transitive_llbc_call`; explicitly reports
/// which pipeline step lost any missing or ambiguous mapping.
pub fn build_callsite_inventory(input: &CallsiteInventoryInput<'_>) -> CallsiteInventory {
    let by_def_id = input.translation.local_functions_by_def_id();
    let by_rust_name = input.translation.local_functions_by_rust_name();
    let decl_counts = count_extracted_lean_fqns(input.extracted_decls);

    let mut functions = Vec::new();
    let mut callsites = Vec::new();
    let mut unsupported_calls = input.llbc_walk.unsupported_calls.clone();
    let mut mapping_errors = Vec::new();
    let mut function_callees: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for (def_path, fn_walk) in &input.llbc_walk.functions {
        let Some(tfn) = resolve_translation_fn(fn_walk.def_id, def_path, &by_def_id, &by_rust_name)
        else {
            mapping_errors.push(MappingLossRecord {
                step: MappingLossStep::LlbcToTranslation,
                symbol: def_path.clone(),
                detail: format!(
                    "LLBC local function `{def_path}` (def_id={}) missing from translation.json",
                    fn_walk.def_id
                ),
            });
            continue;
        };

        verify_translation_to_lean(
            tfn,
            &decl_counts,
            &mut mapping_errors,
            &mut unsupported_calls,
        );
        functions.push(build_fn_entry(tfn, fn_walk));
        function_callees.entry(def_path.clone()).or_default();

        for raw in &fn_walk.callsites {
            let record = resolve_callsite_record(
                raw,
                tfn,
                &by_def_id,
                &by_rust_name,
                &decl_counts,
                &mut mapping_errors,
            );
            if record.call_kind == CallKind::ProjectLocal {
                function_callees
                    .entry(def_path.clone())
                    .or_default()
                    .insert(record.anchor.callee_def_path.clone());
            }
            callsites.push(record);
        }
    }

    callsites.sort_by(|a, b| a.anchor.cmp(&b.anchor));
    let dependency_graph = build_dependency_graph(input, &callsites, function_callees);

    let mut inv = CallsiteInventory {
        schema: CALLSITE_INVENTORY_SCHEMA.to_string(),
        branch_path_signature_version: BRANCH_PATH_SIGNATURE_VERSION.to_string(),
        translation_json_schema_version: input.translation.schema_version.clone(),
        translation_json_sha256: input.translation.sha256.clone(),
        aeneas_version: input.translation.aeneas_version.clone(),
        crate_name: input.translation.crate_name.clone(),
        inventory_sha256: String::new(),
        functions,
        callsites,
        unsupported_calls,
        mapping_errors,
        dependency_graph,
    };
    inv.inventory_sha256 = compute_inventory_digest(&inv);
    inv
}

fn count_extracted_lean_fqns(decls: &[ExtractedLeanDecl]) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for d in decls {
        *counts.entry(d.lean_fqn.clone()).or_insert(0) += 1;
    }
    counts
}

fn resolve_translation_fn<'a>(
    def_id: u64,
    def_path: &str,
    by_id: &BTreeMap<u64, &'a TranslationFunction>,
    by_name: &BTreeMap<String, &'a TranslationFunction>,
) -> Option<&'a TranslationFunction> {
    if let Some(tfn) = by_id.get(&def_id).copied() {
        if tfn.rust_name == def_path {
            return Some(tfn);
        }
    }
    by_name.get(def_path).copied()
}

fn verify_translation_to_lean(
    tfn: &TranslationFunction,
    decl_counts: &BTreeMap<String, usize>,
    mapping_errors: &mut Vec<MappingLossRecord>,
    unsupported_calls: &mut Vec<UnsupportedCallRecord>,
) {
    if tfn.is_opaque {
        mapping_errors.push(MappingLossRecord {
            step: MappingLossStep::OpaqueLocalFunction,
            symbol: tfn.rust_name.clone(),
            detail: format!(
                "local function `{}` (`{}`) is marked `is_opaque = true` in translation.json",
                tfn.rust_name, tfn.lean_name
            ),
        });
    }
    if tfn.is_rec {
        mapping_errors.push(MappingLossRecord {
            step: MappingLossStep::RecursiveFunctionFlag,
            symbol: tfn.rust_name.clone(),
            detail: format!(
                "local function `{}` (`{}`) is marked `is_rec = true` in translation.json",
                tfn.rust_name, tfn.lean_name
            ),
        });
        unsupported_calls.push(UnsupportedCallRecord {
            caller_def_path: tfn.rust_name.clone(),
            callee_def_path: tfn.rust_name.clone(),
            branch_path_signature: "root".to_string(),
            reason: UnsupportedCallReason::SelfRecursion,
            detail: format!(
                "translation.json flagged `{}` as recursive (`is_rec = true`)",
                tfn.rust_name
            ),
            span: None,
        });
    }
    check_lean_decl_uniqueness(&tfn.rust_name, &tfn.lean_name, decl_counts, mapping_errors);
}

fn check_lean_decl_uniqueness(
    rust_name: &str,
    lean_name: &str,
    decl_counts: &BTreeMap<String, usize>,
    mapping_errors: &mut Vec<MappingLossRecord>,
) {
    if decl_counts.is_empty() {
        return;
    }
    match decl_counts.get(lean_name).copied().unwrap_or(0) {
        1 => {}
        0 => mapping_errors.push(MappingLossRecord {
            step: MappingLossStep::TranslationToLean,
            symbol: rust_name.to_string(),
            detail: format!(
                "translation.json maps `{rust_name}` to `{lean_name}`, but extracted Lean declarations do not contain `{lean_name}`"
            ),
        }),
        n => mapping_errors.push(MappingLossRecord {
            step: MappingLossStep::AmbiguousLeanTarget,
            symbol: rust_name.to_string(),
            detail: format!(
                "translation.json maps `{rust_name}` to `{lean_name}`, which matched {n} Lean declarations"
            ),
        }),
    }
}

fn build_fn_entry(
    tfn: &TranslationFunction,
    fn_walk: &super::llbc_walk::LlbcFunctionCallsites,
) -> CallsiteFunctionEntry {
    CallsiteFunctionEntry {
        def_id: tfn.def_id,
        rust_def_path: tfn.rust_name.clone(),
        lean_name: tfn.lean_name.clone(),
        lean_file: tfn.lean_file.clone(),
        is_opaque: tfn.is_opaque,
        can_fail: tfn.can_fail,
        can_diverge: tfn.can_diverge,
        is_rec: tfn.is_rec,
        has_panic_path: fn_walk.has_panic_path,
        has_loop: fn_walk.has_loop,
        param_names: fn_walk.param_names.clone(),
    }
}

fn resolve_callsite_record(
    raw: &LlbcRawCallsite,
    caller_tfn: &TranslationFunction,
    by_id: &BTreeMap<u64, &TranslationFunction>,
    by_name: &BTreeMap<String, &TranslationFunction>,
    decl_counts: &BTreeMap<String, usize>,
    mapping_errors: &mut Vec<MappingLossRecord>,
) -> CallsiteRecord {
    let callee_lean_name = if raw.call_kind == CallKind::ProjectLocal {
        resolve_project_callee_lean(raw, by_id, by_name, decl_counts, mapping_errors)
    } else {
        None
    };

    CallsiteRecord {
        obligation_id: None,
        anchor: CallsiteAnchor {
            caller_def_path: raw.caller_def_path.clone(),
            callee_def_path: raw.callee_def_path.clone(),
            branch_path_signature: raw.branch_path_signature.clone(),
            ordinal_in_branch: raw.ordinal_in_branch,
        },
        caller_lean_name: caller_tfn.lean_name.clone(),
        callee_lean_name,
        call_kind: raw.call_kind.clone(),
        arg_origins: raw.arg_origins.clone(),
        result_binding: raw.result_binding.clone(),
        span: raw.span.clone(),
        llbc_stmt_id: raw.llbc_stmt_id,
        can_panic: raw.can_panic,
    }
}

fn resolve_project_callee_lean(
    raw: &LlbcRawCallsite,
    by_id: &BTreeMap<u64, &TranslationFunction>,
    by_name: &BTreeMap<String, &TranslationFunction>,
    decl_counts: &BTreeMap<String, usize>,
    mapping_errors: &mut Vec<MappingLossRecord>,
) -> Option<String> {
    let callee_tfn = raw
        .callee_def_id
        .and_then(|id| resolve_translation_fn(id, &raw.callee_def_path, by_id, by_name))
        .or_else(|| by_name.get(&raw.callee_def_path).copied());
    let Some(tfn) = callee_tfn else {
        mapping_errors.push(MappingLossRecord {
            step: MappingLossStep::LlbcToTranslation,
            symbol: raw.callee_def_path.clone(),
            detail: format!(
                "callsite `{}` -> `{}` at `{}` missing callee in translation.json",
                raw.caller_def_path, raw.callee_def_path, raw.branch_path_signature
            ),
        });
        return None;
    };
    check_lean_decl_uniqueness(&tfn.rust_name, &tfn.lean_name, decl_counts, mapping_errors);
    Some(tfn.lean_name.clone())
}

fn build_dependency_graph(
    input: &CallsiteInventoryInput<'_>,
    callsites: &[CallsiteRecord],
    function_callees: BTreeMap<String, BTreeSet<String>>,
) -> CallsiteDependencyGraph {
    let function_callers = build_function_callers_map(&function_callees);
    let mut callsite_anchors = BTreeMap::new();
    for cs in callsites {
        if cs.call_kind == CallKind::ProjectLocal {
            let key = cs
                .obligation_id
                .clone()
                .unwrap_or_else(|| cs.anchor.canonical_key());
            callsite_anchors.insert(key, cs.anchor.clone());
        }
    }

    let (theorem_functions, theorem_deps) =
        build_theorem_dependency_maps(input.function_theorems, &function_callees);

    CallsiteDependencyGraph {
        entries: input.entries.to_vec(),
        function_callees,
        function_callers,
        callsite_anchors,
        theorem_functions,
        theorem_deps,
        helper_modules: input.helper_modules.to_vec(),
        model_deps: input.model_deps.to_vec(),
    }
}

fn build_theorem_dependency_maps(
    function_theorems: &BTreeMap<String, Vec<String>>,
    function_callees: &BTreeMap<String, BTreeSet<String>>,
) -> (
    BTreeMap<String, BTreeSet<String>>,
    BTreeMap<String, BTreeSet<String>>,
) {
    let mut theorem_functions: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (func, thms) in function_theorems {
        for thm in thms {
            theorem_functions
                .entry(thm.clone())
                .or_default()
                .insert(func.clone());
        }
    }

    let mut theorem_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (thm, funcs) in &theorem_functions {
        let deps = theorem_deps.entry(thm.clone()).or_default();
        for func in funcs {
            add_callee_theorems(func, thm, function_callees, function_theorems, deps);
        }
    }
    (theorem_functions, theorem_deps)
}

fn add_callee_theorems(
    func: &str,
    self_thm: &str,
    function_callees: &BTreeMap<String, BTreeSet<String>>,
    function_theorems: &BTreeMap<String, Vec<String>>,
    deps: &mut BTreeSet<String>,
) {
    let Some(callees) = function_callees.get(func) else {
        return;
    };
    for callee in callees {
        if let Some(callee_thms) = function_theorems.get(callee) {
            for ct in callee_thms {
                if ct != self_thm {
                    deps.insert(ct.clone());
                }
            }
        }
    }
}

pub fn compute_inventory_digest(inv: &CallsiteInventory) -> String {
    #[derive(Serialize)]
    struct DigestView<'a> {
        schema: &'a str,
        branch_path_signature_version: &'a str,
        translation_json_schema_version: &'a str,
        translation_json_sha256: &'a str,
        aeneas_version: &'a str,
        crate_name: &'a str,
        functions: &'a [CallsiteFunctionEntry],
        callsites: &'a [CallsiteRecord],
        unsupported_calls: &'a [UnsupportedCallRecord],
        mapping_errors: &'a [MappingLossRecord],
    }
    let view = DigestView {
        schema: &inv.schema,
        branch_path_signature_version: &inv.branch_path_signature_version,
        translation_json_schema_version: &inv.translation_json_schema_version,
        translation_json_sha256: &inv.translation_json_sha256,
        aeneas_version: &inv.aeneas_version,
        crate_name: &inv.crate_name,
        functions: &inv.functions,
        callsites: &inv.callsites,
        unsupported_calls: &inv.unsupported_calls,
        mapping_errors: &inv.mapping_errors,
    };
    let bytes = serde_json::to_vec(&view).unwrap_or_default();
    sha256_bytes(&bytes)
}
