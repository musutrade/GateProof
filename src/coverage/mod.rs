use crate::contract::{
    current_unix_secs, validate_waiver_runtime, CoverageConfig, CoverageVisibility,
    ResolvedContract,
};
use crate::extract::ExtractedLeanDecl;
use crate::runtime::{native_clamp_adapter_sha256, NATIVE_CLAMP_ADAPTER_ID};
use crate::workspace::{
    classify_mod_path_attr, ident_unraw, path_is_unraw_ident, path_single_unraw_ident,
    ModPathAttrKind,
};
use anyhow::{bail, Context, Result};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{
    Attribute, GenericArgument, ImplItem, Item, ItemFn, ItemMod, PathArguments, Token, Type,
    Visibility,
};

const STANDARD_DERIVE_TRAITS: &[&str] = &[
    "core::clone::Clone",
    "core::marker::Copy",
    "core::fmt::Debug",
    "core::default::Default",
    "core::cmp::PartialEq",
    "core::cmp::Eq",
    "core::marker::StructuralPartialEq",
    "core::cmp::PartialOrd",
    "core::cmp::Ord",
    "core::hash::Hash",
    "serde::ser::Serialize",
    "serde::de::Deserialize",
    "serde_core::ser::Serialize",
    "serde_core::de::Deserialize",
];

const COMPILER_CLOSURE_TRAITS: &[&str] = &[
    "core::ops::function::FnOnce",
    "core::ops::function::FnMut",
    "core::ops::function::Fn",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SynFunctionInfo {
    pub path: String,
    pub rel_file: String,
    pub fn_name: String,
    pub is_inherent_impl: bool,
    pub is_trait_impl: bool,
    pub self_type: Option<String>,
    pub trait_path: Option<String>,
    pub line: usize,
    pub col: usize,
    pub is_public: bool,
    pub cfg_attrs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeriveSite {
    pub rel_file: String,
    pub start_line: usize,
    pub start_col: usize,
    pub end_line: usize,
    pub end_col: usize,
    pub target_type_path: String,
    pub target_type_short: String,
    pub derived_traits: BTreeSet<String>,
}

impl DeriveSite {
    pub fn matches_span(&self, file: &str, line: usize, col: Option<usize>) -> bool {
        if self.rel_file != file || line < self.start_line || line > self.end_line {
            return false;
        }
        if let Some(c) = col {
            if line == self.start_line && c < self.start_col {
                return false;
            }
            if line == self.end_line && c > self.end_col {
                return false;
            }
        }
        true
    }

    pub fn matches_target_type(&self, candidate_ty: &str) -> bool {
        let trimmed = candidate_ty.trim();
        if trimmed.starts_with('&')
            || trimmed.starts_with('*')
            || trimmed.starts_with('[')
            || trimmed.starts_with('(')
        {
            return false;
        }
        let base = split_top_level_generics(trimmed).0.trim();
        if base.is_empty() {
            return false;
        }
        if base.contains("::") {
            let target_segs: Vec<&str> = self.target_type_path.split("::").collect();
            let cand_segs: Vec<&str> = base.split("::").collect();
            return cand_segs.len() <= target_segs.len()
                && target_segs[target_segs.len() - cand_segs.len()..] == cand_segs[..];
        }
        self.target_type_path.matches("::").count() <= 1 && base == self.target_type_short
    }

    fn derived_traits_contain_short(&self, short: &str, trait_base: &str) -> bool {
        if self.derived_traits.contains(short) || self.derived_traits.contains(trait_base) {
            return true;
        }
        // rustc synthesizes `core::marker::StructuralPartialEq` alongside `#[derive(PartialEq)]`
        if short == "StructuralPartialEq" && self.derived_traits.contains("PartialEq") {
            return true;
        }
        self.derived_traits
            .iter()
            .any(|dt| dt.rsplit("::").next() == Some(short))
    }

    pub fn matches_derived_trait(&self, trait_full_path: &str) -> bool {
        let (trait_base, trait_args) = split_top_level_generics(trait_full_path.trim());
        let trait_base = trait_base.trim();
        if !STANDARD_DERIVE_TRAITS.contains(&trait_base) {
            return false;
        }
        // `#[derive(PartialEq)]` / `#[derive(PartialOrd)]` emit `PartialEq<Self>` in Aeneas docs;
        // if a type argument is present, it MUST match this derived target type itself.
        if !trait_args.is_empty()
            && !(trait_args.len() == 1 && self.matches_target_type(trait_args[0]))
        {
            return false;
        }
        let short = trait_base.rsplit("::").next().unwrap_or(trait_base);
        self.derived_traits_contain_short(short, trait_base)
    }
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct SkippedDerivedHelperImpl {
    pub reason: String,
    pub trait_path: String,
    pub method: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub self_type: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub col: Option<usize>,
}

#[derive(Debug, Clone, Default)]
pub struct SynCrateScan {
    pub filtered_fns: BTreeMap<String, SynFunctionInfo>,
    pub all_fns: BTreeMap<String, SynFunctionInfo>,
    pub derive_sites: Vec<DeriveSite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LlbcFunctionInfo {
    pub path: String,
    pub rel_file: Option<String>,
    pub line: Option<usize>,
    pub col: Option<usize>,
    pub trait_path: Option<String>,
    pub self_type_path: Option<String>,
    pub synthetic_trait_impl: bool,
    pub direct_callees: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
pub struct LlbcParseResult {
    pub llbc_path: PathBuf,
    pub functions: BTreeMap<String, LlbcFunctionInfo>,
    pub skipped_derived_helper_impls: Vec<SkippedDerivedHelperImpl>,
}

#[derive(Debug, Clone, Serialize)]
pub struct FunctionCoverageRecord {
    pub function: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_const: Option<String>,
    pub source: String,
    pub file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub col: Option<usize>,
    pub is_public: Option<bool>,
    pub cfg_attrs: Vec<String>,
    pub mapped_theorems: Vec<String>,
    pub registration_status: String,
    pub mapping_grounding: String,
    pub theorem_verification_status: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct PendingObligation {
    pub function: String,
    pub file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub col: Option<usize>,
    pub source: String,
    pub reason: String,
    pub cfg_attrs: Vec<String>,
    pub mapped_theorems: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct CoverageSummary {
    pub discovered_syn_functions: usize,
    pub discovered_llbc_functions: usize,
    pub skipped_derived_helper_impls: usize,
    pub registered_mapped_functions: usize,
    pub waived_functions: usize,
    pub contract_covered_theorems_verified_functions: usize,
    pub mapped_theorem_failed_functions: usize,
    pub ungrounded_mappings: usize,
    pub unmapped_functions: usize,
    pub syn_only_unextracted_functions: usize,
    pub llbc_only_functions: usize,
    pub stale_obligations: usize,
    pub invalid_waivers: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct CoverageReport {
    pub enabled: bool,
    pub passed: bool,
    pub scope_note: String,
    pub llbc_path: Option<String>,
    pub summary: CoverageSummary,
    pub functions: Vec<FunctionCoverageRecord>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub skipped_derived_helper_impls: Vec<SkippedDerivedHelperImpl>,
    pub pending_obligations: Vec<PendingObligation>,
    pub errors: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LlbcImplKind {
    Free,
    Inherent,
    Trait(usize),
}

#[derive(Debug)]
struct LlbcTraitDeclMeta {
    full_path: String,
    method_names_by_index: BTreeMap<usize, String>,
}

#[derive(Debug)]
struct LlbcTraitImplMeta {
    trait_decl_id: usize,
    self_type_path: Option<String>,
    methods_by_index: BTreeMap<usize, usize>,
    methods_by_name: BTreeMap<String, usize>,
}

#[derive(Debug)]
struct RawLlbcDecl {
    decl_index: usize,
    path_parts: Vec<String>,
    impl_kind: LlbcImplKind,
    has_closure_segment: bool,
    method_name: String,
    rel_file: Option<String>,
    line: Option<usize>,
    col: Option<usize>,
    callee_indices: BTreeSet<usize>,
}

/// Scan a Rust crate's non-test functions (free functions, inherent impl methods, AND explicit
/// business trait impl methods) using `syn`, tracking canonical module-qualified paths
/// (`crate::mod::fn`, `crate::mod::Type::method`, `crate::mod::<Type as Trait>::method`),
/// source line/col, non-test `#[cfg(...)]` attributes, and `#[derive(...)]` spans.
pub fn scan_rust_crate_functions(
    crate_root: &Path,
    crate_ident: &str,
    coverage_cfg: &CoverageConfig,
) -> Result<BTreeMap<String, SynFunctionInfo>> {
    Ok(scan_rust_crate_full(crate_root, crate_ident, coverage_cfg)?.filtered_fns)
}

pub fn scan_crate_derive_sites(crate_root: &Path, crate_ident: &str) -> Result<Vec<DeriveSite>> {
    scan_crate_derive_sites_with_cfg(crate_root, crate_ident, &ActiveCfgFilter::default())
}

pub fn scan_crate_derive_sites_with_cfg(
    crate_root: &Path,
    crate_ident: &str,
    cfg_filter: &ActiveCfgFilter,
) -> Result<Vec<DeriveSite>> {
    Ok(scan_rust_crate_full_with_cfg(
        crate_root,
        crate_ident,
        &CoverageConfig::default(),
        cfg_filter,
    )?
    .derive_sites)
}

pub fn derive_site_matches_doc(
    sites: &[DeriveSite],
    file: &str,
    line: usize,
    col: Option<usize>,
    rust_doc_path: &str,
) -> bool {
    let Some((trait_path, target_ty)) = parse_impl_doc_trait_and_target(rust_doc_path) else {
        return false;
    };
    sites.iter().any(|site| {
        site.matches_span(file, line, col)
            && site.matches_target_type(target_ty)
            && site.matches_derived_trait(trait_path)
    })
}

mod derive;
pub use derive::*;
mod syn_scan;
use syn_scan::*;
mod llbc;
pub use llbc::*;
mod lean_const;
pub use lean_const::*;
mod type_match;
use type_match::*;
mod evaluate;
pub use evaluate::*;
mod clamp;
pub use clamp::*;
mod clamp_verify;
use clamp_verify::*;

#[cfg(test)]
mod tests;
