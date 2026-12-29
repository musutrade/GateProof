use super::*;

#[derive(Clone, Copy)]
pub(super) struct ModDirScope<'a> {
    pub(super) attr_base: &'a Path,
    pub(super) inline_child_base: &'a Path,
}

pub(super) struct PathAttrWalker<'a> {
    pub(super) crate_dir: &'a Path,
    pub(super) ws_root: &'a Path,
    pub(super) source_file: &'a Path,
    pub(super) extra_files: &'a mut Vec<PathBuf>,
    pub(super) discovered_mods: &'a mut Vec<(PathBuf, bool)>,
    pub(super) visited_mod_spans: &'a mut BTreeSet<(usize, usize)>,
}

impl PathAttrWalker<'_> {
    pub(super) fn visit_items(
        &mut self,
        items: &[syn::Item],
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for item in items {
            self.visit_item(item, scope)?;
        }
        Ok(())
    }

    fn visit_item(
        &mut self,
        item: &syn::Item,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        match item {
            syn::Item::Mod(m) => self.visit_mod(m, scope),
            syn::Item::Fn(f) => {
                self.visit_signature(&f.sig, scope)?;
                self.visit_block(&f.block, scope)
            }
            syn::Item::Const(c) => {
                self.visit_generics(&c.generics, scope)?;
                self.visit_type(&c.ty, scope)?;
                self.visit_expr(&c.expr, scope)
            }
            syn::Item::Static(s) => {
                self.visit_type(&s.ty, scope)?;
                self.visit_expr(&s.expr, scope)
            }
            syn::Item::Type(t) => {
                self.visit_generics(&t.generics, scope)?;
                self.visit_type(&t.ty, scope)
            }
            _ => self.visit_adt_or_trait_item(item, scope),
        }
    }

    fn visit_adt_or_trait_item(
        &mut self,
        item: &syn::Item,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        match item {
            syn::Item::Struct(s) => {
                self.visit_generics(&s.generics, scope)?;
                self.visit_fields(&s.fields, scope)
            }
            syn::Item::Union(u) => {
                self.visit_generics(&u.generics, scope)?;
                self.visit_fields_named(&u.fields, scope)
            }
            syn::Item::Enum(e) => {
                self.visit_generics(&e.generics, scope)?;
                self.visit_enum_variants(e, scope)
            }
            syn::Item::Impl(i) => self.visit_item_impl(i, scope),
            syn::Item::Trait(t) => {
                self.visit_generics(&t.generics, scope)?;
                self.visit_type_param_bounds(&t.supertraits, scope)?;
                self.visit_trait_items(&t.items, scope)
            }
            syn::Item::TraitAlias(ta) => {
                self.visit_generics(&ta.generics, scope)?;
                self.visit_type_param_bounds(&ta.bounds, scope)
            }
            syn::Item::ForeignMod(fm) => self.visit_foreign_items(&fm.items, scope),
            _ => Ok(()),
        }
    }

    fn visit_item_impl(
        &mut self,
        item_impl: &syn::ItemImpl,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        self.visit_generics(&item_impl.generics, scope)?;
        if let Some((_, ref path, _)) = item_impl.trait_ {
            self.visit_path(path, scope)?;
        }
        self.visit_type(&item_impl.self_ty, scope)?;
        self.visit_impl_items(&item_impl.items, scope)
    }

    fn visit_impl_items(
        &mut self,
        items: &[syn::ImplItem],
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for item in items {
            match item {
                syn::ImplItem::Fn(f) => {
                    self.visit_signature(&f.sig, scope)?;
                    self.visit_block(&f.block, scope)?;
                }
                syn::ImplItem::Const(c) => {
                    self.visit_generics(&c.generics, scope)?;
                    self.visit_type(&c.ty, scope)?;
                    self.visit_expr(&c.expr, scope)?;
                }
                syn::ImplItem::Type(t) => {
                    self.visit_generics(&t.generics, scope)?;
                    self.visit_type(&t.ty, scope)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn visit_trait_items(
        &mut self,
        items: &[syn::TraitItem],
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for item in items {
            match item {
                syn::TraitItem::Fn(f) => {
                    self.visit_signature(&f.sig, scope)?;
                    if let Some(ref blk) = f.default {
                        self.visit_block(blk, scope)?;
                    }
                }
                syn::TraitItem::Const(c) => {
                    self.visit_generics(&c.generics, scope)?;
                    self.visit_type(&c.ty, scope)?;
                    if let Some((_, ref expr)) = c.default {
                        self.visit_expr(expr, scope)?;
                    }
                }
                syn::TraitItem::Type(t) => {
                    self.visit_generics(&t.generics, scope)?;
                    self.visit_type_param_bounds(&t.bounds, scope)?;
                    if let Some((_, ref ty)) = t.default {
                        self.visit_type(ty, scope)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn visit_foreign_items(
        &mut self,
        items: &[syn::ForeignItem],
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for item in items {
            match item {
                syn::ForeignItem::Fn(f) => self.visit_signature(&f.sig, scope)?,
                syn::ForeignItem::Static(s) => self.visit_type(&s.ty, scope)?,
                syn::ForeignItem::Type(t) => self.visit_generics(&t.generics, scope)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn visit_enum_variants(
        &mut self,
        item_enum: &syn::ItemEnum,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for var in &item_enum.variants {
            self.visit_fields(&var.fields, scope)?;
            if let Some((_, ref expr)) = var.discriminant {
                self.visit_expr(expr, scope)?;
            }
        }
        Ok(())
    }

    fn visit_fields(
        &mut self,
        fields: &syn::Fields,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        match fields {
            syn::Fields::Named(n) => self.visit_fields_named(n, scope),
            syn::Fields::Unnamed(u) => {
                for f in &u.unnamed {
                    self.visit_type(&f.ty, scope)?;
                }
                Ok(())
            }
            syn::Fields::Unit => Ok(()),
        }
    }

    fn visit_fields_named(
        &mut self,
        named: &syn::FieldsNamed,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for f in &named.named {
            self.visit_type(&f.ty, scope)?;
        }
        Ok(())
    }

    fn visit_signature(
        &mut self,
        sig: &syn::Signature,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        self.visit_generics(&sig.generics, scope)?;
        for arg in &sig.inputs {
            match arg {
                syn::FnArg::Receiver(r) => self.visit_type(&r.ty, scope)?,
                syn::FnArg::Typed(pt) => self.visit_type(&pt.ty, scope)?,
            }
        }
        self.visit_return_type(&sig.output, scope)
    }

    fn visit_return_type(
        &mut self,
        ret: &syn::ReturnType,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        if let syn::ReturnType::Type(_, ty) = ret {
            self.visit_type(ty, scope)?;
        }
        Ok(())
    }

    fn visit_generics(
        &mut self,
        generics: &syn::Generics,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for param in &generics.params {
            match param {
                syn::GenericParam::Type(tp) => {
                    self.visit_type_param_bounds(&tp.bounds, scope)?;
                    if let Some(ref ty) = tp.default {
                        self.visit_type(ty, scope)?;
                    }
                }
                syn::GenericParam::Const(cp) => {
                    self.visit_type(&cp.ty, scope)?;
                    if let Some(ref expr) = cp.default {
                        self.visit_expr(expr, scope)?;
                    }
                }
                syn::GenericParam::Lifetime(_) => {}
            }
        }
        if let Some(ref wc) = generics.where_clause {
            for pred in &wc.predicates {
                if let syn::WherePredicate::Type(pt) = pred {
                    self.visit_type(&pt.bounded_ty, scope)?;
                    self.visit_type_param_bounds(&pt.bounds, scope)?;
                }
            }
        }
        Ok(())
    }

    fn visit_type_param_bounds(
        &mut self,
        bounds: &syn::punctuated::Punctuated<syn::TypeParamBound, syn::Token![+]>,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for bound in bounds {
            if let syn::TypeParamBound::Trait(tb) = bound {
                self.visit_path(&tb.path, scope)?;
            }
        }
        Ok(())
    }

    fn visit_type(
        &mut self,
        ty: &syn::Type,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        match ty {
            syn::Type::Array(t) => {
                self.visit_type(&t.elem, scope)?;
                self.visit_expr(&t.len, scope)
            }
            syn::Type::Path(t) => {
                self.visit_qself(&t.qself, scope)?;
                self.visit_path(&t.path, scope)
            }
            syn::Type::Reference(t) => self.visit_type(&t.elem, scope),
            syn::Type::Ptr(t) => self.visit_type(&t.elem, scope),
            syn::Type::Slice(t) => self.visit_type(&t.elem, scope),
            syn::Type::Paren(t) => self.visit_type(&t.elem, scope),
            syn::Type::Group(t) => self.visit_type(&t.elem, scope),
            syn::Type::Tuple(t) => self.visit_type_iter(t.elems.iter(), scope),
            syn::Type::BareFn(t) => {
                self.visit_type_iter(t.inputs.iter().map(|i| &i.ty), scope)?;
                self.visit_return_type(&t.output, scope)
            }
            syn::Type::TraitObject(t) => self.visit_type_param_bounds(&t.bounds, scope),
            syn::Type::ImplTrait(t) => self.visit_type_param_bounds(&t.bounds, scope),
            _ => Ok(()),
        }
    }

    fn visit_type_iter<'t, I>(
        &mut self,
        iter: I,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError>
    where
        I: IntoIterator<Item = &'t syn::Type>,
    {
        for ty in iter {
            self.visit_type(ty, scope)?;
        }
        Ok(())
    }

    fn visit_qself(
        &mut self,
        qself: &Option<syn::QSelf>,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        if let Some(qs) = qself {
            self.visit_type(&qs.ty, scope)?;
        }
        Ok(())
    }

    fn visit_path(
        &mut self,
        path: &syn::Path,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for seg in &path.segments {
            match &seg.arguments {
                syn::PathArguments::None => {}
                syn::PathArguments::AngleBracketed(ab) => {
                    self.visit_angle_bracketed_args(ab, scope)?;
                }
                syn::PathArguments::Parenthesized(p) => {
                    self.visit_type_iter(p.inputs.iter(), scope)?;
                    self.visit_return_type(&p.output, scope)?;
                }
            }
        }
        Ok(())
    }

    fn visit_angle_bracketed_args(
        &mut self,
        ab: &syn::AngleBracketedGenericArguments,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for arg in &ab.args {
            match arg {
                syn::GenericArgument::Type(ty) => self.visit_type(ty, scope)?,
                syn::GenericArgument::Const(expr) => self.visit_expr(expr, scope)?,
                syn::GenericArgument::AssocType(a) => {
                    if let Some(ref g) = a.generics {
                        self.visit_angle_bracketed_args(g, scope)?;
                    }
                    self.visit_type(&a.ty, scope)?;
                }
                syn::GenericArgument::AssocConst(a) => {
                    if let Some(ref g) = a.generics {
                        self.visit_angle_bracketed_args(g, scope)?;
                    }
                    self.visit_expr(&a.value, scope)?;
                }
                syn::GenericArgument::Constraint(c) => {
                    if let Some(ref g) = c.generics {
                        self.visit_angle_bracketed_args(g, scope)?;
                    }
                    self.visit_type_param_bounds(&c.bounds, scope)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn visit_pat(
        &mut self,
        pat: &syn::Pat,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        match pat {
            syn::Pat::Type(pt) => {
                self.visit_pat(&pt.pat, scope)?;
                self.visit_type(&pt.ty, scope)
            }
            syn::Pat::Const(pc) => self.visit_block(&pc.block, scope),
            syn::Pat::Path(pp) => {
                self.visit_qself(&pp.qself, scope)?;
                self.visit_path(&pp.path, scope)
            }
            syn::Pat::Paren(p) => self.visit_pat(&p.pat, scope),
            syn::Pat::Reference(r) => self.visit_pat(&r.pat, scope),
            syn::Pat::Ident(i) => match i.subpat {
                Some((_, ref sub)) => self.visit_pat(sub, scope),
                None => Ok(()),
            },
            syn::Pat::Tuple(t) => self.visit_pat_iter(t.elems.iter(), scope),
            syn::Pat::Slice(s) => self.visit_pat_iter(s.elems.iter(), scope),
            syn::Pat::Or(o) => self.visit_pat_iter(o.cases.iter(), scope),
            _ => Ok(()),
        }
    }

    fn visit_pat_iter<'p, I>(
        &mut self,
        iter: I,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError>
    where
        I: IntoIterator<Item = &'p syn::Pat>,
    {
        for p in iter {
            self.visit_pat(p, scope)?;
        }
        Ok(())
    }

    fn visit_block(
        &mut self,
        block: &syn::Block,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        for stmt in &block.stmts {
            match stmt {
                syn::Stmt::Item(it) => self.visit_item(it, scope)?,
                syn::Stmt::Expr(expr, _) => self.visit_expr(expr, scope)?,
                syn::Stmt::Local(local) => {
                    self.visit_pat(&local.pat, scope)?;
                    if let Some(ref init) = local.init {
                        self.visit_expr(&init.expr, scope)?;
                        if let Some((_, ref diverge)) = init.diverge {
                            self.visit_expr(diverge, scope)?;
                        }
                    }
                }
                syn::Stmt::Macro(_) => {}
            }
        }
        Ok(())
    }

    fn visit_expr(
        &mut self,
        expr: &syn::Expr,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        if self.visit_block_or_control_expr(expr, scope)? {
            return Ok(());
        }
        if self.visit_compound_expr(expr, scope)? {
            return Ok(());
        }
        self.visit_unary_expr(expr, scope)
    }

    fn visit_block_or_control_expr(
        &mut self,
        expr: &syn::Expr,
        scope: ModDirScope<'_>,
    ) -> Result<bool, WorkspacePrepError> {
        match expr {
            syn::Expr::Block(e) => self.visit_block(&e.block, scope)?,
            syn::Expr::Unsafe(e) => self.visit_block(&e.block, scope)?,
            syn::Expr::Async(e) => self.visit_block(&e.block, scope)?,
            syn::Expr::Const(e) => self.visit_block(&e.block, scope)?,
            syn::Expr::TryBlock(e) => self.visit_block(&e.block, scope)?,
            syn::Expr::Loop(e) => self.visit_block(&e.body, scope)?,
            syn::Expr::While(e) => {
                self.visit_expr(&e.cond, scope)?;
                self.visit_block(&e.body, scope)?;
            }
            syn::Expr::ForLoop(e) => {
                self.visit_pat(&e.pat, scope)?;
                self.visit_expr(&e.expr, scope)?;
                self.visit_block(&e.body, scope)?;
            }
            syn::Expr::If(e) => self.visit_if_expr(e, scope)?,
            syn::Expr::Match(e) => self.visit_match_expr(e, scope)?,
            syn::Expr::Closure(e) => {
                self.visit_pat_iter(e.inputs.iter(), scope)?;
                self.visit_return_type(&e.output, scope)?;
                self.visit_expr(&e.body, scope)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn visit_if_expr(
        &mut self,
        expr_if: &syn::ExprIf,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        self.visit_expr(&expr_if.cond, scope)?;
        self.visit_block(&expr_if.then_branch, scope)?;
        if let Some((_, ref else_branch)) = expr_if.else_branch {
            self.visit_expr(else_branch, scope)?;
        }
        Ok(())
    }

    fn visit_match_expr(
        &mut self,
        expr_match: &syn::ExprMatch,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        self.visit_expr(&expr_match.expr, scope)?;
        for arm in &expr_match.arms {
            self.visit_pat(&arm.pat, scope)?;
            if let Some((_, ref guard)) = arm.guard {
                self.visit_expr(guard, scope)?;
            }
            self.visit_expr(&arm.body, scope)?;
        }
        Ok(())
    }

    fn visit_compound_expr(
        &mut self,
        expr: &syn::Expr,
        scope: ModDirScope<'_>,
    ) -> Result<bool, WorkspacePrepError> {
        match expr {
            syn::Expr::Array(e) => self.visit_expr_iter(e.elems.iter(), scope)?,
            syn::Expr::Tuple(e) => self.visit_expr_iter(e.elems.iter(), scope)?,
            syn::Expr::Call(e) => {
                self.visit_expr(&e.func, scope)?;
                self.visit_expr_iter(e.args.iter(), scope)?;
            }
            syn::Expr::MethodCall(e) => {
                self.visit_expr(&e.receiver, scope)?;
                if let Some(ref tf) = e.turbofish {
                    self.visit_angle_bracketed_args(tf, scope)?;
                }
                self.visit_expr_iter(e.args.iter(), scope)?;
            }
            syn::Expr::Struct(e) => {
                self.visit_qself(&e.qself, scope)?;
                self.visit_path(&e.path, scope)?;
                self.visit_expr_iter(e.fields.iter().map(|f| &f.expr), scope)?;
                if let Some(ref rest) = e.rest {
                    self.visit_expr(rest, scope)?;
                }
            }
            syn::Expr::Binary(e) => {
                self.visit_expr(&e.left, scope)?;
                self.visit_expr(&e.right, scope)?;
            }
            syn::Expr::Assign(e) => {
                self.visit_expr(&e.left, scope)?;
                self.visit_expr(&e.right, scope)?;
            }
            syn::Expr::Index(e) => {
                self.visit_expr(&e.expr, scope)?;
                self.visit_expr(&e.index, scope)?;
            }
            syn::Expr::Range(e) => {
                self.visit_opt_expr(e.start.as_deref(), scope)?;
                self.visit_opt_expr(e.end.as_deref(), scope)?;
            }
            syn::Expr::Repeat(e) => {
                self.visit_expr(&e.expr, scope)?;
                self.visit_expr(&e.len, scope)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn visit_unary_expr(
        &mut self,
        expr: &syn::Expr,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        match expr {
            syn::Expr::Path(e) => {
                self.visit_qself(&e.qself, scope)?;
                self.visit_path(&e.path, scope)
            }
            syn::Expr::Await(e) => self.visit_expr(&e.base, scope),
            syn::Expr::Break(e) => self.visit_opt_expr(e.expr.as_deref(), scope),
            syn::Expr::Cast(e) => {
                self.visit_expr(&e.expr, scope)?;
                self.visit_type(&e.ty, scope)
            }
            syn::Expr::Field(e) => self.visit_expr(&e.base, scope),
            syn::Expr::Group(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Let(e) => {
                self.visit_pat(&e.pat, scope)?;
                self.visit_expr(&e.expr, scope)
            }
            syn::Expr::Paren(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::RawAddr(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Reference(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Return(e) => self.visit_opt_expr(e.expr.as_deref(), scope),
            syn::Expr::Try(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Unary(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Yield(e) => self.visit_opt_expr(e.expr.as_deref(), scope),
            _ => Ok(()),
        }
    }

    fn visit_opt_expr(
        &mut self,
        expr: Option<&syn::Expr>,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        if let Some(e) = expr {
            self.visit_expr(e, scope)?;
        }
        Ok(())
    }

    fn visit_expr_iter<'e, I>(
        &mut self,
        iter: I,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError>
    where
        I: IntoIterator<Item = &'e syn::Expr>,
    {
        for e in iter {
            self.visit_expr(e, scope)?;
        }
        Ok(())
    }

    fn visit_mod(
        &mut self,
        item_mod: &syn::ItemMod,
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        let sp = item_mod.mod_token.span.start();
        self.visited_mod_spans.insert((sp.line, sp.column));
        let mod_name = ident_unraw(&item_mod.ident);
        let label = format!("{}::mod {mod_name} #[path]", self.source_file.display());
        let is_inline = item_mod.content.is_some();
        let path_attrs = extract_mod_path_attr_values(&item_mod.attrs, &label)?;
        let unconditional = self.validate_mod_paths(
            &path_attrs.unconditional,
            scope.attr_base,
            &label,
            is_inline,
        )?;
        let conditional =
            self.validate_mod_paths(&path_attrs.conditional, scope.attr_base, &label, is_inline)?;
        let Some((_, ref inline_items)) = item_mod.content else {
            if unconditional.is_empty() {
                self.record_default_out_of_line_mods(scope.inline_child_base, &mod_name);
            }
            for resolved in unconditional.into_iter().chain(conditional) {
                if resolved.is_file() {
                    self.extra_files.push(resolved.clone());
                    self.discovered_mods.push((resolved, true));
                }
            }
            return Ok(());
        };
        let mut candidate_dirs = BTreeSet::new();
        if unconditional.is_empty() {
            candidate_dirs.insert(scope.inline_child_base.join(&mod_name));
        }
        candidate_dirs.extend(unconditional);
        candidate_dirs.extend(conditional);
        for dir in candidate_dirs {
            let child_scope = ModDirScope {
                attr_base: &dir,
                inline_child_base: &dir,
            };
            self.visit_items(inline_items, child_scope)?;
        }
        Ok(())
    }

    fn record_default_out_of_line_mods(&mut self, inline_child_base: &Path, mod_name: &str) {
        let direct = inline_child_base.join(format!("{mod_name}.rs"));
        if direct.starts_with(self.crate_dir) && direct.is_file() {
            self.discovered_mods.push((direct, false));
        }
        let nested = inline_child_base.join(mod_name).join("mod.rs");
        if nested.starts_with(self.crate_dir) && nested.is_file() {
            self.discovered_mods.push((nested, true));
        }
    }

    fn validate_mod_paths(
        &self,
        raw_paths: &[String],
        attr_base: &Path,
        label: &str,
        is_inline: bool,
    ) -> Result<Vec<PathBuf>, WorkspacePrepError> {
        let mut out = Vec::with_capacity(raw_paths.len());
        for custom_rel in raw_paths {
            let resolved = validate_path_within_workspace(
                attr_base,
                custom_rel,
                self.crate_dir,
                label,
                false,
            )?;
            if !resolved.starts_with(self.ws_root) {
                return Err(WorkspacePrepError::escape(
                    custom_rel,
                    format!(
                        "`{label}` escapes workspace root {}",
                        self.ws_root.display()
                    ),
                ));
            }
            reject_excluded_dir_path(self.crate_dir, &resolved, label, is_inline)?;
            out.push(resolved);
        }
        Ok(out)
    }
}
