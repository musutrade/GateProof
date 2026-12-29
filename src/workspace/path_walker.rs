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
    pub(super) error: Option<WorkspacePrepError>,
}

impl PathAttrWalker<'_> {
    pub(super) fn walk_items(
        &mut self,
        items: &[syn::Item],
        scope: ModDirScope<'_>,
    ) -> Result<(), WorkspacePrepError> {
        self.visit_items(items, scope);
        match self.error.take() {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    fn visit_items(&mut self, items: &[syn::Item], scope: ModDirScope<'_>) {
        for item in items {
            if self.error.is_some() {
                return;
            }
            self.visit_item(item, scope);
        }
    }

    fn visit_item(&mut self, item: &syn::Item, scope: ModDirScope<'_>) {
        match item {
            syn::Item::Mod(m) => self.visit_mod(m, scope),
            syn::Item::Fn(f) => {
                self.visit_signature(&f.sig, scope);
                self.visit_block(&f.block, scope);
            }
            syn::Item::Const(c) => {
                self.visit_generics(&c.generics, scope);
                self.visit_type(&c.ty, scope);
                self.visit_expr(&c.expr, scope);
            }
            syn::Item::Static(s) => {
                self.visit_type(&s.ty, scope);
                self.visit_expr(&s.expr, scope);
            }
            syn::Item::Type(t) => {
                self.visit_generics(&t.generics, scope);
                self.visit_type(&t.ty, scope);
            }
            _ => self.visit_adt_item(item, scope),
        }
    }

    fn visit_adt_item(&mut self, item: &syn::Item, scope: ModDirScope<'_>) {
        match item {
            syn::Item::Struct(s) => {
                self.visit_generics(&s.generics, scope);
                self.visit_fields(&s.fields, scope);
            }
            syn::Item::Union(u) => {
                self.visit_generics(&u.generics, scope);
                self.visit_fields_named(&u.fields, scope);
            }
            syn::Item::Enum(e) => {
                self.visit_generics(&e.generics, scope);
                self.visit_enum_variants(e, scope);
            }
            syn::Item::Impl(i) => self.visit_item_impl(i, scope),
            _ => self.visit_trait_or_foreign_item(item, scope),
        }
    }

    fn visit_trait_or_foreign_item(&mut self, item: &syn::Item, scope: ModDirScope<'_>) {
        match item {
            syn::Item::Trait(t) => {
                self.visit_generics(&t.generics, scope);
                self.visit_type_param_bounds(&t.supertraits, scope);
                self.visit_trait_items(&t.items, scope);
            }
            syn::Item::TraitAlias(ta) => {
                self.visit_generics(&ta.generics, scope);
                self.visit_type_param_bounds(&ta.bounds, scope);
            }
            syn::Item::ForeignMod(fm) => self.visit_foreign_items(&fm.items, scope),
            _ => {}
        }
    }

    fn visit_item_impl(&mut self, item_impl: &syn::ItemImpl, scope: ModDirScope<'_>) {
        self.visit_generics(&item_impl.generics, scope);
        if let Some((_, ref path, _)) = item_impl.trait_ {
            self.visit_path(path, scope);
        }
        self.visit_type(&item_impl.self_ty, scope);
        self.visit_impl_items(&item_impl.items, scope);
    }

    fn visit_impl_items(&mut self, items: &[syn::ImplItem], scope: ModDirScope<'_>) {
        for item in items {
            self.visit_impl_item(item, scope);
        }
    }

    fn visit_impl_item(&mut self, item: &syn::ImplItem, scope: ModDirScope<'_>) {
        match item {
            syn::ImplItem::Fn(f) => {
                self.visit_signature(&f.sig, scope);
                self.visit_block(&f.block, scope);
            }
            syn::ImplItem::Const(c) => {
                self.visit_generics(&c.generics, scope);
                self.visit_type(&c.ty, scope);
                self.visit_expr(&c.expr, scope);
            }
            syn::ImplItem::Type(t) => {
                self.visit_generics(&t.generics, scope);
                self.visit_type(&t.ty, scope);
            }
            _ => {}
        }
    }

    fn visit_trait_items(&mut self, items: &[syn::TraitItem], scope: ModDirScope<'_>) {
        for item in items {
            self.visit_trait_item(item, scope);
        }
    }

    fn visit_trait_item(&mut self, item: &syn::TraitItem, scope: ModDirScope<'_>) {
        match item {
            syn::TraitItem::Fn(f) => {
                self.visit_signature(&f.sig, scope);
                self.visit_opt_block(f.default.as_ref(), scope);
            }
            syn::TraitItem::Const(c) => {
                self.visit_generics(&c.generics, scope);
                self.visit_type(&c.ty, scope);
                self.visit_opt_expr(c.default.as_ref().map(|(_, e)| e), scope);
            }
            syn::TraitItem::Type(t) => {
                self.visit_generics(&t.generics, scope);
                self.visit_type_param_bounds(&t.bounds, scope);
                self.visit_opt_type(t.default.as_ref().map(|(_, ty)| ty), scope);
            }
            _ => {}
        }
    }

    fn visit_foreign_items(&mut self, items: &[syn::ForeignItem], scope: ModDirScope<'_>) {
        for item in items {
            self.visit_foreign_item(item, scope);
        }
    }

    fn visit_foreign_item(&mut self, item: &syn::ForeignItem, scope: ModDirScope<'_>) {
        match item {
            syn::ForeignItem::Fn(f) => self.visit_signature(&f.sig, scope),
            syn::ForeignItem::Static(s) => self.visit_type(&s.ty, scope),
            syn::ForeignItem::Type(t) => self.visit_generics(&t.generics, scope),
            _ => {}
        }
    }

    fn visit_enum_variants(&mut self, item_enum: &syn::ItemEnum, scope: ModDirScope<'_>) {
        for var in &item_enum.variants {
            self.visit_fields(&var.fields, scope);
            self.visit_opt_expr(var.discriminant.as_ref().map(|(_, e)| e), scope);
        }
    }

    fn visit_fields(&mut self, fields: &syn::Fields, scope: ModDirScope<'_>) {
        match fields {
            syn::Fields::Named(n) => self.visit_fields_named(n, scope),
            syn::Fields::Unnamed(u) => self.visit_type_iter(u.unnamed.iter().map(|f| &f.ty), scope),
            syn::Fields::Unit => {}
        }
    }

    fn visit_fields_named(&mut self, named: &syn::FieldsNamed, scope: ModDirScope<'_>) {
        self.visit_type_iter(named.named.iter().map(|f| &f.ty), scope);
    }

    fn visit_signature(&mut self, sig: &syn::Signature, scope: ModDirScope<'_>) {
        self.visit_generics(&sig.generics, scope);
        for arg in &sig.inputs {
            match arg {
                syn::FnArg::Receiver(r) => self.visit_type(&r.ty, scope),
                syn::FnArg::Typed(pt) => self.visit_type(&pt.ty, scope),
            }
        }
        self.visit_return_type(&sig.output, scope);
    }

    fn visit_return_type(&mut self, ret: &syn::ReturnType, scope: ModDirScope<'_>) {
        if let syn::ReturnType::Type(_, ty) = ret {
            self.visit_type(ty, scope);
        }
    }

    fn visit_generics(&mut self, generics: &syn::Generics, scope: ModDirScope<'_>) {
        for param in &generics.params {
            self.visit_generic_param(param, scope);
        }
        if let Some(ref wc) = generics.where_clause {
            self.visit_where_clause(wc, scope);
        }
    }

    fn visit_generic_param(&mut self, param: &syn::GenericParam, scope: ModDirScope<'_>) {
        match param {
            syn::GenericParam::Type(tp) => {
                self.visit_type_param_bounds(&tp.bounds, scope);
                self.visit_opt_type(tp.default.as_ref(), scope);
            }
            syn::GenericParam::Const(cp) => {
                self.visit_type(&cp.ty, scope);
                self.visit_opt_expr(cp.default.as_ref(), scope);
            }
            syn::GenericParam::Lifetime(_) => {}
        }
    }

    fn visit_where_clause(&mut self, wc: &syn::WhereClause, scope: ModDirScope<'_>) {
        for pred in &wc.predicates {
            if let syn::WherePredicate::Type(pt) = pred {
                self.visit_type(&pt.bounded_ty, scope);
                self.visit_type_param_bounds(&pt.bounds, scope);
            }
        }
    }

    fn visit_type_param_bounds(
        &mut self,
        bounds: &syn::punctuated::Punctuated<syn::TypeParamBound, syn::Token![+]>,
        scope: ModDirScope<'_>,
    ) {
        for bound in bounds {
            if let syn::TypeParamBound::Trait(tb) = bound {
                self.visit_path(&tb.path, scope);
            }
        }
    }

    fn visit_type(&mut self, ty: &syn::Type, scope: ModDirScope<'_>) {
        match ty {
            syn::Type::Array(t) => {
                self.visit_type(&t.elem, scope);
                self.visit_expr(&t.len, scope);
            }
            syn::Type::Path(t) => {
                self.visit_qself(&t.qself, scope);
                self.visit_path(&t.path, scope);
            }
            syn::Type::Tuple(t) => self.visit_type_iter(t.elems.iter(), scope),
            syn::Type::BareFn(t) => {
                self.visit_type_iter(t.inputs.iter().map(|i| &i.ty), scope);
                self.visit_return_type(&t.output, scope);
            }
            syn::Type::TraitObject(t) => self.visit_type_param_bounds(&t.bounds, scope),
            syn::Type::ImplTrait(t) => self.visit_type_param_bounds(&t.bounds, scope),
            _ => self.visit_wrapper_type(ty, scope),
        }
    }

    fn visit_wrapper_type(&mut self, ty: &syn::Type, scope: ModDirScope<'_>) {
        match ty {
            syn::Type::Reference(t) => self.visit_type(&t.elem, scope),
            syn::Type::Ptr(t) => self.visit_type(&t.elem, scope),
            syn::Type::Slice(t) => self.visit_type(&t.elem, scope),
            syn::Type::Paren(t) => self.visit_type(&t.elem, scope),
            syn::Type::Group(t) => self.visit_type(&t.elem, scope),
            _ => {}
        }
    }

    fn visit_opt_type(&mut self, ty: Option<&syn::Type>, scope: ModDirScope<'_>) {
        if let Some(t) = ty {
            self.visit_type(t, scope);
        }
    }

    fn visit_type_iter<'t, I>(&mut self, iter: I, scope: ModDirScope<'_>)
    where
        I: IntoIterator<Item = &'t syn::Type>,
    {
        for ty in iter {
            self.visit_type(ty, scope);
        }
    }

    fn visit_qself(&mut self, qself: &Option<syn::QSelf>, scope: ModDirScope<'_>) {
        if let Some(qs) = qself {
            self.visit_type(&qs.ty, scope);
        }
    }

    fn visit_path(&mut self, path: &syn::Path, scope: ModDirScope<'_>) {
        for seg in &path.segments {
            self.visit_path_arguments(&seg.arguments, scope);
        }
    }

    fn visit_path_arguments(&mut self, args: &syn::PathArguments, scope: ModDirScope<'_>) {
        match args {
            syn::PathArguments::None => {}
            syn::PathArguments::AngleBracketed(ab) => {
                self.visit_angle_bracketed_args(ab, scope);
            }
            syn::PathArguments::Parenthesized(p) => {
                self.visit_type_iter(p.inputs.iter(), scope);
                self.visit_return_type(&p.output, scope);
            }
        }
    }

    fn visit_opt_angle_bracketed_args(
        &mut self,
        ab: Option<&syn::AngleBracketedGenericArguments>,
        scope: ModDirScope<'_>,
    ) {
        if let Some(args) = ab {
            self.visit_angle_bracketed_args(args, scope);
        }
    }

    fn visit_angle_bracketed_args(
        &mut self,
        ab: &syn::AngleBracketedGenericArguments,
        scope: ModDirScope<'_>,
    ) {
        for arg in &ab.args {
            self.visit_generic_arg(arg, scope);
        }
    }

    fn visit_generic_arg(&mut self, arg: &syn::GenericArgument, scope: ModDirScope<'_>) {
        match arg {
            syn::GenericArgument::Type(ty) => self.visit_type(ty, scope),
            syn::GenericArgument::Const(expr) => self.visit_expr(expr, scope),
            syn::GenericArgument::AssocType(a) => {
                self.visit_opt_angle_bracketed_args(a.generics.as_ref(), scope);
                self.visit_type(&a.ty, scope);
            }
            syn::GenericArgument::AssocConst(a) => {
                self.visit_opt_angle_bracketed_args(a.generics.as_ref(), scope);
                self.visit_expr(&a.value, scope);
            }
            syn::GenericArgument::Constraint(c) => {
                self.visit_opt_angle_bracketed_args(c.generics.as_ref(), scope);
                self.visit_type_param_bounds(&c.bounds, scope);
            }
            _ => {}
        }
    }

    fn visit_pat(&mut self, pat: &syn::Pat, scope: ModDirScope<'_>) {
        match pat {
            syn::Pat::Type(pt) => {
                self.visit_pat(&pt.pat, scope);
                self.visit_type(&pt.ty, scope);
            }
            syn::Pat::Const(pc) => self.visit_block(&pc.block, scope),
            syn::Pat::Path(pp) => {
                self.visit_qself(&pp.qself, scope);
                self.visit_path(&pp.path, scope);
            }
            syn::Pat::Paren(p) => self.visit_pat(&p.pat, scope),
            syn::Pat::Reference(r) => self.visit_pat(&r.pat, scope),
            _ => self.visit_compound_pat(pat, scope),
        }
    }

    fn visit_compound_pat(&mut self, pat: &syn::Pat, scope: ModDirScope<'_>) {
        match pat {
            syn::Pat::Ident(i) => {
                if let Some((_, ref sub)) = i.subpat {
                    self.visit_pat(sub, scope);
                }
            }
            syn::Pat::Tuple(t) => self.visit_pat_iter(t.elems.iter(), scope),
            syn::Pat::Slice(s) => self.visit_pat_iter(s.elems.iter(), scope),
            syn::Pat::Or(o) => self.visit_pat_iter(o.cases.iter(), scope),
            _ => {}
        }
    }

    fn visit_pat_iter<'p, I>(&mut self, iter: I, scope: ModDirScope<'_>)
    where
        I: IntoIterator<Item = &'p syn::Pat>,
    {
        for p in iter {
            self.visit_pat(p, scope);
        }
    }

    fn visit_opt_block(&mut self, block: Option<&syn::Block>, scope: ModDirScope<'_>) {
        if let Some(blk) = block {
            self.visit_block(blk, scope);
        }
    }

    fn visit_block(&mut self, block: &syn::Block, scope: ModDirScope<'_>) {
        for stmt in &block.stmts {
            self.visit_stmt(stmt, scope);
        }
    }

    fn visit_stmt(&mut self, stmt: &syn::Stmt, scope: ModDirScope<'_>) {
        match stmt {
            syn::Stmt::Item(it) => self.visit_item(it, scope),
            syn::Stmt::Expr(expr, _) => self.visit_expr(expr, scope),
            syn::Stmt::Local(local) => self.visit_local_stmt(local, scope),
            syn::Stmt::Macro(_) => {}
        }
    }

    fn visit_local_stmt(&mut self, local: &syn::Local, scope: ModDirScope<'_>) {
        self.visit_pat(&local.pat, scope);
        if let Some(ref init) = local.init {
            self.visit_expr(&init.expr, scope);
            self.visit_opt_expr(init.diverge.as_ref().map(|(_, e)| e.as_ref()), scope);
        }
    }

    fn visit_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) {
        if self.visit_block_like_expr(expr, scope) || self.visit_control_expr(expr, scope) {
            return;
        }
        if self.visit_collection_expr(expr, scope) || self.visit_binary_expr(expr, scope) {
            return;
        }
        self.visit_unary_expr(expr, scope);
    }

    fn visit_block_like_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) -> bool {
        match expr {
            syn::Expr::Block(e) => self.visit_block(&e.block, scope),
            syn::Expr::Unsafe(e) => self.visit_block(&e.block, scope),
            syn::Expr::Async(e) => self.visit_block(&e.block, scope),
            syn::Expr::Const(e) => self.visit_block(&e.block, scope),
            syn::Expr::TryBlock(e) => self.visit_block(&e.block, scope),
            _ => return false,
        }
        true
    }

    fn visit_control_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) -> bool {
        match expr {
            syn::Expr::Loop(e) => self.visit_block(&e.body, scope),
            syn::Expr::While(e) => {
                self.visit_expr(&e.cond, scope);
                self.visit_block(&e.body, scope);
            }
            syn::Expr::ForLoop(e) => {
                self.visit_pat(&e.pat, scope);
                self.visit_expr(&e.expr, scope);
                self.visit_block(&e.body, scope);
            }
            syn::Expr::If(e) => self.visit_if_expr(e, scope),
            syn::Expr::Match(e) => self.visit_match_expr(e, scope),
            syn::Expr::Closure(e) => {
                self.visit_pat_iter(e.inputs.iter(), scope);
                self.visit_return_type(&e.output, scope);
                self.visit_expr(&e.body, scope);
            }
            _ => return false,
        }
        true
    }

    fn visit_if_expr(&mut self, expr_if: &syn::ExprIf, scope: ModDirScope<'_>) {
        self.visit_expr(&expr_if.cond, scope);
        self.visit_block(&expr_if.then_branch, scope);
        self.visit_opt_expr(expr_if.else_branch.as_ref().map(|(_, e)| e.as_ref()), scope);
    }

    fn visit_match_expr(&mut self, expr_match: &syn::ExprMatch, scope: ModDirScope<'_>) {
        self.visit_expr(&expr_match.expr, scope);
        for arm in &expr_match.arms {
            self.visit_pat(&arm.pat, scope);
            self.visit_opt_expr(arm.guard.as_ref().map(|(_, e)| e.as_ref()), scope);
            self.visit_expr(&arm.body, scope);
        }
    }

    fn visit_collection_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) -> bool {
        match expr {
            syn::Expr::Array(e) => self.visit_expr_iter(e.elems.iter(), scope),
            syn::Expr::Tuple(e) => self.visit_expr_iter(e.elems.iter(), scope),
            syn::Expr::Call(e) => {
                self.visit_expr(&e.func, scope);
                self.visit_expr_iter(e.args.iter(), scope);
            }
            syn::Expr::MethodCall(e) => {
                self.visit_expr(&e.receiver, scope);
                self.visit_opt_angle_bracketed_args(e.turbofish.as_ref(), scope);
                self.visit_expr_iter(e.args.iter(), scope);
            }
            syn::Expr::Struct(e) => {
                self.visit_qself(&e.qself, scope);
                self.visit_path(&e.path, scope);
                self.visit_expr_iter(e.fields.iter().map(|f| &f.expr), scope);
                self.visit_opt_expr(e.rest.as_deref(), scope);
            }
            _ => return false,
        }
        true
    }

    fn visit_binary_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) -> bool {
        match expr {
            syn::Expr::Binary(e) => {
                self.visit_expr(&e.left, scope);
                self.visit_expr(&e.right, scope);
            }
            syn::Expr::Assign(e) => {
                self.visit_expr(&e.left, scope);
                self.visit_expr(&e.right, scope);
            }
            syn::Expr::Index(e) => {
                self.visit_expr(&e.expr, scope);
                self.visit_expr(&e.index, scope);
            }
            syn::Expr::Range(e) => {
                self.visit_opt_expr(e.start.as_deref(), scope);
                self.visit_opt_expr(e.end.as_deref(), scope);
            }
            syn::Expr::Repeat(e) => {
                self.visit_expr(&e.expr, scope);
                self.visit_expr(&e.len, scope);
            }
            _ => return false,
        }
        true
    }

    fn visit_unary_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) {
        if self.visit_unary_access_expr(expr, scope) || self.visit_unary_wrap_expr(expr, scope) {
            return;
        }
        self.visit_jump_expr(expr, scope);
    }

    fn visit_unary_access_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) -> bool {
        match expr {
            syn::Expr::Path(e) => {
                self.visit_qself(&e.qself, scope);
                self.visit_path(&e.path, scope);
            }
            syn::Expr::Await(e) => self.visit_expr(&e.base, scope),
            syn::Expr::Cast(e) => {
                self.visit_expr(&e.expr, scope);
                self.visit_type(&e.ty, scope);
            }
            syn::Expr::Field(e) => self.visit_expr(&e.base, scope),
            syn::Expr::Let(e) => {
                self.visit_pat(&e.pat, scope);
                self.visit_expr(&e.expr, scope);
            }
            _ => return false,
        }
        true
    }

    fn visit_unary_wrap_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) -> bool {
        match expr {
            syn::Expr::Group(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Paren(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::RawAddr(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Reference(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Try(e) => self.visit_expr(&e.expr, scope),
            syn::Expr::Unary(e) => self.visit_expr(&e.expr, scope),
            _ => return false,
        }
        true
    }

    fn visit_jump_expr(&mut self, expr: &syn::Expr, scope: ModDirScope<'_>) {
        match expr {
            syn::Expr::Break(e) => self.visit_opt_expr(e.expr.as_deref(), scope),
            syn::Expr::Return(e) => self.visit_opt_expr(e.expr.as_deref(), scope),
            syn::Expr::Yield(e) => self.visit_opt_expr(e.expr.as_deref(), scope),
            _ => {}
        }
    }

    fn visit_opt_expr(&mut self, expr: Option<&syn::Expr>, scope: ModDirScope<'_>) {
        if let Some(e) = expr {
            self.visit_expr(e, scope);
        }
    }

    fn visit_expr_iter<'e, I>(&mut self, iter: I, scope: ModDirScope<'_>)
    where
        I: IntoIterator<Item = &'e syn::Expr>,
    {
        for e in iter {
            self.visit_expr(e, scope);
        }
    }

    fn visit_mod(&mut self, item_mod: &syn::ItemMod, scope: ModDirScope<'_>) {
        if self.error.is_some() {
            return;
        }
        if let Err(err) = self.visit_mod_checked(item_mod, scope) {
            self.error = Some(err);
        }
    }

    fn visit_mod_checked(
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
        match item_mod.content {
            None => self.visit_out_of_line_mod(
                scope.inline_child_base,
                &mod_name,
                unconditional,
                conditional,
            ),
            Some((_, ref inline_items)) => self.visit_inline_mod(
                scope.inline_child_base,
                &mod_name,
                inline_items,
                unconditional,
                conditional,
            ),
        }
        Ok(())
    }

    fn visit_out_of_line_mod(
        &mut self,
        inline_child_base: &Path,
        mod_name: &str,
        unconditional: Vec<PathBuf>,
        conditional: Vec<PathBuf>,
    ) {
        if unconditional.is_empty() {
            self.record_default_out_of_line_mods(inline_child_base, mod_name);
        }
        for resolved in unconditional.into_iter().chain(conditional) {
            if resolved.is_file() {
                self.extra_files.push(resolved.clone());
                self.discovered_mods.push((resolved, true));
            }
        }
    }

    fn visit_inline_mod(
        &mut self,
        inline_child_base: &Path,
        mod_name: &str,
        inline_items: &[syn::Item],
        unconditional: Vec<PathBuf>,
        conditional: Vec<PathBuf>,
    ) {
        let mut candidate_dirs = BTreeSet::new();
        if unconditional.is_empty() {
            candidate_dirs.insert(inline_child_base.join(mod_name));
        }
        candidate_dirs.extend(unconditional);
        candidate_dirs.extend(conditional);
        for dir in candidate_dirs {
            let child_scope = ModDirScope {
                attr_base: &dir,
                inline_child_base: &dir,
            };
            self.visit_items(inline_items, child_scope);
        }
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
            out.push(self.validate_single_mod_path(custom_rel, attr_base, label, is_inline)?);
        }
        Ok(out)
    }

    fn validate_single_mod_path(
        &self,
        custom_rel: &str,
        attr_base: &Path,
        label: &str,
        is_inline: bool,
    ) -> Result<PathBuf, WorkspacePrepError> {
        let resolved =
            validate_path_within_workspace(attr_base, custom_rel, self.crate_dir, label, false)?;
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
        Ok(resolved)
    }
}
