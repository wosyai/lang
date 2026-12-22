use super::*;

#[derive(Default)]
pub(in crate::scalar) struct SemanticModuleIndex {
    rows: BTreeMap<SemanticModuleId, Option<usize>>,
    symbols: HashMap<SourceIdentity, HashMap<ByteSpan, Option<SemanticSymbolId>>>,
    functions: BTreeMap<SemanticBodyId, Option<(usize, usize)>>,
}

impl SemanticModuleIndex {
    pub(in crate::scalar) fn new(project: &ScalarProject) -> Self {
        let mut rows = BTreeMap::new();
        for (ordinal, module) in project.modules.iter().enumerate() {
            rows.entry(SemanticModuleId::from(&module.source))
                .and_modify(|row| *row = None)
                .or_insert(Some(ordinal));
        }
        let mut symbols = HashMap::new();
        let mut functions = BTreeMap::new();
        for (module_index, module) in project.modules.iter().enumerate() {
            let id = SemanticModuleId::from(&module.source);
            if !rows.get(&id).is_some_and(Option::is_some) {
                continue;
            }
            let mut names = HashMap::new();
            let mut add = |span, name: &str, kind| {
                names.entry(span)
                    .and_modify(|old| *old = None)
                    .or_insert_with(|| Some(SemanticSymbolId { module: id.clone(), kind, name: name.to_owned() }));
            };
            for (item_index, item) in module.items.iter().enumerate() {
                match item {
                    ScalarItem::Function(f) => {
                        add(f.name_span, &f.name, SemanticSymbolKind::Function);
                        let address = SemanticBodyId { module: id.clone(), name: f.name.clone() };
                        functions.entry(address).and_modify(|row| *row = None)
                            .or_insert(Some((module_index, item_index)));
                    }
                    ScalarItem::Binding(b) => {
                        if b.receivers.is_empty() {
                            add(b.name_span, &b.name, SemanticSymbolKind::Value);
                        } else {
                            for r in &b.receivers {
                                add(r.name_span, &r.name, SemanticSymbolKind::Value);
                            }
                        }
                    }
                    ScalarItem::Extern(e) => {
                        for f in &e.functions {
                            add(f.name_span, &f.name, SemanticSymbolKind::External { binding: e.binding.clone() });
                        }
                    }
                    _ => {}
                }
            }
            for (name, (span, _)) in &module.inferred_storage {
                add(*span, name, SemanticSymbolKind::Value);
            }
            symbols.insert(module.source.clone(), names);
        }
        Self { rows, symbols, functions }
    }

    pub(super) fn symbol(&self, source: &SourceIdentity, span: ByteSpan) -> Option<&SemanticSymbolId> {
        self.symbols.get(source)?.get(&span).and_then(Option::as_ref)

    }

    pub(in crate::scalar) fn indexed_function<'a>(&self, project: &'a ScalarProject, id: &SemanticBodyId) -> Option<&'a ScalarFunction> {
        let (module, item) = self.functions.get(id).copied().flatten()?;
        let ScalarItem::Function(function) = &project.modules[module].items[item] else { return None; };
        Some(function)
    }

    fn function_slot(&self, id: &SemanticBodyId) -> SemanticLookup<(usize, usize)> {
        match self.rows.get(&id.module) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(_)) => match self.functions.get(id) {
                Some(Some(slot)) => SemanticLookup::Found(*slot),
                Some(None) => SemanticLookup::Unavailable,
                None => SemanticLookup::Absent,
            },
        }
    }

    pub(in crate::scalar) fn template_id(
        &self, project: &ScalarProject, id: &SemanticBodyId, declaration: &ScalarFunction,
    ) -> Option<SemanticTemplateId> {
        Some(SemanticTemplateId {
            function: id.clone(),
            generic_arity: declaration.generic_parameters.len(),
            signature: self.resolve_bound_type(project, &declaration.signature, &declaration.generic_parameters)?,
        })
    }

    pub(in crate::scalar) fn module<'a>(
        &self, project: &'a ScalarProject, id: &SemanticModuleId,
    ) -> SemanticLookup<&'a ScalarModule> {
        match self.rows.get(id) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(ordinal)) => SemanticLookup::Found(&project.modules[*ordinal]),
        }
    }

    pub(in crate::scalar) fn namespace_target(
        &self, project: &ScalarProject, id: &SemanticModuleId, name: &str,
    ) -> SemanticLookup<SemanticModuleId> {
        let module = match self.module(project, id) {
            SemanticLookup::Found(module) => module,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        let mut rows = module.namespace_bindings.iter().filter(|row| row.binding == name);
        let Some(first) = rows.next() else { return SemanticLookup::Absent; };
        let target = SemanticModuleId::from(&first.target);
        if rows.next().is_some() {
            return SemanticLookup::Unavailable;
        }
        match self.module(project, &target) {
            SemanticLookup::Found(actual) if actual.source == first.target => SemanticLookup::Found(target),
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            _ => SemanticLookup::Unavailable,
        }
    }

    pub(in crate::scalar) fn initialization<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults, module: &SemanticModuleId,
    ) -> SemanticInitializationRead<'a> {
        let result = match self.rows.get(module) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(ordinal)) => {
                match calls.initialization_region(*ordinal) {
                    Some(region) => match &region.detail {
                        control::ModuleInitializationDetail::Occurrences(topology) =>
                            SemanticLookup::Found(SemanticInitialization {
                                module: module.clone(), region, topology, symbols: self, project,
                            }),
                        control::ModuleInitializationDetail::DispatchOnly => SemanticLookup::Unavailable,
                    },
                    None => SemanticLookup::Unavailable,
                }
            }
        };
        SemanticInitializationRead { query: SemanticQuery::ModuleInitialization(module.clone()), result }
    }

    pub(in crate::scalar) fn member(
        &self, project: &ScalarProject, module: &SemanticModuleId, name: &str,
    ) -> SemanticRead<SemanticType> {
        let result = match self.rows.get(module) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(index)) => match project.modules[*index].members.get(name) {
                None => SemanticLookup::Absent,
                Some(ty) => match self.resolved_type(project, ty) {
                    Some(ty) => SemanticLookup::Found(ty),
                    None => SemanticLookup::Unavailable,
                },
            },
        };
        SemanticRead {
            query: SemanticQuery::ModuleMember { module: module.clone(), name: name.to_owned() },
            result,
        }
    }

    /// Callable storage roots are not module exports. Use the exact
    /// symbols of declared receivers and inferred initializer storage,
    /// including private names and secondary output receivers.
    pub(in crate::scalar) fn package_callable_bindings(
        &self, project: &ScalarProject, project_id: &str, package_id: &str,
    ) -> SemanticLookup<Vec<(SemanticSymbolId, SemanticType)>> {
        let mut selected = BTreeMap::new();
        for module in project.modules.iter().filter(|module|
            module.source.project == project_id && module.source.package == package_id)
        {
            if self.exact_source(project, &module.source).is_none() { return SemanticLookup::AmbiguousModule; }
            let mut record = |span: ByteSpan, ty: &ScalarType| {
                if !matches!(ty, ScalarType::Callable { .. }) { return Some(()); }
                let symbol = self.symbol(&module.source, span)?;
                let ty = self.resolved_type(project, ty)?;
                if symbol.kind != SemanticSymbolKind::Value || !matches!(ty, SemanticType::Callable { .. }) {
                    return None;
                }
                selected.insert(symbol.clone(), ty).is_none().then_some(())
            };
            for item in &module.items {
                let ScalarItem::Binding(binding) = item else { continue; };
                if binding.receivers.is_empty() {
                    if record(binding.name_span, &binding.declared_type).is_none() {
                        return SemanticLookup::Unavailable;
                    }
                } else {
                    for receiver in &binding.receivers {
                        if record(receiver.name_span, &receiver.ty).is_none() { return SemanticLookup::Unavailable; }
                    }
                }
            }
            for (span, ty) in module.inferred_storage.values() {
                if record(*span, ty).is_none() { return SemanticLookup::Unavailable; }
            }
        }
        SemanticLookup::Found(selected.into_iter().collect())
    }

    pub(in crate::scalar) fn body<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticLookup<SemanticBody<'a>> {
        let (module, item) = match self.function_slot(id) {
            SemanticLookup::Found(slot) => slot,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        let source = &project.modules[module];
        let ScalarItem::Function(declaration) = &source.items[item] else { return SemanticLookup::Unavailable; };
        if !declaration.overload_arms.is_empty() {
            return SemanticLookup::Unavailable;
        }
        let Some(prepared) = calls.function_body(module, item, None) else {
            return SemanticLookup::Unavailable;
        };
        let template = self.template_id(project, id, declaration);
        SemanticLookup::Found(SemanticBody { id: id.clone(), declaration, provenance: &source.source, prepared, template, symbols: self, project })
    }

    pub(in crate::scalar) fn templates<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticTemplateRead<'a> {
        let result = self.lookup_templates(project, calls, id);
        SemanticTemplateRead { query: SemanticQuery::CallableTemplates(id.clone()), result }
    }

    fn lookup_templates<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticLookup<Vec<SemanticTemplate<'a>>> {
        let (module, item) = match self.function_slot(id) {
            SemanticLookup::Found(slot) => slot,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        let source = &project.modules[module];
        let ScalarItem::Function(declaration) = &source.items[item] else { return SemanticLookup::Unavailable; };
        let declarations: Vec<_> = if declaration.overload_arms.is_empty() {
            vec![(None, declaration)]
        } else {
            declaration.overload_arms.iter().enumerate().map(|(i, arm)| (Some(i), arm)).collect()
        };
        let mut templates: Vec<SemanticTemplate<'_>> = Vec::with_capacity(declarations.len());
        for (arm, declaration) in declarations {
            let Some(template) = self.template_id(project, id, declaration) else {
                return SemanticLookup::Unavailable;
            };
            if templates.iter().any(|row| row.id == template) {
                return SemanticLookup::Unavailable;
            }
            let Some(prepared) = calls.function_body(module, item, arm) else { return SemanticLookup::Unavailable; };
            templates.push(SemanticTemplate {
                id: template.clone(),
                body: SemanticBody {
                    id: id.clone(), declaration, provenance: &source.source,
                    prepared, template: Some(template), symbols: self, project,
                },
            });
        }
        SemanticLookup::Found(templates)
    }

    pub(super) fn exact_source<'a>(
        &self, project: &'a ScalarProject, source: &SourceIdentity,
    ) -> Option<&'a ScalarModule> {
        let ordinal = self.rows.get(&SemanticModuleId::from(source)).copied().flatten()?;
        let actual = &project.modules[ordinal];
        (actual.source == *source).then_some(actual)
    }

    pub(super) fn resolved_type(&self, project: &ScalarProject, ty: &ScalarType) -> Option<SemanticType> {
        self.resolve_bound_type(project, ty, &[])
    }

    pub(in crate::scalar) fn resolve_bound_type(
        &self, project: &ScalarProject, ty: &ScalarType, parameters: &[ScalarGenericParameter],
    ) -> Option<SemanticType> {
        use ScalarType as T;
        use SemanticPrimitive as P;
        use SemanticType as S;
        let primitive = match ty {
            T::Unit => P::Unit,
            T::Bool => P::Bool,
            T::I8 => P::I8,
            T::I16 => P::I16,
            T::I32 => P::I32,
            T::I64 => P::I64,
            T::I128 => P::I128,
            T::U8 => P::U8,
            T::U16 => P::U16,
            T::U32 => P::U32,
            T::U64 => P::U64,
            T::U128 => P::U128,
            T::F32 => P::F32,
            T::F64 => P::F64,
            T::Char => P::Char,
            T::ArtifactId => P::ArtifactId,
            T::StorageRegion => P::StorageRegion,
            T::RawPointer(inner) => return Some(S::RawPointer(Box::new(self.resolve_bound_type(project, inner, parameters)?))),
            T::CheckedReference { mutability, inner } => return Some(S::CheckedReference {
                mutability: *mutability,
                inner: Box::new(self.resolve_bound_type(project, inner, parameters)?),
            }),
            T::Callable { outputs, parameters: inputs } => return Some(S::Callable {
                outputs: outputs.outputs.iter().map(|o| self.resolve_bound_type(project, &o.ty, parameters)).collect::<Option<_>>()?,
                parameters: inputs.iter().map(|p| self.resolve_bound_type(project, p, parameters)).collect::<Option<_>>()?,
            }),
            T::Struct(id) => {
                let source = self.exact_source(project, &id.source)?;
                let declaration = source.structs.iter().find(|decl| decl.id == *id)?;
                return Some(S::Struct { module: (&id.source).into(), name: declaration.name.clone() });
            }
            T::Enum(id) => {
                let source = self.exact_source(project, &id.source)?;
                let declaration = source.enums.iter().find(|decl| decl.id == *id)?;
                return Some(S::Enum { module: (&id.source).into(), name: declaration.name.clone() });
            }
            T::Array { element, length, .. } => return Some(S::Array {
                element: Box::new(self.resolve_bound_type(project, element, parameters)?),
                length: *length,
            }),
            T::RuntimeArray { element, .. } => return Some(S::RuntimeArray {
                element: Box::new(self.resolve_bound_type(project, element, parameters)?),
            }),
            T::Named { name, .. } => return parameters.iter().position(|p| p.name == *name).map(S::TypeParameter),
            T::Qualified { .. } | T::Error => return None,
        };
        Some(S::Primitive(primitive))
    }
}
