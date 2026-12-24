use super::*;

/// Module and nominal reads need only the resolver's module slots. Callable
/// and symbol reads additionally build their declaration index, sharing these
/// same slots rather than constructing a second directory.
pub(in crate::scalar) struct SemanticModuleDirectory {
    rows: BTreeMap<SemanticModuleId, Option<usize>>,
    module_slots: std::sync::OnceLock<Vec<ModuleSlots>>,
}

#[derive(Default)]
struct ModuleSlots {
    structs: std::sync::OnceLock<NominalDeclarations>,
    enums: std::sync::OnceLock<NominalDeclarations>,
    namespaces: std::sync::OnceLock<Box<HashMap<String, Option<usize>>>>,
}

struct NominalDeclarations {
    by_index: HashMap<usize, usize>,
    by_name: HashMap<String, Option<usize>>,
}

impl NominalDeclarations {
    fn new<'a>(rows: impl Iterator<Item = (Option<usize>, &'a str)>) -> Self {
        let mut by_index = HashMap::new();
        let mut by_name = HashMap::new();
        for (slot, (index, name)) in rows.enumerate() {
            if let Some(index) = index { by_index.entry(index).or_insert(slot); }
            by_name.entry(name.to_owned()).and_modify(|row| *row = None).or_insert(Some(slot));
        }
        Self { by_index, by_name }
    }

    fn named(&self, name: &str) -> SemanticLookup<usize> {
        match self.by_name.get(name) {
            Some(Some(slot)) => SemanticLookup::Found(*slot),
            Some(None) => SemanticLookup::Unavailable,
            None => SemanticLookup::Absent,
        }
    }
}

impl ModuleSlots {
    fn structs(&self, module: &ScalarModule) -> &NominalDeclarations {
        self.structs.get_or_init(|| NominalDeclarations::new(module.structs.iter()
            .map(|row| ((row.id.source == module.source).then_some(row.id.index), row.name.as_str()))))
    }

    fn enums(&self, module: &ScalarModule) -> &NominalDeclarations {
        self.enums.get_or_init(|| NominalDeclarations::new(module.enums.iter()
            .map(|row| ((row.id.source == module.source).then_some(row.id.index), row.name.as_str()))))
    }
}

pub(in crate::scalar) struct SemanticModuleIndex {
    directory: std::sync::Arc<SemanticModuleDirectory>,
    exact_sources: HashMap<SourceIdentity, usize>,
    modules: Vec<std::sync::OnceLock<ModuleDeclarations>>,
}

struct ModuleDeclarations {
    symbols: HashMap<ByteSpan, Option<SemanticSymbolId>>,
    functions: HashMap<String, Option<usize>>,
}

/// One normalized identity and the backing Prepare rows. Materialize an
/// owned body address only when the consumer asks for a body.
struct TemplateRow<'a> {
    id: SemanticTemplateId,
    declaration: &'a ScalarFunction,
    provenance: &'a SourceIdentity,
    prepared: &'a reference::FunctionCallSites,
}

impl<'a> TemplateRow<'a> {
    fn into_body(self, symbols: &'a SemanticModuleIndex, project: &'a ScalarProject) -> SemanticBody<'a> {
        SemanticBody {
            id: self.id.function.clone(), declaration: self.declaration, provenance: self.provenance,
            prepared: self.prepared, template: Some(self.id), symbols, project,
        }
    }
}

impl SemanticModuleDirectory {
    pub(in crate::scalar) fn new(project: &ScalarProject) -> Self {
        let mut rows = BTreeMap::new();
        for (ordinal, module) in project.modules.iter().enumerate() {
            rows.entry(SemanticModuleId::from(&module.source))
                .and_modify(|row| *row = None)
                .or_insert(Some(ordinal));
        }
        Self { rows, module_slots: std::sync::OnceLock::new() }
    }

    fn slots(&self, project: &ScalarProject, ordinal: usize) -> &ModuleSlots {
        &self.module_slots.get_or_init(||
            (0..project.modules.len()).map(|_| ModuleSlots::default()).collect())[ordinal]
    }

    /// A declaration's identity index need not be its position in a retained
    /// collection. Keep the first exact match, as in the declaration scan.
    fn nominal_slots_for<'p>(&self, project: &'p ScalarProject, source: &SourceIdentity)
        -> Option<(&'p ScalarModule, &ModuleSlots)> {
        let ordinal = self.rows.get(&SemanticModuleId::from(source)).copied().flatten()?;
        let module = &project.modules[ordinal];
        if module.source != *source { return None; }
        Some((module, self.slots(project, ordinal)))
    }

    fn struct_declaration<'a>(&self, project: &'a ScalarProject, id: &ScalarStructId) -> Option<&'a ScalarStruct> {
        let (module, slots) = self.nominal_slots_for(project, &id.source)?;
        module.structs.get(*slots.structs(module).by_index.get(&id.index)?)
    }

    fn enum_declaration<'a>(&self, project: &'a ScalarProject, id: &ScalarEnumId) -> Option<&'a ScalarEnum> {
        let (module, slots) = self.nominal_slots_for(project, &id.source)?;
        module.enums.get(*slots.enums(module).by_index.get(&id.index)?)
    }

    pub(super) fn named_nominal_slot(
        &self, project: &ScalarProject, module: &ScalarModule, kind: SemanticNominalKind, name: &str,
    ) -> SemanticLookup<usize> {
        let Some((_, slots)) = self.nominal_slots_for(project, &module.source) else {
            return SemanticLookup::Unavailable;
        };
        match kind {
            SemanticNominalKind::Struct => slots.structs(module).named(name),
            SemanticNominalKind::Enum => slots.enums(module).named(name),
        }
    }

    #[cfg(test)]
    pub(in crate::scalar) fn indexed_nominal_kinds(&self) -> (usize, usize) {
        let slots = self.module_slots.get().map_or(&[][..], Vec::as_slice);
        (slots.iter().filter(|slot| slot.structs.get().is_some()).count(),
         slots.iter().filter(|slot| slot.enums.get().is_some()).count())
    }
}

impl SemanticModuleIndex {
    pub(in crate::scalar) fn new(project: &ScalarProject, directory: std::sync::Arc<SemanticModuleDirectory>) -> Self {
        let modules = (0..project.modules.len()).map(|_| std::sync::OnceLock::new()).collect();
        // Only project the directory's unambiguous slots. Exact provenance
        // lookups then borrow SourceIdentity directly, including its revision.
        let exact_sources = directory.rows.values().filter_map(|slot| *slot)
            .map(|ordinal| (project.modules[ordinal].source.clone(), ordinal)).collect();
        Self { directory, exact_sources, modules }
    }

    fn declarations(&self, ordinal: usize, module: &ScalarModule) -> &ModuleDeclarations {
        self.modules[ordinal].get_or_init(|| {
            let id = SemanticModuleId::from(&module.source);
            let mut functions = HashMap::new();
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
                        functions.entry(f.name.clone()).and_modify(|row| *row = None)
                            .or_insert(Some(item_index));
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
            ModuleDeclarations { symbols: names, functions }
        })
    }

    #[cfg(test)]
    pub(in crate::scalar) fn indexed_modules(&self) -> usize {
        self.modules.iter().filter(|slot| slot.get().is_some()).count()
    }

    pub(super) fn symbol(&self, project: &ScalarProject, source: &SourceIdentity, span: ByteSpan) -> Option<&SemanticSymbolId> {
        let ordinal = *self.exact_sources.get(source)?;
        self.declarations(ordinal, &project.modules[ordinal]).symbols.get(&span).and_then(Option::as_ref)
    }

    pub(super) fn indexed_function<'a>(&self, project: &'a ScalarProject, id: &SemanticBodyId) -> Option<&'a ScalarFunction> {
        let SemanticLookup::Found((module, item)) = self.function_slot(project, id) else { return None; };
        let ScalarItem::Function(function) = &project.modules[module].items[item] else { return None; };
        Some(function)
    }

    fn function_slot(&self, project: &ScalarProject, id: &SemanticBodyId) -> SemanticLookup<(usize, usize)> {
        match self.directory.rows.get(&id.module) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(ordinal)) => match self.declarations(*ordinal, &project.modules[*ordinal]).functions.get(&id.name) {
                Some(Some(item)) => SemanticLookup::Found((*ordinal, *item)),
                Some(None) => SemanticLookup::Unavailable,
                None => SemanticLookup::Absent,
            },
        }
    }

    pub(super) fn template_id(
        &self, project: &ScalarProject, id: &SemanticBodyId, declaration: &ScalarFunction,
    ) -> Option<SemanticTemplateId> {
        Some(SemanticTemplateId {
            function: id.clone(),
            generic_arity: declaration.generic_parameters.len(),
            signature: self.resolve_bound_type(project, &declaration.signature, &declaration.generic_parameters)?,
        })
    }

}

impl SemanticModuleDirectory {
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
        let ordinal = match self.rows.get(id) {
            None => return SemanticLookup::Absent,
            Some(None) => return SemanticLookup::AmbiguousModule,
            Some(Some(ordinal)) => *ordinal,
        };
        let bindings = &project.modules[ordinal].namespace_bindings;
        let first = match bindings.as_slice() {
            [] => return SemanticLookup::Absent,
            [row] if row.binding == name => row,
            [_] => return SemanticLookup::Absent,
            rows => {
                // The resolver owns these bindings. Cache positions, not a
                // second copy of package provenance, across Prepare reads.
                let names = self.slots(project, ordinal).namespaces.get_or_init(|| {
                    let mut names = HashMap::with_capacity(rows.len());
                    for (slot, row) in rows.iter().enumerate() {
                        names.entry(row.binding.clone()).and_modify(|slot| *slot = None).or_insert(Some(slot));
                    }
                    Box::new(names)
                });
                match names.get(name) {
                    None => return SemanticLookup::Absent,
                    Some(None) => return SemanticLookup::Unavailable,
                    Some(Some(slot)) => &rows[*slot],
                }
            }
        };
        let target = SemanticModuleId::from(&first.target);
        match self.module(project, &target) {
            SemanticLookup::Found(actual) if actual.source == first.target => SemanticLookup::Found(target),
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            _ => SemanticLookup::Unavailable,
        }
    }

}

impl SemanticModuleIndex {
    pub(in crate::scalar) fn initialization<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults, module: &SemanticModuleId,
    ) -> SemanticInitializationRead<'a> {
        let result = match self.directory.rows.get(module) {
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

}

impl SemanticModuleDirectory {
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

}

impl SemanticModuleIndex {
    pub(in crate::scalar) fn body<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticLookup<SemanticBody<'a>> {
        let (module, item) = match self.function_slot(project, id) {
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
        let result = self.lookup_templates(project, calls, id).map(|rows| rows.into_iter().map(|row|
            SemanticTemplate { id: row.id.clone(), body: row.into_body(self, project) }
        ).collect());
        SemanticTemplateRead { query: SemanticQuery::CallableTemplates(id.clone()), result }
    }

    pub(in crate::scalar) fn template_ids(
        &self, project: &ScalarProject, calls: &reference::ProjectCallSiteResults, id: &SemanticBodyId,
    ) -> SemanticLookup<Vec<SemanticTemplateId>> {
        self.lookup_templates(project, calls, id).map(|rows| rows.into_iter().map(|row| row.id).collect())
    }

    pub(in crate::scalar) fn template_body<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults, template: &SemanticTemplateId,
    ) -> SemanticLookup<SemanticBody<'a>> {
        self.lookup_templates(project, calls, &template.function).bind(|rows|
            rows.into_iter().find(|row| row.id == *template)
                .map_or(SemanticLookup::Absent, |row| SemanticLookup::Found(row.into_body(self, project))))
    }

    fn lookup_templates<'a>(
        &'a self, project: &'a ScalarProject, calls: &'a reference::ProjectCallSiteResults,
        id: &SemanticBodyId,
    ) -> SemanticLookup<Vec<TemplateRow<'a>>> {
        let (module, item) = match self.function_slot(project, id) {
            SemanticLookup::Found(slot) => slot,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        let source = &project.modules[module];
        let ScalarItem::Function(declaration) = &source.items[item] else { return SemanticLookup::Unavailable; };
        let ordinary = declaration.overload_arms.is_empty();
        let declarations = if ordinary {
            std::slice::from_ref(declaration)
        } else {
            declaration.overload_arms.as_slice()
        };
        let mut templates = Vec::with_capacity(declarations.len());
        for (position, declaration) in declarations.iter().enumerate() {
            let Some(template) = self.template_id(project, id, declaration) else {
                return SemanticLookup::Unavailable;
            };
            let arm = (!ordinary).then_some(position);
            let Some(prepared) = calls.function_body(module, item, arm) else { return SemanticLookup::Unavailable; };
            templates.push(TemplateRow { id: template, declaration, provenance: &source.source, prepared });
        }
        // Keep authored order and full normalized IDs. Borrow the completed
        // rows so duplicate lookup does not clone their resolved signatures.
        if templates.len() > 1 {
            let mut unique = std::collections::HashSet::with_capacity(templates.len());
            if templates.iter().any(|row| !unique.insert(&row.id)) {
                return SemanticLookup::Unavailable;
            }
        }
        SemanticLookup::Found(templates)
    }

    pub(super) fn exact_source<'a>(&self, project: &'a ScalarProject, source: &SourceIdentity) -> Option<&'a ScalarModule> {
        self.directory.exact_source(project, source)
    }

    pub(super) fn struct_declaration<'a>(&self, project: &'a ScalarProject, id: &ScalarStructId) -> Option<&'a ScalarStruct> {
        self.directory.struct_declaration(project, id)
    }

    pub(super) fn enum_declaration<'a>(&self, project: &'a ScalarProject, id: &ScalarEnumId) -> Option<&'a ScalarEnum> {
        self.directory.enum_declaration(project, id)
    }

    pub(super) fn resolved_type(&self, project: &ScalarProject, ty: &ScalarType) -> Option<SemanticType> {
        self.directory.resolved_type(project, ty)
    }

    pub(super) fn resolve_bound_type(
        &self, project: &ScalarProject, ty: &ScalarType, parameters: &[ScalarGenericParameter],
    ) -> Option<SemanticType> {
        self.directory.resolve_bound_type(project, ty, parameters)
    }
}

impl SemanticModuleDirectory {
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

    pub(super) fn resolve_bound_type(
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
                let declaration = self.struct_declaration(project, id)?;
                return Some(S::Struct { module: (&id.source).into(), name: declaration.name.clone() });
            }
            T::Enum(id) => {
                let declaration = self.enum_declaration(project, id)?;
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
