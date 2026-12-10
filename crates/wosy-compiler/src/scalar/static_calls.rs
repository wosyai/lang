use super::*;

pub(crate) struct BoundLexicalCallable<'a> {
    pub(crate) cells: &'a [reference::PreparedCaptureCell],
    pub(crate) nodes: control::CallableBodyCallNodes<'a>,
}

fn bind_lexical_callable<'a>(
    source: &'a SourceIdentity,
    body: &'a ScalarBlock,
    calls: &'a reference::FunctionCallSites,
) -> Result<BoundLexicalCallable<'a>, String> {
    let cells = calls.lexical_capture_cells(body).ok_or_else(|| {
        format!("lexical callable body differs from its checked preparation in {source:?}")
    })?;
    let nodes = control::CallableBodyCallNodes::bind(source, body, calls, None)?;
    Ok(BoundLexicalCallable { cells, nodes })
}

pub(crate) struct PreparedProgram {
    program: ScalarProgram,
    aggregate: reference::aggregate::InstalledAggregateFacts,
    lexical: reference::LexicalFlowIndex,
    calls: reference::ModuleCallSites,
}

impl PreparedProgram {
    pub(crate) fn rebuild_raw(program: &ScalarProgram) -> Result<Self, String> {
        let mut prepared = Self::new(
            ScalarSourceDeclarations {
                source: program.source.clone(),
                items: program.items.clone(),
                structs: program.structs.clone(),
                enums: program.enums.clone(),
                diagnostics: Vec::new(),
            },
            program.target_layout,
        )
        .map_err(|_| "cannot emit LLVM for an invalid scalar program".to_owned())?;
        let results = prepared.analyze();
        let (errors, aggregate, lexical) = results.install_retaining_aggregate(&mut prepared.program);
        if !errors.is_empty() {
            return Err("cannot emit LLVM for an invalid scalar program".into());
        }
        prepared.aggregate = aggregate;
        prepared.lexical = lexical;
        Ok(prepared)
    }

    pub(crate) fn aggregate(&self, reservations: &AggregateReservations) -> Result<ClosedAggregates, String> {
        reference::aggregate::close_installed(reservations, &self.program, &self.calls, &self.aggregate)
    }

    pub(crate) fn uses_owned_capture_runtime(&self) -> bool {
        self.lexical.uses_owned_capture_runtime()
    }

    pub(crate) fn program(&self) -> &ScalarProgram {
        &self.program
    }

    pub(crate) fn body_overload_reservations(
        &self,
        item: usize,
    ) -> Option<impl Iterator<Item = &ResolvedCallTarget>> {
        Some(
            self.calls
                .function_body(item, None)?
                .overload_reservations(),
        )
    }

    pub(crate) fn initialization_region(&self) -> &control::ModuleInitializationRegion {
        &self.calls.initialization
    }

    pub(crate) fn bind_body<'a>(
        &'a self,
        item: usize,
        arm: Option<usize>,
        body: &'a ScalarBlock,
    ) -> Result<control::CallableBodyCallNodes<'a>, String> {
        let source = &self.program.source;
        let calls = self.calls.function_body(item, arm).ok_or_else(|| {
            format!("internal error: missing callable body call topology in {source:?} at item {item}, arm {arm:?}")
        })?;
        control::CallableBodyCallNodes::bind(source, body, calls, None)
    }

    pub(crate) fn bind_lexical_body<'a>(
        &'a self,
        item: usize,
        arm: Option<usize>,
        lexical_path: &[ByteSpan],
        body: &'a ScalarBlock,
    ) -> Result<BoundLexicalCallable<'a>, String> {
        let source = &self.program.source;
        let calls = self.calls.function_body(item, arm)
            .and_then(|enclosing| enclosing.lexical_descendant(lexical_path))
            .ok_or_else(|| format!("missing prepared lexical callable in {source:?} at {lexical_path:?}"))?;
        bind_lexical_callable(source, body, calls)
    }

    pub(crate) fn bind_initializer_lexical_build_body<'a>(
        &'a self,
        path: &[ByteSpan],
        body: &'a ScalarBlock,
    ) -> Result<(BoundLexicalCallable<'a>, &'a ScalarReferenceCfg, bool), String> {
        let region = self.initialization_region();
        let calls = region.lexical_call_sites(path)
            .ok_or_else(|| format!("missing prepared initializer lexical occurrence {path:?}"))?;
        let bound = bind_lexical_callable(&region.source, body, calls)?;
        let flow = self.lexical.startup_body(path)
            .ok_or_else(|| format!("missing analyzed initializer lexical occurrence {path:?}"))?;
        Ok((bound, &flow.cfg, flow.view_confined))
    }

    pub(crate) fn bind_lexical_build_body<'a>(
        &'a self,
        item: usize,
        arm: Option<usize>,
        path: &[ByteSpan],
        body: &'a ScalarBlock,
    ) -> Result<(BoundLexicalCallable<'a>, &'a ScalarReferenceCfg, bool), String> {
        let bound = self.bind_lexical_body(item, arm, path, body)?;
        let flow = self.lexical.body(item, arm, path)
            .ok_or_else(|| format!("missing standalone analyzed lexical body at {path:?}"))?;
        Ok((bound, &flow.cfg, flow.view_confined))
    }

    #[cfg(test)]
    pub(super) fn function_calls(&self, item: usize) -> &reference::FunctionCallSites {
        self.calls.function(item)
    }

    pub(super) fn new(
        declarations: ScalarSourceDeclarations,
        target_layout: ScalarTargetLayout,
    ) -> Result<Self, ScalarValidation> {
        let (mut validation, occurrence_typing) =
            typecheck_scalar_program_with_occurrences(declarations, target_layout);
        if !validation.diagnostics.is_empty() {
            return Err(validation);
        }
        let calls = match reference::resolve_program_call_sites_with_occurrences(
            &validation.program,
            occurrence_typing,
        ) {
            Ok(calls) => calls,
            Err(error) => {
                validation.diagnostics.push(error.diagnostic());
                return Err(validation);
            }
        };
        Ok(Self {
            program: validation.program,
            aggregate: reference::aggregate::InstalledAggregateFacts::default(),
            lexical: reference::LexicalFlowIndex::default(),
            calls,
        })
    }

    fn analyze(&self) -> reference::ProgramReferenceResults {
        reference::analyze_program_references(&self.program, &self.calls)
    }

    pub(super) fn finish(mut self) -> ScalarValidation {
        let errors = self.analyze().install(&mut self.program);
        ScalarValidation {
            program: self.program,
            diagnostics: errors.into_iter().map(|error| error.diagnostic()).collect(),
        }
    }
}

pub struct PreparedScalarProject {
    semantic_modules: std::sync::OnceLock<semantic::SemanticModuleIndex>,
    project: ScalarProject,
    calls: reference::ProjectCallSiteResults,
}

/// Rejected preparation with read-only `project` and `diagnostics` inspection.
pub struct ScalarProjectPreparationRejection {
    inspection: ScalarProjectValidation,
    kind: ProjectPreparationRejectionKind,
}

enum ProjectPreparationRejectionKind {
    ExtractionOrTyping,
    StaticLookup(reference::ProjectCallSiteResults),
}

impl std::ops::Deref for ScalarProjectPreparationRejection {
    type Target = ScalarProjectValidation;

    fn deref(&self) -> &Self::Target {
        &self.inspection
    }
}

impl std::fmt::Debug for ScalarProjectPreparationRejection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ScalarProjectPreparationRejection")
            .field("project", &self.project)
            .field("diagnostics", &self.diagnostics)
            .finish_non_exhaustive()
    }
}

impl ScalarProjectPreparationRejection {
    pub(super) fn extraction_or_typing(inspection: ScalarProjectValidation) -> Self {
        Self {
            inspection,
            kind: ProjectPreparationRejectionKind::ExtractionOrTyping,
        }
    }

    /// Take ownership of the rejected project and preparation diagnostics.
    pub fn into_inspection(self) -> ScalarProjectValidation {
        self.inspection
    }

    /// Return build-facing diagnostics in module order. A static lookup rejection runs the
    /// existing origin query for modules with retained static rows and discards its results
    /// after collecting diagnostics.
    pub fn into_ordered_diagnostics(self) -> Vec<Diagnostic> {
        match self.kind {
            ProjectPreparationRejectionKind::ExtractionOrTyping => self.inspection.diagnostics,
            ProjectPreparationRejectionKind::StaticLookup(calls) => {
                reference::analyze_project_references(&self.inspection.project.modules, &calls)
                    .errors()
                    .iter()
                    .map(ReferenceAnalysisError::diagnostic)
                    .collect()
            }
        }
    }

    pub(super) fn finish(self) -> ScalarProjectValidation {
        match self.kind {
            ProjectPreparationRejectionKind::ExtractionOrTyping => self.inspection,
            ProjectPreparationRejectionKind::StaticLookup(calls) => {
                finish_project_validation(self.inspection.project, &calls)
            }
        }
    }
}

impl PreparedScalarProject {
    #[cfg(test)]
    pub(super) fn function_calls(
        &self,
        module: usize,
        item: usize,
    ) -> &reference::FunctionCallSites {
        self.calls.function(module, item)
    }

    pub(crate) fn new(project: ScalarProject) -> Result<Self, ScalarProjectPreparationRejection> {
        let (validation, occurrence_typing) = typecheck_scalar_project_with_occurrences(project);
        if !validation.diagnostics.is_empty() {
            return Err(ScalarProjectPreparationRejection::extraction_or_typing(
                validation,
            ));
        }
        let project = validation.project;
        let calls = reference::resolve_project_call_sites_with_occurrences(
            &project.modules,
            occurrence_typing,
        );
        let diagnostics = calls
            .lookup_errors()
            .map(ReferenceAnalysisError::diagnostic)
            .collect::<Vec<_>>();
        if !diagnostics.is_empty() {
            return Err(ScalarProjectPreparationRejection {
                inspection: ScalarProjectValidation {
                    project,
                    diagnostics,
                },
                kind: ProjectPreparationRejectionKind::StaticLookup(calls),
            });
        }
        Ok(Self { project, calls, semantic_modules: std::sync::OnceLock::new() })
    }

    fn semantic_modules(&self) -> &semantic::SemanticModuleIndex {
        self.semantic_modules.get_or_init(|| semantic::SemanticModuleIndex::new(&self.project))
    }

    /// Start independent semantic reads scoped to exactly this snapshot.
    pub fn semantic_queries(&self) -> SemanticQuerySession<'_> {
        SemanticQuerySession::new(self)
    }

    pub(super) fn semantic_namespace_target(
        &self, module: &SemanticModuleId, binding: &str,
    ) -> SemanticLookup<SemanticModuleId> {
        self.semantic_modules().namespace_target(&self.project, module, binding)
    }

    pub(super) fn semantic_source(&self, module: &SemanticModuleId) -> SemanticLookup<&SourceIdentity> {
        self.semantic_modules().module(&self.project, module).map(|module| &module.source)
    }

    pub(super) fn semantic_target_layout(&self, module: &SemanticModuleId) -> SemanticLookup<ScalarTargetLayout> {
        self.semantic_modules().module(&self.project, module).map(|module| module.target_layout)
    }

    pub(super) fn semantic_allocator_protocol(
        &self,
        id: &SemanticNominalId,
    ) -> SemanticLookup<SemanticAllocatorProtocol> {
        semantic::nominal::allocator(self.semantic_modules(), &self.project, id)
    }

    pub fn semantic_definition(&self, id: &SemanticNominalId) -> SemanticLookup<SemanticDefinition> {
        semantic::nominal::definition(self.semantic_modules(), &self.project, id)
    }

    pub fn semantic_layout(&self, id: &SemanticNominalId) -> SemanticLookup<SemanticLayout> {
        semantic::nominal::layout(self.semantic_modules(), &self.project, id)
    }

    /// Observe one module member in the accepted Prepare snapshot, without
    /// running build validation or generating code.
    pub fn semantic_module_member(
        &self,
        module: &SemanticModuleId,
        name: &str,
    ) -> SemanticRead<SemanticType> {
        self.semantic_modules().member(&self.project, module, name)
    }

    /// Observe a uniquely named ordinary body together with its resolved
    /// occurrence table. Overload/specialization selection is not implicit.
    pub fn semantic_ordinary_body(&self, id: &SemanticBodyId) -> SemanticBodyRead<'_> {
        SemanticBodyRead {
            query: SemanticQuery::OrdinaryBody(id.clone()),
            result: self.semantic_modules().body(&self.project, &self.calls, id),
        }
    }

    /// Obtain ordinary, generic, or overloaded callable templates without
    /// instantiating, proving or generating an overload body.
    pub fn semantic_templates(&self, id: &SemanticBodyId) -> SemanticTemplateRead<'_> {
        self.semantic_modules().templates(&self.project, &self.calls, id)
    }

    /// Recover the nominal template of one already-selected prepared CFG
    /// row. This adapter does not choose an overload or type arguments.
    pub(crate) fn bind_emission_template(
        &self, module: usize, item: usize, arm: Option<usize>,
    ) -> Option<super::SemanticTemplateId> {
        let source = self.project.modules.get(module)?;
        let ScalarItem::Function(declaration) = source.items.get(item)? else { return None; };
        let row = self.calls.function_body(module, item, arm)?;
        let id = SemanticBodyId { module: (&source.source).into(), name: declaration.name.clone() };
        let SemanticLookup::Found(templates) = self.semantic_templates(&id).result else { return None; };
        let mut selected = templates.into_iter().filter(|template| template.body.corresponds_to(row));
        let template = selected.next()?.id;
        selected.next().is_none().then_some(template)
    }

    pub(crate) fn emission_definition_slot(
        &self, exact: &super::SemanticTemplateId,
    ) -> Option<(usize, usize, Option<usize>)> {
        self.semantic_modules().emission_definition_slot(&self.project, &self.calls, exact)
    }

    /// Authenticate an emitter's already selected substitution using the
    /// same nominal resolver as Prepare call receipts. Equal layouts,
    /// symbol spelling, and the iteration order of the substitutions
    /// cannot identify a specialization.
    pub(crate) fn bind_emission_instance(
        &self, module: usize, item: usize, arm: Option<usize>,
        substitutions: &std::collections::BTreeMap<String, ScalarType>,
    ) -> Option<super::SemanticInstanceId> {
        let template = self.bind_emission_template(module, item, arm)?;
        let ScalarItem::Function(declaration) = self.project.modules.get(module)?.items.get(item)? else { return None; };
        let body = match arm { Some(arm) => declaration.overload_arms.get(arm)?, None => declaration };
        let binders = &body.generic_parameters;
        if binders.len() != substitutions.len() || template.generic_arity != binders.len() {
            return None;
        }
        let arguments = binders.iter().map(|binder| {
            self.semantic_modules().resolved_type(&self.project, substitutions.get(&binder.name)?)
        }).collect::<Option<Vec<_>>>()?;
        template.instance(arguments)
    }

    /// Observe the prepared initialization region without binding LLVM
    /// nodes or running startup validation.
    pub fn semantic_initialization(&self, module: &SemanticModuleId) -> SemanticInitializationRead<'_> {
        self.semantic_modules().initialization(&self.project, &self.calls, module)
    }

    pub fn project(&self) -> &ScalarProject {
        &self.project
    }

    pub(crate) fn body_overload_reservations(
        &self,
        module: usize,
        item: usize,
    ) -> Option<impl Iterator<Item = &ResolvedCallTarget>> {
        Some(
            self.calls
                .function_body(module, item, None)?
                .overload_reservations(),
        )
    }

    pub(crate) fn initialization_region(
        &self,
        module_ordinal: usize,
    ) -> Option<&control::ModuleInitializationRegion> {
        self.calls.initialization_region(module_ordinal)
    }

    pub(crate) fn bind_callable_body_call_nodes<'a>(
        &'a self,
        module_ordinal: usize,
        item_ordinal: usize,
        arm_index: Option<usize>,
        body: &'a ScalarBlock,
    ) -> Result<control::CallableBodyCallNodes<'a>, String> {
        self.bind_body_with_proof(module_ordinal, item_ordinal, arm_index, body, None)
    }

    #[allow(dead_code)]
    pub(crate) fn initializer_facts(
        &self,
        module_ordinal: usize,
    ) -> Result<control::InitializerFacts<'_>, control::InitializerFactsError> {
        use control::InitializerFactsError as Error;

        let module = self
            .project
            .modules
            .get(module_ordinal)
            .ok_or(Error::Missing("initializer module"))?;
        let region = self
            .initialization_region(module_ordinal)
            .ok_or(Error::Missing("initializer region"))?;
        if region.source != module.source {
            return Err(Error::Malformed("initializer region source"));
        }
        control::InitializerFacts::bind(region, &module.items)
    }

    pub(crate) fn bind_lexical_body<'a>(
        &'a self,
        module_ordinal: usize,
        item_ordinal: usize,
        arm_index: Option<usize>,
        lexical_path: &[ByteSpan],
        body: &'a ScalarBlock,
    ) -> Result<BoundLexicalCallable<'a>, String> {
        let module = self.project.modules.get(module_ordinal)
            .ok_or_else(|| format!("missing lexical callable module {module_ordinal}"))?;
        let calls = self.calls.function_body(module_ordinal, item_ordinal, arm_index)
            .and_then(|enclosing| enclosing.lexical_descendant(lexical_path))
            .ok_or_else(|| format!("missing prepared lexical callable in {:?} at {lexical_path:?}", module.source))?;
        bind_lexical_callable(&module.source, body, calls)
    }

    fn bind_body_with_proof<'a>(
        &'a self,
        module_ordinal: usize,
        item_ordinal: usize,
        arm_index: Option<usize>,
        body: &'a ScalarBlock,
        checked_proof: Option<reference::self_tail::checked::CheckedForwardingProof>,
    ) -> Result<control::CallableBodyCallNodes<'a>, String> {
        let module = self.project.modules.get(module_ordinal).ok_or_else(|| {
            format!("internal error: missing callable body module at ordinal {module_ordinal}")
        })?;
        let calls = self
            .calls
            .function_body(module_ordinal, item_ordinal, arm_index)
            .ok_or_else(|| {
                format!(
                    "internal error: missing callable body call topology in {:?} at item {item_ordinal}, arm {arm_index:?}",
                    module.source,
                )
            })?;
        control::CallableBodyCallNodes::bind(&module.source, body, calls, checked_proof)
    }

    #[cfg(test)]
    pub(crate) fn remove_body_allocation_length_target(
        &mut self,
        module: usize,
        item: usize,
        arm: usize,
    ) -> (wosy_syntax::ByteSpan, usize) {
        self.calls
            .remove_body_allocation_length_target(module, item, arm)
    }

    #[cfg(test)]
    fn analyze(&self) -> reference::ProjectReferenceResults {
        reference::analyze_project_references(&self.project.modules, &self.calls)
    }

    pub(super) fn finish(self) -> ScalarProjectValidation {
        finish_project_validation(self.project, &self.calls)
    }
}

fn finish_project_validation(
    mut project: ScalarProject,
    calls: &reference::ProjectCallSiteResults,
) -> ScalarProjectValidation {
    let results = reference::analyze_project_references(&project.modules, calls);
    let errors = results.install(&mut project.modules);
    ScalarProjectValidation {
        project,
        diagnostics: errors
            .iter()
            .map(ReferenceAnalysisError::diagnostic)
            .collect(),
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum BuildLayoutAuthority {
    Ordinary,
    PreparedOwnerTransport,
}

pub struct ScalarBuildValidation<'a> {
    prepared: &'a PreparedScalarProject,
    results: reference::ProjectReferenceResults,
    diagnostics: Vec<Diagnostic>,
    layout_authority: BuildLayoutAuthority,
}

impl<'a> ScalarBuildValidation<'a> {
    pub(crate) fn aggregate(&self, reservations: &AggregateReservations) -> Result<ClosedAggregates, String> {
        self.results
            .closed_aggregates(&self.prepared.project, &self.prepared.calls, reservations)
    }

    pub fn prepared(&self) -> &'a PreparedScalarProject {
        self.prepared
    }

    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub(crate) fn owner_transport_only(&self) -> bool {
        self.layout_authority == BuildLayoutAuthority::PreparedOwnerTransport
    }

    pub(crate) fn checked_self_tail_forwarding(
        &self,
        module: usize,
        item: usize,
    ) -> Option<reference::self_tail::checked::CheckedForwardingProof> {
        if !self.diagnostics.is_empty() {
            return None;
        }
        let module_row = self.prepared.project.modules.get(module)?;
        let ScalarItem::Function(function) = module_row.items.get(item)? else {
            return None;
        };
        reference::self_tail::checked::prove(
            &module_row.source,
            function,
            self.prepared.calls.function_body(module, item, None)?,
            self.reference_cfg(module, item, None)?,
        )
    }

    pub(crate) fn bind_original_project_body<'b>(
        &'b self,
        module: usize,
        item: usize,
        function: &'b ScalarFunction,
    ) -> Result<control::CallableBodyCallNodes<'b>, String> {
        let proof = match &self.prepared.project.modules[module].items[item] {
            ScalarItem::Function(original) if std::ptr::eq(original, function) => {
                self.checked_self_tail_forwarding(module, item)
            }
            _ => None,
        };
        self.prepared
            .bind_body_with_proof(module, item, None, &function.body, proof)
    }

    pub(crate) fn uses_owned_capture_runtime(&self) -> bool {
        self.results.uses_owned_capture_runtime()
    }

    pub(crate) fn bind_initializer_lexical_build_body<'b>(
        &'b self,
        module: usize,
        path: &[ByteSpan],
        body: &'b ScalarBlock,
    ) -> Result<(BoundLexicalCallable<'b>, &'b ScalarReferenceCfg, bool), String> {
        let region = self.prepared.initialization_region(module)
            .ok_or_else(|| format!("missing initializer module {module}"))?;
        let calls = region.lexical_call_sites(path)
            .ok_or_else(|| format!("missing prepared initializer lexical occurrence {path:?}"))?;
        let bound = bind_lexical_callable(&region.source, body, calls)?;
        let flow = self.results.startup_body(module, path)
            .ok_or_else(|| format!("missing analyzed initializer lexical occurrence {path:?}"))?;
        Ok((bound, &flow.cfg, flow.view_confined))
    }

    pub(crate) fn bind_lexical_build_body<'b>(
        &'b self,
        module: usize,
        item: usize,
        arm: Option<usize>,
        path: &[ByteSpan],
        body: &'b ScalarBlock,
    ) -> Result<(BoundLexicalCallable<'b>, &'b ScalarReferenceCfg, bool), String> {
        let bound = self.prepared.bind_lexical_body(module, item, arm, path, body)?;
        let flow = self.results.lexical_body_flow(module, item, arm, path)
            .ok_or_else(|| format!("missing project analyzed lexical body at {path:?}"))?;
        Ok((bound, &flow.cfg, flow.view_confined))
    }

    pub(crate) fn reference_cfg(
        &self,
        module_ordinal: usize,
        item_ordinal: usize,
        arm_index: Option<usize>,
    ) -> Option<&ScalarReferenceCfg> {
        self.results
            .reference_cfg(module_ordinal, item_ordinal, arm_index)
    }

    pub(crate) fn all_body_reference_cfgs(
        &self, module: usize, item: usize, arm: Option<usize>,
    ) -> Vec<&ScalarReferenceCfg> {
        self.results.all_body_reference_cfgs(module, item, arm)
    }

    pub(crate) fn startup_lexical_reference_cfgs(&self, module: usize) -> Vec<&ScalarReferenceCfg> {
        self.results.startup_lexical_reference_cfgs(module)
    }

    #[allow(dead_code)]
    pub(crate) fn callable_point_facts(
        &self,
        module: usize,
        item: usize,
        arm: Option<usize>,
    ) -> Option<&control::CallablePointFacts> {
        self.results.callable_point_facts(module, item, arm)
    }
}

pub fn analyze_scalar_build(prepared: &PreparedScalarProject) -> ScalarBuildValidation<'_> {
    let results = reference::analyze_project_references_with_call_points(
        &prepared.project.modules, &prepared.calls, true,
    );
    build_layout_result(prepared, results, BuildLayoutAuthority::Ordinary)
}

/// Failures from the candidate Build are intentionally not interchangeable.
#[derive(Debug)]
pub(crate) enum PreparedOwnerBuildFailure {
    /// Real ownership policy diagnostics in the accepted Prepare snapshot.
    OwnershipDiagnostics(Vec<Diagnostic>),
    /// Layout bridge limitations/diagnostics are not a new language verdict.
    LayoutDiagnostics(Vec<Diagnostic>),
    /// Analysis/receipts were incomplete or did not belong to this snapshot.
    Unavailable(String),
}

impl std::fmt::Display for PreparedOwnerBuildFailure {
    fn fmt(&self, stream: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::OwnershipDiagnostics(diagnostics) =>
                write!(stream, "prepared Ownership rejected this project: {diagnostics:?}"),
            Self::LayoutDiagnostics(diagnostics) =>
                write!(stream, "cannot emit LLVM for an invalid prepared project: {diagnostics:?}"),
            Self::Unavailable(message) => stream.write_str(message),
        }
    }
}

/// One admitted ownership Build. The detached caller can own the plan
/// returned by analysis instead of keeping a separate transport borrow.
/// Rows borrow that immutable plan when the emitter reads them; neither
/// a normal layout nor detached rows can construct this admission.
pub(crate) struct PreparedOwnerBuild<'p, 't> {
    layout: ScalarBuildValidation<'p>,
    transport: OwnerTransportInput<'p, 't>,
}

enum OwnerTransportInput<'p, 't> {
    Borrowed(&'t super::ownership_emission::PreparedProjectedTransport<'p>),
    Owned(super::ownership_emission::PreparedProjectedTransport<'p>),
}

impl<'p> OwnerTransportInput<'p, '_> {
    fn plan(&self) -> &super::ownership_emission::PreparedProjectedTransport<'p> {
        match self {
            Self::Borrowed(transport) => transport,
            Self::Owned(transport) => transport,
        }
    }
}

impl<'p, 't> PreparedOwnerBuild<'p, 't> {
    /// Derive once from the exact prepared source and retain the admitted
    /// product. Export and command hosts can carry this result, not a
    /// second invocation of the ownership solver after validation.
    pub(crate) fn derive(prepared: &'p PreparedScalarProject) -> Result<Self, PreparedOwnerBuildFailure> {
        let transport = super::ownership_emission::PreparedProjectedTransport::derive_for_validation(prepared)
            .map_err(PreparedOwnerBuildFailure::Unavailable)?;
        Self::admit_owned(prepared, transport)
    }

    pub(crate) fn admit(
        prepared: &'p PreparedScalarProject,
        transport: &'t super::ownership_emission::PreparedProjectedTransport<'p>,
    ) -> Result<Self, PreparedOwnerBuildFailure> {
        Self::admit_transport(prepared, OwnerTransportInput::Borrowed(transport))
    }

    pub(crate) fn admit_owned(
        prepared: &'p PreparedScalarProject,
        transport: super::ownership_emission::PreparedProjectedTransport<'p>,
    ) -> Result<Self, PreparedOwnerBuildFailure> {
        Self::admit_transport(prepared, OwnerTransportInput::Owned(transport))
    }

    fn admit_transport(
        prepared: &'p PreparedScalarProject,
        transport: OwnerTransportInput<'p, 't>,
    ) -> Result<Self, PreparedOwnerBuildFailure> {
        let plan = transport.plan();
        if !std::ptr::eq(prepared, plan.prepared()) {
            return Err(PreparedOwnerBuildFailure::Unavailable(
                "owner result transport belongs to another Prepare snapshot".into()));
        }
        if !plan.structural_diagnostics().is_empty() {
            return Err(PreparedOwnerBuildFailure::OwnershipDiagnostics(plan.structural_diagnostics().to_vec()));
        }
        let (_, origins) = plan.artifact_rows().map_err(PreparedOwnerBuildFailure::Unavailable)?;
        let layout = analyze_scalar_build_for_owner_transport(prepared, &origins)
            .map_err(PreparedOwnerBuildFailure::Unavailable)?;
        if !layout.diagnostics().is_empty() {
            return Err(PreparedOwnerBuildFailure::LayoutDiagnostics(layout.diagnostics().to_vec()));
        }
        Ok(Self { layout, transport })
    }

    /// Read evidence from the accepted derivation, not a second analysis
    /// or a serialized layout. The caller must preserve Prepare identity.
    pub(crate) fn ownership_read_sets(&self) -> impl Iterator<Item = &super::SemanticReads> {
        self.transport.plan().read_sets()
    }

    pub(crate) fn inputs(&self) -> Result<(
        &ScalarBuildValidation<'p>,
        &super::ownership_emission::PreparedProjectedTransport<'p>,
        Vec<super::ownership_emission::PreparedTransportProducer<'_>>,
    ), String> {
        let plan = self.transport.plan();
        // Only read the immutable selection; no Prepare, flow analysis,
        // symbolic execution, validation or layout derivation on this path.
        let rows = plan.rows().map_err(|problem| problem.to_string())?;
        Ok((&self.layout, plan, rows))
    }
}

pub(crate) fn analyze_scalar_build_for_owner_transport<'p>(
    prepared: &'p PreparedScalarProject,
    origins: &super::ownership_emission::PreparedLegacyLexicalOrigins<'_>,
) -> Result<ScalarBuildValidation<'p>, String> {
    let transported = origins.exact_keys(prepared)
        .ok_or("lexical owner layout input belongs to another Prepare snapshot")?;
    let results = reference::analyze_project_references_for_transport(
        &prepared.project.modules, &prepared.calls, true, transported,
    );
    // "No lexical adapters needed" is not permission to hand the
    // experimental layout to an emitter that ignores Ownership rows.
    Ok(build_layout_result(prepared, results, BuildLayoutAuthority::PreparedOwnerTransport))
}

fn build_layout_result(
    prepared: &PreparedScalarProject,
    results: reference::ProjectReferenceResults,
    layout_authority: BuildLayoutAuthority,
) -> ScalarBuildValidation<'_> {
    let diagnostics = results
        .errors()
        .iter()
        .map(ReferenceAnalysisError::diagnostic)
        .collect();
    ScalarBuildValidation {
        prepared,
        results,
        diagnostics,
        layout_authority,
    }
}

#[cfg(test)]
mod tests;
