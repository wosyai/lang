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
    live_snapshot: std::sync::Arc<()>,
    semantic_directory: std::sync::OnceLock<std::sync::Arc<semantic::SemanticModuleDirectory>>,
    semantic_modules: std::sync::OnceLock<semantic::SemanticModuleIndex>,
    project: ScalarProject,
    calls: reference::ProjectCallSiteResults,
}

/// The type checker and static call resolver have closed this input, but
/// its comptime results have not been evaluated and embedded. Expose its
/// observations without giving the runtime backend a PreparedScalarProject.
pub struct ScalarComptimePreparation {
    prepared: PreparedScalarProject,
    types: Vec<ComptimeTypeObservation>,
}

impl ScalarComptimePreparation {
    pub fn types(&self) -> &[ComptimeTypeObservation] { &self.types }

    pub fn semantic_queries(&self) -> SemanticQuerySession<'_> {
        self.prepared.semantic_queries()
    }
}

/// Rejected preparation with read-only `project` and `diagnostics` inspection.
pub struct ScalarProjectPreparationRejection {
    inspection: ScalarProjectValidation,
    kind: ProjectPreparationRejectionKind,
    comptime_types: Vec<ComptimeTypeObservation>,
}

enum ProjectPreparationRejectionKind {
    ExtractionOrTyping,
    ComptimePlanning(reference::ProjectCallSiteResults),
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
            comptime_types: Vec::new(),
        }
    }

    /// Real contextual types from an otherwise-typing-successful project
    /// waiting only for compile-time evaluation. This is not a Build or Check.
    pub fn comptime_type_observations(&self) -> &[ComptimeTypeObservation] {
        &self.comptime_types
    }

    /// A real planning input has passed ordinary typing and static call
    /// resolution; diagnostic-only rejections cannot become planning inputs.
    pub fn into_comptime_preparation(self) -> Option<ScalarComptimePreparation> {
        let ProjectPreparationRejectionKind::ComptimePlanning(calls) = self.kind else { return None; };
        Some(ScalarComptimePreparation {
            prepared: PreparedScalarProject {
                project: self.inspection.project, calls, live_snapshot: std::sync::Arc::new(()),
                semantic_directory: std::sync::OnceLock::new(),
                semantic_modules: std::sync::OnceLock::new(),
            },
            types: self.comptime_types,
        })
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
            ProjectPreparationRejectionKind::ExtractionOrTyping | ProjectPreparationRejectionKind::ComptimePlanning(_) => self.inspection.diagnostics,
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
            ProjectPreparationRejectionKind::ExtractionOrTyping | ProjectPreparationRejectionKind::ComptimePlanning(_) => self.inspection,
            ProjectPreparationRejectionKind::StaticLookup(calls) => {
                finish_project_validation(self.inspection.project, &calls)
            }
        }
    }
}

impl PreparedScalarProject {
    pub(super) fn live_snapshot_token(&self) -> &std::sync::Arc<()> { &self.live_snapshot }

    #[cfg(test)]
    pub(super) fn function_calls(
        &self,
        module: usize,
        item: usize,
    ) -> &reference::FunctionCallSites {
        self.calls.function(module, item)
    }

    pub(crate) fn new(project: ScalarProject) -> Result<Self, ScalarProjectPreparationRejection> {
        Self::new_with_parameters(project, None)
    }

    pub(super) fn new_with_parameters(
        project: ScalarProject, parameters: Option<&dyn I32ParameterSource>,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        let (validation, mut occurrence_typing) = typecheck_scalar_project_with_parameters(project, parameters);
        let pending_comptime = !validation.diagnostics.is_empty();
        let mut comptime_types = Vec::new();
        if pending_comptime {
            if validation.diagnostics.iter().any(|diagnostic| diagnostic.code != "B0190") {
                return Err(ScalarProjectPreparationRejection::extraction_or_typing(validation));
            }
            comptime_types.extend(occurrence_typing.iter_mut()
                .flat_map(PreparationOccurrenceTyping::take_comptime_types));
            if comptime_types.is_empty() {
                return Err(ScalarProjectPreparationRejection::extraction_or_typing(validation));
            }
            comptime_types.sort_by(|left, right| {
                (&left.source.project, &left.source.package, &left.source.path, &left.source.revision,
                    left.site.span.start, left.site.span.end)
                    .cmp(&(&right.source.project, &right.source.package, &right.source.path, &right.source.revision,
                        right.site.span.start, right.site.span.end))
            });
        }
        let mut declared = std::collections::BTreeMap::<_, &ComptimeTypeObservation>::new();
        let mut duplicate_identifiers = Vec::new();
        for observation in &comptime_types {
            let key = (&observation.source.project, &observation.source.package, &observation.site.identifier);
            match declared.entry(key) {
                std::collections::btree_map::Entry::Vacant(slot) => { slot.insert(observation); }
                std::collections::btree_map::Entry::Occupied(slot) => {
                    let original = slot.get();
                    // The same authored site can have several type
                    // observations without declaring a second identifier.
                    if original.source == observation.source && original.site.span == observation.site.span {
                        continue;
                    }
                    duplicate_identifiers.push(Diagnostic {
                        code: "B0191".into(), severity: DiagnosticSeverity::Error,
                        message: format!("duplicate comptime identifier {:?} in this package", observation.site.identifier),
                        labels: vec![
                            DiagnosticLabel { kind: DiagnosticLabelKind::Primary,
                                span: SourceSpan::new(observation.source.clone(), observation.site.identifier_span),
                                message: "repeated identifier".into() },
                            DiagnosticLabel { kind: DiagnosticLabelKind::Secondary,
                                span: SourceSpan::new(original.source.clone(), original.site.identifier_span),
                                message: "first declaration".into() },
                        ],
                        notes: Vec::new(),
                    });
                }
            }
        }
        if !duplicate_identifiers.is_empty() {
            return Err(ScalarProjectPreparationRejection::extraction_or_typing(ScalarProjectValidation {
                project: validation.project, diagnostics: duplicate_identifiers,
            }));
        }
        let project = validation.project;
        let calls = reference::resolve_project_call_sites_with_occurrences(&project.modules, occurrence_typing);
        let diagnostics = calls.lookup_errors().map(ReferenceAnalysisError::diagnostic).collect::<Vec<_>>();
        if !diagnostics.is_empty() {
            return Err(ScalarProjectPreparationRejection {
                inspection: ScalarProjectValidation { project, diagnostics },
                kind: ProjectPreparationRejectionKind::StaticLookup(calls),
                comptime_types: Vec::new(),
            });
        }
        if pending_comptime {
            return Err(ScalarProjectPreparationRejection {
                inspection: ScalarProjectValidation { project, diagnostics: validation.diagnostics },
                kind: ProjectPreparationRejectionKind::ComptimePlanning(calls),
                comptime_types,
            });
        }
        Ok(Self { project, calls, live_snapshot: std::sync::Arc::new(()),
            semantic_directory: std::sync::OnceLock::new(), semantic_modules: std::sync::OnceLock::new() })
    }

    fn semantic_directory(&self) -> &std::sync::Arc<semantic::SemanticModuleDirectory> {
        self.semantic_directory.get_or_init(|| std::sync::Arc::new(semantic::SemanticModuleDirectory::new(&self.project)))
    }

    fn semantic_modules(&self) -> &semantic::SemanticModuleIndex {
        self.semantic_modules.get_or_init(|| semantic::SemanticModuleIndex::new(&self.project, self.semantic_directory().clone()))
    }

    #[cfg(test)]
    pub(super) fn semantic_indexes_initialized(&self) -> (bool, bool) {
        (self.semantic_directory.get().is_some(), self.semantic_modules.get().is_some())
    }

    #[cfg(test)]
    pub(super) fn semantic_declaration_modules_indexed(&self) -> usize {
        self.semantic_modules.get().map_or(0, semantic::SemanticModuleIndex::indexed_modules)
    }

    #[cfg(test)]
    pub(super) fn semantic_nominal_kinds_indexed(&self) -> (usize, usize) {
        self.semantic_directory.get().map_or((0, 0), |directory| directory.indexed_nominal_kinds())
    }

    /// Start independent semantic reads scoped to exactly this snapshot.
    pub fn semantic_queries(&self) -> SemanticQuerySession<'_> {
        SemanticQuerySession::new(self)
    }

    pub(super) fn semantic_namespace_target(
        &self, module: &SemanticModuleId, binding: &str,
    ) -> SemanticLookup<SemanticModuleId> {
        self.semantic_directory().namespace_target(&self.project, module, binding)
    }

    pub(super) fn semantic_target_layout(&self, module: &SemanticModuleId) -> SemanticLookup<ScalarTargetLayout> {
        self.semantic_directory().module(&self.project, module).map(|module| module.target_layout)
    }

    pub fn semantic_definition(&self, id: &SemanticNominalId) -> SemanticLookup<SemanticDefinition> {
        semantic::nominal::definition(self.semantic_directory(), &self.project, id)
    }

    pub fn semantic_layout(&self, id: &SemanticNominalId) -> SemanticLookup<SemanticLayout> {
        semantic::nominal::layout(self.semantic_directory(), &self.project, id)
    }

    /// Observe one module member in the accepted Prepare snapshot, without
    /// running build validation or generating code.
    pub fn semantic_module_member(
        &self,
        module: &SemanticModuleId,
        name: &str,
    ) -> SemanticRead<SemanticType> {
        self.semantic_directory().member(&self.project, module, name)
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

    pub(super) fn semantic_template_ids(&self, id: &SemanticBodyId) -> SemanticLookup<Vec<SemanticTemplateId>> {
        self.semantic_modules().template_ids(&self.project, &self.calls, id)
    }

    pub(super) fn semantic_template_body(&self, template: &SemanticTemplateId) -> SemanticLookup<SemanticBody<'_>> {
        self.semantic_modules().template_body(&self.project, &self.calls, template)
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

pub struct ScalarBuildValidation<'a> {
    prepared: &'a PreparedScalarProject,
    results: reference::ProjectReferenceResults,
    diagnostics: Vec<Diagnostic>,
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
        &prepared.project.modules,
        &prepared.calls,
        true,
    );
    let diagnostics = results
        .errors()
        .iter()
        .map(ReferenceAnalysisError::diagnostic)
        .collect();
    ScalarBuildValidation {
        prepared,
        results,
        diagnostics,
    }
}

#[cfg(test)]
mod tests;
