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
                contextual_places: contextual::ContextualPlaces::default(),
                build_proofs: Vec::new(),
                runtime_enum_matches: Vec::new(),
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

/// Read-only borrowed view of one immutable prepared project and its
/// canonical occurrences, not a checker result or Build authorization.
#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) struct PreparedOccurrenceSnapshot<'a> {
    project: &'a ScalarProject,
    calls: &'a reference::ProjectCallSiteResults,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)] // No proof or emission consumer.
pub(super) enum PreparedReadKind { FixedIndex, SharedCheckedReference }

#[cfg(feature = "internal-checker")]
#[derive(Debug, PartialEq)]
pub(super) enum PreparedReadShape<'a> {
    FixedIndex(reference::FixedIndexReadShape<'a>),
    SharedCheckedReference(reference::SharedCheckedReadShape<'a>),
}

/// No serialization, proof verdict or authority to match backend helpers.
#[cfg(feature = "internal-checker")]
pub(super) struct PreparedReadOccurrence<'a> {
    snapshot: PreparedOccurrenceSnapshot<'a>,
    body: &'a reference::FunctionCallSites,
    module: usize,
    item: usize,
    read: reference::OccurrenceOrdinal,
    kind: PreparedReadKind,
    shape: PreparedReadShape<'a>,
}

#[cfg(feature = "internal-checker")]
impl<'a> PreparedOccurrenceSnapshot<'a> {
    pub(super) fn from_checker(prepared: &'a super::checker_project::PreparedCheckerProject) -> Self {
        let (project, calls) = prepared.parts();
        Self { project, calls }
    }

    pub(super) fn monomorphic_body(self, module: usize, item: usize)
        -> Option<(&'a ScalarFunction, &'a reference::FunctionCallSites)>
    {
        let ScalarItem::Function(function) = self.project.modules.get(module)?.items.get(item)? else { return None; };
        if !function.generic_parameters.is_empty() || !function.overload_arms.is_empty() { return None; }
        Some((function, self.calls.function_body(module, item, None)?))
    }

    #[allow(dead_code)] // No proof or emission consumer.
    pub(super) fn read(
        self, module: usize, item: usize, read: reference::OccurrenceOrdinal, kind: PreparedReadKind,
    ) -> Option<PreparedReadOccurrence<'a>> {
        let (_, body) = self.monomorphic_body(module, item)?;
        let shape = match kind {
            PreparedReadKind::FixedIndex => PreparedReadShape::FixedIndex(body.fixed_index_read_shape(read)?),
            PreparedReadKind::SharedCheckedReference => PreparedReadShape::SharedCheckedReference(body.shared_checked_read_shape(read)?),
        };
        Some(PreparedReadOccurrence { snapshot: self, body, module, item, read, kind, shape })
    }
}

#[cfg(feature = "internal-checker")]
#[allow(dead_code)] // No proof or emission consumer.
impl PreparedReadOccurrence<'_> {
    pub(super) fn shape(&self) -> &PreparedReadShape<'_> { &self.shape }

    pub(super) fn target_layout(&self) -> ScalarTargetLayout {
        self.snapshot.project.modules[self.module].target_layout
    }

    pub(super) fn matches(
        &self, snapshot: PreparedOccurrenceSnapshot<'_>, module: usize, item: usize,
        read: reference::OccurrenceOrdinal, kind: PreparedReadKind,
    ) -> bool {
        std::ptr::eq(self.snapshot.project, snapshot.project)
            && std::ptr::eq(self.snapshot.calls, snapshot.calls)
            && (self.module, self.item, self.read, self.kind) == (module, item, read, kind)
            && snapshot.monomorphic_body(module, item).is_some_and(|(_, body)| std::ptr::eq(self.body, body))
    }
}

/// Sealed by the preparation owner, never inferred from a shape match.
pub(in crate::scalar) struct OriginalReadBody<'a>(&'a ScalarBlock);

impl OriginalReadBody<'_> {
    pub(in crate::scalar) fn matches(&self, body: &ScalarBlock) -> bool {
        std::ptr::eq(self.0, body)
    }
}

pub struct PreparedScalarProject {
    project: ScalarProject,
    calls: reference::ProjectCallSiteResults,
    checked_access: Option<CheckedAccessDeclarations>,
    require_release_checked_access: bool,
}

pub(crate) struct CheckedAccessDeclarations {
    pub(crate) source: SourceIdentity,
    pub(crate) non_null: String,
    pub(crate) in_extent: String,
}

impl CheckedAccessDeclarations {
    fn seal(module: &ScalarModule) -> Option<Self> {
        use ScalarType::{Callable, RawPointer, U8, U64, Unit};
        if !module.structs.is_empty() || !module.enums.is_empty() {
            return None;
        }
        let [ScalarItem::Function(non_null), ScalarItem::Function(in_extent)] =
            module.items.as_slice() else { return None };
        for (function, parameters) in [(non_null, vec![RawPointer(Box::new(U8))]), (in_extent, vec![U64, U64])] {
            let Callable { parameters: actual, outputs } = &function.signature else { return None };
            if *actual != parameters || outputs.outputs.len() != 1 || outputs.outputs[0].ty != Unit
                || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
                || function.body.unsafe_context
            {
                return None;
            }
        }
        Some(Self {
            source: module.source.clone(),
            non_null: non_null.name.clone(),
            in_extent: in_extent.name.clone(),
        })
    }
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

pub(super) fn prepare_project_occurrences(
    (validation, occurrence_typing): (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>),
    #[cfg(any(test, feature = "internal-checker"))] checker_targets: &[reference::CheckerTargetQuery<'_>],
) -> Result<(ScalarProject, reference::ProjectCallSiteResults), ScalarProjectPreparationRejection> {
    if !validation.diagnostics.is_empty() {
        return Err(ScalarProjectPreparationRejection::extraction_or_typing(
            validation,
        ));
    }
    let project = validation.project;
    #[cfg(not(any(test, feature = "internal-checker")))]
    let calls = reference::resolve_project_call_sites_with_occurrences(&project.modules, occurrence_typing);
    #[cfg(any(test, feature = "internal-checker"))]
    let calls = reference::resolve_project_call_sites_with_checker_targets(
        &project.modules, occurrence_typing, checker_targets,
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
    Ok((project, calls))
}

/// Attach the single toolchain-authenticated source before sealing a
/// project's occurrence graph. No user expressions or proof results are
/// supplied by the leaf and neither access predicate is duplicated here.
pub(super) fn attach_linked_access_component(
    mut validation: ScalarProjectValidation,
    mut occurrence_typing: Vec<PreparationOccurrenceTyping>,
    input: wosy_stdlib_source::CheckedAccessComponent,
    target_layout: ScalarTargetLayout,
    #[cfg(any(test, feature = "internal-checker"))] for_check: bool,
) -> Result<((ScalarProjectValidation, Vec<PreparationOccurrenceTyping>), Option<CheckedAccessDeclarations>), ScalarProjectPreparationRejection> {
    if !validation.diagnostics.is_empty()
        || !occurrence_typing.iter().any(PreparationOccurrenceTyping::needs_checked_access)
    {
        return Ok(((validation, occurrence_typing), None));
    }
    let source = SourceIdentity::new(
        input.project().to_owned(), input.package().to_owned(),
        input.path().to_owned(), input.revision().to_owned(),
    );
    if validation.project.modules.iter().any(|module| module.source == source) {
        return Err(access_component_rejection(validation));
    }
    let (helper, typed, checked_access) = load_linked_access_component(
        input, target_layout,
        #[cfg(any(test, feature = "internal-checker"))] for_check,
    )?;
    validation.project.modules.extend(helper.project.modules);
    #[cfg(any(test, feature = "internal-checker"))]
    let declare_startup = !for_check;
    #[cfg(not(any(test, feature = "internal-checker")))]
    let declare_startup = true;
    if declare_startup {
        validation.project.initialization_order.push(source);
    }
    occurrence_typing.extend(typed);
    Ok(((validation, occurrence_typing), Some(checked_access)))
}

pub(super) fn load_linked_access_component(
    input: wosy_stdlib_source::CheckedAccessComponent,
    target_layout: ScalarTargetLayout,
    #[cfg(any(test, feature = "internal-checker"))] for_check: bool,
) -> Result<(ScalarProjectValidation, Vec<PreparationOccurrenceTyping>, CheckedAccessDeclarations), ScalarProjectPreparationRejection> {
    let source = SourceIdentity::new(
        input.project().to_owned(), input.package().to_owned(),
        input.path().to_owned(), input.revision().to_owned(),
    );
    let empty_owner = || ScalarProject::new(Vec::new(), Vec::new());
    let (fresh, diagnostics) = crate::parse_source_with_snapshot(source.clone(), input.text().to_owned(), &[]);
    if !diagnostics.is_empty() {
        return Err(ScalarProjectPreparationRejection::extraction_or_typing(ScalarProjectValidation {
            project: empty_owner(), diagnostics,
        }));
    }
    let declarations = derive_scalar_declarations_from_cst(fresh.result().canonical_cst());
    if !declarations.diagnostics.is_empty() {
        return Err(ScalarProjectPreparationRejection::extraction_or_typing(ScalarProjectValidation {
            project: empty_owner(), diagnostics: declarations.diagnostics,
        }));
    }
    let mut module = ScalarModule::new(source.clone(), declarations.items, Vec::new());
    module.structs = declarations.structs;
    module.enums = declarations.enums;
    module.target_layout = target_layout;
    module.layouts = ScalarTargetLayouts::new(target_layout);
    let (helper, typed) = typecheck_scalar_project_in_mode(
        ScalarProject::new(vec![module], vec![source.clone()]),
        #[cfg(any(test, feature = "internal-checker"))] for_check,
    );
    if !helper.diagnostics.is_empty() {
        return Err(ScalarProjectPreparationRejection::extraction_or_typing(helper));
    }
    let Some(checked_access) = helper.project.modules.first().and_then(CheckedAccessDeclarations::seal) else {
        return Err(access_component_rejection(helper));
    };
    Ok((helper, typed, checked_access))
}

fn access_component_rejection(mut validation: ScalarProjectValidation) -> ScalarProjectPreparationRejection {
    validation.diagnostics.push(crate::Diagnostic {
        code: "B0003".to_owned(),
        severity: crate::DiagnosticSeverity::Error,
        message: "invalid release checked-access component".to_owned(),
        labels: Vec::new(), notes: Vec::new(),
    });
    ScalarProjectPreparationRejection::extraction_or_typing(validation)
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
        Self::from_canonical_typing(typecheck_scalar_project_with_occurrences(project))
    }

    pub(super) fn from_canonical_typing(
        result: (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>),
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        Self::from_canonical_typing_with_release(result, None)
    }

    pub(super) fn from_canonical_typing_with_release(
        typed: (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>),
        release: Option<(wosy_stdlib_source::CheckedAccessComponent, ScalarTargetLayout)>,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        let require_release_checked_access = release.is_some();
        let (typed, checked_access) = match release {
            Some((input, target_layout)) => attach_linked_access_component(
                typed.0, typed.1, input, target_layout,
                #[cfg(any(test, feature = "internal-checker"))] false,
            )?,
            None => (typed, None),
        };
        let (project, calls) = prepare_project_occurrences(
            typed,
            #[cfg(any(test, feature = "internal-checker"))] &[],
        )?;
        Ok(Self { project, calls, checked_access, require_release_checked_access })
    }

    pub(crate) fn requires_release_checked_access(&self) -> bool {
        self.require_release_checked_access
    }

    pub fn checked_access_source(&self) -> Option<&SourceIdentity> {
        self.checked_access.as_ref().map(|access| &access.source)
    }

    pub(crate) fn checked_access(&self) -> Option<&CheckedAccessDeclarations> {
        self.checked_access.as_ref()
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn from_contextual_transport(project: ScalarProject, calls: reference::ProjectCallSiteResults) -> Self {
        Self { project, calls, checked_access: None, require_release_checked_access: false }
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(crate) fn contextual_formal(&self, module: usize, item: usize, arm: Option<usize>)
        -> Option<(&ReferenceBindingId, &ScalarType)>
    {
        self.calls.function_body(module, item, arm)?.contextual_formal()
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn into_contextual_parts(self) -> (ScalarProject, reference::ProjectCallSiteResults) {
        (self.project, self.calls)
    }

    #[cfg(all(test, feature = "internal-checker"))]
    pub(super) fn occurrence_snapshot(&self) -> PreparedOccurrenceSnapshot<'_> {
        PreparedOccurrenceSnapshot { project: &self.project, calls: &self.calls }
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
        let mut bound = control::CallableBodyCallNodes::bind(&module.source, body, calls, checked_proof)?;
        if let (None, Some(ScalarItem::Function(function))) = (arm_index, module.items.get(item_ordinal)) {
            if function.generic_parameters.is_empty() && function.overload_arms.is_empty()
                && std::ptr::eq(&function.body, body)
            {
                bound.seal_original_read_body(body, OriginalReadBody(&function.body));
            }
        }
        Ok(bound)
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
    #[cfg(any(test, feature = "internal-checker"))]
    #[allow(dead_code)]
    pub(crate) fn pointer_caller_effect(
        &self, module: usize, caller: usize, callee: usize, claimed: &BigInt,
    ) -> Option<reference::pointer_call::CallerPointeeEffect<'_>> {
        self.results.pointer_caller_effect(&self.prepared.project.modules, &self.prepared.calls,
            module, caller, callee, claimed, None)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    #[allow(dead_code)]
    pub(crate) fn pointer_entry_wrapping_write(
        &self, module: usize, item: usize,
    ) -> Option<reference::pointer_entry::EntryPointeeWrite<'_>> {
        self.results.pointer_entry_wrapping_write(&self.prepared.project.modules, &self.prepared.calls, module, item)
    }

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
