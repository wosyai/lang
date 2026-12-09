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
    root_array_uses: reference::ClosedRootArrayUses,
    generated_count: usize,
    inline_count: usize,
}

/// The checked owner and lowering data that only Build consumes. Never retain
/// this in the shared typed program used by symbolic Check.
#[derive(Default)]
struct BuildCallableFacts {
    generated_callables: BTreeMap<super::anonymous_callable::PreparedInlineOwner, super::anonymous_callable::PreparedGeneratedCallable>,
    inline_arms: BTreeMap<super::anonymous_callable::PreparedInlineOwner, super::anonymous_callable::PreparedAnonymousCallable>,
    inline_tree_calls: super::anonymous_callable::InlineTreeCalls,
    inline_checked_calls: super::anonymous_callable::InlineCheckedCalls,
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
        Self::new_with_access(project, None)
    }

    pub(super) fn new_with_access(
        project: ScalarProject,
        access: Option<(wosy_stdlib_source::CheckedAccessComponent, ScalarTargetLayout)>,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        Self::new_impl(project, access, None)
    }

    pub(super) fn new_anonymous_arm(
        module: ScalarModule, dependencies: Vec<ScalarModule>, checked_access: bool,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        let Some(ScalarItem::Function(arm)) = module.items.first() else {
            unreachable!("isolated callable entry is first");
        };
        assert!(arm.name.is_empty() && !module.members.contains_key(""));
        let span = arm.span;
        let source = module.source.clone();
        let access = checked_access.then(|| (wosy_stdlib_source::CheckedAccessComponent::linked(), module.target_layout));
        let order = dependencies.iter().map(|dep| dep.source.clone())
            .chain(std::iter::once(source)).collect();
        let modules = std::iter::once(module).chain(dependencies).collect();
        Self::new_impl(ScalarProject::new(modules, order), access, Some(span))
    }

    fn new_impl(
        project: ScalarProject,
        access: Option<(wosy_stdlib_source::CheckedAccessComponent, ScalarTargetLayout)>,
        isolated_anonymous_arm: Option<ByteSpan>,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        Self::finish_canonical_typing(
            super::typecheck_scalar_project_with_occurrences_for(project, isolated_anonymous_arm),
            access, isolated_anonymous_arm,
        )
    }

    pub(super) fn from_canonical_typing(
        typed: (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>),
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        Self::from_canonical_typing_with_release(typed, None)
    }

    pub(super) fn from_canonical_typing_with_release(
        typed: (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>),
        access: Option<(wosy_stdlib_source::CheckedAccessComponent, ScalarTargetLayout)>,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        Self::finish_canonical_typing(typed, access, None)
    }

    fn finish_canonical_typing(
        (mut validation, mut occurrence_typing): (ScalarProjectValidation, Vec<PreparationOccurrenceTyping>),
        access: Option<(wosy_stdlib_source::CheckedAccessComponent, ScalarTargetLayout)>,
        isolated_anonymous_arm: Option<ByteSpan>,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        if !validation.diagnostics.is_empty() {
            return Err(ScalarProjectPreparationRejection::extraction_or_typing(validation));
        }
        let require_release_checked_access = access.is_some();
        let mut checked_access = None;
        if let Some((input, target_layout)) = access
            .filter(|_| occurrence_typing.iter().any(PreparationOccurrenceTyping::needs_checked_access))
        {
            let source = SourceIdentity::new(
                input.project().to_owned(),
                input.package().to_owned(),
                input.path().to_owned(),
                input.revision().to_owned(),
            );
            if validation.project.modules.iter().any(|module| module.source == source) {
                validation.diagnostics.push(Self::access_diagnostic());
                return Err(ScalarProjectPreparationRejection::extraction_or_typing(validation));
            }
            let (fresh, diagnostics) =
                crate::parse_source_with_snapshot(source.clone(), input.text().to_owned(), &[]);
            if !diagnostics.is_empty() {
                validation.diagnostics = diagnostics;
                return Err(ScalarProjectPreparationRejection::extraction_or_typing(validation));
            }
            let ScalarSourceDeclarations { source, items, structs, enums, diagnostics, .. } =
                derive_scalar_declarations_from_cst(fresh.result().canonical_cst());
            if !diagnostics.is_empty() {
                validation.diagnostics = diagnostics;
                return Err(ScalarProjectPreparationRejection::extraction_or_typing(validation));
            }
            let mut module = ScalarModule::new(source.clone(), items, Vec::new());
            module.structs = structs;
            module.enums = enums;
            module.target_layout = target_layout;
            module.layouts = ScalarTargetLayouts::new(target_layout);
            // This release component is independent: type only the tiny leaf,
            // never replay user declaration/type analysis. Append its typed
            // rows before one shared project call-site resolution and build.
            let (helper, typed) = typecheck_scalar_project_with_occurrences(
                ScalarProject::new(vec![module], vec![source.clone()]),
            );
            if !helper.diagnostics.is_empty() {
                return Err(ScalarProjectPreparationRejection::extraction_or_typing(helper));
            }
            checked_access = helper.project.modules.first().and_then(CheckedAccessDeclarations::seal);
            if checked_access.is_none() {
                validation.diagnostics.push(Self::access_diagnostic());
                return Err(ScalarProjectPreparationRejection::extraction_or_typing(validation));
            }
            validation.project.modules.extend(helper.project.modules);
            validation.project.initialization_order.push(source);
            occurrence_typing.extend(typed);
        }
        let generated_count = occurrence_typing.iter().map(PreparationOccurrenceTyping::generated_callable_count).sum::<usize>();
        let inline_count = occurrence_typing.iter().map(PreparationOccurrenceTyping::anonymous_element_count).sum::<usize>();
        let project = validation.project;
        let calls = reference::resolve_project_call_sites_with_occurrences_for(
            &project.modules,
            occurrence_typing,
            isolated_anonymous_arm,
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
        if isolated_anonymous_arm.is_some() && (inline_count != 0 || generated_count != 0) {
            return Err(ScalarProjectPreparationRejection::extraction_or_typing(ScalarProjectValidation {
                project,
                diagnostics: vec![Diagnostic { code: "B0003".into(), severity: crate::DiagnosticSeverity::Error,
                    message: "nested inline callable lies outside the closed scalar pool".into(), labels: Vec::new(), notes: Vec::new() }],
            }));
        }
        let mut prepared = Self { project, calls, checked_access, require_release_checked_access,
            inline_count, generated_count, root_array_uses: Default::default() };
        prepared.root_array_uses = reference::close_root_array_uses(&prepared, &prepared.calls);
        Ok(prepared)
    }

    fn derive_build_callable_facts(&self) -> Result<BuildCallableFacts, Vec<Diagnostic>> {
        let mut facts = BuildCallableFacts::default();
        if self.inline_count != 0 {
            let mut arms = super::anonymous_callable::collect_prepared_inline_arms(self)?;
            if arms.len() != self.inline_count {
                return Err(vec![Diagnostic { code: "B0003".into(), severity: crate::DiagnosticSeverity::Error,
                    message: "inline callable is outside its admitted direct lexical fixed array owner".into(), labels: Vec::new(), notes: Vec::new() }]);
            }
            facts.inline_tree_calls = super::anonymous_callable::collect_prepared_inline_tree_calls(self, &mut arms)?;
            facts.inline_checked_calls = super::anonymous_callable::collect_prepared_inline_checked_calls(self, &arms)?;
            facts.inline_arms = arms;
        }
        if self.generated_count != 0 {
            facts.generated_callables = super::anonymous_callable::collect_prepared_generated_callables(self)?;
            if facts.generated_callables.len() != self.generated_count {
                return Err(vec![Diagnostic { code: "B0003".into(), severity: crate::DiagnosticSeverity::Error,
                    message: "generated callable is outside its admitted direct lexical fixed array owner".into(),
                    labels: Vec::new(), notes: Vec::new() }]);
            }
        }
        Ok(facts)
    }

    pub(crate) fn root_array_uses(&self) -> &reference::ClosedRootArrayUses {
        &self.root_array_uses
    }

    pub(crate) fn module_extent_declarations(&self) -> std::collections::HashMap<wosy_syntax::SourceSpan, reference::ModuleArrayExtentSource> {
        self.calls.module_extent_declarations(self)
    }

    fn access_diagnostic() -> crate::Diagnostic {
        crate::Diagnostic {
            code: "B0003".to_owned(),
            severity: crate::DiagnosticSeverity::Error,
            message: "invalid release checked-access component".to_owned(),
            labels: Vec::new(),
            notes: Vec::new(),
        }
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
        Self { project, calls, checked_access: None, require_release_checked_access: false, root_array_uses: Default::default(), generated_count: 0, inline_count: 0 }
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

    pub(crate) fn has_closed_shared_scalar_reader(&self, module: usize, declaration: ByteSpan) -> bool {
        self.calls.has_closed_shared_scalar_reader(module, declaration)
    }

    pub(crate) fn module_scalar_aliases(&self) -> std::collections::HashMap<SourceSpan, Vec<SourceSpan>> {
        self.calls.module_scalar_aliases(&self.project)
    }

    pub(crate) fn callable_module_replacement_owners(
        &self, module: usize, item: usize,
    ) -> std::collections::BTreeSet<(String, Vec<(usize, bool)>)> {
        let Some(sites) = self.calls.function_body(module, item, None) else { return Default::default(); };
        let source_module = &self.project.modules[module];
        let names: std::collections::HashMap<_, _> = source_module.items.iter().filter_map(|item| {
            let ScalarItem::Binding(binding) = item else { return None; };
            Some((binding.name_span, &binding.name))
        }).collect();
        let mut requirements: std::collections::BTreeSet<_> = sites.module_replacement_requirements(&source_module.source)
            .into_iter().filter_map(|(span, conditions)|
            Some(((*names.get(&span)?).clone(), conditions))
        ).collect();
        let functions: std::collections::HashMap<_, _> = source_module.items.iter().enumerate().filter_map(|(index, item)| {
            let ScalarItem::Function(function) = item else { return None; };
            Some((function.name_span, index))
        }).collect();
        let mut visited = std::collections::HashSet::new();
        let mut pending = vec![sites];
        while let Some(body) = pending.pop() {
            for site in &body.sites {
                let ResolvedCallTarget::ModuleCallable { source, declaration_span, .. } = &site.target
                    else { continue; };
                if source != &source_module.source || !visited.insert(*declaration_span) { continue; }
                let Some(callee) = functions.get(declaration_span)
                    .and_then(|&index| self.calls.function_body(module, index, None)) else { continue; };
                // The callee's parameter indices belong to its own frame.
                for (span, _) in callee.module_replacement_requirements(source) {
                    if let Some(name) = names.get(&span) {
                        requirements.insert(((*name).clone(), Vec::new()));
                    }
                }
                pending.push(callee);
            }
        }
        requirements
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

    pub(super) fn finish(mut self) -> ScalarProjectValidation {
        if self.checked_access.is_none() && self.inline_count == 0 && self.generated_count == 0 {
            return finish_project_validation(self.project, &self.calls);
        }
        // Legacy explicit validation remains a Build-side consumer. It is not
        // used by the shared preparation entry point or symbolic Check.
        let callables = match self.derive_build_callable_facts() {
            Ok(facts) => facts,
            Err(diagnostics) => return ScalarProjectValidation { project: self.project, diagnostics },
        };
        let results = reference::analyze_project_references_with_inline_build_facts(&self.project.modules, &self.calls,
            reference::ReferenceCapture { call_points: false, private_runtime_reads: self.checked_access.is_some(), ..Default::default() },
            Some(&callables.inline_checked_calls));
        if self.checked_access.is_none() {
            let errors = results.install(&mut self.project.modules);
            return ScalarProjectValidation { project: self.project,
                diagnostics: errors.iter().map(ReferenceAnalysisError::diagnostic).collect() };
        }
        let (_, pending_errors) = results.finalize_private_runtime_reads(&self.project, &self.calls, true, false, &BTreeMap::new(), &BTreeMap::new(), &BTreeMap::new());
        let mut errors = results.install(&mut self.project.modules);
        errors.extend(pending_errors);
        ScalarProjectValidation {
            project: self.project,
            diagnostics: errors.iter().map(ReferenceAnalysisError::diagnostic).collect(),
        }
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

// Exact source-to-helper handoff. It does not authorize emitting a checked
// address until lowering also has the actual backing/extent pair.
#[cfg(test)]
pub(super) struct ProjectedCheckedIndexBody<'a> {
    nodes: &'a control::CallableBodyCallNodes<'a>,
    evidence: control::projected_extents::ProjectedExtents<'a>,
    helper: &'a CheckedAccessDeclarations,
}

#[cfg(test)]
impl<'a> ProjectedCheckedIndexBody<'a> {
    pub(super) fn resolve(
        &self, place: &super::ScalarPlace,
    ) -> Option<(&'a CheckedAccessDeclarations, control::projected_extents::PreparedProjectedAccess<'a>)> {
        let super::ScalarPlace::Index { base, index, .. } = place else { return None; };
        let super::ScalarPlace::Field { base: owner, field: super::ScalarFieldReference::Resolved(field), .. } =
            base.as_ref() else { return None; };
        let control::NamedPlaceRootIdentity::Lexical(binding) = self.nodes.named_place_root(owner)? else { return None; };
        let ordinal = reference::OccurrenceOrdinal(self.nodes.place_ordinal(place)?);
        let selector = reference::OccurrenceOrdinal(self.nodes.expression_ordinal(index)?);
        let prepared = self.evidence.access_at_place(ordinal)?;
        (prepared.place == ordinal && prepared.owner == binding && prepared.field == field && prepared.index == selector)
            .then_some((self.helper, prepared))
    }
}

pub(crate) struct CheckedConcreteBody {
    prepared: PreparedScalarProject,
    results: reference::ProjectReferenceResults,
    plan: crate::scalar::ClosedBody,
}

impl CheckedConcreteBody {
    pub(crate) fn function(&self) -> &ScalarFunction {
        let ScalarItem::Function(body) = &self.prepared.project.modules[0].items[0]
            else { unreachable!("checked specialized body") };
        body
    }
    pub(crate) fn plan(&self) -> &crate::scalar::ClosedBody { &self.plan }
    pub(crate) fn cfg(&self) -> &ScalarReferenceCfg {
        self.results.reference_cfg(0, 0, None).expect("concrete writer CFG")
    }
    pub(crate) fn nodes(&self) -> Result<control::CallableBodyCallNodes<'_>, String> {
        self.prepared.bind_callable_body_call_nodes(0, 0, None, &self.function().body)
    }
}

pub struct ScalarBuildValidation<'a> {
    projected_owner_lowering: bool,
    prepared: &'a PreparedScalarProject,
    callables: BuildCallableFacts,
    results: reference::ProjectReferenceResults,
    private_runtime_reads: reference::aggregate::PrivateRuntimeReadPlans,
    concrete_runtime_writers: BTreeMap<reference::aggregate::BodyKey, Vec<(Vec<ScalarType>, CheckedConcreteBody)>>,
    concrete_tree_receivers: BTreeMap<reference::aggregate::BodyKey, Vec<(Vec<ScalarType>, CheckedConcreteBody)>>,
    concrete_tree_producers: BTreeMap<reference::aggregate::BodyKey, Vec<(Vec<ScalarType>, CheckedConcreteBody)>>,
    concrete_checked_producers: BTreeMap<reference::aggregate::BodyKey, HashMap<Vec<ScalarTypeIdentity>, CheckedConcreteBody>>,
    mixed_checked_producers: BTreeMap<reference::aggregate::BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    generic_checked_receivers: Vec<reference::aggregate::CheckedGenericReceiver>,
    generic_checked_relays: BTreeMap<reference::aggregate::BodyKey, BTreeSet<usize>>,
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

    pub(crate) fn generated_callables(&self) -> impl Iterator<Item = (
        super::anonymous_callable::PreparedInlineOwner, &super::anonymous_callable::PreparedGeneratedCallable
    )> {
        self.callables.generated_callables.iter().map(|(owner, arm)| (*owner, arm))
    }

    pub(crate) fn inline_arms(&self) -> impl Iterator<Item = (
        super::anonymous_callable::PreparedInlineOwner, &super::anonymous_callable::PreparedAnonymousCallable
    )> {
        self.callables.inline_arms.iter().map(|(owner, arm)| (*owner, arm))
    }

    #[cfg(test)]
    pub(super) fn into_reference_results_and_inline_arms(self) ->
        (reference::ProjectReferenceResults, BTreeMap<super::anonymous_callable::PreparedInlineOwner,
            super::anonymous_callable::PreparedAnonymousCallable>)
    {
        (self.results, self.callables.inline_arms)
    }

    pub(super) fn into_reference_results(self) -> reference::ProjectReferenceResults {
        self.results
    }


    pub(crate) fn aggregate(&self, reservations: &AggregateReservations) -> Result<ClosedAggregates, String> {
        let mut result = self.results.closed_aggregates(&self.prepared.project, &self.prepared.calls, reservations, self.projected_owner_lowering_enabled(), &self.private_runtime_reads.projected)?;
        result.install_private_runtime_reads(&self.private_runtime_reads, reservations)?;
        result.install_generic_projected_receivers(&self.generic_checked_receivers, &self.generic_checked_relays,
            &self.mixed_checked_producers, reservations)?;
        result.install_inline_checked_receivers(&self.prepared.project, &self.prepared.calls,
            &self.callables.inline_checked_calls, &self.results, reservations, &self.generic_checked_relays,
            |body, actual| self.concrete_checked_producers.get(&body).is_some_and(|variants| variants.contains_key(actual)))?;
        Ok(result)
    }

    pub(crate) fn module_tree_aliases(&self) -> &HashMap<SourceSpan, Vec<SourceSpan>> {
        &self.private_runtime_reads.module_tree_aliases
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

    pub(crate) fn requires_generic_runtime_writer(
        &self, key: crate::scalar::reference::aggregate::BodyKey, substitutions: &BTreeMap<String, ScalarType>,
    ) -> Result<bool, String> {
        let Some(instances) = self.private_runtime_reads.generic_writers.get(&key) else { return Ok(false); };
        let ScalarItem::Function(function) = &self.prepared.project.modules[key.0].items[key.1] else {
            return Err("generic runtime writer lost its typed declaration".into());
        };
        let concrete = function.generic_parameters.iter().map(|p| substitutions.get(&p.name).map(scalar_type_identity))
            .collect::<Option<Vec<_>>>().ok_or("generic runtime writer lost its exact specialization arguments")?;
        if instances.iter().any(|arguments| arguments.iter().map(scalar_type_identity).eq(concrete.iter().cloned())) {
            Ok(true)
        } else {
            Err("generic runtime writer specialization is outside the sealed call census".into())
        }
    }

    pub(crate) fn concrete_runtime_writer(
        &self, key: crate::scalar::reference::aggregate::BodyKey,
        substitutions: &BTreeMap<String, ScalarType>,
    ) -> Result<Option<&CheckedConcreteBody>, String> {
        if !self.requires_generic_runtime_writer(key, substitutions)? { return Ok(None); }
        let ScalarItem::Function(template) = &self.prepared.project.modules[key.0].items[key.1]
            else { return Err("generic writer declaration".into()); };
        let concrete = template.generic_parameters.iter().map(|param| scalar_type_identity(&substitutions[&param.name]))
            .collect::<Vec<_>>();
        self.concrete_runtime_writers.get(&key).into_iter().flatten().find_map(|(args, writer)|
            args.iter().map(scalar_type_identity).eq(concrete.iter().cloned()).then_some(Some(writer)))
            .ok_or_else(|| "missing checked concrete runtime writer".into())
    }

    pub(super) fn closed_inline_tree_result(&self) -> Option<control::ClosedProjectedOwner> {
        let ScalarItem::Function(function) = self.prepared.project.modules.first()?.items.first()? else { return None; };
        if !function.name.is_empty() || function.body.unsafe_context || !self.diagnostics.is_empty() {
            return None;
        }
        let ScalarType::Callable { outputs, .. } = &function.signature else { return None; };
        let [output] = outputs.outputs.as_slice() else { return None; };
        let ScalarType::RuntimeArray { element, .. } = &output.ty else { return None; };
        let sites = self.prepared.calls.function_body(0, 0, None)?;
        if sites.has_declared_unsafe_calls() { return None; }
        let mut returned = sites.structure.blocks.get(sites.structure.root.0)?.final_outputs();
        let exact = returned.next().filter(|output| output.output == 0)?;
        if returned.next().is_some() { return None; }
        self.results.projected_array_extents(0, 0, None)?
            .closed_indexed_tree_return(&BTreeMap::new(), exact.expression, element)
    }

    /// A checked result from an isolated authored callable must carry an
    /// exact original owner, not merely the signature's shared reference.
    pub(super) fn closed_inline_checked_result(&self) -> Option<control::ClosedProjectedOwner> {
        let ScalarItem::Function(function) = self.prepared.project.modules.first()?.items.first()? else {
            return None;
        };
        if !function.name.is_empty() || function.body.unsafe_context || !self.diagnostics.is_empty() {
            return None;
        }
        let ScalarType::Callable { outputs, .. } = &function.signature else { return None; };
        let [output] = outputs.outputs.as_slice() else { return None; };
        let ScalarType::CheckedReference { inner, mutability } = &output.ty
            else { return None; };
        if !reference::aggregate::ordinary_value(inner) { return None; }
        let sites = self.prepared.calls.function_body(0, 0, None)?;
        if sites.has_declared_unsafe_calls() { return None; }
        let mut returned = sites.structure.blocks.get(sites.structure.root.0)?.final_outputs();
        let exact = returned.next().filter(|output| output.output == 0)?;
        if returned.next().is_some() { return None; }
        let query = self.results.projected_array_extents(0, 0, None)?;
        if let Some((_, _, _, field)) = query.checked_returned_backing(exact.expression) {
            let lanes = projected_fields(&self.prepared.project, field)?;
            query.closed_checked_returned_owner(&lanes, exact.expression)
        } else {
            query.closed_indexed_checked_alternatives_for_mode(&self.prepared.project, exact.expression, inner, *mutability)
        }
    }

    pub(crate) fn concrete_indexed_tree_receiver(
        &self, key: crate::scalar::reference::aggregate::BodyKey,
        substitutions: &BTreeMap<String, ScalarType>,
    ) -> Result<Option<&CheckedConcreteBody>, String> {
        if !self.private_runtime_reads.generic_tree_receivers.contains_key(&key) { return Ok(None); }
        let ScalarItem::Function(template) = &self.prepared.project.modules[key.0].items[key.1]
            else { return Err("generic indexed tree receiver declaration changed".into()); };
        let concrete = template.generic_parameters.iter().map(|param|
            substitutions.get(&param.name).map(scalar_type_identity)).collect::<Option<Vec<_>>>()
            .ok_or("incomplete concrete indexed tree receiver signature")?;
        self.concrete_tree_receivers.get(&key).into_iter().flatten().find_map(|(args, body)|
            args.iter().map(scalar_type_identity).eq(concrete.iter().cloned()).then_some(Some(body)))
            .ok_or_else(|| "missing qualified concrete indexed tree receiver".into())
    }

    pub(crate) fn concrete_indexed_tree_producer(
        &self, key: reference::aggregate::BodyKey,
        substitutions: &BTreeMap<String, ScalarType>,
    ) -> Result<Option<&CheckedConcreteBody>, String> {
        let Some(bodies) = self.concrete_tree_producers.get(&key) else { return Ok(None); };
        let ScalarItem::Function(template) = &self.prepared.project.modules[key.0].items[key.1]
            else { return Err("generic indexed tree producer declaration changed".into()); };
        let concrete = template.generic_parameters.iter().map(|param|
            substitutions.get(&param.name).map(scalar_type_identity)).collect::<Option<Vec<_>>>()
            .ok_or("incomplete concrete indexed tree producer signature")?;
        Ok(bodies.iter().enumerate().find_map(|(index, (args, body))|
            (self.private_runtime_reads.generic_tree_producers.contains(&(key, index))
                && args.iter().map(scalar_type_identity).eq(concrete.iter().cloned())).then_some(body)))
    }

    pub(crate) fn concrete_projected_checked_producer(
        &self, key: reference::aggregate::BodyKey,
        substitutions: &BTreeMap<String, ScalarType>,
    ) -> Result<Option<&CheckedConcreteBody>, String> {
        let Some(bodies) = self.concrete_checked_producers.get(&key) else { return Ok(None); };
        let ScalarItem::Function(template) = &self.prepared.project.modules[key.0].items[key.1]
            else { return Err("generic checked result declaration changed".into()); };
        let actual = template.generic_parameters.iter().map(|formal|
            substitutions.get(&formal.name).map(scalar_type_identity)).collect::<Option<Vec<_>>>()
            .ok_or("incomplete concrete checked result signature")?;
        bodies.get(&actual).map(Some).ok_or_else(|| "missing qualified typed checked result".into())
    }

    fn prepare_indexed_tree_instance(
        &self, key: reference::aggregate::BodyKey, arguments: &[ScalarType],
    ) -> Result<(PreparedScalarProject, reference::ProjectReferenceResults, BuildCallableFacts), String> {
        let project = &self.prepared.project;
        let source = project.modules.get(key.0).ok_or("generic indexed tree source")?;
        let Some(ScalarItem::Function(template)) = source.items.get(key.1)
            else { return Err("generic indexed tree declaration".into()); };
        let error = || format!("could not prove exact concrete indexed ownership in {}", template.name);
        if key.2.is_some() || template.generic_parameters.len() != arguments.len() { return Err(error()); }
        let substitutions = template.generic_parameters.iter().zip(arguments)
            .map(|(param, actual)| (param.name.clone(), actual.clone())).collect();
        let mut concrete = template.clone();
        concrete.generic_parameters.clear();
        concrete.signature = substitute_type(&concrete.signature, &substitutions);
        super::resolution::substitute_projected_body_types(&mut concrete.body, &substitutions);

        let mut declarations = HashMap::new();
        for (module, row) in project.modules.iter().enumerate() {
            for (item, declaration) in row.items.iter().enumerate() {
                if let ScalarItem::Function(function) = declaration {
                    declarations.insert((&row.source, function.name_span), (module, item, None));
                }
            }
        }
        // Capture exactly the original named dependencies of each selected
        // occurrence (including an authored generated-array factory).
        let mut bodies = BTreeSet::new();
        let mut pending = vec![key];
        while let Some(body @ (module, item, arm)) = pending.pop() {
            if !bodies.insert(body) { continue; }
            let cfg = self.reference_cfg(module, item, arm).ok_or_else(error)?;
            let sites = self.prepared.calls.function_body(module, item, arm).ok_or_else(error)?;
            for point in &cfg.initial_points {
                if let CfgPointKind::Call { target: ResolvedCallTarget::ModuleCallable {
                    source, declaration_span, concrete: ConcreteCallSelection::Declaration,
                }, .. } = &point.kind {
                    pending.push(*declarations.get(&(source, *declaration_span)).ok_or_else(error)?);
                }
            }
            for declared in sites.callable_escapes.iter().chain(sites.prepared_module_value_dependencies()) {
                if let Some(&needed) = declarations.get(&(&declared.source, declared.range)) {
                    pending.push(needed);
                }
            }
        }
        let mut selected = BTreeMap::<usize, Vec<ScalarItem>>::new();
        for (module, item, arm) in bodies {
            if (module, item, arm) != key {
                selected.entry(module).or_default().push(project.modules[module].items[item].clone());
            }
        }
        let expected = self.prepared.checked_access().ok_or_else(error)?;
        let mut modules = Vec::with_capacity(project.modules.len());
        for module in std::iter::once(key.0).chain((0..project.modules.len()).filter(|&module| module != key.0)) {
            let original = &project.modules[module];
            if original.source == expected.source { continue; }
            let mut items = selected.remove(&module).unwrap_or_default();
            if module == key.0 { items.insert(0, ScalarItem::Function(concrete.clone())); }
            let mut snapshot = ScalarModule::new(original.source.clone(), items, original.namespace_bindings.clone());
            snapshot.structs = original.structs.clone();
            snapshot.enums = original.enums.clone();
            snapshot.target_layout = original.target_layout;
            snapshot.layouts = ScalarTargetLayouts::new(original.target_layout);
            modules.push(snapshot);
        }
        let order = project.initialization_order.iter().filter(|source| **source != expected.source).cloned().collect();
        let prepared = PreparedScalarProject::new_with_access(ScalarProject::new(modules, order),
            Some((wosy_stdlib_source::CheckedAccessComponent::linked(), source.target_layout)))
            .map_err(|failure| format!("{}: {}", error(), failure.diagnostics.first()
                .map_or("typed occurrence preparation failed", |diagnostic| diagnostic.message.as_str())))?;
        let actual = prepared.checked_access().ok_or_else(error)?;
        if actual.source != expected.source || actual.in_extent != expected.in_extent || actual.non_null != expected.non_null {
            return Err(error());
        }
        let callables = prepared.derive_build_callable_facts()
            .map_err(|errors| format!("{}: {}", error(), errors.first().map_or("callable Build qualification failed", |d| d.message.as_str())))?;
        let results = reference::analyze_project_references_with_inline_build_facts(
            &prepared.project.modules, &prepared.calls,
            reference::ReferenceCapture { call_points: true, private_runtime_reads: true, projected_owners: true, ..Default::default() },
            Some(&callables.inline_checked_calls),
        );
        Ok((prepared, results, callables))
    }

    fn exact_tree_shape_layouts(
        &self, prepared: &PreparedScalarProject, shape: &control::projected_tree::IndexedTreeShape,
    ) -> bool {
        let ScalarType::Struct(root) = &shape.root_element else { return false; };
        let location = |project: &ScalarProject, id: &ScalarStructId| project.modules.iter()
            .find(|module| module.source == id.source).and_then(|module| module.layouts.aggregate(id)).cloned();
        std::iter::once(root).chain(shape.nodes.iter().filter_map(|node|
            if let ScalarType::Struct(id) = &node.element { Some(id) } else { None })).all(|id| {
                location(&self.prepared.project, id).is_some_and(|original|
                    location(&prepared.project, id).as_ref() == Some(&original))
            })
    }

    fn prepare_concrete_tree_receiver(
        &self, key: reference::aggregate::BodyKey, arguments: &[ScalarType],
    ) -> Result<CheckedConcreteBody, String> {
        let (prepared, results, callables) = self.prepare_indexed_tree_instance(key, arguments)?;
        let project = &self.prepared.project;
        let ScalarItem::Function(template) = &project.modules[key.0].items[key.1] else { unreachable!() };
        let error = || format!("could not prove exact concrete indexed ownership in {}", template.name);
        // Staged module/item ordinals are local to this exact checked instance.
        // Rebind each qualified provider by original source and declaration,
        // requiring equal physical aggregate layouts in both projects.
        let mut producers: reference::aggregate::ConcreteTreeProductions = BTreeMap::new();
        for (module, row) in prepared.project.modules.iter().enumerate() {
            let Some(original_module) = project.modules.iter().position(|original| original.source == row.source)
                else { continue; };
            let original = &project.modules[original_module];
            for (item, declaration) in row.items.iter().enumerate() {
                let ScalarItem::Function(function) = declaration else { continue; };
                if function.generic_parameters.is_empty() { continue; }
                let Some(original_item) = original.items.iter().position(|entry|
                    matches!(entry, ScalarItem::Function(declared) if declared.name_span == function.name_span
                        && declared.name == function.name && declared.signature == function.signature))
                else { continue; };
                let provider = (original_module, original_item, None);
                let Some(instances) = self.concrete_tree_producers.get(&provider) else { continue; };
                for (index, (actual, body)) in instances.iter().enumerate() {
                    if !self.private_runtime_reads.generic_tree_producers.contains(&(provider, index)) { continue; }
                    let plan = body.plan.projected_tree.as_ref().ok_or_else(error)?;
                    if !self.exact_tree_shape_layouts(&prepared, plan.result_tree_shape().ok_or_else(error)?) {
                        return Err(error());
                    }
                    producers.entry((module, item, None)).or_default().push((actual.clone(), plan.clone()));
                }
            }
        }
        let (plans, errors) = results.finalize_private_runtime_reads(&prepared.project, &prepared.calls, true, true, &producers, &callables.inline_tree_calls, &callables.inline_checked_calls);
        if !results.errors().is_empty() || !errors.is_empty() || !plans.generic_tree_receivers.is_empty() {
            let first = results.errors().iter().chain(&errors).next().map(ReferenceAnalysisError::diagnostic);
            return Err(format!("{}: {}", error(), first.as_ref()
                .map_or("unsealed nested receiver", |diagnostic| diagnostic.message.as_str())));
        }
        let receiver = plans.projected.get(&(0, 0, None)).ok_or_else(error)?;
        if receiver.received_trees.is_empty() || receiver.result_tree_shape().is_some()
            || !receiver.formal_trees.is_empty() || !receiver.tree_handoffs.is_empty()
        { return Err(error()); }
        // Every rederived provider must name an original closed producer
        // with the same nominal layout, shape, physical rows and sidecar.
        for (&(module, item, arm), projected) in &plans.projected {
            let Some(shape) = projected.result_tree_shape() else { continue; };
            let row = &prepared.project.modules[module];
            let ScalarItem::Function(function) = &row.items[item] else { return Err(error()); };
            let old_module = project.modules.iter().position(|module| module.source == row.source).ok_or_else(error)?;
            let old_item = project.modules[old_module].items.iter().position(|item|
                matches!(item, ScalarItem::Function(original) if original.name_span == function.name_span))
                .ok_or_else(error)?;
            let expected = self.private_runtime_reads.projected.get(&(old_module, old_item, arm))
                .and_then(|provider| provider.result_tree_shape()).ok_or_else(error)?;
            if shape != expected || !self.exact_tree_shape_layouts(&prepared, shape) { return Err(error()); }
        }
        let mut plan = crate::scalar::ClosedBody::default();
        plan.projected_tree = Some(receiver.clone());
        Ok(CheckedConcreteBody { prepared, results, plan })
    }

    fn prepare_concrete_projected_checked_producer(
        &self, key: reference::aggregate::BodyKey, arguments: &[ScalarType],
    ) -> Result<CheckedConcreteBody, String> {
        let (prepared, results, _callables) = self.prepare_indexed_tree_instance(key, arguments)?;
        let ScalarItem::Function(function) = &prepared.project.modules[0].items[0] else { unreachable!() };
        let error = || format!("could not prove exact instantiated checked projected result in {}", function.name);
        let ScalarType::Callable { parameters, outputs } = &function.signature else { return Err(error()); };
        let [output] = outputs.outputs.as_slice() else { return Err(error()); };
        let ScalarType::CheckedReference { inner, mutability } = &output.ty
            else { return Err(error()); };
        if function.body.unsafe_context || !reference::aggregate::ordinary_value(inner)
            || !parameters.iter().all(reference::aggregate::ordinary_value) || !results.errors().is_empty()
        { return Err(error()); }
        let sites = prepared.calls.function_body(0, 0, None).ok_or_else(error)?;
        if sites.has_declared_unsafe_calls() { return Err(error()); }
        let mut root = sites.structure.blocks.get(sites.structure.root.0).ok_or_else(error)?.final_outputs();
        let returned = root.next().filter(|output| output.output == 0).ok_or_else(error)?;
        if root.next().is_some() { return Err(error()); }
        let query = results.projected_array_extents(0, 0, None).ok_or_else(error)?;
        let plan = if let Some((_, _, _, field)) = query.checked_returned_backing(returned.expression) {
            projected_fields(&prepared.project, field)
                .and_then(|lanes| query.closed_checked_returned_owner(&lanes, returned.expression))
        } else { query.closed_indexed_checked_alternatives_for_mode(&prepared.project, returned.expression, inner, *mutability) }.ok_or_else(error)?;
        let nominal: BTreeSet<&ScalarStructId> = plan.elements.keys().map(|field| &field.structure)
            .chain(plan.indexed_installs.values().flat_map(|install| std::iter::once(&install.field.structure)
                .chain(match &install.element { ScalarType::Struct(id) => Some(id), _ => None }))).collect();
        let layout = |project: &ScalarProject, id: &ScalarStructId| project.modules.iter()
            .find(|module| module.source == id.source).and_then(|module| module.layouts.aggregate(id)).cloned();
        if nominal.into_iter().any(|id| !layout(&self.prepared.project, id).is_some_and(|expected|
            layout(&prepared.project, id) == Some(expected)))
        { return Err(error()); }
        drop(root);
        let mut body = crate::scalar::ClosedBody::default();
        body.projected_checked_return = Some(plan);
        Ok(CheckedConcreteBody { prepared, results, plan: body })
    }

    fn prepare_concrete_tree_producer(
        &self, key: reference::aggregate::BodyKey, arguments: &[ScalarType],
    ) -> Result<CheckedConcreteBody, String> {
        let (prepared, results, _callables) = self.prepare_indexed_tree_instance(key, arguments)?;
        let ScalarItem::Function(function) = &prepared.project.modules[0].items[0] else { unreachable!() };
        let error = || format!("could not prove exact concrete indexed tree production in {}", function.name);
        let ScalarType::Callable { parameters, outputs } = &function.signature else { return Err(error()); };
        let [output] = outputs.outputs.as_slice() else { return Err(error()); };
        let ScalarType::RuntimeArray { element, .. } = &output.ty else { return Err(error()); };
        if !typecheck::is_module_private_name(&function.name) || function.body.unsafe_context
            || !parameters.iter().all(reference::aggregate::ordinary_value) || !results.errors().is_empty()
        { return Err(error()); }
        let sites = prepared.calls.function_body(0, 0, None).ok_or_else(error)?;
        let mut root = sites.structure.blocks.get(sites.structure.root.0).ok_or_else(error)?.final_outputs();
        let returned = root.next().filter(|output| output.output == 0).ok_or_else(error)?;
        if root.next().is_some() { return Err(error()); }
        let query = results.projected_array_extents(0, 0, None).ok_or_else(error)?;
        let owner = query.closed_indexed_tree_return(&BTreeMap::new(), returned.expression, element)
            .ok_or_else(error)?;
        if !self.exact_tree_shape_layouts(&prepared, owner.result_tree_shape().ok_or_else(error)?) { return Err(error()); }
        drop(root);
        let mut plan = crate::scalar::ClosedBody::default();
        plan.projected_tree = Some(owner);
        Ok(CheckedConcreteBody { prepared, results, plan })
    }

    fn prepare_concrete_runtime_writer(
        &self, key: crate::scalar::reference::aggregate::BodyKey,
        substitutions: &BTreeMap<String, ScalarType>,
    ) -> Result<CheckedConcreteBody, String> {
        let source = self.prepared.project.modules.get(key.0).ok_or("generic writer source")?;
        let Some(ScalarItem::Function(template)) = source.items.get(key.1) else { return Err("generic writer declaration".into()); };
        let error = || format!("could not prove the concrete projected runtime writer {}", template.name);
        let mut function = template.clone();
        function.name = "_checked_projected_runtime_writer".into();
        function.generic_parameters.clear();
        function.signature = substitute_type(&function.signature, substitutions);
        super::resolution::substitute_projected_body_types(&mut function.body, substitutions);
        let ScalarType::Callable { parameters, outputs } = &function.signature else { return Err(error()); };
        if !reference::aggregate::private_runtime_write_signature(parameters, &outputs.outputs)
            && !reference::aggregate::private_runtime_copy_write_signature(parameters, &outputs.outputs)
            && !reference::aggregate::private_runtime_whole_row_signature(parameters, &outputs.outputs)
            && !reference::aggregate::private_runtime_copy_return_signature(parameters, &outputs.outputs) {
            return Err(error());
        }
        // A generic instantiated with a caller-declared row must retype
        // against its original nominal declarations, not the callee's
        // name table or a layout that merely has the same byte size.
        let mut pending = Vec::new();
        if let Some(ScalarType::CheckedReference { inner, .. }) = parameters.first() {
            if let ScalarType::RuntimeArray { element, .. } = inner.as_ref() {
                if let ScalarType::Struct(id) = element.as_ref() {
                    pending.push(id.clone());
                }
            }
        }
        let mut rows = BTreeSet::new();
        let mut nominal_modules = BTreeMap::<usize, Vec<ScalarStruct>>::new();
        while let Some(id) = pending.pop() {
            if !rows.insert(id.clone()) { continue; }
            let (module, owner) = self.prepared.project.modules.iter().enumerate()
                .find(|(_, module)| module.source == id.source && module.target_layout == source.target_layout)
                .ok_or_else(error)?;
            let declaration = owner.structs.iter().find(|row| row.id == id).ok_or_else(error)?;
            for field in &declaration.fields {
                if let ScalarType::Struct(dependency) = &field.ty { pending.push(dependency.clone()); }
            }
            nominal_modules.entry(module).or_default().push(declaration.clone());
        }
        let mut module = ScalarModule::new(source.source.clone(), vec![ScalarItem::Function(function)], Vec::new());
        module.target_layout = source.target_layout;
        module.layouts = ScalarTargetLayouts::new(source.target_layout);
        module.structs = nominal_modules.remove(&key.0).unwrap_or_default();
        let mut modules = vec![module];
        for (module, declarations) in nominal_modules {
            let identity = self.prepared.project.modules[module].source.clone();
            let mut nominal = ScalarModule::new(identity, Vec::new(), Vec::new());
            nominal.target_layout = source.target_layout;
            nominal.layouts = ScalarTargetLayouts::new(source.target_layout);
            nominal.structs = declarations;
            modules.push(nominal);
        }
        let order = modules.iter().map(|module| module.source.clone()).collect();
        let prepared = PreparedScalarProject::new_with_access(
            ScalarProject::new(modules, order),
            Some((wosy_stdlib_source::CheckedAccessComponent::linked(), source.target_layout)),
        ).map_err(|_| error())?;
        for id in &rows {
            let geometry = |project: &ScalarProject| project.modules.iter()
                .find(|module| module.source == id.source)
                .and_then(|module| module.layouts.aggregate(id)).cloned();
            let original = geometry(&self.prepared.project).ok_or_else(error)?;
            if geometry(&prepared.project) != Some(original) { return Err(error()); }
        }
        let original = self.prepared.checked_access().ok_or_else(error)?;
        let actual = prepared.checked_access().ok_or_else(error)?;
        if original.source != actual.source || original.in_extent != actual.in_extent ||
            original.non_null != actual.non_null { return Err(error()); }
        let results = reference::analyze_project_references_with_call_points(
            &prepared.project.modules, &prepared.calls,
            reference::ReferenceCapture { call_points: true, private_runtime_reads: true, projected_owners: false, ..Default::default() },
        );
        let ScalarItem::Function(function) = &prepared.project.modules[0].items[0] else { return Err(error()); };
        let row_policy = match &function.signature {
            ScalarType::Callable { parameters, outputs }
                if reference::aggregate::private_runtime_whole_row_signature(parameters, &outputs.outputs) =>
            {
                let Some(ScalarType::Struct(id)) = parameters.get(2) else { return Err(error()); };
                Some(prepared.project.modules.iter().find(|module| module.source == id.source)
                    .and_then(|module| module.structs.iter().find(|row| row.id == *id))
                    .ok_or_else(error)?.copy_policy)
            }
            _ => None,
        };
        let plan = results.concrete_runtime_writer_plan(function, row_policy).ok_or_else(error)?;
        Ok(CheckedConcreteBody { prepared, results, plan })
    }

    pub(crate) fn projected_owner_lowering_enabled(&self) -> bool {
        self.projected_owner_lowering
    }

    pub(crate) fn needs_projected_borrow_caller(&self, module: usize, item: usize, arm: Option<usize>) -> bool {
        self.private_runtime_reads.projected.contains_key(&(module, item, arm))
    }

    pub(crate) fn closed_projected_owner(
        &self, module: usize, item: usize, arm: Option<usize>, nodes: &control::CallableBodyCallNodes<'_>,
    ) -> Option<control::ClosedProjectedOwner> {
        self.closed_projected_owner_with_calls(module, item, arm, nodes, &BTreeSet::new())
    }

    pub(super) fn closed_projected_owner_with_calls(
        &self, module: usize, item: usize, arm: Option<usize>, nodes: &control::CallableBodyCallNodes<'_>,
        scalar_calls: &BTreeSet<CfgPointId>,
    ) -> Option<control::ClosedProjectedOwner> {
        if !self.diagnostics.is_empty() || self.prepared.checked_access().is_none() {
            return None;
        }
        let ScalarItem::Function(function) = self.prepared.project.modules.get(module)?.items.get(item)? else { return None; };
        let function = match arm { Some(i) => function.overload_arms.get(i)?, None => function };
        if function.body.unsafe_context || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
            || !nodes.belongs_to(self.prepared.calls.function_body(module, item, arm)?, &function.body)
        { return None; }
        let ScalarType::Callable { outputs, .. } = &function.signature else { return None; };
        let [output] = outputs.outputs.as_slice() else { return None; };
        let unit = output.ty == ScalarType::Unit;
        if !unit && !reference::aggregate::ordinary_value(&output.ty) { return None; }
        if let Some(owner) = self.private_runtime_reads.projected.get(&(module, item, arm)) {
            return Some(owner.clone());
        }
        let facts = self.results.callable_point_facts(module, item, arm)?;
        let cfg = self.results.reference_cfg(module, item, arm)?;
        if let Some(owner) = control::fixed_owner::close(&function.body, nodes, cfg, facts) {
            return Some(owner);
        }
        let mut fields = facts.projected_array_accesses.values().map(|access| &access.field)
            .chain(facts.indexed_owner_installs.values().filter_map(|install| install.carrier.as_ref().map(|(_, field)| field)))
            .chain(facts.indexed_carrier_roots.keys().map(|(_, field)| field))
            .chain(facts.indexed_carrier_installs.values().map(|((_, field), _)| field))
            .peekable();
        let lanes = if fields.peek().is_some() { projected_field_lanes(&self.prepared.project, fields)? }
            else if !facts.indexed_owner_installs.is_empty() { BTreeMap::new() }
            else { return None; };
        let extents = self.results.projected_array_extents(module, item, arm)?;
        if unit { extents.closed_owners(&lanes, HashMap::new()) }
        else { extents.closed_plain_scalar_owner(&lanes, scalar_calls) }
    }

    #[cfg(test)]
    pub(super) fn projected_checked_index_body<'b>(
        &'b self, module: usize, item: usize, nodes: &'b control::CallableBodyCallNodes<'b>,
    ) -> Option<ProjectedCheckedIndexBody<'b>> {
        if !self.diagnostics.is_empty() { return None; }
        let ScalarItem::Function(function) = self.prepared.project.modules.get(module)?.items.get(item)? else { return None; };
        if !nodes.belongs_to(self.prepared.calls.function_body(module, item, None)?, &function.body) {
            return None;
        }
        Some(ProjectedCheckedIndexBody { nodes,
            evidence: self.results.projected_array_extents(module, item, None)?,
            helper: self.prepared.checked_access()?,
        })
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

pub(super) fn projected_field_lanes<'a>(
    project: &ScalarProject, fields: impl IntoIterator<Item = &'a ScalarStructFieldId>,
) -> Option<BTreeMap<ScalarStructFieldId, ScalarType>> {
    projected_field_lanes_by(fields, |id| project.modules.iter()
        .find(|module| module.source == id.source)?
        .structs.iter().find(|structure| structure.id == *id))
}

pub(super) fn projected_field_lanes_by<'a, 'p>(
    fields: impl IntoIterator<Item = &'a ScalarStructFieldId>,
    lookup: impl Fn(&ScalarStructId) -> Option<&'p ScalarStruct>,
) -> Option<BTreeMap<ScalarStructFieldId, ScalarType>> {
    let mut lanes = BTreeMap::new();
    let mut visited = BTreeSet::new();
    for field in fields {
        if visited.insert(&field.structure) {
            lanes.extend(projected_fields_by(field, &lookup)?);
        } else if !lanes.contains_key(field) {
            return None;
        }
    }
    (!lanes.is_empty()).then_some(lanes)
}

pub(super) fn projected_fields(
    project: &ScalarProject, id: &ScalarStructFieldId,
) -> Option<BTreeMap<ScalarStructFieldId, ScalarType>> {
    projected_fields_by(id, &|id| project.modules.iter()
        .find(|module| module.source == id.source)?
        .structs.iter().find(|structure| structure.id == *id))
}

fn projected_fields_by<'p>(
    id: &ScalarStructFieldId, lookup: &impl Fn(&ScalarStructId) -> Option<&'p ScalarStruct>,
) -> Option<BTreeMap<ScalarStructFieldId, ScalarType>> {
    let structure = lookup(&id.structure)?;
    if structure.fields.get(id.index)?.id != *id { return None; }
    let mut lanes = BTreeMap::new();
    for field in &structure.fields {
        if let ScalarType::RuntimeArray { element, .. } = &field.ty {
            if !(reference::aggregate::ordinary_value(element) || matches!(element.as_ref(), ScalarType::Struct(id)
                    if lookup(id).is_some_and(|row| matches!(row.copy_policy, CopyPolicy::Copy | CopyPolicy::Move))))
                || lanes.insert(field.id.clone(), element.as_ref().clone()).is_some()
            { return None; }
        } else if !reference::aggregate::ordinary_value(&field.ty) {
            return None;
        }
    }
    lanes.contains_key(id).then_some(lanes)
}

#[cfg(test)]
pub(crate) fn analyze_scalar_build_without_projected(prepared: &PreparedScalarProject) -> ScalarBuildValidation<'_> {
    analyze_scalar_build_mode(prepared, false)
}

pub fn analyze_scalar_build(prepared: &PreparedScalarProject) -> ScalarBuildValidation<'_> {
    analyze_scalar_build_mode(prepared, prepared.checked_access().is_some())
}

fn analyze_scalar_build_mode(
    prepared: &PreparedScalarProject, projected_owners: bool,
) -> ScalarBuildValidation<'_> {
    let (callables, preparation_diagnostics) = match prepared.derive_build_callable_facts() {
        Ok(facts) => (facts, Vec::new()),
        Err(diagnostics) => (BuildCallableFacts::default(), diagnostics),
    };
    let results = if preparation_diagnostics.is_empty() {
        reference::analyze_project_references_with_inline_build_facts(
            &prepared.project.modules,
            &prepared.calls,
            reference::ReferenceCapture { call_points: true, private_runtime_reads: prepared.checked_access.is_some(), projected_owners: prepared.checked_access.is_some(), checked_retirement: true },
            Some(&callables.inline_checked_calls),
        )
    } else { reference::ProjectReferenceResults::default() };
    let mut diagnostics = preparation_diagnostics;
    let failed_callable_preparation = !diagnostics.is_empty();
    diagnostics.extend(results.errors().iter().map(ReferenceAnalysisError::diagnostic));
    let mut validation = ScalarBuildValidation {
        projected_owner_lowering: projected_owners,
        prepared,
        callables,
        results,
        private_runtime_reads: Default::default(),
        concrete_runtime_writers: BTreeMap::new(),
        concrete_tree_receivers: BTreeMap::new(),
        concrete_tree_producers: BTreeMap::new(),
        concrete_checked_producers: BTreeMap::new(),
        mixed_checked_producers: BTreeMap::new(),
        generic_checked_receivers: Vec::new(),
        generic_checked_relays: BTreeMap::new(),
        diagnostics,
    };
    if failed_callable_preparation { return validation; }
    if projected_owners && prepared.checked_access.is_some() && validation.diagnostics.is_empty() {
        let requests = validation.results.indexed_tree_producer_requests(&prepared.project, &prepared.calls)
            .unwrap_or_default();
        for (key, instances) in requests {
            let mut checked = Vec::new();
            for arguments in instances {
                let Ok(body) = validation.prepare_concrete_tree_producer(key, &arguments)
                    else { checked.clear(); break; };
                checked.push((arguments, body));
            }
            if !checked.is_empty() { validation.concrete_tree_producers.insert(key, checked); }
        }
    }
    let shapes = validation.concrete_tree_producers.iter().map(|(&key, instances)| (key,
        instances.iter().map(|(args, body)| (args.clone(), body.plan.projected_tree.as_ref()
            .expect("concrete producer tree").clone())).collect())).collect();
    let (plans, pending_errors) = validation.results.finalize_private_runtime_reads(
        &prepared.project, &prepared.calls, prepared.checked_access.is_some(), projected_owners, &shapes, &validation.callables.inline_tree_calls, &validation.callables.inline_checked_calls,
    );
    if projected_owners && prepared.checked_access.is_some() && validation.diagnostics.is_empty() {
        let cohorts = validation.results.checked_projected_generic_cohorts(&prepared.project, &prepared.calls,
            &validation.callables.inline_checked_calls, &plans.projected).unwrap_or_default();
        for cohort in cohorts {
            let mut optional_by_recipe: BTreeMap<_, Vec<_>> = cohort.ordinary_producers.iter().map(|(&key, plan)|
                (key, vec![plan.checked_indexed_alternatives.as_ref().is_some_and(|choice| !choice.nulls.is_empty())])).collect();
            let Some(qualified) = cohort.recipes.into_iter().map(|(key, variants)| {
                let mut optional = Vec::with_capacity(variants.len());
                let qualified = variants.into_iter().map(|arguments| {
                    let concrete = validation.prepare_concrete_projected_checked_producer(key, &arguments).ok()?;
                    optional.push(concrete.plan.projected_checked_return.as_ref()
                        .and_then(|plan| plan.checked_indexed_alternatives.as_ref())
                        .is_some_and(|choice| !choice.nulls.is_empty()));
                    Some((arguments.iter().map(scalar_type_identity).collect::<Vec<_>>(), concrete))
                }).collect::<Option<HashMap<_, _>>>()?;
                optional_by_recipe.insert(key, optional);
                Some((key, qualified))
            }).collect::<Option<BTreeMap<_, _>>>() else { continue; };
            let Some(receivers) = cohort.receivers.into_iter().map(|(body, call, used, root, variants, mode)| {
                if variants.is_empty() { return None; }
                let optional = variants.iter().try_fold(false, |found, &(recipe, variant)|
                    optional_by_recipe.get(&recipe)?.get(variant).map(|&candidate| found || candidate))?;
                (!optional || used.optional()).then_some((body, call, used.with_optional(optional), root, mode))
            }).collect::<Option<Vec<_>>>() else { continue; };
            if cohort.relays.iter().any(|(body, ordinal)| validation.generic_checked_relays.get(body)
                .is_some_and(|prior| prior != ordinal))
            { continue; }
            validation.mixed_checked_producers.extend(cohort.ordinary_producers);
            validation.generic_checked_relays.extend(cohort.relays);
            validation.generic_checked_receivers.extend(receivers);
            validation.concrete_checked_producers.extend(qualified);
        }
    }
    for (&body, uses) in &validation.callables.inline_tree_calls {
        if let Some(occurrence) = uses.calls.keys().find(|occurrence| !plans.projected.get(&body)
            .is_some_and(|plan| plan.received_trees.contains_key(occurrence)))
        {
            let module = &prepared.project.modules[body.0];
            let sites = prepared.calls.function_body(body.0, body.1, body.2);
            let range = sites.and_then(|sites| sites.call_occurrences.iter().find(|call| call.ordinal.0 == *occurrence))
                .and_then(|call| sites?.sites.get(call.site)).map(|site| site.source_span.range)
                .unwrap_or_else(|| match &module.items[body.1] {
                    ScalarItem::Function(function) => function.name_span,
                    _ => unreachable!("prepared inline callable body"),
                });
            let message = "inline owning callable lacks a sealed exact result receiver".to_owned();
            validation.diagnostics.push(Diagnostic {
                code: "B0003".into(), severity: crate::DiagnosticSeverity::Error, message: message.clone(),
                labels: vec![crate::DiagnosticLabel { kind: crate::DiagnosticLabelKind::Primary,
                    span: SourceSpan::new(module.source.clone(), range), message }],
                notes: Vec::new(),
            });
        }
    }
    validation.private_runtime_reads = plans;
    validation.diagnostics.extend(pending_errors.iter().map(ReferenceAnalysisError::diagnostic));
    if validation.diagnostics.is_empty() {
        for (&key, instances) in &validation.private_runtime_reads.generic_writers {
            let row = &prepared.project.modules[key.0];
            let ScalarItem::Function(template) = &row.items[key.1] else { unreachable!("generic writer declaration") };
            for arguments in instances {
                let substitutions = template.generic_parameters.iter().zip(arguments)
                    .map(|(formal, actual)| (formal.name.clone(), actual.clone())).collect();
                match validation.prepare_concrete_runtime_writer(key, &substitutions) {
                    Ok(writer) => validation.concrete_runtime_writers.entry(key).or_default().push((arguments.clone(), writer)),
                    Err(message) => validation.diagnostics.push(Diagnostic {
                        code: "B0003".into(), severity: crate::DiagnosticSeverity::Error,
                        labels: vec![crate::DiagnosticLabel {
                            kind: crate::DiagnosticLabelKind::Primary,
                            span: SourceSpan::new(row.source.clone(), template.name_span),
                            message: message.clone(),
                        }],
                        message, notes: Vec::new(),
                    }),
                }
            }
        }
    }
    if validation.diagnostics.is_empty() {
        for (&key, instances) in &validation.private_runtime_reads.generic_tree_receivers {
            let row = &prepared.project.modules[key.0];
            let ScalarItem::Function(template) = &row.items[key.1] else { unreachable!("generic tree receiver declaration") };
            for arguments in instances {
                match validation.prepare_concrete_tree_receiver(key, arguments) {
                    Ok(body) => validation.concrete_tree_receivers.entry(key).or_default().push((arguments.clone(), body)),
                    Err(message) => validation.diagnostics.push(Diagnostic {
                        code: "B0003".into(), severity: crate::DiagnosticSeverity::Error,
                        labels: vec![crate::DiagnosticLabel {
                            kind: crate::DiagnosticLabelKind::Primary,
                            span: SourceSpan::new(row.source.clone(), template.name_span),
                            message: message.clone(),
                        }],
                        message, notes: Vec::new(),
                    }),
                }
            }
        }
    }
    validation
}

#[cfg(test)]
mod tests;
