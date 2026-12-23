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
                proofs: Vec::new(),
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
    proof_declarations: Vec<ProofDeclaration>,
    typed_proof_bindings: Vec<TypedProofForBinding>,
    proof_plans: Vec<std::ops::Range<usize>>,
    proof_selectors: Vec<proof::PreparedProofSelector>,
    proof_regions: proof::PreparedProofRegions,
    proof_instances: Option<Box<proof::ProofInstantiations>>,
    live_snapshot: std::sync::Arc<()>,
    semantic_modules: std::sync::OnceLock<semantic::SemanticModuleIndex>,
    project: ScalarProject,
    calls: reference::ProjectCallSiteResults,
    integer_mode_bindings: Option<BTreeMap<String, super::integer_mode_policy::PreparedIntegerMode>>,
    check_integer_policies: Option<super::integer_mode_policy::CheckIntegerPolicies>,
    checked_access_policy: Option<super::checked_access_policy::CheckedAccessPolicy>,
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
        Self::with_proof_declarations(project, Vec::new())
    }

    pub(super) fn with_proof_declarations(
        project: ScalarProject,
        proof_declarations: Vec<ProofDeclaration>,
    ) -> Result<Self, ScalarProjectPreparationRejection> {
        let (validation, occurrence_typing, declarations, overloads) = typecheck_project_types(project);
        if !validation.diagnostics.is_empty() {
            return Err(ScalarProjectPreparationRejection::extraction_or_typing(
                validation,
            ));
        }
        let project = validation.project;
        let calls = reference::resolve_project_call_sites_with_occurrences(
            &project.modules, occurrence_typing,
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
        let semantic_modules = std::sync::OnceLock::new();
        let (proof_selectors, mut proof_plans, seeds) = if proof_declarations.is_empty() {
            (Vec::new(), Vec::new(), Vec::new())
        } else {
            let symbols = semantic_modules.get_or_init(|| semantic::SemanticModuleIndex::new(&project));
            match proof::resolve_headers(&project, &proof_declarations, &declarations, &overloads, &calls, symbols) {
                Ok(typed) => typed,
                Err(diagnostics) => return Err(ScalarProjectPreparationRejection::extraction_or_typing(
                    ScalarProjectValidation { project, diagnostics },
                )),
            }
        };
        let proof_regions = match reference::resolve_proof_families(
            &project.modules, &proof_declarations, &mut proof_plans, seeds,
        ) {
            Ok(regions) => regions,
            Err(diagnostics) => return Err(ScalarProjectPreparationRejection::extraction_or_typing(
                ScalarProjectValidation { project, diagnostics },
            )),
        };
        let mut typed_proof_bindings = Vec::new();
        let proof_plans = proof_plans.into_iter().map(|plans| {
            let start = typed_proof_bindings.len();
            typed_proof_bindings.extend(plans);
            start..typed_proof_bindings.len()
        }).collect();
        let proof_instances = (!proof_declarations.is_empty()).then(||
            Box::new(proof::ProofInstantiations::new(declarations, overloads)));
        Ok(Self {
            project, calls, proof_declarations, typed_proof_bindings, proof_plans, proof_selectors, proof_regions,
            proof_instances, semantic_modules, live_snapshot: std::sync::Arc::new(()),
            integer_mode_bindings: None, check_integer_policies: None, checked_access_policy: None,
        })
    }

    pub(in crate::scalar) fn proof_attachments(
        &self, module: &SemanticModuleId, member: &str,
    ) -> Option<std::sync::Arc<[usize]>> {
        self.proof_instances.as_ref()?.attachments(self, module, member)
    }

    /// Materialize a selected concrete instance against this Prepare's
    /// canonical identities. This is typing, not evidence of reachability.
    pub fn materialize_proof_instance(
        &self, declaration: usize, instance: &SemanticInstanceId,
    ) -> Result<std::sync::Arc<proof::PreparedProofInstance>, proof::PreparedProofInstantiationError> {
        self.proof_instances.as_ref().ok_or(proof::PreparedProofInstantiationError::WrongTarget)?
            .materialize(self, declaration, instance)
    }

    /// For an already typed arm, borrow its flattened region table from
    /// this Prepare. Never repeat resolution or assign it a lazy address.
    pub(in crate::scalar) fn verification_proof_instance(&self, declaration: usize, instance: &SemanticInstanceId)
        -> Result<std::sync::Arc<proof::PreparedProofInstance>, proof::PreparedProofInstantiationError> {
        use proof::PreparedProofInstantiationError as Error;
        match self.materialize_proof_instance(declaration, instance) {
            Err(Error::AlreadyPrepared) => {
                let regions = self.proof_regions.get(declaration).ok_or(Error::Unavailable)?;
                self.proof_instances.as_ref().ok_or(Error::Unavailable)?.retain_eager(self, declaration, instance, regions)
            }
            result => result,
        }
    }

    /// Resolve the possible concrete nominal instances for a typed
    /// logical application without choosing a body by position or name.
    pub fn semantic_proof_logical_candidates(
        &self, declaration: usize, inputs: &[SemanticType],
    ) -> SemanticLookup<Vec<SemanticInstanceId>> {
        proof::logical_candidates(self, declaration, inputs)
    }

    /// Prepare the exact generic declaration body with its original type
    /// binders. A template does not stand for any concrete instance.
    pub fn materialize_parametric_proof(
        &self, declaration: usize, template: &SemanticTemplateId,
    ) -> Result<std::sync::Arc<proof::PreparedProofInstance>, proof::PreparedProofInstantiationError> {
        self.proof_instances.as_ref().ok_or(proof::PreparedProofInstantiationError::WrongTarget)?
            .materialize_parametric(self, declaration, template)
    }

    pub(super) fn parametric_proof_region_owner(
        &self, module: &SemanticModuleId, proof: &str, template: &SemanticTemplateId,
    ) -> Option<std::sync::Arc<proof::PreparedProofInstance>> {
        let index = self.proof_declaration_in(module, proof)?;
        self.proof_instances.as_ref()?.get_parametric(index, template)
    }

    pub(super) fn prepare_parametric_proof_for_read(
        &self, module: &SemanticModuleId, proof: &str, template: &SemanticTemplateId,
    ) {
        if let Some(index) = self.proof_declaration_in(module, proof) {
            let _ = self.materialize_parametric_proof(index, template);
        }
    }

    pub(in crate::scalar) fn semantic_proof_logical_template_candidates(
        &self, declaration: usize, inputs: &[SemanticType],
    ) -> SemanticLookup<Vec<(SemanticTemplateId, Vec<SemanticType>)>> {
        proof::logical_template_candidates(self, declaration, inputs)
    }

    pub(super) fn instantiated_proof_region_owner(
        &self, module: &SemanticModuleId, proof: &str, instance: &SemanticInstanceId,
    ) -> Option<std::sync::Arc<proof::PreparedProofInstance>> {
        let index = self.proof_declaration_in(module, proof)?;
        self.proof_instances.as_ref()?.get(index, instance)
    }

    /// Revalidate live typing only; an absent or changed declaration
    /// cannot borrow validity, results, or dependencies from old evidence.
    pub(super) fn prepare_proof_region_for_read(
        &self, module: &SemanticModuleId, proof: &str, instance: &SemanticInstanceId,
    ) {
        if let Some(index) = self.proof_declaration_in(module, proof) {
            let _ = self.materialize_proof_instance(index, instance);
        }
    }

    fn proof_declaration_in(&self, module: &SemanticModuleId, proof: &str) -> Option<usize> {
        let SemanticLookup::Found(owner) = self.semantic_modules().module(&self.project, module) else { return None; };
        self.proof_declarations.iter().position(|entry| entry.source == owner.source && entry.name == proof)
    }

    /// Formal slots for one prepared proof term, in its original slot order.
    pub fn semantic_proof_inputs(
        &self, module: &SemanticModuleId, proof_name: &str, ordinal: usize,
    ) -> SemanticLookup<&[PreparedProofInput]> {
        self.proof_region(module, proof_name, ordinal).map(|(_, region)| region.parameters.as_slice())
    }

    pub(super) fn proof_region(
        &self, module: &SemanticModuleId, proof_name: &str, ordinal: usize,
    ) -> SemanticLookup<(&ProofDeclaration, &proof::PreparedProofRegion)> {
        let source = match self.semantic_modules().module(&self.project, module) {
            SemanticLookup::Found(module) => &module.source,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        let Some((index, proof)) = self.proof_declarations.iter().enumerate()
            .find(|(_, proof)| &proof.source == source && proof.name == proof_name)
        else { return SemanticLookup::Absent; };
        match self.proof_regions.get(index).and_then(|regions| regions.get(ordinal)) {
            Some(Some(region)) => SemanticLookup::Found((proof, region)),
            Some(None) => SemanticLookup::Unavailable,
            None => SemanticLookup::Absent,
        }
    }

    pub(super) fn install_integer_mode_bindings(
        &mut self, bindings: BTreeMap<String, super::integer_mode_policy::PreparedIntegerMode>,
    ) {
        self.integer_mode_bindings = Some(bindings);
    }

    pub(super) fn integer_mode_binding(&self, mode: &super::integer_mode_policy::ModeHelper)
        -> Option<&super::integer_mode_policy::PreparedIntegerMode>
    {
        self.integer_mode_bindings.as_ref()?.get(&mode.symbol())
    }

    pub(super) fn has_integer_mode_bindings(&self) -> bool { self.integer_mode_bindings.is_some() }

    /// Bind the checked-access bodies from the already selected std input.
    /// This neither changes a user module's callable inventory nor makes
    /// a check verdict part of Build preparation.
    pub fn with_effective_checked_access_policy(mut self, source: &crate::StdlibPolicySource) -> Result<Self, String> {
        if self.checked_access_policy.is_some() {
            return Err("effective checked-access policy already selected for this Prepare".into());
        }
        self.checked_access_policy = Some(super::checked_access_policy::CheckedAccessPolicy::bind(&self, source)?);
        self.refresh_live_snapshot();
        Ok(self)
    }

    pub fn effective_checked_access_policy_source(&self) -> Option<&SourceIdentity> {
        self.checked_access_policy().map(|policy| &policy.selected().source)
    }

    pub(super) fn checked_access_policy(&self) -> Option<&super::checked_access_policy::CheckedAccessPolicy> {
        self.checked_access_policy.as_ref()
    }

    /// Bind the project's already-resolved std source using the mode
    /// requests in this exact accepted Prepare. The caller isn't typed again.
    pub fn with_effective_integer_policy(mut self, source: &crate::StdlibPolicySource) -> Result<Self, String> {
        use super::integer_mode_policy::{AuthoredIntegerPolicies, generated_policy_source};
        if self.integer_mode_bindings.is_some() {
            return Err("effective integer policy already selected for this Prepare".into());
        }
        let target = self.project.modules.first().ok_or("no prepared program target")?.target_layout;
        if self.project.modules.iter().any(|module| module.target_layout != target) {
            return Err("one prepared policy must use the program's exact target layout".into());
        }
        self.check_integer_policies = Some(super::integer_mode_policy::CheckIntegerPolicies::new(source, target));
        let modes = self.calls.integer_mode_requests()?;
        if modes.is_empty() {
            self.install_integer_mode_bindings(BTreeMap::new());
            self.refresh_live_snapshot();
            return Ok(self);
        }
        let selected = SemanticModuleId::from(&generated_policy_source(&source.identity));
        if self.project.modules.iter().any(|module| SemanticModuleId::from(&module.source) == selected) {
            return Err(format!("{}: the compiler-generated policy identity already exists in this preparation", source.identity.path));
        }
        let policy = AuthoredIntegerPolicies::parse(source.identity.clone(), source.text.clone(), &source.comment_categories)?
            .prepare(&modes, target)?;
        let bindings = modes.iter().map(|mode| Ok((mode.symbol(), policy.binding(mode)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let PreparedScalarProject { project: policy_project, calls: policy_calls, .. } = policy.prepared;
        self.calls.append_closed_policy(policy_calls)?;
        self.project.modules.extend(policy_project.modules);
        self.project.initialization_order.extend(policy_project.initialization_order);
        self.semantic_modules.take();
        self.refresh_live_snapshot();
        self.install_integer_mode_bindings(bindings);
        // Retention by the host must include the actual selected source.
        source.used.store(true, std::sync::atomic::Ordering::Relaxed);
        Ok(self)
    }

    /// Translates only CST-backed policy occurrences. The ABI adapters have
    /// no authored node, so their generated positions must not leak to users.
    pub(super) fn authored_occurrence_location(
        &self, source: &SourceIdentity, range: wosy_syntax::ByteSpan,
    ) -> Option<wosy_syntax::SourceSpan> {
        let mut origins = self.integer_mode_bindings.as_ref().into_iter().flat_map(|modes| modes.values())
            .filter(|mode| mode.generated == *source);
        let Some(first) = origins.next() else {
            return Some(wosy_syntax::SourceSpan::new(source.clone(), range));
        };
        std::iter::once(first).chain(origins).find_map(|mode| mode.occurrence(range))
    }

    pub(super) fn is_runtime_policy_companion(&self, source: &SourceIdentity) -> bool {
        self.integer_mode_bindings.as_ref().is_some_and(|bindings| {
            // Every ordinary mode in this accepted Prepare uses the same
            // generated module; proof-only capsules are never in the project.
            bindings.values().next().is_some_and(|binding| &binding.generated == source)
        })
    }

    pub(super) fn is_runtime_policy_module(&self, module: &semantic::SemanticModuleId) -> bool {
        self.integer_mode_bindings.as_ref().and_then(|modes| modes.values().next())
            .is_some_and(|binding| &binding.instance.template.function.module == module)
    }

    pub(super) fn check_integer_policies(&self) -> Option<&super::integer_mode_policy::CheckIntegerPolicies> {
        self.check_integer_policies.as_ref()
    }

    pub(crate) fn prepared_integer_modes(&self)
        -> Option<&BTreeMap<String, super::integer_mode_policy::PreparedIntegerMode>>
    {
        self.integer_mode_bindings.as_ref()
    }


    pub(super) fn semantic_modules(&self) -> &semantic::SemanticModuleIndex {
        self.semantic_modules.get_or_init(|| semantic::SemanticModuleIndex::new(&self.project))
    }

    fn refresh_live_snapshot(&mut self) {
        if let Some(instances) = self.proof_instances.as_mut() {
            instances.invalidate_snapshot();
        }
        self.live_snapshot = std::sync::Arc::new(());
    }

    /// Live in-process identity, never a serializable dependency key.
    pub(crate) fn live_snapshot_token(&self) -> &std::sync::Arc<()> { &self.live_snapshot }

    /// Start independent semantic reads scoped to exactly this snapshot.
    pub fn semantic_queries(&self) -> SemanticQuerySession<'_> {
        SemanticQuerySession::new(self)
    }

    pub(super) fn semantic_namespace_target(
        &self, module: &SemanticModuleId, binding: &str,
    ) -> SemanticLookup<SemanticModuleId> {
        self.semantic_modules().namespace_target(&self.project, module, binding)
    }

    pub(super) fn semantic_target_layout(&self, module: &SemanticModuleId) -> SemanticLookup<ScalarTargetLayout> {
        self.semantic_modules().module(&self.project, module).map(|module| module.target_layout)
    }

    pub(super) fn semantic_allocator_protocol(
        &self, id: &SemanticNominalId,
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

    pub(super) fn semantic_package_callable_bindings(
        &self, project: &str, package: &str,
    ) -> SemanticLookup<Vec<(super::SemanticSymbolId, super::SemanticType)>> {
        self.semantic_modules().package_callable_bindings(&self.project, project, package)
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

    /// Observe the prepared initialization region without binding LLVM
    /// nodes or running startup validation.
    pub fn semantic_initialization(&self, module: &SemanticModuleId) -> SemanticInitializationRead<'_> {
        self.semantic_modules().initialization(&self.project, &self.calls, module)
    }

    /// Check-only declarations retained separately from executable module items.
    pub fn proof_declarations(&self) -> &[ProofDeclaration] {
        &self.proof_declarations
    }

    /// Flat inventory of all plans, not indexed by declaration.
    /// Use proof_plans when selecting a plan for a particular declaration.
    pub fn typed_proof_bindings(&self) -> &[TypedProofForBinding] {
        &self.typed_proof_bindings
    }

    /// A resolved proof binding, even if there are no concrete plans.
    pub fn proof_binding_selector(&self, declaration_ordinal: usize) -> Option<&proof::PreparedProofSelector> {
        self.proof_selectors.get(declaration_ordinal)
    }

    /// The available plans for a declaration in this Prepare snapshot.
    /// Missing plans are not evidence that an activation satisfies a proof.
    pub fn proof_plans(&self, declaration_ordinal: usize) -> &[TypedProofForBinding] {
        self.proof_plans.get(declaration_ordinal).map_or(&[], |range| &self.typed_proof_bindings[range.clone()])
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
