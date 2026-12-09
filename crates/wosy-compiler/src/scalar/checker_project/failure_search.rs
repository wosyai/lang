//! Run-local authored path budget. No values form part of structural identity.
use std::{rc::Rc, collections::{HashMap, HashSet}, num::NonZeroUsize};
use wosy_syntax::{SourceIdentity, SourceSpan};
use num_bigint::{BigInt, BigUint};
use super::{OccurrenceOrdinal, PreparedCallable, ScalarType};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(in super::super) enum PathStep {
    Startup(SourceIdentity),
    CallableRoot(SourceSpan),
    ObservedPrefix(Rc<super::ordered_float_prefix::ObservedTrace>),
    /// Encodes an exact open recursive prefix without replaying the
    /// same branch and call each time another depth is selected.
    IndependentlyRankedPrefix { prefix:Rc<IndependentRankedPrefix>, depth:BigInt },
    RankedSourceEdge { guard:SourceSpan, backedge:SourceSpan, accepted:bool, depth:u128 },
    // Exact repetitions of the same original branches and self-call,
    // followed later by the matching number of ordinary returns.
    RepeatedPureTail { decisions: Rc<Vec<PathStep>>, backedge: SourceSpan, depth: u128 },
    RepeatedPureTailReturns { backedge: SourceSpan, depth: u128 },
    RepeatedPureTailCycle { phases: Rc<Vec<PathStep>>, depth: u128 },
    RepeatedPureTailCycleReturns { phases: Rc<Vec<(SourceSpan, u128)>>, depth: u128 },
    Namespace { binding: SourceSpan, target: SourceIdentity },
    Call(SourceSpan),
    Return(SourceSpan),
    Output(SourceSpan),
    // Deterministic ordered refutation within one separately authenticated
    // concrete startup call, identified by its original occurrence.
    ConcreteInitializerRefutation { call:SourceSpan, position:usize },
    MatchArm(SourceSpan),
    Branch { condition: SourceSpan, accepted: bool },
}

#[derive(Debug,Eq,PartialEq)]
pub(in super::super) struct IndependentRankedPrefix {
    ingress:Vec<PathStep>,
    branch:SourceSpan,
    taken:bool,
    backedge:SourceSpan,
    fingerprint:u64,
}

impl IndependentRankedPrefix {
    pub(super) fn new(ingress:Vec<PathStep>,branch:SourceSpan,taken:bool,backedge:SourceSpan)->Self {
        use std::hash::{DefaultHasher,Hash,Hasher};
        let mut hash=DefaultHasher::new();
        ingress.hash(&mut hash);
        branch.hash(&mut hash);
        taken.hash(&mut hash);
        backedge.hash(&mut hash);
        Self {ingress,branch,taken,backedge,fingerprint:hash.finish()}
    }
}

impl std::hash::Hash for IndependentRankedPrefix {
    fn hash<H:std::hash::Hasher>(&self,hash:&mut H) {hash.write_u64(self.fingerprint);}
}

#[derive(Debug, Eq, Hash, PartialEq)]
struct FailurePath {
    steps: Vec<PathStep>,
    directive: SourceSpan,
}

pub(super) enum Admission { Duplicate, Selected, SelectedAndStop }

/// Selects a structural, already-authenticated diagnostic path. Route planners
/// and proof continuation determine whether another observation is needed; the
/// budget itself neither selects routes nor evaluates proof expressions.
struct AuthoredPathBudget {
    remaining: usize,
    unbounded:bool,
    selected: HashSet<FailurePath>,
    #[cfg(test)]
    selected_in_order: Vec<Vec<PathStep>>,
}

impl AuthoredPathBudget {
    fn new(remaining: usize) -> Self {
        Self { remaining, unbounded:false, selected: HashSet::new(),
            #[cfg(test)]
            selected_in_order: Vec::new(),
        }
    }

    fn is_pristine(&self, cap: NonZeroUsize) -> bool {
        !self.unbounded && self.remaining == cap.get() && self.selected.is_empty()
    }

    fn admit(&mut self, path: FailurePath) -> Option<Admission> {
        if self.remaining == 0 { return None; }
        #[cfg(test)]
        let observed = path.steps.clone();
        if !self.selected.insert(path) { return Some(Admission::Duplicate); }
        #[cfg(test)]
        self.selected_in_order.push(observed);
        if self.unbounded {return Some(Admission::Selected);}
        self.remaining -= 1;
        Some(if self.remaining == 0 { Admission::SelectedAndStop } else { Admission::Selected })
    }
}


#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum StartupProofRole { Bare, Ranked, Aggregate, Cited }

pub(super) struct StartupProofObservation {
    pub(super) target: PreparedCallable,
    pub(super) site: SourceSpan,
    pub(super) directive_position: usize,
    pub(super) parameters: Vec<ScalarType>,
    pub(super) arguments: Vec<BigInt>,
    pub(super) returned: BigInt,
}

pub(super) struct WideRankObservation {
    pub(super) target: PreparedCallable,
    pub(super) site: SourceSpan,
    pub(super) outer: Option<SourceSpan>,
    pub(super) arguments: Vec<BigInt>,
    pub(super) returned: BigInt,
}

pub(super) struct PointeeRoute {
    pub(super) startup_site: OccurrenceOrdinal,
    pub(super) caller: PreparedCallable,
    pub(super) callee: PreparedCallable,
    pub(super) pending_calls: HashSet<OccurrenceOrdinal>,
}

/// Original typed direct contextual edges and the number of activations
/// required by the admitted straight-line startup. Distinct caller bodies
/// may share occurrence ordinals; the prepared parent is part of the key.
pub(super) struct ContextualStartupRoster {
    pub(super) root_site: OccurrenceOrdinal,
    pub(super) entry: PreparedCallable,
    pub(super) pending: HashMap<(PreparedCallable, OccurrenceOrdinal), (PreparedCallable, BigUint)>,
}

impl ContextualStartupRoster {
    pub(super) fn expects(&self, parent: PreparedCallable, site: OccurrenceOrdinal, target: PreparedCallable) -> bool {
        self.pending.get(&(parent, site)).is_some_and(|(expected, count)| *expected == target && count.bits() != 0)
    }

    pub(super) fn observe(&mut self, parent: PreparedCallable, site: OccurrenceOrdinal, target: PreparedCallable) -> Option<()> {
        let key = (parent, site);
        let (expected, count) = self.pending.get_mut(&key)?;
        if *expected != target || count.bits() == 0 { return None; }
        *count -= 1u8;
        if count.bits() == 0 { self.pending.remove(&key); }
        Some(())
    }
}

pub(super) struct MixedContextStartup {
    pub(super) root_site: OccurrenceOrdinal,
    pub(super) entry_site: OccurrenceOrdinal,
    pub(super) entry_target: PreparedCallable,
    pub(super) bridge: Option<PreparedCallable>,
    pub(super) entry: PreparedCallable,
    pub(super) pending_leaves: std::collections::VecDeque<(OccurrenceOrdinal, PreparedCallable)>,
    pub(super) returned_context: bool,
    pub(super) finished: bool,
    pub(super) refuted_after_named: Vec<usize>,
    pub(super) dependent_requires: HashSet<OccurrenceOrdinal>,
}

pub(in super::super) type SharedStartupTrace = std::rc::Rc<std::cell::RefCell<StartUpSearch>>;

pub(in super::super) struct StartUpSearch {
    budget: AuthoredPathBudget,
    prefix: Vec<PathStep>,
    work: usize,
    #[cfg(test)]
    pub(super) plain_history_frames: usize,
    invalid: bool,
    pub(super) proof_free_scalar_initializers: bool,
    pub(super) typed_named_call_stack: bool,
    pub(super) has_bare_startup: bool,
    pub(super) multi_scalar_bare: HashSet<PreparedCallable>,
    pub(super) forwarding_bare: HashSet<PreparedCallable>,
    pub(super) named_cross_source: bool,
    pub(super) named_observations: Vec<StartupProofObservation>,
    required_sites: HashMap<SourceIdentity, HashMap<OccurrenceOrdinal, (PreparedCallable, StartupProofRole)>>,
    pub(super) retain_after_cutoff: bool,
    finish_dormant_startup: bool,
    pub(super) metered_frames: bool,
    pub(super) cited_routes: HashMap<PreparedCallable, (OccurrenceOrdinal, PreparedCallable)>,
    pub(super) pointee_route: Option<PointeeRoute>,
    pub(super) contextual_roster: Option<ContextualStartupRoster>,
    pub(super) mixed_context: Option<MixedContextStartup>,
    pub(super) ranked_target: Option<PreparedCallable>,
    pub(super) ranked_observations: Vec<StartupProofObservation>,
    pub(super) binary_ranked_value: Option<super::BinaryRankedValue>,
    pub(super) wide_rank_recipe: Option<Rc<super::ranked::CappedTailRecipe>>,
    pub(super) wide_rank_observations: Vec<WideRankObservation>,
    pub(super) pending_wide_forward: Option<(SourceSpan, SourceSpan, Vec<BigInt>)>,
    #[cfg(test)]
    pub(super) ranked_entries: Vec<BigInt>,
}

impl StartUpSearch {
    pub(super) fn new(root: &SourceIdentity, cap: NonZeroUsize) -> Self {
        Self::with_budget(root, cap.get(), false)
    }

    pub(super) fn all_authored(root:&SourceIdentity)->Self {
        // The nonzero field preserves the existing continuation test;
        // admission never decreases it in this explicitly uncapped mode.
        let mut search=Self::with_budget(root,1,false);
        search.budget.unbounded=true;
        search
    }

    pub(super) fn is_unbounded(&self)->bool {self.budget.unbounded}
    pub(super) fn selected_count(&self)->usize {self.budget.selected.len()}

    // The intact typed observer still needs its original reachable
    // returns after the ordinary output budget is exhausted. Those
    // proof-only steps reserve no more authored paths.
    pub(super) fn with_named_boundary_coverage(root: &SourceIdentity, cap: NonZeroUsize) -> Self {
        Self::with_budget(root, cap.get(), true)
    }

    pub(super) fn retain_typed_boundary_walk(&mut self) {
        // In a mixed typed catalog, enrolled array sites do not account
        // for all reachable scalar theorem activations.
        self.finish_dormant_startup = true;
    }

    fn with_budget(root: &SourceIdentity, remaining: usize, finish_dormant_startup: bool) -> Self {
        Self { budget: AuthoredPathBudget::new(remaining), prefix: vec![PathStep::Startup(root.clone())],
            work: 0, invalid: false,
            #[cfg(test)]
            plain_history_frames: 0, proof_free_scalar_initializers: false, typed_named_call_stack: false, has_bare_startup: false, multi_scalar_bare: HashSet::new(), forwarding_bare: HashSet::new(), named_cross_source: false, named_observations: Vec::new(), required_sites: HashMap::new(), retain_after_cutoff: false, finish_dormant_startup, metered_frames: false, cited_routes: HashMap::new(),
            pointee_route: None, contextual_roster: None, mixed_context: None, ranked_target: None, binary_ranked_value: None, ranked_observations: Vec::new(), wide_rank_recipe: None, wide_rank_observations: Vec::new(), pending_wide_forward: None,
            #[cfg(test)]
            ranked_entries: Vec::new(),
        }
    }

    /// A separately prepared proof-bearing package whose command budget
    /// was already spent. It has no authored admission from its first item.
    pub(super) fn formal_only(root: &SourceIdentity) -> Self {
        Self::with_budget(root, 0, true)
    }

    pub(in super::super) fn branch(&mut self, condition: SourceSpan, accepted: bool) -> Option<()> {
        self.append(PathStep::Branch { condition, accepted })
    }

    pub(in super::super) fn discard_predicate_branches(&mut self, count: usize) -> Option<()> {
        let keep = self.prefix.len().checked_sub(count)?;
        if !self.prefix[keep..].iter().all(|step| matches!(step, PathStep::Branch { .. })) {
            return None;
        }
        self.prefix.truncate(keep);
        Some(())
    }

    pub(in super::super) fn append(&mut self, step: PathStep) -> Option<()> {
        let cost = if let PathStep::ObservedPrefix(trace) = &step {
            trace.physical_cost
        } else { 1 };
        super::super::checker_flow::charge_call_work(&mut self.work, cost)?;
        self.prefix.push(step);
        Some(())
    }

    pub(super) fn admit(&mut self, directive: SourceSpan) -> Option<Admission> {
        super::super::checker_flow::charge_call_work(&mut self.work, self.prefix.len().saturating_add(1))?;
        self.budget.admit(FailurePath { steps: self.prefix.clone(), directive })
    }

    pub(super) fn admit_observed_startup_call(
        &mut self, call: &SourceSpan, history: Rc<super::ordered_float_prefix::ObservedTrace>,
        directive: SourceSpan,
    ) -> Option<Admission> {
        let cost = self.prefix.len().checked_add(history.physical_cost)?.checked_add(2)?;
        super::super::checker_flow::charge_call_work(&mut self.work, cost)?;
        let mut steps = self.prefix.clone();
        steps.push(PathStep::Call(call.clone()));
        steps.push(PathStep::ObservedPrefix(history));
        self.budget.admit(FailurePath {steps, directive})
    }

    pub(super) fn admit_concrete_initializer(&mut self, call:&SourceSpan, position:usize,
        directive:SourceSpan) -> Option<Admission> {
        super::super::checker_flow::charge_call_work(&mut self.work,self.prefix.len().checked_add(1)?)?;
        let mut steps=self.prefix.clone();
        steps.push(PathStep::ConcreteInitializerRefutation {call:call.clone(),position});
        self.budget.admit(FailurePath {steps,directive})
    }

    pub(super) fn admit_callable(
        &mut self, declaration: SourceSpan, history: impl IntoIterator<Item = super::super::checker_flow::CallableHistoryStep>,
        directive: SourceSpan, modules: &[super::ScalarModule],
    ) -> Option<Admission> {
        use super::super::checker_flow::CallableHistoryStep;
        super::super::checker_flow::charge_call_work(&mut self.work, 2)?;
        let root = declaration.source.clone();
        if directive.source.project != root.project || directive.source.package != root.package { return None; }
        let mut steps = vec![PathStep::CallableRoot(declaration)];
        for step in history {
            super::super::checker_flow::charge_call_work(&mut self.work, 1)?;
            let at = |range| SourceSpan::new(root.clone(), range);
            let provider_at = |owner, range| -> Option<SourceSpan> {
                let module: &super::ScalarModule = modules.get(owner)?;
                let source = &module.source;
                if source==&root {return None;}
                let package=source.project==root.project && source.package==root.package;
                // A scoped direct-call proof can also report a branch from
                // its exact declared dependency. That does not create an
                // independent dependency root or fabricate a provider span.
                let namespace=||modules.iter().find(|module|module.source==root).is_some_and(|module|
                    module.namespace_bindings.iter().any(|target|target.target==*source));
                if !package && !namespace() {return None;}
                Some(SourceSpan::new(source.clone(), range))
            };
            steps.push(match step {
                CallableHistoryStep::Branch(span, accepted) => PathStep::Branch { condition: at(span), accepted },
                CallableHistoryStep::ProviderBranch(owner, span, accepted) =>
                    PathStep::Branch { condition: provider_at(owner, span)?, accepted },
                CallableHistoryStep::MatchArm(span) => PathStep::MatchArm(at(span)),
                CallableHistoryStep::ProviderMatchArm(owner, span) => PathStep::MatchArm(provider_at(owner, span)?),
                CallableHistoryStep::Call(span) => PathStep::Call(at(span)),
                CallableHistoryStep::Return(span) => PathStep::Return(at(span)),
                CallableHistoryStep::ProviderCall(owner, span) => PathStep::Call(provider_at(owner, span)?),
                CallableHistoryStep::ProviderReturn(owner, span) => PathStep::Return(provider_at(owner, span)?),
                // The projected rank route authenticates a same-module
                // declaration before recording these original spans.
                CallableHistoryStep::RankedSourceEdge(guard,backedge,accepted,depth) =>
                    PathStep::RankedSourceEdge {guard:at(guard),backedge:at(backedge),accepted,depth},
                CallableHistoryStep::ObservedFloatTrace(_) | CallableHistoryStep::UnresolvedRankedReturn(_) => return None,
            });
        }
        self.budget.admit(FailurePath { steps, directive })
    }

    pub(super) fn admit_independent_ranked_callable(
        &mut self, declaration:SourceSpan, plan:&super::range_envelopes::RankedScalarFailureDepths,
        depth:BigInt, directive:SourceSpan,
    ) -> Option<Admission> {
        if !plan.depths.covers_closed(&depth,&depth) {return None;}
        let same_owner=|site:&SourceSpan| site.source.project==declaration.source.project
            && site.source.package==declaration.source.package;
        if !same_owner(&directive) || plan.prefix.branch.source!=directive.source
            || plan.prefix.backedge.source!=directive.source
        {return None;}
        super::super::checker_flow::charge_call_work(&mut self.work,2)?;
        let steps=vec![PathStep::CallableRoot(declaration),PathStep::IndependentlyRankedPrefix {
            prefix:Rc::clone(&plan.prefix),depth,
        }];
        self.budget.admit(FailurePath {steps,directive})
    }

    pub(super) fn admit_observed_callable(
        &mut self, declaration: SourceSpan, history: Rc<super::ordered_float_prefix::ObservedTrace>,
        directive: SourceSpan,
    ) -> Option<Admission> {
        // The producer exclusively admits this exact prepared callable
        // lane. Check the same source identity just like an exact local
        // body and retain every canonical observed call/branch event.
        if declaration.source != directive.source { return None; }
        super::super::checker_flow::charge_call_work(&mut self.work, history.physical_cost.checked_add(2)?)?;
        let steps = vec![PathStep::CallableRoot(declaration), PathStep::ObservedPrefix(history)];
        self.budget.admit(FailurePath { steps, directive })
    }

    pub(super) fn admit_checked_occurrence(
        &mut self, declaration: SourceSpan, linked_site: Option<SourceSpan>, directive: SourceSpan,
    ) -> Option<Admission> {
        // The shared independent cursor has already produced this
        // refutation and its typed witness. Only select the structural
        // diagnostic identity: a source requirement, or an authenticated
        // access occurrence entering the original sealed stdlib requirement.
        let mut steps = vec![PathStep::CallableRoot(declaration.clone())];
        match linked_site {
            Some(site) if site.source == declaration.source && super::is_linked_access_source(&directive.source) =>
                steps.push(PathStep::Call(site)),
            None if directive.source == declaration.source => {}
            _ => return None,
        }
        super::super::checker_flow::charge_call_work(&mut self.work, steps.len().checked_add(1)?)?;
        self.budget.admit(FailurePath { steps, directive })
    }

    // The ordinary post-startup transport can represent this exact search
    // state. Refuse any history or proof mode not represented by the codec.
    pub(super) fn checkpoint_work(&self, root: &SourceIdentity, cap: NonZeroUsize) -> Option<usize> {
        let Self {
            budget, prefix, work, invalid, proof_free_scalar_initializers, typed_named_call_stack,
            has_bare_startup, multi_scalar_bare, forwarding_bare, named_cross_source, named_observations,
            required_sites, retain_after_cutoff, finish_dormant_startup, metered_frames,
            cited_routes, pointee_route, contextual_roster, mixed_context, ranked_target,
            ranked_observations, binary_ranked_value, wide_rank_recipe, wide_rank_observations, pending_wide_forward,
            #[cfg(test)] plain_history_frames: _,
            #[cfg(test)] ranked_entries: _,
        } = self;
        (budget.is_pristine(cap) && matches!(prefix.as_slice(), [PathStep::Startup(source)] if source == root)
            && !invalid && *proof_free_scalar_initializers && !typed_named_call_stack
            && !has_bare_startup && multi_scalar_bare.is_empty() && forwarding_bare.is_empty() && !named_cross_source
            && named_observations.is_empty() && required_sites.is_empty()
            && !retain_after_cutoff && !finish_dormant_startup && !metered_frames
            && cited_routes.is_empty() && pointee_route.is_none() && contextual_roster.is_none()
            && mixed_context.is_none() && ranked_target.is_none() && ranked_observations.is_empty()
            && binary_ranked_value.is_none() && wide_rank_recipe.is_none() && wide_rank_observations.is_empty()
            && pending_wide_forward.is_none()).then_some(*work)
    }

    pub(super) fn restore_checkpoint_work(root: &SourceIdentity, cap: NonZeroUsize, work: usize) -> Option<Self> {
        let mut search = Self::new(root, cap);
        search.proof_free_scalar_initializers = true;
        super::super::checker_flow::charge_call_work(&mut search.work, work)?;
        Some(search)
    }

    pub(super) fn remaining(&self) -> usize { self.budget.remaining }
    pub(super) fn invalidate(&mut self) { self.invalid = true; }
    pub(super) fn enroll_proof_sites(&mut self, target: PreparedCallable, role: StartupProofRole, sites: &[OccurrenceOrdinal]) -> Option<()> {
        let Some(PathStep::Startup(root)) = self.prefix.first() else { return None; };
        let root = root.clone();
        self.enroll_source_proof_sites(target, role, sites.iter().map(|site| (&root, *site)))
    }

    pub(super) fn enroll_source_proof_sites<'a>(&mut self, target: PreparedCallable, role: StartupProofRole,
        sites: impl ExactSizeIterator<Item = (&'a SourceIdentity, OccurrenceOrdinal)>) -> Option<()> {
        super::super::checker_flow::charge_call_work(&mut self.work, sites.len())?;
        // At least one actual observation means the existing required-site
        // continuation, not the dormant-only lane, owns the stopping point.
        if sites.len() != 0 {
            self.finish_dormant_startup = false;
            self.has_bare_startup |= role == StartupProofRole::Bare;
        }
        for (source, site) in sites {
            if self.required_sites.entry(source.clone()).or_default().insert(site, (target, role)).is_some() { return None; }
        }
        Some(())
    }

    pub(super) fn required_site(&self, source: &SourceIdentity, site: OccurrenceOrdinal) -> Option<&(PreparedCallable, StartupProofRole)> {
        self.required_sites.get(source)?.get(&site)
    }

    pub(super) fn take_required_site(&mut self, source: &SourceIdentity, site: OccurrenceOrdinal) -> Option<(PreparedCallable, StartupProofRole)> {
        let sites = self.required_sites.get_mut(source)?;
        let record = sites.remove(&site)?;
        if sites.is_empty() { self.required_sites.remove(source); }
        Some(record)
    }

    pub(super) fn pending_proof_sites(&self) -> bool {
        !self.required_sites.is_empty()
    }

    pub(super) fn charge_plain_history_frame(&mut self, body: &super::FunctionCallSites) -> Option<()> {
        super::super::checker_flow::charge_call_work(&mut self.work, super::named_exact_frame_cost(body)?)?;
        #[cfg(test)]
        { self.plain_history_frames += 1; }
        Some(())
    }

    pub(super) fn charge_proof_frame(&mut self, body: &super::FunctionCallSites) -> Option<()> {
        if self.metered_frames {
            super::super::checker_flow::charge_call_work(&mut self.work, super::named_exact_frame_cost(body)?)?;
        }
        Some(())
    }

    pub(super) fn charge_formal_replay(&mut self, activations: usize, per_activation: usize) -> Option<()> {
        super::super::checker_flow::charge_call_work(&mut self.work, activations.saturating_mul(per_activation))
    }

    pub(super) fn allows_qualified_scalar_proof(&self, caller: &SourceIdentity, site: OccurrenceOrdinal, target: (usize, usize)) -> bool {
        self.named_cross_source && matches!(self.required_site(caller, site),
                Some((prepared, StartupProofRole::Bare | StartupProofRole::Ranked)) if *prepared == target)
    }

    pub(super) fn has_aggregate_site(&self, caller: &SourceIdentity, site: OccurrenceOrdinal) -> bool {
        self.required_site(caller, site).is_some_and(|(_, role)| *role == StartupProofRole::Aggregate)
    }

    pub(super) fn owns_initialization(&self, source: &SourceIdentity) -> bool {
        matches!(self.prefix.first(), Some(PathStep::Startup(root)) if root == source)
    }

    pub(super) fn pending_named_startup_observation(&self) -> bool {
        self.retain_after_cutoff && !self.required_sites.is_empty()
    }

    pub(in super::super) fn admits_typed_ordinary_startup(&self) -> bool { self.proof_free_scalar_initializers }

    pub(in super::super) fn proof_only_continuation(&self) -> bool {
        !self.invalid && self.budget.remaining == 0
            && (self.finish_dormant_startup
                || self.contextual_roster.as_ref().is_some_and(|roster| !roster.pending.is_empty())
                || self.mixed_context.as_ref().is_some_and(|route| !route.finished)
                || self.pending_named_startup_observation()
                || self.pointee_route.as_ref().is_some_and(|route| !route.pending_calls.is_empty()))
    }

    pub(in super::super) fn cannot_continue(&self) -> bool {
        self.invalid || (self.budget.remaining == 0 && !self.proof_only_continuation())
    }
    pub(super) fn invalid(&self) -> bool { self.invalid }

    #[cfg(test)]
    pub(super) fn current_path(&self) -> &[PathStep] { &self.prefix }

    #[cfg(test)]
    pub(super) fn selected_steps(&self) -> impl ExactSizeIterator<Item = &[PathStep]> {
        self.budget.selected_in_order.iter().map(Vec::as_slice)
    }

    #[cfg(test)]
    pub(super) fn call_paths(&self) -> Vec<Vec<SourceSpan>> {
        self.budget.selected.iter().map(|path| path.steps.iter().filter_map(|step| match step {
            PathStep::Call(site) => Some(site.clone()),
            _ => None,
        }).collect()).collect()
    }

    /// Return the requested dynamic call entries, including compressed
    /// provider segments. Prune irrelevant shared segments before expanding
    /// so a small assertion need not materialize the entire invocation tree.
    #[cfg(test)]
    pub(super) fn selected_calls_at(&self, sites: &[&SourceSpan]) -> Vec<Vec<SourceSpan>> {
        use super::ordered_float_prefix::ObservedStep;
        self.budget.selected_in_order.iter().map(|path| {
            let mut calls = Vec::new();
            for step in path {
                match step {
                    PathStep::Call(site) if sites.contains(&site) => calls.push(site.clone()),
                    PathStep::ObservedPrefix(trace) => {
                        let mut relevant = Vec::with_capacity(trace.segments.len());
                        let entry = |event: &ObservedStep| match event {
                            ObservedStep::Call { site, nested } | ObservedStep::Entered { site, nested } =>
                                Some((sites.contains(&site), *nested)),
                            ObservedStep::Branch { .. } => None,
                        };
                        for segment in &trace.segments {
                            let keep = segment.iter().filter_map(&entry)
                                .any(|(matched, child)| matched || relevant[child]);
                            relevant.push(keep);
                        }
                        let mut frames = vec![trace.root.iter()];
                        while let Some(events) = frames.last_mut() {
                            match events.next() {
                                None => { frames.pop(); }
                                Some(ObservedStep::Branch { .. }) => {}
                                Some(ObservedStep::Call { site, nested } | ObservedStep::Entered { site, nested }) => {
                                    if sites.contains(&site) { calls.push(site.clone()); }
                                    if relevant[*nested] { frames.push(trace.segments[*nested].iter()); }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            calls
        }).collect()
    }

    #[cfg(test)]
    pub(super) fn contains_match_arm(&self, site: &SourceSpan) -> bool {
        self.budget.selected.iter().any(|path| path.steps.contains(&PathStep::MatchArm(site.clone())))
    }

    #[cfg(test)]
    pub(super) fn contains_return(&self, site: &SourceSpan) -> bool {
        self.budget.selected.iter().any(|path| path.steps.iter().any(|step| match step {
            PathStep::Return(actual) => actual == site,
            PathStep::ObservedPrefix(trace) => trace.root.iter().chain(trace.segments.iter().flatten()).any(|event|
                matches!(event, super::ordered_float_prefix::ObservedStep::Call { site: actual, .. } if actual == site)),
            _ => false,
        }))
    }

    #[cfg(test)]
    pub(super) fn contains_branch(&self, condition: SourceSpan, accepted: bool) -> bool {
        self.budget.selected.iter().any(|path| path.steps.iter().any(|step| match step {
            PathStep::Branch { condition: actual, accepted: decision } => actual == &condition && *decision == accepted,
            PathStep::ObservedPrefix(trace) => trace.root.iter().chain(trace.segments.iter().flatten()).any(|event|
                matches!(event, super::ordered_float_prefix::ObservedStep::Branch { site: actual, accepted: decision }
                    if actual == &condition && *decision == accepted)),
            _ => false,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_syntax::ByteSpan;

    #[test]
    fn explicitly_uncapped_paths_keep_order_without_treating_the_continuation_marker_as_a_limit() {
        let owner = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "revision".into());
        let at = |start| SourceSpan::new(owner.clone(), ByteSpan::new(start, start + 1));
        let mut search = StartUpSearch::all_authored(&owner);
        assert!(search.is_unbounded());
        assert!(!search.budget.is_pristine(NonZeroUsize::MIN));
        for i in 1..=3 {
            let path = || FailurePath {
                steps: vec![PathStep::Startup(owner.clone()), PathStep::Call(at(i))],
                directive: at(10),
            };
            assert!(matches!(search.budget.admit(path()), Some(Admission::Selected)));
            assert!(matches!(search.budget.admit(path()), Some(Admission::Duplicate)));
            assert!(!search.cannot_continue());
        }
        assert_eq!(search.selected_count(),3);
        assert_eq!(search.budget.selected_in_order.len(),3);
    }

    #[test]
    fn authored_quota_counts_occurrences_not_repeated_observations() {
        let owner = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "revision".into());
        let at = |start| SourceSpan::new(owner.clone(), ByteSpan::new(start, start + 1));
        let source_call = |site| FailurePath {
            steps: vec![PathStep::Startup(owner.clone()), PathStep::Call(at(site))],
            directive: at(10),
        };
        let cap = NonZeroUsize::new(2).unwrap();
        let mut budget = AuthoredPathBudget::new(cap.get());
        assert!(budget.is_pristine(cap));
        assert!(matches!(budget.admit(source_call(1)), Some(Admission::Selected)));
        assert!(!budget.is_pristine(cap));
        assert!(matches!(budget.admit(source_call(1)), Some(Admission::Duplicate)));
        assert_eq!(budget.remaining, 1);
        assert!(matches!(budget.admit(source_call(2)), Some(Admission::SelectedAndStop)));
        assert!(budget.admit(source_call(3)).is_none());
        assert_eq!(budget.selected_in_order.len(), 2);
        assert!(matches!(&budget.selected_in_order[0][1], PathStep::Call(site) if site == &at(1)));
        assert!(matches!(&budget.selected_in_order[1][1], PathStep::Call(site) if site == &at(2)));
        assert!(AuthoredPathBudget::new(0).admit(source_call(1)).is_none());
    }
}
