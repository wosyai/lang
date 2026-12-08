//! Inventory of prepared source uses, not proof of actual activation or artifact roots.
use super::*;
use crate::scalar::control::ModuleInitializationDetail;
use crate::scalar::reference::{FunctionCallSites, PreparedCallableValue};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum SourceOwner {
    Initialization(usize),
    Function {
        declaration: PreparedCallable,
        // The row ordinal is relative to this specific prepared overload arm.
        arms: Vec<usize>,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SourceUseKind {
    Direct,
    Overload,
    Generic,
    CallableBinding,
    AllocationLength,
    Unassociated,
}

#[derive(Clone, Debug)]
pub(super) struct SourceUse {
    pub(super) owner: SourceOwner,
    pub(super) kind: SourceUseKind,
    pub(super) site: Option<OccurrenceOrdinal>,
    pub(super) span: ByteSpan,
    pub(super) signature: Option<CheckedCallSignature>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ValueUse {
    pub(super) owner: SourceOwner,
    pub(super) site: OccurrenceOrdinal,
    pub(super) span: ByteSpan,
}

#[derive(Default)]
pub(super) struct SourceUses {
    pub(super) sites: Vec<SourceUse>,
    // A value use is not itself an execution, and must never be silently
    // reclassified as a call with the same span.
    pub(super) escapes: Vec<ValueUse>,
}

#[derive(Default)]
pub(super) struct CompactTargetUses {
    pub(super) count: usize,
    pub(super) escaped: bool,
}

pub(super) struct CompactSourceIngress {
    pub(super) uses: HashMap<PreparedCallable, CompactTargetUses>,
    pub(super) leading_origins: HashMap<(PreparedCallable, OccurrenceOrdinal, PreparedCallable), usize>,
    leading: HashMap<PreparedCallable, OccurrenceOrdinal>,
}

pub(super) struct SourceCallCensus {
    pub(super) uses: HashMap<PreparedCallable, SourceUses>,
    pub(super) foreign_or_indirect: usize,
    compact: Option<CompactSourceIngress>,
}

impl SourceCallCensus {
    /// Scan only prepared semantic tables; never treat absence of a use as
    /// an assertion about the selected artifact or the host.
    pub(super) fn build(
        project: &ScalarProject,
        calls: &ProjectCallSiteResults,
        selected: impl IntoIterator<Item = PreparedCallable>,
    ) -> Option<Self> {
        Self::build_mode(project, calls, selected, None, None)
    }

    pub(super) fn build_ranked_relays(
        project:&ScalarProject, calls:&ProjectCallSiteResults,
        selected:impl IntoIterator<Item=PreparedCallable>,
        invocations:&HashSet<(PreparedCallable,OccurrenceOrdinal)>,
    ) -> Option<Self> {
        Self::build_mode(project,calls,selected,None,Some(invocations))
    }

    pub(super) fn build_ingress(
        project: &ScalarProject, calls: &ProjectCallSiteResults,
        selected: impl IntoIterator<Item = PreparedCallable>,
        leading: HashMap<PreparedCallable, OccurrenceOrdinal>,
    ) -> Option<(CompactSourceIngress, usize)> {
        let out = Self::build_mode(project, calls, selected, Some(leading), None)?;
        Some((out.compact?, out.foreign_or_indirect))
    }

    #[cfg(test)]
    pub(super) fn assert_ingress_equivalent(
        project: &ScalarProject, calls: &ProjectCallSiteResults, selected: &[PreparedCallable],
    ) {
        let mut leading = HashMap::new();
        for (module, owner) in project.modules.iter().enumerate() {
            for (item, decl) in owner.items.iter().enumerate() {
                if !matches!(decl, ScalarItem::Function(_)) { continue; }
                let body = calls.function_body(module, item, None).unwrap();
                if let Some(first) = body.structure.blocks[body.structure.root.0].items.first() {
                    if let BlockItemKind::Evaluation { expression } = first.kind {
                        leading.insert((module, item), expression);
                    }
                }
            }
        }
        let detailed = Self::build(project, calls, selected.iter().copied()).unwrap();
        let (compact, foreign) = Self::build_ingress(project, calls, selected.iter().copied(), leading.clone()).unwrap();
        assert_eq!(foreign, detailed.foreign_or_indirect);
        assert_eq!(compact.uses.len(), detailed.uses.len());
        let mut origins = HashMap::new();
        for (target, used) in &detailed.uses {
            let stored = &compact.uses[target];
            assert_eq!(stored.count, used.sites.len());
            assert_eq!(stored.escaped, !used.escapes.is_empty());
            for call in &used.sites {
                if let (SourceUseKind::Direct, SourceOwner::Function { declaration, arms }, Some(site)) = (call.kind, &call.owner, call.site) {
                    if arms.is_empty() && leading.get(declaration) == Some(&site) {
                        *origins.entry((*declaration, site, *target)).or_insert(0usize) += 1;
                    }
                }
            }
        }
        assert_eq!(compact.leading_origins, origins);
    }

    fn build_mode(
        project: &ScalarProject, calls: &ProjectCallSiteResults,
        selected: impl IntoIterator<Item = PreparedCallable>,
        leading: Option<HashMap<PreparedCallable, OccurrenceOrdinal>>,
        invocations: Option<&HashSet<(PreparedCallable,OccurrenceOrdinal)>>,
    ) -> Option<Self> {
        let mut index = HashMap::new();
        let mut uses = HashMap::new();
        let mut compact = leading.map(|leading| CompactSourceIngress {
            uses: HashMap::new(), leading_origins: HashMap::new(), leading,
        });
        for target @ (module, item) in selected {
            let module = project.modules.get(module)?;
            let ScalarItem::Function(function) = module.items.get(item)? else { return None; };
            let source = (&module.source, function.name_span);
            if index.insert(source, target).is_some() { return None; }
            if let Some(mode) = &mut compact {
                mode.uses.insert(target, CompactTargetUses::default());
            } else {
                uses.insert(target, SourceUses::default());
            }
        }
        let mut out = Self { uses, foreign_or_indirect: 0, compact };
        // Even a loaded module outside the selected package may contain a
        // typed use or callable escape; it must not vanish from the census.
        for (module, source) in project.modules.iter().enumerate() {
            let region = calls.initialization_region(module)?;
            if region.source != source.source { return None; }
            let ModuleInitializationDetail::Occurrences(initializers) = &region.detail else { return None; };
            let owner = SourceOwner::Initialization(module);
            out.record_escapes(&index, &owner, &initializers.structure.prepared_callable_value_uses,
                &initializers.occurrences)?;
            let mut canonical = HashSet::new();
            for &ordinal in &initializers.calls {
                if !canonical.insert(ordinal) || !initializers.call_targets.contains_key(&ordinal) {
                    return None;
                }
            }
            let mut sites: Vec<_> = initializers.call_targets.iter().collect();
            sites.sort_unstable_by_key(|(ordinal, _)| ordinal.0);
            for (&site, target) in sites {
                let (declaration, kind) = match target {
                    ModuleInitializationCallTarget::Direct { declaration, concrete } =>
                        (declaration, Self::selection(concrete)),
                    ModuleInitializationCallTarget::Generic { declaration, .. } =>
                        (declaration, SourceUseKind::Generic),
                    ModuleInitializationCallTarget::CallableBinding(declaration) => {
                        out.note_foreign_or_indirect()?;
                        (declaration, SourceUseKind::CallableBinding)
                    }
                    ModuleInitializationCallTarget::Core(_) => continue,
                    ModuleInitializationCallTarget::Extern(_) | ModuleInitializationCallTarget::CallableField { .. } => {
                        out.note_foreign_or_indirect()?;
                        continue;
                    }
                };
                if let Some(target) = index.get(&(&declaration.source, declaration.range)) {
                    let kind = if canonical.contains(&site) { kind } else { SourceUseKind::Unassociated };
                    let span = initializers.occurrences.get(site.0)?.span;
                    out.record(*target, &owner, kind, Some(site), span, initializers.checked_call_signatures.get(&site))?;
                }
            }
            for (item, declaration) in source.items.iter().enumerate() {
                if !matches!(declaration, ScalarItem::Function(_)) { continue; }
                let body = calls.function_body(module, item, None)?;
                out.scan_function(&index, (module, item), body, invocations)?;
            }
        }
        Some(out)
    }

    #[cfg(test)]
    pub(super) fn test_with_unassociated_first_call(
        project: &ScalarProject, calls: &ProjectCallSiteResults, caller: PreparedCallable, callee: PreparedCallable,
    ) -> Option<Vec<SourceUse>> {
        let mut body = calls.function_body(caller.0,caller.1,None)?.clone();
        body.call_occurrences.remove(0);
        let owner = project.modules.get(callee.0)?;
        let ScalarItem::Function(function) = owner.items.get(callee.1)? else { return None; };
        let index = HashMap::from([((&owner.source,function.name_span),callee)]);
        let mut census = Self { uses:HashMap::from([(callee,SourceUses::default())]), foreign_or_indirect:0, compact:None };
        census.scan_function(&index,caller,&body,None)?;
        Some(census.uses.remove(&callee)?.sites)
    }

    fn note_foreign_or_indirect(&mut self) -> Option<()> {
        self.foreign_or_indirect = self.foreign_or_indirect.checked_add(1)?;
        Some(())
    }

    fn selection(concrete: &ConcreteCallSelection) -> SourceUseKind {
        match concrete {
            ConcreteCallSelection::Declaration => SourceUseKind::Direct,
            ConcreteCallSelection::Overload(_) => SourceUseKind::Overload,
        }
    }

    fn record_escapes(
        &mut self, index: &HashMap<(&SourceIdentity, ByteSpan), PreparedCallable>, owner: &SourceOwner,
        escapes: &HashMap<OccurrenceOrdinal, PreparedCallableValue>,
        occurrences: &[crate::scalar::reference::OccurrenceMetadata],
    ) -> Option<()> {
        let mut rows = escapes.iter().collect::<Vec<_>>();
        rows.sort_unstable_by_key(|(site, _)| site.0);
        for (&site, escape) in rows {
            let declaration = &escape.declaration;
            if let Some(target) = index.get(&(&declaration.source, declaration.range)) {
                let span = occurrences.get(site.0)?.span;
                if let Some(mode) = &mut self.compact {
                    mode.uses.get_mut(target)?.escaped = true;
                } else {
                    self.uses.get_mut(target)?.escapes.push(ValueUse { owner: owner.clone(), site, span });
                }
            }
        }
        Some(())
    }

    fn record(&mut self, target: PreparedCallable, owner: &SourceOwner, kind: SourceUseKind,
        site: Option<OccurrenceOrdinal>, span: ByteSpan, signature: Option<&CheckedCallSignature>,
    ) -> Option<()> {
        if let Some(mode) = &mut self.compact {
            let row = mode.uses.get_mut(&target)?;
            row.count = row.count.checked_add(1)?;
            if let (SourceUseKind::Direct, SourceOwner::Function { declaration, arms }, Some(site)) = (kind, owner, site) {
                if arms.is_empty() && mode.leading.get(declaration) == Some(&site) {
                    let count = mode.leading_origins.entry((*declaration, site, target)).or_default();
                    *count = count.checked_add(1)?;
                }
            }
        } else {
            self.uses.get_mut(&target)?.sites.push(SourceUse {
                owner: owner.clone(), kind, site, span, signature: signature.cloned(),
            });
        }
        Some(())
    }

    fn select_target(
        &mut self, index: &HashMap<(&SourceIdentity, ByteSpan), PreparedCallable>, target: &ResolvedCallTarget,
    ) -> Option<Option<(PreparedCallable, SourceUseKind)>> {
        match target {
            ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } =>
                Some(index.get(&(source, *declaration_span))
                    .map(|&target| (target, Self::selection(concrete)))),
            ResolvedCallTarget::Core(_) => Some(None),
            ResolvedCallTarget::ExternCallable { .. } | ResolvedCallTarget::LocalCallable(_)
                | ResolvedCallTarget::CallableField { .. } => {
                self.note_foreign_or_indirect()?;
                Some(None)
            }
        }
    }

    fn scan_function(
        &mut self,
        index: &HashMap<(&SourceIdentity, ByteSpan), PreparedCallable>,
        declaration: PreparedCallable,
        root: &FunctionCallSites,
        invocations: Option<&HashSet<(PreparedCallable,OccurrenceOrdinal)>>,
    ) -> Option<()> {
        let mut todo = vec![(root, Vec::new())];
        while let Some((body, arms)) = todo.pop() {
            for (arm, child) in body.arms.iter().enumerate().rev() {
                let mut path = arms.clone();
                path.push(arm);
                todo.push((child, path));
            }
            let owner = SourceOwner::Function { declaration, arms };
            self.record_escapes(index, &owner, &body.structure.prepared_callable_value_uses, &body.occurrences)?;
            let mut associated = vec![false; body.sites.len()];
            for occurrence in &body.call_occurrences {
                let ordinal = occurrence.ordinal;
                let call = body.sites.get(occurrence.site)?;
                // A prepared occurrence can refer to a shared resolution,
                // without making the occurrences themselves interchangeable.
                associated[occurrence.site] = true;
                if matches!(call.target,ResolvedCallTarget::LocalCallable(_))
                    && std::ptr::eq(root,body)
                    && matches!(body.checker_callback_relay,
                        Some(super::super::reference::PreparedCallbackRelay::Invoke(site)) if site==ordinal)
                    && invocations.is_some_and(|sites|sites.contains(&(declaration,ordinal)))
                {
                    // Only this exact relay-formal invocation is accounted
                    // by the caller's authenticated callback operand.
                    continue;
                }
                if let Some((target, kind)) = self.select_target(index, &call.target)? {
                    let span = body.occurrences.get(ordinal.0)?.span;
                    self.record(target, &owner, kind, Some(ordinal), span, body.checked_call_signatures.get(&ordinal))?;
                }
            }
            for (slot, call) in body.sites.iter().enumerate() {
                if !associated[slot] {
                    if let Some((target, _)) = self.select_target(index, &call.target)? {
                        // No executable occurrence was authenticated. Retain
                        // the resolved source range and no checked signature.
                        self.record(target, &owner, SourceUseKind::Unassociated,
                            None, call.source_span.range, None)?;
                    }
                }
            }
            let mut lengths: Vec<_> = body.allocation_length_call_targets.iter().collect();
            lengths.sort_unstable_by_key(|(ordinal, _)| ordinal.0);
            for (&ordinal, call) in lengths {
                if let Some((target, _)) = self.select_target(index, call)? {
                    let span = body.occurrences.get(ordinal.0)?.span;
                    self.record(target, &owner, SourceUseKind::AllocationLength, Some(ordinal), span,
                        body.checked_call_signatures.get(&ordinal))?;
                }
            }
        }
        Some(())
    }
}

/// Reverse edges for ordinary authored root planning. This is deliberately
/// not an artifact entry roster: a missing edge does not certify nonuse,
/// purity or external reachability. Only the separate package startup and
/// symbolic execution may establish those facts.
pub(super) struct PreparedAuthoredIncoming {
    parents: HashMap<PreparedCallable, Vec<PreparedCallable>>,
    unresolved: HashSet<PreparedCallable>,
    // A by-value use that was not consumed by an authenticated activation.
    // Unlike an unresolved call site, it is an additional possible root.
    escapes: HashSet<PreparedCallable>,
    callback_routes: HashMap<(PreparedCallable,OccurrenceOrdinal),PreparedCallbackRoute>,
    callback_parents: HashMap<PreparedCallable,Vec<PreparedCallable>>,
}

impl PreparedAuthoredIncoming {
    pub(super) fn build(project: &ScalarProject, calls: &ProjectCallSiteResults,
        package: &SourceIdentity) -> Option<Self> {
        let mut index = HashMap::new();
        for (module, owner) in project.modules.iter().enumerate() {
            if owner.source.project != package.project || owner.source.package != package.package { continue; }
            for (item, declaration) in owner.items.iter().enumerate() {
                if let ScalarItem::Function(function) = declaration {
                    if index.insert((&owner.source,function.name_span),(module,item)).is_some() { return None; }
                }
            }
        }
        let mut out = Self { parents:HashMap::new(),unresolved:HashSet::new(),escapes:HashSet::new(),
            callback_routes:HashMap::new(),callback_parents:HashMap::new() };
        let find = |resolution: &ResolvedCallTarget| match resolution {
            ResolvedCallTarget::ModuleCallable { source,declaration_span,concrete } =>
                index.get(&(source,*declaration_span)).copied().map(|target|(target,matches!(concrete,ConcreteCallSelection::Declaration))),
            _=>None,
        };
        for (module,owner) in project.modules.iter().enumerate() {
            let region=calls.initialization_region(module)?;
            if region.source != owner.source { return None; }
            let ModuleInitializationDetail::Occurrences(initializers)=&region.detail else { return None; };
            let canonical:HashSet<_>=initializers.calls.iter().copied().collect();
            for (&site,edge) in &initializers.call_targets {
                let (decl,direct)=match edge {
                    ModuleInitializationCallTarget::Direct { declaration,concrete } =>
                        (declaration,matches!(concrete,ConcreteCallSelection::Declaration)),
                    ModuleInitializationCallTarget::Generic { declaration,.. }
                    | ModuleInitializationCallTarget::CallableBinding(declaration) => (declaration,false),
                    _=>continue,
                };
                let Some(&target)=index.get(&(&decl.source,decl.range)) else { continue; };
                if !direct || !canonical.contains(&site)
                    || initializers.structure.checker_direct_targets.get(&site)!=Some(&target)
                    || !initializers.checked_call_signatures.contains_key(&site)
                {
                    out.unresolved.insert(target);
                }
            }
            let same_package=owner.source.project==package.project && owner.source.package==package.package;
            let resolved_startup_arguments: HashSet<_> = if same_package {
                canonical.iter().filter_map(|&site| prepare_startup_callable_forwarder(
                    project, calls, initializers, site, &owner.source,
                ).map(|forwarder| forwarder.formal_site)).collect()
            } else { HashSet::new() };
            for (site, value) in &initializers.structure.prepared_callable_value_uses {
                if !resolved_startup_arguments.contains(site) {
                    if let Some(target)=index.get(&(&value.declaration.source,value.declaration.range)) { out.escapes.insert(*target); }
                }
            }
            for (item,declaration) in owner.items.iter().enumerate() {
                if !matches!(declaration,ScalarItem::Function(_)) { continue; }
                let parent=(module,item);
                let base = calls.function_body(module,item,None)?;
                let mut body_stack=vec![base];
                while let Some(body)=body_stack.pop() {
                    body_stack.extend(&body.arms);
                    let mut relayed_arguments = HashSet::new();
                    let mut associated=vec![false;body.sites.len()];
                    for occurrence in &body.call_occurrences {
                        *associated.get_mut(occurrence.site)?=true;
                        let resolution=&body.sites.get(occurrence.site)?.target;
                        let Some((target,direct))=find(resolution) else { continue; };
                        let site=occurrence.ordinal;
                        if same_package && std::ptr::eq(body,base) && body.arms.is_empty()
                            && !body.structure.prepared_callable_value_uses.is_empty() {
                            if let Some(route) = prepare_body_callable_forwarder(project,calls,parent,body,site) {
                                relayed_arguments.insert(route.formal_site);
                                let callers = out.callback_parents.entry(route.callback).or_default();
                                if callers.last() != Some(&parent) { callers.push(parent); }
                                out.callback_routes.insert((parent,site),route);
                            } else if let Some(route)=prepare_ranked_callable_forwarder(project,calls,parent,body,site) {
                                // A typed returning route is not a value
                                // escape, but only the ranked carrier
                                // consumes it. Do not add it to the Unit
                                // continuation's route table.
                                relayed_arguments.insert(route.formal_site);
                                let callers=out.callback_parents.entry(route.callback).or_default();
                                if callers.last()!=Some(&parent) {callers.push(parent);}
                            }
                        }
                        let typed=body.checked_call_signatures.get(&site).is_some_and(|signature|
                            authenticate_prepared_direct_edge(project,calls,module,body,site,signature)==Some(target));
                        if !same_package || !typed || !direct {
                            out.unresolved.insert(target);
                        } else {
                            // All prepared occurrence sites are considered, including
                            // qualified scalar calls. At most one parent edge is kept
                            // per function, even if several arms invoke it.
                            let before=out.parents.entry(target).or_default();
                            if before.last()!=Some(&parent) { before.push(parent); }
                        }
                    }
                    for (site,value) in &body.structure.prepared_callable_value_uses {
                        if !relayed_arguments.contains(site) {
                            if let Some(target)=index.get(&(&value.declaration.source,value.declaration.range)) { out.escapes.insert(*target); }
                        }
                    }
                    for (known,site) in associated.into_iter().zip(&body.sites) {
                        if !known {
                            if let Some((target,_))=find(&site.target) { out.unresolved.insert(target); }
                        }
                    }
                    for call in body.allocation_length_call_targets.values() {
                        if let Some((target,_))=find(call) { out.unresolved.insert(target); }
                    }
                }
            }
        }
        Some(out)
    }

    pub(super) fn callback_route(&self,caller:PreparedCallable,site:OccurrenceOrdinal) -> Option<&PreparedCallbackRoute> {
        self.callback_routes.get(&(caller,site))
    }

    pub(super) fn callback_callers(&self) -> &HashMap<PreparedCallable,Vec<PreparedCallable>> {
        &self.callback_parents
    }

    /// Classify exact Unit relay invocations outside a ranked component.
    /// This adds no concrete roots or callback observations; it only
    /// prevents a separately closed relay from masquerading as unknown
    /// package-wide dispatch.
    pub(super) fn closed_unrelated_relay_invocations(
        &self, project:&ScalarProject, calls:&ProjectCallSiteResults,
        component:&HashSet<PreparedCallable>,
        independently_entered:impl Fn(PreparedCallable)->bool,
    ) -> Option<HashSet<(PreparedCallable,OccurrenceOrdinal)>> {
        let mut inbound=HashMap::<PreparedCallable,HashSet<(PreparedCallable,OccurrenceOrdinal)>>::new();
        let mut adjacent=HashMap::<PreparedCallable,Vec<PreparedCallable>>::new();
        let mut terminals=HashSet::new();
        use super::super::reference::PreparedCallbackRelay;
        for (&(caller,site),route) in &self.callback_routes {
            if component.contains(&caller) || component.contains(&route.callback)
                || route.relays.iter().any(|body|component.contains(body)) {continue;}
            let mut edge=(caller,site);
            for (index,&relay) in route.relays.iter().enumerate() {
                inbound.entry(relay).or_default().insert(edge);
                let body=calls.function_body(relay.0,relay.1,None)?;
                match body.checker_callback_relay? {
                    PreparedCallbackRelay::Invoke(site) if index+1==route.relays.len()=>{
                        terminals.insert((relay,site));
                    }
                    PreparedCallbackRelay::Forward(site) if index+1<route.relays.len()=>{
                        let next=route.relays[index+1];
                        adjacent.entry(relay).or_default().push(next);
                        adjacent.entry(next).or_default().push(relay);
                        edge=(relay,site);
                    }
                    _=>return None,
                }
            }
        }
        if inbound.is_empty() {return Some(HashSet::new());}
        let census=SourceCallCensus::build(project,calls,inbound.keys().copied())?;
        let mut rejected=HashSet::new();
        for (relay,origins) in &inbound {
            let uses=census.uses.get(relay)?;
            if independently_entered(*relay) || !uses.escapes.is_empty()
                || uses.sites.is_empty() || uses.sites.iter().any(|usage| {
                    let (SourceOwner::Function {declaration,arms}, Some(site))=(&usage.owner,usage.site)
                        else {return true;};
                    usage.kind!=SourceUseKind::Direct || !arms.is_empty() || !origins.contains(&(*declaration,site))
                })
            {rejected.insert(*relay);}
        }
        let mut pending=rejected.iter().copied().collect::<Vec<_>>();
        while let Some(relay)=pending.pop() {
            if let Some(neighbors)=adjacent.get(&relay) {
                pending.extend(neighbors.iter().copied().filter(|next|rejected.insert(*next)));
            }
        }
        terminals.retain(|(relay,_)|!rejected.contains(relay));
        Some(terminals)
    }

    pub(super) fn may_escape(&self,target:PreparedCallable)->bool {
        self.escapes.contains(&target)
    }

    pub(super) fn parents(&self,target:PreparedCallable)->Option<&[PreparedCallable]> {
        if self.unresolved.contains(&target) { return None; }
        Some(self.parents.get(&target).map(Vec::as_slice).unwrap_or(&[]))
    }
}
