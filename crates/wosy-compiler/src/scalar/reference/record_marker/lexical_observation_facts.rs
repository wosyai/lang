use super::*;
use crate::scalar::control::BindingDefinition;

#[test]
fn inspect_real_observer_call_and_lexical_owner_before_retirement() {
    use CfgPointKind as K;
    let lexical = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
        "/../../tests/fixtures/build/runtime_array_native/project/src/nominal_erased_record_lexical_retirement.w"));
    let global = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
        "/../../tests/fixtures/build/runtime_array_native/project/src/nominal_erased_record_reference.w"));
    let mut incomplete = Vec::new();
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (name, text, installs) in [("observe", lexical, 0usize), ("install", global, 1)] {
            let source = SourceIdentity::new("fixture".into(), name.into(), "src/main.w".into(), "1933cd1b".into());
            let parsed = crate::parse_source(source.clone(), text.into(), &[]);
            let prepared = crate::prepare_scalar_project_with_access(
                vec![(crate::scalar::derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                vec![source], crate::scalar::ScalarPreparationInputs { target_layout: layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ).unwrap_or_else(|e| panic!("fixture preparation: {:?}", e.diagnostics));
            let m = &prepared.project().modules[0];
            let fx = |name: &str| m.items.iter().enumerate().find_map(|(i, x)| match x {
                ScalarItem::Function(f) if f.name == name => Some((i, f)), _ => None,
            }).unwrap();
            let (callee, f) = fx("present");
            let (caller, _) = fx(name);
            let a = crate::scalar::analyze_scalar_build(&prepared);
            assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
            let r = a.into_reference_results();
            let s = prepared.function_calls(0, caller);
            let cfg = r.reference_cfg(0, caller, None).unwrap();
            let facts = r.callable_point_facts(0, caller, None).unwrap();
            let obs = Observation::certify(m, f, r.reference_cfg(0, callee, None).unwrap(), prepared.function_calls(0, callee));
            let receipts: Vec<_> = s.call_occurrences.iter().filter_map(|c| obs.as_ref()?.bind(cfg, s, c.ordinal)).collect();
            let mut joined = false;
            if let [receipt] = receipts.as_slice() {
                let owner = &receipt.owner;
                let field = &obs.as_ref().unwrap().lane;
                let exits: Vec<_> = facts.scope_exit_bindings.iter().flat_map(|all| all.iter())
                    .filter(|(_, leaving)| leaving.contains(owner)).map(|(k, _)| *k).collect();
                for def in facts.definitions.values() {
                    let BindingDefinition::Initialized { bind, value } = *def else { continue };
                    if !matches!(&cfg.points[bind.0].kind, K::Bind {binding} if binding==owner) {continue}
                    let Some([input]) = facts.projected_array_inputs.get(&value).map(Vec::as_slice) else {continue};
                    let K::Read {binding: storage} = &cfg.points[input.value.0].kind else {continue};
                    let birth = facts.standard_projected_births.values().find(|b|
                        matches!(&cfg.points[b.bind.0].kind, K::Bind{binding} if binding==storage));
                    let moved = input.transfer.filter(|p| matches!(&cfg.points[p.0].kind,
                        K::Move {owner,place,..} if owner==storage && &place.binding==storage && place.projections.is_empty()));
                    eprintln!("{layout:?}/{name}: bind={bind:?} literal={value:?} field={:?} storage_birth={birth:?} move={moved:?} issue={:?} invoke={:?} exits={exits:?}",
                        input.field, receipt.issue, receipt.invoke);
                    joined = &input.field==field && birth.is_some() && moved.is_some()
                        && bind<receipt.issue && exits.len()==1 && receipt.invoke<exits[0];
                }
            }
            // Observe actual facts; no injected private/export predicate or constructed census.
            let site_count=s.sites.iter().filter(|site| matches!(&site.target,ResolvedCallTarget::ModuleCallable{
                source,declaration_span,..} if *source==m.source && *declaration_span==f.name_span)).count();
            let id=SourceSpan::new(m.source.clone(),f.name_span);
            let is=|target:&ResolvedCallTarget| matches!(target,ResolvedCallTarget::ModuleCallable{
                source,declaration_span,..} if *source==id.source && *declaration_span==id.range);
            let mut all_direct=0;
            let mut exposed=false;
            for (mi,module) in prepared.project().modules.iter().enumerate() {
                let region=prepared.initialization_region(mi).expect("prepared initializer");
                match &region.detail {
                    ModuleInitializationDetail::Occurrences(t) => {
                        exposed |= t.callable_escapes.contains(&id) || t.structure.exposed_module_callables.contains(&id)
                            || t.structure.module_callable_writes.contains_key(&id)
                            || t.call_targets.values().any(|target|matches!(target,ModuleInitializationCallTarget::Direct{declaration,..}
                                | ModuleInitializationCallTarget::Generic{declaration,..} if declaration==&id));
                    }
                    _ => exposed=true,
                }
                for (fi,item) in module.items.iter().enumerate() {
                    if !matches!(item,ScalarItem::Function(_)){continue}
                    let table=prepared.function_calls(mi,fi);
                    for t in std::iter::once(table).chain(table.arms.iter()) {
                        all_direct+=t.sites.iter().filter(|site|is(&site.target)).count();
                        exposed |= t.callable_escapes.contains(&id) || t.structure.exposed_module_callables.contains(&id)
                            || t.structure.module_callable_writes.contains_key(&id) || t.allocation_length_call_targets.values().any(&is);
                    }
                }
            }
            eprintln!("whole prepared call-site inventory: direct={all_direct} escaped/uncertain={exposed}");
            eprintln!("{layout:?}/{name}: stdlib={} observer={} caller_sites={site_count} direct_bound={} births={} literals={} global_installs={} joined={joined}; export closure and retirement not certified",
                prepared.checked_access_source().is_some(), obs.is_some(), receipts.len(), facts.standard_projected_births.len(),
                facts.projected_array_inputs.len(),facts.module_field_installs.len());
            if !joined || site_count!=1 || all_direct!=1 || exposed || facts.module_field_installs.len()!=installs || prepared.checked_access_source().is_none() {
                incomplete.push((layout,name));
            }
        }
    }
    assert!(incomplete.is_empty(), "missing facts on {incomplete:?}; do not infer custody");
}
