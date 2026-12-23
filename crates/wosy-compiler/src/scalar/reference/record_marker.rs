//! A complete, closed effect of a direct unit-returning callable. This is
//! not a field loan and is not itself authority to access any array.
use super::*;

#[derive(Debug)]
pub(in crate::scalar) struct MarkerEffect {
    pub(in crate::scalar) callee: SourceSpan,
    pub(in crate::scalar) field: ScalarStructFieldId,
}

impl MarkerEffect {
    pub(in crate::scalar) fn certify(
        module: &ScalarModule, function: &ScalarFunction, cfg: &ScalarReferenceCfg,
        calls: &FunctionCallSites,
    ) -> Option<Self> {
        use CfgPointKind as K;
        if function.body.unsafe_context || !function.generic_parameters.is_empty()
            || !function.overload_arms.is_empty() || !calls.sites.is_empty()
            || !calls.callable_escapes.is_empty() || !calls.declared_unsafe_calls.is_empty()
            || function.body.terminated_items.as_slice() != [true]
        { return None; }
        let [ScalarBlockItem::Assignment(group)] = function.body.items.as_slice() else { return None };
        let [target] = group.targets.as_slice() else { return None };
        let [ScalarExpression::Name { span: value_use, .. }] = group.values.as_slice() else { return None };
        let ScalarPlace::Field { base, .. } = &target.place else { return None };
        let ScalarPlace::Dereference { pointer, .. } = base.as_ref() else { return None };
        let ScalarExpression::Name { span: record_use, .. } = pointer.as_ref() else { return None };
        let [record,value] = calls.boundary.parameters.as_slice() else { return None };
        let ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Mutable, inner } = &record.ty else { return None };
        let ScalarType::Struct(id) = inner.as_ref() else { return None };
        if value.ty != ScalarType::I32 || !matches!(&function.signature,
            ScalarType::Callable { parameters, outputs } if parameters.as_slice() == [record.ty.clone(), value.ty.clone()]
                && matches!(outputs.outputs.as_slice(), [out] if out.ty == ScalarType::Unit))
        { return None; }
        let mut writes = cfg.points.iter().filter(|p| matches!(p.kind, K::AssignThrough { .. }));
        let store = writes.next()?;
        if writes.next().is_some() { return None; }
        let K::AssignThrough { place: stored @ ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. },
            pointer_point, rhs_point, candidates, .. } = &store.kind else { return None };
        if !matches!(base.as_ref(), ScalarPlace::Dereference { .. }) || &field.structure != id { return None; }
        let structure = module.structs.iter().find(|s| &s.id == id)?;
        let declared = structure.fields.get(field.index)?;
        let layout = module.layouts.field(field)?;
        if declared.id != *field || declared.ty != value.ty || layout.offset.is_none()
            || layout.layout.as_ref()?.size != 4 { return None; }
        let read = |point: CfgPointId, declaration, at| {
            let point = cfg.points.get(point.0)?;
            let K::Read { binding } = &point.kind else { return None };
            (point.source_span.range == at && binding.source == module.source
                && binding.kind == ReferenceBindingKind::Declared && binding.declaration_span == declaration)
                .then_some(binding)
        };
        let holder = read(*pointer_point, record.span, *record_use)?;
        let _rhs = read(*rhs_point, value.span, *value_use)?;
        let origins = cfg.points.get(pointer_point.0)?.possible_origins.as_ref()?;
        if origins.len() != 1 { return None; }
        let origin = *origins.first()?;
        let ReferenceOrigin::BorrowedFrom { parameter: 0, loan } = cfg.facts.get(origin.0)? else { return None };
        let [candidate] = candidates.as_slice() else { return None };
        if loan.mode != ScalarReferenceMutability::Mutable || loan.parent.is_some()
            || &loan.origin_place.binding != holder || !loan.origin_place.projections.is_empty()
            || candidate.origin != origin || candidate.loan != *loan
            || candidate.place.binding != *holder || &candidate.place.place != stored
            // A root formal has no reborrow parent. The physical path starts
            // at its referent; the actual dereference is checked on the store.
            || !matches!(candidate.place.projections.as_slice(),
                [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(id))] if id == field)
        { return None; }
        let callee = SourceSpan::new(module.source.clone(),function.name_span);
        Some(Self { callee, field: field.clone() })
    }
}

/// Short, closed synchronous loan. The intervening argument is an integer
/// literal, so this first shape cannot access the reserved owner in flight.
#[derive(Debug)]
pub(in crate::scalar) struct RecordCall {
    pub(in crate::scalar) owner: ReferenceBindingId,
    pub(in crate::scalar) field: ScalarStructFieldId,
    pub(in crate::scalar) issue: CfgPointId,
    pub(in crate::scalar) argument: CfgPointId,
    pub(in crate::scalar) invoke: CfgPointId,
}

impl RecordCall {
    fn bind(cfg: &ScalarReferenceCfg, sites: &FunctionCallSites, ordinal: OccurrenceOrdinal,
        effect: &MarkerEffect) -> Option<Self> {
        use CfgPointKind as K;
        let point = cfg.points.get(cfg.primary_call_points.get(&ordinal)?.0)?;
        let K::Call { expression: ScalarExpression::Call { arguments, .. }, output: 0, argument_points,
            target: ResolvedCallTarget::ModuleCallable {source,declaration_span,concrete:ConcreteCallSelection::Declaration} } = &point.kind else { return None };
        if source != &effect.callee.source || *declaration_span != effect.callee.range { return None; }
        let [p,i] = argument_points.as_slice() else { return None };
        let [ScalarExpression::CheckedAddress {mutability:ScalarReferenceMutability::Mutable,place:ScalarPlace::Name{..},span},
            arg @ ScalarExpression::Integer{..}] = arguments.as_slice() else { return None };
        let borrow = cfg.points.get(p.0)?;
        let integer = cfg.points.get(i.0)?;
        let K::Borrow {place,loan} = &borrow.kind else { return None };
        if borrow.source_span.range != *span || loan.creation_span != *span
            || loan.parent.is_some() || loan.mode != ScalarReferenceMutability::Mutable
            || loan.origin_place != *place || !place.projections.is_empty() || place.binding.kind != ReferenceBindingKind::Declared
            || borrow.successors.as_slice() != [*i] || integer.successors.as_slice() != [point.id]
            || !matches!(&integer.kind,K::Evaluate(value) if value == arg)
            || point.successors.len() != 1 || !(p < i && *i < point.id)
        { return None; }
        let sig = sites.checked_call_signatures.get(&ordinal)?;
        if !matches!(sig.parameters.as_slice(), [ScalarType::CheckedReference {mutability:ScalarReferenceMutability::Mutable,inner},
            ScalarType::I32] if matches!(inner.as_ref(),ScalarType::Struct(id) if id == &effect.field.structure))
            || !matches!(sig.outputs.outputs.as_slice(),[out] if out.ty == ScalarType::Unit) {return None}
        Some(Self{owner:place.binding.clone(),field:effect.field.clone(),issue:*p,argument:*i,invoke:point.id})
    }
}

/// Require all uses of the target to be direct ordinary calls in this one
/// caller. Other callers can be admitted later, with their own receipts.
pub(in crate::scalar) fn cohort(
    project: &ScalarProject, results: &ProjectReferenceResults, calls: &ProjectCallSiteResults,
    keys: (usize,usize), private: &impl Fn(&SourceIdentity,&str)->bool,
) -> Vec<RecordCall> {
    let Some(row) = project.modules.get(keys.0) else { return Vec::new() };
    let Some(sites) = calls.function_body(keys.0,keys.1,None) else {return Vec::new()};
    if sites.has_declared_unsafe_calls() {return Vec::new()}
    let Some(cfg) = results.reference_cfg(keys.0,keys.1,None) else {return Vec::new()};
    let mut out = Vec::new();
    for (callee_index,item) in row.items.iter().enumerate() {
        let ScalarItem::Function(f) = item else {continue};
        if keys.1 == callee_index || !private(&row.source,&f.name) {continue}
        let is = |t:&ResolvedCallTarget| matches!(t,ResolvedCallTarget::ModuleCallable{source,declaration_span,..}
            if source == &row.source && *declaration_span == f.name_span);
        if !sites.sites.iter().any(|s| is(&s.target)){continue}
        let Some(receipts) = (|| {
            let effect = MarkerEffect::certify(row,f,results.reference_cfg(keys.0,callee_index,None)?,
                calls.function_body(keys.0,callee_index,None)?)?;
            let mut receipts=Vec::new();
            for (m,other) in project.modules.iter().enumerate() {
                let table=calls.modules.get(m)?.as_ref().ok()?;
                let ModuleInitializationDetail::Occurrences(init)=&table.initialization.detail else {return None};
                if init.callable_escapes.contains(&effect.callee) || init.call_targets.values().any(|t|matches!(t,
                    ModuleInitializationCallTarget::Direct{declaration,..}|ModuleInitializationCallTarget::Generic{declaration,..} if declaration==&effect.callee)){return None}
                for (k,item) in other.items.iter().enumerate(){
                    let ScalarItem::Function(_)=item else {continue};
                    let body=table.function_body(k,None)?;
                    for s in std::iter::once(body).chain(body.arms.iter()){
                        if s.callable_escapes.contains(&effect.callee)||s.allocation_length_call_targets.values().any(&is){return None}
                        let relevant=s.sites.iter().filter(|site|is(&site.target)).count();
                        let mut seen=BTreeSet::new();
                        for call in &s.call_occurrences{
                            if !is(&s.sites.get(call.site)?.target){continue}
                            if (m,k)!=keys || !std::ptr::eq(s,sites) || !seen.insert(call.site){return None}
                            receipts.push(RecordCall::bind(cfg,s,call.ordinal,&effect)?);
                        }
                        if seen.len()!=relevant{return None}
                    }
                }
            }
            Some(receipts)
        })() else {continue};
        out.extend(receipts);
    }
    out
}

#[cfg(test)]
#[test]
fn marker_effect_only_for_exact_assignment_through_mutable_formal_zero() {
    let source = SourceIdentity::new("test".into(),"marker".into(),"src/main.w".into(),"1".into());
    for layout in [ScalarTargetLayout::NATIVE64,ScalarTargetLayout::WASM32] {
        for (body,accepted) in [("(*b).marker=v;",true),("(*b).marker=v; (*b).other=v;",false)] {
            let code = format!("%%start\nstruct Buffer {{ i32[] entries; i32 marker; i32 other; }}\nunit(*!Buffer,i32) mark=fn(b,v){{ {body} }};\n%%end");
            let parsed=crate::parse_source(source.clone(),code,&[]);
            let prepared=crate::prepare_scalar_project_with_access(
                vec![(crate::scalar::derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),Vec::new())],
                vec![source.clone()],crate::scalar::ScalarPreparationInputs{target_layout:layout},
                Some(wosy_stdlib_source::CheckedAccessComponent::linked())).unwrap();
            let analysis=crate::scalar::analyze_scalar_build(&prepared);
            let module=&prepared.project().modules[0];
            let ScalarItem::Function(function)=&module.items[0] else {panic!("mark")};
            let cfg=analysis.reference_cfg(0,0,None).unwrap();
            let observed=MarkerEffect::certify(module,function,cfg,prepared.function_calls(0,0));
            assert_eq!(observed.is_some(),accepted,"{body}: {cfg:#?}");
            if let Some(effect)=observed {
                assert_eq!(effect.field,module.structs[0].fields[1].id);
                assert_eq!(effect.callee,SourceSpan::new(source.clone(),function.name_span));
            }
        }
    }
}
