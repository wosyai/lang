use super::*;
use super::super::reference::{NamedPlaceRootIdentity, OccurrenceEdge, OccurrenceParent, PlainNameIdentity};
use wosy_syntax::SourceSpan;

#[derive(Clone)]
pub(super) struct GuardRow {
    facts: HashMap<SourceSpan, ObservedExactValue>,
}

impl GuardRow {
    pub(super) fn apply(&self, storage:&mut super::super::checker_flow::ProjectedStorage) -> Option<()> {
        for (source,atom) in &self.facts {
            match atom {
                ObservedExactValue::Boolean(value)=>storage.observe_boolean(source.clone(),*value),
                ObservedExactValue::Integer(ty,value)=>storage.observe_scalar(source.clone(),ty,value),
                ObservedExactValue::F32(value)=>storage.observe_float(source.clone(),ObservedFloatAtom::Single(value.0)),
                ObservedExactValue::Enum(id,tag)=>storage.observe_enum(source.clone(),id.clone(),*tag),
                _=>return None,
            }
        }
        Some(())
    }
}

pub(super) fn plan(project:&ScalarProject,calls:&ProjectCallSiteResults,target:PreparedCallable,
    body:&FunctionCallSites)->Option<GuardRow> {
    let structure=&body.structure;
    let parents=super::range_envelopes::occurrence_parents(body)?;
    let mut shared:Option<HashSet<OccurrenceOrdinal>>=None;
    for site in structure.checker_directives.keys() {
        let mut here=OccurrenceParent::Expression(*site);
        let mut guards=HashSet::new();
        while here!=OccurrenceParent::Block(structure.root) {
            let &(parent,edge)=parents.get(&here)?;
            if let (OccurrenceParent::Expression(at),OccurrenceEdge::ThenBranch)=(parent,edge) {
                if let Some(ConditionalRegion::Unit {condition,..}|ConditionalRegion::Value {condition,..})=body.conditionals.get(&at) {
                    guards.insert(*condition);
                }
            }
            here=parent;
        }
        if let Some(shared)=&mut shared {
            shared.retain(|condition|guards.contains(condition));
        } else { shared=Some(guards); }
    }
    let owner=&project.modules.get(target.0)?.source;
    let mut suitable=shared?.into_iter().filter_map(|condition|
        guard_atoms(body,condition,owner).map(|row|(condition,row))).collect::<Vec<_>>();
    // Prefer the strongest common guard. A failed witness never permits
    // importing the unchecked part of a weaker precondition.
    suitable.sort_unstable_by_key(|(condition,row)|(std::cmp::Reverse(row.facts.len()),condition.0));
    for (_,row) in suitable {
        if stable_for_all_predecessor_calls(project,calls,target,&row.facts) {return Some(row);}
    }
    None
}

fn guard_atoms(body:&FunctionCallSites,root:OccurrenceOrdinal,owner:&SourceIdentity)->Option<GuardRow> {
    use super::super::checker_flow::projected_f32::ExactF32;
    let st=&body.structure;
    let module=|at| match body.prepared_plain_name(at)? {
        PlainNameIdentity::ModuleValue(decl) if &decl.source==owner =>Some(decl.clone()),
        _=>None,
    };
    let literal=|at| {
        let ty=st.checked_types.expressions.get(&at)?;
        if *ty==ScalarType::F32 {
            let mut source=at;
            let mut negative=false;
            while let Some(operand)=st.observed_f32_negations.get(&source) {
                if st.checked_types.expressions.get(operand)!=Some(&ScalarType::F32) {return None;}
                negative=!negative;
                source=*operand;
            }
            let bits=*st.projected_f32_literals.get(&source)?;
            let value=ExactF32::checked_bits(bits^(u32::from(negative)<<31))?;
            // Equality to zero does not distinguish the signed zeros; do
            // not invent a bit pattern that a later arithmetic may observe.
            return (value.0&0x7fff_ffff!=0).then_some(ObservedExactValue::F32(value));
        }
        if let Some((id,tag))=st.observed_enum_tags.get(&at) {
            if matches!(ty,ScalarType::Enum(actual) if id==actual) {return Some(ObservedExactValue::Enum(id.clone(),*tag));}
            return None;
        }
        if is_integer_type(ty) {
            return Some(ObservedExactValue::Integer(ty.clone(),st.prepared_range_literals.get(&at)?.clone()));
        }
        None
    };
    let mut facts=HashMap::new();
    let mut pending=vec![root];
    while let Some(at)=pending.pop() {
        if st.checked_types.expressions.get(&at)!=Some(&ScalarType::Bool) {return None;}
        if let Some(cut)=body.short_circuits.get(&at) {
            if !cut.evaluate_right_when||cut.bypass {return None;}
            pending.extend([cut.right,cut.left]);
            continue;
        }
        let (declaration,value)=if let Some(decl)=module(at) {
            (decl,ObservedExactValue::Boolean(true))
        } else if let Some(operand)=st.observed_bool_negations.get(&at) {
            if st.checked_types.expressions.get(operand)!=Some(&ScalarType::Bool) {return None;}
            (module(*operand)?,ObservedExactValue::Boolean(false))
        } else {
            let (left,BinaryOperator::Equal,right)=st.prepared_range_binary.get(&at)
                .or_else(||st.projected_f32_comparisons.get(&at))
                .or_else(||st.observed_enum_comparisons.get(&at))? else {return None;};
            let (place,atom)=if module(*left).is_some() {(*left,*right)} else {(*right,*left)};
            let value=literal(atom)?;
            if st.checked_types.expressions.get(&place)!=Some(&value.ty()) {return None;}
            (module(place)?,value)
        };
        if let Some(prior)=facts.insert(declaration,value.clone()) {
            if prior!=value {return None;}
        }
    }
    (!facts.is_empty()).then_some(GuardRow {facts})
}

fn stable_for_all_predecessor_calls(project:&ScalarProject,calls:&ProjectCallSiteResults,root:PreparedCallable,
    guarded:&HashMap<SourceSpan,ObservedExactValue>)->bool {
    stable(project,calls,root,guarded).is_some()
}

fn stable(project:&ScalarProject,calls:&ProjectCallSiteResults,root:PreparedCallable,
    guarded:&HashMap<SourceSpan,ObservedExactValue>)->Option<()> {
    let mut visited=HashSet::new();
    let mut pending=vec![root];
    while let Some(target)=pending.pop() {
        if !visited.insert(target) {continue;}
        let body=calls.function_body(target.0,target.1,None)?;
        if !body.arms.is_empty() || !body.callable_escapes.is_empty() || !body.allocation_length_calls.is_empty()
            || !body.structure.prepared_callable_value_uses.is_empty()
            || body.structure.blocks.iter().any(|block|block.unsafe_context)
        {return None;}
        for at in (0..body.occurrences.len()).map(OccurrenceOrdinal) {
            if matches!(body.prepared_named_place_root(at),Some(NamedPlaceRootIdentity::ModuleValue(decl)) if guarded.contains_key(decl))
                || matches!(body.prepared_direct_destination(at),Some(DirectDestinationIdentity::Module(decl)) if guarded.contains_key(decl))
            {return None;}
        }
        for call in &body.call_occurrences {
            match body.resolved_call_site(call.ordinal)?.target {
                ResolvedCallTarget::Core(_)=>{},
                ResolvedCallTarget::ModuleCallable {..}=>{
                    let signature=body.checked_call_signatures.get(&call.ordinal)?;
                    pending.push(authenticate_prepared_direct_edge(project,calls,target.0,body,call.ordinal,signature)?);
                }
                _=>return None,
            }
        }
    }
    Some(())
}
