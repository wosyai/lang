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

// Find the common occurrence ancestor once. A node off the first path
// is visited once, then memoized at its join depth on that path. A branch
// is inherited only when its exact child edge dominates every obligation.
fn common_predecessor_branches(
    body:&FunctionCallSites, visits:&mut usize,
)->Option<Vec<(OccurrenceOrdinal,bool)>> {
    let structure=&body.structure;
    let parents=super::range_envelopes::occurrence_parents(body)?;
    let root=OccurrenceParent::Block(structure.root);
    let mut sites=structure.checker_directives.keys();
    let mut here=OccurrenceParent::Expression(*sites.next()?);
    let mut first=Vec::new();
    while here!=root {
        let &(parent,edge)=parents.get(&here)?;
        *visits+=1;
        first.push((here,parent,edge));
        here=parent;
    }
    let mut index=HashMap::from([(root,0)]);
    for (offset,(child,_,_)) in first.iter().rev().enumerate() {
        index.insert(*child,offset+1);
    }
    let mut common=first.len();
    let mut trail=Vec::new();
    for site in sites {
        let mut here=OccurrenceParent::Expression(*site);
        let join=loop {
            if let Some(&depth)=index.get(&here) { break depth; }
            trail.push(here);
            *visits+=1;
            here=parents.get(&here)?.0;
        };
        common=common.min(join);
        if common==0 { return Some(Vec::new()); }
        for child in trail.drain(..) { index.insert(child,join); }
    }
    Some(first.into_iter().rev().take(common).filter_map(|(_,parent,edge)| {
        let OccurrenceParent::Expression(at)=parent else {return None;};
        let (ConditionalRegion::Unit {condition,..}|ConditionalRegion::Value {condition,..})=
            body.conditionals.get(&at)? else {return None;};
        match edge {
            OccurrenceEdge::ThenBranch => Some((*condition,true)),
            OccurrenceEdge::ElseBranch => Some((*condition,false)),
            _ => None,
        }
    }).collect())
}

#[cfg(test)]
pub(super) fn common_guard_visits(body:&FunctionCallSites)->Option<(usize,usize)> {
    let mut visits=0;
    Some((common_predecessor_branches(body,&mut visits)?.len(),visits))
}

pub(super) fn plan(project:&ScalarProject,calls:&ProjectCallSiteResults,target:PreparedCallable,
    body:&FunctionCallSites)->Option<GuardRow> {
    let shared=common_predecessor_branches(body,&mut 0)?;
    let owner=&project.modules.get(target.0)?.source;
    let mut suitable=shared.into_iter().filter_map(|(condition,accepted)|
        guard_atoms(body,condition,accepted,owner).map(|row|(condition,row))).collect::<Vec<_>>();
    if suitable.is_empty() { return None; }
    suitable.sort_unstable_by_key(|(condition,_)|condition.0);
    let candidates = suitable.iter().flat_map(|(_,row)| row.facts.keys().cloned()).collect();
    let touched = touched_by_predecessor_calls(project,calls,target,&candidates)?;
    let mut facts = HashMap::new();
    for (_,row) in suitable {
        // The other conjuncts are still real required preconditions. Only
        // identities untouched by this activation can be seeded at entry.
        for (source,value) in row.facts {
            if touched.contains(&source) { continue; }
            if let Some(prior) = facts.insert(source,value.clone()) {
                // An impossible pair of branch premises does not by itself
                // authorize returning a selected initialization snapshot.
                if prior != value { return None; }
            }
        }
    }
    (!facts.is_empty()).then_some(GuardRow { facts })
}

fn guard_atoms(body:&FunctionCallSites,root:OccurrenceOrdinal,accepted:bool,owner:&SourceIdentity)->Option<GuardRow> {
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
    let mut pending=vec![(root,accepted)];
    while let Some((at,accept))=pending.pop() {
        if st.checked_types.expressions.get(&at)!=Some(&ScalarType::Bool) {return None;}
        if let Some(operand)=st.observed_bool_negations.get(&at) {
            pending.push((*operand,!accept));
            continue;
        }
        if let Some(cut)=body.short_circuits.get(&at) {
            // The required output is not the short-circuit value. Both
            // operands therefore have the same unique required truth value.
            if cut.bypass==accept||cut.evaluate_right_when!=accept {return None;}
            pending.extend([(cut.right,accept),(cut.left,accept)]);
            continue;
        }
        let (declaration,value)=if let Some(decl)=module(at) {
            (decl,ObservedExactValue::Boolean(accept))
        } else {
            let (left,operator,right)=st.prepared_range_binary.get(&at)
                .or_else(||st.projected_f32_comparisons.get(&at))
                .or_else(||st.observed_enum_comparisons.get(&at))?;
            if !matches!((operator,accept),(BinaryOperator::Equal,true)|(BinaryOperator::NotEqual,false)) {return None;}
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

fn touched_by_predecessor_calls(
    project:&ScalarProject,calls:&ProjectCallSiteResults,root:PreparedCallable,
    candidates:&HashSet<SourceSpan>,
)->Option<HashSet<SourceSpan>> {
    let mut touched=HashSet::new();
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
            if let Some(NamedPlaceRootIdentity::ModuleValue(decl))=body.prepared_named_place_root(at) {
                if candidates.contains(decl) { touched.insert(decl.clone()); }
            }
            if let Some(DirectDestinationIdentity::Module(decl))=body.prepared_direct_destination(at) {
                if candidates.contains(decl) { touched.insert(decl.clone()); }
            }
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
    Some(touched)
}

/// Values read from the *successfully completed* Wosy initialization,
/// restricted to identities no prepared function can mutate or expose.
/// The caller must withhold this receipt from unverified artifact ingress.
fn primitive_value_projection(body:&FunctionCallSites, at:OccurrenceOrdinal,
    parents:&HashMap<OccurrenceParent,(OccurrenceParent,OccurrenceEdge)>) -> bool {
    let mut at=OccurrenceParent::Place(at);
    let mut projected=false;
    while let Some(&(parent,edge))=parents.get(&at) {
        match (parent,edge) {
            (OccurrenceParent::Place(_),OccurrenceEdge::PlaceBase)=>{
                projected=true;
                at=parent;
            }
            (OccurrenceParent::Expression(expression),OccurrenceEdge::ExpressionPlace) if projected=>{
                // Address-taking has a reference result; destination and
                // dereference-pointer edges cannot terminate as this typed
                // primitive value projection.
                return body.structure.checked_types.expressions.get(&expression).is_some_and(|ty|
                    is_integer_type(ty)||matches!(ty,ScalarType::F32|ScalarType::F64));
            }
            _=>return false,
        }
    }
    false
}

enum CompletedArray<'a> {
    Fixed(super::super::checker_flow::ObservedFixedIntegerArray),
    Nested(InitializerValue<'a>),
}

pub(super) struct CompletedSourceRow<'a> {
    scalars: GuardRow,
    arrays: HashMap<SourceSpan,CompletedArray<'a>>,
}

impl CompletedSourceRow<'_> {
    pub(super) fn apply(&self, storage:&mut super::super::checker_flow::ProjectedStorage) -> Option<()> {
        self.scalars.apply(storage)?;
        for declaration in self.arrays.keys() { storage.observe_aggregate(declaration.clone()); }
        Some(())
    }

    pub(super) fn array_cell(
        &self, cell:&super::super::checker_flow::observed_f32_array::Cell, ty:&ScalarType,
    ) -> Option<(ObservedExactValue,usize)> {
        match self.arrays.get(&cell.declaration)? {
            CompletedArray::Fixed(backing)=>Some((ObservedExactValue::Integer(ty.clone(),
                backing.read(&cell.indices,ty)?.clone()),1)),
            CompletedArray::Nested(value)=>observed_passive_array_element(value,&cell.indices,ty,None),
        }
    }
}

pub(super) struct CompletedSourceValues<'a> {
    values: HashMap<usize,CompletedSourceRow<'a>>,
}

impl<'a> CompletedSourceValues<'a> {
    pub(super) fn authenticate(owner:&PreparedCheckerProject,init:&CheckedInitialization<'a>)->Option<Self> {
        let (project,calls)=owner.parts();
        if owner.has_outside_dispatch()
            || init.visits.iter().any(|visit|*visit!=InitializationVisit::Completed)
            || init.visits.len()!=project.modules.len()
        {return None;}
        use super::super::control::InitializationDestination;
        let literal_array_roots=project.modules.iter().flat_map(|module|module.items.iter().filter_map(|item| {
            let ScalarItem::Binding(binding)=item else {return None;};
            (!binding.is_allocation && matches!(binding.value,super::super::ScalarExpression::ArrayLiteral {..})
                && (observed_nested_array_leaf(&binding.declared_type).is_some()
                    || matches!(&binding.declared_type,ScalarType::Array {element,..} if is_integer_type(element))))
                .then(||SourceSpan::new(module.source.clone(),binding.name_span))
        })).collect::<HashSet<_>>();
        let mut written=HashSet::new();
        for (ordinal,module) in project.modules.iter().enumerate() {
            let region=calls.initialization_region(ordinal)?;
            let ModuleInitializationDetail::Occurrences(topology)=&region.detail else {return None;};
            if !topology.callable_escapes.is_empty()||topology.structure.blocks.iter().any(|block|block.unsafe_context)
            {return None;}
            for root in topology.identities.roots.values() {
                if let InitializationStorage::Module(span)=root {
                    written.insert(SourceSpan::new(module.source.clone(),*span));
                }
            }
            for destination in topology.identities.destinations.values() {
                if let InitializationDestination::Existing(InitializationStorage::Module(span))=destination {
                    written.insert(SourceSpan::new(module.source.clone(),*span));
                }
            }
            let mut pending=module.items.iter().enumerate()
                .filter(|(_,item)|matches!(item,ScalarItem::Function(_)))
                .map(|(item,_)|calls.function_body(ordinal,item,None)).collect::<Option<Vec<_>>>()?;
            while let Some(body)=pending.pop() {
                if body.structure.blocks.iter().any(|block|block.unsafe_context)
                    || !body.callable_escapes.is_empty()
                    || !body.structure.prepared_callable_value_uses.is_empty()
                {return None;}
                let mut parents=None;
                for at in (0..body.occurrences.len()).map(OccurrenceOrdinal) {
                    if let Some(NamedPlaceRootIdentity::ModuleValue(decl))=body.prepared_named_place_root(at) {
                        // A prepared element value read neither writes nor
                        // exposes a primitive literal array. Everything else
                        // stays under the same conservative effect census.
                        if literal_array_roots.contains(decl) {
                            if parents.is_none() { parents=Some(super::range_envelopes::occurrence_parents(body)?); }
                            if primitive_value_projection(body,at,parents.as_ref()?) { continue; }
                        }
                        written.insert(decl.clone());
                    }
                    if let Some(DirectDestinationIdentity::Module(decl))=body.prepared_direct_destination(at) {
                        written.insert(decl.clone());
                    }
                }
                for call in &body.call_occurrences {
                    match body.resolved_call_site(call.ordinal)?.target {
                        ResolvedCallTarget::Core(_)=>{},
                        ResolvedCallTarget::ModuleCallable {..}=>{
                            let signature=body.checked_call_signatures.get(&call.ordinal)?;
                            let (provider,_)=authenticate_prepared_direct_edge(project,calls,ordinal,body,call.ordinal,signature)?;
                            if init.visits.get(provider)!=Some(&InitializationVisit::Completed) {return None;}
                        }
                        // An opaque effect or indirect entry may participate
                        // in the interval after snapshot creation.
                        _=>return None,
                    }
                }
                pending.extend(&body.arms);
            }
        }
        let mut values=HashMap::new();
        for (ordinal,module) in project.modules.iter().enumerate() {
            let mut facts=HashMap::new();
            let mut arrays=HashMap::new();
            for item in &module.items {
                let ScalarItem::Binding(binding)=item else {continue;};
                let decl=SourceSpan::new(module.source.clone(),binding.name_span);
                if written.contains(&decl) {continue;}
                if literal_array_roots.contains(&decl) {
                    if let Some(fixed)=init.projected_storage.known_fixed_integer_backing(&decl,&binding.declared_type) {
                        arrays.insert(decl.clone(),CompletedArray::Fixed(fixed));
                    } else if let Some(InitializerValue::PassiveAggregate {ty,generation,depth,value})=
                        init.completed_arrays.get(&ordinal).and_then(|values|values.get(&decl.range))
                    {
                        if *ty==&binding.declared_type && observed_nested_array_leaf(ty).is_some() {
                            arrays.insert(decl.clone(),CompletedArray::Nested(InitializerValue::PassiveAggregate {
                                ty,generation:*generation,depth:*depth,value:Rc::clone(value),
                            }));
                        }
                    }
                }
                if let Some(value)=init.projected_storage.observed_atom(&decl) {
                    // Accept only the typed value from the original
                    // literal producer, not an incidental solver choice
                    // from a potentially varying startup call.
                    let exact_literal=match (&binding.value,&value) {
                        (expression,ObservedExactValue::Integer(_,actual))=>
                            // A typed unary negative can be the original exact literal too.
                            super::super::typecheck::concrete_integer_literal(expression).is_some_and(|value| value.as_ref()==actual),
                        (super::super::ScalarExpression::Float {value,..},ObservedExactValue::F32(actual))=>
                            (*value as f32).to_bits()==actual.0,
                        (super::super::ScalarExpression::Boolean {value,..},ObservedExactValue::Boolean(actual))=>value==actual,
                        (super::super::ScalarExpression::Member {enum_tag:Some(tag),..},ObservedExactValue::Enum(_,actual))=>tag==actual,
                        _=>false,
                    };
                    if exact_literal&&value.ty()==binding.declared_type {facts.insert(decl,value);}
                }
            }
            if !facts.is_empty() || !arrays.is_empty() {
                values.insert(ordinal,CompletedSourceRow {scalars:GuardRow {facts},arrays});
            }
        }
        Some(Self {values})
    }

    pub(super) fn for_module(&self,ordinal:usize)->Option<&CompletedSourceRow<'a>> {
        self.values.get(&ordinal)
    }
}
