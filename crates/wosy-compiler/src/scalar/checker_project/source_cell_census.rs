use super::*;
use crate::scalar::checker_flow::observed_f32_array::typed_provider_place;
use crate::scalar::reference::{BlockOrdinal, NamedPlaceRootIdentity, OccurrenceEdge, OccurrenceNode, OccurrenceParent, PlainNameIdentity};
use wosy_syntax::SourceSpan;

#[derive(Debug, Eq, PartialEq)]
pub(super) enum AccessKind {
    Read,
    Write { block: BlockOrdinal, item: usize, destination: usize },
    // A non-value use, whole-root transfer, uncertain alias or unsupported
    // projection is never inferred to be the same typed primitive cell.
    Opaque,
}

#[derive(Debug)]
pub(super) struct Access {
    pub(super) owner: PreparedCallable,
    pub(super) arms: Vec<usize>,
    pub(super) root: SourceSpan,
    pub(super) place: OccurrenceOrdinal,
    pub(super) indices: Vec<(OccurrenceOrdinal,u64)>,
    pub(super) kind: AccessKind,
}

/// Describes exact source accesses in prepared *function* bodies. This
/// inventory is not a statement about the selected artifact's imports,
/// initialization, or what an opaque boundary can do to storage.
pub(super) fn authored_function_uses(
    project: &ScalarProject,
    calls: &ProjectCallSiteResults,
    selected: &HashSet<SourceSpan>,
) -> Option<Vec<Access>> {
    let mut uses=Vec::new();
    for (module,source) in project.modules.iter().enumerate() {
        for (item,declaration) in source.items.iter().enumerate() {
            if !matches!(declaration,ScalarItem::Function(_)) {continue;}
            let owner=(module,item);
            let body=calls.function_body(module,item,None)?;
            let mut stack=vec![(body,Vec::new())];
            while let Some((body,arms))=stack.pop() {
                stack.extend(body.arms.iter().enumerate().rev().map(|(n,arm)|{
                    let mut identity=arms.clone();
                    identity.push(n);
                    (arm,identity)
                }));
                let mut parents=None;
                for n in 0..body.occurrences.len() {
                    let at=OccurrenceOrdinal(n);
                    if let Some(NamedPlaceRootIdentity::ModuleValue(root))=body.prepared_named_place_root(at) {
                        if selected.contains(root) {
                            let parents=match &parents {
                                Some(known)=>known,
                                None=>{
                                    parents=Some(super::range_envelopes::occurrence_parents(body)?);
                                    parents.as_ref()?
                                }
                            };
                            let mut place=at;
                            let mut terminal=parents.get(&OccurrenceParent::Place(place))?;
                            while let (OccurrenceParent::Place(parent),OccurrenceEdge::PlaceBase)=*terminal {
                                place=parent;
                                terminal=parents.get(&OccurrenceParent::Place(place))?;
                            }
                            let ty=body.structure.checked_types.places.get(&place)?;
                            let typed=if is_integer_type(ty)||matches!(ty,ScalarType::F32|ScalarType::F64) {
                                typed_provider_place(body,place,ty).filter(|place|place.declaration==root &&
                                    !place.selectors.is_empty())
                            } else { None };
                            let (kind,indices)=match (typed,*terminal) {
                                (Some(typed),(OccurrenceParent::Expression(expression),OccurrenceEdge::ExpressionPlace))
                                    if body.structure.checked_types.expressions.get(&expression)==Some(ty) =>
                                    (AccessKind::Read,typed.selectors),
                                (Some(typed),(OccurrenceParent::Block(block),OccurrenceEdge::AssignmentDestination {item,destination}))
                                    if body.assignments.get(&(block,item)).is_some_and(|group|
                                        group.destinations().as_slice().get(destination).is_some_and(|selected|
                                            selected.destination==place && matches!(&selected.replacement,
                                                super::super::control::AssignmentReplacement::Resolved(actual) if actual==ty))) =>
                                    (AccessKind::Write {block,item,destination},typed.selectors),
                                _=>(AccessKind::Opaque,Vec::new()),
                            };
                            uses.push(Access {owner,arms:arms.clone(),root:root.clone(),place,indices,kind});
                        }
                    }
                    let read_root=match body.prepared_plain_name(at) {
                        Some(PlainNameIdentity::ModuleValue(root))=>Some(root),
                        _=>None,
                    };
                    let assigned_root=match body.prepared_direct_destination(at) {
                        Some(DirectDestinationIdentity::Module(root))=>Some(root),
                        _=>None,
                    };
                    for root in read_root.into_iter().chain(assigned_root) {
                        if selected.contains(root) {
                            uses.push(Access {owner, arms:arms.clone(), root:root.clone(), place:at,
                                indices:Vec::new(),kind:AccessKind::Opaque});
                        }
                    }
                }
            }
        }
    }
    Some(uses)
}

/// Comparing bare source argument names is insufficient; require each
/// selector to be an immutable by-value formal of the exact prepared
/// owner. This returns terms, never a claim that any index is in bounds.
pub(super) fn immutable_selector_formals(
    body:&FunctionCallSites, indices:&[(OccurrenceOrdinal,u64)],
) -> Option<Vec<(usize,u64)>> {
    let ids=body.boundary.checker_parameter_bindings.as_deref()?;
    let used=indices.iter().map(|(at,extent)| {
        if body.structure.checked_types.expressions.get(at)!=Some(&ScalarType::U64) {
            return None;
        }
        let PlainNameIdentity::Lexical(formal)=body.prepared_plain_name(*at)? else {
            return None;
        };
        Some((ids.iter().position(|id|id==formal)?,*extent))
    }).collect::<Option<Vec<_>>>()?;
    if body.structure.blocks.iter().any(|block|block.unsafe_context) {return None;}
    for at in (0..body.occurrences.len()).map(OccurrenceOrdinal) {
        let altered=match body.prepared_direct_destination(at) {
            Some(DirectDestinationIdentity::Existing(binding))=>Some(binding),
            _=>match body.prepared_named_place_root(at) {
                Some(NamedPlaceRootIdentity::Lexical(binding))=>Some(binding),
                _=>None,
            }
        };
        if altered.is_some_and(|binding|used.iter().any(|(axis,_)|&ids[*axis]==binding)) {
            return None;
        }
    }
    Some(used)
}

pub(super) fn single_cell_store_value(
    body:&FunctionCallSites, access:&Access,
) -> Option<(BlockOrdinal,usize,OccurrenceOrdinal)> {
    use super::super::control::AssignmentReplacement;
    let AccessKind::Write {block,item,destination:0}=access.kind else {return None;};
    let group=body.assignments.get(&(block,item))?;
    let [dst]=group.destinations().as_slice() else {return None;};
    let [rhs]=group.rhs_evaluations().as_slice() else {return None;};
    let AssignmentReplacement::Resolved(ty)=&dst.replacement else {return None;};
    let st=&body.structure;
    if dst.destination!=access.place
        || group.projected_outputs().len()!=0 || !is_integer_type(ty)
        || st.checked_types.places.get(&dst.destination)!=Some(ty)
        || st.checked_types.expressions.get(&rhs.expression)!=Some(ty)
        || st.edges.get(&(OccurrenceParent::Block(block),OccurrenceEdge::AssignmentRhs {item,output:0}))
            !=Some(&OccurrenceNode::Expression(rhs.expression))
    {return None;}
    Some((block,item,rhs.expression))
}

#[derive(Clone,Debug,PartialEq,Eq)]
pub(super) enum CacheKeyTerm {
    Formal(usize),
    DirectStorage(SourceSpan),
    IntegerLiteral(BigInt),
}

#[derive(Clone,Debug,PartialEq,Eq)]
pub(super) struct CacheMissKey {
    pub(super) storage:SourceSpan,
    pub(super) indices:Vec<(usize,u64)>,
    pub(super) ty:ScalarType,
    pub(super) expected:CacheKeyTerm,
}

/// Extract the true source guard of a cache store, without assuming the
/// cache is valid. A false disjunction yields equality of every listed
/// checked key to its original typed term. Normal/readonly evaluation and
/// stable storage between that branch decision and the use are additional
/// separate premises for deriving a hit predicate.
pub(super) fn cache_miss_guard_keys(
    body:&FunctionCallSites, then_block:BlockOrdinal,
) -> Option<Vec<CacheMissKey>> {
    let mut candidates=body.conditionals.iter().filter_map(|(site,region)| match region {
        ConditionalRegion::Unit{condition,then_block:actual,..} if *actual==then_block=>Some((*site,*condition)),
        _=>None,
    });
    let (site,root)=candidates.next()?;
    if candidates.next().is_some() {return None;}
    let st=&body.structure;
    if st.checked_types.expressions.get(&root)!=Some(&ScalarType::Bool)
        || st.edges.get(&(OccurrenceParent::Expression(site),OccurrenceEdge::Condition))
            !=Some(&OccurrenceNode::Expression(root))
        || st.edges.get(&(OccurrenceParent::Expression(site),OccurrenceEdge::ThenBranch))
            !=Some(&OccurrenceNode::Block(then_block))
    {return None;}
    let formal_ids=body.boundary.checker_parameter_bindings.as_deref()?;
    let mut stable=formal_ids.iter().enumerate().map(|(axis,id)|(id,axis)).collect::<HashMap<_,_>>();
    if st.blocks.iter().any(|block|block.unsafe_context) {return None;}
    for at in (0..body.occurrences.len()).map(OccurrenceOrdinal) {
        if let Some(DirectDestinationIdentity::Existing(binding))=body.prepared_direct_destination(at) {
            stable.remove(binding);
        }
        if let Some(NamedPlaceRootIdentity::Lexical(binding))=body.prepared_named_place_root(at) {
            stable.remove(binding);
        }
    }
    let parse_cell=|at,ty:&ScalarType|{
        let OccurrenceNode::Place(place)=st.edges.get(&(OccurrenceParent::Expression(at),OccurrenceEdge::ExpressionPlace))?
            else {return None;};
        let place=typed_provider_place(body,*place,ty)?;
        let indices=immutable_selector_formals(body,&place.selectors)?;
        Some((place.declaration.clone(),indices))
    };
    let term=|at,ty:&ScalarType| {
        if st.checked_types.expressions.get(&at)!=Some(ty) {return None;}
        if let Some(value)=st.prepared_range_literals.get(&at) {
            return Some(CacheKeyTerm::IntegerLiteral(value.clone()));
        }
        match body.prepared_plain_name(at)? {
            PlainNameIdentity::Lexical(binding)=>Some(CacheKeyTerm::Formal(*stable.get(binding)?)),
            PlainNameIdentity::ModuleValue(source)=>Some(CacheKeyTerm::DirectStorage(source.clone())),
            _=>None,
        }
    };
    let mut got=Vec::new();
    let mut pending=vec![root];
    while let Some(condition)=pending.pop() {
        if let Some(cut)=body.short_circuits.get(&condition) {
            if cut.evaluate_right_when || !cut.bypass || cut.join!=condition {return None;}
            pending.extend([cut.right,cut.left]);
            continue;
        }
        let (left,operator,right)=st.prepared_range_binary.get(&condition)?;
        if *operator!=BinaryOperator::NotEqual {return None;}
        let ty=st.checked_types.expressions.get(left)?;
        if !is_integer_type(ty) || st.checked_types.expressions.get(right)!=Some(ty) {return None;}
        let (storage,indices,expected)=if let Some((storage,indices))=parse_cell(*left,ty) {
            (storage,indices,term(*right,ty)?)
        } else {
            let (storage,indices)=parse_cell(*right,ty)?;
            (storage,indices,term(*left,ty)?)
        };
        got.push(CacheMissKey {storage,indices,ty:ty.clone(),expected});
    }
    (!got.is_empty()).then_some(got)
}

/// A normal-completion theorem for one actual store group. It is not a
/// closure or startup receipt. In particular the caller must separately
/// authenticate all relevant writer/alias paths, every incoming index
/// bound, and a stable live dependency row when applying it.
pub(super) struct NormalCacheStoreRelation {
    pub(super) owner: PreparedCallable,
    pub(super) branch: BlockOrdinal,
    pub(super) value_return_site: OccurrenceOrdinal,
    pub(super) target: PreparedCallable,
    pub(super) indices: Vec<(usize,u64)>,
    readonly:ordered_float_prefix::ReadonlyValuePlan,
    argument_key_count:usize,
    dependency_keys:Vec<usize>,
    pub(super) keys: Vec<CacheMissKey>,
}

pub(super) fn seal_normal_cache_store_relation(
    project:&ScalarProject,calls:&ProjectCallSiteResults,
    value:&Access, selected_key_writes:&[&Access],
)->Option<NormalCacheStoreRelation> {
    let body=calls.function_body(value.owner.0,value.owner.1,None)?;
    if !value.arms.is_empty(){return None;}
    let (branch,value_position,rhs)=single_cell_store_value(body,value)?;
    let st=&body.structure;
    let indices=immutable_selector_formals(body,&value.indices)?;
    let keys=cache_miss_guard_keys(body,branch)?;
    if selected_key_writes.len()!=keys.len(){return None;}
    let declarations=keys.iter().map(|key|(&key.storage,key)).collect::<HashMap<_,_>>();
    if declarations.len()!=keys.len() || declarations.contains_key(&value.root){return None;}
    let signature=body.checked_call_signatures.get(&rhs)?;
    let target=authenticate_prepared_direct_edge(project,calls,value.owner.0,body,rhs,signature)?;
    let readonly=ordered_float_prefix::plan_readonly_value_call(project,calls,target)?;
    if !ordered_float_prefix::readonly_integer_boolean_effects(&readonly,calls){return None;}

    let outputs=signature.outputs.outputs.as_slice();
    let [output]=outputs else {return None;};
    if !is_integer_type(&output.ty){return None;}
    let ids=body.boundary.checker_parameter_bindings.as_deref()?;
    let mut byvalue=ids.iter().enumerate().map(|(axis,id)|(id,axis)).collect::<HashMap<_,_>>();
    // Do not infer a stable formal from only the name in the guard.
    for at in (0..body.occurrences.len()).map(OccurrenceOrdinal){
        if let Some(DirectDestinationIdentity::Existing(id))=body.prepared_direct_destination(at){
            byvalue.remove(id);
        }
        if let Some(NamedPlaceRootIdentity::Lexical(id))=body.prepared_named_place_root(at){
            byvalue.remove(id);
        }
    }
    let original=|at,ty:&ScalarType|->Option<CacheKeyTerm>{
        if !is_integer_type(ty) || st.checked_types.expressions.get(&at)!=Some(ty){return None;}
        if let Some(literal)=st.prepared_range_literals.get(&at){
            return Some(CacheKeyTerm::IntegerLiteral(literal.clone()));
        }
        match body.prepared_plain_name(at)?{
            PlainNameIdentity::Lexical(id)=>Some(CacheKeyTerm::Formal(*byvalue.get(id)?)),
            PlainNameIdentity::ModuleValue(source)=>Some(CacheKeyTerm::DirectStorage(source.clone())),
            _=>None,
        }
    };
    let mut dependencies=signature.parameters.iter().enumerate().map(|(slot,ty)|{
        let OccurrenceNode::Expression(arg)=*st.edges.get(&(
            OccurrenceParent::Expression(rhs),OccurrenceEdge::CallArgument(slot)))? else {return None;};
        Some((original(arg,ty)?,ty.clone()))
    }).collect::<Option<Vec<_>>>()?;
    dependencies.extend(readonly.reads.iter().map(|(source,ty)|(CacheKeyTerm::DirectStorage(source.clone()),ty.clone())));
    // Cache key uniqueness is a property of the typed table, not a
    // heuristic width cap. Repeated source terms are harmless if each
    // actually supplied dependency is represented by a guard key.
    let dependency_keys=dependencies.iter().map(|(term,ty)|
        keys.iter().position(|key|&key.expected==term && &key.ty==ty)
    ).collect::<Option<Vec<_>>>()?;
    let argument_key_count=signature.parameters.len();
    let mut replaced=HashSet::new();
    let mut established=HashSet::from([value_position]);
    for write in selected_key_writes{
        if write.owner!=value.owner || !write.arms.is_empty()
            || immutable_selector_formals(body,&write.indices)?!=indices
            || !replaced.insert(&write.root)
        {return None;}
        let key=*declarations.get(&write.root)?;
        if key.indices!=indices{return None;}
        let (actual,at,value)=single_cell_store_value(body,write)?;
        if actual!=branch || at>=value_position || original(value,&key.ty)?!=key.expected
            || !established.insert(at) {
            return None;
        }
    }
    // Every other authored evaluation in this update region must be
    // accounted for. A known literal write to a disjoint named typed
    // array cannot change either the selected tables or a captured
    // scalar. A general call, pointer destination, or effect is not an
    // inert token, including a raw store after the value assignment.
    let scope=st.blocks.get(branch.0)?;
    if scope.unsafe_context{return None;}
    for item in &scope.items {
        let position=item.position;
        if established.contains(&position){continue;}
        let BlockItemKind::Assignment{group}=item.kind else {return None;};
        if group.block!=branch || group.item!=position{return None;}
        let group=body.assignments.get(&(branch,position))?;
        let [dst]=group.destinations().as_slice() else {return None;};
        let [rhs]=group.rhs_evaluations().as_slice() else {return None;};
        if group.projected_outputs().len()!=0{return None;}
        let super::super::control::AssignmentReplacement::Resolved(ty)=&dst.replacement else {return None;};
        if !is_integer_type(ty) || st.checked_types.expressions.get(&rhs.expression)!=Some(ty)
            || st.prepared_range_literals.get(&rhs.expression)
                .is_none_or(|literal|!integer_literal_fits_type(literal,ty))
        {return None;}
        let dst=typed_provider_place(body,dst.destination,ty)?;
        if dst.declaration==&value.root || declarations.contains_key(dst.declaration)
            || readonly.reads.iter().any(|(source,_)|source==dst.declaration)
        {return None;}
        // Address-taking and dimension knowledge are still explicit
        // caller premises; canonical selector identity is not a bound.
        let other=immutable_selector_formals(body,&dst.selectors)?;
        if other.len()!=indices.len() || !other.iter().zip(&indices).all(|((other_axis,other_extent),(axis,extent))|
            other_axis==axis && other_extent>=extent)
        {return None;}
    }
    Some(NormalCacheStoreRelation {owner:value.owner,branch,value_return_site:rhs,target,indices,
        readonly,argument_key_count,dependency_keys,keys})
}

/// Match an original requirement at the join directly after this actual
/// checked store branch. This does not prove the hit invariants: it
/// authenticates the demand to which an independently sealed argument
/// would apply. The call in the requirement is hypothetical, not a
/// new runtime edge or caller.
pub(super) fn original_cache_relation_demand(
    project:&ScalarProject,calls:&ProjectCallSiteResults,value:&Access,
    plan:&NormalCacheStoreRelation,
)->Option<ByteSpan> {
    if value.owner!=plan.owner{return None;}
    let body=calls.function_body(plan.owner.0,plan.owner.1,None)?;
    let st=&body.structure;
    let mut sites=st.checker_directives.iter();
    let (&site,directive)=sites.next()?;
    if sites.next().is_some() || directive.operation!=CheckerOperation::Require{return None;}
    let root=st.blocks.get(st.root.0)?;
    let index=root.items.iter().position(|item|
        matches!(item.kind,BlockItemKind::Evaluation{expression} if expression==site))?;
    let previous=root.items.get(index.checked_sub(1)?)?;
    let BlockItemKind::Evaluation{expression:guard}=previous.kind else {return None;};
    let ConditionalRegion::Unit{then_block,..}=body.conditionals.get(&guard)? else {return None;};
    if *then_block!=plan.branch{return None;}
    let OccurrenceNode::Expression(condition)=*st.edges.get(&(
        OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(0)))? else {return None;};
    if body.occurrences.get(condition.0)?.span!=directive.condition
        || st.checked_types.expressions.get(&condition)!=Some(&ScalarType::Bool){return None;}
    let (left,operator,right)=st.prepared_range_binary.get(&condition)?;
    if *operator!=BinaryOperator::Equal {return None;}
    let output_ty=st.checked_types.expressions.get(&plan.value_return_site)?;
    let actual_cell=|at|{
        if st.checked_types.expressions.get(&at)!=Some(output_ty){return None;}
        let OccurrenceNode::Place(place)=*st.edges.get(&(
            OccurrenceParent::Expression(at),OccurrenceEdge::ExpressionPlace))? else {return None;};
        let site=typed_provider_place(body,place,output_ty)?;
        (site.declaration==&value.root && immutable_selector_formals(body,&site.selectors)?==plan.indices)
            .then_some(())
    };
    let hypothetical=if actual_cell(*left).is_some(){*right}
        else {actual_cell(*right)?; *left};
    let signature=body.checked_call_signatures.get(&hypothetical)?;
    if authenticate_prepared_direct_edge(project,calls,plan.owner.0,body,hypothetical,signature)?!=plan.target
        || st.checked_types.expressions.get(&hypothetical)!=Some(output_ty)
    {return None;}
    for (index,ty) in signature.parameters.iter().enumerate() {
        let argument=|at| {
            let OccurrenceNode::Expression(argument)=*st.edges.get(&(
                OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(index)))? else {return None;};
            (st.checked_types.expressions.get(&argument)==Some(ty)).then_some(argument)
        };
        let actual=argument(plan.value_return_site)?;
        let imagined=argument(hypothetical)?;
        match (body.prepared_plain_name(actual),body.prepared_plain_name(imagined)) {
            (Some(PlainNameIdentity::Lexical(a)),Some(PlainNameIdentity::Lexical(b))) if a==b=>{},
            (Some(PlainNameIdentity::ModuleValue(a)),Some(PlainNameIdentity::ModuleValue(b))) if a==b=>{},
            _ if st.prepared_range_literals.get(&actual)
                .zip(st.prepared_range_literals.get(&imagined)).is_some_and(|(a,b)|a==b)=>{},
            _=>return None,
        }
    }
    Some(body.occurrences.get(site.0)?.span)
}

/// Close a source cache only after proving its cold state, the complete
/// authored writer inventory, every possible source arrival, and the
/// actual requirement at the join. Unknown/unsafe host authority is not
/// a source-side assertion about these tables.
pub(super) fn prove_closed_integer_cache(
    owner:&PreparedCheckerProject,target:PreparedCallable,body:&FunctionCallSites,
)->Option<Vec<ByteSpan>> {
    use source_call_census::{SourceCallCensus,SourceOwner,SourceUseKind};
    let (project,calls)=owner.parts();
    if owner.has_outside_dispatch() || owner.may_enter_independently(target)
        || !body.arms.is_empty() || body.contextual_formal().is_some()
    {return None;}
    let st=&body.structure;
    let root=st.blocks.get(st.root.0)?;
    let [guard,demand,output]=root.items.as_slice() else {return None;};
    let BlockItemKind::Evaluation{expression:guard}=guard.kind else {return None;};
    let BlockItemKind::Evaluation{expression:demand}=demand.kind else {return None;};
    let BlockItemKind::FinalOutput(output)=output.kind else {return None;};
    if output.output!=0 || !st.checker_directives.contains_key(&demand){return None;}
    let ConditionalRegion::Unit{then_block,..}=body.conditionals.get(&guard)? else {return None;};
    let ty=st.checked_types.expressions.get(&output.expression)?;
    if !is_integer_type(ty){return None;}
    let OccurrenceNode::Place(output_place)=*st.edges.get(&(
        OccurrenceParent::Expression(output.expression),OccurrenceEdge::ExpressionPlace))?
        else {return None;};
    let output_place=typed_provider_place(body,output_place,ty)?;
    let value_root=output_place.declaration;
    let miss_keys=cache_miss_guard_keys(body,*then_block)?;
    let roots=miss_keys.iter().map(|term|term.storage.clone())
        .chain([value_root.clone()]).collect::<HashSet<_>>();
    if roots.len()!=miss_keys.len()+1{return None;}
    let output_indices=immutable_selector_formals(body,&output_place.selectors)?;
    let widened_startup=!closed_cell_effects(project,calls);
    if widened_startup && !source_declarations_have_closed_effects(project,calls){return None;}
    let uses=authored_function_uses(project,calls,&roots)?;
    // This exact rule reasons over one authenticated family owner. A
    // different writer/read route or escaped whole value needs its own
    // proof and cannot be silently treated as the original route.
    if uses.iter().any(|access|access.owner!=target || !access.arms.is_empty()
        || access.kind==AccessKind::Opaque
        || immutable_selector_formals(body,&access.indices).as_ref()!=Some(&output_indices))
    {return None;}
    let mut values=uses.iter().filter(|a|&a.root==value_root && matches!(a.kind,AccessKind::Write{..}));
    let value=values.next()?;
    if values.next().is_some(){return None;}
    let key_writes=uses.iter().filter(|a|&a.root!=value_root && matches!(a.kind,AccessKind::Write{..}))
        .collect::<Vec<_>>();
    let plan=seal_normal_cache_store_relation(project,calls,value,&key_writes)?;
    // On this closed-source route there is no partially published
    // transaction after a trapping arithmetic path. Extending this
    // certificate to partial primitives needs a separate totality proof.
    if !total_ordinary_integer_plan(&plan.readonly) {return None;}
    let actual=original_cache_relation_demand(project,calls,value,&plan)?;
    let source=SourceCallCensus::build(project,calls,[target])?;
    let incoming=source.uses.get(&target)?;
    if !incoming.escapes.is_empty() || incoming.sites.is_empty(){return None;}
    let mut by_caller=HashMap::<PreparedCallable,HashSet<OccurrenceOrdinal>>::new();
    for call in &incoming.sites {
        let SourceOwner::Function{declaration,arms}=&call.owner else {return None;};
        if !arms.is_empty() || call.kind!=SourceUseKind::Direct
            || !by_caller.entry(*declaration).or_default().insert(call.site?)
        {return None;}
    }
    let callers=SourceCallCensus::build(project,calls,by_caller.keys().copied())?;
    // A source occurrence that is unreachable is not actual-use
    // evidence. For this certificate demand an independently analyzed
    // source root with a direct unconditional seed before suppressing
    // the cache body's unused-root case.
    if !by_caller.iter().any(|(caller,sites)| {
        if caller.0!=target.0 || owner.may_enter_independently(*caller)
            || !callers.uses.get(caller).is_some_and(|u| u.sites.is_empty() && u.escapes.is_empty())
        {return false;}
        has_unconditional_cache_arrival(calls,*caller,sites)
    }) {return None;}
    let mut ranges=range_envelopes::PreparedEnvelopes::new(project,calls);
    let axes=plan.indices.iter().map(|(axis,_)|*axis).collect::<Vec<_>>();
    for (caller,mut required) in by_caller {
        for edge in ranges.all_symbolic_arrival_integer_axes(caller,target,&axes)? {
            if !required.remove(&edge.site){return None;}
            if let Some(inputs)=edge.ranges {
                if inputs.len()!=plan.indices.len(){return None;}
                for (range,(_,extent)) in inputs.iter().zip(&plan.indices) {
                    if range.low<BigInt::from(0) || range.high>=BigInt::from(*extent){return None;}
                }
            }
        }
        if !required.is_empty(){return None;}
    }
    let basis=verify_cold_cell_relation(project,calls,value,&plan,ty,widened_startup)?;
    if widened_startup {
        let uses=authored_function_uses(project,calls,&basis.roots)?;
        source_startup_preserves_selected_cells_with_copies(project,calls,&basis.roots,&uses,&basis.allowed_copy_sites)?;
    }
    Some(vec![actual])
}

fn has_unconditional_cache_arrival(
    calls:&ProjectCallSiteResults,caller:PreparedCallable,sites:&HashSet<OccurrenceOrdinal>,
)->bool {
    let Some(body)=calls.function_body(caller.0,caller.1,None) else {return false;};
    let st=&body.structure;
    let Some(root)=st.blocks.get(st.root.0) else {return false;};
    let [item]=root.items.as_slice() else {return false;};
    let BlockItemKind::FinalOutput(output)=item.kind else {return false;};
    let site=output.expression;
    if output.output!=0 || !sites.contains(&site){return false;}
    let Some(signature)=body.checked_call_signatures.get(&site) else {return false;};
    let Some(formals)=body.boundary.checker_parameter_bindings.as_deref() else {return false;};
    signature.parameters.iter().enumerate().all(|(index,ty)| {
        let Some(OccurrenceNode::Expression(arg))=st.edges.get(&(
            OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(index))) else {return false;};
        st.checked_types.expressions.get(arg)==Some(ty)
            && is_integer_type(ty)
            && (st.prepared_range_literals.contains_key(arg)
                || matches!(body.prepared_plain_name(*arg),Some(PlainNameIdentity::Lexical(id)) if formals.contains(id)))
    })
}

fn total_ordinary_integer_plan(plan:&ordered_float_prefix::ReadonlyValuePlan)->bool {
    use ordered_float_prefix::{Effect,SequenceKind};
    // The store certificate already authenticated all operand/output
    // types and rejects floating effects. Refuse integer operations
    // that may fail before the value slot is installed.
    plan.certificate.effects.iter().all(|entry| !matches!(&entry.operation,
        Effect::Sequence {kind:SequenceKind::Binary(BinaryOperator::Divide|BinaryOperator::Remainder
            |BinaryOperator::ShiftLeft|BinaryOperator::ShiftRight),..}
        | Effect::Sequence {kind:SequenceKind::Unary(UnaryOperator::Negate),..}))
}

// This scope has only ordinary typed source steps. No raw pointer, host
// or externally supplied callback may establish or alter a protected
// cell/lifetime. Explicitly typed unknown effects need a separate proof,
// not this certificate's affirmative result.
/// Establish noninterference only. Ordinary initialization still executes its
/// own flow, including failures and return/termination, independently.
fn initializer_calls_are_cell_neutral(
    project: &ScalarProject, calls: &ProjectCallSiteResults, ordinal:usize,
    topology:&ModuleInitializationTopology,
) -> Option<()> {
    if topology.call_targets.is_empty() { return Some(()); }
    let canonical:HashSet<_>=topology.calls.iter().copied().collect();
    if canonical.len()!=topology.calls.len() || canonical.len()!=topology.call_targets.len() { return None; }
    let mut pending=Vec::new();
    let scope=&project.modules.get(ordinal)?.source;
    for (&site,resolution) in &topology.call_targets {
        if !canonical.contains(&site) || topology.occurrences.get(site.0).is_none() { return None; }
        let ModuleInitializationCallTarget::Direct {
            declaration,concrete:ConcreteCallSelection::Declaration,
        }=resolution else { return None; };
        let target=*topology.structure.checker_direct_targets.get(&site)?;
        let owner=project.modules.get(target.0)?;
        let ScalarItem::Function(f)=owner.items.get(target.1)? else { return None; };
        let callee=calls.function_body(target.0,target.1,None)?;
        let signature=topology.checked_call_signatures.get(&site)?;
        if owner.source!=declaration.source || f.name_span!=declaration.range
            || owner.source.project!=scope.project || owner.source.package!=scope.package
            || !f.generic_parameters.is_empty() || !f.overload_arms.is_empty()
            || !signature.parameters.is_empty() || !callee.boundary.parameters.is_empty()
            || !matches!(signature.outputs.outputs.as_slice(),[result] if result.ty==ScalarType::Unit)
            || !callee.checker_returns_unit()
        { return None; }
        pending.push(target);
    }
    let mut checked=HashSet::new();
    while let Some(target)=pending.pop() {
        if !checked.insert(target) { continue; }
        let body=calls.function_body(target.0,target.1,None)?;
        let st=&body.structure;
        if !body.checker_returns_unit() || !body.boundary.parameters.is_empty()
            || !body.arms.is_empty() || !body.assignments.is_empty()
            || !body.callable_escapes.is_empty() || !body.allocation_length_calls.is_empty()
            || body.contextual_formal().is_some() || !st.module_storage_uses.is_empty()
            || !st.prepared_callable_value_uses.is_empty() || !st.checker_contextual_occurrences.is_empty()
            || !st.checker_directives.is_empty() || st.blocks.iter().any(|block|block.unsafe_context)
        { return None; }
        let mut associated=vec![false;body.sites.len()];
        for call in &body.call_occurrences {
            *associated.get_mut(call.site)?=true;
            let signature=body.checked_call_signatures.get(&call.ordinal)?;
            if !signature.parameters.is_empty() || !matches!(signature.outputs.outputs.as_slice(),[result] if result.ty==ScalarType::Unit) {
                return None;
            }
            pending.push(authenticate_prepared_direct_edge(project,calls,target.0,body,call.ordinal,signature)?);
        }
        if associated.into_iter().any(|seen|!seen) { return None; }
    }
    Some(())
}

fn closed_cell_effects(project:&ScalarProject,calls:&ProjectCallSiteResults)->bool {
    for (ordinal,module) in project.modules.iter().enumerate() {
        let Some(region)=calls.initialization_region(ordinal) else {return false;};
        let ModuleInitializationDetail::Occurrences(topology)=&region.detail else {return false;};
        if initializer_calls_are_cell_neutral(project,calls,ordinal,topology).is_none() || !topology.callable_escapes.is_empty()
            || !topology.identities.roots.is_empty()
            || topology.identities.destinations.values().any(|dst| matches!(dst,
                super::super::control::InitializationDestination::Existing(_)))
            || topology.structure.blocks.iter().any(|block|block.unsafe_context)
        {return false;}
        let mut neutral_executables=HashSet::new();
        if !topology.call_targets.is_empty() {
            let Some(root)=topology.structure.blocks.get(topology.structure.root.0) else { return false; };
            for item in &root.items {
                if let BlockItemKind::Evaluation { expression } = item.kind {
                    if topology.call_targets.contains_key(&expression) {
                        neutral_executables.insert(item.position);
                    }
                }
            }
        }
        if module.items.iter().enumerate().any(|(item,declaration)|
            matches!(declaration,ScalarItem::Executable(_))&&!neutral_executables.contains(&item))
        {return false;}
    }
    source_declarations_have_closed_effects(project,calls)
}

fn source_declarations_have_closed_effects(project:&ScalarProject,calls:&ProjectCallSiteResults)->bool {
    use super::super::CoreOperationId::*;
    for (ordinal,module) in project.modules.iter().enumerate() {
        for (item,declaration) in module.items.iter().enumerate() {
            match declaration {
                ScalarItem::Extern(_) => return false,
                ScalarItem::Function(_) => {
                    let Some(body)=calls.function_body(ordinal,item,None) else {return false;};
                    let mut pending=vec![body];
                    while let Some(body)=pending.pop(){
                        if !body.callable_escapes.is_empty() || !body.allocation_length_calls.is_empty()
                            || body.contextual_formal().is_some()
                            || !body.structure.checker_contextual_occurrences.is_empty()
                            || !body.structure.prepared_callable_value_uses.is_empty()
                            || body.structure.blocks.iter().any(|block|block.unsafe_context)
                        {return false;}
                        for call in &body.call_occurrences {
                            let Some(resolved)=body.resolved_call_site(call.ordinal) else {return false;};
                            match resolved.target {
                                ResolvedCallTarget::Core(IntExtend|IntTrunc|SintToFloat|UintToFloat
                                    |FloatExtend|FloatTrunc|FloatToSintTrunc|FloatToUintTrunc)=>{}
                                ResolvedCallTarget::ModuleCallable {concrete:ConcreteCallSelection::Declaration,..} => {
                                    let Some(signature)=body.checked_call_signatures.get(&call.ordinal) else {return false;};
                                    if authenticate_prepared_direct_edge(project,calls,ordinal,body,call.ordinal,signature).is_none(){
                                        return false;
                                    }
                                }
                                _=>return false,
                            }
                        }
                        pending.extend(body.arms.iter());
                    }
                }
                _=>{}
            }
        }
    }
    true
}

struct ColdCacheBasis {
    roots: HashSet<SourceSpan>,
    allowed_copy_sites: HashMap<(usize,OccurrenceOrdinal),ByteSpan>,
}

fn verify_cold_cell_relation(
    project:&ScalarProject,calls:&ProjectCallSiteResults,value:&Access,plan:&NormalCacheStoreRelation,ty:&ScalarType,observe_copies:bool,
)->Option<ColdCacheBasis> {
    let module=project.modules.get(value.owner.0)?;
    let region=calls.initialization_region(value.owner.0)?;
    let ModuleInitializationDetail::Occurrences(topology)=&region.detail else {return None;};
    let ordinals=project.modules.iter().enumerate().map(|(i,m)|(&m.source,i)).collect::<HashMap<_,_>>();
    let root=topology.structure.blocks.get(topology.structure.root.0)?;
    let positions=root.items.iter().map(|item|(item.position,item)).collect::<HashMap<_,_>>();
    if positions.len()!=root.items.len(){return None;}
    let mut known=HashMap::new();
    let mut copy_edges=HashMap::new();
    let mut work=0;
    for step in &region.steps {
        let Some(ScalarItem::Binding(source))=module.items.get(step.item) else {continue;};
        if !matches!(source.declared_type,ScalarType::Array {..}){continue;}
        let checked=positions.get(&step.item)?;
        let BlockItemKind::Binding(binding)=&checked.kind else {return None;};
        let BindingInitialization::Outputs(outputs)=&binding.initialization else {return None;};
        let [slot]=binding.receivers() else {return None;};
        if slot.span!=source.name_span || slot.ty!=source.declared_type
            || source.is_allocation || slot.contextual_storage.is_some() || !outputs.secondary.is_empty()
        {return None;}
        let mut preparation=PassiveLiteralPreparation{
            occurrences:&topology.occurrences,structure:&topology.structure,project,ordinals:&ordinals,
            copies:Some(PassiveCopySource::Current {topology,storage:&known,generation:0}),
            work:&mut work,maximum_depth:0,
        };
        let mut reads=Vec::new();
        let value=Rc::new(preparation.node_observing_current_copies(outputs.primary,&slot.ty,&source.value,0,
            observe_copies.then_some(&mut reads))?);
        if observe_copies && copy_edges.insert(slot.span,reads).is_some(){return None;}
        let depth=preparation.maximum_depth;
        if known.insert(slot.span,InitializerValue::PassiveAggregate {ty:&slot.ty,generation:0,depth,value}).is_some(){
            return None;
        }
    }
    let planned=&plan.readonly;
    if planned.function.formals.len()!=plan.argument_key_count
        || planned.reads.len().checked_add(plan.argument_key_count)?!=plan.dependency_keys.len()
    {return None;}
    let sources=plan.keys.iter().map(|key|(&key.storage,&key.ty)).chain([(&value.root,ty)])
        .map(|(root,ty)| (&root.source==&module.source).then(||Some((known.get(&root.range)?,ty)))?)
        .collect::<Option<Vec<_>>>()?;
    let dimensions=plan.indices.iter().rev().map(|(_,extent)|*extent).collect::<Vec<_>>();
    if dimensions.is_empty() || dimensions.contains(&0){return None;}
    let mut cursor=vec![0;dimensions.len()];
    let mut memo=HashMap::<Vec<BigInt>,ObservedExactValue>::new();
    loop {
        let actual=sources.iter().map(|(source,ty)|
            observed_passive_array_element(source,&cursor,ty,None).map(|(atom,_)|atom)
        ).collect::<Option<Vec<_>>>()?;
        let dependencies=plan.dependency_keys.iter().map(|index|match actual.get(*index)? {
            ObservedExactValue::Integer(_,value)=>Some(value.clone()),_=>None,
        }).collect::<Option<Vec<_>>>()?;
        let expected=memo.entry(dependencies);
        let answer=match expected {
            std::collections::hash_map::Entry::Occupied(owner)=>owner.into_mut(),
            std::collections::hash_map::Entry::Vacant(entry)=>{
                let locals=planned.function.formals.iter().zip(&plan.dependency_keys)
                    .map(|((id,_),key)|(id.clone(),actual[*key].clone())).collect();
                let captured=&plan.dependency_keys[plan.argument_key_count..];
                let (returned,_)=ordered_float_prefix::evaluate_observed_prefix(
                    &planned.certificate,Some(&planned.function),locals,|source,index,field|{
                        if index.is_some() || field.is_some(){return None;}
                        let at=planned.reads.iter().position(|(known,_)|known==source)?;
                        Some(actual[*captured.get(at)?].clone())
                    },false,&mut work,|f,at|{
                        let body=calls.function_body(f.0,f.1,None)?;
                        Some(SourceSpan::new(project.modules.get(f.0)?.source.clone(),body.occurrences.get(at.0)?.span))
                    })?;
                let mut returned=returned.into_iter();
                let expected=returned.next()?;
                if returned.next().is_some(){return None;}
                entry.insert(expected)
            }
        };
        if Some(&*answer)!=actual.last(){return None;}
        let mut advance=false;
        for (index,extent) in cursor.iter_mut().zip(&dimensions).rev(){
            if *index+1<*extent{*index+=1;advance=true;break;}
            *index=0;
        }
        if !advance{break;}
    }
    let mut copy_roots=HashSet::new();
    let mut allowed_copy_sites=HashMap::new();
    if observe_copies {
        let mut pending=plan.keys.iter().map(|key|key.storage.range).chain([value.root.range]).collect::<Vec<_>>();
        let mut seen=HashSet::new();
        while let Some(root)=pending.pop() {
            if !seen.insert(root) {continue;}
            copy_roots.insert(SourceSpan::new(module.source.clone(),root));
            for &(at,dependency) in copy_edges.get(&root)? {
                if allowed_copy_sites.insert((value.owner.0,at),dependency).is_some() {return None;}
                pending.push(dependency);
            }
        }
    }
    Some(ColdCacheBasis { roots:copy_roots, allowed_copy_sites })
}

pub(super) struct SourceCellIncrement {
    pub(super) amount:BigInt,
    pub(super) snapshot:Option<ReferenceBindingId>,
    pub(super) value_read:OccurrenceOrdinal,
}

/// Return the actual by-value snapshot source, without manufacturing a
/// cell from an unverified lexical alias. Its observation is still at the
/// initializer, not at the later read of the local.
fn immutable_integer_local_source(
    body:&FunctionCallSites,read:OccurrenceOrdinal,ty:&ScalarType,
)->Option<(ReferenceBindingId,OccurrenceOrdinal)> {
    let st=&body.structure;
    let PlainNameIdentity::Lexical(id)=body.prepared_plain_name(read)? else {return None;};
    if st.checked_types.expressions.get(&read)!=Some(ty){return None;}
    for at in (0..body.occurrences.len()).map(OccurrenceOrdinal) {
        if matches!(body.prepared_direct_destination(at),Some(DirectDestinationIdentity::Existing(other)) if other==id)
            || matches!(body.prepared_named_place_root(at),Some(NamedPlaceRootIdentity::Lexical(other)) if other==id)
        {return None;}
    }
    let mut producers=st.projected_integer_locals.iter().filter(|(_,known)|*known==id);
    let (&(block,item),_)=producers.next()?;
    if producers.next().is_some(){return None;}
    let region=st.blocks.get(block.0)?;
    let binding=region.items.iter().find(|info|info.position==item)?;
    let BlockItemKind::Binding(info)=&binding.kind else {return None;};
    let BindingInitialization::Outputs(outputs)=&info.initialization else {return None;};
    if outputs.primary.0>=read.0 || !outputs.secondary.is_empty()
        || st.checked_types.expressions.get(&outputs.primary)!=Some(ty)
        || st.edges.get(&(OccurrenceParent::Block(block),OccurrenceEdge::BindingRoot{item,output:0}))
            !=Some(&OccurrenceNode::Expression(outputs.primary))
    {return None;}
    Some((id.clone(),outputs.primary))
}

/// Authenticate this source store as a displacement of the same typed
/// cell. This is per-write evaluation evidence, not a global state fact.
pub(super) fn checked_cell_increment(
    body:&FunctionCallSites,store:&Access,
)->Option<SourceCellIncrement> {
    let (_,_,rhs)=single_cell_store_value(body,store)?;
    let st=&body.structure;
    let ty=st.checked_types.expressions.get(&rhs)?;
    let (first,operation,last)=st.prepared_range_binary.get(&rhs)?;
    if *operation!=BinaryOperator::Add{return None;}
    let (prior,amount)=if let Some(amount)=st.prepared_range_literals.get(last) {
        (*first,amount.clone())
    } else {(*last,st.prepared_range_literals.get(first)?.clone())};
    if !integer_literal_fits_type(&amount,ty){return None;}
    let (snapshot,source)=if let Some((binding,known))=immutable_integer_local_source(body,prior,ty) {
        (Some(binding),known)
    } else {(None,prior)};
    let OccurrenceNode::Place(place)=*st.edges.get(&(
        OccurrenceParent::Expression(source),OccurrenceEdge::ExpressionPlace))? else {return None;};
    let read=typed_provider_place(body,place,ty)?;
    if read.declaration!=&store.root
        || immutable_selector_formals(body,&read.selectors)?!=immutable_selector_formals(body,&store.indices)?
    {return None;}
    Some(SourceCellIncrement {amount,snapshot,value_read:source})
}

/// An original snapshot < constant must be one required premise of
/// the dominating branch. A disjunction, else decision or later check
/// cannot supply evidence merely because it contains the comparison.
pub(super) fn checked_strict_upper_on_store_path(
    body:&FunctionCallSites,store:&Access,snapshot:&ReferenceBindingId
)->Option<BigInt> {
    let AccessKind::Write{block,..}=store.kind else {return None;};
    let st=&body.structure;
    let parents=super::range_envelopes::occurrence_parents(body)?;
    let mut here=OccurrenceParent::Block(block);
    let mut bound:Option<BigInt>=None;
    while let Some(&(parent,edge))=parents.get(&here) {
        if let (OccurrenceParent::Expression(at),OccurrenceEdge::ThenBranch)=(parent,edge) {
            let region=body.conditionals.get(&at)?;
            let (ConditionalRegion::Unit{condition,..}|ConditionalRegion::Value{condition,..})=region;
            let mut pending=vec![*condition];
            while let Some(candidate)=pending.pop(){
                if let Some(cut)=body.short_circuits.get(&candidate) {
                    if cut.evaluate_right_when && !cut.bypass && cut.join==candidate{
                        pending.extend([cut.right,cut.left]);
                    }
                    continue;
                }
                let Some((left,operator,right))=st.prepared_range_binary.get(&candidate) else {continue;};
                let (stored,limit)=match operator {
                    BinaryOperator::Less=>(*left,*right),
                    BinaryOperator::Greater=>(*right,*left),
                    _=>continue,
                };
                if matches!(body.prepared_plain_name(stored),Some(PlainNameIdentity::Lexical(id)) if id==snapshot) {
                    let limit=st.prepared_range_literals.get(&limit)?.clone();
                    bound=Some(bound.map_or_else(||limit.clone(),|prior|prior.min(limit.clone())));
                }
            }
        }
        here=parent;
    }
    bound
}

/// Recover the actual requirement directly following the pair, not a
/// reconstructed predicate implied by its diagnostic text.
pub(super) fn exact_paired_integer_demand(
    body:&FunctionCallSites,first:&Access,second:&Access,
)->Option<(ByteSpan,BigInt)> {
    let (block,prior,_)=single_cell_store_value(body,first)?;
    let (last_block,last,_)=single_cell_store_value(body,second)?;
    if last_block!=block || prior.checked_add(1)?!=last || first.root==second.root{return None;}
    let st=&body.structure;
    let ordered=st.blocks.get(block.0)?;
    let directive_item=ordered.items.iter().find(|it|Some(it.position)==last.checked_add(1))?;
    let BlockItemKind::Evaluation{expression:at}=directive_item.kind else {return None;};
    let directive=st.checker_directives.get(&at)?;
    if directive.operation!=CheckerOperation::Require{return None;}
    let OccurrenceNode::Expression(condition)=*st.edges.get(&(
        OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0)))? else {return None;};
    if body.occurrences.get(condition.0)?.span!=directive.condition
        || st.checked_types.expressions.get(&condition)!=Some(&ScalarType::Bool){return None;}
    let ty=st.checked_types.places.get(&first.place)?;
    if !is_integer_type(ty) || st.checked_types.places.get(&second.place)!=Some(ty){return None;}
    let tuple_index=immutable_selector_formals(body,&first.indices)?;
    if tuple_index!=immutable_selector_formals(body,&second.indices)?{return None;}
    let cell=|expression| {
        if st.checked_types.expressions.get(&expression)!=Some(ty){return None;}
        let OccurrenceNode::Place(place)=*st.edges.get(&(
            OccurrenceParent::Expression(expression),OccurrenceEdge::ExpressionPlace))? else {return None;};
        let selected=typed_provider_place(body,place,ty)?;
        if immutable_selector_formals(body,&selected.selectors)?!=tuple_index{return None;}
        if selected.declaration==&first.root{Some(0)}
        else if selected.declaration==&second.root{Some(1)} else {None}
    };
    let mut pending=vec![condition];
    let mut positive=false;
    let mut ordered=false;
    let mut upper=None;
    while let Some(part)=pending.pop(){
        if let Some(cut)=body.short_circuits.get(&part){
            if !cut.evaluate_right_when || cut.bypass || cut.join!=part{return None;}
            pending.extend([cut.right,cut.left]);
            continue;
        }
        let (left,operator,right)=st.prepared_range_binary.get(&part)?;
        let (op,left,right)=match operator {
            BinaryOperator::Greater=>(&BinaryOperator::Less,*right,*left),
            BinaryOperator::GreaterEqual=>(&BinaryOperator::LessEqual,*right,*left),
            op=>(op,*left,*right),
        };
        match (op,cell(left),cell(right)){
            (BinaryOperator::Less,None,Some(0)) if !positive
                && st.prepared_range_literals.get(&left).is_some_and(|n|n==&BigInt::from(0))
                 => {positive=true;}
            (BinaryOperator::LessEqual,Some(0),Some(1)) if !ordered=> {ordered=true;}
            (BinaryOperator::LessEqual,Some(1),None) if upper.is_none()
                => {upper=Some(st.prepared_range_literals.get(&right)?.clone());}
            _=>return None,
        }
    }
    (positive && ordered).then_some((body.occurrences.get(at.0)?.span,upper?))
}

/// Derives only the generation-zero value produced by the actual declaration.
/// A post-declaration writer or hostile external call is a distinct premise.
pub(super) fn exact_scalar_array_cold_seed(
    project:&ScalarProject,calls:&ProjectCallSiteResults,storage:&SourceSpan,module_index:usize,
)->Option<Vec<BigInt>> {
    let module=project.modules.get(module_index)?;
    if module.source!=storage.source{return None;}
    let (item,source)=module.items.iter().enumerate().find_map(|(item,decl)|match decl {
        ScalarItem::Binding(binding) if binding.name_span==storage.range=>Some((item,binding)),
        _=>None,
    })?;
    let region=calls.initialization_region(module_index)?;
    let mut declarations=region.steps.iter().filter(|step|step.item==item);
    declarations.next()?;
    if declarations.next().is_some(){return None;}
    let ModuleInitializationDetail::Occurrences(topology)=&region.detail else {return None;};
    let root=topology.structure.blocks.get(topology.structure.root.0)?;
    let checked=root.items.iter().find(|candidate|candidate.position==item)?;
    let BlockItemKind::Binding(binding)=&checked.kind else {return None;};
    let BindingInitialization::Outputs(outputs)=&binding.initialization else {return None;};
    let [slot]=binding.receivers() else {return None;};
    if slot.span!=source.name_span || slot.ty!=source.declared_type
        || source.is_allocation || slot.contextual_storage.is_some() || !outputs.secondary.is_empty()
    {return None;}
    let ScalarType::Array{element,length,..}= &slot.ty else {return None;};
    if !is_integer_type(element){return None;}
    let ordinals=project.modules.iter().enumerate().map(|(i,m)|(&m.source,i)).collect();
    let mut work=0;
    let mut preparation=PassiveLiteralPreparation{
        occurrences:&topology.occurrences,structure:&topology.structure,project,ordinals:&ordinals,
        copies:None,work:&mut work,maximum_depth:0,
    };
    let value=Rc::new(preparation.node(outputs.primary,&slot.ty,&source.value,0)?);
    let source=InitializerValue::PassiveAggregate {
        ty:&slot.ty,generation:0,depth:preparation.maximum_depth,value,
    };
    (0..*length).map(|index| {
        let (ObservedExactValue::Integer(actual,value),_)=observed_passive_array_element(&source,&[index],element,None)?
            else {return None;};
        (actual==**element).then_some(value)
    }).collect()
}

/// Strong bounded source-prefix evidence, deliberately not an assertion
/// about foreign mutation or lifecycle. Borrow/escape-free known source
/// declarations reached by this interval have no effect on the selected
/// lane storage. This is not a foreign storage effect certificate.
pub(super) fn owner_step_prefix_disjoint(
    project:&ScalarProject,calls:&ProjectCallSiteResults,store:&Access,read:OccurrenceOrdinal,
    protected:&[&Access],
)->Option<Vec<PreparedCallable>> {
    use super::super::CoreOperationId::*;
    let (_,_,rhs)=single_cell_store_value(calls.function_body(store.owner.0,store.owner.1,None)?,store)?;
    let body=calls.function_body(store.owner.0,store.owner.1,None)?;
    let parents=super::range_envelopes::occurrence_parents(body)?;
    let first=ordered_statement_path(&parents,OccurrenceParent::Expression(read))?;
    let latest=ordered_statement_path(&parents,OccurrenceParent::Expression(rhs))?;
    if !known_statement_precedes(&first,&latest) || !body.arms.is_empty() || body.contextual_formal().is_some()
        || !body.callable_escapes.is_empty() || body.structure.blocks.iter().any(|block|block.unsafe_context) {return None;}
    let mut stack=vec![(store.owner,true)];
    let mut seen=HashSet::from([store.owner]);
    let mut result=Vec::new();
    while let Some(((module,item),restrict_to_prefix))=stack.pop(){
        let body=calls.function_body(module,item,None)?;
        if body.contextual_formal().is_some() || !body.arms.is_empty() || !body.callable_escapes.is_empty()
            || body.structure.blocks.iter().any(|block|block.unsafe_context)
        {return None;}
        for other in protected.iter().filter(|other|other.owner==(module,item)
            && !matches!(other.kind,AccessKind::Read)) {
            if restrict_to_prefix {
                let path=ordered_statement_path(&parents,OccurrenceParent::Place(other.place))?;
                if known_statement_precedes(&path,&first)||known_statement_precedes(&latest,&path){continue;}
            }
            // The adjacent score store is immediately before this exact
            // next-gate store. It affects the other component, not the
            // saved cell. Unknown/whole/escape forms are never exempt.
            if (module,item)==store.owner && other.root!=store.root && matches!(other.kind,AccessKind::Write{..}){
                continue;
            }
            if other.place==store.place && (module,item)==store.owner && matches!(other.kind,AccessKind::Write{..}){
                continue;
            }
            return None;
        }
        for call in &body.call_occurrences {
            if restrict_to_prefix {
                let path=ordered_statement_path(&parents,OccurrenceParent::Expression(call.ordinal))?;
                if known_statement_precedes(&path,&first)||known_statement_precedes(&latest,&path){continue;}
            }
            let resolved=body.resolved_call_site(call.ordinal)?;
            match resolved.target {
                ResolvedCallTarget::Core(IntExtend|IntTrunc|SintToFloat|UintToFloat
                    |FloatExtend|FloatTrunc|FloatToSintTrunc|FloatToUintTrunc)=>{}
                ResolvedCallTarget::ModuleCallable{concrete:ConcreteCallSelection::Declaration,..}=>{
                    let signature=body.checked_call_signatures.get(&call.ordinal)?;
                    let target=authenticate_prepared_direct_edge(project,calls,module,body,call.ordinal,signature)?;
                    if target==store.owner{return None;}
                    if seen.insert(target){result.push(target);stack.push((target,false));}
                }
                _=>return None,
            }
        }
    }
    Some(result)
}

fn ordered_statement_path(
    parents:&HashMap<OccurrenceParent,(OccurrenceParent,OccurrenceEdge)>,
    mut cursor:OccurrenceParent,
)->Option<Vec<(BlockOrdinal,usize)>> {
    let mut path=Vec::new();
    while let Some(&(parent,edge))=parents.get(&cursor){
        if let OccurrenceParent::Block(block)=parent {
            let item=match edge {
                OccurrenceEdge::BindingRoot{item,..}|OccurrenceEdge::BindingAllocationLength{item,..}
                |OccurrenceEdge::QueryAllocationPlaceholder{item,..}|OccurrenceEdge::ExpressionItem{item}
                |OccurrenceEdge::FinalOutput{item,..}|OccurrenceEdge::AssignmentRhs{item,..}
                |OccurrenceEdge::AssignmentDestination{item,..}=>item,
                _=>return None,
            };
            path.push((block,item));
        }
        cursor=parent;
    }
    path.reverse();
    matches!(cursor,OccurrenceParent::Block(_)).then_some(path)
}

fn known_statement_precedes(left:&[(BlockOrdinal,usize)],right:&[(BlockOrdinal,usize)])->bool {
    for (&(a,i),&(b,j)) in left.iter().zip(right){
        // Different branch blocks are incomparable. Preserve all their
        // effects conservatively rather than treating their lexical order
        // as a permitted execution order.
        if a!=b{return false;}
        if i!=j{return i<j;}
    }
    false
}

/// Close the algebra for every modeled prior nonnegative ordered lane,
/// not by enumerating the cap. "No admissible predecessor" is returned
/// separately and must not witness a reachable demand.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub(super) enum ProvedAffineStep {
    Infeasible,
    Preserves { positive_first:bool },
}

pub(super) fn prove_guarded_affine_pair_step(
    ty:&ScalarType,cap:&BigInt,strict_old_second:&BigInt,first_delta:&BigInt,second_delta:&BigInt,
)->Option<ProvedAffineStep>{
    use num_bigint::Sign;
    let zero=BigInt::from(0);
    if cap.sign()==Sign::Minus || !integer_literal_fits_type(cap,ty)
        || !integer_literal_fits_type(first_delta,ty) || !integer_literal_fits_type(second_delta,ty)
    {return None;}
    let highest=cap.clone().min(strict_old_second - BigInt::from(1));
    if highest<zero{return Some(ProvedAffineStep::Infeasible);}
    if first_delta<&zero || second_delta<first_delta || &(highest+second_delta)>cap{return None;}
    // 0 <= a <= b <= highest and 0 <= delta_a <= delta_b imply
    // 0 <= a+delta_a <= b+delta_b <= cap. All results fit their checked leaf type.
    Some(ProvedAffineStep::Preserves {positive_first:first_delta>&zero})
}

/// The checked authored startup has no write/alias to either selected
/// table beyond its declarations, and every invoked source routine is
/// in a proved disjoint closed effect closure. This doesn't infer that
/// a raw external host invokes startup or respects its memory.
pub(super) fn source_startup_preserves_selected_cells(
    project:&ScalarProject,calls:&ProjectCallSiteResults,selected:&HashSet<SourceSpan>,uses:&[Access],
)->Option<Vec<PreparedCallable>>{
    source_startup_preserves_selected_cells_with_copies(project,calls,selected,uses,&HashMap::new())
}

fn source_startup_preserves_selected_cells_with_copies(
    project:&ScalarProject,calls:&ProjectCallSiteResults,selected:&HashSet<SourceSpan>,uses:&[Access],
    allowed_copies:&HashMap<(usize,OccurrenceOrdinal),ByteSpan>,
)->Option<Vec<PreparedCallable>>{
    use super::super::control::{InitializationDestination,InitializationMember,InitializationName,InitializationStorage};
    use super::super::CoreOperationId::*;
    let ordinals=project.modules.iter().enumerate().map(|(i,m)|(&m.source,i)).collect::<HashMap<_,_>>();
    let protected_writers:HashSet<_>=uses.iter().filter_map(|access|
        (!matches!(access.kind,AccessKind::Read)).then_some(access.owner)).collect();
    let mut pending=Vec::new();
    for source in &project.initialization_order {
        let module=*ordinals.get(source)?;
        let prepared_module=project.modules.get(module)?;
        let region=calls.initialization_region(module)?;
        if &region.source!=source {return None;}
        let ModuleInitializationDetail::Occurrences(topology)=&region.detail else {return None;};
        let local=|span|selected.contains(&SourceSpan::new(source.clone(),span));
        if !topology.callable_escapes.is_empty() || !topology.assignments.is_empty()
            || topology.structure.blocks.iter().any(|block|block.unsafe_context)
            || topology.identities.names.iter().any(|(at,value)|
                matches!(value,InitializationName::Storage(InitializationStorage::Module(span))
                    if local(*span) && allowed_copies.get(&(module,*at))!=Some(span)))
            || topology.identities.roots.values().any(|root|match root{
                InitializationStorage::Module(span)=>local(*span),_=>false,
            })
            || topology.identities.destinations.values().any(|dst|match dst {
                InitializationDestination::Existing(InitializationStorage::Module(span))=>local(*span),_=>false,
            }) || topology.identities.members.values().any(|member|match member {
                InitializationMember::Module{declaration,..}=>selected.contains(declaration),
                InitializationMember::Field{through_raw_pointer:true,..}=>true,
                _=>false,
            })
        {return None;}
        let canonical:HashSet<_>=topology.calls.iter().copied().collect();
        if canonical.len()!=topology.calls.len() || canonical.len()!=topology.call_targets.len() {return None;}
        let root=topology.structure.blocks.get(topology.structure.root.0)?;
        let executable_calls:HashSet<_>=root.items.iter().filter_map(|item|match item.kind{
            BlockItemKind::Evaluation{expression} if canonical.contains(&expression)=>Some(item.position),
            _=>None,
        }).collect();
        if prepared_module.items.iter().enumerate().any(|(item,decl)|
            matches!(decl,ScalarItem::Executable(_))&&!executable_calls.contains(&item)) {return None;}
        for at in &topology.calls {
            topology.occurrences.get(at.0)?;
            let target=topology.call_targets.get(at)?;
            match target {
                ModuleInitializationCallTarget::Core(IntExtend|IntTrunc|SintToFloat|UintToFloat
                    |FloatExtend|FloatTrunc|FloatToSintTrunc|FloatToUintTrunc)=>{}
                ModuleInitializationCallTarget::Direct{declaration,concrete:ConcreteCallSelection::Declaration}=>{
                    let &(m,i)=topology.structure.checker_direct_targets.get(at)?;
                    if *ordinals.get(&declaration.source)?!=m
                        || declaration.source.package!=source.package || declaration.source.project!=source.project
                        || !project.modules.get(m)?.items.get(i).is_some_and(|f|
                            matches!(f,ScalarItem::Function(f) if f.name_span==declaration.range
                                && f.generic_parameters.is_empty() && f.overload_arms.is_empty())) {return None;}
                    let actual=calls.function_body(m,i,None)?;
                    let signature=topology.checked_call_signatures.get(at)?;
                    if actual.boundary.parameters.iter().map(|f|&f.ty).ne(signature.parameters.iter())
                        || actual.boundary.results.iter().map(|slot|&slot.ty).ne(signature.outputs.outputs.iter().map(|slot|&slot.ty)) {return None;}
                    pending.push((m,i));
                }
                _=>return None,
            }
        }
    }
    let mut seen=HashSet::new();
    let mut accepted=Vec::new();
    while let Some((module,item))=pending.pop(){
        if !seen.insert((module,item)){continue;}
        let body=calls.function_body(module,item,None)?;
        let st=&body.structure;
        if body.contextual_formal().is_some() || !body.arms.is_empty()
            || !body.callable_escapes.is_empty() || !body.allocation_length_calls.is_empty()
            || !st.checker_contextual_occurrences.is_empty() || !st.prepared_callable_value_uses.is_empty()
            || st.blocks.iter().any(|block|block.unsafe_context) || protected_writers.contains(&(module,item))
        {return None;}
        let mut associated=vec![false;body.sites.len()];
        for call in &body.call_occurrences {
            *associated.get_mut(call.site)?=true;
            match body.resolved_call_site(call.ordinal)?.target {
                ResolvedCallTarget::Core(IntExtend|IntTrunc|SintToFloat|UintToFloat
                    |FloatExtend|FloatTrunc|FloatToSintTrunc|FloatToUintTrunc)=>{}
                ResolvedCallTarget::ModuleCallable{concrete:ConcreteCallSelection::Declaration,..}=>{
                    let signature=body.checked_call_signatures.get(&call.ordinal)?;
                    pending.push(authenticate_prepared_direct_edge(project,calls,module,body,call.ordinal,signature)?);
                }
                _=>return None,
            }
        }
        if associated.into_iter().any(|seen|!seen) {return None;}
        accepted.push((module,item));
    }
    Some(accepted)
}

/// A proof certificate for two indexed integer cells, a closed authored
/// startup and *every* possibly independent typed writer of either cell.
/// Not applicable to raw external storage or opaque artifacts.
pub(super) fn prove_closed_affine_cell_pair(
    owner:&PreparedCheckerProject,target:PreparedCallable,body:&FunctionCallSites,
    envelopes:&mut super::range_envelopes::PreparedEnvelopes<'_>,
)->Option<Vec<ByteSpan>> {
    let (project,calls)=owner.parts();
    if owner.has_outside_dispatch() || !body.arms.is_empty() || body.contextual_formal().is_some(){return None;}
    let st=&body.structure;
    let mut directives=st.checker_directives.iter();
    let (&demand,declared)=directives.next()?;
    if directives.next().is_some() || declared.operation!=CheckerOperation::Require{return None;}
    let parents=super::range_envelopes::occurrence_parents(body)?;
    let &(OccurrenceParent::Block(block),OccurrenceEdge::ExpressionItem{item:directive_index})=
        parents.get(&OccurrenceParent::Expression(demand))? else {return None;};
    let selected_store=|item| {
        let at=body.assignments.get(&(block,item))?;
        let [destination]=at.destinations().as_slice() else {return None;};
        let ty=st.checked_types.places.get(&destination.destination)?;
        if !is_integer_type(ty){return None;}
        let place=typed_provider_place(body,destination.destination,ty)?;
        Some((destination.destination,place.declaration.clone(),ty))
    };
    let first=selected_store(directive_index.checked_sub(2)?)?;
    let second=selected_store(directive_index.checked_sub(1)?)?;
    if first.1==second.1 || first.2!=second.2{return None;}
    let ty=first.2;
    let selected=HashSet::from([first.1.clone(),second.1.clone()]);
    let uses=authored_function_uses(project,calls,&selected)?;
    if !closed_cell_effects(project,calls) {
        if !source_declarations_have_closed_effects(project,calls) {return None;}
        // Cold literals below cannot depend on copied initializer state.
        // The cache proof has a different initialization dependency model.
        source_startup_preserves_selected_cells(project,calls,&selected,&uses)?;
    }
    if uses.iter().any(|access|!access.arms.is_empty() || matches!(access.kind,AccessKind::Opaque)){
        return None;
    }
    let first_write=uses.iter().find(|access|access.owner==target&&access.place==first.0
        &&access.root==first.1&&matches!(access.kind,AccessKind::Write{..}))?;
    let second_write=uses.iter().find(|access|access.owner==target&&access.place==second.0
        &&access.root==second.1&&matches!(access.kind,AccessKind::Write{..}))?;
    let (requirement,cap)=exact_paired_integer_demand(body,first_write,second_write)?;
    let relevant=immutable_selector_formals(body,&first_write.indices)?;
    let [(_,extent)]=relevant.as_slice() else {return None;};
    if *extent==0{return None;}
    let cold=|source:&SourceSpan| {
        let module=project.modules.iter().position(|module|module.source==source.source)?;
        exact_scalar_array_cold_seed(project,calls,source,module)
    };
    let base_a=cold(&first.1)?;
    let base_b=cold(&second.1)?;
    let zero=BigInt::from(0);
    if u64::try_from(base_a.len()).ok()?!=*extent || base_a.len()!=base_b.len()
        || base_a.iter().zip(&base_b).any(|(a,b)|a<&zero||a>b||b>&cap)
    {return None;}
    let all=&uses.iter().collect::<Vec<_>>();
    let mut writes=HashMap::<PreparedCallable,Vec<&Access>>::new();
    for access in &uses {
        if matches!(access.kind,AccessKind::Write{..}) {
            writes.entry(access.owner).or_default().push(access);
        }
    }
    let mut confirmed=false;
    let upper=BigInt::from(*extent);
    for (callable,mut stores) in writes {
        // The certificate covers an adjacent pair or one upper-cell
        // write per frame. Reject any other shape before preparing
        // roots/guards; the ordinary checker still owns the general case.
        if !matches!(stores.len(),1|2){return None;}
        let frame=calls.function_body(callable.0,callable.1,None)?;
        stores.sort_by_key(|access|match access.kind {
            AccessKind::Write{block,item,..}=>(block.0,item),_=>unreachable!(),
        });
        let (sites,keys):(Vec<_>,Vec<_>)=stores.iter().map(|access| {
            let selector=immutable_selector_formals(frame,&access.indices)?;
            let [(axis,dimension)]=selector.as_slice() else {return None;};
            if dimension!=extent||frame.structure.checked_types.places.get(&access.place)!=Some(ty){return None;}
            let (_,_,rhs)=single_cell_store_value(frame,access)?;
            Some(((rhs,*axis),selector))
        }).collect::<Option<Vec<_>>>()?.into_iter().unzip();
        let owned_parents;
        let frame_parents=if callable==target{&parents}
            else {owned_parents=super::range_envelopes::occurrence_parents(frame)?;&owned_parents};
        // Even an otherwise-unused writer owns its arbitrary typed
        // arguments; prove the guard for every eligible source context.
        let bounds=envelopes.integer_axes_at_expressions(callable,&sites,frame_parents)?;
        if bounds.into_iter().any(|bound|bound.is_none_or(|bound|bound.low<zero||bound.high>=upper)){
            return None;
        }
        let next_cell=|a:&Access,b:&Access| {
            let (a_block,a_item,_)=single_cell_store_value(frame,a)?;
            let (b_block,b_item,_)=single_cell_store_value(frame,b)?;
            (a_block==b_block && a_item.checked_add(1)?==b_item
                && keys.first()?==keys.get(1)?).then_some(())
        };
        let literal=|access:&Access|frame.structure.prepared_range_literals.get(&single_cell_store_value(frame,access)?.2);
        let upper_delta=|access:&Access|{
            let step=checked_cell_increment(frame,access)?;
            let snapshot=step.snapshot.as_ref()?;
            let guard=checked_strict_upper_on_store_path(frame,access,snapshot)?;
            owner_step_prefix_disjoint(project,calls,access,step.value_read,all)?;
            Some((step.amount,guard))
        };
        match stores.as_slice(){
            [a,b] if a.root==first.1&&b.root==second.1=>{
                next_cell(a,b)?;
                if callable==target {
                    if a.place!=first.0 || b.place!=second.0 || confirmed{return None;}
                    let first_delta=checked_cell_increment(frame,a)?;
                    if first_delta.snapshot.is_some(){return None;}
                    let (delta,guard)=upper_delta(b)?;
                    if prove_guarded_affine_pair_step(ty,&cap,&guard,&first_delta.amount,&delta)?
                        !=(ProvedAffineStep::Preserves{positive_first:true})
                    {return None;}
                    confirmed=true;
                } else {
                    let (a,b)=(literal(a)?,literal(b)?);
                    if a<&zero || a>b || b>&cap{return None;}
                }
            }
            [b] if b.root==second.1=>{
                let (delta,guard)=upper_delta(b)?;
                if !matches!(prove_guarded_affine_pair_step(ty,&cap,&guard,&zero,&delta)?,
                    ProvedAffineStep::Preserves{..}){return None;}
            }
            _=>return None,
        }
    }
    confirmed.then_some(vec![requirement])
}
