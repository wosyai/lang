use super::*;
use crate::scalar::reference::{CheckerDirectiveCallOperand,OccurrenceEdge,OccurrenceNode,OccurrenceParent,PlainNameIdentity};

#[derive(Clone, Debug, PartialEq, Eq)]
enum InputSource {
    Formal(ReferenceBindingId),
    Literal(BigInt),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct IntegerInput {
    ty:ScalarType,
    source:InputSource,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ReturningCall {
    target:PreparedCallable,
    ty:ScalarType,
    args:Vec<IntegerInput>,
}

/// Authenticates a repeated result only across the immutable typed source
/// prefix. Initially require a closed dependency set: a function merely
/// handling no writes itself does not exclude scheduler/host changes to its
/// captured state. Dependencies require a separate exact live-row authority.
/// Completion of the first call is witnessed by its original binding;
/// symbolic arguments need not be evaluated to show two calls coincide.
pub(super) fn requirements_from_completed_readonly_calls(
    p:&ScalarProject,calls:&ProjectCallSiteResults,target:PreparedCallable,body:&FunctionCallSites,
)->Option<Vec<ByteSpan>> {
    if !body.checker_returns_unit() || body.contextual_formal().is_some() || !body.assignments.is_empty()
        || !body.arms.is_empty() || !body.callable_escapes.is_empty()
        || body.structure.checker_directives.is_empty()
        || body.structure.blocks.iter().any(|block|block.unsafe_context)
    {return None;}
    let st=&body.structure;
    let root=&st.blocks.get(st.root.0)?;
    let module=p.modules.get(target.0)?;
    let ScalarItem::Function(owner)=module.items.get(target.1)? else {return None;};
    let formals=body.boundary.checker_parameter_bindings.as_deref()?;
    if formals.len()!=body.boundary.parameters.len(){return None;}
    let binding_id=|declaration_span| ReferenceBindingId {source:module.source.clone(),
        function_span:owner.span, declaration_span, block_span:root.span,
        kind:super::super::ReferenceBindingKind::Declared};
    let mut readonly=HashMap::new();
    let mut call_at=|site| -> Option<ReturningCall> {
        let ty=st.checked_types.expressions.get(&site)?;
        if !is_integer_type(ty) {return None;}
        let sig=body.checked_call_signatures.get(&site)?;
        if !matches!(sig.outputs.outputs.as_slice(),[slot] if &slot.ty==ty) {return None;}
        let callee=authenticate_prepared_direct_edge(p,calls,target.0,body,site,sig)?;
        if callee.0!=target.0 {return None;}
        let proven=*readonly.entry(callee).or_insert_with(||
            ordered_float_prefix::plan_readonly_value_call(p,calls,callee)
                .is_some_and(|plan|{
                    use ordered_float_prefix::Effect;
                    plan.reads.is_empty() && plan.certificate.effects.iter().all(|record| {
                        let at=match &record.operation {
                            Effect::Sequence{at,..}|Effect::LocalRead{at,..}|Effect::Branch{at,..}
                            |Effect::ShortCircuit{at,..}|Effect::Call{at,..}=>*at,
                            Effect::Read{..}|Effect::Field{..}=>return false,
                        };
                        calls.function_body(record.owner.0,record.owner.1,None)
                            .and_then(|callee|callee.structure.checked_types.expressions.get(&at))
                            .is_some_and(|ty|is_integer_type(ty)||*ty==ScalarType::Bool)
                    })
                }));
        if !proven {return None;}
        let args=sig.parameters.iter().enumerate().map(|(index,ty)|{
            if !is_integer_type(ty) {return None;}
            let OccurrenceNode::Expression(arg)=st.edges.get(&(
                OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(index)))?
                else {return None;};
            if st.checked_types.expressions.get(arg)!=Some(ty) {return None;}
            let source=if let Some(value)=st.prepared_range_literals.get(arg).filter(|v|
                integer_literal_fits_type(v,ty)) { InputSource::Literal(value.clone()) }
                else {
                    let PlainNameIdentity::Lexical(slot)=body.prepared_plain_name(*arg)? else {return None;};
                    if !formals.contains(slot){return None;}
                    InputSource::Formal(slot.clone())
                };
            Some(IntegerInput {ty:ty.clone(),source})
        }).collect::<Option<Vec<_>>>()?;
        Some(ReturningCall{target:callee,ty:ty.clone(),args})
    };
    let mut completed=HashMap::<ReferenceBindingId,ReturningCall>::new();
    let mut proven=Vec::new();
    for item in &root.items {
        match &item.kind {
            BlockItemKind::Binding(binding)=>{
                let ([receiver],BindingInitialization::Outputs(outputs))=
                    (binding.receivers(),&binding.initialization) else {return None;};
                if !outputs.secondary.is_empty() || receiver.contextual_storage.is_some() || receiver.position!=0
                    || st.edges.get(&(OccurrenceParent::Block(st.root),OccurrenceEdge::BindingRoot {
                        item:item.position,output:0}))!=Some(&OccurrenceNode::Expression(outputs.primary))
                {return None;}
                let actual=call_at(outputs.primary)?;
                if actual.ty!=receiver.ty || completed.insert(binding_id(receiver.span),actual).is_some() {
                    return None;
                }
            }
            BlockItemKind::Evaluation{expression}=>{
                let directive=st.checker_directives.get(expression)?;
                if directive.operation!=CheckerOperation::Require {return None;}
                let comparison=st.checker_completed_return_comparisons.get(expression)?;
                let actual=completed.get(&comparison.saved)?;
                let expected=&comparison.call;
                let signature=&comparison.signature;
                if expected.target!=actual.target || expected.source!=module.source
                    || signature.parameters.len()!=expected.operands.len()
                    || !matches!(signature.outputs.outputs.as_slice(),[result] if result.ty==actual.ty)
                {return None;}
                let ScalarItem::Function(callee)=module.items.get(actual.target.1)? else {return None;};
                let callee_body=calls.function_body(actual.target.0,actual.target.1,None)?;
                if callee.name_span!=expected.declaration
                    || !callee_body.boundary.parameters.iter().map(|p|&p.ty).eq(&signature.parameters)
                    || expected.operands.len()!=actual.args.len()
                {return None;}
                for ((operand,ty),key) in expected.operands.iter().zip(&signature.parameters).zip(&actual.args) {
                    if ty!=&key.ty || !match (operand,&key.source) {
                        (CheckerDirectiveCallOperand::Literal(a),InputSource::Literal(b))=>a==b,
                        (CheckerDirectiveCallOperand::Lexical(a),InputSource::Formal(b))=>a==b,
                        _=>false,
                    } {return None;}
                }
                proven.push(body.occurrences.get(expression.0)?.span);
            }
            _=>return None,
        }
    }
    (proven.len()==st.checker_directives.len()).then_some(proven)
}
