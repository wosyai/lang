//! Exact ordinary descriptor values of resolved private lexical places.
use super::*;
use crate::scalar::reference::PreparedCallableValue;
use crate::scalar::ResolvedCallTarget;

pub(super) fn install(
    calls: &FunctionCallSites,
    roots: &mut IntegerRoots<'_>,
    path: &mut IntegerInputs,
    target: &ReferenceBindingId,
    ty: &ScalarType,
    rhs: OccurrenceOrdinal,
    replace: bool,
) -> Option<()> {
    if !matches!(ty, ScalarType::Callable { .. })
        || crate::scalar::scalar_type_identity(calls.structure.checked_types.expressions.get(&rhs)?)
            != crate::scalar::scalar_type_identity(ty)
    {
        return None;
    }
    let declared = calls.structure.prepared_callable_value_uses.get(&rhs)
        .filter(|value| value.direct.is_some());
    let lexical = if declared.is_none() {
        let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(rhs)? else { return None; };
        Some(binding)
    } else {
        None
    };
    let work = roots.ordinary_local_work.get_or_insert(0);
    charge_call_work(work, path.0.len().saturating_add(1))?;
    for row in &mut path.0 {
        let value = if let Some(declared) = declared { declared }
            else { row.selected_callables.as_deref()?.get(lexical?)? };
        let value = value.clone();
        let slots = row.selected_callables.get_or_insert_with(Default::default);
        if replace && !slots.contains_key(target) { return None; }
        if Rc::strong_count(slots) > 1 { charge_call_work(work, slots.len())?; }
        Rc::make_mut(slots).insert(target.clone(), value);
    }
    Some(())
}

pub(super) fn selection<'a>(
    calls: &FunctionCallSites, row: &'a IntegerRow, call: OccurrenceOrdinal,
) -> Option<&'a PreparedCallableValue> {
    let ResolvedCallTarget::LocalCallable(slot) = &calls.resolved_call_site(call)?.target else { return None; };
    row.selected_callables.as_deref()?.get(slot)
}
