//! Structural, typed one-hole rewrite. The kernel first establishes the
//! equality as a proposition; this operation only selects its occurrence.

use super::{PreparedProofInput, PreparedProofTermType, ProofLogicalBinding, ProofTypedForm, ProofTypedNode};
use super::super::{BinaryOperator, SemanticOperation, ScalarType, scalar_type_identity};
use wosy_syntax::ByteSpan;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofRewriteFailure {
    NotEquality,
    MissingHole,
    MultipleHoles,
    DifferentTypes,
    Unmatched,
    Ambiguous,
    UnpreparedContext,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RewriteOperand {
    Left,
    Right,
}

pub fn rewrite_prepared_goal(
    current: &ProofTypedNode, equality: &ProofTypedNode, context: &ProofTypedNode,
) -> Result<ProofTypedNode, ProofRewriteFailure> {
    select_prepared_rewrite(current, equality, context, &[]).map(|(goal, _)| goal)
}

/// Find the exact occurrence and the replacement side. An unchanged
/// surrounding old(...) term is compared by its typed entry expression, not
/// its incidental term ordinal in either occurrence.
pub fn select_prepared_rewrite(
    current: &ProofTypedNode, equality: &ProofTypedNode, context: &ProofTypedNode,
    terms: &[PreparedProofTermType],
) -> Result<(ProofTypedNode, RewriteOperand), ProofRewriteFailure> {
    let ProofTypedForm::Apply { operation: SemanticOperation::Binary(BinaryOperator::Equal), operands }
        = &equality.form
    else { return Err(ProofRewriteFailure::NotEquality) };
    let [left, right] = operands.as_slice() else { return Err(ProofRewriteFailure::NotEquality); };
    let filled_left = fill_one(context, left, terms)?;
    let filled_right = fill_one(context, right, terms)?;
    match (same_shape(current, &filled_left, terms), same_shape(current, &filled_right, terms)) {
        (true, false) => Ok((filled_right, RewriteOperand::Right)),
        (false, true) => Ok((filled_left, RewriteOperand::Left)),
        (false, false) => Err(ProofRewriteFailure::Unmatched),
        (true, true) => Err(ProofRewriteFailure::Ambiguous),
    }
}

fn fill_one(
    context: &ProofTypedNode, replacement: &ProofTypedNode, terms: &[PreparedProofTermType],
) -> Result<ProofTypedNode, ProofRewriteFailure> {
    let mut seen = false;
    let result = fill(context, replacement, terms, &mut seen)?;
    if !seen {
        return Err(ProofRewriteFailure::MissingHole);
    }
    Ok(result)
}

fn fill(
    context: &ProofTypedNode, replacement: &ProofTypedNode, terms: &[PreparedProofTermType], seen: &mut bool,
) -> Result<ProofTypedNode, ProofRewriteFailure> {
    use ProofTypedForm as F;
    let form = match &context.form {
        F::Bound(PreparedProofInput::RewriteHole) => {
            if *seen { return Err(ProofRewriteFailure::MultipleHoles); }
            *seen = true;
            if context.ty.is_some() && !same_type(context.ty.as_ref(), replacement.ty.as_ref()) {
                return Err(ProofRewriteFailure::DifferentTypes);
            }
            return Ok(replacement.clone());
        }
        F::MatchShape { scrutinee, arms } => F::MatchShape {
            scrutinee: Box::new(fill(scrutinee, replacement, terms, seen)?),
            arms: arms.iter().map(|arm| fill(arm, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::MatchArmShape { binder, variant, tag, names, body } => F::MatchArmShape {
            binder: *binder, variant: variant.clone(), tag: *tag, names: names.clone(),
            body: Box::new(fill(body, replacement, terms, seen)?),
        },
        F::ExpressionBlock { unsafe_context, terminated, expressions } => F::ExpressionBlock {
            unsafe_context: *unsafe_context, terminated: terminated.clone(),
            expressions: expressions.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::LexicalCallable { declaration, formals, parameters, body } => F::LexicalCallable {
            declaration: declaration.clone(), formals: *formals, parameters: parameters.clone(),
            body: Box::new(fill(body, replacement, terms, seen)?),
        },
        F::BindShape { binder, receivers, origin, fallible, allocated, operands } => F::BindShape {
            binder: *binder, receivers: receivers.clone(), origin: origin.clone(), fallible: *fallible, allocated: *allocated,
            operands: operands.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::AssignShape { operator, targets, values } => F::AssignShape {
            operator: *operator,
            targets: targets.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
            values: values.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::PlaceField { name, resolved, receiver } => F::PlaceField {
            name: name.clone(), resolved: resolved.clone(), receiver: Box::new(fill(receiver, replacement, terms, seen)?),
        },
        F::StructFields { names, operands } => F::StructFields {
            names: names.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::Apply { operation, operands } => F::Apply {
            operation: operation.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::Core { operation, type_arguments, operands } => F::Core {
            operation: *operation,
            type_arguments: type_arguments.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::Invoke { callee, operands } => F::Invoke {
            callee: callee.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::IndexedInvoke { place, operands } => F::IndexedInvoke {
            place: Box::new(fill(place, replacement, terms, seen)?),
            operands: operands.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::ValueField { name, receiver, indices } => F::ValueField {
            name: name.clone(), receiver: Box::new(fill(receiver, replacement, terms, seen)?),
            indices: indices.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::EnumConstruct { enumeration, variant, operands } => F::EnumConstruct {
            enumeration: enumeration.clone(), variant: variant.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, terms, seen)).collect::<Result<_, _>>()?,
        },
        F::Dereference { pointer, raw_explicit } => F::Dereference {
            pointer: Box::new(fill(pointer, replacement, terms, seen)?),
            raw_explicit: *raw_explicit,
        },
        F::Index { array, index } => F::Index {
            array: Box::new(fill(array, replacement, terms, seen)?),
            index: Box::new(fill(index, replacement, terms, seen)?),
        },
        F::Logical(ProofLogicalBinding::Existential { .. }) | F::FilledExistential { .. } => {
            let bound = existential_shape(&context.form, terms).ok_or(ProofRewriteFailure::UnpreparedContext)?;
            F::FilledExistential {
                name: bound.name.to_owned(), binder: bound.binder, ty: bound.ty.clone(),
                domain: bound.domain.map(|domain| fill(domain, replacement, terms, seen).map(Box::new)).transpose()?,
                predicate: Box::new(fill(bound.predicate, replacement, terms, seen)?),
            }
        }
        F::Structured(_) => return Err(ProofRewriteFailure::UnpreparedContext),
        F::Logical(_) | F::Constant(_) | F::Read(_) | F::LexicalRead { .. } | F::ReadMember { .. } | F::Bound(_) => context.form.clone(),
    };
    Ok(ProofTypedNode { span: context.span, ty: context.ty.clone(), form })
}

struct ExistentialShape<'a> {
    name: &'a str,
    binder: ByteSpan,
    ty: &'a ScalarType,
    domain: Option<&'a ProofTypedNode>,
    predicate: &'a ProofTypedNode,
}

fn existential_shape<'a>(form: &'a ProofTypedForm, terms: &'a [PreparedProofTermType]) -> Option<ExistentialShape<'a>> {
    match form {
        ProofTypedForm::Logical(ProofLogicalBinding::Existential { name, binder, ty, domain, predicate }) => {
            let domain = match domain { Some(index) => Some(&terms.get(*index)?.graph), None => None };
            Some(ExistentialShape { name, binder: *binder, ty, domain, predicate: &terms.get(*predicate)?.graph })
        }
        ProofTypedForm::FilledExistential { name, binder, ty, domain, predicate } =>
            Some(ExistentialShape { name, binder: *binder, ty, domain: domain.as_deref(), predicate }),
        _ => None,
    }
}

pub(super) fn same_shape(left: &ProofTypedNode, right: &ProofTypedNode, terms: &[PreparedProofTermType]) -> bool {
    same_shape_in_scope(left, right, terms, &[])
}

fn same_binder(left: &ByteSpan, right: &ByteSpan, scopes: &[(ByteSpan, ByteSpan)]) -> bool {
    scopes.iter().rev().find(|(before, after)| before == left || after == right)
        .map_or(left == right, |(before, after)| before == left && after == right)
}

fn same_type(left: Option<&ScalarType>, right: Option<&ScalarType>) -> bool {
    left.map(scalar_type_identity) == right.map(scalar_type_identity)
}

fn same_types(left: &[ScalarType], right: &[ScalarType]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a,b)| same_type(Some(a), Some(b)))
}

fn same_shape_in_scope(
    left: &ProofTypedNode, right: &ProofTypedNode, terms: &[PreparedProofTermType],
    binders: &[(ByteSpan, ByteSpan)],
) -> bool {
    use ProofTypedForm as F;
    if !same_type(left.ty.as_ref(), right.ty.as_ref()) { return false; }
    if let Some(left) = existential_shape(&left.form, terms) {
        let Some(right) = existential_shape(&right.form, terms) else { return false; };
        if left.name != right.name || !same_type(Some(left.ty), Some(right.ty)) { return false; }
        let mut scoped = binders.to_vec();
        scoped.push((left.binder, right.binder));
        let same_domain = match (left.domain, right.domain) {
            (None, None) => true,
            (Some(a), Some(b)) => same_shape_in_scope(a, b, terms, &scoped),
            _ => false,
        };
        return same_domain && same_shape_in_scope(left.predicate, right.predicate, terms, &scoped);
    }
    let equal_operands = |lhs: &[ProofTypedNode], rhs: &[ProofTypedNode]| {
        lhs.len() == rhs.len() && lhs.iter().zip(rhs).all(|(a, b)| same_shape_in_scope(a, b, terms, binders))
    };
    match (&left.form, &right.form) {
        (F::Constant(a), F::Constant(b)) => a == b,
        (F::Read(a), F::Read(b)) => a == b,
        (F::Bound(PreparedProofInput::Existential(a)), F::Bound(PreparedProofInput::Existential(b))) =>
            same_binder(a, b, binders),
        (F::LexicalRead { binder: a, position: i }, F::LexicalRead { binder: b, position: j }) =>
            i == j && same_binder(a, b, binders),
        (F::Bound(a), F::Bound(b)) => a == b,
        (F::Logical(ProofLogicalBinding::Entry { expression: a }),
            F::Logical(ProofLogicalBinding::Entry { expression: b })) => {
            a == b || terms.get(*a).zip(terms.get(*b))
                .is_some_and(|(a, b)| same_shape_in_scope(&a.graph, &b.graph, terms, binders))
        }
        (F::Logical(a), F::Logical(b)) => a == b,
        (F::ReadMember { receiver: r, name: a, enum_tag: at }, F::ReadMember { receiver: s, name: b, enum_tag: bt }) =>
            r == s && a == b && at == bt,
        (F::MatchShape { scrutinee: a, arms: lhs }, F::MatchShape { scrutinee: b, arms: rhs }) =>
            same_shape_in_scope(a, b, terms, binders) && equal_operands(lhs, rhs),
        (F::MatchArmShape { binder: a, variant: av, tag: at, names: lhs, body: x },
            F::MatchArmShape { binder: b, variant: bv, tag: bt, names: rhs, body: y }) => {
            if av != bv || at != bt || lhs != rhs { return false; }
            let mut scoped = binders.to_vec();
            scoped.push((*a, *b));
            same_shape_in_scope(x, y, terms, &scoped)
        }
        (F::ExpressionBlock { unsafe_context: au, terminated: a, expressions: lhs },
         F::ExpressionBlock { unsafe_context: bu, terminated: b, expressions: rhs }) => {
            if au != bu || a != b || lhs.len() != rhs.len() { return false; }
            let mut local = binders.to_vec();
            for (left, right) in lhs.iter().zip(rhs) {
                if !same_shape_in_scope(left, right, terms, &local) { return false; }
                match (&left.form, &right.form) {
                    (F::BindShape { binder: a, .. }, F::BindShape { binder: b, .. })
                    | (F::LexicalCallable { declaration: Some((a, ..)), .. },
                       F::LexicalCallable { declaration: Some((b, ..)), .. }) => local.push((*a, *b)),
                    _ => {},
                }
            }
            true
        }
        (F::BindShape { receivers: a, origin: ao, fallible: af, allocated: aa, operands: lhs, .. },
         F::BindShape { receivers: b, origin: bo, fallible: bf, allocated: ba, operands: rhs, .. }) =>
            ao == bo && af == bf && aa == ba && a.len() == b.len() && a.iter().zip(b).all(
                |((an, at, ac, ae),(bn, bt, bc, be))| an == bn && ac == bc && ae == be && same_type(Some(at), Some(bt))
            ) && equal_operands(lhs, rhs),
        (F::LexicalCallable { declaration: a, formals: af, parameters: ap, body: lhs },
         F::LexicalCallable { declaration: b, formals: bf, parameters: bp, body: rhs }) => {
            if ap != bp { return false; }
            let mut local = binders.to_vec();
            match (a,b) {
                (Some((a, an, at, ag)), Some((b, bn, bt, bg)))
                    if an == bn && ag == bg && same_type(Some(at), Some(bt)) => local.push((*a,*b)),
                (None, None) => {},
                _ => return false,
            }
            local.push((*af, *bf));
            same_shape_in_scope(lhs, rhs, terms, &local)
        }
        (F::AssignShape { operator: a, targets: lhs, values: lv },
         F::AssignShape { operator: b, targets: rhs, values: rv }) =>
            a == b && equal_operands(lhs, rhs) && equal_operands(lv, rv),
        (F::PlaceField { name: a, resolved: ai, receiver: r },
         F::PlaceField { name: b, resolved: bi, receiver: s }) =>
            a == b && ai == bi && same_shape_in_scope(r, s, terms, binders),
        (F::StructFields { names: a, operands: lhs }, F::StructFields { names: b, operands: rhs }) =>
            a == b && equal_operands(lhs, rhs),
        (F::Apply { operation: a, operands: lhs }, F::Apply { operation: b, operands: rhs }) =>
            a == b && equal_operands(lhs, rhs),
        (F::Core { operation: a, type_arguments: ta, operands: lhs },
            F::Core { operation: b, type_arguments: tb, operands: rhs }) =>
            a == b && same_types(ta, tb) && equal_operands(lhs, rhs),
        (F::Invoke { callee: a, operands: lhs }, F::Invoke { callee: b, operands: rhs }) => {
            let same_lexical = match (a.lexical_binding, b.lexical_binding) {
                (None, None) => true,
                (Some((a, i)), Some((b, j))) => i == j && same_binder(&a, &b, binders),
                _ => false,
            };
            a.name == b.name && a.receiver == b.receiver && a.binding == b.binding && same_lexical
                && same_types(&a.type_arguments, &b.type_arguments) && a.overload == b.overload
                && a.overload_origin == b.overload_origin && equal_operands(lhs, rhs)
        }
        (F::IndexedInvoke { place: a, operands: lhs }, F::IndexedInvoke { place: b, operands: rhs }) =>
            same_shape_in_scope(a, b, terms, binders) && equal_operands(lhs, rhs),
        (F::ValueField { name: a, receiver: r, indices: lhs }, F::ValueField { name: b, receiver: s, indices: rhs }) =>
            a == b && same_shape_in_scope(r, s, terms, binders) && equal_operands(lhs, rhs),
        (F::EnumConstruct { enumeration: a, variant: ar, operands: lhs }, F::EnumConstruct { enumeration: b, variant: br, operands: rhs }) =>
            a == b && ar == br && equal_operands(lhs, rhs),
        (F::Dereference { pointer: a, raw_explicit: ar },
            F::Dereference { pointer: b, raw_explicit: br }) => ar == br && same_shape_in_scope(a, b, terms, binders),
        (F::Index { array: a, index: i }, F::Index { array: b, index: j }) =>
            same_shape_in_scope(a, b, terms, binders) && same_shape_in_scope(i, j, terms, binders),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ScalarType;
    use wosy_syntax::ByteSpan;

    fn name(value: &str, start: u32) -> ProofTypedNode {
        ProofTypedNode {
            span: ByteSpan::new(start, start + 1), ty: Some(ScalarType::U8),
            form: if value == "_" { ProofTypedForm::Bound(PreparedProofInput::RewriteHole) }
            else { ProofTypedForm::Read(value.into()) },
        }
    }

    fn eq(a: ProofTypedNode, b: ProofTypedNode) -> ProofTypedNode {
        ProofTypedNode {
            span: a.span, ty: Some(ScalarType::Bool),
            form: ProofTypedForm::Apply { operation: SemanticOperation::Binary(BinaryOperator::Equal), operands: vec![a, b] },
        }
    }

    #[test]
    fn rewrite_uses_one_structural_occurrence_not_its_source_offset() {
        let equation = eq(name("a", 1), name("b", 2));
        let current = eq(name("a", 8), name("a", 10));
        let context = eq(name("_", 15), name("a", 17));
        let replaced = rewrite_prepared_goal(&current, &equation, &context).unwrap();
        assert!(same_shape(&replaced, &eq(name("b", 50), name("a", 60)), &[]));
        assert_eq!(rewrite_prepared_goal(&replaced, &equation, &context).map(|r| same_shape(&r, &current, &[])), Ok(true));
    }

    #[test]
    fn surrounding_old_can_have_distinct_ordinals_without_changing_its_binding() {
        fn old(expression: usize) -> ProofTypedNode {
            ProofTypedNode {
                span: ByteSpan::new(0, 1), ty: Some(ScalarType::U8),
                form: ProofTypedForm::Logical(ProofLogicalBinding::Entry { expression }),
            }
        }
        let typed = |node: ProofTypedNode| PreparedProofTermType {
            span: node.span, ty: ScalarType::U8,
            evaluation: super::super::PreparedProofTermEvaluation::Value,
            graph: node,
        };
        let terms = [typed(name("entry", 5)), typed(name("entry", 11))];
        let current = eq(name("a", 8), old(0));
        let equality = eq(name("a", 15), name("b", 19));
        let context = eq(name("_", 25), old(1));
        let (new, replacement) = select_prepared_rewrite(&current, &equality, &context, &terms).unwrap();
        assert_eq!(replacement, RewriteOperand::Right);
        assert!(same_shape(&new, &eq(name("b", 88), old(0)), &terms));
    }

    #[test]
    fn unmatched_or_more_than_one_selected_occurrence_is_not_evidence() {
        let equation = eq(name("a", 1), name("b", 2));
        let current = eq(name("c", 8), name("a", 10));
        assert_eq!(rewrite_prepared_goal(&current, &equation, &eq(name("_", 1), name("a", 1))),
            Err(ProofRewriteFailure::Unmatched));
        assert_eq!(rewrite_prepared_goal(&current, &equation, &eq(name("_", 1), name("_", 2))),
            Err(ProofRewriteFailure::MultipleHoles));
    }
}
