//! Structural, typed one-hole rewrite. The kernel first establishes the
//! equality as a proposition; this operation only selects its occurrence.

use super::{PreparedProofInput, PreparedProofTermType, ProofLogicalBinding, ProofTypedForm, ProofTypedNode};
use super::super::{BinaryOperator, SemanticOperation};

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
    let filled_left = fill_one(context, left)?;
    let filled_right = fill_one(context, right)?;
    match (same_shape(current, &filled_left, terms), same_shape(current, &filled_right, terms)) {
        (true, false) => Ok((filled_right, RewriteOperand::Right)),
        (false, true) => Ok((filled_left, RewriteOperand::Left)),
        (false, false) => Err(ProofRewriteFailure::Unmatched),
        (true, true) => Err(ProofRewriteFailure::Ambiguous),
    }
}

fn fill_one(context: &ProofTypedNode, replacement: &ProofTypedNode) -> Result<ProofTypedNode, ProofRewriteFailure> {
    let mut seen = false;
    let result = fill(context, replacement, &mut seen)?;
    if !seen {
        return Err(ProofRewriteFailure::MissingHole);
    }
    Ok(result)
}

fn fill(
    context: &ProofTypedNode, replacement: &ProofTypedNode, seen: &mut bool,
) -> Result<ProofTypedNode, ProofRewriteFailure> {
    use ProofTypedForm as F;
    let form = match &context.form {
        F::Bound(PreparedProofInput::RewriteHole) => {
            if *seen { return Err(ProofRewriteFailure::MultipleHoles); }
            *seen = true;
            if context.ty.is_some() && context.ty != replacement.ty {
                return Err(ProofRewriteFailure::DifferentTypes);
            }
            return Ok(replacement.clone());
        }
        F::ExpressionBlock { terminated, expressions } => F::ExpressionBlock {
            terminated: terminated.clone(),
            expressions: expressions.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::StructFields { names, operands } => F::StructFields {
            names: names.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::Apply { operation, operands } => F::Apply {
            operation: operation.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::Core { operation, type_arguments, operands } => F::Core {
            operation: *operation,
            type_arguments: type_arguments.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::Invoke { callee, operands } => F::Invoke {
            callee: callee.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::IndexedInvoke { place, operands } => F::IndexedInvoke {
            place: Box::new(fill(place, replacement, seen)?),
            operands: operands.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::ValueField { name, receiver, indices } => F::ValueField {
            name: name.clone(), receiver: Box::new(fill(receiver, replacement, seen)?),
            indices: indices.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::EnumConstruct { enumeration, variant, operands } => F::EnumConstruct {
            enumeration: enumeration.clone(), variant: variant.clone(),
            operands: operands.iter().map(|node| fill(node, replacement, seen)).collect::<Result<_, _>>()?,
        },
        F::Dereference { pointer, raw_explicit } => F::Dereference {
            pointer: Box::new(fill(pointer, replacement, seen)?),
            raw_explicit: *raw_explicit,
        },
        F::Index { array, index } => F::Index {
            array: Box::new(fill(array, replacement, seen)?),
            index: Box::new(fill(index, replacement, seen)?),
        },
        F::Logical(ProofLogicalBinding::Existential { .. }) | F::Structured(_) => {
            // The structured transfer must give these nested expressions
            // their typed identities before rewriting underneath them.
            return Err(ProofRewriteFailure::UnpreparedContext);
        }
        F::Logical(_) | F::Constant(_) | F::Read(_) | F::ReadMember { .. } | F::Bound(_) => context.form.clone(),
    };
    Ok(ProofTypedNode { span: context.span, ty: context.ty.clone(), form })
}

fn same_shape(left: &ProofTypedNode, right: &ProofTypedNode, terms: &[PreparedProofTermType]) -> bool {
    use ProofTypedForm as F;
    let equal_operands = |lhs: &[ProofTypedNode], rhs: &[ProofTypedNode]| {
        lhs.len() == rhs.len() && lhs.iter().zip(rhs).all(|(a, b)| same_shape(a, b, terms))
    };
    left.ty == right.ty && match (&left.form, &right.form) {
        (F::Constant(a), F::Constant(b)) => a == b,
        (F::Read(a), F::Read(b)) => a == b,
        (F::Bound(a), F::Bound(b)) => a == b,
        (F::Logical(ProofLogicalBinding::Entry { expression: a }),
            F::Logical(ProofLogicalBinding::Entry { expression: b })) => {
            a == b || terms.get(*a).zip(terms.get(*b))
                .is_some_and(|(a, b)| same_shape(&a.graph, &b.graph, terms))
        }
        (F::Logical(a), F::Logical(b)) => a == b,
        (F::ReadMember { receiver: r, name: a, enum_tag: at }, F::ReadMember { receiver: s, name: b, enum_tag: bt }) =>
            r == s && a == b && at == bt,
        (F::ExpressionBlock { terminated: a, expressions: lhs }, F::ExpressionBlock { terminated: b, expressions: rhs }) =>
            a == b && equal_operands(lhs, rhs),
        (F::StructFields { names: a, operands: lhs }, F::StructFields { names: b, operands: rhs }) =>
            a == b && equal_operands(lhs, rhs),
        (F::Apply { operation: a, operands: lhs }, F::Apply { operation: b, operands: rhs }) =>
            a == b && equal_operands(lhs, rhs),
        (F::Core { operation: a, type_arguments: ta, operands: lhs },
            F::Core { operation: b, type_arguments: tb, operands: rhs }) =>
            a == b && ta == tb && equal_operands(lhs, rhs),
        (F::Invoke { callee: a, operands: lhs }, F::Invoke { callee: b, operands: rhs }) =>
            a == b && equal_operands(lhs, rhs),
        (F::IndexedInvoke { place: a, operands: lhs }, F::IndexedInvoke { place: b, operands: rhs }) =>
            same_shape(a, b, terms) && equal_operands(lhs, rhs),
        (F::ValueField { name: a, receiver: r, indices: lhs }, F::ValueField { name: b, receiver: s, indices: rhs }) =>
            a == b && same_shape(r, s, terms) && equal_operands(lhs, rhs),
        (F::EnumConstruct { enumeration: a, variant: ar, operands: lhs }, F::EnumConstruct { enumeration: b, variant: br, operands: rhs }) =>
            a == b && ar == br && equal_operands(lhs, rhs),
        (F::Dereference { pointer: a, raw_explicit: ar },
            F::Dereference { pointer: b, raw_explicit: br }) => ar == br && same_shape(a, b, terms),
        (F::Index { array: a, index: i }, F::Index { array: b, index: j }) =>
            same_shape(a, b, terms) && same_shape(i, j, terms),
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
