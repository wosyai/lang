//! A closed prefix of the ordinary initializer, not a second evaluator.
use crate::scalar::{
    control::{module_initialization_region, ModuleInitializationStepKind, NamespaceTarget},
    ScalarBinding, ScalarBindingOutputOrigin, ScalarExpression, ScalarItem,
    ScalarNamespaceBinding, ScalarSourceDeclarations, ScalarType, UnaryOperator,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use wosy_syntax::{ByteSpan, SourceIdentity};

/// Exact typed scalar read by a selected imported-binding evaluator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ComptimeCapturedScalar {
    Bool(bool),
    I32(i32),
    I64(i64),
    U32(u32),
    U64(u64),
}

impl ComptimeCapturedScalar {
    pub(super) fn typed_bits(self) -> (ScalarType, u64) {
        match self {
            Self::Bool(value) => (ScalarType::Bool, u64::from(value)),
            Self::I32(value) => (ScalarType::I32, u64::from(value as u32)),
            Self::I64(value) => (ScalarType::I64, value as u64),
            Self::U32(value) => (ScalarType::U32, u64::from(value)),
            Self::U64(value) => (ScalarType::U64, value),
        }
    }
}

pub(super) struct ImportedScalar {
    pub(super) source: SourceIdentity,
    pub(super) name: String,
    pub(super) value: ComptimeCapturedScalar,
}

type Declarations = (ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>);

fn literal(binding: &ScalarBinding) -> Option<ComptimeCapturedScalar> {
    if binding.is_allocation || binding.receivers.len() != 1
        || binding.output_origin != ScalarBindingOutputOrigin::SingleExpression
    {
        return None;
    }
    match (&binding.declared_type, &binding.value) {
        (ScalarType::Bool, ScalarExpression::Boolean { value, .. }) => Some(ComptimeCapturedScalar::Bool(*value)),
        (ScalarType::U32, ScalarExpression::Integer { value, .. }) =>
            u32::try_from(value).ok().map(ComptimeCapturedScalar::U32),
        (ScalarType::U64, ScalarExpression::Integer { value, .. }) =>
            u64::try_from(value).ok().map(ComptimeCapturedScalar::U64),
        (ScalarType::I64, ScalarExpression::Integer { value, .. }) =>
            i64::try_from(value).ok().map(ComptimeCapturedScalar::I64),
        (ScalarType::I32, ScalarExpression::Integer { value, .. }) =>
            i32::try_from(value).ok().map(ComptimeCapturedScalar::I32),
        (ScalarType::I32, ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. }) => {
            let ScalarExpression::Integer { value, .. } = operand.as_ref() else { return None; };
            i32::try_from(-value).ok().map(ComptimeCapturedScalar::I32)
        }
        (ScalarType::I64, ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. }) => {
            let ScalarExpression::Integer { value, .. } = operand.as_ref() else { return None; };
            i64::try_from(-value).ok().map(ComptimeCapturedScalar::I64)
        }
        _ => None,
    }
}

/// Follow the same authored namespace dispatch as project initialization.
/// A module being visited is not proof that a binding in it was initialized.
pub(super) fn prove(
    modules: &[Declarations], order: &[SourceIdentity], selected: ByteSpan,
    reads: &BTreeSet<(String, String)>,
) -> Result<Vec<ImportedScalar>, &'static str> {
    let Some((entry, aliases)) = modules.first() else { return Err("missing selected capture namespace"); };
    if order.first() != Some(&entry.source) || order.len() != modules.len() {
        return Err("invalid initialized namespace graph for comptime capture");
    }
    let ordinals = modules.iter().enumerate()
        .map(|(index, (module, _))| (&module.source, index)).collect::<HashMap<_, _>>();
    let order_set = order.iter().collect::<HashSet<_>>();
    if ordinals.len() != modules.len() || order_set.len() != modules.len()
        || !ordinals.keys().all(|source| order_set.contains(*source))
    {
        return Err("ambiguous initialized namespace graph for comptime capture");
    }
    let mut wanted = BTreeSet::new();
    for (receiver, name) in reads {
        let mut matching = aliases.iter().filter(|alias| alias.binding == *receiver);
        let Some(alias) = matching.next() else { return Err("comptime capture is not a resolved imported scalar binding"); };
        if matching.next().is_some() || entry.enums.iter().any(|item| item.name == *receiver)
            || entry.items.iter().any(|item| match item {
                ScalarItem::Binding(binding) => binding.receivers.iter().any(|item| item.name == *receiver),
                ScalarItem::Function(function) => function.name == *receiver,
                _ => false,
            })
        {
            return Err("ambiguous namespace receiver for comptime capture");
        }
        let target = *ordinals.get(&alias.target).ok_or("unresolved imported capture owner")?;
        if target == 0 { return Err("selected module does not import an initialized capture from itself"); }
        wanted.insert((target, name.as_str()));
    }

    let regions = modules.iter().map(|(module, aliases)|
        module_initialization_region(&module.source, &module.items, aliases)
    ).collect::<Vec<_>>();
    let mut visited = BTreeSet::from([0]);
    let mut stack = vec![(0, regions[0].steps.iter())];
    let mut captures = BTreeMap::new();
    let mut reached = false;
    while let Some((owner, steps)) = stack.last_mut() {
        let owner = *owner;
        let Some(step) = steps.next() else {
            stack.pop();
            continue;
        };
        match (&step.kind, &modules[owner].0.items[step.item]) {
            (ModuleInitializationStepKind::NamespaceDispatch { target: NamespaceTarget::Bound(target), .. }, _) => {
                let Some(&index) = ordinals.get(target) else { return Err("unresolved namespace before comptime capture"); };
                if visited.insert(index) {
                    stack.push((index, regions[index].steps.iter()));
                }
            }
            (ModuleInitializationStepKind::BindingInitialization, ScalarItem::Binding(binding)) => {
                if owner == 0 && crate::scalar::span_of(&binding.value) == selected {
                    reached = true;
                    break;
                }
                let value = literal(binding).ok_or("comptime capture requires a closed literal initialization prefix")?;
                let identity = (owner, binding.name.as_str());
                if wanted.contains(&identity) && captures.insert(identity, value).is_some() {
                    return Err("imported comptime binding is not uniquely initialized");
                }
            }
            _ => return Err("comptime capture initialization has an executable effect or unresolved namespace"),
        }
    }
    if !reached || captures.len() != wanted.len() {
        return Err("imported comptime binding is not initialized at the selected occurrence");
    }
    Ok(captures.into_iter().map(|((owner, name), value)| ImportedScalar {
        source: modules[owner].0.source.clone(), name: name.to_owned(), value,
    }).collect())
}
