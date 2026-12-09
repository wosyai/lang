//! Pure value projection of a fully initialized array literal. General array
//! storage is separate from this immutable authored input.

use super::{ArrayCells, ArrayInstance, Condition, Difference, PathCondition, Relation, Term, Value};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct InitializedArray { elements: Arc<[Value]> }

/// Array storage with authored runtime extent. No vector of that extent is
/// allocated by the checker. Contents are read from the sparse write history.
#[derive(Clone, Debug)]
pub struct SparseArray {
    pub extent: Term,
    pub cells: ArrayCells,
}

impl SparseArray {
    pub fn unwritten(instance: ArrayInstance, element: super::super::SemanticType, extent: Term) -> Self {
        Self { extent, cells: ArrayCells::unwritten(instance, element) }
    }
}

pub(crate) fn within_length(index: &Term, length: Term) -> Condition {
    Condition::And(
        Box::new(Condition::Compare(
            Difference::new(index.clone(), Term::constant(0)), Relation::Ge,
        )),
        Box::new(Condition::Compare(
            Difference::new(index.clone(), length), Relation::Lt,
        )),
    )
}

#[derive(Default)]
pub struct ArrayProjection {
    pub values: Vec<(PathCondition, Value)>,
    /// The actual checked stdlib operation/requirement owns the policy on
    /// these states. Projection itself does not synthesize a user verdict.
    pub outside: Vec<PathCondition>,
}

impl InitializedArray {
    pub fn from_values(elements: Vec<Value>) -> Self { Self { elements: elements.into() } }
    pub fn length(&self) -> Term { Term::constant(self.elements.len()) }

    pub(crate) fn replace(&self, index: &Term, value: Value) -> Option<Self> {
        let index = usize::try_from(index.exact_constant()?).ok()?;
        let mut elements = self.elements.to_vec();
        *elements.get_mut(index)? = value;
        Some(Self::from_values(elements))
    }


    /// Split a symbolic index on the authored, initialized positions. This
    /// examines the extent of actual input data, not the integer type domain.
    pub fn project(&self, path: &PathCondition, index: &Term) -> ArrayProjection {
        let inside = within_length(index, self.length());
        let mut result = ArrayProjection {
            values: Vec::new(),
            outside: path.refine(&inside, false),
        };
        if let Some(position) = index.exact_constant().and_then(|n| usize::try_from(n).ok()) {
            if let Some(value) = self.elements.get(position) {
                result.values.push((path.clone(), value.clone()));
            }
            return result;
        }
        for (position, value) in self.elements.iter().enumerate() {
            let equals = Condition::Compare(
                Difference::new(index.clone(), Term::constant(position)), Relation::Eq,
            );
            result.values.extend(path.refine(&equals, true).into_iter().map(|path| (path, value.clone())));
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::{ConditionFact, Variable};

    #[test]
    fn symbolic_index_projects_the_corresponding_authored_value_only() {
        let input = InitializedArray::from_values(vec![
            Value::Integer(Term::constant(11)),
            Value::Integer(Term::constant(22)),
        ]);
        let index = Term::variable(Variable(2));
        let paths = input.project(&PathCondition::default(), &index);
        assert_eq!(paths.values.len(), 2);
        assert_eq!(paths.outside.len(), 2);
        let (first, value) = &paths.values[0];
        assert!(matches!(value, Value::Integer(number) if number == &Term::constant(11)));
        let selected = Condition::Compare(Difference::new(index, Term::constant(0)), Relation::Eq);
        assert_eq!(first.fact(&selected), ConditionFact::AlwaysTrue);
    }
}
