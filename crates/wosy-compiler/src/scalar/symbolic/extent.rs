//! Array length is a property of the symbolic runtime array instance, not the
//! type, reserved capacity, source occurrence, or current storage slot.

use super::{CellVersion, Condition, ConditionFact, Difference, EvaluationIds, PathCondition, Relation, Term};
use super::GeneratedSymbol;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ArrayInstance(pub(crate) GeneratedSymbol);

#[derive(Clone, Debug)]
pub enum Extent {
    Fixed(u64),
    Runtime(Term),
}

#[derive(Clone, Debug)]
pub struct ExtentObservation {
    instance: ArrayInstance,
    version: CellVersion,
    len: Term,
}

impl ExtentObservation {
    pub fn term(&self) -> &Term { &self.len }
    pub fn instance(&self) -> &ArrayInstance { &self.instance }
    pub fn version(&self) -> &CellVersion { &self.version }
}

#[derive(Clone, Debug, Default)]
pub struct ArrayExtents {
    current: BTreeMap<ArrayInstance, (CellVersion, Extent)>,
}

impl ArrayExtents {
    /// Runtime extent comes from evaluating the actual authored count, after
    /// its type/range has been checked. Bindings can refer to an existing
    /// instance; they do not create another extent observation.
    pub fn install(&mut self, ids: &mut EvaluationIds, instance: ArrayInstance, extent: Extent) -> bool {
        use std::collections::btree_map::Entry;
        match self.current.entry(instance) {
            Entry::Vacant(entry) => { entry.insert((ids.change(), extent)); true }
            Entry::Occupied(_) => false,
        }
    }

    pub fn observe(&self, instance: &ArrayInstance) -> Option<ExtentObservation> {
        let (version, extent) = self.current.get(instance)?;
        let len = match extent {
            Extent::Fixed(value) => Term::constant(*value),
            Extent::Runtime(term) => term.clone(),
        };
        Some(ExtentObservation { instance: instance.clone(), version: version.clone(), len })
    }

    /// Model the runtime extent update; records that describe the previous
    /// version remain useful as old integer values but not as current bounds.
    pub fn rebind(&mut self, ids: &mut EvaluationIds, instance: &ArrayInstance, len: Term) -> bool {
        let Some((version, Extent::Runtime(current))) = self.current.get_mut(instance) else {
            return false;
        };
        *version = ids.change();
        *current = len;
        true
    }

    pub fn proves_index_in_bounds(
        &self, path: &PathCondition, current_extent: &ExtentObservation, index: &Term,
    ) -> bool {
        let Some(current) = self.observe(&current_extent.instance) else { return false; };
        if current.version != current_extent.version || current.len != current_extent.len { return false; }
        let condition = Condition::And(
            Box::new(Condition::Compare(Difference::new(index.clone(), Term::constant(0)), Relation::Ge)),
            Box::new(Condition::Compare(Difference::new(index.clone(), current.len), Relation::Lt)),
        );
        path.fact(&condition) == ConditionFact::AlwaysTrue
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::Variable;

    #[test]
    fn rebind_changes_which_length_supports_a_current_bound() {
        let mut extents = ArrayExtents::default();
        let mut ids = EvaluationIds::default();
        let id = ids.array_instance();
        let idx = Term::variable(Variable(0));
        let bound = Term::variable(Variable(1));
        assert!(extents.install(&mut ids, id.clone(), Extent::Runtime(bound.clone())));
        let path = PathCondition::default()
            .constrain_integer(&idx, 0, u64::MAX).unwrap()
            .refine(&Condition::Compare(Difference::new(idx.clone(), bound), Relation::Lt), true)
            .remove(0);
        let old = extents.observe(&id).unwrap();
        assert!(extents.proves_index_in_bounds(&path, &old, &idx));
        assert!(extents.rebind(&mut ids, &id, Term::constant(0)));
        assert!(!extents.proves_index_in_bounds(&path, &old, &idx));
        assert!(!extents.proves_index_in_bounds(&path, &extents.observe(&id).unwrap(), &idx));
    }

    #[test]
    fn equally_sized_sibling_rebindings_are_not_the_same_extent_event() {
        let mut ids = EvaluationIds::default();
        let id = ids.array_instance();
        let mut left = ArrayExtents::default();
        assert!(left.install(&mut ids, id.clone(), Extent::Runtime(Term::constant(1))));
        let mut right = left.clone();
        assert!(left.rebind(&mut ids, &id, Term::constant(2)));
        assert!(right.rebind(&mut ids, &id, Term::constant(2)));
        let old = left.observe(&id).unwrap();
        let path = PathCondition::default();
        assert!(!right.proves_index_in_bounds(&path, &old, &Term::constant(1)));
    }

    #[test]
    fn fixed_extent_does_not_change_and_instances_stay_separate() {
        let mut extents = ArrayExtents::default();
        let mut ids = EvaluationIds::default();
        let fixed = ids.array_instance();
        let dynamic = ids.array_instance();
        assert!(extents.install(&mut ids, fixed.clone(), Extent::Fixed(3)));
        assert!(extents.install(&mut ids, dynamic.clone(), Extent::Runtime(Term::constant(0))));
        assert!(!extents.rebind(&mut ids, &fixed.clone(), Term::constant(0)));
        let old = extents.observe(&fixed.clone()).unwrap();
        let actual = extents.observe(&dynamic.clone()).unwrap();
        let path = PathCondition::default();
        assert!(extents.proves_index_in_bounds(&path, &old, &Term::constant(2)));
        assert!(!extents.proves_index_in_bounds(&path, &actual, &Term::constant(2)));
    }
}
