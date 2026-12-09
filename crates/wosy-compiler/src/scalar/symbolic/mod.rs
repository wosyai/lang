//! Symbolic execution over Semantic Prepare. These types represent facts in a
//! single analysis state; they carry no build, proof or persistence verdict.

mod integer;

pub use integer::{Difference, IntegerSpace, Relation, Term, Variable};

mod condition;

pub use condition::{BooleanInput, Condition, ConditionFact, PathCondition};
