//! Transfer for compile-time contracts. It computes states for authored
//! outputs; it neither executes runtime actions nor writes files.

use super::{Condition, PathCondition};

/// Partitions arriving states at one authored, reachable occurrence. The
/// condition can denote a different symbolic value in each arrival.
pub struct ArrivingCondition {
    pub path: PathCondition,
    pub condition: Condition,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Contract {
    Require,
    Narrow,
}

#[derive(Debug)]
pub enum ContractPaths {
    /// No result for an occurrence that receives no possible state.
    Unreachable,
    /// A successful requirement or narrowing adds the condition to the paths
    /// that continue. A contract with a failing path is never a success.
    Continue(Vec<PathCondition>),
    /// Evaluate the explicit output on these states, not on the success arm.
    Failure {
        /// Paths to which the authored continuation can still apply.
        continuing: Vec<PathCondition>,
        output_states: Vec<PathCondition>,
    },
}

impl Contract {
    pub fn transfer(self, arrivals: impl IntoIterator<Item = ArrivingCondition>) -> ContractPaths {
        let mut continuing = Vec::new();
        let mut output_states = Vec::new();
        let mut before = Vec::new();

        for ArrivingCondition { path, condition } in arrivals {
            continuing.extend(path.refine(&condition, true));
            match self {
                Self::Require => {
                    output_states.extend(path.refine(&condition, false));
                    before.push(path);
                }
                Self::Narrow => before.push(path),
            }
        }

        if before.is_empty() {
            return ContractPaths::Unreachable;
        }
        if self == Self::Narrow && continuing.is_empty() {
            output_states = before;
        }

        if output_states.is_empty() {
            ContractPaths::Continue(continuing)
        } else {
            ContractPaths::Failure { continuing, output_states }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{BooleanInput, ConditionFact};

    #[test]
    fn requirement_outputs_follow_the_false_arm_and_does_not_suppress_failure() {
        let predicate = Condition::Input(BooleanInput(0));
        let paths = Contract::Require.transfer([ArrivingCondition {
            path: PathCondition::default(),
            condition: predicate.clone(),
        }]);
        let ContractPaths::Failure { continuing, output_states } = paths else { panic!("not a proof"); };
        assert_eq!(continuing[0].fact(&predicate), ConditionFact::AlwaysTrue);
        assert_eq!(output_states[0].fact(&predicate), ConditionFact::AlwaysFalse);
    }

    #[test]
    fn narrowing_passes_with_survivors_but_uses_pre_restriction_on_empty() {
        let predicate = Condition::Input(BooleanInput(0));
        let before = PathCondition::default().refine(&predicate, false).remove(0);
        let paths = Contract::Narrow.transfer([ArrivingCondition {
            path: before.clone(), condition: predicate.clone(),
        }]);
        let ContractPaths::Failure { continuing, output_states } = paths else { panic!("contradiction"); };
        assert!(continuing.is_empty());
        assert_eq!(output_states[0].fact(&predicate), ConditionFact::AlwaysFalse);
        let paths = Contract::Narrow.transfer([
            ArrivingCondition { path: before, condition: predicate.clone() },
            ArrivingCondition { path: PathCondition::default(), condition: predicate.clone() },
        ]);
        let ContractPaths::Continue(paths) = paths else { panic!("not a total contradiction"); };
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].fact(&predicate), ConditionFact::AlwaysTrue);
    }

    #[test]
    fn unreachable_contract_is_not_a_success_or_failure() {
        assert!(matches!(Contract::Require.transfer([]), ContractPaths::Unreachable));
        assert!(matches!(Contract::Narrow.transfer([]), ContractPaths::Unreachable));
    }
}
