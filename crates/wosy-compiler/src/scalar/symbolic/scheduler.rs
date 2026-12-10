//! Keep a returning frame's continuations parked until every arrival of
//! that activation has run. A child invocation counts as a single flight in
//! its caller until the entire child partition is classified.

use super::{ActivationId, CallCompletion};
use std::collections::{HashMap, VecDeque};

pub(super) struct CallScheduler<W> {
    queue: VecDeque<W>,
    calls: HashMap<ActivationId, Progress<W>>,
}

struct Progress<W> {
    parent: Option<ActivationId>,
    flights: usize,
    parked: Vec<(usize, W)>,
    observation: usize,
    terminating: usize,
    open: bool,
}

impl<W> CallScheduler<W> {
    pub(super) fn new(initial: W) -> Self {
        Self { queue: VecDeque::from([initial]), calls: HashMap::new() }
    }

    pub(super) fn next(&mut self) -> Option<W> {
        self.queue.pop_front()
    }

    fn retain(&mut self, id: Option<&ActivationId>) {
        if let Some(id) = id {
            self.calls.get_mut(id).expect("live activation").flights += 1;
        }
    }

    pub(super) fn schedule(&mut self, successor: W, id: Option<&ActivationId>) {
        self.retain(id);
        self.queue.push_back(successor);
    }

    pub(super) fn start(&mut self, id: ActivationId, parent: Option<&ActivationId>, observation: usize, first: W) {
        // The blocked parent state resumes only after release of this flight.
        self.retain(parent);
        let old = self.calls.insert(id, Progress {
            parent: parent.cloned(),
            flights: 1,
            parked: Vec::new(),
            observation,
            terminating: 0,
            open: false,
        });
        assert!(old.is_none(), "duplicate symbolic activation ID");
        self.queue.push_back(first);
    }

    pub(super) fn returned(&mut self, id: &ActivationId, row: usize, successor: W) {
        self.calls.get_mut(id).expect("returning activation").parked.push((row, successor));
    }

    pub(super) fn finish(
        &mut self, mut id: Option<ActivationId>, mut open: bool, mut terminating: usize,
        classified: &mut Vec<CallCompletion>,
    ) {
        while let Some(activation) = id {
            let call = self.calls.get_mut(&activation).expect("active symbolic work");
            call.open |= open;
            call.terminating += terminating;
            call.flights -= 1;
            if call.flights != 0 { break; }
            let call = self.calls.remove(&activation).expect("finished activation");
            classified.push(CallCompletion {
                activation, observation: call.observation, returning: call.parked.len(),
                return_rows: call.parked.iter().map(|(row, _)| *row).collect(),
                terminating: call.terminating, open: call.open,
            });
            id = call.parent;
            for (_, successor) in call.parked {
                self.schedule(successor, id.as_ref());
            }
            open = call.open;
            terminating = call.terminating;
            // Retire the parent's blocked-child flight as well. No
            // recursive host call is needed, even for a deep stack.
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::EvaluationIds;

    #[test]
    fn an_early_return_does_not_resume_the_caller_before_other_states_close() {
        let mut ids = EvaluationIds::default();
        let child = ids.activation();
        let mut scheduler = CallScheduler::new("root");
        let mut classified = Vec::new();
        assert_eq!(scheduler.next(), Some("root"));
        scheduler.start(child.clone(), None, 1, "start");
        assert_eq!(scheduler.next(), Some("start"));
        scheduler.schedule("state 1", Some(&child));
        scheduler.schedule("state 2", Some(&child));
        scheduler.finish(Some(child.clone()), false, 0, &mut classified);
        assert_eq!(scheduler.next(), Some("state 1"));
        scheduler.returned(&child, 2, "resume caller");
        scheduler.finish(Some(child.clone()), false, 0, &mut classified);
        assert!(classified.is_empty());
        assert_eq!(scheduler.next(), Some("state 2"));
        scheduler.finish(Some(child.clone()), false, 1, &mut classified);
        assert!(matches!(&classified[..], [row] if row.activation == child
            && row.observation == 1 && row.return_rows == [2]
            && row.returning == 1 && row.terminating == 1 && !row.open));
        assert_eq!(scheduler.next(), Some("resume caller"));
    }
}
