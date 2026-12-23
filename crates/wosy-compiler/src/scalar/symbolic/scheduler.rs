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

pub(super) struct Settled<W> {
    pub completion: CallCompletion,
    pub drained: Option<DrainedCall>,
    pub parent: Option<ActivationId>,
    pub parked: Vec<(usize, W)>,
}

/// A scheduler-started activation whose counted flights were all retired.
/// Immediate boundaries have no such authority.
pub(super) struct DrainedCall(ActivationId, usize);

impl DrainedCall {
    pub(super) fn matches(&self, completion: &CallCompletion) -> bool {
        self.0 == completion.activation && self.1 == completion.observation
    }
}

impl<W> CallScheduler<W> {
    pub(super) fn new(initial: W) -> Self {
        Self { queue: VecDeque::from([initial]), calls: HashMap::new() }
    }

    pub(super) fn next(&mut self) -> Option<W> {
        self.queue.pop_front()
    }

    /// Resume a suspended transfer whose current flight was never retired.
    pub(super) fn resume_retained(&mut self, successor: W) {
        self.queue.push_front(successor);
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

    /// An ABI boundary has a classified return partition but no internal Wosy
    /// graph to run. The caller is parked until the same observer barrier.
    pub(super) fn classified_boundary(
        &mut self, activation: ActivationId, parent: Option<&ActivationId>,
        observation: usize, parked: Vec<(usize, W)>, terminating: usize, open: bool,
    ) -> Settled<W> {
        self.retain(parent);
        Settled {
            drained: None,
            completion: CallCompletion {
                activation, observation, returning: parked.len(),
                return_rows: parked.iter().map(|(row, _)| *row).collect(),
                terminating, open,
            },
            parent: parent.cloned(),
            parked,
        }
    }

    pub(super) fn returned(&mut self, id: &ActivationId, row: usize, successor: W) {
        self.calls.get_mut(id).expect("returning activation").parked.push((row, successor));
    }

    /// Retire one flight. A completed activation's parent is still
    /// parked so the consumer can inspect all returns before releasing it.
    pub(super) fn finish(
        &mut self, id: Option<ActivationId>, open: bool, terminating: usize,
    ) -> Option<Settled<W>> {
        let activation = id?;
        let call = self.calls.get_mut(&activation).expect("active symbolic work");
        call.open |= open;
        call.terminating += terminating;
        call.flights -= 1;
        if call.flights != 0 { return None; }
        let call = self.calls.remove(&activation).expect("finished activation");
        Some(Settled {
            drained: Some(DrainedCall(activation.clone(), call.observation)),
            completion: CallCompletion {
                activation, observation: call.observation, returning: call.parked.len(),
                return_rows: call.parked.iter().map(|(row, _)| *row).collect(),
                terminating: call.terminating, open: call.open,
            },
            parent: call.parent, parked: call.parked,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::EvaluationIds;

    #[test]
    fn an_auxiliary_evaluation_resumes_the_same_counted_flight() {
        let mut ids = EvaluationIds::default();
        let child = ids.activation();
        let mut scheduler = CallScheduler::new("entry");
        assert_eq!(scheduler.next(), Some("entry"));
        scheduler.start(child.clone(), None, 7, "suspend for a default");
        assert_eq!(scheduler.next(), Some("suspend for a default"));
        assert_eq!(scheduler.next(), None);
        // No new counted flight and no completion during suspension.
        scheduler.resume_retained("resume original expression");
        assert_eq!(scheduler.next(), Some("resume original expression"));
        scheduler.returned(&child, 3, "actual continuation");
        let settled = scheduler.finish(Some(child.clone()), false, 0).unwrap();
        assert!(settled.drained.as_ref().is_some_and(|origin| origin.matches(&settled.completion)));
        let boundary = scheduler.classified_boundary(ids.activation(), None, 8, vec![(4, "external return")], 0, false);
        assert!(boundary.drained.is_none());
        assert_eq!(settled.completion.activation, child);
        assert_eq!(settled.completion.return_rows, [3]);
        assert_eq!(settled.parked, [(3, "actual continuation")]);
    }

    #[test]
    fn an_early_return_does_not_resume_the_caller_before_other_states_close() {
        let mut ids = EvaluationIds::default();
        let child = ids.activation();
        let mut scheduler = CallScheduler::new("root");
        assert_eq!(scheduler.next(), Some("root"));
        scheduler.start(child.clone(), None, 1, "start");
        assert_eq!(scheduler.next(), Some("start"));
        scheduler.schedule("state 1", Some(&child));
        scheduler.schedule("state 2", Some(&child));
        assert!(scheduler.finish(Some(child.clone()), false, 0).is_none());
        assert_eq!(scheduler.next(), Some("state 1"));
        scheduler.returned(&child, 2, "resume caller");
        assert!(scheduler.finish(Some(child.clone()), false, 0).is_none());
        assert_eq!(scheduler.next(), Some("state 2"));
        let settled = scheduler.finish(Some(child.clone()), false, 1).unwrap();
        let row = settled.completion;
        assert_eq!(row.activation, child);
        assert_eq!(row.observation, 1);
        assert_eq!(row.return_rows, [2]);
        assert_eq!(row.returning, 1);
        assert_eq!(row.terminating, 1);
        assert!(!row.open);
        assert!(scheduler.next().is_none());
        for (_, successor) in settled.parked {
            scheduler.schedule(successor, settled.parent.as_ref());
        }
        assert_eq!(scheduler.next(), Some("resume caller"));
    }
}
