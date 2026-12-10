//! Storage admission, separate from protocol scheduling and language limits.
use crate::graph::Error;
use std::{future::Future, num::NonZeroUsize, sync::{Arc, Mutex, OnceLock}};

static GLOBAL_IO: OnceLock<Result<usize, String>> = OnceLock::new();

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub point_io_workers: NonZeroUsize,
    pub transaction_workers: NonZeroUsize,
    pub jobs: NonZeroUsize,
    pub working_bytes: NonZeroUsize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Admitted {
    pub jobs: usize,
    pub working_bytes: usize,
}

pub struct StoragePool {
    workers: affinitypool::Threadpool,
    host: tokio::runtime::Handle,
    limits: Limits,
    admitted: Arc<Mutex<Admitted>>,
}

struct Reservation {
    admitted: Arc<Mutex<Admitted>>,
    bytes: usize,
}

/// A prepared project waiting on its local evaluator does not hold a worker
/// slot, but it still counts against the daemon's working set.
pub struct Parked {
    admitted: Arc<Mutex<Admitted>>,
    bytes: usize,
}

/// Decide which independently measured reservation survives the call.
pub enum RetainedBudget {
    Release,
    PreviousPreparation,
    NewPreparation,
}

impl Drop for Parked {
    fn drop(&mut self) {
        if self.bytes == 0 { return; }
        let mut state = self.admitted.lock().unwrap_or_else(|err| err.into_inner());
        state.working_bytes -= self.bytes;
    }
}

impl Reservation {
    fn park(&mut self, bytes: usize) -> Parked {
        debug_assert!(bytes <= self.bytes);
        self.bytes -= bytes;
        Parked { admitted: self.admitted.clone(), bytes }
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        let mut state = self.admitted.lock().unwrap_or_else(|err| err.into_inner());
        state.jobs -= 1;
        state.working_bytes -= self.bytes;
    }
}

impl StoragePool {
    /// A single host installs the dedicated SurrealKV async I/O pool; graph
    /// transactions and synchronous prefix scans stay on another worker set.
    pub fn install(limits: Limits) -> Result<Self, Error> {
        let io = limits.point_io_workers.get();
        let transaction = limits.transaction_workers.get();
        if io > affinitypool::MAX_THREADS || transaction > affinitypool::MAX_THREADS {
            return Err(Error::Invalid("storage workers exceed engine capacity"));
        }
        let host = tokio::runtime::Handle::try_current()
            .map_err(|_| Error::Invalid("daemon storage pool requires its host runtime"))?;
        let installed = GLOBAL_IO.get_or_init(|| {
            affinitypool::Builder::new()
                .worker_threads(io)
                .thread_name("wosy-incremental-point-io")
                .build().build_global().map(|()| io).map_err(|err| err.to_string())
        }).as_ref().map_err(|_| Error::Invalid("cannot install host SurrealKV I/O pool"))?;
        if *installed != io {
            return Err(Error::Invalid("incompatible SurrealKV pool already active"));
        }
        let workers = affinitypool::Builder::new()
            .worker_threads(transaction)
            .thread_name("wosy-incremental-storage")
            .build();
        Ok(Self { workers, host, limits, admitted: Arc::new(Mutex::new(Admitted::default())) })
    }

    pub fn can_fit(&self, working_bytes: usize) -> bool {
        working_bytes <= self.limits.working_bytes.get()
    }

    pub fn can_fit_with_preparation(&self, bytes: usize, prior: Option<&Parked>) -> bool {
        let previous = prior.map_or(0, |token| token.bytes);
        previous.checked_add(bytes).is_some_and(|total| self.can_fit(total))
    }

    pub fn admitted(&self) -> Result<Admitted, Error> {
        self.admitted.lock().map(|row| *row)
            .map_err(|_| Error::Invalid("storage admission lock poisoned"))
    }

    /// Backpressure is explicit to the scheduler. Cancelled waiters do not
    /// release resources still used by an in-flight transaction.
    pub fn submit<T, F, Job>(
        &self, estimated_working_bytes: usize, prior: &mut Option<Parked>, only_when_idle: bool, work: F,
    ) -> Result<Option<impl Future<Output = (T, Option<Parked>)> + Send + '_>, Error>
    where
        T: Send + 'static,
        F: FnOnce() -> Job + Send + 'static,
        Job: Future<Output = (T, RetainedBudget)> + 'static,
    {
        let (mut reservation, previous) = {
            let mut state = self.admitted.lock()
                .map_err(|_| Error::Invalid("storage admission lock poisoned"))?;
            let parked = match prior.as_ref() {
                Some(token) if Arc::ptr_eq(&token.admitted, &self.admitted) => token.bytes,
                Some(_) => return Err(Error::Invalid("pending budget belongs to another storage pool")),
                None => 0,
            };
            let working = estimated_working_bytes.checked_add(parked)
                .ok_or(Error::Invalid("storage worker and parked preparation byte count overflow"))?;
            let total = state.working_bytes.checked_sub(parked)
                .and_then(|bytes| bytes.checked_add(working))
                .ok_or(Error::Invalid("storage admission byte count overflow"))?;
            if (only_when_idle && state.jobs > 0)
                || state.jobs >= self.limits.jobs.get() || total > self.limits.working_bytes.get() {
                return Ok(None);
            }
            if let Some(mut token) = prior.take() { token.bytes = 0; }
            state.jobs += 1;
            state.working_bytes = total;
            (Reservation { admitted: self.admitted.clone(), bytes: working }, parked)
        };
        let host = self.host.clone();
        Ok(Some(self.workers.spawn(move || {
            let (output, retained) = host.block_on(work());
            let parked = match retained {
                RetainedBudget::Release => None,
                RetainedBudget::PreviousPreparation => Some(reservation.park(previous)),
                RetainedBudget::NewPreparation => Some(reservation.park(estimated_working_bytes)),
            };
            (output, parked)
        })))
    }
}
