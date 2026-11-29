//! Embedded project-scoped opt-in host. It owns the real cooperative
//! project reservation for the lifetime of one checker, not one command.
//! Each client command uses a fresh connected Unix pair; there is no listener.
//! This is distinct from the single-command separate-process activation.
use super::*;
use crate::local_build_daemon::SourceStoreCustody;
use std::{num::NonZeroUsize,path::PathBuf};
use wosy_daemon::{SourceStorageWorker,SourceStore};

pub struct RetainedCheckHost<E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>> {
    session:ExplicitCheckSession<E,C>,
    store:Arc<SourceStore>,
    root:PathBuf,
    custody:SourceStoreCustody,
}

impl<E,C> RetainedCheckHost<E,C>
where E:Send+Sync+serde::Serialize+serde::de::DeserializeOwned+'static,
      C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>> {
    pub fn open(start:&Path,checker:C)->Result<Self>{
        let root=wosy_project::discover_root(start)?.canonicalize()?;
        let custody=SourceStoreCustody::try_acquire(&root)?.ok_or("Check store is already reserved")?;
        let store=Arc::new(custody.open_store()?);
        let worker=Arc::new(SourceStorageWorker::new(store.clone(),tokio::runtime::Handle::try_current()?,
            NonZeroUsize::MIN,NonZeroUsize::MAX,NonZeroUsize::MAX)?);
        let session=ExplicitCheckSession::new(Arc::new(MainFlowCheckCoordinator::new(worker,checker)));
        Ok(Self{session,store,root,custody})
    }

    /// No path or transport endpoints are supplied by the command. A warm
    /// preparation does not replace either live-source observation, and
    /// dropping this pending command does not advance the last selection.
    pub async fn prepare(&mut self,
        args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
        limits:ClientSourceLimits,deadline:Instant,
    )->Result<RetainedCheckDelivery<'_,E,C>>{
        self.custody.verify_owned_path()?;
        let pending=self.session.prepare_socket(args,&self.root,limits,deadline,true).await?;
        Ok(RetainedCheckDelivery{pending,custody:&self.custody})
    }

    /// Reclaim local source rows between requests while the host still
    /// owns the project reservation. An in-flight delivery borrows the
    /// host mutably, so this cannot run while that request owns a cut.
    pub fn retire_local_sources(&mut self,limits:ClientSourceLimits)
        ->Result<crate::source_state::LocalSourceRetirement>{
        self.custody.verify_owned_path()?;
        let kept:Vec<_>=self.session.previous.as_ref().map(|previous|previous.input().selection().root)
            .into_iter().collect();
        SqliteSourceState::open(&self.root,limits)?.retire_unreferenced_local_source(&kept)
    }

    pub async fn close(self)->Result<()>{
        let Self{session,store,custody,..}=self;
        drop(session);
        // Do not release the reservation until explicit asynchronous close.
        let result=Arc::into_inner(store).ok_or("Check worker retained project store")?.close().await;
        drop(custody);
        result
    }
}

pub struct RetainedCheckDelivery<'a,E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>>{
    pending:SessionCheckDelivery<'a,E,C>,
    custody:&'a SourceStoreCustody,
}

impl<E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>> RetainedCheckDelivery<'_,E,C>{
    pub fn selected_input(&self)->&SelectedMainFlowInput { self.pending.selected_input() }

    pub fn publish(self,stdout:&mut impl Write,stderr:&mut impl Write)->Result<u8>{
        self.custody.verify_owned_path()?;
        self.pending.publish(stdout,stderr)
    }
}
