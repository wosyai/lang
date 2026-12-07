//! Version 4 of the packaged private exchange. Custody is acquired before the
//! compiler loads the project. The same prepared compiler then evaluates and
//! renders its own result; the companion never parses or evaluates the program.
use std::{io::{BufRead,Write},num::NonZeroUsize,path::Path,sync::Arc};
use wosy_daemon::SourceStorageWorker;
use serde::{Deserialize,Serialize};
use wosy_cli::local_build_daemon::SourceStoreCustody;
use wosy_protocol::{canonical_check_snapshot::canonical_check_modules, NodeId};
pub(super) type Result<T>=std::result::Result<T,Box<dyn std::error::Error+Send+Sync>>;
pub(super) fn send(w:&mut impl Write,x:&impl Serialize)->Result<()> {serde_json::to_writer(&mut *w,x)?;w.write_all(b"\n")?;w.flush()?;Ok(())}
pub(super) fn read<T:serde::de::DeserializeOwned>(r:&mut impl BufRead)->Result<T> {
    let mut frame=Vec::new();
    if r.read_until(b'\n',&mut frame)?==0 || frame.last()!=Some(&b'\n'){return Err("truncated canonical Check exchange".into())}
    Ok(serde_json::from_slice(&frame)?)
}
#[derive(Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct CheckDemand {
    pub(super) main_flow_only: bool,
    pub(super) limit: Option<NonZeroUsize>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selected {
    target:String,profile:String,layout:wosy_project::TargetLayout,categories:Vec<String>,
    demand:CheckDemand,
    opaque_artifact:bool,exports:Option<std::collections::BTreeMap<String,String>>,
    // Compatibility field from the selected cut, not a dependency of
    // typed Check evaluation. Runner and formatting edits can change this digest.
    #[serde(rename = "manifest_digest")]
    _manifest_digest:[u8;32], graph:wosy_project::SourceGraph,texts:Vec<String>,
}
pub(super) async fn run(root:&Path,target:Option<&str>,profile:&str,demand:CheckDemand,image:[u8;32],
                        r:&mut impl BufRead,w:&mut impl Write)->Result<()> {
    let custody=SourceStoreCustody::try_acquire(root)?.ok_or("Check store is already reserved")?;
    let store=Arc::new(custody.open_store()?);
    let one=NonZeroUsize::MIN;
    let storage=SourceStorageWorker::new(Arc::clone(&store),tokio::runtime::Handle::current(),one,one,one)?;
    let result=async {
        send(w,&"ready")?;
        // The canonical frontend may reject the source before it has any
        // admissible selection. This is a terminal compiler diagnostic, not
        // a broken transport or another reason to evaluate the source.
        match read::<String>(r)?.as_str() {
            "cancel"=>return Ok(()),
            "select"=>{},
            _=>return Err("invalid canonical Check preparation disposition".into()),
        }
        let selected:Selected=read(r)?;
        if selected.profile!=profile || target.is_some_and(|t|t!=selected.target) || selected.demand!=demand {
            return Err("canonical Check selection differs from requested target/profile/scope/limit".into());
        }
        let modules=canonical_check_modules(selected.graph,selected.texts)?;
        if modules.first().is_none_or(|m|Path::new(&m.source.project)!=root){
            return Err("canonical Check graph belongs to a different project".into());
        }
        // Scope by the selected configuration and evaluator build, never by
        // source text, module paths, or the complete selected source revision.
        let mut digest=blake3::Hasher::new_derive_key("WOSY packaged typed Check query epoch v4");
        serde_json::to_writer(&mut digest,&(&image,&selected.target,&selected.profile,
            &selected.layout,&selected.categories,selected.opaque_artifact,&selected.exports))?;
        let epoch=NodeId(*digest.finalize().as_bytes());
        send(w,&"selected")?;
        super::canonical_check_queries::exchange(&storage,epoch,r,w).await?;
        // Keep the normal project custody through the compiler's own publication.
        let published:String=read(r)?;
        if !matches!(published.as_str(),"published"|"publication_failed"){return Err("canonical Check publication not acknowledged".into())}
        Ok(())
    }.await;
    drop(storage);
    Arc::try_unwrap(store).map_err(|_| "canonical Check storage worker still owns the store")?.close().await?;
    result
}
