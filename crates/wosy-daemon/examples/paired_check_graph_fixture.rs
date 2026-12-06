//! Acceptance-only adapter for the two separately pinned checkouts. No runtime command.
//! The input is emitted by Dev3's canonical loader; only the real evaluator decides
//! whether a continuation was consumed. The raw report is returned, not published.
use std::{io::{self, Write}, path::PathBuf, process::{Command,Stdio}, time::Duration};
use wosy_daemon::{CanonicalCheckSlot, SourceStore};
use wosy_protocol::{NodeId,canonical_check_snapshot::{canonical_check_modules,verified_module_identity},main_flow_check::*};
type Result<T> = std::result::Result<T,Box<dyn std::error::Error+Send+Sync>>;
#[tokio::main(flavor="current_thread")]
async fn main()->Result<()> {
    let mut a=std::env::args_os().skip(1);
    let provider=PathBuf::from(a.next().ok_or("missing pinned provider")?);
    let database=PathBuf::from(a.next().ok_or("missing test store")?);
    let (graph,texts,target,profile,layout,categories):(_,_,String,String,wosy_project::TargetLayout,Vec<String>)=
        serde_json::from_reader(io::stdin().lock())?;
    let modules=canonical_check_modules(graph,texts)?;
    let digest=|bytes:&[u8]|NodeId(*blake3::hash(bytes).as_bytes());
    let input=digest(&serde_json::to_vec(&(verified_module_identity(&modules)?,&target,&profile,&categories,&layout))?);
    let image=NodeId(*blake3::Hasher::new().update_reader(std::fs::File::open(&provider)?)?.finalize().as_bytes());
    let binding=MainFlowCheckBinding{root:input,input,checker_image:image,
        semantic_policy:digest(b"paired integration MainFlowOnly AllErrors v1"),
        result_schema:digest(b"paired Check ordered terminal output v2")};
    let key=blake3::derive_key("WOSY isolated test exact checkpoint v1",&serde_json::to_vec(&binding)?);
    let tree=SourceStore::open(&database,8<<20)?;
    let slot=CanonicalCheckSlot::new(&target,&profile,key);
    let previous=tree.canonical_check_continuation(slot)?;
    let offered=previous.is_some();
    let request=MainFlowProviderInput{binding,profile,layout,
        categories,checkpoint_key:key,previous,modules};
    let deadline=tokio::time::Instant::now()+Duration::from_secs(60);
    let mut wire=Vec::new();
    write_main_flow_payload(&mut wire,binding,&request,deadline).await?;
    let mut child=Command::new(provider).arg("main-flow-provider").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    let mut stdin=child.stdin.take().ok_or("missing input pipe")?;
    let send=std::thread::spawn(move||stdin.write_all(&wire));
    let output=child.wait_with_output()?;send.join().map_err(|_|"writer panicked")??;
    if !output.status.success(){return Err("pinned Check provider exited unsuccessfully".into());}
    let result=read_main_flow_report::<MainFlowProviderResult<serde_json::Value>>(output.stdout.as_slice(),binding,deadline)
        .await?.ok_or("missing Check result")?;
    result.validate_checkpoint_receipt(offered)?;
    let MainFlowProviderResult::Complete{report,consumed_previous,checkpoint}=result else {return Err("expected terminal receipt".into());};
    if !consumed_previous || checkpoint.is_some(){
        tree.replace_canonical_check_continuation(slot,checkpoint.as_deref()).await?;
    }
    tree.close().await?;
    println!("{}",serde_json::json!({"offered":offered,"consumed":consumed_previous,"report":report}));
    Ok(())
}
