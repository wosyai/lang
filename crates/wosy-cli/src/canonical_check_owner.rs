//! Version 2 of the packaged private exchange. Custody is acquired before the
//! compiler loads the project. The same prepared compiler then evaluates and
//! renders its own result; the companion never parses or evaluates the program.
use std::{io::{BufRead,Write},path::Path};
use serde::{Deserialize,Serialize};
use wosy_cli::local_build_daemon::SourceStoreCustody;
use wosy_daemon::CanonicalCheckSlot;
use wosy_protocol::canonical_check_snapshot::{canonical_check_modules,verified_module_identity};
type Result<T>=std::result::Result<T,Box<dyn std::error::Error+Send+Sync>>;
fn send(w:&mut impl Write,x:&impl Serialize)->Result<()> {serde_json::to_writer(&mut *w,x)?;w.write_all(b"\n")?;w.flush()?;Ok(())}
fn read<T:serde::de::DeserializeOwned>(r:&mut impl BufRead)->Result<T> {
    let mut frame=Vec::new();
    if r.read_until(b'\n',&mut frame)?==0 || frame.last()!=Some(&b'\n'){return Err("truncated canonical Check exchange".into())}
    Ok(serde_json::from_slice(&frame)?)
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selected {
    target:String,profile:String,layout:wosy_project::TargetLayout,categories:Vec<String>,
    opaque_artifact:bool,exports:Option<std::collections::BTreeMap<String,String>>,
    manifest_digest:[u8;32], graph:wosy_project::SourceGraph,texts:Vec<String>,
}
#[derive(Serialize)]
struct Offer{key:[u8;32],previous:Option<Vec<u8>>}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt{key:[u8;32],consumed:bool,checkpoint:Option<Vec<u8>>}

pub(super) async fn run(root:&Path,target:Option<&str>,profile:&str,image:[u8;32],
                        r:&mut impl BufRead,w:&mut impl Write)->Result<()> {
    let custody=SourceStoreCustody::try_acquire(root)?.ok_or("Check store is already reserved")?;
    let store=custody.open_store()?;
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
        if selected.profile!=profile || target.is_some_and(|t|t!=selected.target) {
            return Err("canonical Check selection differs from requested target/profile".into());
        }
        let modules=canonical_check_modules(selected.graph,selected.texts)?;
        if modules.first().is_none_or(|m|Path::new(&m.source.project)!=root){
            return Err("canonical Check graph belongs to a different project".into());
        }
        let mut digest=blake3::Hasher::new_derive_key("WOSY packaged canonical startup v2");
        serde_json::to_writer(&mut digest,&(&image,&selected.manifest_digest,&selected.target,&selected.profile,
            &selected.layout,&selected.categories,selected.opaque_artifact,&selected.exports,verified_module_identity(&modules)?))?;
        let key=*digest.finalize().as_bytes();
        let slot=CanonicalCheckSlot::new(&selected.target,&selected.profile,key);
        let previous=store.canonical_check_continuation(slot)?;
        let offered=previous.is_some();
        send(w,&Offer{key,previous})?;
        let done:Receipt=read(r)?;
        if done.key!=key || done.consumed&&!offered{return Err("inconsistent canonical checkpoint receipt".into())}
        if !done.consumed || done.checkpoint.is_some(){
            store.replace_canonical_check_continuation(slot,done.checkpoint.as_deref()).await?;
        }
        send(w,&"committed")?;
        // Keep the normal project custody through the compiler's own publication.
        let published:String=read(r)?;
        if !matches!(published.as_str(),"published"|"publication_failed"){return Err("canonical Check publication not acknowledged".into())}
        Ok(())
    }.await;
    store.close().await?;
    result
}
