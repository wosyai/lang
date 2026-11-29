//! Fence persisted compiler derivations by the exact local process image.
//! Source identities and ordinary compiler acceptance do not depend on it.
use crate::SourceStore;
use std::sync::OnceLock;
use wosy_protocol::NodeId;

impl SourceStore {
    pub(super) fn derivation_image(&self) -> Option<NodeId> {
        #[cfg(test)]
        if self.test_without_derivation_image { return None; }

        static IMAGE: OnceLock<Option<NodeId>> = OnceLock::new();
        *IMAGE.get_or_init(current_image)
    }
}

#[cfg(target_os = "linux")]
fn current_image() -> Option<NodeId> {
    // Open the running executable's inode, not its replaceable pathname or
    // a version label. One bounded-buffer stream on the process's first
    // derived lookup or retention census.
    let file = std::fs::File::open("/proc/self/exe").ok()?;
    wosy_protocol::compiler_image_digest(file).ok()
}

#[cfg(not(target_os = "linux"))]
fn current_image() -> Option<NodeId> {
    // No portable claim that a path denotes the process's loaded image.
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use surrealkv::{LSMIterator, Mode};
    use wosy_project::PackageRelativePath;
    use wosy_protocol::FileKey;

    fn records(store: &SourceStore) -> usize {
        let tx = store.tree.begin_with_mode(Mode::ReadOnly).unwrap();
        let mut rows = tx.range([0].as_slice(), [255].as_slice()).unwrap();
        rows.seek_first().unwrap();
        let mut count = 0;
        while rows.valid() {
            count += 1;
            rows.next().unwrap();
        }
        count
    }

    #[test]
    #[ignore = "requires the owned release fixture store and accepted root"]
    fn without_image_recomputes_without_persisting() {
        let store = PathBuf::from(std::env::var_os("WOSY_TEST_IMAGE_STORE").expect("owned source fixture"));
        let root = NodeId::parse_hex(&std::env::var("WOSY_TEST_IMAGE_ROOT").unwrap()).unwrap();
        let profile = "dev";
        let source = FileKey {
            package: "app".to_owned(),
            path: PackageRelativePath::new("src/main.w".into()).unwrap(),
        };
        tokio::runtime::Builder::new_current_thread().build().unwrap().block_on(async {
            let mut store = SourceStore::open(&store, 8 << 20).unwrap();
            store.test_without_derivation_image = true;
            let initial_records = records(&store);
            let initial_inventory = store.inspect_source_retention(root, &[], &[], 10_000).unwrap();
            let expected_body = NodeId::parse_hex(&std::env::var("WOSY_TEST_IMAGE_ENTRY_BODY").unwrap()).unwrap();
            for _ in 0..2 {
                let base = store.base_declarations(root, &source).await.unwrap().unwrap();
                assert_eq!(base.id, expected_body);
                assert_eq!(base.disposition, crate::QueryDisposition::Derived);
                assert!(base.authored_diagnostics().is_empty());
                let project = store.rooted_prepared_project(root, profile).await.unwrap().unwrap();
                assert!(project.prepared().is_some());
                let analysis = project.build_analysis().await.unwrap();
                assert_eq!(analysis.origin, crate::BuildAnalysisOrigin::Derived);
                assert!(!analysis.receipt_written && analysis.diagnostics.is_empty());
                assert_eq!(project.declarations().report.modules_reused, 0);
                assert_eq!(project.declarations().report.modules_derived, 3);
                assert_eq!(project.declarations().modules()[0].body, expected_body);
            }
            assert_eq!(records(&store), initial_records);
            assert_eq!(store.inspect_source_retention(root, &[], &[], 10_000).unwrap(), initial_inventory);
            store.close().await.unwrap();
        });
    }
}

#[cfg(target_os = "linux")]
mod loaded_runtime {
    use std::{collections::BTreeMap, fs::File, io::{self,BufRead,BufReader}, os::unix::fs::MetadataExt,
        path::{Path,PathBuf},sync::{Mutex,OnceLock}};
    use wosy_protocol::NodeId;

    #[derive(Clone,Copy,Debug,Eq,Ord,PartialEq,PartialOrd)]
    struct Inode { major:u64,minor:u64,ordinal:u64 }
    #[derive(Clone,Copy,Eq,PartialEq)]
    struct Stamp { inode:Inode,len:u64,modified:(i64,i64),changed:(i64,i64) }

    fn invalid(why:&'static str)->io::Error{io::Error::new(io::ErrorKind::InvalidData,why)}

    fn stamp(file:&File)->io::Result<Stamp>{
        let meta=file.metadata()?;
        if !meta.is_file(){return Err(invalid("mapped runtime is not a regular inode"));}
        let raw=meta.dev();
        // Linux's userspace device_t layout from gnu_dev_major/minor.
        let major=((raw>>8)&0xfff)|((raw>>32)&0xfffff000);
        let minor=(raw&0xff)|((raw>>12)&0xffffff00);
        Ok(Stamp{inode:Inode{major,minor,ordinal:meta.ino()},len:meta.len(),
            modified:(meta.mtime(),meta.mtime_nsec()),changed:(meta.ctime(),meta.ctime_nsec())})
    }

    fn mappings(lines:impl BufRead)->io::Result<BTreeMap<Inode,PathBuf>>{
        let mut paths=BTreeMap::new();
        for line in lines.lines(){
            let line=line?;
            let mut fields=line.splitn(6,' ');
            let _address=fields.next();
            let perms=fields.next().ok_or_else(||invalid("mapped runtime perms absent"))?;
            if perms.as_bytes().get(2)!=Some(&b'x'){continue;}
            let _offset=fields.next();
            let (major,minor)=fields.next().and_then(|dev|dev.split_once(':'))
                .ok_or_else(||invalid("mapped runtime device absent"))?;
            let ordinal=fields.next().and_then(|ino|ino.parse::<u64>().ok())
                .ok_or_else(||invalid("mapped runtime inode absent"))?;
            let name=fields.next().unwrap_or("").trim_start();
            if matches!(name,"[vdso]"|"[vsyscall]"){continue;}
            if ordinal==0 || !name.starts_with('/') || name.ends_with(" (deleted)"){
                return Err(invalid("mapped executable dependency is not a held named file"));
            }
            let hex=|value|u64::from_str_radix(value,16).map_err(|_|invalid("invalid mapped runtime device"));
            let inode=Inode{major:hex(major)?,minor:hex(minor)?,ordinal};
            paths.entry(inode).or_insert_with(||Path::new(name).to_owned());
        }
        if paths.is_empty(){return Err(invalid("no readable process image mappings"));}
        Ok(paths)
    }

    fn current_mappings()->io::Result<BTreeMap<Inode,PathBuf>>{
        mappings(BufReader::new(File::open("/proc/self/maps")?))
    }

    #[derive(Default)]
    struct Memo {
        // First observed on-disk stamp for each loaded inode. If a mapped
        // file is modified in place, the process could retain old pages;
        // never reinterpret it as the newly named binary this process uses.
        images:BTreeMap<Inode,(Stamp,NodeId)>,
    }

    pub(super) fn identity()->io::Result<NodeId>{
        static MEMO:OnceLock<Mutex<Memo>>=OnceLock::new();
        let self_image=stamp(&File::open("/proc/self/exe")?)?.inode;
        let before=current_mappings()?;
        if !before.contains_key(&self_image){return Err(invalid("the running image changed while observing mappings"));}
        let mut memo=MEMO.get_or_init(Mutex::default).lock().expect("loaded runtime stamp mutex");
        memo.images.retain(|inode,_|before.contains_key(inode));
        let mut entries=BTreeMap::new();
        for (inode,path) in &before{
            if *inode==self_image{continue;}
            let mut held=File::open(path)?;
            let first=stamp(&held)?;
            if first.inode!=*inode{return Err(invalid("mapped dependency path no longer names its loaded inode"));}
            let digest=if let Some((registered,digest))=memo.images.get(inode){
                if *registered!=first{return Err(invalid("an already loaded dependency was modified in place"));}
                *digest
            }else{
                let digest=NodeId(*blake3::Hasher::new().update_reader(&mut held)?.finalize().as_bytes());
                if stamp(&held)?!=first{return Err(invalid("mapped dependency changed while hashing"));}
                memo.images.insert(*inode,(first,digest));
                digest
            };
            entries.insert(path,digest);
        }
        if current_mappings()?!=before{return Err(invalid("loaded executable mappings changed during observation"));}
        let mut hash=blake3::Hasher::new_derive_key("Wosy local compiler mapped runtime files v1");
        use std::os::unix::ffi::OsStrExt;
        for (name,digest) in entries{
            let bytes=name.as_os_str().as_bytes();
            hash.update(&(bytes.len() as u64).to_le_bytes()).update(bytes).update(&digest.0);
        }
        Ok(NodeId(*hash.finalize().as_bytes()))
    }

    #[cfg(test)]
    mod tests{
        use super::*;
        #[test]
        fn exact_process_text_mappings_supply_a_stable_runtime_stamp(){
            assert_eq!(identity().unwrap(),identity().unwrap());
            let bad=b"1000-2000 r-xp 00000000 01:02 12 /tmp/deleted.so (deleted)\n";
            assert!(mappings(bad.as_slice()).is_err());
            let anonymous=b"1000-2000 r-xp 00000000 00:00 0\n";
            assert!(mappings(anonymous.as_slice()).is_err());
            let aliases=b"1000-1100 r-xp 00000000 01:02 12 /owned/a.so\n1100-2000 r-xp 00000010 01:02 12 /owned/a.so\n";
            assert_eq!(mappings(aliases.as_slice()).unwrap().len(),1);
        }

        #[test]
        #[ignore = "requires the existing local Clang; launches only this exact test executable"]
        fn same_compiler_executable_has_a_different_stamp_when_loaded_dependency_differs(){
            use std::process::Command;
            if std::env::var_os("WOSY_TEST_LOADED_RUNTIME_CHILD").is_some(){
                let actual=wosy_protocol::compiler_image_digest(File::open("/proc/self/exe").unwrap()).unwrap();
                println!("WOSY_MAPPING_STAMP {} {}",actual.hex(),identity().unwrap().hex());
                return;
            }
            let serial=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
            let temp=std::env::temp_dir().join(format!("wosy-known-loader-stamp-{}-{serial}",std::process::id()));
            std::fs::create_dir(&temp).unwrap();
            let library=temp.join("libwosy_test_distinct.so");
            let input=temp.join("marker.c");
            std::fs::write(&input,b"int wosy_test_distinct_marker(void) { return 29; }\n").unwrap();
            assert!(Command::new("clang").args(["-shared","-fPIC"]).arg(&input).arg("-o").arg(&library)
                .status().unwrap().success());
            let spawn=|loaded:bool|{
                let mut child=Command::new(std::env::current_exe().unwrap());
                child.args(["--ignored","--exact",
                    "derivation_image::loaded_runtime::tests::same_compiler_executable_has_a_different_stamp_when_loaded_dependency_differs",
                    "--nocapture"])
                    .env("WOSY_TEST_LOADED_RUNTIME_CHILD","1").env_remove("LD_PRELOAD");
                if loaded{child.env("LD_PRELOAD",&library);}
                let result=child.output().unwrap();
                assert!(result.status.success(),"{}",String::from_utf8_lossy(&result.stderr));
                let report=String::from_utf8(result.stdout).unwrap();
                let stamp=report.lines().find_map(|line|line.strip_prefix("WOSY_MAPPING_STAMP ")).unwrap();
                let (image,files)=stamp.split_once(' ').unwrap();
                (NodeId::parse_hex(image).unwrap(),NodeId::parse_hex(files).unwrap())
            };
            let first=spawn(false);
            assert_eq!(spawn(false),first);
            let loaded=spawn(true);
            assert_eq!(loaded.0,first.0,"identical compiler executable");
            assert_ne!(loaded.1,first.1,"different actually loaded library invalidates retained IR");
            std::fs::remove_dir_all(temp).unwrap();
        }
    }
}

/// Supplemental mapped-file evidence from this process only. This is a
/// cache-key input for LLVM emitted by this image, never proof about a
/// different process's configured builder or ambient tool inputs.
#[cfg(target_os = "linux")]
pub fn current_compiler_runtime_fingerprint() -> Option<NodeId> {
    loaded_runtime::identity().ok()
}
