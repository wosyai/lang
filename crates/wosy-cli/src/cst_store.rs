//! Client-side content-addressed CST state. The daemon never opens the local
//! project checkout to reconstruct a source file.
use std::{fs::{self, OpenOptions}, io::{self, Write}, path::{Path, PathBuf}, sync::atomic::{AtomicU64, Ordering}};
use wosy_protocol::{source::identity, CstDelta, Identity, StructuralElement};

pub struct CstStore {
    nodes: PathBuf,
}

impl CstStore {
    pub fn open(project: &Path) -> io::Result<Self> {
        let nodes = project.join(".wosy/cst/nodes");
        fs::create_dir_all(&nodes)?;
        Ok(Self { nodes })
    }

    fn node_path(&self, id: Identity) -> PathBuf {
        self.nodes.join(blake3::Hash::from_bytes(id.0).to_hex().as_str())
    }

    pub fn get(&self, id: Identity) -> io::Result<Option<StructuralElement>> {
        let bytes = match fs::read(self.node_path(id)) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(err),
        };
        let element: StructuralElement = serde_json::from_slice(&bytes).map_err(io::Error::other)?;
        if identity(&element).map_err(io::Error::other)? != id {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "stored CST identity mismatch"));
        }
        Ok(Some(element))
    }

    pub fn remember_delta(&self, delta: &CstDelta) -> io::Result<()> {
        for addition in &delta.additions {
            self.put(addition.id, &addition.element)?;
        }
        Ok(())
    }

    pub fn put(&self, id: Identity, element: &StructuralElement) -> io::Result<()> {
        if identity(element).map_err(io::Error::other)? != id {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "CST identity mismatch"));
        }
        let final_path = self.node_path(id);
        if let Some(previous) = self.get(id)? {
            return if &previous == element { Ok(()) }
                else { Err(io::Error::new(io::ErrorKind::InvalidData, "CST identity collision")) };
        }
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let count = NEXT.fetch_add(1, Ordering::Relaxed);
        let temporary = self.nodes.join(format!(".incoming-{}-{count}", std::process::id()));
        let mut file = OpenOptions::new().create_new(true).write(true).open(&temporary)?;
        let result = (|| -> io::Result<()> {
            serde_json::to_writer(&mut file, element).map_err(io::Error::other)?;
            file.flush()?;
            file.sync_all()?;
            match fs::hard_link(&temporary, &final_path) {
                Ok(()) => Ok(()),
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists && self.get(id)?.as_ref() == Some(element) => Ok(()),
                Err(err) => Err(err),
            }
        })();
        drop(file);
        let removed = fs::remove_file(&temporary);
        result?;
        removed?;
        // The local DB may point at these nodes after the client exits.
        #[cfg(unix)]
        fs::File::open(&self.nodes)?.sync_all()?;
        Ok(())
    }
}
