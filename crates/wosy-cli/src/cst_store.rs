//! Client-side content-addressed CST state. The daemon never opens the local
//! project checkout to reconstruct a source file.
use std::{fs::{self, OpenOptions}, io::{self, Write}, path::{Path, PathBuf}, sync::atomic::{AtomicU64, Ordering}};
use wosy_project::incremental_state::{ClientState, FileRoots};
use wosy_protocol::{source::identity, CstDelta, Identity, StructuralElement};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct NamespaceHeader {
    pub package: String,
    pub binding: String,
    pub path: String,
    pub span: wosy_syntax::ByteSpan,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct LocalStructure {
    raw: Identity,
    syntax: Identity,
    executable: Identity,
    annotations: Identity,
    statements: i64,
}

/// Actual target entry chosen by project resolution, not a guessed filename.
pub struct ToolingEntry<'a> {
    pub package: Identity,
    pub project_name: &'a str,
    pub package_name: &'a str,
    pub path: &'a str,
}

/// The parser grammar and executable CST rewrite rule identity shared by
/// local tooling and incremental compiler requests. The current parser
/// accepts base CST directly, with no extra high-to-base rewrite here.
pub fn base_schema() -> (Identity, Identity) {
    let grammar = Identity(*blake3::hash(wosy_syntax::BASE_GRAMMAR).as_bytes());
    let mut lowering = blake3::Hasher::new_derive_key("Wosy base canonical CST schema v1");
    lowering.update(&wosy_syntax::CANONICAL_CST_CONTRACT.to_be_bytes());
    (grammar, Identity(*lowering.finalize().as_bytes()))
}

pub fn syntax_context(grammar: Identity, lowering: Identity, categories: &[String]) -> Identity {
    let mut hash = blake3::Hasher::new_derive_key("Wosy local parser and lowering context v1");
    hash.update(&grammar.0);
    hash.update(&lowering.0);
    for category in categories {
        hash.update(&(category.len() as u64).to_be_bytes());
        hash.update(category.as_bytes());
    }
    Identity(*hash.finalize().as_bytes())
}

pub struct CstStore {
    nodes: PathBuf,
}

impl CstStore {
    pub fn open(project: &Path) -> io::Result<Self> {
        let nodes = project.join(".wosy/cst/nodes");
        fs::create_dir_all(&nodes)?;
        Ok(Self { nodes })
    }

    /// Rebuild the tooling view from the committed local selection. The
    /// operation is idempotent after a process dies between database
    /// acknowledgement and publishing the selection index. The existing
    /// current.json remains the canonical parse publication, not this index.
    pub fn publish_view(&self, state: &mut ClientState, worktree: &str, event: Identity) -> io::Result<bool> {
        state.with_acknowledged_files(worktree, event.0, |root, files| {
            self.write_view(root, event, files)
        }).map_err(io::Error::other)
    }

    /// Expose the same current.json as the stock parser through its renderer.
    /// Only an acknowledged snapshot's exact selected entry may replace it.
    pub fn publish_current<T: serde::Serialize>(
        &self, state: &mut ClientState, worktree: &str, event: Identity,
        entry: ToolingEntry<'_>,
        canonical_publication: impl FnOnce(&wosy_syntax::CanonicalCstRoot) -> io::Result<T>,
    ) -> io::Result<bool> {
        state.with_acknowledged_files(worktree, event.0, |_, files| {
            let file = files.iter().find(|file| file.package == entry.package.0 && file.path == entry.path)
                .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "tooling entry is absent from selected CST"))?;
            let source = wosy_syntax::SourceIdentity::new(entry.project_name.to_owned(), entry.package_name.to_owned(),
                file.path.clone(), blake3::Hash::from_bytes(file.raw_content).to_hex().to_string());
            let cst = self.restore(source, file)?;
            let publication = canonical_publication(&cst)?;
            self.replace_view("current.json", &publication)
        }).map_err(io::Error::other)
    }

    /// Restore previously validated syntax, not an authority to type-check
    /// or run a program. Configured comment categories are part of context.
    pub fn retained_local(
        &self, source: wosy_syntax::SourceIdentity, raw: Identity, syntax: Identity,
    ) -> io::Result<Option<wosy_syntax::CanonicalCstRoot>> {
        let Some(file) = self.structure_for(Identity([0; 32]), &source.path, raw, syntax)? else { return Ok(None); };
        match self.restore(source, &file) {
            Ok(cst) => Ok(Some(cst)),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(err),
        }
    }

    pub fn remember_local(
        &self, canonical: &wosy_syntax::CanonicalCstRoot, raw: Identity, syntax: Identity,
    ) -> io::Result<()> {
        let mut planner = crate::source_plan::SourcePlan::new(None, Vec::new(), i64::MAX)?;
        planner.changed_file(self, Identity([0; 32]), raw, syntax, canonical)?;
        let delta = planner.complete();
        for file in &delta.edited_files { self.remember_structure(file)?; }
        Ok(())
    }

    pub fn publish_parse(
        &self, state: &mut ClientState, worktree: &str, event: Identity, publication: &impl serde::Serialize,
    ) -> io::Result<bool> {
        state.publish_local_tools(worktree, event.0, || self.replace_view("current.json", publication))
            .map_err(io::Error::other)
    }

    fn restore(&self, source: wosy_syntax::SourceIdentity, file: &FileRoots) -> io::Result<wosy_syntax::CanonicalCstRoot> {
        let mut failure = None;
        let root = wosy_protocol::source::restore_lowered(Identity(file.executable), Some(Identity(file.annotations)), |node| {
            match self.get(node) {
                Ok(Some(element)) => Some(element),
                Ok(None) => { failure.get_or_insert_with(|| io::Error::new(io::ErrorKind::NotFound, "stored CST element unavailable")); None }
                Err(error) => { failure = Some(error); None }
            }
        });
        if let Some(error) = failure { return Err(error); }
        let cst = wosy_syntax::CanonicalCstRoot::from_snapshot(wosy_syntax::CanonicalCstSnapshot { source, root: root? });
        let mut checksum = blake3::Hasher::new();
        cst.visit_source_tokens(|text| { checksum.update(text.as_bytes()); });
        if checksum.finalize().as_bytes() != &file.raw_content {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "tooling CST did not recover the original bytes and positions"));
        }
        Ok(cst)
    }

    fn write_view(&self, root: [u8; 32], event: Identity, files: &[FileRoots]) -> io::Result<()> {
        let mut rows = Vec::new();
        let hex = |id| blake3::Hash::from_bytes(id).to_hex().to_string();
        for file in files {
            rows.push(serde_json::json!({
                "package": hex(file.package), "path": file.path,
                "executable": hex(file.executable), "annotations": hex(file.annotations),
            }));
        }
        let view = serde_json::json!({ "schema": 1, "event": hex(event.0), "snapshot": hex(root), "files": rows });
        self.replace_view("selection.json", &view)
    }

    fn replace_view(&self, name: &str, view: &impl serde::Serialize) -> io::Result<()> {
        let base = self.nodes.parent().ok_or_else(|| io::Error::other("CST node directory has no parent"))?;
        static NEXT_VIEW: AtomicU64 = AtomicU64::new(0);
        let temporary = base.join(format!(".current-{}-{}", std::process::id(),
            NEXT_VIEW.fetch_add(1, Ordering::Relaxed)));
        let mut file = OpenOptions::new().create_new(true).write(true).open(&temporary)?;
        let written = (|| -> io::Result<()> {
            serde_json::to_writer_pretty(&mut file, view).map_err(io::Error::other)?;
            file.write_all(b"\n")?;
            file.sync_all()
        })();
        drop(file);
        let result = written.and_then(|()| fs::rename(&temporary, base.join(name)));
        if result.is_err() { let _ = fs::remove_file(&temporary); }
        result?;
        #[cfg(unix)]
        fs::File::open(base)?.sync_all()?;
        Ok(())
    }

    fn receipt_path(&self, subdirectory: &str, domain: &str, raw: Identity, syntax: Identity) -> io::Result<PathBuf> {
        let home = self.nodes.parent().ok_or_else(|| io::Error::other("CST node directory has no parent"))?;
        let mut hash = blake3::Hasher::new_derive_key(domain);
        hash.update(&raw.0);
        hash.update(&syntax.0);
        Ok(home.join(subdirectory).join(hash.finalize().to_hex().as_str()))
    }

    fn header_path(&self, raw: Identity, syntax: Identity) -> io::Result<PathBuf> {
        self.receipt_path("namespaces", "Wosy CST-only namespace headers v1", raw, syntax)
    }

    fn structure_path(&self, raw: Identity, syntax: Identity) -> io::Result<PathBuf> {
        self.receipt_path("by-input", "Wosy client CST receipts by observed input v1", raw, syntax)
    }

    pub(crate) fn namespace_headers(
        &self, raw: Identity, syntax: Identity,
    ) -> io::Result<Option<Vec<NamespaceHeader>>> {
        let Some((recorded_raw, recorded_syntax, headers)) =
            read_json(&self.header_path(raw, syntax)?)? else { return Ok(None); };
        if (recorded_raw, recorded_syntax) != (raw, syntax) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "namespace header inputs differ from selected raw observation"));
        }
        Ok(Some(headers))
    }

    pub(crate) fn remember_namespace_headers(
        &self, raw: Identity, syntax: Identity, headers: &[NamespaceHeader],
    ) -> io::Result<()> {
        install_receipt(&self.header_path(raw, syntax)?, &(raw, syntax, headers))
    }

    pub(crate) fn structure_for(
        &self, package: Identity, path: &str, raw: Identity, syntax: Identity,
    ) -> io::Result<Option<FileRoots>> {
        let Some(saved): Option<LocalStructure> = read_json(&self.structure_path(raw, syntax)?)?
            else { return Ok(None); };
        if (saved.raw, saved.syntax) != (raw, syntax) || saved.statements < 0 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "saved CST structure belongs to different observation inputs"));
        }
        Ok(Some(FileRoots {
            package: package.0, path: path.to_owned(), raw_content: raw.0, syntax_context: syntax.0,
            executable: saved.executable.0, annotations: saved.annotations.0, statements: saved.statements,
        }))
    }

    pub(crate) fn remember_structure(&self, file: &FileRoots) -> io::Result<()> {
        let (raw, syntax) = (Identity(file.raw_content), Identity(file.syntax_context));
        install_receipt(&self.structure_path(raw, syntax)?, &LocalStructure {
            raw, syntax, executable: Identity(file.executable), annotations: Identity(file.annotations),
            statements: file.statements,
        })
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

fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> io::Result<Option<T>> {
    let bytes = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error),
    };
    Ok(Some(serde_json::from_slice(&bytes).map_err(io::Error::other)?))
}

fn install_receipt(path: &Path, receipt: &impl serde::Serialize) -> io::Result<()> {
    let directory = path.parent().ok_or_else(|| io::Error::other("CST receipt has no directory"))?;
    let bytes = serde_json::to_vec(receipt).map_err(io::Error::other)?;
    match fs::read(path) {
        Ok(existing) if existing == bytes => return Ok(()),
        Ok(_) => return Err(io::Error::new(io::ErrorKind::InvalidData, "CST receipt identity disagrees with saved content")),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    fs::create_dir_all(directory)?;
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let staged = directory.join(format!(".receipt-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let mut file = OpenOptions::new().write(true).create_new(true).open(&staged)?;
    let result = (|| {
        file.write_all(&bytes)?;
        file.sync_all()?;
        match fs::hard_link(&staged, path) {
            Ok(()) => Ok(()),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists && fs::read(path)? == bytes => Ok(()),
            Err(error) => Err(error),
        }
    })();
    drop(file);
    let cleanup = fs::remove_file(staged);
    result?;
    cleanup?;
    #[cfg(unix)]
    fs::File::open(directory)?.sync_all()?;
    Ok(())
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restores_exact_typed_comments_without_reparsing_the_saved_source() {
        let directory = std::env::temp_dir().join(format!("wosy-local-cst-{}", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        struct Remove(PathBuf);
        impl Drop for Remove { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
        let _remove = Remove(directory.clone());
        let text = "%%start\n#WHY: UTF-8 ê\nu8 value = 7;\n%%end\n".to_owned();
        let raw = blake3::hash(text.as_bytes());
        let source = wosy_syntax::SourceIdentity::new("project".into(), "main".into(), "src/main.w".into(), raw.to_hex().to_string());
        let categories = vec![String::from("WHY")];
        let parsed = wosy_syntax::parse(source.clone(), text, &categories);
        assert!(parsed.errors.is_empty());
        let (grammar, lowering) = base_schema();
        let syntax = syntax_context(grammar, lowering, &categories);
        let store = CstStore::open(&directory).unwrap();
        store.remember_local(parsed.canonical_cst(), Identity(*raw.as_bytes()), syntax).unwrap();
        let retained = store.retained_local(source, Identity(*raw.as_bytes()), syntax).unwrap().unwrap();
        assert_eq!(retained.typed_annotations(&categories).unwrap(), parsed.comments);
        assert_eq!(retained.root.text().to_string(), parsed.text);
    }
}
