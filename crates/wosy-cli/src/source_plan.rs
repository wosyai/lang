//! The real client source boundary: unchanged accepted files have no delta,
//! and only an acknowledged root can be used as the base.
use crate::cst_store::CstStore;
use std::{collections::BTreeMap, io};
use wosy_project::incremental_state::FileRoots;
use wosy_protocol::{source::FileStructure, CstDelta, Identity};
use wosy_syntax::{CanonicalCstRoot, SyntaxKind};

pub struct SourcePlan {
    pub base: Option<Identity>,
    table: BTreeMap<(Identity, String), FileRoots>,
    selected: BTreeMap<(Identity, String), FileRoots>,
    statement_limit: i64,
    pub deltas: Vec<CstDelta>,
    pub edited_files: Vec<FileRoots>,
    pub removed: Vec<([u8; 32], String)>,
}

impl SourcePlan {
    pub fn new(base: Option<Identity>, accepted: Vec<FileRoots>, statement_limit: i64) -> io::Result<Self> {
        if statement_limit < 0 {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid limits.max_lowered_statements_per_file"));
        }
        if base.is_none() && !accepted.is_empty() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "file catalog without an acknowledged root"));
        }
        let table = accepted.into_iter().map(|file| ((Identity(file.package), file.path.clone()), file)).collect();
        Ok(Self { base, table, selected: BTreeMap::new(), statement_limit, deltas: Vec::new(), edited_files: Vec::new(), removed: Vec::new() })
    }

    /// The caller only parses files whose source bytes changed or were never
    /// observed. Pass the accepted lowered CST from the canonical parser.
    pub fn changed_file(
        &mut self, store: &CstStore, package: Identity, raw: Identity,
        syntax: Identity, cst: &CanonicalCstRoot,
    ) -> io::Result<()> {
        let path = cst.source.path.clone();
        if self.selected.contains_key(&(package, path.clone())) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "file observed twice in one revision"));
        }
        let statements = i64::try_from(cst.root.descendants().filter(|node|
            matches!(node.kind(), SyntaxKind::Item | SyntaxKind::BlockItem)).count())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "statement count exceeds range"))?;
        self.check_limit(&path, statements)?;
        let current = FileStructure::from_lowered(&cst.snapshot().root)?;
        let file = FileRoots {
            package: package.0, path: path.clone(), executable: current.executable.0,
            annotations: current.annotations.0, statements, raw_content: raw.0, syntax_context: syntax.0,
        };
        self.install_structure(store, file, current)
    }

    pub fn use_staged_file(&mut self, store: &CstStore, file: &FileRoots) -> io::Result<bool> {
        self.check_limit(&file.path, file.statements)?;
        let structure = match FileStructure::from_cached_roots(
            Identity(file.executable), Identity(file.annotations), |id| store.get(id),
        ) {
            Ok(structure) => structure,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(error) => return Err(error),
        };
        self.install_structure(store, file.clone(), structure)?;
        Ok(true)
    }

    fn install_structure(&mut self, store: &CstStore, file: FileRoots, current: FileStructure) -> io::Result<()> {
        let package = Identity(file.package);
        let path = file.path.clone();
        let address = (package, path.clone());
        if self.selected.contains_key(&address) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "file observed twice in one revision"));
        }
        let previous = self.table.get(&address);
        let same_structure = previous.is_some_and(|old|
            old.executable == file.executable && old.annotations == file.annotations);
        if !same_structure {
            let previous_structure = previous.map(|old| FileStructure::from_cached_roots(
                Identity(old.executable), Identity(old.annotations), |id| store.get(id))).transpose();
            let delta = match previous_structure {
                Ok(prior) => current.delta(package, path.clone(), prior.as_ref())?,
                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                    // The old file's exact acknowledged identity is known,
                    // even though one local CST node disappeared. Resend this
                    // file's structure without invalidating unrelated files.
                    let mut replacement = current.delta(package, path.clone(), None)?;
                    replacement.previous_file = previous.map(|old| Identity(old.executable));
                    replacement
                }
                Err(error) => return Err(error),
            };
            store.remember_delta(&delta)?;
            self.deltas.push(delta);
        }
        if previous != Some(&file) { self.edited_files.push(file.clone()); }
        self.table.remove(&address);
        self.selected.insert(address, file);
        Ok(())
    }

    /// Do not parse or read prior CST elements when both the source bytes
    /// and the parser/lowering policy match an acknowledged file.
    pub fn accept_if_unchanged(
        &mut self, package: Identity, path: &str, raw: Identity, syntax: Identity,
    ) -> io::Result<bool> {
        let key = (package, path.to_owned());
        if self.selected.contains_key(&key) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "file observed twice in one revision"));
        }
        if !self.table.get(&key).is_some_and(|row| row.raw_content == raw.0 && row.syntax_context == syntax.0) {
            return Ok(false);
        }
        let row = self.table.remove(&key).ok_or_else(|| io::Error::other("selected file lacked a base"))?;
        self.check_limit(path, row.statements)?;
        self.selected.insert(key, row);
        Ok(true)
    }

    pub fn selected_files(&self) -> impl Iterator<Item = &FileRoots> { self.selected.values() }

    fn check_limit(&self, path: &str, statements: i64) -> io::Result<()> {
        if statements > self.statement_limit {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!(
                "{path}: {statements} lowered statements exceed limits.max_lowered_statements_per_file={}",
                self.statement_limit,
            )));
        }
        Ok(())
    }

    /// The catalog supplied to this planner must cover the complete selected
    /// workspace. Paths no longer selected generate delete deltas.
    pub fn complete(mut self) -> Self {
        for ((package, path), file) in std::mem::take(&mut self.table) {
            self.removed.push((package.0, path.clone()));
            self.deltas.push(CstDelta {
                package, path, previous_file: Some(Identity(file.executable)),
                file: None, annotations: None, additions: Vec::new(), reused: Vec::new(),
            });
        }
        self
    }
}
