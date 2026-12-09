//! The real client source boundary: unchanged accepted files have no delta,
//! and only an acknowledged root can be used as the base.
use crate::cst_store::CstStore;
use std::{collections::{BTreeMap, BTreeSet}, io};
use wosy_project::incremental_state::FileRoots;
use wosy_protocol::{source::FileStructure, CstDelta, Identity};
use wosy_syntax::{CanonicalCstRoot, SyntaxKind};

pub struct SourcePlan {
    pub base: Option<Identity>,
    table: BTreeMap<(Identity, String), FileRoots>,
    observed: BTreeSet<(Identity, String)>,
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
        Ok(Self { base, table, observed: BTreeSet::new(), statement_limit, deltas: Vec::new(), edited_files: Vec::new(), removed: Vec::new() })
    }

    /// The caller only parses files whose source bytes changed or were never
    /// observed. Pass the accepted lowered CST from the canonical parser.
    pub fn changed_file(
        &mut self, store: &CstStore, package: Identity, cst: &CanonicalCstRoot,
    ) -> io::Result<()> {
        let path = cst.source.path.clone();
        if !self.observed.insert((package, path.clone())) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "file observed twice in one revision"));
        }
        let statements = i64::try_from(cst.root.descendants().filter(|node|
            matches!(node.kind(), SyntaxKind::Item | SyntaxKind::BlockItem)).count())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "statement count exceeds range"))?;
        self.check_limit(&path, statements)?;
        let current = FileStructure::from_lowered(&cst.snapshot().root)?;
        let previous = self.table.remove(&(package, path.clone()));
        if previous.as_ref().is_some_and(|old|
            Identity(old.executable) == current.executable && Identity(old.annotations) == current.annotations)
        {
            return Ok(());
        }
        let previous = previous.map(|file| FileStructure::from_cached_roots(
            Identity(file.executable), Identity(file.annotations), |id| store.get(id))).transpose()?;
        let delta = current.delta(package, path.clone(), previous.as_ref())?;
        store.remember_delta(&delta)?;
        self.edited_files.push(FileRoots {
            package: package.0,
            path,
            executable: current.executable.0,
            annotations: current.annotations.0,
            statements,
        });
        self.deltas.push(delta);
        Ok(())
    }

    /// An unchanged file is retained without opening its CST or reparsing.
    pub fn unchanged_file(&mut self, package: Identity, path: &str) -> io::Result<()> {
        if !self.observed.insert((package, path.to_owned())) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "file observed twice in one revision"));
        }
        let row = self.table.remove(&(package, path.to_owned())).ok_or_else(||
            io::Error::new(io::ErrorKind::InvalidData, "unchanged file absent from the acknowledged root"))?;
        self.check_limit(path, row.statements)
    }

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
