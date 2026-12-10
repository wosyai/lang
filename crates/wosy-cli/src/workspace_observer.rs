//! Observe selected workspace/dependency sources and parse only changed
//! inputs. The resolver supplies source bytes and immutable configuration;
//! the daemon is never asked to read these paths or reinterpret parser state.
use crate::{cst_store::CstStore, incremental_session::RequestedRevision, source_plan::SourcePlan};
use std::{collections::BTreeMap, fmt, io};
use wosy_project::incremental_state::{ClientState, SourceRoots};
use wosy_protocol::{GitSource, Identity, Projection, WorkspaceRevision};
use wosy_syntax::{SourceIdentity, SyntaxError};

pub struct Inputs {
    pub git: Option<GitSource>,
    pub project_config: Identity,
    pub dependencies: Identity,
    pub grammar: Identity,
    pub lowering: Identity,
    pub profile: Identity,
    pub statement_limit: i64,
}

pub struct SelectedFile {
    pub package: Identity,
    pub project_name: String,
    pub package_name: String,
    pub path: String,
    pub text: String,
    pub comment_categories: Vec<String>,
}

#[derive(Debug)]
pub enum ObservationError {
    State(wosy_project::incremental_state::Error),
    Io(io::Error),
    Parse { source: SourceIdentity, diagnostics: Vec<SyntaxError> },
}

impl From<wosy_project::incremental_state::Error> for ObservationError {
    fn from(error: wosy_project::incremental_state::Error) -> Self { Self::State(error) }
}
impl From<io::Error> for ObservationError {
    fn from(error: io::Error) -> Self { Self::Io(error) }
}
impl fmt::Display for ObservationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::State(error) => error.fmt(f),
            Self::Io(error) => error.fmt(f),
            Self::Parse { source, diagnostics } =>
                write!(f, "{}: {} source syntax diagnostics", source.path, diagnostics.len()),
        }
    }
}
impl std::error::Error for ObservationError {}

pub struct Observation {
    pub request: RequestedRevision,
    pub parsed: usize,
    pub reused: usize,
}

/// Only the resolver sets this file set and input configuration. The
/// package/Git resolver still owns source selection, dependency pins and
/// overlays. This calls the real base CST parser, not a second grammar.
pub fn observe_base_sources(
    state: &mut ClientState,
    cst_store: &CstStore,
    worktree: &str,
    inputs: Inputs,
    projection: Projection,
    files: impl IntoIterator<Item = SelectedFile>,
) -> Result<Observation, ObservationError> {
    let base = state.current(worktree)?.and_then(|revision| revision.delta_base);
    let catalog = if let Some(root) = base { state.accepted_files(worktree, root)? } else { Vec::new() };
    let pending: BTreeMap<_, _> = state.observed_files(worktree)?.into_iter().map(|file|
        ((Identity(file.package), file.path.clone()), file)).collect();
    let limit = if projection == Projection::Parse { i64::MAX } else { inputs.statement_limit };
    let mut source = SourcePlan::new(base.map(Identity), catalog, limit)?;
    let mut parsed = 0;
    let mut reused = 0;
    for file in files {
        let digest = blake3::hash(file.text.as_bytes());
        let context = syntax_context(&inputs, &file.comment_categories);
        let raw = Identity(*digest.as_bytes());
        if source.accept_if_unchanged(file.package, &file.path, raw, context)? {
            reused += 1;
            continue;
        }
        if let Some(saved) = pending.get(&(file.package, file.path.clone())).filter(|saved|
            saved.raw_content == raw.0 && saved.syntax_context == context.0)
        {
            if source.use_staged_file(cst_store, saved)? {
                reused += 1;
                continue;
            }
        }
        let provenance = SourceIdentity::new(
            file.project_name, file.package_name, file.path, digest.to_hex().to_string(),
        );
        let parse = wosy_syntax::parse(provenance.clone(), file.text, &file.comment_categories);
        if !parse.errors.is_empty() {
            return Err(ObservationError::Parse { source: provenance, diagnostics: parse.errors });
        }
        source.changed_file(cst_store, file.package, raw, context, parse.canonical_cst())?;
        parsed += 1;
    }
    let source = source.complete();
    let observed = workspace_roots(&inputs, &source)?;
    let local = state.observe(worktree, observed)?;
    if !state.stage_observed_files(worktree, &local, source.selected_files())? {
        return Err(io::Error::new(io::ErrorKind::Interrupted, "a newer revision replaced this observation").into());
    }
    if local.delta_base != base {
        return Err(io::Error::new(io::ErrorKind::Interrupted, "a newer acknowledgement changed the observed CST base").into());
    }
    let wire = WorkspaceRevision {
        event: Identity(local.event_id()),
        executable_inputs: Identity(local.roots.input),
        git: inputs.git, project_config: inputs.project_config, dependencies: inputs.dependencies,
        grammar: inputs.grammar, lowering: inputs.lowering, profile: inputs.profile,
    };
    Ok(Observation { request: RequestedRevision { wire, local, source, projection }, parsed, reused })
}

fn sized(hash: &mut blake3::Hasher, bytes: &[u8]) {
    hash.update(&(bytes.len() as u64).to_be_bytes());
    hash.update(bytes);
}

fn syntax_context(inputs: &Inputs, categories: &[String]) -> Identity {
    let mut hash = blake3::Hasher::new_derive_key("Wosy local parser and lowering context v1");
    hash.update(&inputs.grammar.0);
    hash.update(&inputs.lowering.0);
    for category in categories { sized(&mut hash, category.as_bytes()); }
    Identity(*hash.finalize().as_bytes())
}

fn workspace_roots(inputs: &Inputs, source: &SourcePlan) -> io::Result<SourceRoots> {
    let mut observed = blake3::Hasher::new_derive_key("Wosy observed workspace inputs v1");
    let mut executable = blake3::Hasher::new_derive_key("Wosy local executable CST catalog v1");
    let mut annotations = blake3::Hasher::new_derive_key("Wosy local annotation CST catalog v1");
    for id in [inputs.project_config, inputs.dependencies, inputs.grammar, inputs.lowering, inputs.profile] {
        observed.update(&id.0);
    }
    sized(&mut observed, &serde_json::to_vec(&inputs.git).map_err(io::Error::other)?);
    observed.update(&inputs.statement_limit.to_be_bytes());
    for file in source.selected_files() {
        for hash in [&mut observed, &mut executable, &mut annotations] {
            hash.update(&file.package);
            sized(hash, file.path.as_bytes());
        }
        observed.update(&file.raw_content);
        observed.update(&file.syntax_context);
        executable.update(&file.executable);
        annotations.update(&file.annotations);
    }
    Ok(SourceRoots {
        input: *observed.finalize().as_bytes(),
        executable: *executable.finalize().as_bytes(),
        annotations: *annotations.finalize().as_bytes(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unacknowledged_cst_survives_client_restart_without_reparsing() {
        let directory = std::env::temp_dir().join(format!("wosy-observer-{}", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        struct Remove(std::path::PathBuf);
        impl Drop for Remove { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
        let _remove = Remove(directory.clone());
        let inputs = || Inputs {
            git: None,
            project_config: Identity([1; 32]),
            dependencies: Identity([2; 32]),
            grammar: Identity([3; 32]),
            lowering: Identity([4; 32]),
            profile: Identity([5; 32]),
            statement_limit: 1000,
        };
        let file = || SelectedFile {
            package: Identity([6; 32]),
            project_name: "fixture".into(),
            package_name: "main".into(),
            path: "main.w".into(),
            text: "%%start\nu8 value = 7;\n%%end\n".into(),
            comment_categories: vec![],
        };
        let mut state = ClientState::open(&directory).unwrap();
        let cst = CstStore::open(&directory).unwrap();
        let first = observe_base_sources(
            &mut state, &cst, "fixture", inputs(), Projection::Build, [file()],
        ).unwrap();
        assert_eq!((first.parsed, first.reused), (1, 0));
        assert!(first.request.local.delta_base.is_none());
        drop(state);

        let mut state = ClientState::open(&directory).unwrap();
        let second = observe_base_sources(
            &mut state, &cst, "fixture", inputs(), Projection::Build, [file()],
        ).unwrap();
        assert_eq!((second.parsed, second.reused), (0, 1));
        assert_eq!(second.request.local.event_id(), first.request.local.event_id());
        assert_eq!(second.request.source.deltas, first.request.source.deltas);
    }
}
