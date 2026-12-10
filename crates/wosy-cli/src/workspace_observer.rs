//! Observe selected workspace/dependency sources and parse only changed
//! inputs. The resolver supplies source bytes and immutable configuration;
//! the daemon is never asked to read these paths or reinterpret parser state.
use crate::{cst_store::CstStore, incremental_session::RequestedRevision, source_plan::SourcePlan};
use std::{collections::BTreeMap, fmt, io};
use wosy_project::incremental_state::{ClientState, SourceRoots};
use wosy_protocol::{CommandTarget, GitSource, Identity, Projection, WorkspaceRevision};
use wosy_syntax::{SourceIdentity, SyntaxError};

pub struct Inputs {
    pub git: Option<GitSource>,
    pub project_config: Identity,
    pub dependencies: Identity,
    pub grammar: Identity,
    pub lowering: Identity,
    pub profile: Identity,
    pub target: Option<CommandTarget>,
    pub statement_limit: i64,
    pub parameter_overrides: BTreeMap<String, String>,
}

pub struct SelectedFile {
    pub package: Identity,
    pub project_name: String,
    pub package_name: String,
    pub path: String,
    pub text: String,
    pub comment_categories: Vec<String>,
}

pub(crate) struct ObservedSource {
    pub file: SelectedFile,
    /// A freshly parsed root used during namespace discovery. No second
    /// parser invocation is needed to build its CST delta afterward.
    pub parsed: Option<wosy_syntax::CanonicalCstRoot>,
    pub stamp: Option<(Identity, Identity)>,
}

#[derive(Debug)]
pub enum ObservationError {
    State(wosy_project::incremental_state::Error),
    Io(io::Error),
    Superseded,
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
            Self::Superseded => write!(f, "a concurrent revision or acknowledgement replaced the CST observation"),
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
    observe_canonical_sources(state, cst_store, worktree, inputs, projection,
        files.into_iter().map(|file| ObservedSource { file, parsed: None, stamp: None }))
}

pub(crate) fn observe_canonical_sources(
    state: &mut ClientState,
    cst_store: &CstStore,
    worktree: &str,
    inputs: Inputs,
    projection: Projection,
    files: impl IntoIterator<Item = ObservedSource>,
) -> Result<Observation, ObservationError> {
    let mut selected = BTreeMap::new();
    for observed in files {
        let (raw, context) = observed.stamp.unwrap_or_else(|| file_context(&inputs, &observed.file));
        let key = (observed.file.package, observed.file.path.clone());
        if selected.insert(key, (observed, raw, context)).is_some() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "resolver supplied one file twice").into());
        }
    }
    let input = raw_input(&inputs, &selected)?;
    let mut local = state.begin_cst_observation(worktree, input)?;
    let base = local.delta_base;
    let catalog = if let Some(root) = base { state.accepted_files(worktree, root)? } else { Vec::new() };
    let pending: BTreeMap<_, _> = state.observed_files(worktree)?.into_iter().map(|file|
        ((Identity(file.package), file.path.clone()), file)).collect();
    let limit = if projection == Projection::Parse { i64::MAX } else { inputs.statement_limit };
    let mut source = SourcePlan::new(base.map(Identity), catalog, limit)?;
    let mut parsed = 0;
    let mut reused = 0;
    for (ObservedSource { file, parsed: prepared, .. }, raw, context) in selected.into_values() {
        let parsed_earlier = prepared.is_some();
        parsed += usize::from(parsed_earlier);
        if source.accept_if_unchanged(file.package, &file.path, raw, context)? {
            if !parsed_earlier { reused += 1; }
            continue;
        }
        if let Some(saved) = pending.get(&(file.package, file.path.clone())).filter(|saved|
            saved.raw_content == raw.0 && saved.syntax_context == context.0)
        {
            if source.use_staged_file(cst_store, saved)? {
                if !parsed_earlier { reused += 1; }
                continue;
            }
        }
        if let Some(saved) = cst_store.structure_for(file.package, &file.path, raw, context)? {
            if source.use_staged_file(cst_store, &saved)? {
                if !parsed_earlier { reused += 1; }
                continue;
            }
        }
        let provenance = SourceIdentity::new(
            file.project_name, file.package_name, file.path, blake3::Hash::from_bytes(raw.0).to_hex().to_string(),
        );
        let canonical = if let Some(cst) = prepared {
            if cst.source != provenance {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "preparsed namespace source differs from selected revision").into());
            }
            cst
        } else {
            let parse = wosy_syntax::parse(provenance.clone(), file.text, &file.comment_categories);
            if !parse.errors.is_empty() {
                return Err(ObservationError::Parse { source: provenance, diagnostics: parse.errors });
            }
            parsed += 1;
            parse.canonical_cst().clone()
        };
        source.changed_file(cst_store, file.package, raw, context, &canonical)?;
    }
    let source = source.complete();
    local.roots = workspace_roots(input, &source);
    for file in &source.edited_files { cst_store.remember_structure(file)?; }
    if !state.stage_observed_files(worktree, &local, source.selected_files())? {
        return Err(ObservationError::Superseded);
    }
    let wire = WorkspaceRevision {
        event: Identity(local.event_id()),
        previous_observation: local.previous_observation().map(Identity),
        executable_inputs: Identity(local.roots.input),
        git: inputs.git, project_config: inputs.project_config, dependencies: inputs.dependencies,
        grammar: inputs.grammar, lowering: inputs.lowering, profile: inputs.profile, target: inputs.target,
        parameter_overrides: inputs.parameter_overrides,
    };
    Ok(Observation { request: RequestedRevision { wire, local, source, projection }, parsed, reused })
}

fn sized(hash: &mut blake3::Hasher, bytes: &[u8]) {
    hash.update(&(bytes.len() as u64).to_be_bytes());
    hash.update(bytes);
}

pub(crate) fn file_context(inputs: &Inputs, file: &SelectedFile) -> (Identity, Identity) {
    (Identity(*blake3::hash(file.text.as_bytes()).as_bytes()), syntax_context(inputs, &file.comment_categories))
}

fn syntax_context(inputs: &Inputs, categories: &[String]) -> Identity {
    let mut hash = blake3::Hasher::new_derive_key("Wosy local parser and lowering context v1");
    hash.update(&inputs.grammar.0);
    hash.update(&inputs.lowering.0);
    for category in categories { sized(&mut hash, category.as_bytes()); }
    Identity(*hash.finalize().as_bytes())
}

fn raw_input(
    inputs: &Inputs, selected: &BTreeMap<(Identity, String), (ObservedSource, Identity, Identity)>,
) -> io::Result<[u8; 32]> {
    let mut observed = blake3::Hasher::new_derive_key("Wosy observed workspace inputs v1");
    for id in [inputs.project_config, inputs.dependencies, inputs.grammar, inputs.lowering, inputs.profile] {
        observed.update(&id.0);
    }
    sized(&mut observed, &serde_json::to_vec(&inputs.target).map_err(io::Error::other)?);
    sized(&mut observed, &serde_json::to_vec(&inputs.git).map_err(io::Error::other)?);
    observed.update(&inputs.statement_limit.to_be_bytes());
    sized(&mut observed, &serde_json::to_vec(&inputs.parameter_overrides).map_err(io::Error::other)?);
    for ((package, path), (_, bytes, context)) in selected {
        observed.update(&package.0);
        sized(&mut observed, path.as_bytes());
        observed.update(&bytes.0);
        observed.update(&context.0);
    }
    Ok(*observed.finalize().as_bytes())
}

fn workspace_roots(input: [u8; 32], source: &SourcePlan) -> SourceRoots {
    let mut executable = blake3::Hasher::new_derive_key("Wosy local executable CST catalog v1");
    let mut annotations = blake3::Hasher::new_derive_key("Wosy local annotation CST catalog v1");
    for file in source.selected_files() {
        for hash in [&mut executable, &mut annotations] {
            hash.update(&file.package);
            sized(hash, file.path.as_bytes());
        }
        executable.update(&file.executable);
        annotations.update(&file.annotations);
    }
    SourceRoots {
        input,
        executable: *executable.finalize().as_bytes(),
        annotations: *annotations.finalize().as_bytes(),
    }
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
            statement_limit: 1000, parameter_overrides: BTreeMap::new(),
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
        let mut invalid = file();
        invalid.text = "%%start\n: : :\n%%end".into();
        assert!(matches!(observe_base_sources(
            &mut state, &cst, "fixture", inputs(), Projection::Build, [invalid],
        ), Err(ObservationError::Parse { .. })));
        let invalid_event = state.current("fixture").unwrap().unwrap().event_id();
        assert_ne!(invalid_event, first.request.local.event_id());

        let restored = observe_base_sources(
            &mut state, &cst, "fixture", inputs(), Projection::Build, [file()],
        ).unwrap();
        assert_eq!((restored.parsed, restored.reused), (0, 1));
        assert_ne!(restored.request.wire.event, first.request.wire.event);
        assert_eq!(restored.request.wire.previous_observation, Some(Identity(invalid_event)));
        assert_eq!(restored.request.local.roots.executable, first.request.local.roots.executable);
    }
}
