//! Opt-in producer of a closed fragment, not an evaluator runner.
use crate::{
    artifact_inputs::project_configuration_identity,
    project_sources::{self, Error as SourceError},
};
use std::{ffi::OsStr, fs, io::{self, Write}, path::{Path, PathBuf}};
use wosy_compiler::{
    derive_closed_comptime_fragment, parse_source_with_snapshot, ClosedComptimeFragment,
    ClosedComptimeRejection, ComptimeParameter, Diagnostic, ScalarTargetLayout,
};
#[cfg(target_os = "linux")]
use wosy_compiler::{derive_forwarded_pair_startup_comptime_plan, ForwardedPairStartupComptimePlan};
use wosy_project::{
    declared_comptime_parameters, ContentRevision, DeclaredComptimeParameter, ObservedClosedComptimeProfile,
    ProjectConfiguration, ProjectContext, SelectedComptimeTools,
};
use wosy_syntax::{FreshParseResult, SourceIdentity};

#[cfg(target_os = "linux")]
mod provision;
#[cfg(target_os = "linux")]
pub use provision::{ClosedComptimeModuleObservation, ProvisionedClosedComptime,
    ProvisionedWasip1Comptime, Wasip1ComptimeModuleObservation};
#[cfg(target_os = "linux")]
mod wasip1_pair;
#[cfg(target_os = "linux")]
pub(crate) use wasip1_pair::{execute_selected_closed_wasip1, execute_selected_concrete_wasip1};
#[cfg(target_os = "linux")]
pub use wasip1_pair::{PendingPairWasip1Occurrence, PendingPairWasip1Readback, PendingPairWasip1ReadbackError,
    StagedPendingPairWasip1, StagedPendingPairWasip1Evaluator, StagedWasip1ToolPair};
#[cfg(target_os = "linux")]
pub(crate) use wasip1_pair::execute_selected_pair_wasip1;
#[cfg(target_os = "linux")]
mod stdout;
#[cfg(target_os = "linux")]
pub use stdout::{
    prepare_project_comptime_stdout, prepare_project_comptime_stdout_evaluator,
    prepare_project_comptime_wasip1_stdout_evaluator, ComptimeReadbackError,
    ProjectComptimeStdout, ProjectComptimeStdoutEvaluator, TypedComptimeStdoutEvidence,
};

#[derive(Debug)]
pub enum ClosedComptimePlanError {
    Project(String),
    Parse(Vec<Diagnostic>),
    ImportsUnsupported,
    Fragment(ClosedComptimeRejection),
}

impl From<String> for ClosedComptimePlanError {
    fn from(message: String) -> Self { Self::Project(message) }
}

/// Select the actual consumer target and its authored parameter table once.
/// The test/opt-in evaluator layout is separate from the artifact's runtime
/// profile. This operation does not resolve evaluator identity, launch
/// either configured tool, or write source/cache/artifact files.
pub fn plan_closed_comptime_fragment(
    root: &Path, target: &str, profile: &str, id: &str, evaluator_layout: ScalarTargetLayout,
) -> Result<ClosedComptimeFragment, ClosedComptimePlanError> {
    Ok(observe(root, target, profile, id, evaluator_layout, false)?.fragment)
}

/// Inspection of the current ordinary project selection. The typed source
/// occurrences belong to the one observed source, not a retained lease.
#[cfg(target_os = "linux")]
pub struct ProjectForwardedPairStartupComptimePlan {
    target: String,
    profile: String,
    plan: ForwardedPairStartupComptimePlan,
}

#[cfg(target_os = "linux")]
impl ProjectForwardedPairStartupComptimePlan {
    pub fn target(&self) -> &str { &self.target }
    pub fn profile(&self) -> &str { &self.profile }
    pub fn plan(&self) -> &ForwardedPairStartupComptimePlan { &self.plan }
}

/// Read the selected singleton entry and derive its exact one-hop pair
/// forwarding plan in memory. No tool selection, output, or execution.
/// Linux provides the bounded regular-file opener used by this preview.
#[cfg(target_os = "linux")]
pub fn plan_forwarded_pair_comptime_startup(
    root: &Path, target: &str, profile: &str, id: &str, evaluator_layout: ScalarTargetLayout,
) -> Result<ProjectForwardedPairStartupComptimePlan, ClosedComptimePlanError> {
    let root = root.canonicalize().map_err(|error| error.to_string())?;
    let (configuration, document) = ProjectConfiguration::load_with_manifest(&root)?;
    let project = ProjectContext::from_manifest(&root, target, document.as_table())?;
    if !configuration.targets.get(target).is_some_and(|configured| configured.profiles.contains_key(profile)) {
        return Err(ClosedComptimePlanError::Project(format!("target {target} profile {profile} is missing")));
    }
    let entry = load_single_entry(&root, &project, &configuration, |path, opened| {
        project_sources::read_regular_source(path, opened, None)
            .map_err(ClosedComptimePlanError::Project)
    })?;
    let plan = derive_forwarded_pair_startup_comptime_plan(&entry, id, evaluator_layout)
        .map_err(ClosedComptimePlanError::Fragment)?;
    Ok(ProjectForwardedPairStartupComptimePlan { target: target.into(), profile: profile.into(), plan })
}

/// One explicit local observation binding selected configuration and source
/// to the compiler's closed IR. No format for a comptime manifest or result
/// is defined here, and the literal process plans grant no launch authority.
pub struct ClosedComptimeStaging {
    fragment: ClosedComptimeFragment,
    selected: StagingSelection,
}

struct StagingSelection {
    workspace: PathBuf,
    configuration_identity: String,
    tools: SelectedComptimeTools,
}

struct FragmentObservation {
    fragment: ClosedComptimeFragment,
    staging: Option<StagingSelection>,
}

pub fn plan_closed_comptime_staging(
    root: &Path, target: &str, profile: &str, id: &str, evaluator_layout: ScalarTargetLayout,
) -> Result<ClosedComptimeStaging, ClosedComptimePlanError> {
    let observation = observe(root, target, profile, id, evaluator_layout, true)?;
    Ok(ClosedComptimeStaging { fragment: observation.fragment, selected: observation.staging.expect("staging was selected") })
}

fn observe(
    root: &Path, target: &str, profile: &str, id: &str, evaluator_layout: ScalarTargetLayout, staging: bool,
) -> Result<FragmentObservation, ClosedComptimePlanError> {
    let root = root.canonicalize().map_err(|error| error.to_string())?;
    let (configuration, document) = ProjectConfiguration::load_with_manifest(&root)?;
    let project = ProjectContext::from_manifest(&root, target, document.as_table())?;
    let stage_profile = if staging {
        Some(ObservedClosedComptimeProfile::select(
            &configuration, &document, target, profile, &project.package, id,
        )?)
    } else { None };
    let preview_parameters;
    let parameters = match &stage_profile {
        Some(selected) => selected.parameters(),
        None => {
            preview_parameters = declared_comptime_parameters(&configuration, &document, target, profile)?;
            &preview_parameters
        }
    };
    let entry = load_single_entry(&root, &project, &configuration, |path, opened| {
        project_sources::read_source(path, opened).map_err(ClosedComptimePlanError::Project)
    })?;
    let fragment = derive_closed_comptime_fragment(&entry, id, evaluator_layout, |name| {
        parameters.get(name).copied().map(compiler_parameter)
    }).map_err(ClosedComptimePlanError::Fragment)?;
    let staging = if let Some(profile) = stage_profile {
        let configuration_identity = project_configuration_identity(document.raw().as_bytes(), &configuration)?;
        Some(StagingSelection { workspace: root, configuration_identity, tools: profile.into_tools() })
    } else { None };
    Ok(FragmentObservation { fragment, staging })
}

fn load_single_entry(
    root: &Path, project: &ProjectContext, configuration: &ProjectConfiguration,
    read: impl FnMut(&Path, Option<fs::File>) -> Result<(ContentRevision, String), ClosedComptimePlanError>,
) -> Result<FreshParseResult, ClosedComptimePlanError> {
    let mut entry = None;
    project_sources::load_with_reader(root, project, configuration, read,
        |source, revision, text| {
            let path = source.path.as_path().to_str().ok_or("source path is not UTF-8").map_err(str::to_owned)?;
            let identity = SourceIdentity::new(source.project.clone(), source.package.clone(),
                path.into(), revision.0.clone());
            let (fresh, diagnostics) = parse_source_with_snapshot(identity, text, &project.comment_categories);
            if !diagnostics.is_empty() { return Err(ClosedComptimePlanError::Parse(diagnostics)); }
            let imports = wosy_protocol::imports_from_cst(&fresh.result().canonical_cst().root)?;
            if !imports.is_empty() { return Err(ClosedComptimePlanError::ImportsUnsupported); }
            entry = Some(fresh);
            Ok(imports)
        },
    ).map_err(|error| match error {
        SourceError::Observe(error) => error,
        SourceError::Graph(error) => ClosedComptimePlanError::Project(format!("{error:?}")),
    })?;
    entry.ok_or_else(|| ClosedComptimePlanError::Project("target has no entry".into()))
}

pub(crate) fn compiler_parameter(value: DeclaredComptimeParameter) -> ComptimeParameter {
    match value {
        DeclaredComptimeParameter::Integer(value) => ComptimeParameter::Integer(value),
        DeclaredComptimeParameter::Boolean(value) => ComptimeParameter::Boolean(value),
        DeclaredComptimeParameter::Other => ComptimeParameter::UnsupportedValue,
    }
}

/// Paths describe the caller-owned staging area and are never opened here.
pub struct ClosedComptimePaths<'a> {
    pub evaluator_ir: &'a Path,
    pub output_dir: &'a Path,
    pub manifest: &'a Path,
}

/// A shell-free, literal description of the already selected declaration.
pub struct ClosedComptimeInvocation<'a> {
    pub executable: &'a OsStr,
    pub working_directory: &'a Path,
    pub arguments: Vec<&'a OsStr>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct StagedEvaluatorIr {
    pub bytes: usize,
    pub blake3: blake3::Hash,
}

impl ClosedComptimeStaging {
    pub fn fragment(&self) -> &ClosedComptimeFragment { &self.fragment }
    pub fn tools(&self) -> &SelectedComptimeTools { &self.selected.tools }
    pub fn configuration_identity(&self) -> &str { &self.selected.configuration_identity }

    pub fn builder<'a>(&'a self, paths: ClosedComptimePaths<'a>) -> ClosedComptimeInvocation<'a> {
        selected_builder_invocation(&self.selected.workspace, self.tools(), paths)
    }

    pub fn runner<'a>(&'a self, manifest: &'a Path) -> ClosedComptimeInvocation<'a> {
        selected_runner_invocation(&self.selected.workspace, self.tools(), manifest)
    }

    /// Stream the ordinary compiler IR exactly once to a caller-owned sink.
    /// Failed writes have no receipt; the caller owns any partial scratch
    /// output. The byte bound is egress only, not total compiler memory.
    pub fn write_evaluator_ir(&self, output: &mut impl Write, max_bytes: usize) -> io::Result<StagedEvaluatorIr> {
        write_compiler_evaluator_ir(&self.fragment, output, max_bytes)
    }
}

fn selected_builder_invocation<'a>(
    project: &'a Path, tools: &'a SelectedComptimeTools, paths: ClosedComptimePaths<'a>,
) -> ClosedComptimeInvocation<'a> {
    let (_, builder) = tools.builder();
    literal_invocation(project, &builder.command, &builder.args, [paths.evaluator_ir, paths.output_dir, paths.manifest])
}

fn selected_runner_invocation<'a>(
    project: &'a Path, tools: &'a SelectedComptimeTools, manifest: &'a Path,
) -> ClosedComptimeInvocation<'a> {
    let (_, runner) = tools.runner();
    literal_invocation(project, &runner.command, &runner.args, [manifest])
}

fn literal_invocation<'a, const N: usize>(
    workspace: &'a Path, command: &'a [String], configured: &'a [String], paths: [&'a Path; N],
) -> ClosedComptimeInvocation<'a> {
    ClosedComptimeInvocation {
        executable: OsStr::new(&command[0]), // the selected declaration has an executable
        working_directory: workspace,
        arguments: command[1..].iter().chain(configured).map(OsStr::new)
            .chain(paths.map(Path::as_os_str)).collect(),
    }
}

pub(crate) fn write_compiler_evaluator_ir(
    fragment: &ClosedComptimeFragment, output: &mut impl Write, max_bytes: usize,
) -> io::Result<StagedEvaluatorIr> {
    write_comptime_partition_ir(fragment.llvm(), output, max_bytes)
}

pub(crate) fn write_comptime_partition_ir(
    partition: &wosy_compiler::LlvmPartition, output: &mut impl Write, max_bytes: usize,
) -> io::Result<StagedEvaluatorIr> {
    let limit = max_bytes;
    let mut writer = EvaluatorWriter { output, remaining: limit, digest: blake3::Hasher::new() };
    partition.write_text(&mut writer)?;
    writer.flush()?;
    Ok(StagedEvaluatorIr { bytes: limit - writer.remaining, blake3: writer.digest.finalize() })
}

struct EvaluatorWriter<'a, W> {
    output: &'a mut W,
    remaining: usize,
    digest: blake3::Hasher,
}

impl<W: Write> Write for EvaluatorWriter<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > self.remaining {
            return Err(io::Error::other("closed comptime evaluator IR exceeds byte budget"));
        }
        let count = self.output.write(bytes)?;
        self.remaining -= count;
        self.digest.update(&bytes[..count]);
        Ok(count)
    }

    fn flush(&mut self) -> io::Result<()> { self.output.flush() }
}
