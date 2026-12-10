//! Production Build producer over the real compiler Prepare. This leaves
//! all ownership decisions in the compiler's canonical Build validation.
use crate::{
    artifact::ArtifactInputs,
    graph::{CasStore, Error, GraphStore, JobClaim, LeaseGrant, Node, NodeId, RootKind},
    partition::Partition,
    prepare::{compiler_diagnostic, PreparedRevision},
    projection::{ArtifactSelection, BuildRecord, ProjectionPublication, ReadyProjection},
    session::ProjectionResult,
};
use std::{collections::BTreeMap, io};
use wosy_compiler::{analyze_scalar_build, emit_scalar_build_cli_artifact_llvm, ResolvedStdlibPolicies, StdlibPolicySource};
use wosy_protocol::{Artifact, Identity, Outcome, Projection};
use wosy_syntax::SourceIdentity;

/// Resolved variant and its actual compile-time/mounted inputs. The trusted
/// resolver, not client protocol messages, chooses these dependencies.
pub struct Variant<'a> {
    pub package: [u8; 32],
    pub source: NodeId,
    pub dependencies: NodeId,
    /// Profile-specific layout selected by the resolver before Prepare.
    pub target_layout: wosy_compiler::ScalarTargetLayout,
    pub artifact: String,
    pub profile: String,
    pub target: String,
    pub backend: String,
    pub output: String,
    pub compiler_rules: [u8; 32],
    pub builder: [u8; 32],
    pub builder_arguments: Vec<String>,
    pub root_exports: Option<(&'a SourceIdentity, &'a BTreeMap<String, String>)>,
    pub stdlib: PolicySources,
    pub patches: Vec<NodeId>,
    pub comptime_values: NodeId,
    pub build_inputs: NodeId,
    pub parameters: BTreeMap<String, String>,
    pub maximum_ir_bytes: u64,
}

/// Provenance of std policy modules from the same accepted source tree as
/// Build. Neither embedded text nor a second parser is used for these files.
pub struct PolicySources {
    source_tree: NodeId,
    dependencies: NodeId,
    checked_access: Option<(NodeId, StdlibPolicySource)>,
    integer_modes: Option<(NodeId, StdlibPolicySource)>,
}

impl PolicySources {
    pub fn resolve(
        selected: &crate::graph::GraphRead<'_>, packages: &wosy_project::NamespacePackages<'_>,
        root_project: &str, package_sources: &BTreeMap<(String, String), Identity>,
    ) -> Result<Self, Error> {
        use wosy_project::compilation_selection::{CHECKED_ACCESS_POLICY, INTEGER_MODES_POLICY};
        let snapshot = selected.selected_snapshot()?;
        let component = |kind| snapshot.roots.get(&kind).copied()
            .ok_or(Error::Invalid("std policy source lacks workspace provenance"));
        let pick = |path: &str| -> Result<_, Error> {
            let path = wosy_project::PackageRelativePath::source_file(path.into())
                .map_err(io::Error::other)?;
            let Some(route) = packages.resolve("std", &path) else { return Ok(None); };
            let project = route.dependency.map_or(root_project, |dependency| &dependency.identity.project);
            let key = (project.to_owned(), route.package.to_owned());
            let package = *package_sources.get(&key)
                .ok_or(Error::Invalid("resolved std package is not registered in the source catalog"))?;
            let source_path = route.path.as_path().to_str()
                .ok_or(Error::Invalid("std policy path is not portable UTF-8"))?.replace('\\', "/");
            let Some(file) = selected.selected_file(package, &source_path)? else { return Ok(None); };
            let provenance = file.executable_provenance(key.0, key.1);
            Ok(Some((file.executable_file(), StdlibPolicySource::from_canonical(file.canonical_cst(provenance, false)?))))
        };
        Ok(Self {
            source_tree: component(RootKind::ExecutableSource)?,
            dependencies: component(RootKind::Dependencies)?,
            checked_access: pick(CHECKED_ACCESS_POLICY)?,
            integer_modes: pick(INTEGER_MODES_POLICY)?,
        })
    }

    pub(crate) fn fork_emission(&self) -> Self {
        let fork = |policy: &(NodeId, StdlibPolicySource)| (policy.0, policy.1.fork_emission());
        Self { source_tree: self.source_tree, dependencies: self.dependencies,
            checked_access: self.checked_access.as_ref().map(fork),
            integer_modes: self.integer_modes.as_ref().map(fork) }
    }

    fn compiler(&self) -> ResolvedStdlibPolicies<'_> {
        ResolvedStdlibPolicies {
            checked_access: self.checked_access.as_ref().map(|(_, policy)| policy),
            integer_modes: self.integer_modes.as_ref().map(|(_, policy)| policy),
        }
    }

    fn clear_usage(&self) {
        for (_, policy) in [&self.checked_access, &self.integer_modes].into_iter().flatten() {
            policy.used.store(false, std::sync::atomic::Ordering::Relaxed);
        }
    }

    fn used(&self) -> Vec<NodeId> {
        [&self.checked_access, &self.integer_modes].into_iter().flatten()
            .filter(|(_, policy)| policy.used.load(std::sync::atomic::Ordering::Relaxed))
            .map(|(node, _)| *node).collect()
    }
}

/// Typed observations emitted by the canonical Ownership/Build producer.
/// The nodes and their dependency edges survive even a rejected Build.
pub struct BuildEvidence {
    pub roots: Vec<NodeId>,
    pub nodes: Vec<Node>,
}

pub struct BuildAttempt<'a> {
    pub ready: &'a ReadyProjection,
    pub grant: LeaseGrant,
    pub claim: JobClaim,
    pub now_unix_millis: &'a (dyn Fn() -> Result<u64, Error> + Sync),
    pub producer: [u8; 32],
}

pub async fn complete(
    store: &GraphStore,
    cas: &CasStore,
    prepared: &PreparedRevision,
    attempt: BuildAttempt<'_>,
    variants: Vec<Variant<'_>>,
    contextual_nodes: Vec<Node>,
    observe_validation: impl FnOnce(&wosy_compiler::ScalarBuildValidation<'_>) -> Result<BuildEvidence, Error>,
) -> Result<ProjectionResult, Error> {
    if attempt.ready.projection != Projection::Build {
        return Err(Error::Invalid("Build producer received a non-Build request"));
    }
    cas.check_owner(store)?;
    let snapshot = store.snapshot(attempt.ready.inputs)?
        .ok_or(Error::Invalid("Build inputs were retired before emission"))?;
    let prepared_snapshot = store.snapshot(prepared.snapshot)?
        .ok_or(Error::Invalid("compiler Prepare was retired before emission"))?;
    let component = |role| snapshot.roots.get(&role).copied()
        .ok_or(Error::Invalid("Build input lacks a required typed component"));
    let prepare = component(RootKind::Preparation)?;
    let comptime = component(RootKind::Comptime)?;
    if snapshot.event != prepared_snapshot.event
        || prepared_snapshot.roots.get(&RootKind::Preparation) != Some(&prepare)
    {
        return Err(Error::Invalid("Build inputs refer to a different compiler Prepare"));
    }
    let typed = prepared.typed(store).map_err(|_| Error::Invalid("retained Prepare could not be reconstructed"))?;
    let validation = analyze_scalar_build(typed);
    let diagnostics: Vec<_> = validation.diagnostics().iter().cloned().map(compiler_diagnostic).collect();
    let outcome = if diagnostics.is_empty() { Outcome::Accepted } else { Outcome::Rejected };

    let mut artifacts = Vec::new();
    let mut leases = Vec::new();
    let BuildEvidence { roots: mut evidence, mut nodes } = observe_validation(&validation)?;
    if outcome == Outcome::Accepted {
        if variants.is_empty() { return Err(Error::Invalid("Build resolved no artifact variants")); }
        nodes.extend(contextual_nodes);
        for variant in variants {
            if typed.project().modules.iter().any(|module| module.target_layout != variant.target_layout) {
                return Err(Error::Invalid("artifact must use the Prepare of its own target layout"));
            }
            if variant.stdlib.source_tree != component(RootKind::ExecutableSource)?
                || variant.stdlib.dependencies != component(RootKind::Dependencies)?
            {
                return Err(Error::Invalid("standard-library policy is from a different accepted source graph"));
            }
            variant.stdlib.clear_usage();
            let llvm = emit_scalar_build_cli_artifact_llvm(
                &validation, typed.project().modules.len() == 1, variant.root_exports, variant.stdlib.compiler(),
            ).map_err(io::Error::other)?;
            let policies = variant.stdlib.used();
            let uploaded = cas.import_generated(variant.maximum_ir_bytes,
                |mut output| llvm.write_text(&mut output))?;
            let partition = Partition {
                producer: attempt.producer, total_bytes: uploaded.total_bytes(), blob: uploaded.id(),
            }.graph_node([prepare, variant.comptime_values, variant.build_inputs].into_iter()
                .chain(policies.iter().copied()))?;
            let selection = ArtifactInputs {
                package: variant.package, artifact: variant.artifact, profile: variant.profile, target: variant.target,
                backend: variant.backend, output: variant.output, producer: attempt.producer,
                compiler_rules: variant.compiler_rules, builder: variant.builder,
                builder_arguments: variant.builder_arguments, source: variant.source,
                dependencies: variant.dependencies, patches: variant.patches, policies,
                partitioned_ir: partition.id()?, ir_content: uploaded.id(),
                comptime_values: variant.comptime_values, build_inputs: variant.build_inputs, parameters: variant.parameters,
            };
            let recipe = selection.recipe_node()?;
            artifacts.push(ArtifactSelection {
                recipe: recipe.id()?,
                variant: selection.variant_identity()?, key: Identity(selection.key()?.0),
                codegen: selection.codegen_identity()?, partition: selection.partitioned_ir.wire(),
            });
            evidence.push(partition.id()?);
            evidence.push(recipe.id()?);
            nodes.push(partition);
            nodes.push(recipe);
            leases.push(uploaded);
        }
    }
    let record = BuildRecord { outcome, diagnostics, artifacts };
    let publication = ProjectionPublication::build(
        snapshot, attempt.producer, comptime, &record, evidence, nodes,
    )?;
    let root = publication.complete(store, attempt.ready, attempt.grant, attempt.claim, (attempt.now_unix_millis)()?).await?;
    drop(leases);
    Ok(ProjectionResult {
        root, outcome, diagnostics: record.diagnostics, witness: None,
        artifacts: record.artifacts.into_iter().map(|selection| Artifact {
            variant: selection.variant, key: selection.key, codegen: selection.codegen,
            partition: selection.partition, build_ir: None,
        }).collect(),
    })
}
