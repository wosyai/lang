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
use wosy_compiler::{analyze_scalar_build, emit_scalar_build_cli_artifact_llvm, ResolvedStdlibPolicies};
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
    pub stdlib: ResolvedStdlibPolicies<'a>,
    pub patches: Vec<NodeId>,
    pub comptime_values: NodeId,
    pub build_inputs: NodeId,
    pub parameters: BTreeMap<String, String>,
    pub maximum_ir_bytes: u64,
}

pub struct BuildAttempt<'a> {
    pub ready: &'a ReadyProjection,
    pub grant: LeaseGrant,
    pub claim: JobClaim,
    pub now_unix_millis: u64,
    pub producer: [u8; 32],
}

pub async fn complete(
    store: &GraphStore,
    cas: &CasStore,
    prepared: &PreparedRevision,
    attempt: BuildAttempt<'_>,
    variants: Vec<Variant<'_>>,
    contextual_nodes: Vec<Node>,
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
    let typed = prepared.typed().map_err(|_| Error::Invalid("retained Prepare could not be reconstructed"))?;
    let validation = analyze_scalar_build(typed);
    let diagnostics: Vec<_> = validation.diagnostics().iter().cloned().map(compiler_diagnostic).collect();
    let outcome = if diagnostics.is_empty() { Outcome::Accepted } else { Outcome::Rejected };

    let mut artifacts = Vec::new();
    let mut leases = Vec::new();
    let mut evidence = Vec::new();
    let mut nodes = Vec::new();
    if outcome == Outcome::Accepted {
        if variants.is_empty() { return Err(Error::Invalid("Build resolved no artifact variants")); }
        nodes.extend(contextual_nodes);
        for variant in variants {
            if typed.project().modules.iter().any(|module| module.target_layout != variant.target_layout) {
                return Err(Error::Invalid("artifact must use the Prepare of its own target layout"));
            }
            let llvm = emit_scalar_build_cli_artifact_llvm(
                &validation, typed.project().modules.len() == 1, variant.root_exports, variant.stdlib,
            ).map_err(io::Error::other)?;
            let uploaded = cas.import_generated(variant.maximum_ir_bytes,
                |mut output| llvm.write_text(&mut output))?;
            let partition = Partition {
                producer: attempt.producer, total_bytes: uploaded.total_bytes(), blob: uploaded.id(),
            }.graph_node([prepare, variant.comptime_values, variant.build_inputs])?;
            let selection = ArtifactInputs {
                package: variant.package, artifact: variant.artifact, profile: variant.profile, target: variant.target,
                backend: variant.backend, output: variant.output, producer: attempt.producer,
                compiler_rules: variant.compiler_rules, builder: variant.builder,
                builder_arguments: variant.builder_arguments, source: variant.source,
                dependencies: variant.dependencies, patches: variant.patches,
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
    let root = publication.complete(store, attempt.ready, attempt.grant, attempt.claim, attempt.now_unix_millis).await?;
    drop(leases);
    Ok(ProjectionResult {
        root, outcome, diagnostics: record.diagnostics, witness: None,
        artifacts: record.artifacts.into_iter().map(|selection| Artifact {
            variant: selection.variant, key: selection.key, codegen: selection.codegen,
            partition: selection.partition, build_ir: None,
        }).collect(),
    })
}
