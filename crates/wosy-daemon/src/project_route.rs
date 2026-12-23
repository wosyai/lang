//! The daemon uses the existing WOSY namespace rules and DFS. Its source
//! provider is the accepted compiler graph, never a walk of the client disk.
#[cfg(test)]
mod tests;

use crate::{
    graph::Error,
    prepare::{ResolvedRouting, RoutingError, SelectedSource, SourceCatalog},
};
use std::{borrow::Cow, collections::BTreeMap};
use wosy_compiler::{ScalarNamespaceBinding, ScalarPreparationInputs};
use wosy_project::{
    load_reachable_source_graph_from, ByteSpan, ContentRevision, GraphDiagnostic, GraphLoadError, NamespaceEdgeInput,
    NamespacePackages, PackageRelativePath, SourceGraphReadError, SourceIdentity, SourceNodeInput, SourceSpan,
};
use wosy_protocol::{Diagnostic, DiagnosticLabel, Identity, Severity};
use wosy_syntax::{SourceIdentity as CompilerSource, SourceSpan as CompilerSpan};

/// Resolves a command against the authenticated workspace selected by the
/// host. Target names are requests; identities and dependency nodes are
/// independently constructed from the project's ordinary PackageManager.
pub struct CommandPlan {
    selection: wosy_project::compilation_selection::Selection,
    package_sources: BTreeMap<(String, String), Identity>,
    check_namespace_pkgs: Option<BTreeMap<String, wosy_project::ResolvedPackage>>,
}

pub struct ConfiguredParameter<'plan> {
    /// Raw configured value only. The compiler applies its checked context
    /// and source default; the selected runner never guesses a type.
    pub value: Option<&'plan wosy_project::compile_parameters::ConfiguredValue>,
    pub dependency: crate::graph::Node,
}

impl ConfiguredParameter<'_> {
    /// Expose the authored input of this authorized lookup to the integer
    /// consumer. In particular a configured string is not a numeric override.
    pub fn i32_input(&self) -> wosy_compiler::I32ParameterInput<'_> {
        use wosy_compiler::I32ParameterInput as Input;
        use wosy_project::compile_parameters::ConfiguredValue as Value;
        match self.value {
            None => Input::Missing,
            Some(Value::Integer(value)) => Input::Integer(*value),
            Some(Value::Override(raw)) => Input::Override(raw),
            Some(Value::String(_) | Value::Bool(_) | Value::FloatLiteral(_) | Value::Array(_)) =>
                Input::OtherConfiguredType,
        }
    }
}

/// Build inputs established by the actual compiler and client comptime
/// phase. These nodes cannot come directly from a transport message.
pub struct BuildEnvironment<'a> {
    pub compiler_rules: [u8; 32],
    pub build_inputs: crate::graph::Node,
    pub auxiliary_nodes: Vec<crate::graph::Node>,
    pub patches: Vec<crate::graph::NodeId>,
    pub effective_parameters: BTreeMap<String, String>,
    pub reachable_artifacts: std::collections::BTreeSet<String>,
    pub maximum_ir_bytes: u64,
    pub clock: &'a (dyn Fn() -> Result<u64, Error> + Sync),
}

impl CommandPlan {
    /// Only call for the explicitly selected primary artifact flow.
    /// Independent dependency Check uses its own resolved primary target.
    pub fn primary_artifact_name(&self) -> Result<&str, Error> {
        self.selection.primary_artifact_name().map_err(|error| std::io::Error::other(error).into())
    }

    /// Ground the selected logical name in the same admitted configuration
    /// and dependency components as the Check/Build job. The name is not a
    /// WOSY ABI value or a cache key supplied by the host environment.
    pub(crate) fn primary_artifact_evidence(
        &self, selected: &crate::graph::GraphRead<'_>,
    ) -> Result<(&str, crate::graph::Node), Error> {
        use crate::graph::{Edge, EdgeKind, Node, NodeKind, RootKind};
        if !crate::source_revision::matches_resolution(selected, &self.identities())? {
            return Err(Error::ObservationChanged);
        }
        let snapshot = selected.selected_snapshot()?;
        let name = self.primary_artifact_name()?;
        let (package, target, profile) = self.selection.check_dependency.as_ref().map_or(
            (self.selection.local_package, &self.selection.target, &self.selection.profile),
            |dependency| (dependency.package, &dependency.target, &dependency.profile),
        );
        let edges = [RootKind::ProjectConfig, RootKind::Dependencies].into_iter()
            .enumerate().map(|(slot, role)| {
                let to = *snapshot.roots.get(&role).ok_or(Error::Invalid("artifact selection lacks admitted provenance"))?;
                Ok(Edge { kind: EdgeKind::DerivedFrom, slot: slot as u32, to })
            }).collect::<Result<Vec<_>, Error>>()?;
        let fact = Node::new(NodeKind::TargetInput, serde_json::to_vec(&(
            "primary-language-artifact-v1", package, target, profile, name,
        ))?, edges)?;
        Ok((name, fact))
    }

    pub fn load(workspace: &std::path::Path, requested: &crate::prepare::PreparationRequest) -> Result<Self, Error> {
        let target = requested.revision.target.as_ref().ok_or(Error::Invalid("command has no selected target/profile"))?;
        let mut selection = wosy_project::compilation_selection::Selection::load(
            workspace, Some(&target.target), Some(&target.profile), &requested.revision.parameter_overrides,
        ).map_err(std::io::Error::other)?;
        if let Some(dependency) = &target.dependency_check {
            if !matches!(requested.projection, wosy_protocol::Projection::Check(options) if !options.dependencies) {
                return Err(Error::Invalid("independent dependency selector requires a leaf Check"));
            }
            selection = selection.check_dependency(&dependency.binding, dependency.manifest.0)
                .map_err(std::io::Error::other)?.ok_or(Error::ObservationChanged)?;
        }
        let check_namespace_pkgs = selection.check_dependency.as_ref()
            .map(|root| root.namespace_packages(&selection.configuration.resolved_packages))
            .transpose().map_err(std::io::Error::other)?;
        let package_sources = selection.package_sources.iter().map(|(key, value)| (key.clone(), Identity(*value))).collect();
        let plan = Self { selection, package_sources, check_namespace_pkgs };
        let identities = plan.identities();
        if identities.project_config != requested.revision.project_config
            || identities.dependencies != requested.revision.dependencies
            || identities.profile != requested.revision.profile
        {
            return Err(Error::ObservationChanged);
        }
        Ok(plan)
    }

    pub fn selected(&self) -> &wosy_project::compilation_selection::Selection { &self.selection }

    fn identities(&self) -> crate::prepare::ResolutionIdentity {
        crate::prepare::ResolutionIdentity {
            project_config: Identity(self.selection.project_configuration),
            dependencies: Identity(self.selection.dependency_inputs),
            profile: Identity(self.selection.profile_inputs),
        }
    }

    fn packages(&self) -> NamespacePackages<'_> {
        if let Some(dependencies) = &self.check_namespace_pkgs {
            // No workspace root namespace is visible to an independent
            // dependency. Its root and relatives use verified installed packages.
            return NamespacePackages { root_name: "", root_source: None, dependencies };
        }
        NamespacePackages {
            root_name: &self.selection.project.package,
            root_source: self.selection.configuration.module_source_root.as_ref(),
            dependencies: &self.selection.configuration.resolved_packages,
        }
    }

    fn project_name(&self) -> Result<&str, Error> {
        self.selection.project.root.to_str().ok_or(Error::Invalid("selected workspace has no UTF-8 identity"))
    }

    /// Resolve the actual entry owner. Dependency entries stay under their
    /// own package and patched manifest, never the consumer's source root.
    pub fn entry_source(&self) -> Result<(Identity, SourceIdentity), Error> {
        if let Some(target) = &self.selection.check_dependency {
            let package = self.selection.configuration.resolved_packages.get(&target.binding)
                .ok_or(Error::Invalid("checked dependency is no longer selected"))?;
            return Ok((Identity(target.package),
                SourceIdentity::new(package.identity.project.clone(), target.binding.clone(), target.entry.clone())));
        }
        let project = &self.selection.project;
        let root = PackageRelativePath::source_file(project.source_root.clone()).map_err(std::io::Error::other)?;
        Ok((Identity(self.selection.local_package),
            SourceIdentity::new(self.project_name()?.to_owned(), project.package.clone(), root)))
    }

    pub fn route(&self, catalog: &mut SourceCatalog<'_, '_>) -> Result<ResolvedRouting, RoutingError> {
        let (_, entry) = self.entry_source()?;
        let layout = self.selection.target_layout;
        let target_layout = match (layout.pointer_size, layout.pointer_alignment) {
            (4, 4) => wosy_compiler::ScalarTargetLayout::WASM32,
            (8, 8) => wosy_compiler::ScalarTargetLayout::NATIVE64,
            _ => return Err(Error::Invalid("selected project target layout is not supported").into()),
        };
        resolve(catalog, ProjectRoute {
            entry, packages: self.packages(), package_sources: &self.package_sources,
            target: ScalarPreparationInputs { target_layout },
        })
    }

    /// Use the original locked and patched dependency package as the root
    /// of each independent dependency Check, not the consumer's machine layout.
    pub fn dependency_checks(&self, options: wosy_protocol::CheckOptions)
        -> Result<Vec<wosy_project::dependency_checks::PrimaryCheck>, Error>
    {
        if !options.dependencies { return Ok(Vec::new()); }
        wosy_project::dependency_checks::PrimaryCheck::from_selection(&self.selection)
            .map_err(|message| std::io::Error::other(message).into())
    }

    /// Resolve a configured input for the attached compiler occurrence.
    /// A configured miss is a first-class fact; an unauthenticated source
    /// address or missing Prepare source is not a source default.
    pub fn configured_parameter<'plan>(
        &'plan self, selected: &crate::graph::GraphRead<'_>, source: &CompilerSource, name: &str,
    ) -> Result<ConfiguredParameter<'plan>, Error> {
        if !crate::source_revision::matches_resolution(selected, &self.identities())? {
            return Err(Error::ObservationChanged);
        }
        let package = self.package_sources.get(&(source.project.clone(), source.package.clone()))
            .copied().ok_or(Error::Invalid("parameter source belongs to an unselected package"))?;
        let (_, current) = selected.selected_file_provenance(
            package, &source.path, source.project.clone(), source.package.clone(),
        )?.ok_or(Error::Invalid("parameter source is not in the admitted Prepare input"))?;
        if &current != source {
            return Err(Error::Invalid("parameter source belongs to a different selected revision"));
        }
        let dependency = (package.0 != self.selection.local_package).then_some(source.package.as_str());
        let mut target = &self.selection.target;
        let mut profile = &self.selection.profile;
        let mut value = self.selection.compile_parameters.lookup(dependency, name).map_err(std::io::Error::other)?;
        if let Some(checked) = &self.selection.check_dependency {
            target = &checked.target;
            profile = &checked.profile;
            if value.is_none() {
                if checked.binding == source.package {
                    value = checked.parameters.lookup(None, name).map_err(std::io::Error::other)?;
                } else if checked.dependencies.contains(&source.package) {
                    value = checked.parameters.lookup(Some(&source.package), name).map_err(std::io::Error::other)?;
                }
            }
        }
        let data = serde_json::to_vec(&("configured-parameter-v1", package, target, profile, name, value))?;
        // No whole manifest, source body or other parameter belongs to the
        // value node. The live compiler read binds it to actual occurrence.
        let dependency = crate::graph::Node::new(crate::graph::NodeKind::TargetInput, data, Vec::new())?;
        Ok(ConfiguredParameter { value, dependency })
    }

    pub fn comptime_command_evidence(&self) -> Result<wosy_project::comptime_config::ComptimeCommandEvidence, Error> {
        let commands = self.selection.comptime_commands().map_err(|error| {
            match self.selection.comptime_manifest_is_current() {
                Ok(false) => Error::ObservationChanged,
                Ok(true) => std::io::Error::other(error).into(),
                Err(recheck) => std::io::Error::other(recheck).into(),
            }
        })?;
        Ok(wosy_project::comptime_config::ComptimeCommandEvidence::selected(&self.selection, &commands)?)
    }

    /// The daemon knows the package-local and consumer watch rules before
    /// any files are observed. This does not invent an empty observation.
    pub(crate) fn comptime_watch_policy(
        &self, anchor: &crate::comptime::FragmentAnchor,
    ) -> Result<crate::graph::Node, Error> {
        let authored = anchor.authored();
        let binding = (authored.package.0 != self.selection.local_package)
            .then_some(authored.source.package.as_str());
        if !self.selection.comptime_package_matches(authored.package.0, binding) {
            return Err(Error::Invalid("comptime watch policy belongs to an unselected declaration"));
        }
        let selected = self.selection.comptime_watches(binding, &authored.identifier)
            .map_err(std::io::Error::other)?;
        crate::comptime::watch_policy(anchor, Identity(self.selection.local_package), selected.rules())
    }

    /// Admit a complete watch round for exactly the declarations reached
    /// by this draft. Multiple specializations of the same authored block
    /// share one observation, but neither omission nor an extra declaration
    /// is equivalent to an explicitly reported empty set.
    pub fn admit_comptime_watch_round<'a>(
        &self,
        reached: impl IntoIterator<Item = &'a crate::comptime::FragmentAnchor>,
        reports: Vec<wosy_protocol::comptime_key::WatchReport>,
    ) -> Result<BTreeMap<wosy_protocol::ComptimeDeclaration, crate::comptime::WatchEvidence>, Error> {
        let mut expected = BTreeMap::new();
        for anchor in reached {
            let authored = anchor.authored();
            let dependency_binding = (authored.package.0 != self.selection.local_package)
                .then(|| authored.source.package.clone());
            let declaration = wosy_protocol::ComptimeDeclaration {
                package: authored.package, identifier: authored.identifier.clone(), dependency_binding,
            };
            if expected.insert(declaration, anchor).is_some_and(|prior| prior.authored() != authored) {
                return Err(Error::Invalid("one selected declaration has two different authored anchors"));
            }
        }
        let mut evidence = BTreeMap::new();
        for report in reports {
            let declaration = report.declaration.clone();
            let anchor = expected.remove(&declaration)
                .ok_or(Error::Invalid("client reported duplicate or unrequested comptime watches"))?;
            evidence.insert(declaration, self.admit_comptime_watches(anchor, report)?);
        }
        if !expected.is_empty() {
            return Err(Error::Invalid("watch round omitted a selected declaration"));
        }
        Ok(evidence)
    }

    /// Convert one exact client observation to graph facts. The client
    /// does not choose the binding, rules, or namespace of those facts.
    /// Project-specific files and evaluator mounts remain client-owned.
    pub fn admit_comptime_watches(
        &self, anchor: &crate::comptime::FragmentAnchor,
        report: wosy_protocol::comptime_key::WatchReport,
    ) -> Result<crate::comptime::WatchEvidence, Error> {
        let reported = &report.declaration;
        let current = anchor.authored();
        let binding = (current.package.0 != self.selection.local_package)
            .then_some(current.source.package.as_str());
        if (reported.package, reported.identifier.as_str(), reported.dependency_binding.as_deref())
            != (current.package, current.identifier.as_str(), binding)
            || !self.selection.comptime_package_matches(current.package.0, binding)
        {
            return Err(Error::Invalid("reported comptime watches belong to another admitted declaration"));
        }
        let selected = self.selection.comptime_watches(binding, &current.identifier).map_err(|message| {
            match self.selection.comptime_manifest_is_current() {
                Ok(false) => Error::ObservationChanged,
                Ok(true) => std::io::Error::other(message).into(),
                Err(error) => std::io::Error::other(error).into(),
            }
        })?;
        let consumer = Identity(self.selection.local_package);
        let rules = selected.rules();
        if wosy_protocol::comptime_key::WatchIdentities::rule_identity(
            reported, consumer, &rules.owner, &rules.consumer,
        )? != report.observed_rules {
            return Err(Error::ObservationChanged);
        }
        crate::comptime::watch_evidence(anchor, consumer,
            binding, selected.rules(), &wosy_project::comptime_watch::WatchObservation {
                owner: report.owner_files, consumer: report.consumer_files,
            })
    }

    /// Reconcile the real semantic type observations with the package-local
    /// comptime declarations in the exact same selected CST. Span equality
    /// binds the current read only; it never authenticates later revisions.
    pub fn comptime_sources(
        &self, selected: &crate::graph::GraphRead<'_>,
        typing: &[crate::prepare::ComptimeTypingInput],
    ) -> Result<Vec<crate::comptime::FragmentAnchor>, Error> {
        use crate::comptime::AuthoredFragment;
        use std::collections::HashSet;
        let mut sources = HashSet::new();
        let mut fragments = std::collections::BTreeMap::<_, crate::comptime::FragmentAnchor>::new();
        let package_for = |source: &CompilerSource| {
            self.package_sources.get(&(source.project.clone(), source.package.clone())).copied()
                .ok_or(Error::Invalid("comptime source belongs to an unselected package"))
        };
        for input in typing {
            let source = &input.observation.source;
            if sources.insert(source) {
                for anchor in AuthoredFragment::selected_anchors(selected, package_for(source)?, source)? {
                    let authored = anchor.authored();
                    let address = (authored.package, authored.identifier.clone());
                    if let Some(prior) = fragments.get(&address) {
                        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, format!(
                            "duplicate comptime identifier {:?} in package {:?}: {} and {}",
                            authored.identifier, authored.source.package,
                            prior.authored().source.path, authored.source.path,
                        )).into());
                    }
                    fragments.insert(address, anchor);
                }
            }
        }
        let mut selected_sites = std::collections::BTreeSet::new();
        for input in typing {
            let observation = &input.observation;
            let address = (package_for(&observation.source)?, observation.site.identifier.clone());
            let fragment = fragments.get(&address)
                .ok_or(Error::Invalid("typed comptime observation has no selected source declaration"))?;
            let authored = fragment.authored();
            if authored.source != observation.source || authored.span != observation.site.span {
                return Err(Error::Invalid("typed comptime observation belongs to a different authored site"));
            }
            selected_sites.insert(address);
        }
        Ok(fragments.into_iter().filter_map(|(address, fragment)| selected_sites.contains(&address).then_some(fragment)).collect())
    }

    pub fn source_metadata<'read, 'graph>(
        &'read self, selected: &'read crate::graph::GraphRead<'graph>,
        authority: &'read crate::source_metadata::LanguageAuthority,
    ) -> Result<crate::source_metadata::MetadataSession<'read, 'graph>, Error> {
        crate::source_metadata::MetadataSession::bind(selected, authority, &self.package_sources)
    }

    pub fn policy_sources(&self, read: &crate::graph::GraphRead<'_>) -> Result<crate::canonical_build::PolicySources, Error> {
        if !crate::source_revision::matches_resolution(read, &self.identities())? {
            return Err(Error::ObservationChanged);
        }
        crate::canonical_build::PolicySources::resolve(read, &self.packages(), self.project_name()?, &self.package_sources)
    }

    /// Materialize the configured artifact variants through the one emitter
    /// and its real Build validation. This never calls Check or a runner.
    pub async fn complete_build(
        &self, store: &crate::graph::GraphStore, cas: &crate::graph::CasStore,
        prepared: &crate::prepare::PreparedRevision, ready: &crate::projection::ReadyProjection,
        authority: crate::session::DeriveAttempt, producer: [u8; 32], mut environment: BuildEnvironment<'_>,
        observe_validation: impl FnOnce(&wosy_compiler::ScalarBuildValidation<'_>)
            -> Result<crate::canonical_build::BuildEvidence, Error>,
    ) -> Result<crate::session::ProjectionResult, Error> {
        use crate::graph::RootKind;
        let read = store.read(ready.inputs).await?
            .ok_or(Error::Invalid("selected Build input snapshot is unavailable"))?;
        let stdlib = self.policy_sources(&read)?;
        let snapshot = read.selected_snapshot()?;
        let component = |role| snapshot.roots.get(&role).copied()
            .ok_or(Error::Invalid("selected Build input component is unavailable"));
        let source = component(RootKind::ExecutableSource)?;
        let dependencies = component(RootKind::Dependencies)?;
        let comptime_values = component(RootKind::Comptime)?;
        if environment.build_inputs.kind() != crate::graph::NodeKind::TargetInput {
            return Err(Error::Invalid("mounted build input provenance is not a target input"));
        }
        let build_inputs = environment.build_inputs.id()?;
        let project = &self.selection.project;
        let target = self.selection.configuration.targets.get(&self.selection.target)
            .ok_or(Error::Invalid("selected Build target no longer exists"))?;
        let portable_entry = project.source_root.to_str().ok_or(Error::Invalid("entry path is not UTF-8"))?
            .replace('\\', "/");
        let (_, entry) = read.selected_file_provenance(
            Identity(self.selection.local_package), &portable_entry,
            self.project_name()?.to_owned(), project.package.clone(),
        )?.ok_or(Error::Invalid("entry source is not in the selected Build graph"))?;
        let target_profile = target.profiles.get(&self.selection.profile)
            .ok_or(Error::Invalid("selected Build target has no profile"))?;
        if !environment.reachable_artifacts.contains(&target_profile.main_artifact) {
            return Err(Error::Invalid("Build engine did not select the target's main artifact"));
        }
        let mut variants = Vec::new();
        for name in &environment.reachable_artifacts {
            let artifact = target.artifacts.get(name)
                .ok_or(Error::Invalid("reachable Build artifact is not declared"))?;
            let profile = artifact.profiles.get(&self.selection.profile)
                .ok_or(Error::Invalid("reachable Build artifact has no selected profile"))?;
            let builder = self.selection.configuration.builders.get(&profile.builder)
                .ok_or(Error::Invalid("selected artifact builder is unknown"))?;
            let builder_identity = wosy_project::compilation_selection::builder_identity(builder)?;
            let layout = profile.target_layout().map_err(std::io::Error::other)?;
            if layout != self.selection.target_layout {
                return Err(Error::Invalid("artifact layout needs its own selected Prepare"));
            }
            let target_layout = match (layout.pointer_size, layout.pointer_alignment) {
                (4, 4) => wosy_compiler::ScalarTargetLayout::WASM32,
                (8, 8) => wosy_compiler::ScalarTargetLayout::NATIVE64,
                _ => return Err(Error::Invalid("artifact layout is not supported")),
            };
            variants.push(crate::canonical_build::Variant {
                package: self.selection.local_package, source, dependencies, target_layout,
                artifact: artifact.artifact.clone(), profile: self.selection.profile.clone(),
                target: self.selection.target.clone(), backend: profile.backend.clone(), output: profile.output.clone(),
                compiler_rules: environment.compiler_rules, builder: builder_identity,
                builder_arguments: builder.args.clone(), root_exports: profile.exports.as_ref().map(|exports| (&entry, exports)),
                stdlib: stdlib.fork_emission(), patches: environment.patches.clone(), comptime_values, build_inputs,
                parameters: environment.effective_parameters.clone(), maximum_ir_bytes: environment.maximum_ir_bytes,
            });
        }
        drop(read);
        environment.auxiliary_nodes.push(environment.build_inputs);
        crate::canonical_build::complete(store, cas, prepared, crate::canonical_build::BuildAttempt {
            ready, grant: authority.retention, claim: authority.claim, producer, now_unix_millis: environment.clock,
        }, variants, environment.auxiliary_nodes, observe_validation).await
    }

    pub fn configuration(&self) -> Result<crate::prepare::ResolvedConfiguration, Error> {
        use crate::graph::{Edge, EdgeKind, Node, NodeId, NodeKind};
        let packages = &self.selection.configuration.resolved_packages;
        fn visit(
            name: &str, packages: &BTreeMap<String, wosy_project::ResolvedPackage>,
            addresses: &BTreeMap<(String, String), Identity>, known: &mut BTreeMap<String, NodeId>,
            active: &mut std::collections::BTreeSet<String>, nodes: &mut Vec<Node>,
        ) -> Result<NodeId, Error> {
            if let Some(&node) = known.get(name) { return Ok(node); }
            if !active.insert(name.to_owned()) { return Err(Error::Invalid("resolved package graph contains a cycle")); }
            let package = packages.get(name).ok_or(Error::Invalid("resolved package points outside its closure"))?;
            let address = addresses.get(&(package.identity.project.clone(), name.to_owned()))
                .ok_or(Error::Invalid("resolved dependency has no package source address"))?;
            let mut links = Vec::with_capacity(package.dependencies.len());
            for (slot, dependency) in package.dependencies.iter().enumerate() {
                links.push(Edge { kind: EdgeKind::Uses, to: visit(dependency, packages, addresses, known, active, nodes)?,
                    slot: u32::try_from(slot).map_err(|_| Error::Invalid("resolved package dependency index overflow"))? });
            }
            let data = serde_json::to_vec(&(name, address, &package.git_pin_identity, &package.patch_stack_id,
                &package.identity.path, &package.comment_categories))?;
            let node = Node::new(NodeKind::Dependency, data, links)?;
            let id = node.id()?;
            nodes.push(node);
            active.remove(name);
            known.insert(name.to_owned(), id);
            Ok(id)
        }
        let mut nodes = Vec::new();
        let mut known = BTreeMap::new();
        let mut active = std::collections::BTreeSet::new();
        let mut roots = Vec::new();
        if let Some(checked) = &self.selection.check_dependency {
            roots.push(visit(&checked.binding, packages, &self.package_sources, &mut known, &mut active, &mut nodes)?);
        } else {
            for name in self.selection.configuration.dependencies.keys() {
                roots.push(visit(name, packages, &self.package_sources, &mut known, &mut active, &mut nodes)?);
            }
        }
        Ok(crate::prepare::ResolvedConfiguration {
            identity: self.identities(), dependency_roots: roots, dependency_nodes: nodes,
        })
    }
}

pub struct ProjectRoute<'a> {
    pub packages: NamespacePackages<'a>,
    pub entry: SourceIdentity,
    /// The authenticated package resolver supplies exact graph source
    /// addresses keyed by the canonical project and package names.
    pub package_sources: &'a BTreeMap<(String, String), Identity>,
    pub target: ScalarPreparationInputs,
}

pub fn resolve(
    accepted: &mut SourceCatalog<'_, '_>, plan: ProjectRoute<'_>,
) -> Result<ResolvedRouting, RoutingError> {
    let mut identities = BTreeMap::<SourceIdentity, CompilerSource>::new();
    let graph = load_reachable_source_graph_from(
        &plan.packages, plan.entry, |project, package, path| {
            let address = (project.to_owned(), package.to_owned());
            let Some(&package_source) = plan.package_sources.get(&address) else { return Ok(None); };
            let selected = SelectedSource {
                package: package_source, path: portable(path)?, project_name: project.to_owned(),
                package_name: package.to_owned(), bindings: Vec::new(),
            };
            let Some(ast) = accepted.declarations(&selected)? else { return Ok(None); };
            let source = SourceIdentity::new(project.to_owned(), package.to_owned(), path.clone());
            let current = ast.source().clone();
            let namespace_edges = ast.namespaces().map(|namespace| {
                // This is the same literal/path contract used by the
                // standalone CLI; the canonical DFS resolves aliases once.
                let raw = serde_json::from_str::<String>(&namespace.path)
                    .map_err(|_| Error::Invalid("namespace has an invalid source path literal"))?;
                let path = PackageRelativePath::source_file(raw.into())
                    .map_err(|_| Error::Invalid("namespace path is not a package-relative source file"))?;
                Ok(NamespaceEdgeInput {
                    origin: namespace.package.clone(), path, binding: namespace.binding.clone(),
                    span: SourceSpan {
                        source: source.clone(), range: ByteSpan::new(namespace.span.start, namespace.span.end),
                    },
                })
            }).collect::<Result<Vec<_>, Error>>()?;
            let revision = ContentRevision(current.revision.clone());
            identities.insert(source.clone(), current);
            Ok::<_, Error>(Some(Cow::Owned(SourceNodeInput {
                source, content_revision: revision, namespace_edges,
            })))
        },
    );
    let graph = match graph {
        Ok(graph) => graph,
        Err(SourceGraphReadError::Provider(error)) => return Err(error.into()),
        Err(SourceGraphReadError::Graph(error)) => return Err(RoutingError::Rejected(diagnostics(error, &identities))),
    };
    let identity_at = |ordinal: usize| -> Result<CompilerSource, Error> {
        let source = &graph.nodes.get(ordinal).ok_or(Error::Invalid("namespace edge has invalid target"))?.source;
        identities.get(source).cloned().ok_or(Error::Invalid("namespace graph lost an accepted file revision"))
    };
    let initialization_order = graph.initialization_order.iter().map(|id| identity_at(id.0))
        .collect::<Result<_, _>>()?;
    let mut selected_files = Vec::new();
    for node in &graph.nodes {
        let source = &node.source;
        let address = (source.project.clone(), source.package.clone());
        let package = *plan.package_sources.get(&address)
            .ok_or(Error::Invalid("resolved namespace package is not selected in this workspace"))?;
        let bindings = node.namespace_edges.iter().map(|edge| {
            Ok(ScalarNamespaceBinding {
                binding: edge.binding.clone(), target: identity_at(edge.target.0)?,
                span: wosy_syntax::ByteSpan::new(edge.span.range.start, edge.span.range.end),
            })
        }).collect::<Result<_, Error>>()?;
        selected_files.push(SelectedSource {
            package, path: portable(&source.path)?, project_name: address.0, package_name: address.1, bindings,
        });
    }
    Ok(ResolvedRouting { selected_files, initialization_order, target: plan.target })
}

fn portable(path: &PackageRelativePath) -> Result<String, Error> {
    path.as_path().to_str().map(|text| text.replace('\\', "/"))
        .ok_or(Error::Invalid("selected namespace path is not UTF-8"))
}

fn diagnostics(error: GraphLoadError, revisions: &BTreeMap<SourceIdentity, CompilerSource>) -> Vec<Diagnostic> {
    fn label(
        span: &SourceSpan, revisions: &BTreeMap<SourceIdentity, CompilerSource>, primary: bool, message: &str,
    ) -> Option<DiagnosticLabel> {
        let source = revisions.get(&span.source)?.clone();
        Some(DiagnosticLabel {
            primary, canonical_base_span: CompilerSpan {
                source, range: wosy_syntax::ByteSpan::new(span.range.start, span.range.end),
            }, message: message.to_owned(),
        })
    }
    error.diagnostics.into_iter().map(|diagnostic| match diagnostic {
        GraphDiagnostic::MissingModule(row) => Diagnostic {
            code: row.code, severity: Severity::Error,
            message: format!("missing module {}::{}", row.requested_package, row.requested_path.as_path().display()),
            labels: label(&row.edge, revisions, true, "module requested here").into_iter().collect(), notes: vec![],
        },
        GraphDiagnostic::Cycle(row) => Diagnostic {
            code: row.code, severity: Severity::Error, message: "import cycle".into(),
            labels: label(&row.edge, revisions, true, "edge closes the cycle").into_iter()
                .chain(row.cycle.iter().filter_map(|span| label(span, revisions, false, "participates in the cycle")))
                .collect(),
            notes: vec![],
        },
    }).collect()
}
