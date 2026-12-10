//! Observe actual target sources through the existing project resolver. The
//! client reads only CST namespace headers and never forms compiler AST.
use crate::{
    cst_store::{CstStore, NamespaceHeader},
    workspace_observer::{file_context, Inputs, ObservationError, ObservedSource, SelectedFile},
};
use std::{borrow::Cow, collections::BTreeMap, fs, io::{self, Read}, path::Path};
use wosy_project::{
    load_reachable_source_graph_from, ByteSpan, ContentRevision, NamespaceEdgeInput, NamespacePackages,
    PackageRelativePath, ProjectConfiguration, ProjectContext, SourceGraphReadError, SourceIdentity as ProjectSource,
    SourceNodeInput, SourceSpan,
    incremental_state::ClientState,
};
use wosy_protocol::{Identity, Projection};
use wosy_syntax::SourceIdentity;

pub struct SelectedProject {
    pub project: ProjectContext,
    pub configuration: ProjectConfiguration,
    pub inputs: Inputs,
    pub check_dependency: Option<wosy_project::dependency_checks::PrimaryCheck>,
    pub runtime_permissions: Vec<String>,
    pub runtime_mounts: Vec<wosy_project::comptime_config::ComptimeMount>,
    /// Exact canonical package-source addresses agreed with the daemon,
    /// after selecting Git revisions and overlay/patch identities.
    pub package_sources: BTreeMap<(String, String), Identity>,
}

pub struct LocalTarget {
    pub package: [u8; 32],
    pub selected: SelectedProject,
    pub branch: Option<String>,
    pub dirty: bool,
}

impl LocalTarget {
    pub fn load(
        root: &Path, target: Option<&str>, profile: Option<&str>, parameters: &BTreeMap<String, String>,
    ) -> Result<Self, ObservationError> {
        let compiled = wosy_project::compilation_selection::Selection::load(root, target, profile, parameters)
            .map_err(io::Error::other)?;
        Self::from_compilation(compiled)
    }

    pub fn load_dependency(
        root: &Path, target: Option<&str>, profile: Option<&str>, parameters: &BTreeMap<String, String>,
        dependency: &wosy_project::dependency_checks::PrimaryCheck,
    ) -> Result<Self, ObservationError> {
        let compiled = wosy_project::compilation_selection::Selection::load(root, target, profile, parameters)
            .map_err(io::Error::other)?.check_dependency(&dependency.binding, dependency.manifest)
            .map_err(io::Error::other)?.ok_or(ObservationError::Io(io::Error::new(
                io::ErrorKind::Interrupted, "dependency manifest changed during Check selection")))?;
        Self::from_compilation(compiled)
    }

    fn from_compilation(compiled: wosy_project::compilation_selection::Selection) -> Result<Self, ObservationError> {
        let git = crate::git_observation::observe(&compiled.project.root)?;
        let (grammar, lowering) = crate::cst_store::base_schema();
        let (source, branch, dirty) = git.map_or((None, None, true), |git|
            (Some(git.source), git.branch, git.dirty));
        Ok(Self {
            package: compiled.local_package,
            selected: SelectedProject::from_compilation(compiled, source, grammar, lowering),
            branch, dirty,
        })
    }
}

impl SelectedProject {
    pub fn worktree_key(&self) -> io::Result<String> {
        let selected = self.inputs.target.as_ref().ok_or_else(|| io::Error::new(
            io::ErrorKind::InvalidInput, "local compiler command is missing target or profile"))?;
        let mut hash = blake3::Hasher::new_derive_key("Wosy client target worktree selection v2");
        let address = (&selected.target, &selected.profile,
            selected.dependency_check.as_ref().map(|scope| &scope.binding));
        hash.update(&serde_json::to_vec(&address).map_err(io::Error::other)?);
        Ok(hash.finalize().to_hex().to_string())
    }


    /// Adapt the same target resolution that an authenticated daemon host
    /// compares; options irrelevant to executable inputs stay outside.
    pub fn from_compilation(
        selected: wosy_project::compilation_selection::Selection,
        git: Option<wosy_protocol::GitSource>, grammar: Identity, lowering: Identity,
    ) -> Self {
        let dependency_check = selected.check_dependency.as_ref().map(|root| wosy_protocol::DependencyCheck {
            binding: root.binding.clone(), manifest: Identity(root.manifest),
        });
        Self {
            project: selected.project, configuration: selected.configuration, check_dependency: selected.check_dependency,
            runtime_permissions: selected.runtime_permissions, runtime_mounts: selected.runtime_mounts,
            inputs: Inputs {
                git, grammar, lowering, project_config: Identity(selected.project_configuration),
                dependencies: Identity(selected.dependency_inputs), profile: Identity(selected.profile_inputs),
                statement_limit: selected.statement_limit, parameter_overrides: selected.parameter_overrides,
                target: Some(wosy_protocol::CommandTarget { target: selected.target, profile: selected.profile, dependency_check }),
            },
            package_sources: selected.package_sources.into_iter().map(|(name, address)| (name, Identity(address))).collect(),
        }
    }
}

pub(crate) fn observe_target(
    cst: &CstStore, state: &mut ClientState, worktree: &str, plan: SelectedProject, projection: Projection,
) -> Result<(Inputs, Vec<ObservedSource>), ObservationError> {
    let project = &plan.project;
    let root_name = project.root.to_str().ok_or_else(|| io::Error::new(
        io::ErrorKind::InvalidInput, "selected project root is not UTF-8"))?;
    let dependency_packages;
    let (entry, packages) = if let Some(dependency) = &plan.check_dependency {
        if !matches!(projection, Projection::Check(options) if !options.dependencies) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "dependency source requires independent Check").into());
        }
        dependency_packages = dependency.namespace_packages(&plan.configuration.resolved_packages)
            .map_err(io::Error::other)?;
        let selected = dependency_packages.get(&dependency.binding).ok_or_else(|| io::Error::new(
            io::ErrorKind::NotFound, "missing selected Check package"))?;
        (
            ProjectSource::new(selected.identity.project.clone(), dependency.binding.clone(), dependency.entry.clone()),
            NamespacePackages { root_name: "", root_source: None, dependencies: &dependency_packages },
        )
    } else {
        let entry_path = PackageRelativePath::source_file(project.source_root.clone()).map_err(io::Error::other)?;
        (
            ProjectSource::new(root_name.to_owned(), project.package.clone(), entry_path),
            NamespacePackages {
                root_name: &project.package, root_source: plan.configuration.module_source_root.as_ref(),
                dependencies: &plan.configuration.resolved_packages,
            },
        )
    };
    let mut observations = Vec::new();
    let mut attempted = BTreeMap::<(Identity, String), (Identity, Identity)>::new();
    let selected = (|| {
        let mut read = |project_name: &str, package: &str, path: &PackageRelativePath| {
            let key = (project_name.to_owned(), package.to_owned());
            let Some(&address) = plan.package_sources.get(&key) else { return Ok(None); };
            let Some((text, categories)) = read_source(&plan, root_name, project_name, package, path)?
                else { return Ok(None); };
            let portable = path.as_path().to_str().ok_or_else(|| io::Error::new(
                io::ErrorKind::InvalidInput, "selected relative source path is not UTF-8"))?.replace('\\', "/");
            let mut file = SelectedFile {
                package: address, project_name: project_name.to_owned(), package_name: package.to_owned(),
                path: portable, text, comment_categories: categories,
            };
            let (raw, syntax) = file_context(&plan.inputs, &file);
            attempted.insert((address, file.path.clone()), (raw, syntax));
            let revision = blake3::Hash::from_bytes(raw.0).to_hex().to_string();
            let mut parsed = None;
            let headers = if let Some(saved) = cst.namespace_headers(raw, syntax)? {
                saved
            } else {
                let source = SourceIdentity::new(project_name.to_owned(), package.to_owned(),
                    file.path.clone(), revision.clone());
                let parse = wosy_syntax::parse(source.clone(), std::mem::take(&mut file.text), &file.comment_categories);
                if !parse.errors.is_empty() {
                    return Err(ObservationError::Parse { source, diagnostics: parse.errors });
                }
                let headers: Vec<_> = parse.canonical_cst().namespace_heads().map(|head| NamespaceHeader {
                    package: head.package.text().to_owned(), binding: head.binding.text().to_owned(),
                    path: head.path.text().to_owned(), span: head.span,
                }).collect();
                cst.remember_namespace_headers(raw, syntax, &headers)?;
                parsed = Some(parse.canonical_cst().clone());
                headers
            };
            let source = ProjectSource::new(project_name.to_owned(), package.to_owned(), path.clone());
            let namespace_edges = if projection == Projection::Parse { Vec::new() } else {
                headers.into_iter().map(|head| {
                    let path = serde_json::from_str::<String>(&head.path).map_err(io::Error::other)?;
                    let path = PackageRelativePath::source_file(path.into()).map_err(io::Error::other)?;
                    Ok::<_, ObservationError>(NamespaceEdgeInput {
                        origin: head.package, binding: head.binding, path,
                        span: SourceSpan { source: source.clone(), range: ByteSpan::new(head.span.start, head.span.end) },
                    })
                }).collect::<Result<_, _>>()?
            };
            observations.push(ObservedSource { file, parsed, stamp: Some((raw, syntax)) });
            Ok::<_, ObservationError>(Some(Cow::Owned(SourceNodeInput {
                source, content_revision: ContentRevision(revision), namespace_edges,
            })))
        };
        match load_reachable_source_graph_from(&packages, entry, &mut read) {
            Ok(graph) => {
                // These are the compiler's explicitly resolved std policy
                // inputs, not a walk of the dependency directory. They are
                // staged for the shared Compile/Check source selection,
                // but do not become user startup modules.
                if projection != Projection::Parse {
                    use wosy_project::compilation_selection::{CHECKED_ACCESS_POLICY, INTEGER_MODES_POLICY};
                    for policy in [CHECKED_ACCESS_POLICY, INTEGER_MODES_POLICY] {
                        let policy = PackageRelativePath::source_file(policy.into()).map_err(io::Error::other)?;
                        let Some(resolved) = packages.resolve("std", &policy) else { continue; };
                        let project_name = resolved.dependency.map_or(root_name, |dependency| &dependency.identity.project);
                        if !graph.nodes.iter().any(|node| node.source.project == project_name
                            && node.source.package == resolved.package && node.source.path.as_path() == resolved.path.as_path())
                        {
                            read(project_name, resolved.package, &resolved.path)?;
                        }
                    }
                }
                Ok(())
            }
            Err(SourceGraphReadError::Graph(_)) => Ok(()),
            Err(SourceGraphReadError::Provider(error)) => Err(error),
        }
    })();
    if matches!(&selected, Err(ObservationError::Parse { .. })) {
        // A broken file aborts reachability before a complete lowered CST
        // exists, but still advances the occurrence history.
        let mut hash = blake3::Hasher::new_derive_key("Wosy rejected source discovery v1");
        for identity in [plan.inputs.project_config, plan.inputs.dependencies, plan.inputs.profile] {
            hash.update(&identity.0);
        }
        for ((package, path), (raw, syntax)) in attempted {
            hash.update(&package.0);
            hash.update(&(path.len() as u64).to_be_bytes());
            hash.update(path.as_bytes());
            hash.update(&raw.0);
            hash.update(&syntax.0);
        }
        state.begin_cst_observation(worktree, *hash.finalize().as_bytes())?;
    }
    selected?;
    Ok((plan.inputs, observations))
}

fn read_source(
    plan: &SelectedProject, root_name: &str, project: &str, package: &str, relative: &PackageRelativePath,
) -> io::Result<Option<(String, Vec<String>)>> {
    let (base, categories) = if project == root_name && package == plan.project.package {
        (&plan.project.root, &plan.project.comment_categories)
    } else {
        let Some(dependency) = plan.configuration.resolved_packages.get(package)
            .filter(|resolved| resolved.identity.project == project) else { return Ok(None); };
        if let Some((_, checkout)) = plan.configuration.git_package(package).map_err(io::Error::other)? {
            let Some(mut verified) = checkout.source(relative.as_path()).map_err(io::Error::other)?
                else { return Ok(None); };
            let mut text = String::new();
            verified.read_to_string(&mut text)?;
            return Ok(Some((text, dependency.comment_categories.clone())));
        }
        (&dependency.project_root, &dependency.comment_categories)
    };
    let path = under(base, relative.as_path())?;
    let Some(path) = path else { return Ok(None); };
    Ok(Some((fs::read_to_string(path)?, categories.clone())))
}

fn under(root: &Path, relative: &Path) -> io::Result<Option<std::path::PathBuf>> {
    let root = root.canonicalize()?;
    let path = match root.join(relative).canonicalize() {
        Ok(path) => path,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error),
    };
    if !path.starts_with(&root) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "selected source escaped its declared package"));
    }
    if !path.is_file() { return Ok(None); }
    Ok(Some(path))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workspace_observer::observe_canonical_sources;

    #[test]
    fn discovery_parses_only_reachable_changed_files_and_shares_the_cst() {
        let directory = std::env::temp_dir().join(format!("wosy-source-routing-{}", std::process::id()));
        fs::create_dir(&directory).unwrap();
        struct Temp(std::path::PathBuf);
        impl Drop for Temp { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
        let _temp = Temp(directory.clone());
        let a = directory.join("a.w");
        let b = directory.join("b.w");
        fs::write(a, "%%start\nother = namespace app \"b.w\";\nu8 root_value = 2;\n%%end\n").unwrap();
        fs::write(&b, "%%start\nu8 value = 7;\n%%end\n").unwrap();
        fs::write(directory.join("not_reached.w"), "%%start\n: : :\n%%end\n").unwrap();

        let package = Identity([7; 32]);
        let plan = || SelectedProject {
            check_dependency: None,
            runtime_permissions: vec![], runtime_mounts: vec![],
            project: ProjectContext {
                root: directory.clone(), package: "app".into(), source_root: "a.w".into(),
                comment_categories: vec![],
            },
            configuration: ProjectConfiguration {
                default_target: "local".into(), module_source_root: None, builders: Default::default(),
                runners: Default::default(), targets: Default::default(), dependencies: Default::default(),
                resolved_packages: Default::default(),
            },
            package_sources: BTreeMap::from([((directory.to_string_lossy().into_owned(), "app".into()), package)]),
            inputs: Inputs {
                git: None, project_config: Identity([1; 32]), dependencies: Identity([2; 32]),
                grammar: Identity([3; 32]), lowering: Identity([4; 32]), profile: Identity([5; 32]),
                statement_limit: 1000, target: None, parameter_overrides: Default::default(),
            },
        };
        let mut state = ClientState::open(&directory).unwrap();
        let cst = CstStore::open(&directory).unwrap();
        let (inputs, selected) = observe_target(&cst, &mut state, "fixture", plan(), Projection::Build).unwrap();
        assert_eq!(selected.len(), 2);
        assert!(selected.iter().all(|file| file.parsed.is_some()));
        let first = observe_canonical_sources(
            &mut state, &cst, "fixture", inputs, Projection::Build, selected,
        ).unwrap();
        assert_eq!((first.parsed, first.reused), (2, 0));
        fs::write(&b, "%%start\nu8 value = 8;\n%%end\n").unwrap();
        let (inputs, selected) = observe_target(&cst, &mut state, "fixture", plan(), Projection::Build).unwrap();
        assert_eq!(selected.iter().filter(|source| source.parsed.is_some()).count(), 1);
        let next = observe_canonical_sources(
            &mut state, &cst, "fixture", inputs, Projection::Build, selected,
        ).unwrap();
        assert_eq!((next.parsed, next.reused), (1, 1));
        assert_ne!(first.request.local.event_id(), next.request.local.event_id());
    }
}
