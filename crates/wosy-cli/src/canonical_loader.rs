use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fs;
use std::io::Read;
use wosy_compiler::{derive_scalar_declarations_from_cst, parse_source_with_snapshot, ScalarNamespaceBinding};
use wosy_project::{
    ContentRevision, NamespaceEdgeInput, NamespacePackages, PackageRelativePath,
    ProjectConfiguration, ProjectContext, SourceIdentity as ProjectSourceIdentity, SourceNodeInput,
    SourceSpan as ProjectSourceSpan,
};
use wosy_syntax::SourceIdentity;

pub(crate) type PersistCst = fn(&std::path::Path, &wosy_syntax::FreshParseResult) -> Result<(), String>;

pub(crate) struct CanonicalProjectInputs {
    pub(crate) declarations: Vec<(wosy_compiler::ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    pub(crate) initialization_order: Vec<SourceIdentity>,
    pub(crate) graph: wosy_project::SourceGraph,
    pub(crate) texts: BTreeMap<ProjectSourceIdentity, String>,
    #[cfg(feature = "internal-checker")]
    pub(crate) proofs: BTreeMap<PackageRelativePath, (wosy_compiler::ScalarProofDeclarations, Vec<ScalarNamespaceBinding>)>,
    #[cfg(feature = "internal-checker")]
    pub(crate) reached_dependency_proofs: Vec<(wosy_compiler::ScalarProofDeclarations, Vec<ScalarNamespaceBinding>)>,
}

pub(crate) enum CanonicalLoadPurpose {
    Build(Option<PersistCst>),
    #[cfg(feature = "internal-checker")]
    Check,
    #[cfg(feature = "internal-checker")]
    Proof(HashSet<PackageRelativePath>),
    #[cfg(feature = "internal-checker")]
    #[allow(dead_code)]
    LocalProofs,
    #[cfg(feature = "internal-checker")]
    PackageProofs(HashSet<PackageRelativePath>, Option<wosy_project::packages::GitDirectory>),
}

enum CanonicalSourceDeclarations {
    Ordinary(wosy_compiler::ScalarSourceDeclarations),
    #[cfg(feature = "internal-checker")]
    Proof(wosy_compiler::ScalarProofDeclarations),
}

impl CanonicalSourceDeclarations {
    fn declarations(&self) -> &wosy_compiler::ScalarSourceDeclarations {
        match self {
            Self::Ordinary(declarations) => declarations,
            #[cfg(feature = "internal-checker")]
            Self::Proof(proof) => proof.declarations(),
        }
    }
}

#[derive(Debug)]
pub(crate) enum CanonicalLoadFailure {
    Input(String),
    Syntax {
        source: SourceIdentity,
        text: String,
        diagnostics: Vec<wosy_compiler::Diagnostic>,
    },
    Derivation {
        diagnostics: Vec<wosy_compiler::Diagnostic>,
        texts: BTreeMap<ProjectSourceIdentity, String>,
    },
    Graph {
        error: wosy_project::GraphLoadError,
        texts: BTreeMap<ProjectSourceIdentity, String>,
    },
}

impl From<String> for CanonicalLoadFailure {
    fn from(error: String) -> Self {
        Self::Input(error)
    }
}

fn canonical_syntax_failure(output: wosy_compiler::ParseOutput) -> CanonicalLoadFailure {
    CanonicalLoadFailure::Syntax {
        source: output.result.source,
        text: output.result.text,
        diagnostics: output.diagnostics,
    }
}

pub(crate) fn canonical_source_identity(
    project_identity: String,
    package: &str,
    path: &PackageRelativePath,
    text: &str,
) -> SourceIdentity {
    SourceIdentity::new(
        project_identity,
        package.to_owned(),
        path.as_path().to_string_lossy().replace('\\', "/"),
        blake3::hash(text.as_bytes()).to_hex().to_string(),
    )
}

pub(crate) fn parse_canonical_ordinary_source(
    source: SourceIdentity,
    text: String,
    comment_categories: &[String],
    build_typing: bool,
    #[cfg(feature = "internal-checker")] check_typing: bool,
    persist_in: Option<(&std::path::Path, PersistCst)>,
) -> Result<(String, wosy_compiler::ScalarSourceDeclarations), CanonicalLoadFailure> {
    let (fresh, diagnostics) = parse_source_with_snapshot(source, text, comment_categories);
    if !diagnostics.is_empty() {
        return Err(canonical_syntax_failure(wosy_compiler::ParseOutput {
            result: fresh.into_result(), diagnostics,
        }));
    }
    if let Some((root, persist_cst)) = persist_in {
        persist_cst(root, &fresh)?;
    }
    let result = fresh.into_result();
    let declarations = if build_typing {
        wosy_compiler::derive_scalar_build_declarations_from_cst(result.canonical_cst())
    } else {
        #[cfg(feature = "internal-checker")]
        if check_typing {
            let declarations = wosy_compiler::derive_scalar_check_declarations_from_cst(result.canonical_cst());
            return Ok((result.text, declarations));
        }
        derive_scalar_declarations_from_cst(result.canonical_cst())
    };
    Ok((result.text, declarations))
}

#[cfg(feature = "internal-checker")]
pub(crate) struct DormantSourceBoundaries<'a> {
    root: &'a std::path::Path,
    project: &'a ProjectContext,
    dependency_prefixes: Vec<&'a std::path::Path>,
}

#[cfg(feature = "internal-checker")]
impl<'a> DormantSourceBoundaries<'a> {
    pub(crate) fn new(
        root: &'a std::path::Path, project: &'a ProjectContext, configuration: &'a ProjectConfiguration,
    ) -> Self {
        let dependency_prefixes = configuration.resolved_packages.values()
            .filter_map(|dependency| dependency.project_root.strip_prefix(root).ok())
            .collect();
        Self { root, project, dependency_prefixes }
    }

    pub(crate) fn validate(&self, identity: &ProjectSourceIdentity) -> Result<(), CanonicalLoadFailure> {
        use std::path::Component;
        let relative = identity.path.as_path();
        let spelling = relative.to_str().ok_or_else(|| "dormant source path must be UTF-8".to_owned())?;
        if spelling.is_empty() || spelling.contains('\\')
            || !relative.components().map(|component| match component {
                Component::Normal(name) => name.to_str(),
                _ => None,
            }).eq(spelling.split('/').map(Some))
        {
            return Err(format!("dormant source path is not canonical: {spelling}").into());
        }
        if identity.project != self.root.to_string_lossy() || identity.package != self.project.package
            || relative.starts_with("deps")
            || self.dependency_prefixes.iter().any(|prefix| relative.starts_with(prefix))
        {
            return Err(format!("dormant source is outside the current package: {spelling}").into());
        }
        Ok(())
    }
}

#[cfg(feature = "internal-checker")]
#[allow(dead_code)]
pub(crate) fn load_explicit_dormant_proof_sources(
    root: &std::path::Path, project: &ProjectContext, configuration: &ProjectConfiguration,
    paths: Vec<PackageRelativePath>, texts: &mut BTreeMap<ProjectSourceIdentity, String>,
    checkout: Option<&wosy_project::packages::GitDirectory>,
) -> Result<Vec<wosy_compiler::ScalarProofDeclarations>, CanonicalLoadFailure> {
    if paths.is_empty() {
        return Ok(Vec::new());
    }
    let boundaries = DormantSourceBoundaries::new(root, project, configuration);
    let identities = paths.into_iter().map(|path| {
        ProjectSourceIdentity::new(root.to_string_lossy().into_owned(), project.package.clone(), path)
    }).collect::<Vec<_>>();
    let mut selected = HashSet::with_capacity(identities.len());
    for identity in &identities {
        boundaries.validate(identity)?;
        if texts.contains_key(identity) || !selected.insert(identity) {
            return Err(format!("dormant source was already selected: {}", identity.path.as_path().display()).into());
        }
    }
    identities.into_iter().map(|identity| {
        let text = if let Some(checkout) = checkout {
            let mut file = checkout.source(identity.path.as_path())?
                .ok_or_else(|| format!("missing declared Git source {}", identity.path.as_path().display()))?;
            let mut text = String::new();
            file.read_to_string(&mut text).map_err(|error|
                format!("failed to read declared Git source {}: {error}", identity.path.as_path().display())
            )?;
            text
        } else {
            let path = root.join(identity.path.as_path());
            let resolved = path.canonicalize().map_err(|error|
                format!("failed to resolve dormant source {}: {error}", identity.path.as_path().display())
            )?;
            if resolved != path || !resolved.is_file() {
                return Err(format!("dormant source must be a regular non-aliased file: {}", identity.path.as_path().display()).into());
            }
            fs::read_to_string(&resolved).map_err(|error|
                format!("failed to read dormant source {}: {error}", identity.path.as_path().display())
            )?
        };
        let source = canonical_source_identity(identity.project.clone(), &identity.package, &identity.path, &text);
        let (text, proof) = wosy_compiler::parse_proof_source(source, text, &project.comment_categories)
            .map_err(canonical_syntax_failure)?;
        texts.insert(identity, text);
        Ok(proof)
    }).collect()
}

#[cfg(feature = "internal-checker")]
pub(crate) fn declared_package_proof_paths(
    root: &std::path::Path, project: &ProjectContext, configuration: &ProjectConfiguration,
    directory: &PackageRelativePath, checkout: Option<&wosy_project::packages::GitDirectory>,
) -> Result<Vec<PackageRelativePath>, CanonicalLoadFailure> {
    use std::io::ErrorKind;
    use std::path::Component;

    let boundaries = DormantSourceBoundaries::new(root, project, configuration);
    let identity = |path| ProjectSourceIdentity::new(root.to_string_lossy().into_owned(), project.package.clone(), path);
    boundaries.validate(&identity(directory.clone()))?;
    if let Some(checkout) = checkout {
        let paths = checkout.declared_checker_sources(directory)?;
        for path in &paths { boundaries.validate(&identity(path.clone()))?; }
        return Ok(paths);
    }
    let source_root = directory.as_path();
    let reserved = |name: &std::ffi::OsStr| matches!(name.to_str(), Some(".git" | ".wosy" | "deps" | "patches" | "references"));
    if source_root.components().any(|part| matches!(part, Component::Normal(name) if reserved(name))) {
        return Err("declared package source root uses a reserved directory".to_owned().into());
    }
    let source_absolute = root.join(source_root);
    if source_absolute.canonicalize().ok().as_ref() != Some(&source_absolute) || !source_absolute.is_dir() {
        return Err("declared package source root is not a non-aliased directory".to_owned().into());
    }

    let mut pending = vec![source_absolute.clone()];
    let mut paths = Vec::new();
    while let Some(directory) = pending.pop() {
        let manifest = directory.join("wosy.toml");
        match fs::symlink_metadata(&manifest) {
            Ok(metadata) => {
                if !metadata.is_file() || manifest.canonicalize().ok().as_ref() != Some(&manifest) {
                    return Err(format!("nested package manifest is not a non-aliased regular file: {}", manifest.display()).into());
                }
                ProjectContext::read_package_identity(&manifest)
                    .map_err(|error| format!("invalid nested package identity {}: {error}", manifest.display()))?;
                if directory == source_absolute {
                    return Err("declared package source root is a separate package".to_owned().into());
                }
                continue;
            }
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            Err(error) => return Err(format!("could not inspect package boundary {}: {error}", directory.display()).into()),
        }
        let mut entries = fs::read_dir(&directory)
            .and_then(|entries| entries.collect::<Result<Vec<_>, _>>())
            .map_err(|error| format!("could not list package sources {}: {error}", directory.display()))?;
        entries.sort_by_cached_key(|entry| entry.file_name());
        for entry in entries {
            if reserved(&entry.file_name()) {
                continue;
            }
            let path = entry.path();
            let relative = path.strip_prefix(root).map_err(|_| "source path left the current package".to_owned())?;
            if boundaries.dependency_prefixes.iter().any(|prefix| relative.starts_with(prefix)) {
                continue;
            }
            let ty = entry.file_type().map_err(|error| format!("could not inspect package path {}: {error}", path.display()))?;
            if ty.is_symlink() {
                return Err(format!("package source path is aliased: {}", relative.display()).into());
            }
            if ty.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|extension| extension == "w") {
                if !ty.is_file() {
                    return Err(format!("package source is not a regular file: {}", relative.display()).into());
                }
                let spelling = relative.components().map(|part| match part {
                    Component::Normal(name) => name.to_str(),
                    _ => None,
                }).collect::<Option<Vec<_>>>().ok_or_else(|| "package source path must be UTF-8 and relative".to_owned())?
                    .join("/");
                let selected = identity(PackageRelativePath::source_file(spelling.into())?);
                boundaries.validate(&selected)?;
                paths.push(selected.path);
            }
        }
    }
    paths.sort_unstable();
    Ok(paths)
}

pub(crate) fn load_canonical_project_inputs(
    root: &std::path::Path,
    project: &ProjectContext,
    configuration: &ProjectConfiguration,
    purpose: CanonicalLoadPurpose,
    mut on_extraction: impl FnMut(),
) -> Result<CanonicalProjectInputs, CanonicalLoadFailure> {
    let root_path = PackageRelativePath::source_file(project.source_root.clone())?;
    let root_project = root.to_string_lossy().into_owned();
    let packages = NamespacePackages {
        root_name: &project.package,
        root_source: configuration.module_source_root.as_ref(),
        dependencies: &configuration.resolved_packages,
    };
    let mut discovered = HashMap::from([(
        project.package.as_str(),
        HashSet::from([root_path.clone()]),
    )]);
    #[cfg(feature = "internal-checker")]
    let own_checkout = match &purpose {
        CanonicalLoadPurpose::PackageProofs(_, checkout) => checkout.as_ref(),
        _ => None,
    };
    #[cfg(not(feature = "internal-checker"))]
    let own_checkout: Option<&wosy_project::packages::GitDirectory> = None;
    let root_file = own_checkout.map(|checkout| {
        checkout.source(root_path.as_path())?.ok_or_else(|| "managed Git primary source is missing".to_owned())
    }).transpose()?;
    let mut pending = VecDeque::from([(project.package.as_str(), root_path, root_file)]);
    #[cfg(feature = "internal-checker")]
    let dormant_roots = match &purpose {
        CanonicalLoadPurpose::PackageProofs(sources, _) => {
            let mut paths: Vec<_> = sources.iter().cloned().collect();
            paths.sort_unstable();
            let mut roots = Vec::with_capacity(paths.len());
            for path in paths {
                if !discovered.get_mut(project.package.as_str()).unwrap().insert(path.clone()) {
                    continue;
                }
                let checked_source = own_checkout.map(|checkout| {
                    checkout.source(path.as_path())?.ok_or_else(||
                        format!("missing declared Git source {}", path.as_path().display()))
                }).transpose()?;
                roots.push(ProjectSourceIdentity::new(root_project.clone(),project.package.clone(),path.clone()));
                pending.push_back((project.package.as_str(),path,checked_source));
            }
            roots
        }
        _ => Vec::new(),
    };
    let mut root_node = None;
    let mut nodes = Vec::new();
    let mut declarations_by_path = BTreeMap::new();
    let mut texts = BTreeMap::new();

    while let Some((package, path, checked_git_source)) = pending.pop_front() {
        let (package_root, project_identity) = if package == project.package {
            (root, root_project.as_str())
        } else {
            let resolved = configuration
                .resolved_packages
                .get(package)
                .ok_or_else(|| format!("dependency package {package} is missing"))?;
            (
                resolved.project_root.as_path(),
                resolved.identity.project.as_str(),
            )
        };
        let source_path = package_root.join(path.as_path());
        #[cfg(feature = "internal-checker")]
        if let CanonicalLoadPurpose::PackageProofs(sources, checkout) = &purpose {
            if package == project.package
                && (!sources.contains(&path)
                    || if checkout.is_some() { checked_git_source.is_none() }
                       else { source_path.canonicalize().ok().as_ref() != Some(&source_path) })
            {
                return Err(format!("reachable source is outside the declared package source tree or aliased: {}",
                    path.as_path().display()).into());
            }
        }
        let read_error = |error| format!("failed to read {}: {error}", source_path.display());
        let text = if let Some(mut file) = checked_git_source {
            // Read the same verified Git entry that was opened during
            // namespace discovery, never reopen the displayed host path.
            let mut text = String::new();
            file.read_to_string(&mut text).map_err(read_error)?;
            text
        } else {
            fs::read_to_string(&source_path).map_err(read_error)?
        };
        let source = canonical_source_identity(project_identity.to_owned(), package, &path, &text);
        #[cfg(feature = "internal-checker")]
        let parse_proofs = match &purpose {
            CanonicalLoadPurpose::PackageProofs(..) => true,
            CanonicalLoadPurpose::LocalProofs => package == project.package,
            CanonicalLoadPurpose::Proof(selected) => package == project.package && selected.contains(&path),
            _ => false,
        };
        let (text, declarations) = match &purpose {
            #[cfg(feature = "internal-checker")]
            _ if parse_proofs => {
                let parse = if matches!(&purpose, CanonicalLoadPurpose::LocalProofs | CanonicalLoadPurpose::PackageProofs(..)) {
                    if root_node.is_some() {
                        wosy_compiler::parse_configured_proof_source
                    } else {
                        wosy_compiler::parse_configured_root_proof_source
                    }
                } else {
                    wosy_compiler::parse_proof_source
                };
                let (text, proof) = parse(source, text, &project.comment_categories).map_err(canonical_syntax_failure)?;
                (text, CanonicalSourceDeclarations::Proof(proof))
            }
            _ => {
                let (text, declarations) = parse_canonical_ordinary_source(
                    source, text, &project.comment_categories,
                    matches!(&purpose, CanonicalLoadPurpose::Build(_)),
                    #[cfg(feature = "internal-checker")]
                    matches!(&purpose, CanonicalLoadPurpose::Check | CanonicalLoadPurpose::PackageProofs(..) | CanonicalLoadPurpose::LocalProofs),
                    match &purpose {
                        CanonicalLoadPurpose::Build(persist) => persist.map(|persist| (root, persist)),
                        #[cfg(feature = "internal-checker")]
                        CanonicalLoadPurpose::Check | CanonicalLoadPurpose::Proof(_) | CanonicalLoadPurpose::LocalProofs
                            | CanonicalLoadPurpose::PackageProofs(..) => None,
                    },
                )?;
                (text, CanonicalSourceDeclarations::Ordinary(declarations))
            }
        };
        on_extraction();
        let source = declarations.declarations().source();
        let mut namespace_edges = Vec::new();
        for namespace in declarations.declarations().namespaces() {
            let module_path = serde_json::from_str::<String>(&namespace.path)
                .map_err(|error| format!("invalid namespace path: {error}"))?;
            let module_path = PackageRelativePath::source_file(module_path.into())
                .map_err(|error| format!("{}: {error}", path.as_path().display()))?;
            let module = packages.resolve(&namespace.package, &module_path)
                .ok_or_else(|| format!("dependency package {} is missing", namespace.package))?;
            let target_package = module.package;
            let already_discovered = discovered
                .get(target_package)
                .is_some_and(|paths| paths.contains(module.path.as_ref()));
            if !already_discovered {
                let checkout = if target_package == project.package { own_checkout }
                    else { configuration.git_package(target_package)?.map(|(_, checkout)| checkout) };
                let available = if let Some(checkout) = checkout {
                    checkout.source(module.path.as_path())?.map(Some)
                } else {
                    let target_root = module.dependency.map_or(root, |resolved| resolved.project_root.as_path());
                    target_root.join(module.path.as_path()).is_file().then_some(None)
                };
                if let Some(checked_git_source) = available {
                    let target_path = module.path.into_owned();
                    discovered
                        .entry(target_package)
                        .or_default()
                        .insert(target_path.clone());
                    pending.push_back((target_package, target_path, checked_git_source));
                }
            }
            namespace_edges.push(NamespaceEdgeInput {
                origin: namespace.package.clone(),
                path: module_path,
                binding: namespace.binding.clone(),
                span: ProjectSourceSpan {
                    source: ProjectSourceIdentity::new(
                        source.project.clone(),
                        source.package.clone(),
                        path.clone(),
                    ),
                    range: wosy_project::ByteSpan::new(namespace.span.start, namespace.span.end),
                },
            });
        }
        let graph_source = ProjectSourceIdentity::new(
            source.project.clone(),
            source.package.clone(),
            path.clone(),
        );
        let node = SourceNodeInput {
            source: graph_source.clone(),
            content_revision: ContentRevision(source.revision.clone()),
            namespace_edges,
        };
        if root_node.is_none() {
            root_node = Some(node);
        } else {
            nodes.push(node);
        }
        declarations_by_path.insert((package, path), declarations);
        texts.insert(graph_source, text);
    }
    drop((discovered, pending));

    let root_node = root_node.ok_or_else(|| "project root source is missing".to_owned())?;
    #[cfg(feature = "internal-checker")]
    let graph = wosy_project::load_source_graph_with_dormant_roots(&packages, root_node, nodes, &dormant_roots);
    #[cfg(not(feature = "internal-checker"))]
    let graph = wosy_project::load_reachable_source_graph(&packages, root_node, nodes);
    let graph = match graph {
        Ok(graph) => graph,
        Err(error) => return Err(CanonicalLoadFailure::Graph { error, texts }),
    };
    let source_identities: Vec<_> = graph.nodes.iter()
        .map(|node| compiler_source_identity(&node.source, &node.content_revision))
        .collect();
    let mut project_declarations = Vec::with_capacity(graph.nodes.len());
    #[cfg(feature = "internal-checker")]
    let mut proofs = BTreeMap::new();
    #[cfg(feature = "internal-checker")]
    let mut reached_dependency_proofs = Vec::new();
    let mut derivation_diagnostics = Vec::new();
    for node in &graph.nodes {
        let declarations = declarations_by_path
            .remove(&(node.source.package.as_str(), node.source.path.clone()))
            .ok_or_else(|| {
                format!(
                    "missing canonical CST for {}",
                    node.source.path.as_path().display()
                )
            })?;
        derivation_diagnostics.extend_from_slice(declarations.declarations().diagnostics());
        let namespace_bindings = node
            .namespace_edges
            .iter()
            .map(|edge| ScalarNamespaceBinding {
                binding: edge.binding.clone(),
                target: source_identities[edge.target.0].clone(),
                span: wosy_syntax::ByteSpan::new(edge.span.range.start, edge.span.range.end),
            })
            .collect();
        match declarations {
            CanonicalSourceDeclarations::Ordinary(declarations) => project_declarations.push((declarations, namespace_bindings)),
            #[cfg(feature = "internal-checker")]
            CanonicalSourceDeclarations::Proof(declarations) => {
                if node.source.package == project.package {
                    proofs.insert(node.source.path.clone(), (declarations, namespace_bindings));
                } else {
                    reached_dependency_proofs.push((declarations, namespace_bindings));
                }
            }
        }
    }
    if !derivation_diagnostics.is_empty() {
        return Err(CanonicalLoadFailure::Derivation { diagnostics: derivation_diagnostics, texts });
    }
    let initialization_order = graph
        .initialization_order
        .iter()
        .map(|id| source_identities[id.0].clone())
        .collect();
    Ok(CanonicalProjectInputs {
        declarations: project_declarations,
        initialization_order,
        graph,
        texts,
        #[cfg(feature = "internal-checker")]
        proofs,
        #[cfg(feature = "internal-checker")]
        reached_dependency_proofs,
    })
}

pub(crate) fn compiler_source_identity(
    source: &ProjectSourceIdentity,
    revision: &ContentRevision,
) -> SourceIdentity {
    SourceIdentity::new(
        source.project.clone(),
        source.package.clone(),
        source.path.as_path().to_string_lossy().replace('\\', "/"),
        revision.0.clone(),
    )
}
