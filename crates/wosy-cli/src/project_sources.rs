//! Shared source observation and namespace discovery for the ordinary CLI.
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use tokio::time::Instant;
use wosy_compiler::ScalarSourceDeclarations;
use wosy_project::{
    load_source_graph_with_roots, ContentRevision, GraphLoadError, NamespaceEdgeInput,
    NamespacePackages, PackageRelativePath, ProjectConfiguration, ProjectContext, SourceGraph,
    SourceIdentity, SourceNodeInput, SourceObservation, SourceSpan,
};
use wosy_protocol::{CheckRootScope, Import};

/// Preserve the ordinary graph's first-discovery provenance ordering.
pub fn observations(graph: SourceGraph) -> Vec<SourceObservation> {
    graph.nodes.into_iter().map(|node| SourceObservation { source: node.source, content_revision: node.content_revision }).collect()
}

pub fn imports(declarations: &ScalarSourceDeclarations) -> Result<Vec<Import>, String> {
    declarations.namespaces().map(|ns| Import::from_tokens(
        &ns.package, &ns.path, &ns.binding, ns.span.start, ns.span.end,
    )).collect()
}

/// Each source is read and observed once. The observer supplies imports from
/// fresh CST declarations or a matching persisted observation.
pub enum Error<E = String> {
    Observe(E),
    Graph(GraphLoadError),
}

impl<E: From<String>> From<String> for Error<E> {
    fn from(message: String) -> Self {
        Self::Observe(message.into())
    }
}

pub fn load(
    root: &Path,
    project: &ProjectContext,
    configuration: &ProjectConfiguration,
    observe: impl FnMut(&SourceIdentity, &ContentRevision, String) -> Result<Vec<Import>, String>,
) -> Result<SourceGraph, Error> {
    load_with_reader(root, project, configuration, read_source, observe)
}

pub(crate) fn read_source(
    path: &Path, opened: Option<fs::File>,
) -> Result<(ContentRevision, String), String> {
    let read_error = |error| format!("failed to read {}: {error}", path.display());
    let text = if let Some(mut file) = opened {
        let mut text = String::new();
        file.read_to_string(&mut text).map_err(read_error)?;
        text
    } else {
        fs::read_to_string(path).map_err(read_error)?
    };
    Ok((revision(blake3::hash(text.as_bytes())), text))
}

/// Read one live regular source under an explicit caller ceiling.
#[cfg(target_os = "linux")]
pub(crate) fn read_bounded_regular_source(
    path: &Path, opened: Option<fs::File>, max_bytes: usize,
) -> Result<(ContentRevision, String), String> {
    read_regular_source(path, opened, Some(max_bytes))
}

/// Capture exactly one opened source. Without an explicit ceiling, use the
/// opened file's measured length and fail if it changes during the read.
#[cfg(target_os = "linux")]
pub(crate) fn read_regular_source(
    path: &Path, opened: Option<fs::File>, max_bytes: Option<usize>,
) -> Result<(ContentRevision, String), String> {
    use std::os::unix::fs::MetadataExt;

    let read_error = |error| format!("failed to read {}: {error}", path.display());
    let mut file = match opened { Some(file) => file, None => wosy_project::open_live_source(path).map_err(read_error)? };
    let before = file.metadata().map_err(read_error)?;
    if !before.is_file() { return Err("preview source must be a regular file".into()); }
    let (limit, overflow) = if let Some(max) = max_bytes {
        let limit = max as u64;
        if before.len() > limit { return Err("preview source exceeds the authored byte budget".into()); }
        (limit, "preview source exceeds the authored byte budget")
    } else {
        // Authored CST and source metadata represent byte offsets by u32.
        let length = u32::try_from(before.len()).map_err(|_| "preview source exceeds the authored byte range")?;
        (u64::from(length), "preview source changed during observation")
    };
    let mut bytes = Vec::new();
    (&mut file).take(limit.saturating_add(1)).read_to_end(&mut bytes).map_err(read_error)?;
    if bytes.len() as u64 > limit { return Err(overflow.into()); }
    if max_bytes.is_none() {
        let after = file.metadata().map_err(read_error)?;
        let version = |metadata: &fs::Metadata| {
            (metadata.len(), metadata.mtime(), metadata.mtime_nsec(), metadata.ctime(), metadata.ctime_nsec())
        };
        if bytes.len() as u64 != before.len() || version(&before) != version(&after) {
            return Err("preview source changed during observation".into());
        }
    }
    let text = String::from_utf8(bytes).map_err(|error| format!("failed to read {}: {error}", path.display()))?;
    Ok((revision(blake3::hash(text.as_bytes())), text))
}

fn revision(hash: blake3::Hash) -> ContentRevision {
    ContentRevision(hash.to_hex().to_string())
}

/// Used only to compare live bytes with a previously parsed authored root.
/// The aggregate cap is shared by the root and all reachable source files.
pub(crate) struct LiveSourceReader {
    remaining: usize,
    deadline: Option<Instant>,
}

impl LiveSourceReader {
    pub(crate) fn new(bytes: usize, deadline: impl Into<Option<Instant>>) -> Self { Self { remaining: bytes, deadline: deadline.into() } }

    pub(crate) fn check_time(&self) -> io::Result<()> {
        require_live_time(self.deadline)
    }

    pub(crate) fn observe(&mut self, path: &Path, opened: Option<fs::File>) -> io::Result<ContentRevision> {
        self.check_time()?;
        let mut file = match opened { Some(file) => file, None => wosy_project::open_live_source(path)? };
        self.check_time()?;
        let info = file.metadata()?;
        self.check_time()?;
        if !info.is_file() { return Err(io::Error::other("live authored source must be a regular file")); }
        if info.len() > self.remaining as u64 { return Err(source_budget_exceeded()); }
        let deadline = self.deadline;
        read_live_revision(&mut file, &mut self.remaining, || require_live_time(deadline))
    }
}

fn require_live_time(deadline: impl Into<Option<Instant>>) -> io::Result<()> {
    if deadline.into().is_none_or(|deadline| Instant::now() < deadline) { Ok(()) }
    else { Err(io::Error::new(io::ErrorKind::TimedOut, "diagnostic session deadline elapsed")) }
}

fn source_budget_exceeded() -> io::Error {
    io::Error::other("live authored source exceeds the byte budget")
}

fn read_live_revision(
    file: &mut impl Read, remaining: &mut usize, mut check_time: impl FnMut() -> io::Result<()>,
) -> io::Result<ContentRevision> {
    let mut hash = blake3::Hasher::new();
    let mut scratch = [0u8; 8192];
    loop {
        check_time()?;
        // A single overflow sentinel detects growth after the metadata
        // observation. Its byte is never admitted or retained.
        let end = scratch.len().min(remaining.saturating_add(1));
        let read = match file.read(&mut scratch[..end]) {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            other => other?,
        };
        check_time()?;
        if read == 0 { return Ok(revision(hash.finalize())); }
        *remaining = remaining.checked_sub(read).ok_or_else(source_budget_exceeded)?;
        hash.update(&scratch[..read]);
    }
}

/// Source traversal and namespace resolution are shared by parsing and live
/// digest probes. The latter need not retain the file text.
pub(crate) fn load_with_reader<E: From<String>, S>(
    root: &Path,
    project: &ProjectContext,
    configuration: &ProjectConfiguration,
    read: impl FnMut(&Path, Option<fs::File>) -> Result<(ContentRevision, S), E>,
    observe: impl FnMut(&SourceIdentity, &ContentRevision, S) -> Result<Vec<Import>, E>,
) -> Result<SourceGraph, Error<E>> {
    load_with_dependency_roots(root, project, configuration, CheckRootScope::MainFlow, read, observe).map(|(graph, _)| graph)
}

pub(crate) struct CheckRootRoster {
    pub primary: Option<Vec<SourceIdentity>>,
    pub dependencies: Option<Vec<SourceIdentity>>,
    pub dependency_entries: std::collections::BTreeMap<String,SourceIdentity>,
}

/// Select extra authored roots from the resolved package set without
/// fabricating import edges or separating source observation from custody.
pub(crate) fn load_with_dependency_roots<E: From<String>, S>(
    root: &Path,
    project: &ProjectContext,
    configuration: &ProjectConfiguration,
    scope: CheckRootScope,
    mut read: impl FnMut(&Path, Option<fs::File>) -> Result<(ContentRevision, S), E>,
    mut observe: impl FnMut(&SourceIdentity, &ContentRevision, S) -> Result<Vec<Import>, E>,
) -> Result<(SourceGraph, CheckRootRoster), Error<E>> {
    let root_path = PackageRelativePath::new(project.source_root.clone())?;
    let root_project = root.to_string_lossy().into_owned();
    let packages = NamespacePackages {
        root_name: &project.package,
        root_source: configuration.module_source_root.as_ref(),
        dependencies: &configuration.resolved_packages,
    };
    let mut discovered = HashMap::from([(
        project.package.clone(),
        HashSet::from([root_path.clone()]),
    )]);
    let mut pending = VecDeque::from([(project.package.clone(), root_path, None::<fs::File>)]);
    let mut enqueue = |source: &SourceIdentity, opened| {
        if discovered.entry(source.package.clone()).or_default().insert(source.path.clone()) {
            pending.push_back((source.package.clone(), source.path.clone(), opened));
        }
    };
    let primary = if scope.primary() {
        let roots = configuration.primary_package_sources(root, project)?.into_iter()
            .filter(|source| source.path.as_path() != project.source_root.as_path()).collect::<Vec<_>>();
        for source in &roots { enqueue(source, None); }
        Some(roots)
    } else { None };
    let dependency_entries=if scope.dependencies() {configuration.dependency_check_entries()?}
        else {std::collections::BTreeMap::new()};
    let dependencies = if scope.dependencies() {
        let mut roots = Vec::new();
        for (source, opened) in configuration.resolved_dependency_sources()? {
            enqueue(&source, opened);
            roots.push(source);
        }
        for (name,source) in &dependency_entries {
            if !roots.contains(source) {
                let opened=if let Some((_,checkout))=configuration.git_package(name)? {
                    Some(checkout.source(source.path.as_path())?
                        .ok_or_else(||format!("dependency {name} target source is missing"))?)
                } else {None};
                enqueue(source, opened);
                roots.push(source.clone());
            }
        }
        roots.sort_unstable_by(|left,right| (&left.package,&left.path).cmp(&(&right.package,&right.path)));
        Some(roots)
    } else { None };
    let mut nodes = Vec::new();

    while let Some((package, path, checked_git_source)) = pending.pop_front() {
        let (package_root, project_identity) = if package == project.package {
            (root, root_project.clone())
        } else {
            let resolved = configuration
                .resolved_packages
                .get(&package)
                .ok_or_else(|| format!("dependency package {package} is missing"))?;
            (resolved.project_root.as_path(), resolved.identity.project.clone())
        };
        let source_path = package_root.join(path.as_path());
        let (revision, text) = read(&source_path, checked_git_source).map_err(Error::Observe)?;
        let source = SourceIdentity::new(project_identity, package.to_owned(), path);
        let imports = observe(&source, &revision, text).map_err(Error::Observe)?;
        let mut namespace_edges = Vec::with_capacity(imports.len());
        for Import { origin, path, binding, span } in imports {
            let module = packages
                .resolve(&origin, &path)
                .ok_or_else(|| format!("dependency package {origin} is missing"))?;
            let target = module.package;
            let already_discovered = discovered
                .get(target)
                .is_some_and(|paths| paths.contains(module.path.as_ref()));
            if !already_discovered {
                let available = if let Some((_, checkout)) = configuration.git_package(target)? {
                    checkout.source(module.path.as_path())?.map(Some)
                } else {
                    let dir = module.dependency.map_or(root, |p| p.project_root.as_path());
                    dir.join(module.path.as_path()).is_file().then_some(None)
                };
                if let Some(checked_git_source) = available {
                    let target_path = module.path.into_owned();
                    discovered.entry(target.to_owned()).or_default().insert(target_path.clone());
                    pending.push_back((target.to_owned(), target_path, checked_git_source));
                }
            }
            namespace_edges.push(NamespaceEdgeInput {
                origin,
                path,
                binding,
                span: SourceSpan { source: source.clone(), range: span },
            });
        }
        nodes.push(SourceNodeInput {
            source,
            content_revision: revision,
            namespace_edges,
        });
    }
    let mut nodes = nodes.into_iter();
    let entry = nodes.next().ok_or_else(|| "project root source is missing".to_owned())?;
    let mut remaining: HashMap<_, _> = nodes.map(|node| (node.source.clone(), node)).collect();
    let additional = primary.iter().chain(&dependencies).flatten().map(|root| remaining.remove(root)
        .ok_or_else(|| format!("resolved source {} was not observed", root.path.as_path().display())))
        .collect::<Result<_, _>>()?;
    let available=remaining.into_values().collect();
    load_source_graph_with_roots(&packages, entry, additional, available)
        .map(|graph| (graph, CheckRootRoster {primary, dependencies, dependency_entries})).map_err(Error::Graph)
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires a disposable regular file larger than one read chunk"]
    fn live_source_deadline_stops_after_one_completed_file_read() {
        use std::io::Seek;
        use std::time::Duration;

        let path = std::path::PathBuf::from(std::env::var_os("WOSY_LIVE_DEADLINE_SOURCE").unwrap());
        let mut file = wosy_project::open_live_source(&path).unwrap();
        let metadata = file.metadata().unwrap();
        let mut remaining = metadata.len() as usize;
        assert!(metadata.is_file() && remaining > 8192);
        let mut polls = 0;
        let mut expiry = Instant::now() + Duration::from_secs(60);
        let error = read_live_revision(&mut file, &mut remaining, || {
            polls += 1;
            if polls == 2 { expiry = Instant::now(); }
            require_live_time(expiry)
        }).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::TimedOut);
        assert_eq!(polls, 2);
        assert_eq!(file.stream_position().unwrap(), 8192);
        // The chunk returned at the expiry cut was never hashed or charged.
        assert_eq!(remaining as u64, file.metadata().unwrap().len());
    }
}
