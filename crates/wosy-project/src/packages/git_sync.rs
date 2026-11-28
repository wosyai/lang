use super::{git_wire::{self, GitOid, GitTreeOid}, graph, load_git, load_local_declarations, GitDirectory, GitProject, LockedInputId, LockedPackage, ProjectSnapshot, DEPS};
use super::patches::{GitOverlay, PatchStack, PatchStackId};
use crate::{dependency_diagnostic, project_dependencies, scalar_string, DependencyDeclaration, DependencySource, GitSource};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(any(all(target_os = "linux", test), not(any(target_os = "linux", target_os = "macos"))))]
use std::fs;
use std::fs::File;
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
use std::fs::OpenOptions;
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use toml_edit::Item;

pub(super) const PINS: &str = ".wosy-pins";

#[cfg(windows)]
pub fn sync_dependencies(root: &Path) -> Result<(), String> {
    use super::snapshot::windows::native_git_backend::Writer;
    let snapshot = ProjectSnapshot::native_writer(root)?;
    let manifest = snapshot.manifest()?;
    let native = std::cell::RefCell::new(None);
    sync_dependencies_from(snapshot.root(), &snapshot, || {
        let mut slot = native.borrow_mut();
        let writer = slot.insert(Writer::open(&snapshot.windows, snapshot.root())?);
        writer.project()
    }, |_, stage| {
        let held = native.borrow();
        let writer = held.as_ref().ok_or("native Git plan lost its writer")?;
        let pins = snapshot.parsed_lock()?.ok_or("native Git sync requires an exact lock")?;
        snapshot.require_unchanged(&manifest)?;
        writer.publish(stage, pins, &manifest,
            snapshot.lock_bytes()?.ok_or("native Git sync requires lock bytes")?, None)
    })
}

#[cfg(not(windows))]
pub fn sync_dependencies(root: &Path) -> Result<(), String> {
    let snapshot = ProjectSnapshot::sync(root)?;
    sync_dependencies_from(root, &snapshot, || snapshot.git_project(), |git, staging| staging.publish(git))
}

pub(super) fn sync_dependencies_from(
    root: &Path,
    snapshot: &ProjectSnapshot,
    open_git: impl Fn() -> Result<GitProject, String>,
    publish: impl FnOnce(&GitProject, Staging) -> Result<(), String>,
) -> Result<(), String> {
    let document = toml_edit::ImDocument::parse(snapshot.manifest()?).map_err(|error| error.to_string())?;
    let package = document.get("package").and_then(Item::as_table)
        .ok_or_else(|| "package is missing".to_owned())?;
    let package = scalar_string(package, "name")?;
    let dependencies = project_dependencies(root, &package, &document)?;
    let mut git = None;
    let mut downloads = Staging::default();
    #[cfg(windows)]
    let mut retained = BTreeMap::new();
    let resolution = graph::resolve(root, &package, &dependencies, |binding, parent, declaration| {
        let name = declaration.name.as_str();
        match binding {
            graph::Binding::Local(_) => load_local_declarations(parent, declaration),
            graph::Binding::Git(requirement) => {
                let pin = snapshot.pin_for(name, requirement)?;
                if git.is_none() {
                    git = Some(open_git()?);
                }
                let git = git.as_ref().expect("opened Git project");
                let stack = PatchStack::load(&git.directory, name)?;
                let mut install = None;
                let mut live = None;
                let checkout = if let Some(installed) = git.installed(name, pin)? {
                    let actual = installed.working_tree()?;
                    let stack_changed = installed.stack != stack.identity();
                    let pristine = if stack_changed && installed.baseline.is_none() {
                        Some(downloads.pristine(git, name, pin)?)
                    } else {
                        None
                    };
                    let baseline = installed.baseline.or_else(|| pristine.as_ref().map(|pristine| pristine.identity.working));
                    let unchanged = installed_tree_matches(pin, baseline, &actual);
                    if !unchanged {
                        return Err(dirty_checkout(git, name));
                    }
                    if stack_changed {
                        let before = PreviousCheckout { checkout: installed.checkout, baseline: actual.working };
                        let (checkout, working) = if let Some(pristine) = pristine {
                            downloads.replay(git, name, &pristine, &stack)?
                        } else {
                            downloads.overlay(git, name, pin, &stack)?
                        };
                        install = Some((working, Some(before)));
                        checkout
                    } else {
                        let checkout = installed.checkout.clone();
                        live = Some(installed);
                        checkout
                    }
                } else {
                    let (checkout, working) = downloads.overlay(git, name, pin, &stack)?;
                    install = Some((working, None));
                    checkout
                };
                let loaded = load_git(root, declaration, checkout.clone(), pin, None)?;
                let routes = FrozenRoutes::capture(&loaded.dependencies);
                if let Some((working, previous)) = install {
                    downloads.prepare_install(git, name, pin, &stack, checkout, working, previous, &routes)?;
                } else if let Some(live) = live {
                    if let Some(baseline) = live.baseline {
                        #[cfg(windows)]
                        if git.directory.is_detached_windows() {
                            retained.insert(name.to_string(), (
                                pin.clone(), stack, live.checkout, baseline, routes.clone(),
                                live.routes.as_ref() != Some(&routes),
                            ));
                        } else if live.routes.as_ref() != Some(&routes) {
                            downloads.refresh_receipt(git, name, pin, &stack, live.checkout, baseline, &routes)?;
                        }
                        #[cfg(not(windows))]
                        if live.routes.as_ref() != Some(&routes) {
                            downloads.refresh_receipt(git, name, pin, &stack, live.checkout, baseline, &routes)?;
                        }
                    }
                }
                Ok(loaded)

            }
        }
    })?;
    snapshot.check_reached(&resolution.git_packages)?;
    // The walk retains checkouts for manifest and route resolution. It is
    // complete: transfer custody to the publication plan, not to those
    // read-only handles, which do not share delete on Windows.
    drop(resolution);
    if let Some(git) = &git {
        #[cfg(windows)]
        if git.directory.is_detached_windows() && (downloads.windows_has_pending()
            || retained.values().any(|(_, _, _, _, _, refresh)| *refresh)) {
            for (name, (pin, stack, checkout, baseline, routes, _)) in retained {
                let (staged, working) = downloads.overlay(git, &name, &pin, &stack)?;
                downloads.prepare_install(git, &name, &pin, &stack, staged, working,
                    Some(PreviousCheckout { checkout, baseline }), &routes)?;
            }
        }
        publish(git, downloads)?;
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Staging {
    stage: Option<Stage>,
    pending: Vec<PendingInstall>,
    retirements: Vec<Retirement>,
    #[cfg(windows)]
    fixture_modes: BTreeMap<String, BTreeSet<String>>,
    tips: BTreeMap<String, (StagedRepository, GitOid)>,
    exact: BTreeMap<(String, GitOid), StagedRepository>,
    ancestry: BTreeSet<(String, GitOid, GitOid)>,
}

/// A bare object repository beneath one private stage, never a caller-provided
/// path. Object-only commands can enter the held stage and use this name
/// without looking up its display path again.
#[derive(Clone)]
pub(super) struct StagedRepository(PathBuf);

impl StagedRepository {
    fn for_slot(slot: &str) -> Result<Self, String> {
        let name = Path::new(slot);
        if !matches!(name.components().next(), Some(std::path::Component::Normal(component))
            if component == name.as_os_str())
        {
            return Err("invalid private Git repository slot".into());
        }
        Ok(Self(Path::new("repositories").join(name)))
    }

    fn legacy_path(&self, stage: &GitDirectory) -> Result<PathBuf, String> {
        let path = stage.descriptor_path()
            .map_err(|error| format!("cannot address held Git stage for transport: {error}"))?;
        Ok(path.join(&self.0))
    }
}

/// Exact fetched Git object tree and the identities recorded while extracting
/// its blob bytes. Replays can use these objects directly, without re-reading
/// the immutable worktree to rebuild an equivalent Git index.
pub(super) struct PristinePackage {
    pub(super) checkout: GitDirectory,
    pub(super) identity: TreeIdentity,
    pub(super) tree: GitTreeOid,
    pub(super) repository: StagedRepository,
}

/// One observed working generation. Native Git reads only these frozen files,
/// never a second view of the live checkout.
pub(super) struct FrozenTree {
    pub(super) directory: GitDirectory,
    pub(super) files: BTreeMap<String, (blake3::Hash, bool)>,
    pub(super) working: WorkingTreeId,
}

impl PristinePackage {
    pub(super) fn require_pin_hash(&self, name: &str, pin: &LockedPackage) -> Result<(), String> {
        if pin.source_hash != self.identity.original_v1 {
            return Err(format!(
                "dependency {name} source hash mismatch: expected {}, got {}",
                pin.source_hash, self.identity.original_v1,
            ));
        }
        Ok(())
    }
}

#[cfg(windows)]
#[path = "windows_git_https.rs"]
mod windows_git_https;

#[cfg(target_os = "macos")]
#[path = "darwin_git_local.rs"]
mod darwin_git_local;

struct AuthorizedSource<'a> {
    origin: &'a str,
    #[cfg(target_os = "macos")]
    local: darwin_git_local::LocalOrigin,
    #[cfg(windows)]
    transport: windows_git_https::Transport,
}

impl<'a> AuthorizedSource<'a> {
    fn open(project: &GitProject, source: &'a GitSource) -> Result<Self, String> {
        #[cfg(not(windows))]
        let _ = project;
        Ok(Self {
            origin: &source.origin,
            #[cfg(target_os = "macos")]
            local: darwin_git_local::LocalOrigin::open(&project.directory, &source.origin)?,
            #[cfg(windows)]
            transport: windows_git_https::Transport::open(&project.directory, &source.origin)?,
        })
    }

    fn command(&self, project: &GitDirectory, stage: &GitDirectory, repo: Option<&Path>) -> Result<Command, String> {
        let command = git_command(project, stage, repo)?;
        #[cfg(windows)]
        let command = self.transport.configure(command, stage)?;
        Ok(command)
    }
}

impl Staging {
    pub(super) fn freeze_working(
        &mut self,
        git: &GitProject,
        name: &str,
        live: &GitDirectory,
    ) -> Result<FrozenTree, String> {
        let stage = self.workspace(git)?;
        let slot = Path::new("snapshots").join(name);
        let frozen = stage.ensure_directory(&slot)
            .map_err(|error| format!("cannot stage snapshot for {name}: {error}"))?;
        let mut files = BTreeMap::new();
        collect_tree_files(live, |path, contents, executable| {
            let output = create_stage_file(&frozen, Path::new(path))
                .map_err(|error| format!("cannot stage {name} file {path}: {error}"))?;
            let snapshot = copy_hashed(contents, output)
                .map_err(|error| format!("cannot capture {name} file {path}: {error}"))?;
            files.insert(path.to_owned(), (snapshot, executable));
            Ok(())
        })?;
        let working = identity_from_files(&files).working;
        Ok(FrozenTree { directory: frozen, files, working })
    }

    pub(super) fn prepare_install(
        &mut self,
        git: &GitProject,
        name: &str,
        pin: &LockedPackage,
        stack: &PatchStack,
        checkout: GitDirectory,
        working: WorkingTreeId,
        previous_checkout: Option<PreviousCheckout>,
        routes: &FrozenRoutes,
    ) -> Result<(), String> {
        self.prepare(git, name, pin, stack, checkout, working, previous_checkout, routes, false)
    }

    pub(super) fn refresh_receipt(
        &mut self,
        git: &GitProject,
        name: &str,
        pin: &LockedPackage,
        stack: &PatchStack,
        checkout: GitDirectory,
        baseline: WorkingTreeId,
        routes: &FrozenRoutes,
    ) -> Result<(), String> {
        self.prepare(git, name, pin, stack, checkout, baseline, None, routes, true)
    }

    fn prepare(
        &mut self,
        git: &GitProject,
        name: &str,
        pin: &LockedPackage,
        stack: &PatchStack,
        checkout: GitDirectory,
        working: WorkingTreeId,
        previous_checkout: Option<PreviousCheckout>,
        routes: &FrozenRoutes,
        receipt_only: bool,
    ) -> Result<(), String> {
        let staging = self.workspace(git)?;
        let receipt = Path::new(DEPS).join(PINS).join(name);
        let expected_receipt = overlay_receipt(&git.directory, &checkout, name, pin, stack.identity(), working, routes)?;
        staging.write_new(&receipt, expected_receipt.as_bytes())
            .map_err(|error| format!("cannot stage provenance for {name}: {error}"))?;
        self.pending.push(PendingInstall {
            name: name.to_owned(),
            expected_checkout: checkout.clone(),
            expected_receipt,
            expected_working: working,
            previous_checkout,
            receipt_only,
            destination: git.root.join(DEPS).join(name),
            previous_receipt: false,
            receipt_published: false,
            checkout_published: false,
        });
        Ok(())
    }

    pub(super) fn pristine(
        &mut self,
        git: &GitProject,
        slot: &str,
        pin: &LockedPackage,
    ) -> Result<PristinePackage, String> {
        let pristine = self.fetch(git, slot, &pin.source, &pin.revision)?;
        pristine.require_pin_hash(slot, pin)?;
        Ok(pristine)
    }

    pub(super) fn overlay(
        &mut self,
        git: &GitProject,
        slot: &str,
        pin: &LockedPackage,
        stack: &PatchStack,
    ) -> Result<(GitDirectory, WorkingTreeId), String> {
        let pristine = self.pristine(git, slot, pin)?;
        self.replay(git, slot, &pristine, stack)
    }

    pub(super) fn replay(
        &mut self,
        git: &GitProject,
        slot: &str,
        pristine: &PristinePackage,
        stack: &PatchStack,
    ) -> Result<(GitDirectory, WorkingTreeId), String> {
        if stack.is_empty() {
            return Ok((pristine.checkout.clone(), pristine.identity.working));
        }
        let staging = self.workspace(git)?;
        let overlay = GitOverlay::for_pristine(git, staging, pristine);
        let applied = overlay.apply(slot, &pristine.tree, stack)?;
        let destination = Path::new(DEPS).join(slot);
        // The pristine objects and digest remain available in the private
        // repository; only the effective source tree needs to stay on disk.
        staging.remove_checkout(slot)
            .map_err(|error| format!("cannot replace private pristine stage for {slot}: {error}"))?;
        let identity = overlay.materialize(&applied, &destination)?;
        Ok((staging.checkout(slot)?, identity.working))
    }

    pub(super) fn workspace(&mut self, git: &GitProject) -> Result<&Stage, String> {
        get_stage(&mut self.stage, &git.root, &git.directory)
    }

    pub(super) fn fetch(
        &mut self,
        git: &GitProject,
        slot: &str,
        source: &GitSource,
        revision: &GitOid,
    ) -> Result<PristinePackage, String> {
        #[cfg(not(target_os = "macos"))]
        let authority = AuthorizedSource::open(git, source)?;
        let (checkout, unused_repository, stage) = {
            let staging = self.workspace(git)?;
            let (checkout, repository) = staging.git_paths(slot)?;
            (checkout, repository, staging.handle.clone())
        };
        let key = (source.origin.clone(), revision.clone());
        let repository = if let Some(repository) = self.exact.get(&key) {
            repository.clone()
        } else {
            #[cfg(target_os = "macos")]
            let authority = AuthorizedSource::open(git, source)?;
            fetch_exact(&git.directory, &stage, &unused_repository, &authority, revision)?;
            self.exact.insert(key, unused_repository.clone());
            unused_repository
        };
        let staging = self.stage.as_ref().expect("prepared checkout staging");
        let result = staging.fetched(git, slot, repository, &checkout, source, revision)?;
        #[cfg(windows)]
        self.fixture_modes.insert(slot.to_owned(), result.identity.executable_paths.clone());
        Ok(result)
    }

    pub(super) fn fetch_requirement(
        &mut self,
        git: &GitProject,
        slot: &str,
        requirement: &graph::GitRequirement,
        history: bool,
    ) -> Result<(PristinePackage, GitOid), String> {
        let source = &requirement.source;
        match &requirement.revision {
            Some(revision) => Ok((self.fetch(git, slot, source, revision)?, revision.clone())),
            None => self.fetch_tip_with_history(git, slot, source, history),
        }
    }

    pub(super) fn fetch_tip(
        &mut self,
        git: &GitProject,
        slot: &str,
        source: &GitSource,
    ) -> Result<(PristinePackage, GitOid), String> {
        self.fetch_tip_with_history(git, slot, source, false)
    }

    fn fetch_tip_with_history(
        &mut self,
        git: &GitProject,
        slot: &str,
        source: &GitSource,
        history: bool,
    ) -> Result<(PristinePackage, GitOid), String> {
        #[cfg(not(target_os = "macos"))]
        let authority = AuthorizedSource::open(git, source)?;
        let (checkout, unused_repository, stage) = {
            let staging = self.workspace(git)?;
            let (checkout, repository) = staging.git_paths(slot)?;
            (checkout, repository, staging.handle.clone())
        };
        let (repository, revision) = if let Some(existing) = self.tips.get(&source.origin) {
            existing.clone()
        } else {
            #[cfg(target_os = "macos")]
            let revision = {
                // Local Darwin acquisition imports a complete object store,
                // so both ordinary selection and update have ancestry.
                let _ = history;
                let authority = AuthorizedSource::open(git, source)?;
                authority.local.import(&stage, &unused_repository, None)?
            };
            #[cfg(not(target_os = "macos"))]
            let revision = {
                let mut command = authority.command(&git.directory, &stage, None)?;
                command.args(["clone", "--quiet", "--bare", "--single-branch", "--no-tags", "--no-local", "--template="]);
                if !history {
                    command.arg("--depth=1");
                }
                checked_output(command.arg("--").arg(authority.origin).arg(unused_repository.legacy_path(&stage)?), "clone")?;
                read_oid(&git.directory, &stage, &unused_repository, "HEAD^{commit}")?
            };
            let resolved = (unused_repository, revision);
            self.exact.insert((source.origin.clone(), resolved.1.clone()), resolved.0.clone());
            self.tips.insert(source.origin.clone(), resolved.clone());
            resolved
        };
        let staging = self.stage.as_ref().expect("prepared checkout staging");
        let pristine = staging.fetched(git, slot, repository, &checkout, source, &revision)?;
        #[cfg(windows)]
        self.fixture_modes.insert(slot.to_owned(), pristine.identity.executable_paths.clone());
        Ok((pristine, revision))
    }

    pub(super) fn require_forward(
        &mut self,
        git: &GitProject,
        pristine: &PristinePackage,
        source: &GitSource,
        old: &GitOid,
        new: &GitOid,
    ) -> Result<(), String> {
        if old == new {
            return Ok(());
        }
        let key = (source.origin.clone(), old.clone(), new.clone());
        if self.ancestry.contains(&key) {
            return Ok(());
        }
        let staging = self.stage.as_ref().expect("prepared candidate staging");
        let output = staged_git_command(&git.directory, &staging.handle, &pristine.repository)?
            .args(["merge-base", "--is-ancestor", old.as_str(), new.as_str()])
            .output().map_err(|error| format!("cannot check revision ancestry: {error}"))?;
        match output.status.code() {
            Some(0) => {
                self.ancestry.insert(key);
                Ok(())
            }
            Some(1) => Err(format!(
                "Git origin {} diverged: {} is not an ancestor of {}",
                source.origin, old.as_str(), new.as_str()
            )),
            _ => Err(format!(
                "cannot establish forward history for {} ({} to {}): {}",
                source.origin, old.as_str(), new.as_str(), String::from_utf8_lossy(&output.stderr)
            )),
        }
    }

    pub(super) fn retire(
        &mut self,
        git: &GitProject,
        name: &str,
        previous: Option<PreviousCheckout>,
    ) -> Result<(), String> {
        self.workspace(git)?;
        self.retirements.push(Retirement {
            name: name.to_owned(),
            previous,
            moved_checkout: false,
            moved_receipt: false,
        });
        Ok(())
    }

    #[cfg(windows)]
    pub(super) fn windows_materialize_single_stage(
        &mut self, project: &GitDirectory, name: &str, pin: &LockedPackage,
        move_checkout: impl FnOnce(PathBuf, Vec<u8>) -> Result<GitDirectory, String>,
        write_receipt: impl FnOnce(&str) -> Result<(), String>,
    ) -> Result<bool, String> {
        let Some(position) = self.pending.iter().position(|entry| entry.name == name) else {
            return Ok(false);
        };
        let entry = &self.pending[position];
        if entry.receipt_only || !self.retirements.is_empty() {
            return Err("private generation fixture expected a complete checkout".into());
        }
        let dirs = self.stage.as_ref().expect("pending install owns its stage").handle.directory(Path::new(DEPS))?
            .ok_or_else(|| "staged deps missing".to_owned())?;
        let checkout = dirs.directory(Path::new(name))?.ok_or_else(|| "staged checkout missing".to_owned())?;
        if checkout != entry.expected_checkout || dirs.read_text(&Path::new(PINS).join(name))?.as_deref() != Some(&entry.expected_receipt) {
            return Err("private sync stage identity changed".into());
        }
        let modes = self.fixture_modes.get(name).ok_or_else(|| "staged Git modes missing".to_owned())?;
        let actual = tree_identity_using(&checkout, |path, _| modes.contains(path))?;
        if actual.original_v1 != pin.source_hash || actual.working != entry.expected_working
            || actual.executable_paths != *modes {
            return Err("private sync staged checkout does not match exact pin".into());
        }
        let entry = self.pending.swap_remove(position);
        let mut record: OverlayReceipt = serde_json::from_str(&entry.expected_receipt).map_err(|error| error.to_string())?;
        if record.stack != PatchStack::empty().identity()
            || record.seal != record.seal_for(&InstallEvidence::new(project, &checkout, name, pin)) {
            return Err("private sync expected authenticated pristine receipt".into());
        }
        let path = checkout.descriptor_path().map_err(|error| error.to_string())?;
        let id = checkout.identity().to_vec();
        drop(entry);
        drop(checkout);
        let moved = move_checkout(path, id)?;
        let installed = tree_identity_using(&moved, |path, _| modes.contains(path))?;
        if installed.working != actual.working || installed.executable_paths != actual.executable_paths {
            return Err("private sync materialized checkout changed".into());
        }
        record.executable_paths = Some(actual.executable_paths);
        record.seal = record.seal_for(&InstallEvidence::new(project, &moved, name, pin));
        let bytes = serde_json::to_string(&record).map_err(|error| error.to_string())?;
        write_receipt(&bytes)?;
        Ok(true)
    }

    #[cfg(windows)]
    pub(super) fn windows_has_pending(&self) -> bool { !self.pending.is_empty() }

    #[cfg(windows)]
    pub(super) fn windows_planned_lock_bytes(&self) -> Result<Vec<u8>, String> {
        self.stage.as_ref().ok_or("planned lock staging is missing")?.handle
            .read_text(Path::new("updated-lock"))?
            .map(String::into_bytes).ok_or_else(|| "planned lock file is missing".into())
    }

    fn publish(self, git: &GitProject) -> Result<(), String> {
        self.publish_with(git, |_| Ok(()))
    }

    pub(super) fn publish_with(
        self,
        git: &GitProject,
        commit: impl FnOnce(Option<&Stage>) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut retirements = self.retirements;
        publish_staging(&git.directory, self.stage, self.pending, |stage| {
            if retirements.is_empty() {
                commit(stage)
            } else {
                let stage = stage.expect("prepared retirements");
                publish_retirements(git, stage, &mut retirements, || commit(Some(stage)))
            }
        })
    }
}

struct Retirement {
    name: String,
    previous: Option<PreviousCheckout>,
    moved_checkout: bool,
    moved_receipt: bool,
}

fn publish_retirements(
    git: &GitProject,
    stage: &Stage,
    entries: &mut [Retirement],
    commit: impl FnOnce() -> Result<(), String>,
) -> Result<(), String> {
    let Some(deps) = git.directory.directory(Path::new(DEPS))? else {
        if entries.iter().any(|entry| entry.previous.is_some()) {
            return Err("installed dependencies disappeared during update".to_owned());
        }
        return commit();
    };
    let receipts = deps.directory(Path::new(PINS))?;
    let retired = Path::new("retired-checkouts");
    let retired_receipts = Path::new("retired-receipts");
    for dir in [retired, retired_receipts] {
        stage.handle.mkdir(dir).map_err(|error| format!("cannot stage retired dependencies: {error}"))?;
    }
    let retired = stage.handle.directory(retired)?.expect("created retirement stage");
    let retired_receipts = stage.handle.directory(retired_receipts)?.expect("created receipt retirement stage");
    let apply = (|| {
        for entry in entries.iter_mut() {
            let path = Path::new(&entry.name);
            let ready = deps.directory(path)?;
            if ready.as_ref() != entry.previous.as_ref().map(|previous| &previous.checkout) {
                return Err(format!("cannot retire {}: installed checkout changed", entry.name));
            }
            if let Some(previous) = &entry.previous {
                deps.rename(path, &retired, path)
                    .map_err(|error| format!("cannot stage retirement of {}: {error}", entry.name))?;
                entry.moved_checkout = true;
                if tree_identity(&previous.checkout)?.working != previous.baseline {
                    return Err(dirty_checkout(git, &entry.name));
                }
            }
            if let Some(receipts) = &receipts {
                if receipts.source(path)?.is_some() {
                    receipts.rename(path, &retired_receipts, path)
                        .map_err(|error| format!("cannot stage receipt retirement for {}: {error}", entry.name))?;
                    entry.moved_receipt = true;
                }
            }
        }
        commit()
    })();
    let Err(error) = apply else { return Ok(()); };
    let mut recovery = Vec::new();
    for entry in entries.iter().rev() {
        let path = Path::new(&entry.name);
        if entry.moved_checkout {
            if let Err(error) = retired.rename(path, &deps, path) {
                recovery.push(format!("{} checkout: {error}", entry.name));
            }
        }
        if entry.moved_receipt {
            if let Err(error) = retired_receipts.rename(path, receipts.as_ref().expect("previous receipt directory"), path) {
                recovery.push(format!("{} receipt: {error}", entry.name));
            }
        }
    }
    if recovery.is_empty() {
        Err(error)
    } else {
        stage.preserve.set(true);
        Err(format!("{error}; retirement rollback incomplete: {}; recovery under {}", recovery.join("; "), stage.display.display()))
    }
}

fn publish_staging(
    project: &GitDirectory,
    stage: Option<Stage>,
    mut new_packages: Vec<PendingInstall>,
    commit: impl FnOnce(Option<&Stage>) -> Result<(), String>,
) -> Result<(), String> {
    if new_packages.is_empty() {
        return commit(stage.as_ref());
    }
    // Validate the whole graph before any publish. A clean project gets
    // checkouts and their receipts with one directory rename.
    let staging = stage.expect("all installs have staging");
    let stage_handle = &staging.handle;
    let stage_deps = stage_handle.directory(Path::new(DEPS))?
        .ok_or_else(|| "staged deps disappeared".to_owned())?;
    let dep_name = Path::new(DEPS);
    let Some(deps) = project.directory(dep_name)? else {
        verify_staged(&stage_deps, &new_packages)?;
        stage_handle.rename(dep_name, project, dep_name)
            .map_err(|error| format!("cannot publish {DEPS}: {error}"))?;
        if let Err(cause) = commit(Some(&staging)) {
            let unchanged = new_packages.iter().all(|entry| {
                tree_identity(&entry.expected_checkout)
                    .is_ok_and(|identity| identity.working == entry.expected_working)
            });
            if unchanged {
                if let Err(error) = project.rename(dep_name, stage_handle, dep_name) {
                    staging.preserve.set(true);
                    return Err(format!("{cause}; cannot restore absent {DEPS}: {error}"));
                }
                return Err(cause);
            }
            staging.preserve.set(true);
            return Err(format!("{cause}; changed published checkouts were left in place"));
        }
        return Ok(());
    };
    publish_updates(
        project, dep_name, &deps, stage_handle, &stage_deps, &staging,
        &mut new_packages, GitDirectory::rename, || commit(Some(&staging)),
    )
}

fn verify_staged(deps: &GitDirectory, pending: &[PendingInstall]) -> Result<(), String> {
    let receipts = deps.directory(Path::new(PINS))?
        .ok_or_else(|| "staged provenance directory disappeared".to_owned())?;
    for install in pending {
        let name = Path::new(&install.name);
        if (!install.receipt_only && deps.directory(name)?.as_ref() != Some(&install.expected_checkout))
            || receipts.read_text(name)?.as_deref() != Some(install.expected_receipt.as_str())
        {
            return Err(format!("staged dependency {} changed during publication", install.name));
        }
    }
    Ok(())
}

pub(super) struct PreviousCheckout {
    pub(super) checkout: GitDirectory,
    pub(super) baseline: WorkingTreeId,
}

pub(super) fn dirty_checkout(git: &GitProject, name: &str) -> String {
    format!(
        "dependency {name} installed tree differs (unsnapshotted edits); did not overwrite {}",
        git.root.join(DEPS).join(name).display()
    )
}

struct PendingInstall {
    name: String,
    expected_checkout: GitDirectory,
    expected_receipt: String,
    expected_working: WorkingTreeId,
    previous_checkout: Option<PreviousCheckout>,
    receipt_only: bool,
    destination: PathBuf,
    previous_receipt: bool,
    receipt_published: bool,
    checkout_published: bool,
}

fn validate_receipt_destination(directory: &GitDirectory, name: &Path) -> Result<bool, String> {
    directory.source(name).map(|file| file.is_some())
        .map_err(|error| format!("cannot publish provenance at {}: {error}", name.display()))
}

fn publish_updates(
    project: &GitDirectory,
    dep_name: &Path,
    deps: &GitDirectory,
    stage: &GitDirectory,
    stage_deps: &GitDirectory,
    staging: &Stage,
    pending: &mut [PendingInstall],
    mut rename: impl FnMut(&GitDirectory, &Path, &GitDirectory, &Path) -> std::io::Result<()>,
    commit: impl FnOnce() -> Result<(), String>,
) -> Result<(), String> {
    verify_staged(stage_deps, pending)?;
    let pins_name = Path::new(PINS);
    let live_receipts = deps.directory(pins_name)?;
    let staged_receipts = stage_deps.directory(pins_name)?
        .ok_or_else(|| "staged provenance directory disappeared".to_owned())?;
    let preexisting_receipts = pending.iter().map(|install| {
        live_receipts.as_ref().map_or(Ok(false), |receipts| {
            validate_receipt_destination(receipts, Path::new(&install.name))
        })
    }).collect::<Result<Vec<_>, _>>()?;
    let previous_name = Path::new("previous-receipts");
    stage.mkdir(previous_name)
        .map_err(|error| format!("cannot stage previous dependency provenance: {error}"))?;
    let previous = stage.directory(previous_name)?
        .ok_or_else(|| "previous provenance staging directory disappeared".to_owned())?;
    let made_receipts = live_receipts.is_none();
    let receipts = match live_receipts {
        Some(receipts) => receipts,
        None => {
            deps.mkdir(pins_name)
                .map_err(|error| format!("cannot create installed provenance directory: {error}"))?;
            match deps.directory(pins_name) {
                Ok(Some(directory)) => directory,
                Ok(None) => return Err("created provenance directory disappeared".to_owned()),
                Err(error) => {
                    let _ = deps.remove_empty_directory(pins_name);
                    return Err(error);
                }
            }
        }
    };

    let publish = (|| {
        // Checkouts become visible only once their exact receipts are ready.
        for (install, preexisting) in pending.iter_mut().zip(preexisting_receipts) {
            let name = Path::new(&install.name);
            if preexisting {
                rename(&receipts, name, &previous, name).map_err(|error| {
                    format!("cannot preserve previous provenance for {}: {error}", install.name)
                })?;
                install.previous_receipt = true;
            }
            rename(&staged_receipts, name, &receipts, name).map_err(|error| {
                format!("cannot publish provenance for {}: {error}", install.name)
            })?;
            install.receipt_published = true;
        }
        for install in pending.iter_mut() {
            let name = Path::new(&install.name);
            if install.receipt_only {
                if deps.directory(name)?.as_ref() != Some(&install.expected_checkout) {
                    return Err(format!("{} changed during publication", install.destination.display()));
                }
                continue;
            }
            if let Some(previous) = &install.previous_checkout {
                if deps.directory(name)?.as_ref() != Some(&previous.checkout) {
                    return Err(format!("{} changed during publication", install.destination.display()));
                }
                stage_deps.exchange(name, deps, name)
                    .map_err(|error| format!("cannot replace {}: {error}", install.destination.display()))?;
                install.checkout_published = true;
                // The old inode remains reachable in staging. Checking it
                // after displacement protects edits during preparation.
                if tree_identity(&previous.checkout)?.working != previous.baseline {
                    return Err(format!("{} was edited before publication", install.destination.display()));
                }
            } else {
                rename(stage_deps, name, deps, name)
                    .map_err(|error| format!("cannot publish {}: {error}", install.destination.display()))?;
                install.checkout_published = true;
            }
        }
        if project.directory(dep_name)?.as_ref() != Some(deps)
            || deps.directory(pins_name)?.as_ref() != Some(&receipts)
        {
            return Err("installed dependency or provenance directory changed during publication".to_owned());
        }
        commit()
    })();
    let Err(cause) = publish else { return Ok(()); };

    let mut rollback_errors = Vec::new();
    for install in pending.iter().rev() {
        let name = Path::new(&install.name);
        if install.checkout_published {
            // Only roll back this sync's own newly published checkout, not a
            // path that was subsequently replaced or edited by an external process.
            let unchanged = deps.directory(name).ok().flatten().is_some_and(|checkout| {
                checkout == install.expected_checkout
                    && tree_identity(&checkout).is_ok_and(|identity| identity.working == install.expected_working)
            });
            if !unchanged {
                rollback_errors.push(format!("{} changed before rollback and was left in place", install.destination.display()));
                continue;
            }
            let restore = if install.previous_checkout.is_some() {
                deps.exchange(name, stage_deps, name)
            } else {
                rename(deps, name, stage_deps, name)
            };
            if let Err(error) = restore {
                rollback_errors.push(format!("could not move {} back to staging: {error}", install.destination.display()));
                // Its matching receipt should remain usable.
                continue;
            }
        }
        if install.receipt_published {
            if let Err(error) = rename(&receipts, name, &staged_receipts, name) {
                rollback_errors.push(format!("could not move new provenance for {} back to staging: {error}", install.name));
                continue;
            }
        }
        if install.previous_receipt {
            if let Err(error) = rename(&previous, name, &receipts, name) {
                rollback_errors.push(format!("could not restore previous provenance for {}: {error}", install.name));
            }
        }
    }
    if made_receipts && deps.directory(pins_name).ok().flatten().as_ref() == Some(&receipts) {
        // Never remove a pre-existing directory or concurrently added contents.
        if let Err(error) = deps.remove_empty_directory(pins_name) {
            if error.kind() != ErrorKind::NotFound {
                rollback_errors.push(format!("could not remove newly created provenance directory: {error}"));
            }
        }
    }
    if rollback_errors.is_empty() {
        Err(cause)
    } else {
        staging.preserve.set(true);
        Err(format!("{cause}; rollback incomplete: {}; files left in {}", rollback_errors.join("; "), staging.display.display()))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub(super) struct FrozenRoutes(BTreeMap<String, DependencySource>);

impl FrozenRoutes {
    pub(super) fn capture(declarations: &graph::Declarations) -> Self {
        Self(declarations.iter().map(|(name, declaration)| (name.clone(), declaration.source.clone())).collect())
    }

    pub(super) fn declarations(&self, root: &Path, package: &str) -> graph::Declarations {
        self.0.iter().map(|(name, source)| {
            let declaration = DependencyDeclaration {
                name: name.clone(),
                source: source.clone(),
                span: dependency_diagnostic(root, package, "P0002", "", 0..0).span,
            };
            (name.clone(), declaration)
        }).collect()
    }

    fn hash(&self, digest: &mut blake3::Hasher) {
        fn field(digest: &mut blake3::Hasher, bytes: &[u8]) {
            digest.update(&(bytes.len() as u64).to_le_bytes());
            digest.update(bytes);
        }
        digest.update(&(self.0.len() as u64).to_le_bytes());
        for (name, source) in &self.0 {
            field(digest, name.as_bytes());
            match source {
                DependencySource::Local { path } => {
                    digest.update(b"L");
                    field(digest, path.as_os_str().as_encoded_bytes());
                }
                DependencySource::Git(source) => {
                    digest.update(b"G");
                    field(digest, source.origin.as_bytes());
                    field(digest, source.package_path.as_bytes());
                }
            }
        }
    }
}

#[derive(Clone)]
pub(super) struct Installation {
    pub(super) checkout: GitDirectory,
    pub(super) stack: PatchStackId,
    pub(super) baseline: Option<WorkingTreeId>,
    pub(super) routes: Option<FrozenRoutes>,
    #[cfg(windows)]
    executable_paths: Option<BTreeSet<String>>,
}

impl Installation {
    pub(super) fn working_tree(&self) -> Result<TreeIdentity, String> {
        #[cfg(windows)]
        if let Some(paths) = &self.executable_paths {
            return tree_identity_using(&self.checkout, |path, _| paths.contains(path));
        }
        tree_identity(&self.checkout)
    }

    #[cfg(windows)]
    pub(super) fn windows_held_current_tree(&self) -> Result<TreeIdentity, String> {
        self.working_tree()
    }
    pub(super) fn require_stack(&self, name: &str, stack: PatchStackId) -> Result<(), String> {
        if self.stack != stack {
            Err(format!("dependency {name} has unapplied patch changes; run wosy dep sync"))
        } else {
            Ok(())
        }
    }
}

#[derive(serde::Deserialize, serde::Serialize)]
struct OverlayReceipt {
    version: u8,
    stack: PatchStackId,
    baseline: WorkingTreeId,
    routes: FrozenRoutes,
    #[cfg(windows)]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    executable_paths: Option<BTreeSet<String>>,
    seal: String,
}

impl OverlayReceipt {
    fn seal_for(&self, evidence: &InstallEvidence<'_>) -> String {
        let base = evidence.seal(Some((self.stack, self.baseline, &self.routes)));
        #[cfg(windows)]
        if let Some(paths) = &self.executable_paths {
            let mut bound = blake3::Hasher::new();
            bound.update(b"wosy-windows-verified-executable-paths-v1\0");
            bound.update(base.as_bytes());
            for path in paths {
                bound.update(&(path.len() as u64).to_le_bytes());
                bound.update(path.as_bytes());
            }
            return bound.finalize().to_hex().to_string();
        }
        base
    }
}

pub(super) fn overlay_receipt(
    project: &GitDirectory,
    checkout: &GitDirectory,
    name: &str,
    pin: &LockedPackage,
    stack: PatchStackId,
    baseline: WorkingTreeId,
    routes: &FrozenRoutes,
) -> Result<String, String> {
    let evidence = InstallEvidence::new(project, checkout, name, pin);
    let mut record = OverlayReceipt {
        version: 1,
        stack,
        baseline,
        routes: routes.clone(),
        #[cfg(windows)]
        executable_paths: None,
        seal: String::new(),
    };
    record.seal = record.seal_for(&evidence);
    serde_json::to_string(&record).map_err(|error| error.to_string())
}

pub(super) fn verify_installed(
    root: &Path,
    project: &GitDirectory,
    name: &str,
    pin: &LockedPackage,
) -> Result<Option<Installation>, String> {
    let Some(deps) = project.directory(Path::new(DEPS))? else { return Ok(None); };
    verify_installed_deps(root, project, &deps, name, pin)
}

pub(super) fn verify_installed_deps(
    root: &Path,
    project: &GitDirectory,
    deps: &GitDirectory,
    name: &str,
    pin: &LockedPackage,
) -> Result<Option<Installation>, String> {
    let Some(checkout) = deps.directory(Path::new(name))? else { return Ok(None); };
    let evidence = InstallEvidence::new(project, &checkout, name, pin);
    let receipt = deps.read_text(&Path::new(PINS).join(name))?;
    if let Some(receipt) = receipt {
        if let Ok(record) = serde_json::from_str::<OverlayReceipt>(&receipt) {
            if record.version == 1
                && record.seal == record.seal_for(&evidence)
            {
                return Ok(Some(Installation {
                    checkout,
                    stack: record.stack,
                    baseline: Some(record.baseline),
                    routes: Some(record.routes),
                    #[cfg(windows)]
                    executable_paths: record.executable_paths,
                }));
            }
        } else if receipt == evidence.receipt() {
            // Phase 5 proved original bytes but did not record a mode-aware
            // baseline. Preserve the empty stack until a real base is needed.
            return Ok(Some(Installation { checkout, stack: PatchStack::empty().identity(), baseline: None, routes: None,
                #[cfg(windows)]
                executable_paths: None,
            }));
        }
    }
    Err(format!(
        "dependency {name} is not verified for its wosy.lock pin; move {} aside and run wosy dep sync",
        root.join(DEPS).join(name).display()
    ))
}

/// Physical installation evidence is distinct from the portable locked input.
/// Moving the same project and checkout preserves it; copying either does not.
struct InstallEvidence<'a> {
    name: &'a str,
    input: LockedInputId,
    project: &'a [u8],
    checkout: &'a [u8],
}

impl<'a> InstallEvidence<'a> {
    fn new(
        project: &'a GitDirectory,
        checkout: &'a GitDirectory,
        name: &'a str,
        pin: &LockedPackage,
    ) -> Self {
        Self { name, input: pin.input_identity(), project: project.identity(), checkout: checkout.identity() }
    }

    fn receipt(&self) -> String {
        format!("{}\n", self.seal(None))
    }

    fn seal(&self, overlay: Option<(PatchStackId, WorkingTreeId, &FrozenRoutes)>) -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"wosy-package-install-v1\0");
        for field in [self.name.as_bytes(), self.input.as_bytes(), self.project, self.checkout] {
            hasher.update(&(field.len() as u64).to_le_bytes());
            hasher.update(field);
        }
        if let Some((stack, baseline, routes)) = overlay {
            hasher.update(b"wosy-installed-overlay-v1\0");
            hasher.update(stack.as_bytes());
            hasher.update(&baseline.0);
            routes.hash(&mut hasher);
        }
        hasher.finalize().to_hex().to_string()
    }
}

pub(super) struct Stage {
    parent: GitDirectory,
    pub(super) handle: GitDirectory,
    name: PathBuf,
    #[cfg(any(all(test, target_os = "linux"), not(any(target_os = "linux", target_os = "macos"))))]
    pub(super) path: PathBuf,
    pub(super) display: PathBuf,
    pub(super) preserve: Cell<bool>,
    #[cfg(windows)]
    windows_owner: Option<std::sync::Arc<super::anchored::WindowsStageLease>>,
}

/// Follow only the generated package-relative names inside one held private
/// stage. Each open is against the previously held directory, not its name
/// in a nominal host pathname. An already opened directory can be moved but
/// never switches its target to a replacement directory.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn held_stage_dir(stage: &GitDirectory, relative: &Path, create: bool) -> Result<GitDirectory, String> {
    if relative.as_os_str().is_empty() { return Ok(stage.clone()); }
    crate::PackageRelativePath::new(relative.to_path_buf())?;
    let mut current = stage.clone();
    for part in relative.components() {
        let std::path::Component::Normal(name) = part else {
            return Err("stage path must consist of relative names".into());
        };
        let name = Path::new(name);
        current = match current.directory(name)? {
            Some(next) => next,
            None => {
                if create {
                    match current.mkdir(name) {
                        Ok(()) => (),
                        Err(error) if error.kind() == ErrorKind::AlreadyExists => (),
                        Err(error) => return Err(error.to_string()),
                    }
                }
                current.directory(name)?.ok_or_else(|| {
                    format!("private Git stage child {} disappeared", name.display())
                })?
            }
        };
    }
    Ok(current)
}

fn ensure_stage_dir(stage: &GitDirectory, relative: &Path) -> Result<GitDirectory, String> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    { held_stage_dir(stage, relative, true) }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        crate::PackageRelativePath::new(relative.to_path_buf())?;
        fs::create_dir_all(stage.descriptor_path().map_err(|error| error.to_string())?.join(relative))
            .map_err(|error| error.to_string())?;
        stage.directory(relative)?.ok_or_else(|| format!("private Git stage {} disappeared", relative.display()))
    }
}

fn create_stage_file(stage: &GitDirectory, relative: &Path) -> Result<File, String> {
    crate::PackageRelativePath::new(relative.to_path_buf())?;
    let parent = relative.parent().ok_or("private Git stage root is not a file")?;
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        let name = relative.file_name().ok_or("private Git stage item has no file name")?;
        ensure_stage_dir(stage, parent)?.create_private_file(Path::new(name))
            .map_err(|error| error.to_string())
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let path = stage.descriptor_path().map_err(|error| error.to_string())?;
        fs::create_dir_all(path.join(parent)).map_err(|error| error.to_string())?;
        OpenOptions::new().write(true).create_new(true).open(path.join(relative))
            .map_err(|error| error.to_string())
    }
}

impl Stage {
    pub(super) fn ensure_directory(&self, relative: &Path) -> Result<GitDirectory, String> {
        ensure_stage_dir(&self.handle, relative)
    }

    pub(super) fn create_new(&self, relative: &Path) -> Result<File, String> {
        create_stage_file(&self.handle, relative)
    }

    pub(super) fn write_new(&self, relative: &Path, bytes: &[u8]) -> Result<(), String> {
        self.create_new(relative)?.write_all(bytes).map_err(|error| error.to_string())
    }

    fn remove_checkout(&self, slot: &str) -> Result<(), String> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let deps = held_stage_dir(&self.handle, Path::new(DEPS), false)?;
            let name = Path::new(slot);
            let child = deps.directory(name)?.ok_or("private checkout disappeared")?;
            clear_owned_stage_dir(&child)?;
            if deps.directory(name)?.as_ref() != Some(&child) {
                return Err("private checkout was replaced before retirement".into());
            }
            deps.remove_empty_directory(name).map_err(|error| error.to_string())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            fs::remove_dir_all(self.path.join(DEPS).join(slot)).map_err(|error| error.to_string())
        }
    }

    fn git_paths(&self, slot: &str) -> Result<(PathBuf, StagedRepository), String> {
        #[cfg(windows)]
        validate_windows_blob_path(Path::new(slot))?;
        let checkout = Path::new(DEPS).join(slot);
        let repository = StagedRepository::for_slot(slot)?;
        self.ensure_directory(Path::new("repositories"))
            .map_err(|error| format!("cannot create Git staging directory: {error}"))?;
        Ok((checkout, repository))
    }

    fn fetched(
        &self,
        git: &GitProject,
        slot: &str,
        repository: StagedRepository,
        checkout: &Path,
        source: &GitSource,
        revision: &GitOid,
    ) -> Result<PristinePackage, String> {
        let selected_oid = if source.package_path == "." {
            let selector = format!("{}^{{tree}}", revision.as_str());
            read_oid(&git.directory, &self.handle, &repository, &selector)?
        } else {
            let path = Path::new(&source.package_path);
            let selected = checked_output(
                staged_git_command(&git.directory, &self.handle, &repository)?
                    .args(["--literal-pathspecs", "ls-tree", "-z", "--full-tree", revision.as_str(), "--"])
                    .arg(path),
                "ls-tree",
            )?;
            git_wire::selected_tree(&selected.stdout, path)?
        };
        let object_type = checked_output(
            staged_git_command(&git.directory, &self.handle, &repository)?
                .args(["cat-file", "-t", selected_oid.as_str()]),
            "cat-file",
        )?;
        let tree = GitTreeOid::from_cat_file_type(selected_oid, &object_type.stdout)?;
        let identity = materialize_tree(&git.directory, &self.handle, &repository, checkout, &tree)?;
        Ok(PristinePackage { checkout: self.checkout(slot)?, identity, tree, repository })
    }

    fn checkout(&self, slot: &str) -> Result<GitDirectory, String> {
        let location = Path::new(DEPS).join(slot);
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        return held_stage_dir(&self.handle, &location, false);
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        self.handle.directory(&location)?
            .ok_or_else(|| format!("staged dependency {slot} disappeared"))
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn clear_owned_stage_dir(root: &GitDirectory) -> Result<(), String> {
    struct Scan {
        dir: GitDirectory,
        names: std::vec::IntoIter<std::ffi::OsString>,
        parent_entry: Option<PathBuf>,
    }
    impl Scan {
        fn new(dir: GitDirectory, parent_entry: Option<PathBuf>) -> Result<Self, String> {
            let names = dir.entries().map_err(|error| error.to_string())?.into_iter();
            Ok(Self { dir, names, parent_entry })
        }
    }
    // Depth-first enumeration retains handles only for the current ancestor
    // chain, not every sibling in a potentially wide staged Git tree.
    let mut chain = vec![Scan::new(root.clone(), None)?];
    while let Some(current) = chain.last_mut() {
        if let Some(name) = current.names.next() {
            let name = PathBuf::from(name);
            let file = current.dir.open(&name)?.ok_or("private stage entry disappeared")?;
            let metadata = file.metadata().map_err(|error| error.to_string())?;
            if metadata.is_dir() {
                let child = current.dir.with_opened_child(file)?;
                chain.push(Scan::new(child, Some(name))?);
            } else if metadata.is_file() {
                current.dir.unlink_private_file(&name).map_err(|error| error.to_string())?;
            } else {
                return Err("cannot clear a non-regular private stage item".into());
            }
            continue;
        }
        let finished = chain.pop().expect("active private stage scan");
        if let (Some(parent), Some(name)) = (chain.last(), finished.parent_entry) {
            if parent.dir.directory(&name)?.as_ref() != Some(&finished.dir) {
                return Err("private stage directory changed during cleanup".into());
            }
            parent.dir.remove_empty_directory(&name).map_err(|error| error.to_string())?;
        }
    }
    Ok(())
}

impl Drop for Stage {
    fn drop(&mut self) {
        #[cfg(windows)]
        if let Some(owner) = &self.windows_owner {
            if self.preserve.get() { owner.preserve(); }
            return;
        }
        if self.preserve.get()
            || self.parent.directory(&self.name).ok().flatten().as_ref() != Some(&self.handle)
        {
            return;
        }
        // Recursive deletion is confined to the originally opened private
        // stage even if the project path has been moved or reused.
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if clear_owned_stage_dir(&self.handle).is_err() { return; }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        if let Ok(entries) = self.handle.entries() {
            for entry in entries {
                let path = self.path.join(entry);
                match fs::symlink_metadata(&path) {
                    Ok(metadata) if metadata.is_dir() => { let _ = fs::remove_dir_all(path); }
                    Ok(_) => { let _ = fs::remove_file(path); }
                    Err(_) => {}
                }
            }
        }
        if self.parent.directory(&self.name).ok().flatten().as_ref() == Some(&self.handle) {
            let _ = self.parent.remove_empty_directory(&self.name);
        }
    }
}

fn get_stage<'a>(
    stage: &'a mut Option<Stage>,
    root: &Path,
    project: &GitDirectory,
) -> Result<&'a Stage, String> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    #[cfg(windows)]
    if stage.is_none() && project.is_detached_windows() {
        let name = PathBuf::from(format!(".wosy-dep-sync-{}", uuid::Uuid::now_v7()));
        let (handle, windows_owner) = project.owned_transport_stage(&name)?;
        let path = handle.descriptor_path().map_err(|error| format!("cannot resolve held stage: {error}"))?;
        *stage = Some(Stage {
            parent: project.clone(), handle, path, display: root.join(&name), name,
            preserve: Cell::new(false), windows_owner: Some(windows_owner),
        });
    }
    if stage.is_none() {
        loop {
            let serial = NEXT.fetch_add(1, Ordering::Relaxed);
            let name = PathBuf::from(format!(".wosy-dep-sync-{}-{serial}", std::process::id()));
            match project.mkdir_private(&name) {
                Ok(()) => {
                    let handle = project.directory(&name)?
                        .ok_or_else(|| "dep sync staging directory disappeared".to_owned())?;
                    #[cfg(any(all(test, target_os = "linux"), not(any(target_os = "linux", target_os = "macos"))))]
                    let path = handle.descriptor_path()
                        .map_err(|error| format!("cannot access dep sync staging descriptor: {error}"))?;
                    *stage = Some(Stage {
                        parent: project.clone(),
                        handle,
                        #[cfg(any(all(test, target_os = "linux"), not(any(target_os = "linux", target_os = "macos"))))]
                        path,
                        display: root.join(&name),
                        name,
                        preserve: Cell::new(false),
                        #[cfg(windows)]
                        windows_owner: None,
                    });
                    break;
                }
                Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(format!("cannot create dep sync staging directory: {error}")),
            }
        }
    }
    Ok(stage.as_ref().expect("staging directory exists"))
}

/// Launch an operation confined to an already fetched bare repository. The
/// transport that acquires the repository is separate and may have different
/// platform prerequisites.
pub(super) fn staged_git_command(
    project: &GitDirectory, stage: &GitDirectory, repo: &StagedRepository,
) -> Result<Command, String> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        let _ = project;
        let held_repository = held_stage_dir(stage, &repo.0, false)?;
        let mut command = isolated_git_in(&held_repository);
        command.arg("--git-dir").arg(".");
        Ok(command)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let path = repo.legacy_path(stage)?;
        git_command(project, stage, Some(&path))
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn isolated_git_in(directory: &GitDirectory) -> Command {
    let mut command = Command::new("git");
    directory.enter_in(&mut command);
    // The repository is an explicitly selected private stage. Git commands
    // here may not discover caller configuration, attributes or transports.
    scrub_git_environment(&mut command);
    command.env("GIT_ALLOW_PROTOCOL", "")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_ATTR_NOSYSTEM", "1");
    for key in ["GIT_CONFIG_COUNT", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_SYSTEM",
        "GIT_CONFIG", "GIT_TEMPLATE_DIR", "GIT_EXEC_PATH", "GIT_ATTR_SOURCE",
        "GIT_DEFAULT_HASH", "GIT_DEFAULT_REF_FORMAT", "GIT_TEST_DEFAULT_HASH",
        "GIT_TEST_DEFAULT_REF_FORMAT", "GIT_TRACE", "GIT_TRACE2", "GIT_TRACE2_EVENT",
        "GIT_TRACE2_PERF", "GIT_TRACE_PACKET", "GIT_TRACE_PACK_ACCESS"] {
        command.env_remove(key);
    }
    for (key, _) in std::env::vars_os() {
        if key.to_str().is_some_and(|name| name.starts_with("GIT_CONFIG_KEY_")
            || name.starts_with("GIT_CONFIG_VALUE_")) {
            command.env_remove(key);
        }
    }
    command
}

fn scrub_git_environment(command: &mut Command) {
    command.env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .stdin(Stdio::null());
    for key in [
        "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
        "GIT_QUARANTINE_PATH",
    ] {
        command.env_remove(key);
    }
}

pub(super) fn git_command(project: &GitDirectory, stage: &GitDirectory, repository: Option<&Path>) -> Result<Command, String> {
    let mut command = Command::new("git");
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    project.enter_in(&mut command);
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    command.current_dir(project.descriptor_path()
        .map_err(|error| format!("cannot access Git project descriptor: {error}"))?);
    #[cfg(windows)]
    if stage.is_detached_windows() {
        let held = stage.descriptor_path()
            .map_err(|error| format!("cannot verify detached Git stage: {error}"))?;
        if repository.is_some_and(|repository| !repository.starts_with(&held)) {
            return Err("temporary Git repository must stay inside its held Windows stage".into());
        }
        command.args(["-c", "core.longpaths=true"]);
    }
    stage.inherit_in(&mut command)
        .map_err(|error| format!("cannot pass Git staging descriptor: {error}"))?;
    scrub_git_environment(&mut command);
    command.env("GIT_ALLOW_PROTOCOL", "file:https:http:ssh:git");
    if let Some(repository) = repository {
        command.arg("--git-dir").arg(repository);
    }
    #[cfg(windows)]
    if stage.is_detached_windows() { isolate_local_fixture_git(&mut command); }
    Ok(command)
}

#[cfg(windows)]
pub(in crate::packages) fn isolate_local_fixture_git(command: &mut Command) {
    command.env("GIT_ALLOW_PROTOCOL", "file")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "NUL");
    for key in ["GIT_CONFIG_COUNT", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_SYSTEM",
        "GIT_CONFIG", "GIT_TEMPLATE_DIR", "GIT_EXEC_PATH"] {
        command.env_remove(key);
    }
    for (key, _) in std::env::vars_os() {
        if key.to_str().is_some_and(|name| {
            let name = name.to_ascii_uppercase();
            name.starts_with("GIT_CONFIG_KEY_") || name.starts_with("GIT_CONFIG_VALUE_")
        }) {
            command.env_remove(key);
        }
    }
}

fn checked_output(command: &mut Command, stage: &str) -> Result<Output, String> {
    let output = command
        .output()
        .map_err(|error| format!("could not execute git {stage}: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "git {stage} failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(output)
}

fn read_oid(project: &GitDirectory, stage: &GitDirectory, repository: &StagedRepository, reference: &str) -> Result<GitOid, String> {
    let output = checked_output(
        staged_git_command(project, stage, repository)?.args(["rev-parse", "--verify", reference]),
        "rev-parse",
    )?;
    GitOid::from_rev_parse(&output.stdout)
}

#[cfg(target_os = "macos")]
fn fetch_exact(
    _: &GitDirectory,
    stage: &GitDirectory,
    repository: &StagedRepository,
    source: &AuthorizedSource<'_>,
    revision: &GitOid,
) -> Result<(), String> {
    source.local.import(stage, repository, Some(revision)).map(|_| ())
}

#[cfg(not(target_os = "macos"))]
fn fetch_exact(
    project: &GitDirectory,
    stage: &GitDirectory,
    repository: &StagedRepository,
    source: &AuthorizedSource<'_>,
    revision: &GitOid,
) -> Result<(), String> {
    let legacy_path = repository.legacy_path(stage)?;
    let object_format = if revision.as_str().len() == 64 { "--object-format=sha256" } else { "--object-format=sha1" };
    checked_output(
        source.command(project, stage, None)?
            .args(["init", "--quiet", "--bare", "--template=", object_format, "--"])
            .arg(&legacy_path),
        "init",
    )?;
    checked_output(
        source.command(project, stage, Some(&legacy_path))?
            .args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules", "--depth=1", "--"])
            .arg(source.origin)
            .arg(revision.as_str()),
        "fetch",
    )?;
    if read_oid(project, stage, repository, "FETCH_HEAD^{commit}")? != *revision {
        return Err(format!("fetch did not provide the pinned commit {}", revision.as_str()));
    }
    Ok(())
}

pub(super) fn materialize_tree(
    project: &GitDirectory,
    stage: &GitDirectory,
    repository: &StagedRepository,
    checkout: &Path,
    tree: &GitTreeOid,
) -> Result<TreeIdentity, String> {
    let mut command = staged_git_command(project, stage, repository)?;
    command.args(["ls-tree", "-r", "-z", "--full-tree"]).arg(tree.as_str()).arg("--");
    let indexed = checked_output(&mut command, "ls-tree")?;
    let checkout = ensure_stage_dir(stage, checkout)
        .map_err(|error| format!("cannot create package staging directory: {error}"))?;
    let mut digests = BTreeMap::new();
    // Exact blobs are written and hashed together. No checkout filters, archive
    // exclusions, or later immutable-tree capture participate.
    for entry in git_wire::blobs(&indexed.stdout)? {
        let entry = entry?;
        let path = entry.path.as_path();
        #[cfg(windows)]
        validate_windows_blob_path(path)?;
        let mut file = create_stage_file(&checkout, path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        let mut command = staged_git_command(project, stage, repository)?;
        command.args(["cat-file", "blob", entry.oid.as_str()]);
        let contents = stream_blob(command, &mut file)
            .map_err(|error| format!("cannot extract {}: {error}", path.display()))?;
        restore_mode(&file, entry.executable)
            .map_err(|error| format!("cannot set permissions for {}: {error}", path.display()))?;
        let path = path.to_str().expect("Git adapter requires UTF-8 paths");
        digests.insert(path.to_owned(), (contents, entry.executable));
    }
    Ok(identity_from_files(&digests))
}

#[cfg(windows)]
pub(super) fn validate_windows_blob_path(path: &Path) -> Result<(), String> {
    for part in path.components() {
        let std::path::Component::Normal(name) = part else {
            return Err("invalid rooted Windows Git path".into());
        };
        let name = name.to_str().ok_or("Windows Git path must be UTF-8")?;
        let stem = name.split('.').next().unwrap_or("").trim_end_matches(' ').to_ascii_uppercase();
        let reserved = matches!(stem.as_str(), "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$")
            || ["COM", "LPT"].iter().any(|prefix| stem.strip_prefix(prefix)
                .is_some_and(|suffix| matches!(suffix, "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" | "¹" | "²" | "³")));
        if reserved || name.ends_with(['.', ' ']) || name.encode_utf16().count() > 255
            || name.chars().any(|c| c < ' ' || matches!(c, ':' | '/' | '\\' | '<' | '>' | '"' | '|' | '?' | '*')) {
            return Err(format!("invalid Windows Git file component {name:?}"));
        }
    }
    Ok(())
}

fn copy_hashed(mut source: impl Read, mut output: impl Write) -> std::io::Result<blake3::Hash> {
    let mut hasher = blake3::Hasher::new();
    let mut chunk = [0; 32 * 1024];
    loop {
        let n = source.read(&mut chunk)?;
        if n == 0 {
            return Ok(hasher.finalize());
        }
        output.write_all(&chunk[..n])?;
        hasher.update(&chunk[..n]);
    }
}

fn stream_blob(mut command: Command, file: &mut File) -> Result<blake3::Hash, String> {
    let mut child = command.stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().map_err(|error| error.to_string())?;
    let mut stdout = child.stdout.take().expect("piped blob");
    let mut stderr = child.stderr.take().expect("piped Git diagnostics");
    std::thread::scope(|scope| {
        let diagnostics = scope.spawn(move || {
            let mut bytes = Vec::new();
            stderr.read_to_end(&mut bytes).map(|_| bytes)
        });
        let received = copy_hashed(&mut stdout, file);
        drop(stdout);
        let status = child.wait().map_err(|error| error.to_string())?;
        let diagnostics = diagnostics.join().map_err(|_| "Git diagnostic reader failed".to_owned())?
            .map_err(|error| error.to_string())?;
        if !status.success() {
            return Err(format!("git cat-file failed: {}", String::from_utf8_lossy(&diagnostics)));
        }
        received.map_err(|error| error.to_string())
    })
}

#[cfg(unix)]
fn restore_mode(file: &File, executable: bool) -> std::io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    if executable {
        let mut permissions = file.metadata()?.permissions();
        let bits = permissions.mode();
        permissions.set_mode(bits | ((bits >> 2) & 0o111));
        file.set_permissions(permissions)?;
    }
    Ok(())
}

#[cfg(not(unix))]
fn restore_mode(_file: &File, _executable: bool) -> std::io::Result<()> {
    Ok(())
}

fn collect_tree_files(
    root: &GitDirectory,
    mut visit: impl FnMut(&str, File, bool) -> Result<(), String>,
) -> Result<(), String> {
    fn collect(
        root: &GitDirectory,
        directory: &GitDirectory,
        relative: &Path,
        visit: &mut impl FnMut(&str, File, bool) -> Result<(), String>,
    ) -> Result<(), String> {
        let read_error = |error| format!("cannot read Git dependency path {}: {error}", relative.display());
        for name in directory.entries().map_err(read_error)? {
            let path = relative.join(name);
            let file = root.open(&path)?
                .ok_or_else(|| format!("Git dependency path {} changed while reading", path.display()))?;
            let metadata = file.metadata().map_err(read_error)?;
            if metadata.is_dir() {
                let child = directory.with_opened_child(file)?;
                collect(root, &child, &path, visit)?;
            } else if metadata.is_file() {
                #[cfg(unix)]
                let executable = {
                    use std::os::unix::fs::PermissionsExt;
                    metadata.permissions().mode() & 0o100 != 0
                };
                #[cfg(not(unix))]
                let executable = false;
                #[cfg(windows)]
                let portable = path.components()
                    .map(|component| component.as_os_str().to_str()
                        .ok_or_else(|| "non-UTF-8 Git dependency path".to_owned()))
                    .collect::<Result<Vec<_>, _>>()?.join("/");
                #[cfg(windows)]
                let path = portable.as_str();
                #[cfg(not(windows))]
                let path = path.to_str().ok_or_else(|| "non-UTF-8 Git dependency path".to_owned())?;
                visit(path, file, executable)?;
            } else {
                return Err(format!("{} is not a regular dependency file", path.display()));
            }
        }
        Ok(())
    }

    collect(root, root, Path::new(""), &mut visit)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub(super) struct WorkingTreeId(pub(super) [u8; 32]);

pub(super) struct TreeIdentity {
    pub(super) original_v1: String,
    pub(super) working: WorkingTreeId,
    #[cfg(windows)]
    pub(super) executable_paths: BTreeSet<String>,
}

pub(super) fn installed_tree_matches(pin: &LockedPackage, baseline: Option<WorkingTreeId>, actual: &TreeIdentity) -> bool {
    baseline.map_or(actual.original_v1 == pin.source_hash, |baseline| baseline == actual.working)
}

pub(super) fn tree_identity(root: &GitDirectory) -> Result<TreeIdentity, String> {
    tree_identity_using(root, |_, executable| executable)
}

fn tree_identity_using(root: &GitDirectory, mut mode: impl FnMut(&str, bool) -> bool) -> Result<TreeIdentity, String> {
    let mut files = BTreeMap::new();
    collect_tree_files(root, |path, file, executable| {
        let mut content = blake3::Hasher::new();
        content.update_reader(file)
            .map_err(|error| format!("cannot read Git dependency path {path}: {error}"))?;
        files.insert(path.to_owned(), (content.finalize(), mode(path, executable)));
        Ok(())
    })?;
    Ok(identity_from_files(&files))
}

fn identity_from_files(files: &BTreeMap<String, (blake3::Hash, bool)>) -> TreeIdentity {
    let mut original = blake3::Hasher::new();
    original.update(b"wosy-package-source-v1\0");
    let mut working = blake3::Hasher::new();
    working.update(b"wosy-working-package-v1\0");
    for (path, (content, executable)) in files {
        for digest in [&mut original, &mut working] {
            digest.update(&(path.len() as u64).to_le_bytes());
            digest.update(path.as_bytes());
            digest.update(content.as_bytes());
        }
        working.update(&[u8::from(*executable)]);
    }
    TreeIdentity {
        original_v1: original.finalize().to_hex().to_string(),
        working: WorkingTreeId(*working.finalize().as_bytes()),
        #[cfg(windows)]
        executable_paths: files.iter().filter(|(_, (_, executable))| *executable)
            .map(|(path, _)| path.clone()).collect(),
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    #[test]
    fn stage_and_sync_lock_follow_the_open_project_not_its_reused_path() {
        let mut outer = None;
        let (temp, temp_handle) = GitDirectory::project(&std::env::temp_dir()).unwrap();
        let outer = get_stage(&mut outer, &temp, &temp_handle).unwrap();
        let original = outer.display.join("project");
        let moved = outer.display.join("moved");
        fs::create_dir(&original).unwrap();
        let original = original.canonicalize().unwrap();
        let metadata = ProjectSnapshot::writer(&original).unwrap();
        let project = metadata.git_project().unwrap().directory;

        let mut stage = None;
        let staging = get_stage(&mut stage, &original, &project).unwrap();
        let name = staging.name.clone();
        fs::rename(&original, &moved).unwrap();
        fs::create_dir_all(original.join(&name)).unwrap();
        fs::write(original.join(&name).join("keep.txt"), "replacement tree").unwrap();

        fs::write(staging.path.join("ours.txt"), "original stage").unwrap();
        assert_eq!(fs::read_to_string(moved.join(&name).join("ours.txt")).unwrap(), "original stage");
        let moved_handle = fs::File::open(&moved).unwrap();
        assert!(matches!(moved_handle.try_lock(), Err(fs::TryLockError::WouldBlock)));
        let replacement = fs::File::open(&original).unwrap();
        assert!(replacement.try_lock().is_ok());

        drop(stage);
        drop(metadata);
        assert!(!moved.join(&name).exists());
        assert_eq!(fs::read_to_string(original.join(&name).join("keep.txt")).unwrap(), "replacement tree");
    }

    #[test]
    fn failed_lock_exchange_restores_replaced_and_retired_checkouts_and_receipts() {
        let mut outer = None;
        let (temp_path, temp) = GitDirectory::project(&std::env::temp_dir()).unwrap();
        let root = get_stage(&mut outer, &temp_path, &temp).unwrap();
        let live_deps_path = root.path.join(DEPS);
        fs::create_dir_all(live_deps_path.join(PINS)).unwrap();
        fs::create_dir(live_deps_path.join("sample")).unwrap();
        fs::create_dir(live_deps_path.join("obsolete")).unwrap();
        fs::write(live_deps_path.join("sample/source.w"), b"previous live source").unwrap();
        fs::write(live_deps_path.join(PINS).join("sample"), b"previous receipt").unwrap();
        fs::write(live_deps_path.join("obsolete/source.w"), b"obsolete clean source").unwrap();
        fs::write(live_deps_path.join(PINS).join("obsolete"), b"obsolete receipt").unwrap();
        fs::write(root.path.join("wosy.lock"), b"previous lock").unwrap();
        let live_deps = root.handle.directory(Path::new(DEPS)).unwrap().unwrap();
        let live_sample = live_deps.directory(Path::new("sample")).unwrap().unwrap();
        let old_tree = tree_identity(&live_sample).unwrap().working;
        let obsolete = live_deps.directory(Path::new("obsolete")).unwrap().unwrap();
        let old_obsolete = tree_identity(&obsolete).unwrap().working;
        let git = GitProject { root: root.display.clone(), directory: root.handle.clone() };
        let mut retirements = [Retirement {
            name: "obsolete".to_owned(),
            previous: Some(PreviousCheckout { checkout: obsolete, baseline: old_obsolete }),
            moved_checkout: false,
            moved_receipt: false,
        }];

        let mut candidate = None;
        let stage = get_stage(&mut candidate, &root.display, &root.handle).unwrap();
        let prepared_path = stage.path.join(DEPS);
        fs::create_dir_all(prepared_path.join(PINS)).unwrap();
        fs::create_dir(prepared_path.join("sample")).unwrap();
        fs::write(prepared_path.join("sample/source.w"), b"prepared successor").unwrap();
        fs::write(prepared_path.join(PINS).join("sample"), b"prepared receipt").unwrap();
        let prepared = stage.handle.directory(Path::new(DEPS)).unwrap().unwrap();
        let sample = prepared.directory(Path::new("sample")).unwrap().unwrap();
        let working = tree_identity(&sample).unwrap().working;
        let mut installs = [PendingInstall {
            name: "sample".to_owned(),
            expected_checkout: sample,
            expected_receipt: "prepared receipt".to_owned(),
            expected_working: working,
            previous_checkout: Some(PreviousCheckout { checkout: live_sample, baseline: old_tree }),
            receipt_only: false,
            destination: live_deps_path.join("sample"),
            previous_receipt: false,
            receipt_published: false,
            checkout_published: false,
        }];
        let result = publish_updates(
            &root.handle, Path::new(DEPS), &live_deps, &stage.handle, &prepared, stage,
            &mut installs, GitDirectory::rename, || {
                publish_retirements(&git, stage, &mut retirements, || {
                    assert_eq!(fs::read(live_deps_path.join("sample/source.w")).unwrap(), b"prepared successor");
                    assert!(!live_deps_path.join("obsolete").exists());
                    assert!(!live_deps_path.join(PINS).join("obsolete").exists());
                    stage.handle.exchange(Path::new("missing-lock"), &root.handle, Path::new("wosy.lock"))
                        .map_err(|error| error.to_string())
                })
            },
        );
        assert!(result.is_err());
        assert_eq!(fs::read(live_deps_path.join("sample/source.w")).unwrap(), b"previous live source");
        assert_eq!(fs::read(live_deps_path.join(PINS).join("sample")).unwrap(), b"previous receipt");
        assert_eq!(fs::read(live_deps_path.join("obsolete/source.w")).unwrap(), b"obsolete clean source");
        assert_eq!(fs::read(live_deps_path.join(PINS).join("obsolete")).unwrap(), b"obsolete receipt");
        assert_eq!(fs::read(root.path.join("wosy.lock")).unwrap(), b"previous lock");
    }

    #[test]
    fn publication_restores_checkout_and_old_receipts_when_later_rename_fails() {
        test_checkout_rename_rollback(true);
        test_checkout_rename_rollback(false);
    }

    fn test_checkout_rename_rollback(had_receipts: bool) {
        let mut stage = None;
        let (root, project) = GitDirectory::project(&std::env::temp_dir()).unwrap();
        let staging = get_stage(&mut stage, &root, &project).unwrap();
        let deps_path = staging.path.join("existing");
        let receipts_path = deps_path.join(PINS);
        let existing = deps_path.join("unchanged");
        fs::create_dir_all(&existing).unwrap();
        if had_receipts {
            fs::create_dir(&receipts_path).unwrap();
            fs::write(receipts_path.join("first"), "previous receipt").unwrap();
        }
        fs::write(existing.join("edit"), "keep user edit").unwrap();
        let staged_path = staging.path.join(DEPS);
        fs::create_dir_all(staged_path.join(PINS)).unwrap();
        let stage = staging.handle.clone();
        let deps = stage.directory(Path::new("existing")).unwrap().unwrap();
        let stage_deps = stage.directory(Path::new(DEPS)).unwrap().unwrap();

        let mut installs = ["first", "second"].map(|name| {
            let checkout = staged_path.join(name);
            let receipt = staged_path.join(PINS).join(name);
            fs::create_dir(&checkout).unwrap();
            fs::write(&receipt, "new receipt").unwrap();
            PendingInstall {
                name: name.to_owned(),
                expected_checkout: stage_deps.directory(Path::new(name)).unwrap().unwrap(),
                expected_receipt: "new receipt".to_owned(),
                expected_working: WorkingTreeId([0; 32]),
                previous_checkout: None,
                receipt_only: false,
                destination: deps_path.join(name),
                previous_receipt: false,
                receipt_published: false,
                checkout_published: false,
            }
        });
        let expected = tree_identity(&installs[0].expected_checkout).unwrap().working;
        for install in &mut installs {
            install.expected_working = expected;
        }
        let error = publish_updates(
            &stage, Path::new("existing"), &deps, &stage, &stage_deps, staging,
            &mut installs, |from, name, into, dest| {
            if from == &stage_deps && name == Path::new("second") {
                Err(std::io::Error::other("simulated checkout rename failure"))
            } else {
                from.rename(name, into, dest)
            }
        }, || Ok(())).unwrap_err();

        assert!(error.contains("simulated checkout rename failure"));
        assert!(!error.contains("rollback incomplete"));
        assert!(!deps_path.join("first").exists());
        assert!(!deps_path.join("second").exists());
        if had_receipts {
            assert_eq!(fs::read_to_string(receipts_path.join("first")).unwrap(), "previous receipt");
        } else {
            assert!(!receipts_path.exists());
        }
        assert!(!receipts_path.join("second").exists());
        assert_eq!(fs::read_to_string(existing.join("edit")).unwrap(), "keep user edit");
    }
}

#[cfg(all(test, windows))]
pub(super) fn fixture_original_v1(files: &BTreeMap<String, (blake3::Hash, bool)>) -> String {
    identity_from_files(files).original_v1
}


#[cfg(all(test, windows))]
#[test]
fn windows_staging_fetches_locked_git_and_holds_owned_checkout_until_last_reader() {
    use crate::packages::windows_fs::{open_root, windows_git_conformance::{git, private_root}};
    use std::ffi::OsStr;
    let directory = std::env::temp_dir().canonicalize().unwrap()
        .join(format!("wosy real sync {}", uuid::Uuid::now_v7()));
    private_root(&directory);
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let scratch = Scratch(directory);
    let root = scratch.0.join("project");
    let upstream = root.join("source repo");
    for path in [&root, &upstream] { fs::create_dir(path).unwrap(); }
    fs::create_dir(upstream.join("source")).unwrap();
    let manifest = b"[package]\nname = \"sample\"\nsource_root = \"source\"\n";
    let old_script = b"#!/bin/sh\nprintf 'old\\n'\n";
    fs::write(upstream.join("wosy.toml"), manifest).unwrap();
    fs::write(upstream.join("source/runner.sh"), old_script).unwrap();
    let run = |args: &[&str]| git(&upstream, &args.iter().map(OsStr::new).collect::<Vec<_>>());
    run(&["init", "--quiet", "--template="]);
    run(&["add", "--", "."]);
    run(&["update-index", "--chmod=+x", "--", "source/runner.sh"]);
    let commit = |msg: &str| {
        run(&["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "-c",
            "commit.gpgsign=false", "commit", "--quiet", "-m", msg]);
    };
    commit("pinned");
    let pin_revision = GitOid::from_rev_parse(&run(&["rev-parse", "HEAD"])).unwrap();
    fs::write(upstream.join("source/runner.sh"), b"#!/bin/sh\nprintf 'new\\n'\n").unwrap();
    run(&["add", "--", "source/runner.sh"]);
    commit("advanced");
    assert_ne!(GitOid::from_rev_parse(&run(&["rev-parse", "HEAD"])).unwrap(), pin_revision);
    let mode_rows = run(&["ls-tree", "-r", pin_revision.as_str(), "--", "source/runner.sh"]);
    assert!(mode_rows.starts_with(b"100755 blob "));
    let mut originals = BTreeMap::new();
    originals.insert("source/runner.sh".to_owned(), (blake3::hash(old_script), true));
    originals.insert("wosy.toml".to_owned(), (blake3::hash(manifest), false));
    let expected = identity_from_files(&originals);
    let pin = LockedPackage {
        source: GitSource { origin: "./source repo".into(), package_path: ".".into() },
        revision: pin_revision,
        source_hash: expected.original_v1.clone(),
    };
    let project = GitProject {
        root: root.clone(), directory: GitDirectory::new_detached_windows(open_root(&root).unwrap()).unwrap(),
        selected_deps: None,
    };
    let mut staged = Staging::default();
    let prepared = staged.pristine(&project, "sample", &pin).unwrap();
    let stage_name = staged.stage.as_ref().unwrap().name.clone();
    assert_eq!(prepared.identity.original_v1, expected.original_v1);
    assert_eq!(prepared.identity.working, expected.working);
    assert_eq!(prepared.checkout.read_text(Path::new("source/runner.sh")).unwrap().unwrap().as_bytes(), old_script);
    drop(staged);
    assert!(root.join(&stage_name).is_dir());
    assert_eq!(prepared.checkout.read_text(Path::new("source/runner.sh")).unwrap().unwrap().as_bytes(), old_script);
    drop(prepared);
    assert!(!root.join(&stage_name).exists(), "only owned stage should have been retired");
    assert!(root.exists() && upstream.exists());
}
