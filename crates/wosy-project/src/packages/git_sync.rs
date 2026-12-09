use super::{git_wire::{self, GitOid, GitTreeOid}, graph, load_git, load_local_declarations, GitDirectory, GitProject, LockedInputId, LockedPackage, ProjectSnapshot, DEPS};
use super::patches::{GitOverlay, PatchStack, PatchStackId};
use crate::{dependency_diagnostic, project_dependencies, scalar_string, DependencyDeclaration, DependencySource, GitSource};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
#[cfg(not(target_os = "macos"))]
use std::fs;
#[cfg(not(target_os = "macos"))]
use std::fs::OpenOptions;
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
#[cfg(not(target_os = "macos"))]
use std::sync::atomic::{AtomicU64, Ordering};
use toml_edit::Item;

#[cfg(any(target_os = "macos", all(test, target_os = "linux")))]
#[path = "git_darwin.rs"]
mod darwin;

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
                            downloads.replay(git, name, pristine, &stack)?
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
    windows_trees: BTreeMap<String, WindowsStagedTree>,
    tips: BTreeMap<String, (PathBuf, GitOid)>,
    exact: BTreeMap<(String, GitOid), PathBuf>,
    ancestry: BTreeSet<(String, GitOid, GitOid)>,
}

#[cfg(windows)]
struct WindowsStagedTree {
    pristine_source: String,
    effective_modes: BTreeSet<String>,
    stack: PatchStackId,
}

#[cfg(windows)]
impl WindowsStagedTree {
    fn pristine(identity: &TreeIdentity) -> Self {
        Self {
            pristine_source: identity.original_v1.clone(),
            effective_modes: identity.executable_paths.clone(),
            stack: PatchStack::empty().identity(),
        }
    }
}

/// Exact fetched Git object tree and the identities recorded while extracting
/// its blob bytes. Replays can use these objects directly, without re-reading
/// the immutable worktree to rebuild an equivalent Git index.
pub(super) struct PristinePackage {
    pub(super) checkout: GitDirectory,
    pub(super) identity: TreeIdentity,
    pub(super) tree: GitTreeOid,
    pub(super) repository: PathBuf,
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

// Parse the transport only on the detached backend; ordinary local origins
// still have to pass the held-path checks below.
#[cfg(any(windows, test))]
fn windows_https_origin(origin: &str) -> bool {
    let Some(rest) = origin.strip_prefix("https://") else { return false; };
    let Some((authority, path)) = rest.split_once('/') else { return false; };
    !authority.is_empty() && !path.is_empty()
        && authority.bytes().any(|byte| byte.is_ascii_alphanumeric())
        && authority.bytes().all(|byte| byte.is_ascii_alphanumeric() || b".-:[]".contains(&byte))
        && !path.chars().any(|ch| ch.is_control() || ch.is_whitespace() || matches!(ch, '\\' | '?' | '#'))
}

#[cfg(windows)]
fn hold_private_origin(git: &GitProject, source: &GitSource) -> Result<Option<(GitDirectory, GitDirectory)>, String> {
    if !git.directory.is_detached_windows() || windows_https_origin(&source.origin) { return Ok(None); }
    let path = source.origin.strip_prefix("./")
        .ok_or("native Windows Git accepts only an owned project-relative repository")?;
    let relative = Path::new(path);
    let mut components = relative.components();
    if !matches!(components.next(), Some(std::path::Component::Normal(component)) if component == relative.as_os_str())
        || components.next().is_some() {
        return Err("native Windows Git accepts only an owned project-relative repository".into());
    }
    validate_windows_blob_path(relative)?;
    let origin = git.directory.directory(relative)?.ok_or("native Git repository is not an owned directory")?;
    let metadata = origin.directory(Path::new(".git"))?
        .ok_or("native Windows Git requires an ordinary local repository with a held .git directory")?;
    Ok(Some((origin, metadata)))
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
        stage.make_tree(&slot).map_err(|error| format!("cannot stage snapshot for {name}: {error}"))?;
        let mut files = BTreeMap::new();
        collect_tree_files(live, |path, contents, executable| {
            let output = stage.stage_file(&slot.join(path))
                .map_err(|error| format!("cannot stage {name} file {path}: {error}"))?;
            let snapshot = copy_hashed(contents, output)
                .map_err(|error| format!("cannot capture {name} file {path}: {error}"))?;
            files.insert(path.to_owned(), (snapshot, executable));
            Ok(())
        })?;
        let working = identity_from_files(&files).working;
        let directory = stage.handle.directory(&slot)?.ok_or_else(|| format!("staged snapshot for {name} disappeared"))?;
        Ok(FrozenTree { directory, files, working })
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
        staging.write_file(&receipt, expected_receipt.as_bytes())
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
        self.replay(git, slot, pristine, stack)
    }

    pub(super) fn replay(
        &mut self,
        git: &GitProject,
        slot: &str,
        pristine: PristinePackage,
        stack: &PatchStack,
    ) -> Result<(GitDirectory, WorkingTreeId), String> {
        if stack.is_empty() {
            return Ok((pristine.checkout, pristine.identity.working));
        }
        #[cfg(windows)]
        let pristine_source = pristine.identity.original_v1.clone();
        let staging = self.workspace(git)?;
        let overlay = GitOverlay::for_pristine(git, staging, &pristine);
        let applied = overlay.apply(slot, &pristine.tree, stack)?;
        let destination = staging.path.join(DEPS).join(slot);
        // The pristine objects and digest remain available in the private
        // repository; only the effective source tree needs to stay on disk.
        #[cfg(target_os = "macos")]
        staging.checkout(slot)?.empty_private_tree()
            .map_err(|error| format!("cannot clear private pristine stage for {slot}: {error}"))?;
        #[cfg(windows)]
        {
            // Ordinary Windows checkout handles deny DELETE sharing. Release
            // this exact read hold before reopening its private tree for
            // retirement; neither the installed checkout nor the receiver
            // containing the verified Git objects is touched.
            let expected = pristine.checkout.identity().to_vec();
            drop(pristine);
            let parent = staging.handle.directory(Path::new(DEPS))?
                .ok_or("missing private dependency staging directory")?;
            if let Err(error) = parent.dispose_owned_windows_tree(Path::new(slot), &expected) {
                staging.preserve.set(true);
                return Err(format!("cannot retire private pristine stage for {slot}: {error}"));
            }
        }
        #[cfg(not(any(target_os = "macos", windows)))]
        fs::remove_dir_all(&destination)
            .map_err(|error| format!("cannot replace private pristine stage for {slot}: {error}"))?;
        let identity = overlay.materialize(&applied, &destination)?;
        let checkout = staging.checkout(slot)?;
        #[cfg(windows)]
        self.windows_trees.insert(slot.to_owned(), WindowsStagedTree {
            pristine_source,
            effective_modes: identity.executable_paths,
            stack: stack.identity(),
        });
        Ok((checkout, identity.working))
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
        #[cfg(windows)]
        let owned_origin = hold_private_origin(git, source)?;
        let (checkout, unused_repository, stage) = {
            let staging = self.workspace(git)?;
            let (checkout, repository) = staging.git_paths(slot)?;
            (checkout, repository, staging.handle.clone())
        };
        let key = (source.origin.clone(), revision.clone());
        let repository = if let Some(repository) = self.exact.get(&key) {
            repository.clone()
        } else {
            #[cfg(windows)]
            if let Some((origin, _metadata)) = &owned_origin {
                fetch_windows_local(&git.directory, &stage, &unused_repository, origin, revision, false)?;
            } else if stage.is_detached_windows() {
                fetch_windows_https(&git.directory, &stage, &unused_repository, &source.origin, revision, false)?;
            } else {
                fetch_exact(&git.directory, &stage, &unused_repository, source, revision)?;
            }
            #[cfg(not(any(windows, target_os = "macos")))]
            fetch_exact(&git.directory, &stage, &unused_repository, source, revision)?;
            #[cfg(target_os = "macos")]
            darwin::fetch(git, &stage, &unused_repository, source, Some(revision), false)?;
            self.exact.insert(key, unused_repository.clone());
            unused_repository
        };
        let staging = self.stage.as_ref().expect("prepared checkout staging");
        let result = staging.fetched(git, slot, repository, &checkout, source, revision)?;
        #[cfg(windows)]
        self.windows_trees.insert(slot.to_owned(), WindowsStagedTree::pristine(&result.identity));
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
        #[cfg(windows)]
        let owned_origin = hold_private_origin(git, source)?;
        let (checkout, unused_repository, stage) = {
            let staging = self.workspace(git)?;
            let (checkout, repository) = staging.git_paths(slot)?;
            (checkout, repository, staging.handle.clone())
        };
        let (repository, revision) = if let Some(existing) = self.tips.get(&source.origin) {
            existing.clone()
        } else {
            #[cfg(not(target_os = "macos"))]
            let clone = || -> Result<GitOid, String> {
                let mut command = git_command(&git.directory, &stage, None)?;
                command.args(["clone", "--quiet", "--bare", "--single-branch", "--no-tags", "--no-local", "--template="]);
                if !history {
                    command.arg("--depth=1");
                }
                checked_output(command.arg("--").arg(&source.origin).arg(&unused_repository), "clone")?;
                read_oid(&git.directory, &stage, &unused_repository, "HEAD^{commit}")
            };
            #[cfg(windows)]
            let revision = if let Some((origin, _metadata)) = &owned_origin {
                let cwd = stage.descriptor_path().map_err(|error| format!("cannot verify held Git stage: {error}"))?;
                let path = origin.descriptor_path().map_err(|error| format!("cannot verify held local origin: {error}"))?;
                let tip = checked_output(
                    git_command(&git.directory, &stage, None)?.current_dir(cwd)
                        .args(["--git-dir", ".", "ls-remote", "--exit-code", "--"]).arg(path).arg("HEAD"),
                    "read held origin HEAD",
                )?;
                let revision = selected_windows_tip(&tip.stdout)?;
                fetch_windows_local(&git.directory, &stage, &unused_repository, origin, &revision, history)?;
                revision
            } else if stage.is_detached_windows() {
                let cwd = stage.descriptor_path().map_err(|error| format!("cannot verify held Git stage: {error}"))?;
                let mut command = git_command(&git.directory, &stage, None)?;
                command.current_dir(&cwd).args(["--git-dir", "."]);
                let tip = checked_output(windows_https_command(&mut command, &cwd)
                    .args(["ls-remote", "--exit-code", "--"]).arg(&source.origin).arg("HEAD"), "resolve HTTPS Git HEAD")?;
                let revision = selected_windows_tip(&tip.stdout)?;
                fetch_windows_https(&git.directory, &stage, &unused_repository, &source.origin, &revision, history)?;
                revision
            } else {
                clone()?
            };
            #[cfg(not(any(windows, target_os = "macos")))]
            let revision = clone()?;
            #[cfg(target_os = "macos")]
            let revision = darwin::fetch(git, &stage, &unused_repository, source, None, history)?;
            let resolved = (unused_repository, revision);
            self.exact.insert((source.origin.clone(), resolved.1.clone()), resolved.0.clone());
            self.tips.insert(source.origin.clone(), resolved.clone());
            resolved
        };
        let staging = self.stage.as_ref().expect("prepared checkout staging");
        let pristine = staging.fetched(git, slot, repository, &checkout, source, &revision)?;
        #[cfg(windows)]
        self.windows_trees.insert(slot.to_owned(), WindowsStagedTree::pristine(&pristine.identity));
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
        let output = git_command(&git.directory, &staging.handle, Some(&pristine.repository))?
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
        let tree = self.windows_trees.get(name).ok_or("staged Git tree evidence missing")?;
        let modes = &tree.effective_modes;
        let actual = tree_identity_using(&checkout, |path, _| modes.contains(path))?;
        // The lock seals the pristine Git input. Patches are allowed to
        // change the effective contents and modes, which must instead match
        // the tree emitted by replay. Keep both checks independent.
        if tree.pristine_source != pin.source_hash
            || (tree.stack == PatchStack::empty().identity() && actual.original_v1 != pin.source_hash)
            || actual.working != entry.expected_working || actual.executable_paths != *modes {
            return Err("private sync checkout differs from its pinned source or replayed tree".into());
        }
        let mut record: OverlayReceipt = serde_json::from_str(&entry.expected_receipt).map_err(|error| error.to_string())?;
        if record.stack != tree.stack || record.baseline != actual.working
            || record.seal != record.seal_for(&InstallEvidence::new(project, &checkout, name, pin)) {
            return Err("private sync expected authenticated prepared tree receipt".into());
        }
        let entry = self.pending.swap_remove(position);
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
    pub(super) path: PathBuf,
    pub(super) display: PathBuf,
    pub(super) preserve: Cell<bool>,
    #[cfg(windows)]
    windows_owner: Option<std::sync::Arc<super::anchored::WindowsStageLease>>,
}

impl Stage {
    fn make_tree(&self, relative: &Path) -> Result<(), String> {
        #[cfg(target_os = "macos")]
        return self.handle.ensure_subdirectories(relative).map(|_| ());
        #[cfg(not(target_os = "macos"))]
        fs::create_dir_all(self.path.join(relative)).map_err(|e| e.to_string())
    }

    pub(super) fn stage_file(&self, relative: &Path) -> Result<File, String> {
        self.make_tree(relative.parent().expect("stage file parent"))?;
        #[cfg(target_os = "macos")]
        return self.handle.ensure_subdirectories(relative.parent().expect("stage file parent"))?
            .create_private_file(Path::new(relative.file_name().ok_or("missing staging file name")?))
            .map_err(|e| e.to_string());
        #[cfg(not(target_os = "macos"))]
        OpenOptions::new().write(true).create_new(true).open(self.path.join(relative))
            .map_err(|e| e.to_string())
    }

    pub(super) fn write_file(&self, relative: &Path, contents: &[u8]) -> Result<File, String> {
        let mut file = self.stage_file(relative)?;
        file.write_all(contents).map_err(|e| e.to_string())?;
        Ok(file)
    }

    fn git_paths(&self, slot: &str) -> Result<(PathBuf, PathBuf), String> {
        #[cfg(windows)]
        validate_windows_blob_path(Path::new(slot))?;
        let checkout = self.path.join(DEPS).join(slot);
        let repository = self.path.join("repositories").join(slot);
        self.make_tree(Path::new("repositories"))
            .map_err(|error| format!("cannot create Git staging directory: {error}"))?;
        Ok((checkout, repository))
    }

    fn fetched(
        &self,
        git: &GitProject,
        slot: &str,
        repository: PathBuf,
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
                git_command(&git.directory, &self.handle, Some(&repository))?
                    .args(["--literal-pathspecs", "ls-tree", "-z", "--full-tree", revision.as_str(), "--"])
                    .arg(&source.package_path),
                "ls-tree",
            )?;
            git_wire::selected_tree(&selected.stdout, path)?
        };
        let object_type = checked_output(
            git_command(&git.directory, &self.handle, Some(&repository))?
                .args(["cat-file", "-t", selected_oid.as_str()]),
            "cat-file",
        )?;
        let tree = GitTreeOid::from_cat_file_type(selected_oid, &object_type.stdout)?;
        let identity = materialize_tree(&git.directory, &self.handle, &repository, checkout, &tree)?;
        Ok(PristinePackage { checkout: self.checkout(slot)?, identity, tree, repository })
    }

    fn checkout(&self, slot: &str) -> Result<GitDirectory, String> {
        self.handle.directory(&Path::new(DEPS).join(slot))?
            .ok_or_else(|| format!("staged dependency {slot} disappeared"))
    }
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
        #[cfg(target_os = "macos")]
        if self.handle.empty_private_tree().is_err() { return; }
        #[cfg(not(target_os = "macos"))]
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
    #[cfg(not(target_os = "macos"))]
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
            #[cfg(not(target_os = "macos"))]
            let serial = NEXT.fetch_add(1, Ordering::Relaxed);
            #[cfg(target_os = "macos")]
            let name = PathBuf::from(format!(".wosy-dep-sync-{}", uuid::Uuid::now_v7()));
            #[cfg(not(target_os = "macos"))]
            let name = PathBuf::from(format!(".wosy-dep-sync-{}-{serial}", std::process::id()));
            match project.mkdir_private(&name) {
                Ok(()) => {
                    let handle = project.directory(&name)?
                        .ok_or_else(|| "dep sync staging directory disappeared".to_owned())?;
                    #[cfg(target_os = "macos")]
                    if let Err(error) = handle.require_private_stage() {
                        if project.directory(&name).ok().flatten().as_ref() == Some(&handle) {
                            let _ = project.remove_empty_directory(&name);
                        }
                        return Err(format!("cannot establish private Git stage: {error}"));
                    }
                    #[cfg(target_os = "macos")]
                    let path = PathBuf::from(".");
                    #[cfg(not(target_os = "macos"))]
                    let path = handle.descriptor_path()
                        .map_err(|error| format!("cannot access dep sync staging descriptor: {error}"))?;
                    *stage = Some(Stage {
                        parent: project.clone(),
                        handle,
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

pub(super) fn git_command(project: &GitDirectory, stage: &GitDirectory, repository: Option<&Path>) -> Result<Command, String> {
    let mut command = Command::new("git");
    #[cfg(not(target_os = "macos"))]
    let cwd = project.descriptor_path()
        .map_err(|error| format!("cannot access Git project descriptor: {error}"))?;
    #[cfg(target_os = "macos")]
    {
        let _ = project;
        let directory = match repository {
            Some(repository) => stage.directory(repository)?
                .ok_or("held Git receiver disappeared")?,
            None => stage.clone(),
        };
        directory.use_as_child_directory(&mut command)
            .map_err(|error| format!("cannot establish held Git working directory: {error}"))?;
        if repository.is_some() { command.args(["--git-dir", "."]); }
    }
    #[cfg(windows)]
    if stage.is_detached_windows() {
        let held = stage.descriptor_path()
            .map_err(|error| format!("cannot verify detached Git stage: {error}"))?;
        if repository.is_some_and(|repository| !repository.starts_with(&held)) {
            return Err("temporary Git repository must stay inside its held Windows stage".into());
        }
        command.args(["-c", "core.longpaths=true"]);
    }
    #[cfg(not(target_os = "macos"))]
    {
        stage.inherit_in(&mut command)
            .map_err(|error| format!("cannot pass Git staging descriptor: {error}"))?;
        command.current_dir(cwd);
    }
    command
        .env("GIT_ALLOW_PROTOCOL", "file:https:http:ssh:git")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .stdin(Stdio::null());
    // These variables can redirect Git away from the temporary repository.
    for key in [
        "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
        "GIT_QUARANTINE_PATH",
    ] {
        command.env_remove(key);
    }
    #[cfg(not(target_os = "macos"))]
    if let Some(repository) = repository {
        // Git for Windows' index-pack limits an explicit GIT_DIR even
        // with longpaths enabled. Anchor cwd first, then keep GIT_DIR relative.
        #[cfg(windows)]
        if stage.is_detached_windows() {
            command.current_dir(held_bare_receiver(stage, repository)?).args(["--git-dir", "."]);
        } else {
            command.arg("--git-dir").arg(repository);
        }
        #[cfg(not(windows))]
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

fn read_oid(project: &GitDirectory, stage: &GitDirectory, repository: &Path, reference: &str) -> Result<GitOid, String> {
    let output = checked_output(
        git_command(project, stage, Some(repository))?.args(["rev-parse", "--verify", reference]),
        "rev-parse",
    )?;
    GitOid::from_rev_parse(&output.stdout)
}

#[cfg(windows)]
fn held_bare_receiver(stage: &GitDirectory, repository: &Path) -> Result<PathBuf, String> {
    let root = stage.descriptor_path().map_err(|error| error.to_string())?;
    let relative = repository.strip_prefix(&root)
        .map_err(|_| "temporary Git repository must stay inside its held Windows stage")?;
    let dir = stage.directory(relative)?.ok_or("temporary Git repository disappeared")?;
    dir.descriptor_path().map_err(|error| format!("cannot verify held bare receiver: {error}"))
}

#[cfg(windows)]
fn selected_windows_tip(bytes: &[u8]) -> Result<GitOid, String> {
    let text = std::str::from_utf8(bytes).map_err(|_| "Git HEAD response is not UTF-8")?;
    let mut rows = text.lines();
    let (oid, name) = rows.next().and_then(|row| row.split_once('\t'))
        .ok_or("Git did not report a selected HEAD")?;
    if name != "HEAD" || rows.next().is_some() {
        return Err("Git HEAD response did not select exactly one revision".into());
    }
    GitOid::from_rev_parse(format!("{oid}\n").as_bytes())
}

#[cfg(windows)]
fn init_windows_receiver(
    project: &GitDirectory, stage: &GitDirectory, repository: &Path, revision: &GitOid,
) -> Result<(), String> {
    let object_format = if revision.as_str().len() == 64 { "--object-format=sha256" } else { "--object-format=sha1" };
    fs::create_dir(repository).map_err(|error| format!("cannot create held bare repository: {error}"))?;
    let cwd = held_bare_receiver(stage, repository)?;
    checked_output(
        git_command(project, stage, None)?.current_dir(cwd)
            .args(["init", "--quiet", "--bare", "--template=", object_format, "."]),
        "init",
    )?;
    Ok(())
}

#[cfg(windows)]
fn fetch_windows_local(
    project: &GitDirectory, stage: &GitDirectory, repository: &Path,
    origin: &GitDirectory, revision: &GitOid, history: bool,
) -> Result<(), String> {
    init_windows_receiver(project, stage, repository, revision)?;
    let source = origin.descriptor_path().map_err(|error| format!("cannot verify held local origin: {error}"))?;
    let mut command = git_command(project, stage, Some(repository))?;
    command.args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules"]);
    if !history { command.arg("--depth=1"); }
    checked_output(command.arg("--").arg(source).arg(revision.as_str()), "fetch")?;
    if read_oid(project, stage, repository, "FETCH_HEAD^{commit}")? != *revision {
        return Err(format!("fetch did not provide the pinned commit {}", revision.as_str()));
    }
    Ok(())
}


#[cfg(windows)]
fn windows_https_command<'a>(command: &'a mut Command, private_home: &Path) -> &'a mut Command {
    // The detached stage already removed ambient Git config. Enable only
    // HTTPS on these two commands, not file transports, helpers or redirects.
    command.env("GIT_ALLOW_PROTOCOL", "https")
        .env("HOME", private_home)
        .env("NETRC", private_home.join(".wosy-no-netrc"))
        .env_remove("GIT_SSL_NO_VERIFY")
        .env_remove("GIT_ASKPASS")
        .env_remove("SSH_ASKPASS")
        .args(["-c", "credential.helper=", "-c", "core.askPass=", "-c", "http.sslVerify=true",
            "-c", "http.followRedirects=false"])
}

#[cfg(windows)]
fn fetch_windows_https(
    project: &GitDirectory, stage: &GitDirectory, repository: &Path,
    url: &str, revision: &GitOid, history: bool,
) -> Result<(), String> {
    if !windows_https_origin(url) { return Err("invalid anonymous HTTPS Git origin".into()); }
    init_windows_receiver(project, stage, repository, revision)?;
    let mut command = git_command(project, stage, Some(repository))?;
    let private_home = stage.descriptor_path().map_err(|error| format!("cannot verify held Git stage: {error}"))?;
    let command = windows_https_command(&mut command, &private_home);
    command.args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules"]);
    if !history { command.arg("--depth=1"); }
    checked_output(command.arg("--").arg(url).arg(revision.as_str()), "fetch HTTPS Git commit")?;
    if read_oid(project, stage, repository, "FETCH_HEAD^{commit}")? != *revision {
        return Err(format!("fetch did not provide the pinned commit {}", revision.as_str()));
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn windows_detached_remote_accepts_only_anonymous_https_repository_urls() {
    for valid in ["https://github.com/org/project.git", "https://git.example:443/team/repo",
                  "https://[2001:db8::1]/team/repo", "https://git.example/a%20b/repo"] {
        assert!(windows_https_origin(valid), "{valid}");
    }
    for invalid in ["./local", "https://", "https:///repo", "https://git.example/",
                    "http://git.example/repo", "ssh://git.example/repo",
                    "https://user@git.example/repo", "https://git.example/repo?query",
                    "https://git.example/repo#fragment", "https://git.example/a b"] {
        assert!(!windows_https_origin(invalid), "{invalid}");
    }
}

#[cfg(not(target_os = "macos"))]
fn fetch_exact(
    project: &GitDirectory,
    stage: &GitDirectory,
    repository: &Path,
    source: &GitSource,
    revision: &GitOid,
) -> Result<(), String> {
    let object_format = if revision.as_str().len() == 64 { "--object-format=sha256" } else { "--object-format=sha1" };
    checked_output(
        git_command(project, stage, None)?
            .args(["init", "--quiet", "--bare", "--template=", object_format, "--"])
            .arg(repository),
        "init",
    )?;
    checked_output(
        git_command(project, stage, Some(repository))?
            .args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules", "--depth=1", "--"])
            .arg(&source.origin)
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
    repository: &Path,
    checkout: &Path,
    tree: &GitTreeOid,
) -> Result<TreeIdentity, String> {
    let mut command = git_command(project, stage, Some(repository))?;
    command.args(["ls-tree", "-r", "-z", "--full-tree"]).arg(tree.as_str()).arg("--");
    let indexed = checked_output(&mut command, "ls-tree")?;
    #[cfg(target_os = "macos")]
    let output_root = stage.ensure_subdirectories(checkout)
        .map_err(|error| format!("cannot create package staging directory: {error}"))?;
    #[cfg(not(target_os = "macos"))]
    fs::create_dir_all(checkout)
        .map_err(|error| format!("cannot create package staging directory: {error}"))?;
    let mut digests = BTreeMap::new();
    // Exact blobs are written and hashed together. No checkout filters, archive
    // exclusions, or later immutable-tree capture participate.
    for entry in git_wire::blobs(&indexed.stdout)? {
        let entry = entry?;
        let path = entry.path.as_path();
        #[cfg(windows)]
        validate_windows_blob_path(path)?;
        #[cfg(target_os = "macos")]
        let mut file = output_root.ensure_subdirectories(path.parent().expect("checkout file parent"))?
            .create_private_file(Path::new(path.file_name().ok_or("missing checkout filename")?))
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        #[cfg(not(target_os = "macos"))]
        let mut file = {
            let destination = checkout.join(path);
            fs::create_dir_all(destination.parent().expect("checkout file parent"))
                .map_err(|error| format!("cannot create parent for {}: {error}", path.display()))?;
            let file = OpenOptions::new().write(true).create_new(true).open(&destination)
                .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
            file
        };
        let mut command = git_command(project, stage, Some(repository))?;
        command.args(["cat-file", "blob", entry.oid.as_str()]);
        let contents = stream_blob(command, &mut file)
            .map_err(|error| format!("cannot extract {}: {error}", path.display()))?;
        restore_mode(&file, entry.executable)
            .map_err(|error| format!("cannot set permissions for {}: {error}", path.display()))?;
        let path = super::git_path_text(path)?;
        digests.insert(path, (contents, entry.executable));
    }
    Ok(identity_from_files(&digests))
}

#[cfg(windows)]
fn validate_windows_blob_path(path: &Path) -> Result<(), String> {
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
                let path = super::git_path_text(&path)?;
                visit(&path, file, executable)?;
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

    let mut staged = Staging::default();
    let pristine = staged.pristine(&project, "sample", &pin).unwrap();
    let mut stack = PatchStack::load(&project.directory, "sample").unwrap();
    stack.append(b"diff --git a/source/runner.sh b/source/runner.sh\n--- a/source/runner.sh\n+++ b/source/runner.sh\n@@ -1,2 +1,2 @@\n #!/bin/sh\n-printf 'old\\n'\n+printf 'overlay\\n'\n".to_vec()).unwrap();
    let (checkout, working) = staged.replay(&project, "sample", pristine, &stack)
        .expect("replay retires the native pristine checkout even though it was held for reading");
    assert_ne!(working, expected.working);
    assert_eq!(checkout.read_text(Path::new("source/runner.sh")).unwrap().unwrap(),
        "#!/bin/sh\nprintf 'overlay\\n'\n");
    assert_eq!(fs::read(upstream.join("source/runner.sh")).unwrap(), b"#!/bin/sh\nprintf 'new\\n'\n");
}
