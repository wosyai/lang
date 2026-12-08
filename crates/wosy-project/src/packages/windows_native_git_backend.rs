use super::*;
use super::native_git_selection::{ALIAS, alias_payload, create_owned_alias, mount_payload, open_alias};
use crate::packages::{GitDirectory, GitProject, PackageLock, anchored::DetachedWindowsStage};
use crate::packages::git_sync::{Staging, installed_tree_matches, verify_installed_deps};
use std::os::windows::ffi::OsStringExt;
use windows_sys::{
    Wdk::Storage::FileSystem::FILE_DIRECTORY_FILE,
    Win32::Storage::FileSystem::{FILE_ADD_SUBDIRECTORY, FILE_LIST_DIRECTORY},
};

const NATIVE_GATE: &str = ".wosy-native-git-lease";
const GEN_PREFIX: &str = ".wosy-deps-generation-";
const NEXT_ALIAS: &str = ".wosy-native-next-alias";

fn git_error(error: io::Error) -> String { error.to_string() }

fn valid_generation(name: &str) -> bool {
    name.strip_prefix(GEN_PREFIX).and_then(|suffix| uuid::Uuid::parse_str(suffix).ok())
        .is_some_and(|id| id.get_version_num() == 7 && id.to_string() == name[GEN_PREFIX.len()..])
}

fn generation_from_alias(payload: &[u8], canonical: &Path) -> io::Result<String> {
    let bad = || io::Error::other("dependency alias does not select an owned native generation");
    let field = |at| -> io::Result<usize> {
        let bytes = payload.get(at..at + 2).ok_or_else(bad)?;
        Ok(usize::from(u16::from_le_bytes([bytes[0], bytes[1]])))
    };
    let start = 16 + field(12)?;
    let size = field(14)?;
    let name = payload.get(start..start + size).filter(|_| size % 2 == 0).ok_or_else(bad)?;
    let wide = name.chunks_exact(2).map(|p| u16::from_le_bytes([p[0], p[1]])).collect::<Vec<_>>();
    let observed = std::ffi::OsString::from_wide(&wide);
    let label = Path::new(&observed).file_name().and_then(|leaf| leaf.to_str()).filter(|leaf| valid_generation(leaf))
        .ok_or_else(bad)?;
    if mount_payload(&canonical.join(label))? != payload { return Err(bad()); }
    Ok(label.to_string())
}

struct Live {
    label: String,
    alias: Identity,
    directory: GitDirectory,
}

#[allow(private_interfaces)]
type Identity = (u64, [u8; 16]);

fn selected(owner: &File, canonical: &Path, directory: &GitDirectory) -> Result<Option<Live>, String> {
    let alias = match open_alias(owner, ALIAS) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error.to_string()),
    };
    let label = generation_from_alias(&alias_payload(&alias).map_err(git_error)?, canonical).map_err(git_error)?;
    let target = directory.directory(Path::new(&label))?.ok_or("native dependency generation is missing")?;
    Ok(Some(Live { alias: identity(&alias).map_err(git_error)?, label, directory: target.pin_windows_generation() }))
}

pub(in crate::packages) fn read_project(snapshot: &Snapshot, root: &Path) -> Result<GitProject, String> {
    snapshot.require_clean_pair().map_err(git_error)?;
    let directory = GitDirectory::new_detached_windows(snapshot.root.try_clone().map_err(git_error)?)?;
    let selected_deps = selected(&snapshot.root, root, &directory)?.map(|live| live.directory);
    Ok(GitProject { root: root.to_owned(), directory, selected_deps })
}

struct Draft {
    stage: Option<DetachedWindowsStage>,
    files: Vec<File>,
    journal_owns: bool,
}

impl Drop for Draft {
    fn drop(&mut self) {
        if self.journal_owns { return; }
        // Discard only handles this draft created; never inspect a sibling path.
        for file in &self.files { let _ = remove_owned(file); }
        if let Some(stage) = self.stage.take() { let _ = stage.remove_tree(); }
    }
}

pub(in crate::packages) struct Writer<'a> {
    snapshot: &'a Snapshot,
    root: &'a Path,
    owner: File,
    directory: GitDirectory,
    _lease: Lease,
}

impl<'a> Writer<'a> {
    pub(in crate::packages) fn open(snapshot: &'a Snapshot, root: &'a Path) -> Result<Self, String> {
        if snapshot.write_descriptor.is_none() { return Err("native Git requires a Windows metadata writer".into()); }
        snapshot.require_clean_pair().map_err(git_error)?;
        Self::open_held(snapshot, root)
    }

    fn open_held(snapshot: &'a Snapshot, root: &'a Path) -> Result<Self, String> {
        // Native publication enumerates rooted retirement receipts even on
        // first sync. FILE_READ_ATTRIBUTES does not authorize that listing.
        // Request precisely the listing right on this identity-checked root,
        // not GENERIC_READ or any access change to the directory or its ACL.
        let owner = open_root_with_access(root,
            FILE_READ_ATTRIBUTES | FILE_LIST_DIRECTORY | FILE_ADD_SUBDIRECTORY | FILE_ADD_FILE)
            .map_err(|error| format!("cannot open native Git publication root: {error}"))?;
        if identity(&owner).map_err(git_error)? != identity(&snapshot.root).map_err(git_error)? {
            return Err("native Git root changed while opening the metadata writer".into());
        }
        match child(&owner, NATIVE_GATE, READ | GENERIC_WRITE, SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE) {
            Ok(file) => drop(file),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => (),
            Err(error) => return Err(error.to_string()),
        }
        let lease = Lease::acquire(open_metadata(&owner, NATIVE_GATE).map_err(git_error)?, true, 0).map_err(git_error)?;
        if identity(&lease.0).map_err(git_error)? != identity(&open_metadata(&owner, NATIVE_GATE).map_err(git_error)?).map_err(git_error)? {
            return Err("native Git transaction lock was replaced".into());
        }
        let directory = GitDirectory::new_detached_windows(owner.try_clone().map_err(git_error)?)?;
        Ok(Self { snapshot, root, owner, directory, _lease: lease })
    }

    pub(in crate::packages) fn publish_add(&self, prior: &str, prior_lock: Option<&[u8]>, manifest: &str, lock: Option<&str>) -> Result<(), String> {
        if let Some(lock) = lock {
            super::pair_journal_gate::publish_replacement_pair(self.snapshot, prior.as_bytes(),
                prior_lock, manifest.as_bytes(), lock.as_bytes(), || Ok(())).map_err(git_error)
        } else {
            self.snapshot.publish(prior.as_bytes(), prior_lock, manifest.as_bytes()).map_err(git_error)
        }
    }

    pub(in crate::packages) fn project(&self) -> Result<GitProject, String> {
        let selected_deps = selected(&self.owner, self.root, &self.directory)?.map(|live| live.directory);
        Ok(GitProject { root: self.root.to_owned(), directory: self.directory.clone(), selected_deps })
    }

    fn adopt(&self, mut staged: Staging, pins: &PackageLock, draft: &mut Draft) -> Result<(String, GitDirectory), String> {
        let label = format!("{GEN_PREFIX}{}", uuid::Uuid::now_v7());
        let stage = self.directory.detached_private_rename_target(Path::new(&label)).map_err(git_error)?;
        let stage = draft.stage.insert(stage);
        let target = stage.file();
        let receipts = child(target, ".wosy-pins", READ | FILE_ADD_FILE, SHARE, FILE_CREATE, FILE_DIRECTORY_FILE)
            .map_err(git_error)?;
        let generation = stage.directory()?;
        for (name, pin) in &pins.packages {
            let adopted = staged.windows_materialize_single_stage(&self.directory, name, pin, |origin, expected| {
                let parent = origin.parent().ok_or("missing native Git stage parent")?;
                let from = open_root_with_access(parent, FILE_READ_ATTRIBUTES).map_err(git_error)?;
                let held = child(&from, name, FILE_READ_ATTRIBUTES | DELETE, SHARE, FILE_OPEN, FILE_DIRECTORY_FILE)
                    .map_err(git_error)?;
                let candidate = GitDirectory::new_detached_windows(held.try_clone().map_err(git_error)?)?;
                if candidate.identity() != expected || identity(&from).map_err(git_error)?.0 != identity(target).map_err(git_error)?.0 {
                    return Err("native staging checkout custody changed".into());
                }
                drop(candidate);
                crate::packages::windows_fs::rename_owned_no_replace(&held, target, name)
                    .map_err(|error| format!("cannot move staged native checkout {name}: {error}"))?;
                drop(held);
                let moved = generation.directory(Path::new(name))?.ok_or("moved native dependency disappeared")?;
                if moved.identity() != expected { return Err("moved native dependency changed identity".into()); }
                Ok(moved)
            }, |data| {
                let mut file = child(&receipts, name, READ | GENERIC_WRITE,
                    SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE).map_err(git_error)?;
                file.write_all(data.as_bytes()).and_then(|()| file.sync_all()).map_err(git_error)
            })?;
            if !adopted { return Err(format!("native dependency generation missing complete checkout for {name}")); }
            let installed = verify_installed_deps(self.root, &self.directory, &generation, name, pin)?
                .ok_or("native generation is missing its retained installed dependency")?;
            let observed = installed.working_tree()?;
            if !installed_tree_matches(pin, installed.baseline, &observed) {
                return Err(format!("native dependency {name} no longer matches the staged pin"));
            }
        }
        if staged.windows_has_pending() { return Err("native generation includes extra checkouts".into()); }
        Ok((label, generation))
    }
}

pub(in crate::packages) const READY: &str = ".wosy-native-ready";
pub(in crate::packages) const PREPARED: &str = ".wosy-native-prepared";
const NEXT_LOCK: &str = ".wosy-native-next-lock";
const SAVED_LOCK: &str = ".wosy-native-saved-lock";

#[derive(serde::Serialize, serde::Deserialize)]
struct Generation {
    label: String,
    directory: Vec<u8>,
    alias: Identity,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Pair {
    version: u8,
    root: Identity,
    manifest: Identity,
    before: Option<Generation>,
    after: Generation,
    original_lock: Identity,
    // None means sync with exactly the incumbent lock.
    replacement_lock: Option<(Identity, Identity)>,
}

fn observed_id(root: &File, name: &str) -> io::Result<Option<Identity>> {
    match open_metadata(root, name) {
        Ok(file) => identity(&file).map(Some),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

fn owned_metadata(root: &File, name: &str, expected: Identity) -> io::Result<File> {
    let candidate = child(root, name, READ | DELETE, SHARE, FILE_OPEN, FILE_NON_DIRECTORY_FILE)?;
    if identity(&candidate)? != expected || observed_id(root, name)? != Some(expected) {
        return Err(io::Error::other("native transaction metadata identity changed"));
    }
    Ok(candidate)
}

fn require_retained(root: &File, name: &str, expected: Option<Identity>) -> io::Result<Option<File>> {
    match observed_id(root, name)? {
        None => Ok(None),
        Some(id) if Some(id) == expected => owned_metadata(root, name, id).map(Some),
        Some(_) => Err(io::Error::other("native transaction stage has an unrelated file")),
    }
}

fn write_lock(owner: &File, label: &str, bytes: &[u8], acl: &[u8]) -> io::Result<File> {
    let mut file = child(owner, label, READ | GENERIC_WRITE | DELETE, SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE)?;
    let result = (|| {
        if security(&file)? != acl { return Err(io::Error::other("native lock stage would change lock permissions")); }
        file.write_all(bytes)?;
        file.sync_all()
    })();
    match result {
        Ok(()) => Ok(file),
        Err(error) => {
            remove_owned(&file)?;
            Err(error)
        },
    }
}

fn hold_expected(canonical: &Path, directory: &GitDirectory, stored: &Generation) -> io::Result<GitDirectory> {
    if !valid_generation(&stored.label) { return Err(io::Error::other("invalid native journal generation name")); }
    // Check the generated target is representable before admitting a staged alias.
    mount_payload(&canonical.join(&stored.label))?;
    let held = directory.directory(Path::new(&stored.label)).map_err(io::Error::other)?
        .ok_or_else(|| io::Error::other("native journal generation is missing"))?;
    if held.identity() != stored.directory { return Err(io::Error::other("native journal generation identity changed")); }
    Ok(held.pin_windows_generation())
}

impl Writer<'_> {
    pub(in crate::packages) fn publish(
        &self,
        staged: Staging,
        pins: &PackageLock,
        manifest: &str,
        pinned_lock: &[u8],
        replacement: Option<&[u8]>,
    ) -> Result<(), String> {
        let before = selected(&self.owner, self.root, &self.directory)?;
        self.prune_retired(before.as_ref().map(|live| live.label.as_str()))?;
        if !staged.windows_has_pending() && replacement.is_none() { return Ok(()); }
        let mut draft = Draft { stage: None, files: Vec::new(), journal_owns: false };
        let (label, generation) = self.adopt(staged, pins, &mut draft)?;
        let payload = mount_payload(&self.root.join(&label)).map_err(git_error)?;
        draft.files.push(create_owned_alias(&self.owner, NEXT_ALIAS, &payload).map_err(|error| format!("cannot prepare native dependency alias: {error}"))?);
        let live_lock = self.snapshot.existing(LOCKFILE).map_err(git_error)?;
        let original_lock = identity(&live_lock).map_err(git_error)?;
        let acl = security(&live_lock).map_err(git_error)?;
        if read(live_lock).map_err(git_error)? != pinned_lock {
            return Err("project lock changed while preparing its native dependency generation".into());
        }
        if let Some(lock) = replacement {
            draft.files.push(write_lock(&self.owner, NEXT_LOCK, lock, &acl).map_err(git_error)?);
            draft.files.push(write_lock(&self.owner, SAVED_LOCK, pinned_lock, &acl).map_err(git_error)?);
        }
        let replacement_lock = draft.files.get(1).zip(draft.files.get(2))
            .map(|(new, old)| Ok::<_, io::Error>((identity(new)?, identity(old)?)))
            .transpose().map_err(git_error)?;
        let pair = Pair {
            version: 1,
            root: identity(&self.owner).map_err(git_error)?,
            manifest: identity(&self.snapshot.manifest.0).map_err(git_error)?,
            before: before.as_ref().map(|item| Generation {
                label: item.label.clone(), alias: item.alias, directory: item.directory.identity().to_vec(),
            }),
            after: Generation {
                label, directory: generation.identity().to_vec(), alias: identity(&draft.files[0]).map_err(git_error)?,
            },
            original_lock, replacement_lock,
        };
        let live_manifest = self.snapshot.existing(MANIFEST).map_err(git_error)?;
        let live_lock = self.snapshot.existing(LOCKFILE).map_err(git_error)?;
        if identity(&live_manifest).map_err(git_error)? != pair.manifest
            || read(live_manifest).map_err(git_error)? != manifest.as_bytes()
            || identity(&live_lock).map_err(git_error)? != original_lock
            || security(&live_lock).map_err(git_error)? != acl
            || read(live_lock).map_err(git_error)? != pinned_lock {
            return Err("project metadata changed during native preparation; nothing was published".into());
        }
        let encoded = serde_json::to_vec(&pair).map_err(|error| error.to_string())?;
        let marker = super::pair_journal_gate::prepare_named_marker(self.snapshot, PREPARED, READY, &encoded)
            .map_err(git_error)?;
        draft.journal_owns = true;
        #[cfg(test)]
        interrupt_if_armed(Cut::Ready)?;
        let lock_result = draft.files.get(1).map(|next| replace_named(next, &self.owner, LOCKFILE))
            .unwrap_or(Ok(()));
        #[cfg(test)]
        if lock_result.is_ok() { interrupt_if_armed(Cut::Lock)?; }
        let operation = lock_result.and_then(|()| replace_named(&draft.files[0], &self.owner, ALIAS));
        #[cfg(test)]
        if operation.is_ok() { interrupt_if_armed(Cut::Alias)?; }
        drop((marker, before, generation, draft));
        let observed = recover(self.snapshot, self.root).map_err(git_error)?;
        if observed != Some(true) {
            return Err(operation.err().map_or_else(|| "native publication did not select its successor".to_string(), |error| format!("cannot publish native lock/alias pair: {error}")));
        }
        let current = selected(&self.owner, self.root, &self.directory)?;
        self.prune_retired(current.as_ref().map(|live| live.label.as_str()))
            .map_err(|error| format!("native dependencies published; retired cleanup pending: {error}"))?;
        Ok(())
    }
}

pub(in crate::packages) fn recover(snapshot: &Snapshot, canonical: &Path) -> io::Result<Option<bool>> {
    if snapshot.write_descriptor.is_none() {
        return Err(io::Error::other("native transaction recovery requires exclusive project ownership"));
    }
    let marker = match snapshot.existing(READY) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error),
    };
    let marker_id = identity(&marker)?;
    let pair: Pair = serde_json::from_reader(marker).map_err(io::Error::other)?;
    if pair.version != 1 || pair.root != identity(&snapshot.root)? || pair.manifest != identity(&snapshot.manifest.0)?
        || pair.original_lock.0 != pair.root.0 || pair.after.alias.0 != pair.root.0 {
        return Err(io::Error::other("native journal belongs to a different project generation"));
    }
    let root = &snapshot.root;
    let directory = GitDirectory::new_detached_windows(root.try_clone()?).map_err(io::Error::other)?;
    let held_after = hold_expected(canonical, &directory, &pair.after)?;
    let held_before = pair.before.as_ref().map(|before| hold_expected(canonical, &directory, before)).transpose()?;
    if held_before.as_ref() == Some(&held_after) {
        return Err(io::Error::other("native journal reuses its incumbent generation"));
    }
    let live = selected(root, canonical, &directory).map_err(io::Error::other)?;
    let same = |actual: &Live, wanted: &Generation| {
        actual.alias == wanted.alias && actual.label == wanted.label && actual.directory.identity() == wanted.directory
    };
    let after = match (&live, &pair.before) {
        (Some(live), _) if same(live, &pair.after) => true,
        (Some(live), Some(before)) if same(live, before) => false,
        (None, None) => false,
        _ => return Err(io::Error::other("native journal will not replace an unrelated alias")),
    };
    let staged_alias = match child(root, NEXT_ALIAS, READ | DELETE, SHARE, FILE_OPEN, FILE_DIRECTORY_FILE) {
        Ok(file) => {
            if after || identity(&file)? != pair.after.alias
                || alias_payload(&file)? != mount_payload(&canonical.join(&pair.after.label))? {
                return Err(io::Error::other("native journal found an unrelated staged alias"));
            }
            Some(file)
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        Err(error) => return Err(error),
    };
    let observed = observed_id(root, LOCKFILE)?;
    if let Some((next, saved)) = pair.replacement_lock {
        if next.0 != pair.root.0 || saved.0 != pair.root.0
            || next == saved || next == pair.original_lock || saved == pair.original_lock {
            return Err(io::Error::other("native journal lock identities do not describe distinct stages"));
        }
        let staged = require_retained(root, NEXT_LOCK, Some(next))?;
        let spare = require_retained(root, SAVED_LOCK, Some(saved))?;
        if after {
            if observed != Some(next) || staged.is_some() {
                return Err(io::Error::other("native successor alias does not have its lock"));
            }
        } else if observed == Some(next) {
            let file = spare.as_ref().ok_or_else(|| io::Error::other("native transaction lost its saved lock"))?;
            if security(file)? != security(&snapshot.existing(LOCKFILE)?)? {
                return Err(io::Error::other("native transaction saved lock permissions differ"));
            }
            replace_named(file, root, LOCKFILE)?;
            if observed_id(root, LOCKFILE)? != Some(saved) {
                return Err(io::Error::other("native transaction lock restoration is unresolved"));
            }
        } else if observed != Some(pair.original_lock) && observed != Some(saved) {
            return Err(io::Error::other("native transaction will not overwrite an unrelated lock"));
        }
        if let Some(file) = staged { remove_owned(&file)?; }
        if let Some(file) = spare {
            if observed_id(root, SAVED_LOCK)? == Some(saved) { remove_owned(&file)?; }
        }
    } else if observed != Some(pair.original_lock) {
        return Err(io::Error::other("native sync no longer has its exact lock"));
    }
    if let Some(file) = staged_alias { remove_owned(&file)?; }
    let obsolete = if after { pair.before.as_ref() } else { Some(&pair.after) };
    if let Some(obsolete) = obsolete { mark_retired(root, obsolete)?; }
    let owned = owned_metadata(root, READY, marker_id)?;
    remove_owned(&owned)?;
    Ok(Some(after))
}

pub(in crate::packages) fn resume(snapshot: &Snapshot, canonical: &Path) -> Result<(), String> {
    let meta = observed_id(&snapshot.root, PAIR_READY).map_err(git_error)?.is_some();
    let native = observed_id(&snapshot.root, READY).map_err(git_error)?.is_some();
    if !meta && !native { return Ok(()); }
    if meta && native { return Err("contradictory Windows dependency journals; no recovery applied".into()); }
    let _owner = Writer::open_held(snapshot, canonical)?;
    if meta {
        super::pair_journal_gate::recover_replacement_pair(snapshot).map_err(git_error)?;
    } else {
        recover(snapshot, canonical).map_err(git_error)?;
    }
    Ok(())
}

const RETIRED_PREFIX: &str = ".wosy-native-retired-";

fn retirement_name(label: &str) -> String {
    format!("{RETIRED_PREFIX}{}", &label[GEN_PREFIX.len()..])
}

fn mark_retired(root: &File, generation: &Generation) -> io::Result<()> {
    let receipt = retirement_name(&generation.label);
    match child(root, &receipt, READ | GENERIC_WRITE | DELETE,
        SHARE, FILE_CREATE, FILE_NON_DIRECTORY_FILE) {
        Ok(mut file) => {
            if let Err(error) = file.write_all(&generation.directory).and_then(|()| file.sync_all()) {
                remove_owned(&file)?;
                return Err(error);
            }
            Ok(())
        }
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            if read(open_metadata(root, &receipt)?)? != generation.directory {
                return Err(io::Error::other("retirement receipt does not match its generation"));
            }
            Ok(())
        }
        Err(error) => Err(error),
    }
}

impl Writer<'_> {
    fn prune_retired(&self, current: Option<&str>) -> Result<(), String> {
        for name in self.directory.entries()
            .map_err(|error| format!("cannot enumerate native Git retirement receipts: {error}"))? {
            let Some((name, suffix)) = name.to_str().and_then(|name| name.strip_prefix(RETIRED_PREFIX).map(|s| (name, s))) else { continue };
            let label = format!("{GEN_PREFIX}{suffix}");
            if !valid_generation(&label) || current == Some(&label) { continue; }
            let receipt = open_metadata(&self.owner, name).map_err(git_error)?;
            let id = identity(&receipt).map_err(git_error)?;
            let expected = read(receipt).map_err(git_error)?;
            if expected.len() != 32 { return Err("invalid native retirement receipt".into()); }
            match self.directory.dispose_retired_windows_generation(Path::new(&label), &expected) {
                Ok(()) => (),
                Err(error) if error.kind() == io::ErrorKind::NotFound => (),
                // An old opened checkout retains its generation, including in
                // another Wosy process. Its retirement is retried later.
                Err(error) if matches!(error.raw_os_error(), Some(32 | 33)) => continue,
                Err(error) => return Err(error.to_string()),
            }
            let held = owned_metadata(&self.owner, name, id).map_err(git_error)?;
            remove_owned(&held).map_err(git_error)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::packages) enum Cut { Ready, Lock, Alias }

#[cfg(test)]
thread_local! {
    static ARMED: std::cell::Cell<Option<Cut>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(in crate::packages) fn arm_interruption(cut: Cut) {
    ARMED.with(|armed| assert!(armed.replace(Some(cut)).is_none()));
}

#[cfg(test)]
fn interrupt_if_armed(cut: Cut) -> Result<(), String> {
    ARMED.with(|armed| {
        if armed.get() == Some(cut) {
            armed.set(None);
            Err(format!("fixture interruption after {cut:?}"))
        } else {
            Ok(())
        }
    })
}
