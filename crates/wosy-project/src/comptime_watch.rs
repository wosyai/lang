//! Capture the exact file matches of one comptime identifier. Declaring a
//! watch does not grant the runner a mount or any filesystem permission.
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File, ReadDir},
    io::{self, Read},
    path::{Path, PathBuf},
};
use toml_edit::Table;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct WatchRules {
    pub owner: Vec<String>,
    pub consumer: Vec<String>,
}

impl WatchRules {
    pub fn selected(
        owner: &Table, consumer: &Table, dependency_alias: Option<&str>, identifier: &str,
    ) -> Result<Self, String> {
        if identifier.is_empty() || identifier.contains(':') {
            return Err("expected an unqualified package-local comptime identifier".into());
        }
        let local = selected_patterns(owner, identifier, "watch")?;
        let additional = dependency_alias.map(|name| {
            selected_patterns(consumer, &format!("{name}:{identifier}"), "watch_add")
        }).transpose()?.unwrap_or_default();
        Ok(Self { owner: local, consumer: additional })
    }

    /// Validate the client's selected claims using the same matching
    /// machine, without reopening or reading any watched file in the daemon.
    /// The reporting client owns completeness; this verifies admissibility.
    pub fn validate_observation(&self, observed: &WatchObservation) -> io::Result<()> {
        for (globs, files) in [(&self.owner, &observed.owner), (&self.consumer, &observed.consumer)] {
            let patterns = compile_patterns(globs)?;
            let initial = initial_states(&patterns);
            for path in files.keys() {
                let mut states = initial.clone();
                for segment in path.split('/') {
                    if matches!(segment, "" | "." | "..") || segment.contains('\\') {
                        return Err(io::Error::new(io::ErrorKind::InvalidInput, "watch report contains a noncanonical path"));
                    }
                    states = advance(&patterns, &states, segment);
                }
                if !accepts(&patterns, &states) {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput,
                        "watch report contains a path outside its selected rules"));
                }
            }
        }
        Ok(())
    }

    pub fn observe(&self, owner_root: &Path, consumer_root: &Path) -> io::Result<WatchObservation> {
        Ok(WatchObservation {
            owner: observe(owner_root, &self.owner)?,
            consumer: observe(consumer_root, &self.consumer)?,
        })
    }
}

/// Watch roots come from the consuming project's installed selection, not
/// from an evaluator's fragment or a package's declarations.
pub struct SelectedWatches {
    owner_root: PathBuf,
    consumer_root: PathBuf,
    rules: WatchRules,
}

impl SelectedWatches {
    pub(crate) fn new(owner_root: PathBuf, consumer_root: PathBuf, rules: WatchRules) -> Self {
        Self { owner_root, consumer_root, rules }
    }

    pub fn rules(&self) -> &WatchRules { &self.rules }

    pub fn observe(&self) -> io::Result<WatchObservation> {
        self.rules.observe(&self.owner_root, &self.consumer_root)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct WatchObservation {
    pub owner: BTreeMap<String, [u8; 32]>,
    pub consumer: BTreeMap<String, [u8; 32]>,
}

fn selected_patterns(manifest: &Table, name: &str, field: &str) -> Result<Vec<String>, String> {
    let Some(group) = manifest.get("comptime") else { return Ok(Vec::new()); };
    let group = group.as_table().ok_or_else(|| "comptime must be a table".to_owned())?;
    let Some(row) = group.get(name) else { return Ok(Vec::new()); };
    let row = row.as_table().ok_or_else(|| format!("comptime.{name} must be a table"))?;
    let Some(item) = row.get(field) else { return Ok(Vec::new()); };
    let values = item.as_array().ok_or_else(|| format!("comptime.{name}.{field} must be an array"))?;
    let paths: BTreeSet<_> = values.iter().map(|value| {
        let text = value.as_str().ok_or_else(|| format!("comptime.{name}.{field} must contain path strings"))?;
        compile_glob(text).map_err(|error| format!("comptime.{name}.{field}: {error}"))?;
        Ok::<_, String>(text.to_owned())
    }).collect::<Result<_, _>>()?;
    Ok(paths.into_iter().collect())
}

enum PathPart { Recursive, Segment(Vec<Token>) }
enum Token {
    Literal(char),
    Any,
    Repetition,
    Class { negate: bool, ranges: Vec<(char, char)> },
}

fn compile_glob(pattern: &str) -> Result<Vec<PathPart>, &'static str> {
    pattern.split('/').map(|component| {
        match component {
            "" | "." | ".." => return Err("watch path must be a relative, canonical glob"),
            "**" => return Ok(PathPart::Recursive),
            _ => {}
        }
        let mut stream = component.chars().peekable();
        let mut tokens = Vec::new();
        while let Some(ch) = stream.next() {
            let token = match ch {
                '*' => {
                    if matches!(tokens.last(), Some(Token::Repetition)) { continue; }
                    Token::Repetition
                }
                '?' => Token::Any,
                '\\' => Token::Literal(stream.next().ok_or("unfinished watch escape")?),
                '[' => {
                    let negate = stream.next_if(|ch| matches!(ch, '!' | '^')).is_some();
                    let mut ranges = Vec::new();
                    loop {
                        let start = stream.next().ok_or("unterminated bracket watch glob")?;
                        if start == ']' && !ranges.is_empty() { break; }
                        let end = if stream.next_if_eq(&'-').is_some() {
                            let end = stream.next().ok_or("unfinished range in watch glob")?;
                            if end == ']' || end < start { return Err("invalid range in watch glob"); }
                            end
                        } else { start };
                        ranges.push((start, end));
                    }
                    Token::Class { negate, ranges }
                }
                other => Token::Literal(other),
            };
            tokens.push(token);
        }
        Ok(PathPart::Segment(tokens))
    }).collect()
}

fn matches_segment(tokens: &[Token], name: &str) -> bool {
    let mut previous = vec![false; tokens.len() + 1];
    let mut current = previous.clone();
    previous[0] = true;
    for (index, token) in tokens.iter().enumerate() {
        if matches!(token, Token::Repetition) { previous[index+1] = previous[index]; }
    }
    for ch in name.chars() {
        current[0] = false;
        for (index, token) in tokens.iter().enumerate() {
            current[index+1] = match token {
                Token::Repetition => current[index] || previous[index+1],
                Token::Literal(expected) => previous[index] && ch == *expected,
                Token::Any => previous[index],
                Token::Class { negate, ranges } =>
                    previous[index] && (*negate != ranges.iter().any(|(a, b)| *a <= ch && ch <= *b)),
            };
        }
        std::mem::swap(&mut current, &mut previous);
    }
    previous[tokens.len()]
}

type State = (usize, usize);

fn add_state(selected: &mut BTreeSet<State>, patterns: &[Vec<PathPart>], label: usize, mut part: usize) {
    loop {
        if !selected.insert((label, part)) || !matches!(patterns[label].get(part), Some(PathPart::Recursive)) {
            break;
        }
        part += 1;
    }
}

fn compile_patterns(globs: &[String]) -> io::Result<Vec<Vec<PathPart>>> {
    globs.iter().map(|glob|
        compile_glob(glob).map_err(|message| io::Error::new(io::ErrorKind::InvalidInput, message))
    ).collect()
}

fn initial_states(patterns: &[Vec<PathPart>]) -> BTreeSet<State> {
    let mut states = BTreeSet::new();
    for label in 0..patterns.len() { add_state(&mut states, patterns, label, 0); }
    states
}

fn advance(patterns: &[Vec<PathPart>], states: &BTreeSet<State>, name: &str) -> BTreeSet<State> {
    let mut next = BTreeSet::new();
    for &(label, part) in states {
        match patterns[label].get(part) {
            Some(PathPart::Recursive) => add_state(&mut next, patterns, label, part),
            Some(PathPart::Segment(tokens)) if matches_segment(tokens, name) =>
                add_state(&mut next, patterns, label, part + 1),
            _ => {}
        }
    }
    next
}

fn accepts(patterns: &[Vec<PathPart>], states: &BTreeSet<State>) -> bool {
    states.iter().any(|&(label, part)| part == patterns[label].len())
}

struct Directory {
    entries: ReadDir,
    relative: String,
    states: BTreeSet<State>,
}

fn observe(root: &Path, globs: &[String]) -> io::Result<BTreeMap<String, [u8; 32]>> {
    let mut files = BTreeMap::new();
    if globs.is_empty() { return Ok(files); }
    let patterns = compile_patterns(globs)?;
    let root = root.canonicalize()?;
    let states = initial_states(&patterns);
    let mut stack = vec![Directory { entries: fs::read_dir(&root)?, relative: String::new(), states }];
    while let Some(directory) = stack.last_mut() {
        let Some(entry) = directory.entries.next() else { stack.pop(); continue; };
        let entry = entry?;
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue; };
        let advanced = advance(&patterns, &directory.states, name);
        if advanced.is_empty() { continue; }
        let path = entry.path();
        let relative = if directory.relative.is_empty() { name.to_owned() }
            else { format!("{}/{name}", directory.relative) };
        let kind = entry.file_type()?;
        if kind.is_dir() && advanced.iter().any(|&(label, part)| part < patterns[label].len()) {
            stack.push(Directory { entries: fs::read_dir(path)?, relative, states: advanced });
        } else if accepts(&patterns, &advanced) {
            if kind.is_file() {
                files.insert(relative, digest(path)?);
            } else if kind.is_symlink() {
                let target = path.canonicalize()?;
                if !target.starts_with(&root) {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput, "watched file resolves outside its selected root"));
                }
                // Never descend through an alias to a directory.
                if target.is_file() { files.insert(relative, digest(target)?); }
            }
        }
    }
    Ok(files)
}

fn digest(path: PathBuf) -> io::Result<[u8; 32]> {
    let mut file = File::open(path)?;
    let mut chunk = [0u8; 64 * 1024];
    let mut hash = blake3::Hasher::new();
    loop {
        let count = file.read(&mut chunk)?;
        if count == 0 { break; }
        hash.update(&chunk[..count]);
    }
    Ok(*hash.finalize().as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn watches_belong_to_the_exact_selected_project_manifest() {
        struct Temp(PathBuf);
        impl Drop for Temp { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
        let temporary = Temp(std::env::temp_dir().join(format!("wosy-watch-profile-{}", std::process::id())));
        let root = &temporary.0;
        fs::create_dir_all(root.join("data")).unwrap();
        fs::create_dir_all(root.join("tests")).unwrap();
        fs::write(root.join("data/input.json"), b"watch content").unwrap();
        fs::write(root.join("tests/smoke.w"), b"%%start\n%%end").unwrap();
        let manifest = format!("{}\ncomptime_builder = 'llvm_wasm'\ncomptime_runner = 'wasmtime'\nbuild_permissions = []\nbuild_mounts = []\n[limits]\nmax_lowered_statements_per_file = 10000\n[comptime.schemas]\nwatch = ['data/input.json']\n",
            include_str!("../../../stdlib/wosy.toml"));
        fs::write(root.join("wosy.toml"), &manifest).unwrap();
        let selected = crate::compilation_selection::Selection::load(root, None, None, &BTreeMap::new()).unwrap();
        let commands = selected.comptime_commands().unwrap();
        assert_eq!(commands.builder.toolchain_identity, "llvm-18.1.x");
        assert!(commands.permissions.is_empty() && commands.mounts.is_empty());
        let watch = selected.comptime_watches(None, "schemas").unwrap();
        let observed = watch.observe().unwrap();
        assert_eq!(observed.owner["data/input.json"], *blake3::hash(b"watch content").as_bytes());
        assert!(observed.consumer.is_empty());
        fs::write(root.join("wosy.toml"), format!("{manifest}# changed after selection\n")).unwrap();
        assert!(selected.comptime_watches(None, "schemas").is_err());
        assert!(selected.comptime_commands().is_err());
    }

    #[test]
    fn watch_and_watch_add_resolve_against_separate_roots_and_notice_new_matches() {
        struct Temp(PathBuf);
        impl Drop for Temp { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
        let temporary = Temp(std::env::temp_dir().join(format!("wosy-watch-{}", std::process::id())));
        let owner = temporary.0.join("dep");
        let consumer = temporary.0.join("workspace");
        fs::create_dir_all(owner.join("data/nested")).unwrap();
        fs::create_dir_all(consumer.join("data")).unwrap();
        fs::write(owner.join("data/input1.json"), b"one").unwrap();
        fs::write(owner.join("data/nested/input3.json"), b"three").unwrap();
        fs::write(owner.join("data/ignored.txt"), b"ignore").unwrap();
        fs::write(consumer.join("data/input1.json"), b"consumer").unwrap();
        let owning: toml_edit::DocumentMut = "[comptime.schemas]\nwatch = [\"data/**/input[1-9].json\"]".parse().unwrap();
        let consuming: toml_edit::DocumentMut = "[comptime.\"std:schemas\"]\nwatch_add = [\"data/input?.json\"]".parse().unwrap();
        let rules = WatchRules::selected(owning.as_table(), consuming.as_table(), Some("std"), "schemas").unwrap();
        let first = rules.observe(&owner, &consumer).unwrap();
        assert_eq!(first.owner.len(), 2);
        assert_eq!(first.consumer.len(), 1);
        assert_ne!(first.owner["data/input1.json"], first.consumer["data/input1.json"]);
        fs::write(consumer.join("data/input2.json"), b"new match").unwrap();
        let second = rules.observe(&owner, &consumer).unwrap();
        assert_eq!(first.owner, second.owner);
        assert_ne!(first.consumer, second.consumer);
    }
}
