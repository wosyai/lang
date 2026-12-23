//! Exact authored source metadata. This is a tooling projection of the
//! accepted CST and its original annotation plane, not a second parser or
//! an interpretation of where a symbolic operation comes from.
use crate::{graph::{Error, GraphRead, NodeId, RootKind}, source_revision::{recorded_schema, ProducerSchema}};
use std::collections::BTreeMap;
use wosy_protocol::{base_syntax_schema, Identity};
use wosy_syntax::{ByteSpan, CanonicalCstRoot, SourceIdentity, SyntaxKind};

#[derive(Clone)]
pub struct LanguageAuthority {
    pub schema: ProducerSchema,
    version: String,
}

impl LanguageAuthority {
    /// Register the version selected by the installed compiler. A project
    /// reference copy, a crate version or a wire field cannot supply it.
    pub fn new(schema: ProducerSchema, selected_language_version: String) -> Result<Self, Error> {
        if selected_language_version.trim() != selected_language_version || selected_language_version.is_empty()
            || selected_language_version.chars().any(char::is_control)
        {
            return Err(Error::Invalid("host did not select a canonical language version"));
        }
        Ok(Self { schema, version: selected_language_version })
    }

    pub fn version(&self) -> &str { &self.version }
}

pub struct AuthoredSource {
    pub source: SourceIdentity,
    pub span: ByteSpan,
    pub ast_selector: String,
    pub language_version: String,
    pub file_hash: Identity,
    pub source_line: String,
    /// The witness producer can root its actual use of source text here.
    pub annotations: NodeId,
    /// The exact file-level relation; peers need not treat unrelated
    /// annotation files as observations in derived proof facts.
    pub annotation_file: NodeId,
    pub executable_file: NodeId,
}

pub struct SelectedLocation<'a> {
    pub package: Identity,
    pub source: &'a SourceIdentity,
    pub executable_selector: &'a [u32],
    pub executable_kind: SyntaxKind,
    pub executable_span: ByteSpan,
}

struct SourceFile {
    executable: CanonicalCstRoot,
    original: CanonicalCstRoot,
    text: String,
    raw: blake3::Hash,
    annotation_file: NodeId,
    executable_file: NodeId,
}

pub struct MetadataSession<'read, 'graph> {
    read: &'read GraphRead<'graph>,
    authority: &'read LanguageAuthority,
    addresses: &'read BTreeMap<(String, String), Identity>,
    annotations: NodeId,
    files: BTreeMap<(Identity, String), SourceFile>,
}

impl<'read, 'graph> MetadataSession<'read, 'graph> {
    pub(crate) fn bind(read: &'read GraphRead<'graph>, authority: &'read LanguageAuthority,
        addresses: &'read BTreeMap<(String, String), Identity>) -> Result<Self, Error> {
        let config = read.component(RootKind::ProjectConfig)?
            .ok_or(Error::Invalid("source witness has no selected grammar metadata"))?;
        let actual = recorded_schema(&config)?;
        let (grammar, lowering) = base_syntax_schema();
        if actual.grammar != authority.schema.grammar || actual.lowering != authority.schema.lowering
            || actual.grammar != grammar || actual.lowering != lowering
        {
            return Err(Error::Invalid("source witness needs an original-source mapping for this selected grammar/lowering"));
        }
        let annotations = *read.selected_snapshot()?.roots.get(&RootKind::Annotations)
            .ok_or(Error::Invalid("source witness missing original annotation plane"))?;
        Ok(Self { read, authority, addresses, annotations, files: BTreeMap::new() })
    }

    pub fn resolve_prepared(
        &mut self, source: &SourceIdentity, kind: SyntaxKind, span: ByteSpan,
    ) -> Result<AuthoredSource, Error> {
        let owner = (source.project.clone(), source.package.clone());
        let package = *self.addresses.get(&owner)
            .ok_or(Error::Invalid("compiler occurrence has no resolved source package"))?;
        self.resolve_unique(package, source, kind, span)
    }

    /// Resolve a span from a current compiler occurrence when its canonical
    /// syntax kind selects just one node. An ambiguous occurrence is not
    /// assigned guessed source metadata.
    pub fn resolve_unique(
        &mut self, package: Identity, source: &SourceIdentity, kind: SyntaxKind, span: ByteSpan,
    ) -> Result<AuthoredSource, Error> {
        let file = self.load(package, source)?;
        let path = file.executable.unique_executable_selector(span, kind)
            .ok_or(Error::Invalid("compiler source occurrence is missing or ambiguous in CST"))?;
        self.resolve(SelectedLocation { package, source, executable_selector: &path,
            executable_kind: kind, executable_span: span })
    }

    pub fn resolve(&mut self, location: SelectedLocation<'_>) -> Result<AuthoredSource, Error> {
        let annotations = self.annotations;
        let version = self.authority.version().to_owned();
        let file = self.load(location.package, location.source)?;
        let (_, kind, base) = file.executable.locate_executable_selector(location.executable_selector)
            .ok_or(Error::Invalid("selected occurrence disappeared from executable CST"))?;
        if kind != location.executable_kind || base != location.executable_span {
            return Err(Error::Invalid("source witness selector is not the exact compiler occurrence"));
        }
        let (selector, original_kind, span) = file.original.locate_executable_selector(location.executable_selector)
            .ok_or(Error::Invalid("compiler occurrence has no original source mapping"))?;
        if original_kind != kind { return Err(Error::Invalid("original source occurrence has different syntax kind")); }
        let before = file.text.get(..span.start as usize)
            .ok_or(Error::Invalid("source position does not lie on a text boundary"))?;
        let line_start = before.rfind('\n').map_or(0, |position| position + 1);
        let line = file.text[line_start..].split('\n').next().unwrap_or("").trim_end_matches('\r');
        let mut ast_selector = String::from("0");
        for child in selector { ast_selector.push('.'); ast_selector.push_str(&child.to_string()); }
        Ok(AuthoredSource { source: file.original.source.clone(), span, ast_selector,
            language_version: version, file_hash: Identity(*file.raw.as_bytes()),
            source_line: line.to_owned(), annotations, annotation_file: file.annotation_file,
            executable_file: file.executable_file })
    }
    fn load(&mut self, package: Identity, source: &SourceIdentity) -> Result<&SourceFile, Error> {
        use std::collections::btree_map::Entry;
        let owner = (source.project.clone(), source.package.clone());
        if self.addresses.get(&owner) != Some(&package) {
            return Err(Error::Invalid("source witness provenance does not match its resolved package"));
        }
        let file = match self.files.entry((package, source.path.clone())) {
            Entry::Occupied(found) => found.into_mut(),
            Entry::Vacant(open) => {
                let file = self.read.selected_file(package, &source.path)?
                    .ok_or(Error::Invalid("source witness file is outside selected snapshot"))?;
                let identity = file.executable_provenance(source.project.clone(), source.package.clone());
                let executable = file.canonical_cst(identity.clone(), false)?;
                let original = file.canonical_cst(identity, true)?;
                let text = original.root.text().to_string();
                let raw = blake3::hash(text.as_bytes());
                open.insert(SourceFile { executable, original, text, raw,
                    annotation_file: file.annotation_file(), executable_file: file.executable_file() })
            }
        };
        if &file.executable.source != source {
            return Err(Error::Invalid("source witness belongs to a different compiler file revision"));
        }
        Ok(file)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{graph::GraphStore, source_revision::SourcePublication};
    use wosy_protocol::{source::FileStructure, WorkspaceRevision};

    #[tokio::test]
    async fn projects_exact_original_source_from_the_active_cst_occurrence() {
        let folder = std::env::temp_dir().join(format!("wosy-source-witness-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        struct Remove(std::path::PathBuf);
        impl Drop for Remove { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
        let _remove = Remove(folder.clone());
        let graph = GraphStore::open(&folder, 1_048_576, 1_048_576).await.unwrap();
        let text = "%%start\n#WHY: posição original\nu8 count = 7;\n%%end\n".to_owned();
        let source = SourceIdentity::new("test".into(), "main".into(), "main.w".into(), "raw".into());
        let parsed = wosy_syntax::parse(source, text.clone(), &[String::from("WHY")]);
        assert!(parsed.errors.is_empty());
        let file = FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap();
        let package = Identity([14; 32]);
        let (grammar, lowering) = base_syntax_schema();
        let schema = ProducerSchema { grammar, lowering };
        let event = WorkspaceRevision {
            event: Identity([1; 32]), previous_observation: None, executable_inputs: Identity([2; 32]),
            git: None, project_config: Identity([3; 32]), dependencies: Identity([4; 32]),
            grammar, lowering, profile: Identity([5; 32]), target: None, parameter_overrides: BTreeMap::new(),
        };
        let delta = file.delta(package, "main.w".into(), None).unwrap();
        let root = SourcePublication::prepare(None, &event, &[delta], schema, [], [])
            .unwrap().publish(&graph).await.unwrap();
        let selected = graph.read(root).await.unwrap().unwrap();
        let found = selected.selected_file(package, "main.w").unwrap().unwrap();
        let executable = found.executable_provenance("test".into(), "main".into());
        let plain_cst = found.canonical_cst(executable.clone(), false).unwrap();
        let header = selected.selected_executable(package, "main.w", "test".into(), "main".into()).unwrap().unwrap();
        assert_eq!(header.id, found.executable_file());
        assert_eq!(header.restore().unwrap().snapshot(), plain_cst.snapshot());
        assert!(crate::comptime::AuthoredFragment::selected_anchors(&selected, package, &executable).unwrap().is_empty());
        assert!(selected.selected_executable(Identity([15; 32]), "main.w", "test".into(), "main".into()).unwrap().is_none());
        assert_eq!(found.canonical_cst(executable.clone(), true).unwrap().root.text().to_string(), text);
        let plain = plain_cst.root.text().to_string();
        let start = u32::try_from(plain.find("count").unwrap()).unwrap();
        let original = u32::try_from(text.find("count").unwrap()).unwrap();
        let authority = LanguageAuthority::new(schema, "fixture-language".into()).unwrap();
        let allowed = BTreeMap::from([(("test".into(), "main".into()), package)]);
        let mut metadata = MetadataSession::bind(&selected, &authority, &allowed).unwrap();
        let source = metadata.resolve_prepared(&executable, SyntaxKind::Identifier, ByteSpan::new(start, start + 5)).unwrap();
        assert_eq!(source.span, ByteSpan::new(original, original + 5));
        assert_eq!(source.source, executable);
        assert_eq!(source.file_hash, Identity(*blake3::hash(text.as_bytes()).as_bytes()));
        assert_eq!(source.source_line, "u8 count = 7;");
        assert_eq!(source.language_version, "fixture-language");
        let wrong_package = SourceIdentity { package: "unrelated".into(), ..executable };
        assert!(metadata.resolve_unique(package, &wrong_package, SyntaxKind::Identifier, ByteSpan::new(start, start + 5)).is_err());
        drop(metadata);
        drop(selected);
        graph.close().await.unwrap();
    }
}
