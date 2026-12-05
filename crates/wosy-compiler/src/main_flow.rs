//! The native compiler side of the common authored MainFlow boundary.
//! No default checker is installed and this module performs no effects.
use super::{Diagnostic, ScalarTargetLayout};
use wosy_syntax::{CanonicalCstRoot, FreshParseResult, SourceIdentity, SourceSpan};

/// Semantic identities owned by the native checker, not by a command or
/// environment variable. A backend must change them if its analysis policy
/// or its owned evidence representation changes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeMainFlowVersion {
    pub image: [u8; 32],
    pub semantics: [u8; 32],
    pub evidence_schema: [u8; 32],
}

/// The locally parsed authority for exactly the selected authored file,
/// profile and layout. The receiver can derive its own typed Check graph
/// here, without accepting another compiler's declaration IDs.
pub struct NativeMainFlowSource {
    parsed: FreshParseResult,
    layout: ScalarTargetLayout,
    profile: String,
    categories: Box<[String]>,
    shape: [u8; 32],
}

impl NativeMainFlowSource {
    pub fn verify(
        owner: &SourceIdentity, authored: &str, categories: &[String], shape: [u8; 32],
        profile: &str, layout: ScalarTargetLayout,
    ) -> Option<Self> {
        if profile.is_empty() || !matches!(layout, ScalarTargetLayout::NATIVE64 | ScalarTargetLayout::WASM32) {
            return None;
        }
        let parsed = wosy_syntax::verify_main_flow_source(owner, authored, categories, shape)?;
        Some(Self { parsed, profile: profile.to_owned(), layout, categories: categories.into(), shape })
    }

    /// Exact configuration used to verify this authored input.
    pub fn categories(&self) -> &[String] { &self.categories }
    pub fn shape(&self) -> [u8; 32] { self.shape }
    pub fn canonical(&self) -> &CanonicalCstRoot { self.parsed.result().canonical_cst() }
    pub fn profile(&self) -> &str { &self.profile }
    pub fn layout(&self) -> ScalarTargetLayout { self.layout }
    pub fn source_text(&self) -> &str { &self.parsed.result().text }

    fn owns(&self, span: &SourceSpan) -> bool {
        span.source == self.canonical().source
            && self.source_text().get(span.range.start as usize..span.range.end as usize).is_some()
    }

    /// Validate projected authored locations, without normalizing, sorting,
    /// interpreting witnesses or applying any stdout/stderr/file intent.
    pub fn admits<E>(&self, report: &NativeCheckReport<E>) -> bool {
        report.ordered().iter().all(|entry| match entry {
            NativeCheckEntry::Diagnostic(diagnostic) => diagnostic.labels.iter().all(|label| self.owns(&label.span)),
            NativeCheckEntry::Evidence { origin, .. } => self.owns(origin),
            NativeCheckEntry::Effects { origin, deferred } => self.owns(origin)
                && [ &deferred.stdout_span, &deferred.stderr_span, &deferred.code_span, &deferred.files_span ]
                    .into_iter().flatten().all(|span| self.owns(span))
                && deferred.files.iter().all(|file|
                    [ &file.path_span, &file.bytes_span ].into_iter().flatten().all(|span| self.owns(span))),
        })
    }
}

/// A selected authored module as supplied by the local source store. Role
/// stamps are checked against this compiler's parser before exposing any CST.
#[doc(hidden)]
pub struct SelectedNativeGraphModule<'a> {
    pub source: &'a SourceIdentity,
    pub text: &'a str,
    pub roles: [u8; 32],
}

/// Exact local parser receipts for a selected graph's authored modules.
/// This does not resolve imports, install checkpoints or grant proof authority.
#[doc(hidden)]
pub struct VerifiedNativeGraphSources {
    modules: Box<[FreshParseResult]>,
}

impl VerifiedNativeGraphSources {
    pub fn verify(entries: &[SelectedNativeGraphModule<'_>], categories: &[String]) -> Option<Self> {
        if entries.is_empty() { return None; }
        let mut owners = std::collections::HashSet::with_capacity(entries.len());
        let mut modules = Vec::with_capacity(entries.len());
        for entry in entries {
            let source = entry.source;
            if !owners.insert((&source.project, &source.package, &source.path))
                || blake3::hash(entry.text.as_bytes()).to_hex().as_str() != source.revision
            { return None; }
            let fresh = wosy_syntax::parse_with_snapshot(source.clone(), entry.text.to_owned(), categories);
            let parsed = fresh.result();
            if !parsed.is_valid() || wosy_syntax::local_main_flow_role_stamp(
                &parsed.canonical_cst().root, &parsed.text,
            )? != entry.roles { return None; }
            modules.push(fresh);
        }
        Some(Self { modules: modules.into_boxed_slice() })
    }

    /// Preserve the selected order, with the configured entry at index zero.
    pub fn canonical_modules(&self) -> impl ExactSizeIterator<Item = &CanonicalCstRoot> {
        self.modules.iter().map(|module| module.result().canonical_cst())
    }

    pub fn owns_span(&self, span: &SourceSpan) -> bool {
        self.modules.iter().any(|module| {
            let parsed = module.result();
            parsed.canonical_cst().source == span.source
                && parsed.text.get(span.range.start as usize..span.range.end as usize).is_some()
        })
    }
}

#[derive(Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct DeferredCheckFile {
    pub path: String,
    pub bytes: Vec<u8>,
    pub path_span: Option<SourceSpan>,
    pub bytes_span: Option<SourceSpan>,
}

/// Retained together and never executed by the Check evaluator.
#[derive(Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct DeferredCheckEffects {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub code: num_bigint::BigInt,
    pub files: Vec<DeferredCheckFile>,
    pub stdout_span: Option<SourceSpan>,
    pub stderr_span: Option<SourceSpan>,
    pub code_span: Option<SourceSpan>,
    pub files_span: Option<SourceSpan>,
}

#[derive(Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum NativeCheckEntry<E> {
    Diagnostic(Diagnostic),
    Evidence { origin: SourceSpan, owned: E },
    Effects { origin: SourceSpan, deferred: DeferredCheckEffects },
}

/// The entire ordered report. Its native checker may use arbitrarily rich
/// proof, span, witness, or continuation representations in its owned E;
/// the boundary does not flatten them to a common subset. A backend owns
/// any nested locations in E; only the explicit authored locations in the
/// ordered entry wrapper can be projected by this boundary.
#[derive(Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct NativeCheckReport<E>(Vec<NativeCheckEntry<E>>);

impl<E> NativeCheckReport<E> {
    pub fn ordered(&self) -> &[NativeCheckEntry<E>] { &self.0 }
    pub fn from_ordered(entries: Vec<NativeCheckEntry<E>>) -> Self { Self(entries) }
}

pub enum NativeCheckProgress<E> {
    Complete(NativeCheckReport<E>),
    Partial(NativeCheckReport<E>),
    /// Retain explanatory evidence, but this is neither a verdict nor
    /// resumable progress and must not replace an existing partial result.
    Unsupported(NativeCheckReport<E>),
}

/// A future or separately approved native checker implements this in its
/// own compiler. The standalone build has no such implementation by default.
pub trait NativeMainFlowChecker: Send + Sync + 'static {
    type Evidence: Send + Sync + 'static;

    /// Cheap and non-reentrant. A native binding observes this before
    /// querying or returning a report from cache.
    fn version(&self) -> NativeMainFlowVersion;

    /// Optional codec identity for an exact-revision checkpoint. Updating
    /// its format or call-frame derivation must change this identity.
    fn exact_checkpoint_codec(&self) -> Option<[u8; 32]> { None }

    /// Encode only a real suspended state produced by this checker.
    fn encode_exact_checkpoint(&self, _partial: &NativeCheckReport<Self::Evidence>)
        -> Result<Option<Vec<u8>>, Box<dyn std::error::Error + Send + Sync>> {
        Ok(None)
    }

    /// Revalidate the types, active frames and pending witness in the exact
    /// compiler-owned input before admitting a previous checkpoint. Invalid or
    /// no longer applicable evidence is not resumable.
    fn decode_exact_checkpoint(&self, _source: &NativeMainFlowSource, _bytes: &[u8])
        -> Result<Option<NativeCheckReport<Self::Evidence>>, Box<dyn std::error::Error + Send + Sync>> {
        Ok(None)
    }

    /// Produce statements of fact and deferred intents only. The native
    /// evaluator must not write diagnostics, invoke tools, or apply effects.
    fn check(
        &self, source: &NativeMainFlowSource, previous: Option<&NativeCheckReport<Self::Evidence>>,
    ) -> Result<NativeCheckProgress<Self::Evidence>, Box<dyn std::error::Error + Send + Sync>>;
}

#[cfg(test)]
mod verified_native_graph_tests {
    use super::*;
    use wosy_syntax::ByteSpan;

    fn authored(path: &str, text: &str) -> (SourceIdentity, [u8; 32]) {
        let source = SourceIdentity::new("test-project".into(), "test-package".into(),
            path.into(), blake3::hash(text.as_bytes()).to_hex().to_string());
        let fresh = wosy_syntax::parse_with_snapshot(source.clone(), text.into(), &[]);
        let roles = wosy_syntax::local_main_flow_role_stamp(&fresh.result().canonical_cst().root, text).unwrap();
        (source, roles)
    }

    #[test]
    fn native_graph_sources_bind_order_revision_roles_and_exact_spans() {
        let root = "%%start\nnamespace n = local \"src/helper.w\";\n%%end";
        let helper = "%%start\n%%end";
        let (entry, entry_roles) = authored("src/main.w", root);
        let (module, module_roles) = authored("src/helper.w", helper);
        fn make<'a>(source: &'a SourceIdentity, text: &'a str, roles: [u8; 32]) -> SelectedNativeGraphModule<'a> {
            SelectedNativeGraphModule { source, text, roles }
        }
        let verified = VerifiedNativeGraphSources::verify(&[
            make(&entry, root, entry_roles), make(&module, helper, module_roles),
        ], &[]).unwrap();
        assert_eq!(verified.canonical_modules().map(|module| &module.source).collect::<Vec<_>>(), [&entry, &module]);
        assert!(verified.owns_span(&SourceSpan::new(module.clone(), ByteSpan::new(0, 1))));
        assert!(!verified.owns_span(&SourceSpan::new(module.clone(), ByteSpan::new(0, 999))));
        let mut stale = module.clone();
        stale.revision.push('X');
        assert!(!verified.owns_span(&SourceSpan::new(stale.clone(), ByteSpan::new(0, 1))));
        assert!(VerifiedNativeGraphSources::verify(&[
            make(&entry, root, entry_roles), make(&stale, helper, module_roles),
        ], &[]).is_none());
        assert!(VerifiedNativeGraphSources::verify(&[
            make(&entry, root, entry_roles), make(&module, helper, entry_roles),
        ], &[]).is_none());
        assert!(VerifiedNativeGraphSources::verify(&[
            make(&entry, root, entry_roles), make(&entry, root, entry_roles),
        ], &[]).is_none());
    }
}
