//! The native compiler side of the common authored MainFlow boundary.
//! No default checker is installed and this module performs no effects.
use super::{Diagnostic, ScalarTargetLayout};
use wosy_syntax::{ByteSpan, CanonicalCstRoot, FreshParseResult, SelectedNativeGraphModule, SourceIdentity, SourceSpan, VerifiedNativeGraphSources};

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
    authored: NativeMainFlowAuthored,
    layout: ScalarTargetLayout,
    profile: String,
    categories: Box<[String]>,
    shape: [u8; 32],
    checkpoint_key: Option<[u8; 32]>,
}

enum NativeMainFlowAuthored {
    Root(FreshParseResult),
    Graph { sources: VerifiedNativeGraphSources, edges: Box<[Vec<NativeMainFlowEdge>]> },
}

/// Resolved import selected by the source store, matched with this parser's
/// exact written namespace declaration before the evaluator can use it.
#[derive(Debug, Eq, PartialEq)]
pub struct NativeMainFlowEdge {
    pub origin: String,
    pub path: String,
    pub binding: String,
    pub span: ByteSpan,
    pub target: usize,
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
        Some(Self { authored: NativeMainFlowAuthored::Root(parsed), profile: profile.to_owned(), layout, categories: categories.into(), shape, checkpoint_key: None })
    }

    #[doc(hidden)]
    pub fn verify_local_graph(
        root: &SourceIdentity, entries: &[SelectedNativeGraphModule<'_>], edges: Vec<Vec<NativeMainFlowEdge>>,
        categories: &[String], shape: [u8; 32], profile: &str, layout: ScalarTargetLayout,
    ) -> Option<Self> {
        if profile.is_empty() || !matches!(layout, ScalarTargetLayout::NATIVE64 | ScalarTargetLayout::WASM32)
            || entries.first()?.source != root || entries.len() != edges.len()
        { return None; }
        let sources = VerifiedNativeGraphSources::verify(entries, categories)?;
        for (module, routes) in sources.canonical_modules().zip(&edges) {
            let mut written = wosy_syntax::namespace_nodes(&module.root);
            for route in routes {
                let authored = wosy_syntax::NamespaceCst::from_node(&written.next()?)?;
                let path: String = serde_json::from_str(authored.path.text()).ok()?;
                let written_path = wosy_project::PackageRelativePath::new(path.into()).ok()?;
                let import = wosy_project::PackageRelativePath::new(route.path.clone().into()).ok()?;
                let target = wosy_project::PackageRelativePath::new(entries.get(route.target)?.source.path.clone().into()).ok()?;
                // Custody supplies the exact resolved module index. Its source
                // path includes the package's selected source root, while the
                // namespace spells only the path relative to that root.
                if authored.package.text() != route.origin || authored.binding.text() != route.binding
                    || authored.span != route.span || written_path != import
                    || !target.as_path().ends_with(import.as_path())
                { return None; }
            }
            if written.next().is_some() { return None; }
        }
        let mut seen = vec![false; entries.len()];
        let mut pending = vec![0];
        while let Some(module) = pending.pop() {
            if std::mem::replace(&mut seen[module], true) { continue; }
            pending.extend(edges[module].iter().map(|edge| edge.target));
        }
        if seen.contains(&false) { return None; }
        Some(Self { authored: NativeMainFlowAuthored::Graph { sources, edges: edges.into_boxed_slice() },
            profile: profile.to_owned(), layout, categories: categories.into(), shape, checkpoint_key: None })
    }

    /// Attach the owner's exact verified input and evaluator identity. The
    /// key is an applicability label, not authentication for untrusted bytes.
    #[doc(hidden)]
    pub fn with_exact_checkpoint_key(mut self, key: [u8; 32]) -> Self {
        self.checkpoint_key = Some(key);
        self
    }

    /// Present only when the owning host supplies exact continuation scope.
    pub fn exact_checkpoint_key(&self) -> Option<[u8; 32]> {
        self.checkpoint_key
    }

    pub fn local_graph(&self) -> Option<(&VerifiedNativeGraphSources, &[Vec<NativeMainFlowEdge>])> {
        let NativeMainFlowAuthored::Graph { sources, edges } = &self.authored else { return None; };
        Some((sources, edges))
    }

    /// Exact configuration used to verify this authored input.
    pub fn categories(&self) -> &[String] { &self.categories }
    pub fn shape(&self) -> [u8; 32] { self.shape }
    pub fn canonical(&self) -> &CanonicalCstRoot {
        match &self.authored {
            NativeMainFlowAuthored::Root(parsed) => parsed.result().canonical_cst(),
            NativeMainFlowAuthored::Graph { sources, .. } => sources.canonical_modules().next().unwrap(),
        }
    }
    pub fn profile(&self) -> &str { &self.profile }
    pub fn layout(&self) -> ScalarTargetLayout { self.layout }
    pub fn source_text(&self) -> &str {
        match &self.authored {
            NativeMainFlowAuthored::Root(parsed) => &parsed.result().text,
            NativeMainFlowAuthored::Graph { sources, .. } => sources.entry_text(),
        }
    }

    fn owns(&self, span: &SourceSpan) -> bool {
        match &self.authored {
            NativeMainFlowAuthored::Graph { sources, .. } => sources.owns_span(span),
            NativeMainFlowAuthored::Root(_) => span.source == self.canonical().source
                && self.source_text().get(span.range.start as usize..span.range.end as usize).is_some(),
        }
    }

    /// Validate projected authored locations, without normalizing, sorting,
    /// interpreting witnesses or applying any stdout/stderr/file intent.
    pub fn admits<E>(&self, report: &NativeCheckReport<E>) -> bool {
        report.all_spans_belong_to(|span| self.owns(span))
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
    /// Validate all authored references, including nested file effects, against
    /// the selected source owner's identity, revision and UTF-8 boundaries.
    pub fn all_spans_belong_to(&self, owns: impl Fn(&SourceSpan) -> bool) -> bool {
        self.ordered().iter().all(|entry| match entry {
            NativeCheckEntry::Diagnostic(diagnostic) => diagnostic.labels.iter().all(|label| owns(&label.span)),
            NativeCheckEntry::Evidence { origin, .. } => owns(origin),
            NativeCheckEntry::Effects { origin, deferred } => owns(origin)
                && [ &deferred.stdout_span, &deferred.stderr_span, &deferred.code_span, &deferred.files_span ]
                    .into_iter().flatten().all(|span| owns(span))
                && deferred.files.iter().all(|file|
                    [ &file.path_span, &file.bytes_span ].into_iter().flatten().all(|span| owns(span))),
        })
    }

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

    /// Explicit opt-in: this evaluator consumes the verified authored graph
    /// including resolved edges and rechecks graph-owned checkpoint state.
    /// Existing single-file providers are never given a multi-file input.
    fn accepts_verified_local_graphs(&self) -> bool { false }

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

    /// Evaluate with a compiler-validated checkpoint. Confirm consumption
    /// only after applying the checkpoint to the live evaluator state.
    fn check_with_receipt(
        &self, source: &NativeMainFlowSource, previous: Option<&NativeCheckReport<Self::Evidence>>,
    ) -> Result<(NativeCheckProgress<Self::Evidence>, bool), Box<dyn std::error::Error + Send + Sync>> {
        Ok((self.check(source, previous)?, false))
    }

    /// Produce statements of fact and deferred intents only. The native
    /// evaluator must not write diagnostics, invoke tools, or apply effects.
    fn check(
        &self, source: &NativeMainFlowSource, previous: Option<&NativeCheckReport<Self::Evidence>>,
    ) -> Result<NativeCheckProgress<Self::Evidence>, Box<dyn std::error::Error + Send + Sync>>;
}
