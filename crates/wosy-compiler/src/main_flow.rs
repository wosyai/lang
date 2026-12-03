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
    graph: Vec<(FreshParseResult,Vec<super::ScalarNamespaceBinding>)>,
    entry_bindings: Vec<super::ScalarNamespaceBinding>,
    initialization_order: Vec<SourceIdentity>,
    dependency_roots: Option<Vec<usize>>,
    primary_roots: Option<Vec<usize>>,
    dependency_entries: Vec<usize>,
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
        Some(Self { parsed, graph:vec![],entry_bindings:vec![],initialization_order:vec![owner.clone()],dependency_roots:None,primary_roots:None,dependency_entries:vec![], profile: profile.to_owned(), layout, categories: categories.into(), shape })
    }

    /// Receive only authenticated authored graph primitives; reconstruct all
    /// syntax, verify edges against authored declarations, and use the same
    /// namespace input to ordinary scalar project preparation as Build.
    pub fn verify_graph(
        authored:Vec<NativeMainFlowModule<'_>>, categories:&[String], shape:[u8;32],
        profile:&str,layout:ScalarTargetLayout,
    )->Option<Self> {
        Self::verify_graph_with_dependencies(authored, categories, shape, profile, layout, None, None, &[])
    }

    pub fn verify_graph_with_dependencies(
        authored:Vec<NativeMainFlowModule<'_>>, categories:&[String], shape:[u8;32],
        profile:&str,layout:ScalarTargetLayout,primary_roots:Option<&[usize]>,dependency_roots:Option<&[usize]>,dependency_entries:&[usize],
    )->Option<Self> {
        if authored.is_empty() || profile.is_empty() || !matches!(layout,ScalarTargetLayout::NATIVE64|ScalarTargetLayout::WASM32) {return None;}
        let mut observed=std::collections::HashSet::new();
        let mut namespaces_by_package=std::collections::HashMap::new();
        let mut modules=Vec::with_capacity(authored.len());
        for module in &authored {
            let authority=(module.source.project.as_str(),module.namespace_root);
            if namespaces_by_package.insert(module.source.package.as_str(),authority)
                .is_some_and(|previous|previous!=authority) {return None;}
            if !observed.insert((module.source.package.as_str(),module.source.path.as_str())) {return None;}
            let parsed=wosy_syntax::verify_local_main_flow_source(module.source,module.text,categories,module.roles)?;
            let declarations=super::derive_scalar_declarations_from_cst(&parsed.result().canonical_root);
            let namespaces:Vec<_>=declarations.namespaces().collect();
            if namespaces.len()!=module.edges.len(){return None;}
            let mut bindings=Vec::new();
            for (namespace,edge) in namespaces.into_iter().zip(&module.edges) {
                let selected=authored.get(edge.target)?;
                let target=selected.source;
                if namespace.binding!=edge.binding || namespace.package!=target.package
                    || serde_json::from_str::<String>(&namespace.path).ok()?.as_str()!=edge.authored_path
                    || namespace.span!=edge.span {return None;}
                // The daemon supplied the already resolved namespace root
                // from its authenticated envelope. Rebind it to the
                // authored occurrence, not to a coincident package name.
                let requested=std::path::Path::new(&edge.authored_path);
                if requested.as_os_str().is_empty() || requested.is_absolute() ||
                    requested.components().any(|part| matches!(part,std::path::Component::ParentDir|std::path::Component::Prefix(_)))
                {return None;}
                let resolved=selected.namespace_root.map_or_else(||requested.to_owned(),|root|root.join(requested));
                if resolved!=std::path::Path::new(&target.path) {return None;}
                bindings.push(super::ScalarNamespaceBinding{binding:edge.binding.clone(),target:target.clone(),span:edge.span});
            }
            modules.push((parsed,bindings));
        }
        let mut seen_roots=std::collections::BTreeSet::from([0]);
        for root in primary_roots.into_iter().flatten() {
            if !seen_roots.insert(*root) || authored.get(*root)?.source.package!=authored[0].source.package {return None;}
        }
        for root in dependency_roots.into_iter().flatten() {
            if !seen_roots.insert(*root) || authored.get(*root)?.source.package==authored[0].source.package {return None;}
        }
        let mut entries_by_package=std::collections::BTreeSet::new();
        for &entry in dependency_entries {
            if !dependency_roots.is_some_and(|roots|roots.contains(&entry)) ||
                !entries_by_package.insert(&authored.get(entry)?.source.package) {return None;}
        }
        let mut initialization_order=Vec::new();
        let mut states=vec![0u8;authored.len()];
        let mut agenda=primary_roots.into_iter().flatten().chain(dependency_roots.into_iter().flatten()).rev().map(|index|(*index,false)).collect::<Vec<_>>();
        agenda.push((0,false));
        while let Some((index,complete))=agenda.pop() {
            if complete {
                states[index]=2;
                initialization_order.push(authored[index].source.clone());
                continue;
            }
            match states[index] {2=>continue,1=>return None,_=>{}}
            states[index]=1;
            agenda.push((index,true));
            agenda.extend(authored[index].edges.iter().rev().map(|edge|(edge.target,false)));
        }
        if states.iter().any(|state|*state!=2){return None;}
        let mut modules=modules.into_iter();
        let (parsed,entry_bindings)=modules.next()?;
        Some(Self{parsed,entry_bindings,initialization_order,dependency_roots:dependency_roots.map(<[usize]>::to_vec),primary_roots:primary_roots.map(<[usize]>::to_vec),dependency_entries:dependency_entries.to_vec(),graph:modules.collect(),layout,profile:profile.into(),categories:categories.into(),shape})
    }

    /// Exact configuration used to verify this authored input.
    pub fn categories(&self) -> &[String] { &self.categories }
    pub fn shape(&self) -> [u8; 32] { self.shape }
    pub fn canonical(&self) -> &CanonicalCstRoot { self.parsed.result().canonical_cst() }
    pub fn profile(&self) -> &str { &self.profile }
    pub fn layout(&self) -> ScalarTargetLayout { self.layout }
    pub fn source_text(&self) -> &str { &self.parsed.result().text }

    fn owns(&self, span: &SourceSpan) -> bool {
        std::iter::once(&self.parsed).chain(self.graph.iter().map(|(parsed,_)|parsed))
            .any(|parsed| parsed.result().source==span.source &&
                parsed.result().text.get(span.range.start as usize..span.range.end as usize).is_some())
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

pub struct NativeMainFlowModule<'a>{
    pub source:&'a SourceIdentity,
    pub text:&'a str,
    pub roles:[u8;32],
    pub namespace_root:Option<&'a std::path::Path>,
    pub edges:Vec<NativeMainFlowEdge>,
}

pub struct NativeMainFlowEdge {
    pub target:usize,
    pub binding:String,
    pub authored_path:String,
    pub span:wosy_syntax::ByteSpan,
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
    fn accepts_graph(&self)->bool {false}
    fn accepts_locked_git_graph(&self)->bool {false}
    fn accepts_dependency_roots(&self)->bool {false}
    fn accepts_primary_roots(&self)->bool {false}

    /// Produce statements of fact and deferred intents only. The native
    /// evaluator must not write diagnostics, invoke tools, or apply effects.
    fn check(
        &self, source: &NativeMainFlowSource, previous: Option<&NativeCheckReport<Self::Evidence>>,
    ) -> Result<NativeCheckProgress<Self::Evidence>, Box<dyn std::error::Error + Send + Sync>>;
}

mod straight_line;
pub use straight_line::StraightLineCheck;

pub(crate) use straight_line::check_builtin;

pub(crate) use straight_line::type_check_output;
