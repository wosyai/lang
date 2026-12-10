//! The daemon uses the existing WOSY namespace rules and DFS. Its source
//! provider is the accepted compiler graph, never a walk of the client disk.
use crate::{
    graph::Error,
    prepare::{ResolvedRouting, RoutingError, SelectedSource, SourceCatalog},
};
use std::{borrow::Cow, collections::BTreeMap};
use wosy_compiler::{ScalarNamespaceBinding, ScalarPreparationInputs};
use wosy_project::{
    load_reachable_source_graph_from, ByteSpan, ContentRevision, GraphDiagnostic, GraphLoadError, NamespaceEdgeInput,
    NamespacePackages, PackageRelativePath, SourceGraphReadError, SourceIdentity, SourceNodeInput, SourceSpan,
};
use wosy_protocol::{Diagnostic, DiagnosticLabel, Identity, Severity};
use wosy_syntax::{SourceIdentity as CompilerSource, SourceSpan as CompilerSpan};

pub struct ProjectRoute<'a> {
    pub packages: NamespacePackages<'a>,
    pub entry: SourceIdentity,
    /// The authenticated package resolver supplies exact graph source
    /// addresses keyed by the canonical project and package names.
    pub package_sources: &'a BTreeMap<(String, String), Identity>,
    pub target: ScalarPreparationInputs,
}

pub fn resolve(
    accepted: &mut SourceCatalog<'_, '_>, plan: ProjectRoute<'_>,
) -> Result<ResolvedRouting, RoutingError> {
    let mut identities = BTreeMap::<SourceIdentity, CompilerSource>::new();
    let graph = load_reachable_source_graph_from(
        &plan.packages, plan.entry, |project, package, path| {
            let address = (project.to_owned(), package.to_owned());
            let Some(&package_source) = plan.package_sources.get(&address) else { return Ok(None); };
            let selected = SelectedSource {
                package: package_source, path: portable(path)?, project_name: project.to_owned(),
                package_name: package.to_owned(), bindings: Vec::new(),
            };
            let Some(ast) = accepted.declarations(&selected)? else { return Ok(None); };
            let source = SourceIdentity::new(project.to_owned(), package.to_owned(), path.clone());
            let current = ast.source().clone();
            let namespace_edges = ast.namespaces().iter().map(|namespace| {
                // This is the same literal/path contract used by the
                // standalone CLI; the canonical DFS resolves aliases once.
                let raw = serde_json::from_str::<String>(&namespace.path)
                    .map_err(|_| Error::Invalid("namespace has an invalid source path literal"))?;
                let path = PackageRelativePath::source_file(raw.into())
                    .map_err(|_| Error::Invalid("namespace path is not a package-relative source file"))?;
                Ok(NamespaceEdgeInput {
                    origin: namespace.package.clone(), path, binding: namespace.binding.clone(),
                    span: SourceSpan {
                        source: source.clone(), range: ByteSpan::new(namespace.span.start, namespace.span.end),
                    },
                })
            }).collect::<Result<Vec<_>, Error>>()?;
            let revision = ContentRevision(current.revision.clone());
            identities.insert(source.clone(), current);
            Ok::<_, Error>(Some(Cow::Owned(SourceNodeInput {
                source, content_revision: revision, namespace_edges,
            })))
        },
    );
    let graph = match graph {
        Ok(graph) => graph,
        Err(SourceGraphReadError::Provider(error)) => return Err(error.into()),
        Err(SourceGraphReadError::Graph(error)) => return Err(RoutingError::Rejected(diagnostics(error, &identities))),
    };
    let identity_at = |ordinal: usize| -> Result<CompilerSource, Error> {
        let source = &graph.nodes.get(ordinal).ok_or(Error::Invalid("namespace edge has invalid target"))?.source;
        identities.get(source).cloned().ok_or(Error::Invalid("namespace graph lost an accepted file revision"))
    };
    let initialization_order = graph.initialization_order.iter().map(|id| identity_at(id.0))
        .collect::<Result<_, _>>()?;
    let mut selected_files = Vec::new();
    for node in &graph.nodes {
        let source = &node.source;
        let address = (source.project.clone(), source.package.clone());
        let package = *plan.package_sources.get(&address)
            .ok_or(Error::Invalid("resolved namespace package is not selected in this workspace"))?;
        let bindings = node.namespace_edges.iter().map(|edge| {
            Ok(ScalarNamespaceBinding {
                binding: edge.binding.clone(), target: identity_at(edge.target.0)?,
                span: wosy_syntax::ByteSpan::new(edge.span.range.start, edge.span.range.end),
            })
        }).collect::<Result<_, Error>>()?;
        selected_files.push(SelectedSource {
            package, path: portable(&source.path)?, project_name: address.0, package_name: address.1, bindings,
        });
    }
    Ok(ResolvedRouting { selected_files, initialization_order, target: plan.target })
}

fn portable(path: &PackageRelativePath) -> Result<String, Error> {
    path.as_path().to_str().map(|text| text.replace('\\', "/"))
        .ok_or(Error::Invalid("selected namespace path is not UTF-8"))
}

fn diagnostics(error: GraphLoadError, revisions: &BTreeMap<SourceIdentity, CompilerSource>) -> Vec<Diagnostic> {
    fn label(
        span: &SourceSpan, revisions: &BTreeMap<SourceIdentity, CompilerSource>, primary: bool, message: &str,
    ) -> Option<DiagnosticLabel> {
        let source = revisions.get(&span.source)?.clone();
        Some(DiagnosticLabel {
            primary, canonical_base_span: CompilerSpan {
                source, range: wosy_syntax::ByteSpan::new(span.range.start, span.range.end),
            }, message: message.to_owned(),
        })
    }
    error.diagnostics.into_iter().map(|diagnostic| match diagnostic {
        GraphDiagnostic::MissingModule(row) => Diagnostic {
            code: row.code, severity: Severity::Error,
            message: format!("missing module {}::{}", row.requested_package, row.requested_path.as_path().display()),
            labels: label(&row.edge, revisions, true, "module requested here").into_iter().collect(), notes: vec![],
        },
        GraphDiagnostic::Cycle(row) => Diagnostic {
            code: row.code, severity: Severity::Error, message: "import cycle".into(),
            labels: label(&row.edge, revisions, true, "edge closes the cycle").into_iter()
                .chain(row.cycle.iter().filter_map(|span| label(span, revisions, false, "participates in the cycle")))
                .collect(),
            notes: vec![],
        },
    }).collect()
}
