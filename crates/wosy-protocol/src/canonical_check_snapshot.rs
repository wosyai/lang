//! Projection of the canonical Check loader's selected graph to the provider wire.
//! No source discovery or parsing occurs here. Unlike the Build store, a Check
//! graph can contain proof declarations. Only a trusted loader supplies this pair.
use crate::{NodeId, main_flow_check::{MainFlowProviderEdge,MainFlowProviderModule}};
use std::collections::HashSet;
use wosy_project::{DfsState,SourceGraph};
use wosy_syntax::{ByteSpan,SourceIdentity};

pub fn canonical_check_modules(
    graph: SourceGraph, texts: Vec<String>,
) -> Result<Vec<MainFlowProviderModule>, &'static str> {
    let count = graph.nodes.len();
    if count == 0 || count != texts.len() || graph.initialization_order.len() != count {
        return Err("canonical graph and text coverage differ");
    }
    // The current private protocol carries the canonical entry-first order implicitly.
    // Do not substitute that order if the loader actually returned a different one.
    if !graph.initialization_order.iter().map(|id| id.0).eq(0..count) {
        return Err("provider wire cannot represent the selected initialization order");
    }
    let selected_package = graph.nodes[0].source.clone();
    let mut seen = HashSet::new();
    graph.nodes.into_iter().zip(texts).enumerate().map(|(i,(node,text))| {
        if node.id.0 != i || node.dfs_state != DfsState::Complete || !seen.insert(node.source.clone()) {
            return Err("canonical graph contains duplicate, unsealed, or misplaced module");
        }
        if blake3::hash(text.as_bytes()).to_hex().as_str() != node.content_revision.0 {
            return Err("source bytes differ from canonical content revision");
        }
        let mut edges=Vec::with_capacity(node.namespace_edges.len());
        for edge in node.namespace_edges {
            let span=edge.span.range;
            if edge.span.source!=node.source || edge.target.0>=count
                || text.get(span.start as usize..span.end as usize).is_none() {
                return Err("invalid source interval or resolved target");
            }
            edges.push(MainFlowProviderEdge{origin:edge.origin,
                path:edge.path.as_path().to_str().ok_or("non-UTF8 import")?.to_owned(),
                binding:edge.binding,span:ByteSpan::new(span.start,span.end),target:edge.target.0});
        }
        let root_package=node.source.project==selected_package.project && node.source.package==selected_package.package;
        let role=if i==0 { "check-entry" } else if root_package { "check-local" } else { "check-dependency" };
        let source=SourceIdentity::new(node.source.project,node.source.package,
            node.source.path.as_path().to_str().ok_or("non-UTF8 source")?.to_owned(),node.content_revision.0);
        Ok(MainFlowProviderModule{source,text,roles:NodeId(blake3::derive_key("WOSY canonical Check module role v1",role.as_bytes())),edges})
    }).collect()
}

/// Modules were already byte-verified by `canonical_check_modules`. Retain the
/// exact identity, ordering, roles and import resolution without hashing or
/// allocating a second escaped JSON copy of every text.
pub fn verified_module_identity(modules:&[MainFlowProviderModule])->Result<[u8;32],serde_json::Error>{
    let mut hash=blake3::Hasher::new_derive_key("WOSY canonical selected Check modules v1");
    hash.update(&(modules.len() as u128).to_be_bytes());
    for module in modules{
        serde_json::to_writer(&mut hash,&(&module.source,&module.roles,&module.edges))?;
    }
    Ok(*hash.finalize().as_bytes())
}
