//! Daemon adapter for the real compiler frontend. Client requests supply
//! lowered, validated CST structures, not AST or semantic facts.
use crate::graph::{Edge, EdgeKind, Error, KnownFile, Node, NodeKind};
use serde::{Deserialize, Serialize};
use wosy_compiler::{
    derive_scalar_declarations_from_cst, prepare_scalar_project, PreparedScalarProject,
    ScalarNamespaceBinding, ScalarPreparationInputs, ScalarProjectPreparationRejection,
    ScalarSourceDeclarations,
};
use wosy_syntax::SourceIdentity;

#[derive(Serialize, Deserialize)]
struct FileAst {
    producer: [u8; 32],
    declarations: ScalarSourceDeclarations,
}

/// A typed AST graph value recovered from the canonical source projection.
pub struct LoweredFile {
    value: Node,
    ast: ScalarSourceDeclarations,
    reused: bool,
}

impl LoweredFile {
    pub fn graph_node(&self) -> &Node { &self.value }
    pub fn reused(&self) -> bool { self.reused }
}

/// Verify custody, revision and producer before reading a saved AST.
/// The candidate is selected by the daemon from a prior authorized root.
pub fn derive_file(
    file: &KnownFile,
    source: SourceIdentity,
    producer: [u8; 32],
    previous: Option<&Node>,
) -> Result<LoweredFile, Error> {
    let dependency = Edge {
        kind: EdgeKind::DerivedFrom,
        slot: 0,
        to: file.executable_file(),
    };
    if let Some(cached) = previous.filter(|node| node.kind() == NodeKind::Ast && node.edges() == [dependency]) {
        let entry: FileAst = serde_json::from_slice(cached.data())?;
        if entry.producer == producer && entry.declarations.source() == &source {
            return Ok(LoweredFile { value: cached.clone(), ast: entry.declarations, reused: true });
        }
    }
    let executable = file.canonical_cst(source, false)?;
    let entry = FileAst {
        producer,
        declarations: derive_scalar_declarations_from_cst(&executable),
    };
    let graph = Node::new(NodeKind::Ast, serde_json::to_vec(&entry)?, vec![dependency])?;
    Ok(LoweredFile { value: graph, ast: entry.declarations, reused: false })
}

/// Calls the same compiler Prepare as Build and Check consume. No independent
/// parser, fallback analyzer, proof verification, ownership or LLVM runs here.
pub fn prepare(
    inputs: impl IntoIterator<Item = (LoweredFile, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>,
    options: ScalarPreparationInputs,
) -> Result<PreparedScalarProject, ScalarProjectPreparationRejection> {
    let declarations = inputs.into_iter().map(|(file, aliases)| (file.ast, aliases)).collect();
    prepare_scalar_project(declarations, initialization_order, options)
}
