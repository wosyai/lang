//! Shared semantic-grammar contract for authored MainFlow queries.
use super::{FreshParseResult, SourceIdentity, SyntaxKind as Kind};

pub const MAIN_FLOW_SOURCE_CONTRACT: &str = "Wosy common MainFlowOnly semantic occurrences v1";

// The tag alphabet is semantic, not SyntaxKind's discriminants or Debug
// spellings. Each receiver must explicitly bind its parser's node AND token
// roles; a raw number, unknown role, or missing occurrence cannot qualify.
/// Shape of a fresh parser result in the common authored Check subset.
pub fn main_flow_semantic_shape(fresh: &FreshParseResult) -> Option<[u8; 32]> {
    let parsed = fresh.result();
    if !parsed.is_valid() { return None; }
    let root = &parsed.canonical_cst().root;
    let authored = &parsed.text;
    let mut hash = blake3::Hasher::new_derive_key(MAIN_FLOW_SOURCE_CONTRACT);
    hash.update(blake3::hash(authored.as_bytes()).as_bytes());
    for event in root.preorder_with_tokens() {
        use rowan::WalkEvent::*;
        let (edge, occurrence) = match event {
            Enter(node) => (0, node),
            Leave(node) if node.as_node().is_some() => (1, node),
            Leave(_) => continue,
        };
        let kind = match (occurrence.as_node().is_some(), occurrence.kind()) {
            (true, Kind::Root) => 0,
            (true, Kind::Item) => 1,
            (true, Kind::TopLevelItem) => 2,
            (true, Kind::Call) => 3,
            (true, Kind::QualifiedCall) => 4,
            (true, Kind::Expression) => 5,
            (true, Kind::Primary) => 6,
            (true, Kind::StructLiteral) => 7,
            (true, Kind::StructLiteralField) => 8,
            (true, Kind::ArrayLiteral) => 9,
            (false, Kind::BoundaryStart) => 10,
            (false, Kind::BoundaryEnd) => 11,
            (false, Kind::TypedComment) => 12,
            (false, Kind::LineEnding) => 13,
            (false, Kind::Whitespace) => 14,
            (false, Kind::Punctuation) => 15,
            (false, Kind::Identifier) => 16,
            (false, Kind::String) => 17,
            (false, Kind::Integer) => 18,
            (false, Kind::Boolean) => 19,
            (false, Kind::ArrayLiteral) => 20,
            _ => return None,
        };
        let range = occurrence.text_range();
        hash.update(&[edge, kind]).update(&u32::from(range.start()).to_be_bytes())
            .update(&u32::from(range.end()).to_be_bytes());
    }
    Some(*hash.finalize().as_bytes())
}

/// Verify exact source bytes and canonical roles with the local parser, not
/// a green tree or raw syntax kind supplied by another compiler or client.
pub fn verify_main_flow_source(
    source: &SourceIdentity, text: &str, categories: &[String], expected: [u8; 32],
) -> Option<FreshParseResult> {
    if blake3::hash(text.as_bytes()).to_hex().as_str() != source.revision { return None; }
    let fresh = super::parse_with_snapshot(source.clone(), text.to_owned(), categories);
    (main_flow_semantic_shape(&fresh)? == expected).then_some(fresh)
}
