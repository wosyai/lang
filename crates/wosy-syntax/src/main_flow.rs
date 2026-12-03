//! Shared semantic-grammar contract for authored MainFlow queries.
use super::{FreshParseResult, SourceIdentity, SyntaxKind as Kind};

// Append only: existing role streams keep their published shape receipts.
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
            (true, Kind::Binary) => 21,
            (true, Kind::Unary) => 22,
            (true, Kind::Parenthesized) => 23,
            (false, Kind::Operator) => 24,
            (true, Kind::BindingDecl) => 25,
            (true, Kind::TypeSpec) => 26,
            (false, Kind::TypeName) => 27,
            (true, Kind::ReceiverList) => 28,
            (true, Kind::Receiver) => 29,
            (true, Kind::OutputList) => 30,
            (true, Kind::FunctionDecl) => 31,
            (true, Kind::CallableType) => 32,
            (true, Kind::Parameters) => 33,
            (true, Kind::Block) => 34,
            (true, Kind::FinalOutputList) => 35,
            (true, Kind::CallableOutput) => 36,
            (true, Kind::BlockItem) => 37,
            (true, Kind::Punctuation) => 38,
            (true, Kind::IfExpr) => 39,
            (true, Kind::ExternDecl) => 40,
            (true, Kind::ExternFunction) => 41,
            (true, Kind::LocalBinding) => 42,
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

/// Named graph role alphabet shared with explicitly linked evaluators.
pub const LOCAL_MAIN_FLOW_ROLES: &str = "Wosy local MainFlow graph roles v2";

/// Compare across parser builds without transferring parser-specific IDs.
pub fn local_main_flow_role_stamp(root: &super::CstNode, authored: &str) -> Option<[u8; 32]> {
    let mut roles=blake3::Hasher::new_derive_key(LOCAL_MAIN_FLOW_ROLES);
    let mut cursor=0;
    use rowan::WalkEvent::*;
    for event in root.preorder_with_tokens(){
        let (edge,element)=match event{
            Enter(e)=>(0,e),Leave(e) if e.as_node().is_some()=>(1,e),Leave(_)=>continue,
        };
        // Compare named roles across versions, never raw discriminants.
        let kind=match element.kind(){
            Kind::Root=>"root", Kind::Item=>"item", Kind::TopLevelItem=>"top",
            Kind::Call=>"call", Kind::QualifiedCall=>"qualified-call",
            Kind::Expression=>"expr", Kind::Primary=>"primary",
            Kind::StructLiteral=>"struct-literal", Kind::StructLiteralField=>"struct-field",
            Kind::ArrayLiteral=>"array", Kind::BoundaryStart=>"start",Kind::BoundaryEnd=>"end",
            Kind::TypedComment=>"typed-comment",Kind::LineEnding=>"newline",Kind::Whitespace=>"space",
            Kind::Punctuation=>"punct",Kind::Identifier=>"identifier",Kind::String=>"string",
            Kind::Integer=>"int",Kind::Boolean=>"bool",Kind::NamespaceDecl=>"namespace",
            Kind::BindingDecl=>"binding",Kind::LocalBinding=>"local-binding",Kind::TypeSpec=>"type-spec",Kind::TypeName=>"type-name",
            Kind::ReceiverList=>"receivers",Kind::Receiver=>"receiver",Kind::OutputList=>"outputs",
            Kind::QualifiedMember=>"qualified-member",Kind::FieldAccess=>"field-access",
            Kind::Binary=>"binary",Kind::Unary=>"unary",Kind::Operator=>"operator",
            Kind::Parenthesized=>"parenthesized",Kind::FunctionDecl=>"function",
            Kind::CallableType=>"callable-type",Kind::Parameters=>"parameters",
            Kind::Block=>"block",Kind::FinalOutputList=>"final-output",
            Kind::CallableOutput=>"callable-output",Kind::BlockItem=>"block-item",
            Kind::IfExpr=>"if",Kind::ExternDecl=>"extern",Kind::ExternFunction=>"extern-function",
            _=>return None,
        };
        let range=element.text_range();
        let start=u32::from(range.start());
        let end=u32::from(range.end());
        if let Some(token)=element.as_token(){
            if cursor!=start as usize || authored.get(cursor..end as usize)!=Some(token.text()){
                return None
            }
            cursor=end as usize;
        }
        roles.update(&[edge, u8::from(element.as_node().is_some()),kind.len() as u8])
            .update(kind.as_bytes()).update(&start.to_be_bytes()).update(&end.to_be_bytes());
    }
    if cursor!=authored.len(){return None}
    Some(*roles.finalize().as_bytes())
}


pub fn verify_local_main_flow_source(
    source: &SourceIdentity,text:&str,categories:&[String],expected:[u8;32],
) -> Option<FreshParseResult> {
    if blake3::hash(text.as_bytes()).to_hex().as_str()!=source.revision {return None;}
    let fresh=super::parse_with_snapshot(source.clone(),text.to_owned(),categories);
    let parsed=fresh.result();
    (parsed.is_valid() && local_main_flow_role_stamp(&parsed.canonical_root.root,&parsed.text)?==expected).then_some(fresh)
}
