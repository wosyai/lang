//! Shared semantic-grammar contract for authored MainFlow queries.
use super::{CanonicalCstRoot, FreshParseResult, SourceIdentity, SourceSpan, SyntaxKind as Kind};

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

/// Named graph role alphabet shared with explicitly linked evaluators.
pub const LOCAL_MAIN_FLOW_ROLES: &str = "Wosy local MainFlow graph roles v1";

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
            Kind::BindingDecl=>"binding",Kind::TypeSpec=>"type-spec",Kind::TypeName=>"type-name",
            Kind::ReceiverList=>"receivers",Kind::Receiver=>"receiver",Kind::OutputList=>"outputs",
            Kind::QualifiedMember=>"qualified-member",Kind::FieldAccess=>"field-access",
            Kind::CallableType=>"callable-type",Kind::FunctionDecl=>"function-decl",
            Kind::Parameters=>"parameters",Kind::Block=>"block",Kind::BlockItem=>"block-item",
            Kind::CallableOutput=>"callable-output",Kind::Binary=>"binary",Kind::Operator=>"operator",
            Kind::Indentation=>"indentation",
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
            let fresh = super::parse_with_snapshot(source.clone(), entry.text.to_owned(), categories);
            let parsed = fresh.result();
            if !parsed.is_valid() || local_main_flow_role_stamp(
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

    pub fn entry_text(&self) -> &str {
        &self.modules[0].result().text
    }

    pub fn owns_span(&self, span: &SourceSpan) -> bool {
        self.modules.iter().any(|module| {
            let parsed = module.result();
            parsed.canonical_cst().source == span.source
                && parsed.text.get(span.range.start as usize..span.range.end as usize).is_some()
        })
    }
}

#[cfg(test)]
mod verified_native_graph_tests {
    use super::*;
    use crate::ByteSpan;

    fn authored(path: &str, text: &str) -> (SourceIdentity, [u8; 32]) {
        let source = SourceIdentity::new("test-project".into(), "test-package".into(),
            path.into(), blake3::hash(text.as_bytes()).to_hex().to_string());
        let fresh = crate::parse_with_snapshot(source.clone(), text.into(), &[]);
        assert!(fresh.result().is_valid(), "fixture does not belong to the existing grammar: {path}");
        let roles = local_main_flow_role_stamp(&fresh.result().canonical_cst().root, text)
            .unwrap_or_else(|| panic!("fixture is outside the original local graph role alphabet: {path}"));
        (source, roles)
    }

    #[test]
    fn native_graph_sources_bind_order_revision_roles_and_exact_spans() {
        let root = "%%start\nn = namespace local \"src/helper.w\";\n%%end";
        let helper = "%%start\n1;\n%%end";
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
