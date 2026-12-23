use pest::iterators::Pair;
use pest::Parser;
use rowan::{GreenNodeBuilder, Language, SyntaxNode, SyntaxToken};
use serde::ser::{SerializeSeq, SerializeStruct};
use serde::{Deserialize, Serialize, Serializer};

#[derive(pest_derive::Parser)]
#[grammar = "grammar.pest"]
struct WosyParser;

/// Bytes and contract whose change invalidates a retained syntax receipt.
pub const BASE_GRAMMAR: &[u8] = include_bytes!("grammar.pest");
pub const CANONICAL_CST_CONTRACT: u32 = 2;


#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[repr(u16)]
pub enum SyntaxKind {
    Root,
    Error,
    Whitespace,
    LineEnding,
    Indentation,
    TypedComment,
    BoundaryStart,
    BoundaryEnd,
    ExternDecl,
    ExternFunction,
    FunctionDecl,
    BindingDecl,
    Item,
    CallableType,
    RawPointerType,
    Unsafe,
    TypeSpec,
    TypeName,
    Identifier,
    Parameters,
    Block,
    BlockItem,
    FinalOutputList,
    Expression,
    Call,
    IfExpr,
    Parenthesized,
    Boolean,
    Binary,
    Operator,
    Integer,
    Float,
    Char,
    String,
    Punctuation,
    NamespaceDecl,
    QualifiedCall,
    QualifiedMember,
    AssignmentTarget,
    LocalBinding,
    Assignment = 41,
    TopLevelItem,
    StructDecl,
    StructField,
    CallableOutput,
    ReceiverList,
    Receiver,
    OutputList,
    AssignmentTargets,
    StructLiteral,
    StructLiteralField,
    FieldAccess,
    DereferencedField,
    Dereference,
    RawAddress,
    GenericTypeArguments,
    GenericTypeArgument,
    QualifiedType,
    UnitIfExpr,
    Unary,
    GenericDecl,
    GenericFunctionDecl,
    OverloadDecl,
    OverloadArm,
    FixedArraySuffix,
    ArrayLiteral,
    FixedArrayLength,
    CheckedPointerType,
    ParenthesizedType,
    CheckedAddress,
    IndexedPlace,
    IndexSuffix,
    PlaceTarget,
    Primary,
    EnumDecl,
    EnumVariant,
    ErasedArraySuffix,
    AllocationBinding,
    ParenthesizedDereferencePlace,
    CopyModifier,
    IndexFieldSuffix,
    DirectFieldChainTail,
    ValueField,
    InvalidTemporaryPlace,
    EnumPayload,
    MatchExpr,
    MatchArm,
    EnumConstructor,
    CompoundAssignmentOperator,
    CallableTypeSuffix,
    CallableLiteral,
    IgnoredCallableParameter,
    GeneratedArrayLiteral,
    IndexedCall,
    BitFieldDecl,
    BitFieldMember,
    BitFieldPadding,
    BitFieldWidth,
    AllocatorQualifier,
    FallibleAllocationOperator,
    ComptimeExpr,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WosyLanguage;

impl Language for WosyLanguage {
    type Kind = SyntaxKind;

    fn kind_from_raw(raw: rowan::SyntaxKind) -> SyntaxKind {
        match raw.0 {
            0 => SyntaxKind::Root,
            1 => SyntaxKind::Error,
            2 => SyntaxKind::Whitespace,
            3 => SyntaxKind::LineEnding,
            4 => SyntaxKind::Indentation,
            5 => SyntaxKind::TypedComment,
            6 => SyntaxKind::BoundaryStart,
            7 => SyntaxKind::BoundaryEnd,
            8 => SyntaxKind::ExternDecl,
            9 => SyntaxKind::ExternFunction,
            10 => SyntaxKind::FunctionDecl,
            11 => SyntaxKind::BindingDecl,
            12 => SyntaxKind::Item,
            13 => SyntaxKind::CallableType,
            14 => SyntaxKind::RawPointerType,
            15 => SyntaxKind::Unsafe,
            16 => SyntaxKind::TypeSpec,
            17 => SyntaxKind::TypeName,
            18 => SyntaxKind::Identifier,
            19 => SyntaxKind::Parameters,
            20 => SyntaxKind::Block,
            21 => SyntaxKind::BlockItem,
            22 => SyntaxKind::FinalOutputList,
            23 => SyntaxKind::Expression,
            24 => SyntaxKind::Call,
            25 => SyntaxKind::IfExpr,
            26 => SyntaxKind::Parenthesized,
            27 => SyntaxKind::Boolean,
            28 => SyntaxKind::Binary,
            29 => SyntaxKind::Operator,
            30 => SyntaxKind::Integer,
            31 => SyntaxKind::Float,
            32 => SyntaxKind::Char,
            33 => SyntaxKind::String,
            34 => SyntaxKind::Punctuation,
            35 => SyntaxKind::NamespaceDecl,
            36 => SyntaxKind::QualifiedCall,
            37 => SyntaxKind::QualifiedMember,
            38 => SyntaxKind::AssignmentTarget,
            39 => SyntaxKind::LocalBinding,
            41 => SyntaxKind::Assignment,
            42 => SyntaxKind::TopLevelItem,
            43 => SyntaxKind::StructDecl,
            44 => SyntaxKind::StructField,
            45 => SyntaxKind::CallableOutput,
            46 => SyntaxKind::ReceiverList,
            47 => SyntaxKind::Receiver,
            48 => SyntaxKind::OutputList,
            49 => SyntaxKind::AssignmentTargets,
            50 => SyntaxKind::StructLiteral,
            51 => SyntaxKind::StructLiteralField,
            52 => SyntaxKind::FieldAccess,
            53 => SyntaxKind::DereferencedField,
            54 => SyntaxKind::Dereference,
            55 => SyntaxKind::RawAddress,
            56 => SyntaxKind::GenericTypeArguments,
            57 => SyntaxKind::GenericTypeArgument,
            58 => SyntaxKind::QualifiedType,
            59 => SyntaxKind::UnitIfExpr,
            60 => SyntaxKind::Unary,
            61 => SyntaxKind::GenericDecl,
            62 => SyntaxKind::GenericFunctionDecl,
            63 => SyntaxKind::OverloadDecl,
            64 => SyntaxKind::OverloadArm,
            65 => SyntaxKind::FixedArraySuffix,
            66 => SyntaxKind::ArrayLiteral,
            67 => SyntaxKind::FixedArrayLength,
            68 => SyntaxKind::CheckedPointerType,
            69 => SyntaxKind::ParenthesizedType,
            70 => SyntaxKind::CheckedAddress,
            71 => SyntaxKind::IndexedPlace,
            72 => SyntaxKind::IndexSuffix,
            73 => SyntaxKind::PlaceTarget,
            74 => SyntaxKind::Primary,
            75 => SyntaxKind::EnumDecl,
            76 => SyntaxKind::EnumVariant,
            77 => SyntaxKind::ErasedArraySuffix,
            78 => SyntaxKind::AllocationBinding,
            79 => SyntaxKind::ParenthesizedDereferencePlace,
            80 => SyntaxKind::CopyModifier,
            81 => SyntaxKind::IndexFieldSuffix,
            82 => SyntaxKind::DirectFieldChainTail,
            83 => SyntaxKind::ValueField,
            84 => SyntaxKind::InvalidTemporaryPlace,
            85 => SyntaxKind::EnumPayload,
            86 => SyntaxKind::MatchExpr,
            87 => SyntaxKind::MatchArm,
            88 => SyntaxKind::EnumConstructor,
            89 => SyntaxKind::CompoundAssignmentOperator,
            90 => SyntaxKind::CallableTypeSuffix,
            91 => SyntaxKind::CallableLiteral,
            92 => SyntaxKind::IgnoredCallableParameter,
            93 => SyntaxKind::GeneratedArrayLiteral,
            94 => SyntaxKind::IndexedCall,
            95 => SyntaxKind::BitFieldDecl,
            96 => SyntaxKind::BitFieldMember,
            97 => SyntaxKind::BitFieldPadding,
            98 => SyntaxKind::BitFieldWidth,
            99 => SyntaxKind::AllocatorQualifier,
            100 => SyntaxKind::FallibleAllocationOperator,
            101 => SyntaxKind::ComptimeExpr,
            _ => panic!("invalid syntax kind: {}", raw.0),
        }
    }

    fn kind_to_raw(kind: SyntaxKind) -> rowan::SyntaxKind {
        rowan::SyntaxKind(kind as u16)
    }
}

pub type CstNode = SyntaxNode<WosyLanguage>;
pub type CstToken = SyntaxToken<WosyLanguage>;

/// CST-only namespace header. The client uses it to supply reachable
/// source files; the compiler uses the same selector when deriving its AST.
#[derive(Clone, Debug)]
pub struct NamespaceHead {
    pub binding: CstToken,
    pub package: CstToken,
    pub path: CstToken,
    pub span: ByteSpan,
}

pub fn namespace_head(node: &CstNode) -> Option<NamespaceHead> {
    if node.kind() != SyntaxKind::NamespaceDecl { return None; }
    let mut tokens = node.children_with_tokens().filter_map(|part| part.into_token());
    let binding = tokens.find(|token| token.kind() == SyntaxKind::Identifier)?;
    let package = tokens.find(|token| token.kind() == SyntaxKind::Identifier)?;
    let path = tokens.find(|token| token.kind() == SyntaxKind::String)?;
    Some(NamespaceHead { binding, package, path, span: byte_span(node) })
}

/// One authored compile-time fragment in the canonical CST. The
/// fragment's semantic identity and specialization are assigned by Prepare.
#[derive(Clone, Debug)]
pub struct ComptimeFragmentSyntax {
    pub identifier: CstToken,
    pub body: CstNode,
    pub span: ByteSpan,
}

pub fn comptime_fragment_syntax(node: &CstNode) -> Option<ComptimeFragmentSyntax> {
    if node.kind() != SyntaxKind::ComptimeExpr { return None; }
    let identifier = node.children_with_tokens().find_map(|part| {
        let token = part.into_token()?;
        (token.kind() == SyntaxKind::Identifier).then_some(token)
    })?;
    let body = node.children().find(|child| child.kind() == SyntaxKind::Block)?;
    Some(ComptimeFragmentSyntax { identifier, body, span: byte_span(node) })
}

#[derive(Clone, Debug)]
pub struct CanonicalCstRoot {
    pub source: SourceIdentity,
    pub root: CstNode,
}

/// Immutable tree payload without a thread-confined Rowan red cursor.
#[derive(Clone)]
pub struct FrozenCanonicalCst {
    source: SourceIdentity,
    green: rowan::GreenNode,
}

impl FrozenCanonicalCst {
    pub fn restore(&self) -> CanonicalCstRoot {
        CanonicalCstRoot::new(self.source.clone(), CstNode::new_root(self.green.clone()))
    }
}

impl CanonicalCstRoot {
    pub fn new(source: SourceIdentity, root: CstNode) -> Self {
        Self { source, root }
    }

    pub fn freeze(&self) -> FrozenCanonicalCst {
        FrozenCanonicalCst { source: self.source.clone(), green: self.root.green().into_owned() }
    }

    pub fn namespace_heads(&self) -> impl Iterator<Item = NamespaceHead> + '_ {
        self.root.children().flat_map(|node| {
            let top = (node.kind() != SyntaxKind::Item).then(|| node.clone());
            let wrapped = (node.kind() == SyntaxKind::Item).then(|| node.children());
            top.into_iter().chain(wrapped.into_iter().flatten())
        }).filter_map(|node| namespace_head(&node))
    }

    /// Locate a selector only when the compiler's exact span and CST kind
    /// name one location. Repeated byte ranges cannot prove an occurrence.
    pub fn unique_executable_selector(&self, requested: ByteSpan, kind: SyntaxKind) -> Option<Vec<u32>> {
        use rowan::NodeOrToken;
        let mut stack = vec![(NodeOrToken::Node(self.root.clone()), 0, None)];
        let mut path = Vec::new();
        let mut selected = None;
        while let Some((item, depth, slot)) = stack.pop() {
            let range = item.text_range();
            let span = ByteSpan::new(u32::from(range.start()), u32::from(range.end()));
            if span.start > requested.start || span.end < requested.end { continue; }
            // DFS finishes each subtree before its siblings. Only a matching
            // occurrence needs an owned selector; siblings share the prefix.
            path.truncate(depth);
            if let Some(slot) = slot { path.push(slot); }
            if span == requested && item.kind() == kind {
                if selected.is_some() { return None; }
                selected = Some(path.clone());
            }
            if let NodeOrToken::Node(parent) = item {
                for (offset, child) in parent.children_with_tokens()
                    .filter(|child| child.kind() != SyntaxKind::TypedComment).enumerate()
                {
                    stack.push((child, path.len(), Some(u32::try_from(offset).ok()?)));
                }
            }
        }
        selected
    }

    /// Translate an executable CST child selector to the tree with its
    /// actual comment tokens. A selector captures structure, not a guessed
    /// byte-offset match across revisions.
    pub fn locate_executable_selector(&self, path: &[u32]) -> Option<(Vec<u32>, SyntaxKind, ByteSpan)> {
        use rowan::NodeOrToken;
        let mut location = Vec::with_capacity(path.len());
        let mut selected = NodeOrToken::Node(self.root.clone());
        for &part in path {
            let NodeOrToken::Node(node) = selected else { return None; };
            let (index, element) = node.children_with_tokens().enumerate()
                .filter(|(_, child)| child.kind() != SyntaxKind::TypedComment)
                .nth(usize::try_from(part).ok()?)?;
            location.push(u32::try_from(index).ok()?);
            selected = element;
        }
        let range = selected.text_range();
        Some((location, selected.kind(), ByteSpan::new(u32::from(range.start()), u32::from(range.end()))))
    }

    /// Walk stored source bytes without allocating their concatenation.
    pub fn visit_source_tokens(&self, mut visit: impl FnMut(&str)) {
        for token in self.root.descendants_with_tokens().filter_map(rowan::NodeOrToken::into_token) {
            visit(token.text());
        }
    }

    /// Decode the already isolated annotation tokens with the same comment
    /// grammar, without running the base parser over the executable tree.
    pub fn typed_annotations(&self, configured: &[String]) -> Result<Vec<TypedComment>, SyntaxError> {
        let mut comments = Vec::new();
        for token in self.root.descendants_with_tokens().filter_map(rowan::NodeOrToken::into_token)
            .filter(|token| token.kind() == SyntaxKind::TypedComment)
        {
            let mut errors = Vec::new();
            let mut parsed = scan_comments(token.text(), configured, &mut errors);
            let start = u32::from(token.text_range().start());
            let end = u32::from(token.text_range().end());
            if parsed.len() != 1 || !errors.is_empty()
                || parsed[0].span != ByteSpan::new(0, end - start)
            {
                return Err(SyntaxError { span: ByteSpan::new(start, end),
                    message: "invalid or unconfigured typed comment".to_owned() });
            }
            let mut comment = parsed.remove(0);
            comment.span = ByteSpan::new(start, end);
            comments.push(comment);
        }
        Ok(comments)
    }

    pub fn snapshot(&self) -> CanonicalCstSnapshot {
        CanonicalCstSnapshot {
            source: self.source.clone(),
            root: snapshot_node(&self.root),
        }
    }

    pub fn snapshot_json_serializable(&self) -> impl Serialize + '_ {
        SerializableCstSnapshot(self)
    }

    pub fn from_snapshot(snapshot: CanonicalCstSnapshot) -> Self {
        let mut builder = GreenNodeBuilder::new();
        build_snapshot_node(&mut builder, &snapshot.root);
        Self::new(snapshot.source, CstNode::new_root(builder.finish()))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CanonicalCstSnapshot {
    pub source: SourceIdentity,
    pub root: CanonicalCstSnapshotNode,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CanonicalCstSnapshotNode {
    pub kind: SyntaxKind,
    pub text: String,
    pub children: Vec<CanonicalCstSnapshotElement>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum CanonicalCstSnapshotElement {
    Node(CanonicalCstSnapshotNode),
    Token { kind: SyntaxKind, text: String },
}

struct SerializableCstSnapshot<'a>(&'a CanonicalCstRoot);

impl Serialize for SerializableCstSnapshot<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let text = self.0.root.text().to_string();
        serialize_cst_snapshot(self.0, &text, serializer)
    }
}

fn serialize_cst_snapshot<S: Serializer>(
    tree: &CanonicalCstRoot,
    text: &str,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let root = SerializableCstNode {
        node: &tree.root,
        text,
        offset: tree.root.text_range().start().into(),
    };
    let mut snapshot = serializer.serialize_struct("CanonicalCstSnapshot", 2)?;
    snapshot.serialize_field("source", &tree.source)?;
    snapshot.serialize_field("root", &root)?;
    snapshot.end()
}

struct SerializableParsedCstSnapshot<'a>(&'a FreshParseResult);

impl Serialize for SerializableParsedCstSnapshot<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let result = self.0.result();
        serialize_cst_snapshot(result.canonical_cst(), &result.text, serializer)
    }
}

struct SerializableCstNode<'a> {
    node: &'a CstNode,
    text: &'a str,
    offset: usize,
}

impl Serialize for SerializableCstNode<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let range = self.node.text_range();
        let start = usize::from(range.start()) - self.offset;
        let end = usize::from(range.end()) - self.offset;
        let mut node = serializer.serialize_struct("CanonicalCstSnapshotNode", 3)?;
        node.serialize_field("kind", &self.node.kind())?;
        node.serialize_field("text", &self.text[start..end])?;
        node.serialize_field("children", &SerializableCstChildren(self))?;
        node.end()
    }
}

struct SerializableCstChildren<'a>(&'a SerializableCstNode<'a>);

impl Serialize for SerializableCstChildren<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        #[serde(rename = "CanonicalCstSnapshotElement")]
        enum Element<'a> {
            Node(SerializableCstNode<'a>),
            Token { kind: SyntaxKind, text: &'a str },
        }

        let parent = self.0;
        let mut children = serializer.serialize_seq(None)?;
        for element in parent.node.children_with_tokens() {
            match element {
                rowan::NodeOrToken::Node(child) => {
                    children.serialize_element(&Element::Node(SerializableCstNode {
                        node: &child,
                        text: parent.text,
                        offset: parent.offset,
                    }))?;
                }
                rowan::NodeOrToken::Token(token) => {
                    children.serialize_element(&Element::Token {
                        kind: token.kind(),
                        text: token.text(),
                    })?;
                }
            }
        }
        children.end()
    }
}

fn snapshot_node(node: &CstNode) -> CanonicalCstSnapshotNode {
    // Owned snapshots carry text on every node. Reconstruct the selected
    // root once; copying a child's required text need not walk its tokens.
    let text = node.text().to_string();
    let children = snapshot_children(node, &text, node.text_range().start().into());
    CanonicalCstSnapshotNode { kind: node.kind(), text, children }
}

fn snapshot_children(node: &CstNode, text: &str, origin: usize) -> Vec<CanonicalCstSnapshotElement> {
    node.children_with_tokens()
        .map(|element| match element {
            rowan::NodeOrToken::Node(child) => {
                let range = child.text_range();
                let start = usize::from(range.start()) - origin;
                let end = usize::from(range.end()) - origin;
                CanonicalCstSnapshotElement::Node(CanonicalCstSnapshotNode {
                    kind: child.kind(), text: text[start..end].to_owned(),
                    children: snapshot_children(&child, text, origin),
                })
            }
            rowan::NodeOrToken::Token(token) => CanonicalCstSnapshotElement::Token {
                kind: token.kind(),
                text: token.text().to_owned(),
            },
        })
        .collect()
}

fn build_snapshot_node(builder: &mut GreenNodeBuilder<'_>, node: &CanonicalCstSnapshotNode) {
    builder.start_node(WosyLanguage::kind_to_raw(node.kind));
    for child in &node.children {
        match child {
            CanonicalCstSnapshotElement::Node(child) => build_snapshot_node(builder, child),
            CanonicalCstSnapshotElement::Token { kind, text } => {
                builder.token(WosyLanguage::kind_to_raw(*kind), text);
            }
        }
    }
    builder.finish_node();
}

/// Visit exact canonical CST shape, including token kinds, in source order.
pub enum Structure<'a> { Enter(SyntaxKind), Token(SyntaxKind, &'a str), Leave }

pub fn visit_structure(node: &CstNode, mut visit: impl FnMut(Structure<'_>)) {
    use rowan::{NodeOrToken, WalkEvent};
    for event in node.preorder_with_tokens() {
        match event {
            WalkEvent::Enter(NodeOrToken::Node(node)) => visit(Structure::Enter(node.kind())),
            WalkEvent::Enter(NodeOrToken::Token(token)) => visit(Structure::Token(token.kind(), token.text())),
            WalkEvent::Leave(NodeOrToken::Node(_)) => visit(Structure::Leave),
            WalkEvent::Leave(NodeOrToken::Token(_)) => {}
        }
    }
}

pub fn byte_span(node: &CstNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(u32::from(range.start()), u32::from(range.end()))
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct SourceIdentity {
    pub project: String,
    pub package: String,
    pub path: String,
    pub revision: String,
}

impl SourceIdentity {
    pub fn new(project: String, package: String, path: String, revision: String) -> Self {
        Self {
            project,
            package,
            path,
            revision,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct ByteSpan {
    pub start: u32,
    pub end: u32,
}

impl ByteSpan {
    pub fn new(start: u32, end: u32) -> Self {
        Self { start, end }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct SourceSpan {
    pub source: SourceIdentity,
    pub range: ByteSpan,
}

impl SourceSpan {
    pub fn new(source: SourceIdentity, range: ByteSpan) -> Self {
        Self { source, range }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct TypedComment {
    pub span: ByteSpan,
    pub category: String,
    pub raw_payload: String,
    pub valid: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SyntaxError {
    pub span: ByteSpan,
    pub message: String,
}

pub struct ParseResult {
    pub source: SourceIdentity,
    pub text: String,
    pub root: CstNode,
    pub canonical_root: CanonicalCstRoot,
    pub comments: Vec<TypedComment>,
    pub errors: Vec<SyntaxError>,
}

impl ParseResult {
    pub fn is_valid(&self) -> bool {
        self.errors.is_empty()
    }
    pub fn reconstruct(&self) -> String {
        self.root.text().to_string()
    }
    pub fn range(&self) -> ByteSpan {
        ByteSpan::new(0, self.text.len() as u32)
    }

    pub fn canonical_cst(&self) -> &CanonicalCstRoot {
        &self.canonical_root
    }
}

pub struct FreshParseResult(ParseResult);

impl FreshParseResult {
    pub fn result(&self) -> &ParseResult {
        &self.0
    }

    pub fn into_result(self) -> ParseResult {
        self.0
    }

    pub fn snapshot_json_serializable(&self) -> impl Serialize + '_ {
        SerializableParsedCstSnapshot(self)
    }
}

pub fn parse_with_snapshot(
    source: SourceIdentity,
    text: String,
    configured_comments: &[String],
) -> FreshParseResult {
    FreshParseResult(parse(source, text, configured_comments))
}

pub fn parse(source: SourceIdentity, text: String, configured_comments: &[String]) -> ParseResult {
    let mut errors = Vec::new();
    let comments = scan_comments(&text, configured_comments, &mut errors);
    let mut builder = GreenNodeBuilder::new();
    builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::Root));
    let parsed = WosyParser::parse(Rule::source, &text);
    if let Ok(mut pairs) = parsed {
        let pair = pairs.next().expect("source pair");
        build_pair(&mut builder, pair, &text, &comments, &mut errors);
    } else {
        builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::Error));
        add_gap(&mut builder, &text, 0, &comments);
        builder.finish_node();
        errors.push(SyntaxError {
            span: ByteSpan::new(0, text.len() as u32),
            message: "source does not match the base grammar".to_owned(),
        });
    }
    builder.finish_node();
    let root = CstNode::new_root(builder.finish());
    let canonical_root = CanonicalCstRoot::new(source.clone(), root.clone());
    ParseResult {
        source,
        text,
        root,
        canonical_root,
        comments,
        errors,
    }
}

fn build_pair(
    builder: &mut GreenNodeBuilder<'_>,
    pair: Pair<'_, Rule>,
    text: &str,
    comments: &[TypedComment],
    errors: &mut Vec<SyntaxError>,
) {
    let span = pair.as_span();
    if matches!(pair.as_rule(), Rule::error_item | Rule::malformed_generic_decl) {
        let range = ByteSpan::new(span.start() as u32, span.end() as u32);
        builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::Error));
        add_gap(builder, span.as_str(), span.start(), comments);
        builder.finish_node();
        errors.push(SyntaxError {
            span: range,
            message: "source does not match the base grammar".to_owned(),
        });
        return;
    }
    if pair.as_rule() == Rule::comment {
        builder.token(
            WosyLanguage::kind_to_raw(SyntaxKind::TypedComment),
            span.as_str(),
        );
        return;
    }
    if pair.as_rule() == Rule::conditional_block_entry {
        build_conditional_block_entry(builder, pair, text, comments, errors);
        return;
    }
    if pair.as_rule() == Rule::dereferenced_field
        && !pair.clone().into_inner().next().is_some_and(is_dereference_primary)
    {
        builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::InvalidTemporaryPlace));
        add_gap(builder, span.as_str(), span.start(), comments);
        builder.finish_node();
        errors.push(SyntaxError {
            span: ByteSpan::new(span.start() as u32, span.end() as u32),
            message: "a field of a temporary is not an assignable or borrowable place".to_owned(),
        });
        return;
    }
    if pair.as_rule() == Rule::call_primary {
        let mut children = pair.into_inner();
        let call = children.next().expect("call primary head");
        if let Some(field) = children.next() {
            build_value_field(builder, call, field, children.next(), text, comments, errors);
        } else {
            build_pair(builder, call, text, comments, errors);
        }
        return;
    }
    if pair.as_rule() == Rule::parenthesized_primary {
        build_parenthesized_primary(builder, pair, text, comments, errors);
        return;
    }
    if matches!(
        pair.as_rule(),
        Rule::conditional_head
            | Rule::conditional_else
            | Rule::parenthesized_field_suffix
            | Rule::parenthesized_index_suffix
    ) || is_elided_operator_tier(&pair)
    {
        let span = pair.as_span();
        let mut inner = pair.into_inner();
        let Some(first) = inner.next() else {
            builder.token(
                WosyLanguage::kind_to_raw(SyntaxKind::Punctuation),
                span.as_str(),
            );
            return;
        };
        let mut cursor = span.start();
        for child in std::iter::once(first).chain(inner) {
            let child_span = child.as_span();
            add_gap(builder, &text[cursor..child_span.start()], cursor, comments);
            build_pair(builder, child, text, comments, errors);
            cursor = child_span.end();
        }
        add_gap(builder, &text[cursor..span.end()], cursor, comments);
        return;
    }
    let kind = if pair.as_rule() == Rule::conditional_expr {
        if pair
            .clone()
            .into_inner()
            .any(|child| child.as_rule() == Rule::conditional_else)
        {
            SyntaxKind::IfExpr
        } else {
            SyntaxKind::UnitIfExpr
        }
    } else {
        kind(pair.as_rule())
    };
    let mut inner = pair.into_inner();
    let first = inner.next();
    if first.is_none() && !matches!(kind, SyntaxKind::Block | SyntaxKind::StructLiteral) {
        builder.token(WosyLanguage::kind_to_raw(kind), span.as_str());
        return;
    }
    builder.start_node(WosyLanguage::kind_to_raw(kind));
    let mut cursor = span.start();
    for child in first.into_iter().chain(inner) {
        let child_span = child.as_span();
        add_gap(builder, &text[cursor..child_span.start()], cursor, comments);
        build_pair(builder, child, text, comments, errors);
        cursor = child_span.end();
    }
    add_gap(builder, &text[cursor..span.end()], cursor, comments);
    builder.finish_node();
}

fn build_conditional_block_entry(
    builder: &mut GreenNodeBuilder<'_>,
    pair: Pair<'_, Rule>,
    text: &str,
    comments: &[TypedComment],
    errors: &mut Vec<SyntaxError>,
) {
    let span = pair.as_span();
    let mut children = pair.into_inner();
    let condition = children.next().expect("leading block conditional");
    let condition_end = condition.as_span().end();
    let ending = children
        .find(|child| {
            matches!(
                child.as_rule(),
                Rule::conditional_terminated | Rule::conditional_tail | Rule::conditional_unterminated
            )
        })
        .expect("block conditional ending");
    let tail = ending.as_rule() == Rule::conditional_tail;
    builder.start_node(WosyLanguage::kind_to_raw(if tail {
        SyntaxKind::FinalOutputList
    } else {
        SyntaxKind::BlockItem
    }));
    if tail {
        builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::OutputList));
    }
    builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::Expression));
    build_pair(builder, condition, text, comments, errors);
    if ending.as_rule() == Rule::conditional_unterminated {
        add_gap(builder, &text[condition_end..span.end()], condition_end, comments);
    }
    builder.finish_node();
    if tail || ending.as_rule() == Rule::conditional_terminated {
        add_gap(builder, &text[condition_end..span.end()], condition_end, comments);
    }
    if tail {
        builder.finish_node();
    }
    builder.finish_node();
}

fn build_parenthesized_primary(
    builder: &mut GreenNodeBuilder<'_>,
    pair: Pair<'_, Rule>,
    text: &str,
    comments: &[TypedComment],
    errors: &mut Vec<SyntaxError>,
) {
    let mut children = pair.into_inner();
    let head = children.next().expect("parenthesized primary head");
    let Some(suffix) = children.next() else {
        build_pair(builder, head, text, comments, errors);
        return;
    };
    let mut suffix = suffix.into_inner();
    let field = suffix.next().expect("parenthesized projection");
    if field.as_rule() == Rule::parenthesized_index_suffix {
        let span = head.as_span();
        if !is_dereference_primary(head.clone()) {
            builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::InvalidTemporaryPlace));
            build_pair(builder, head, text, comments, errors);
            build_pair(builder, field, text, comments, errors);
            builder.finish_node();
            errors.push(SyntaxError {
                span: ByteSpan::new(span.start() as u32, span.end() as u32),
                message: "indexed place requires a place receiver".to_owned(),
            });
            return;
        }
        builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::IndexedPlace));
        builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::ParenthesizedDereferencePlace));
        build_pair(builder, head, text, comments, errors);
        builder.finish_node();
        build_pair(builder, field, text, comments, errors);
        builder.finish_node();
        return;
    }
    let indices = suffix.next();
    if !is_dereference_primary(head.clone()) {
        build_value_field(builder, head, field, indices, text, comments, errors);
        return;
    }
    let outer = if indices.is_some() {
        SyntaxKind::IndexedPlace
    } else {
        SyntaxKind::FieldAccess
    };
    builder.start_node(WosyLanguage::kind_to_raw(outer));
    builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::DereferencedField));
    build_pair(builder, head, text, comments, errors);
    build_pair(builder, field, text, comments, errors);
    builder.finish_node();
    if let Some(indices) = indices {
        build_pair(builder, indices, text, comments, errors);
    }
    builder.finish_node();
}

fn is_dereference_primary(mut pair: Pair<'_, Rule>) -> bool {
    loop {
        match pair.as_rule() {
            Rule::dereference => return true,
            Rule::parenthesized | Rule::parenthesized_primary | Rule::expression | Rule::primary
            | Rule::logical_or | Rule::logical_and | Rule::bit_or | Rule::bit_xor | Rule::bit_and
            | Rule::comparison | Rule::shift | Rule::additive | Rule::multiplicative
            | Rule::unary => {}
            _ => return false,
        }
        let mut children = pair.into_inner();
        let Some(child) = children.next() else { return false };
        if children.next().is_some() {
            return false;
        }
        pair = child;
    }
}

fn build_value_field(
    builder: &mut GreenNodeBuilder<'_>,
    receiver: Pair<'_, Rule>,
    field: Pair<'_, Rule>,
    indices: Option<Pair<'_, Rule>>,
    text: &str,
    comments: &[TypedComment],
    errors: &mut Vec<SyntaxError>,
) {
    builder.start_node(WosyLanguage::kind_to_raw(SyntaxKind::ValueField));
    build_pair(builder, receiver, text, comments, errors);
    build_pair(builder, field, text, comments, errors);
    if let Some(indices) = indices {
        build_pair(builder, indices, text, comments, errors);
    }
    builder.finish_node();
}

fn is_elided_operator_tier(pair: &Pair<'_, Rule>) -> bool {
    let operator_rule = match pair.as_rule() {
        Rule::logical_or => Rule::or_operator,
        Rule::logical_and => Rule::and_operator,
        Rule::bit_or => Rule::bit_or_operator,
        Rule::bit_xor => Rule::bit_xor_operator,
        Rule::bit_and => Rule::bit_and_operator,
        Rule::comparison => Rule::comparison_operator,
        Rule::shift => Rule::shift_operator,
        Rule::additive => Rule::add_operator,
        Rule::multiplicative => Rule::multiply_operator,
        Rule::unary => Rule::unary_operator,
        _ => return false,
    };
    !pair
        .clone()
        .into_inner()
        .any(|child| child.as_rule() == operator_rule)
}

fn add_gap(
    builder: &mut GreenNodeBuilder<'_>,
    text: &str,
    offset: usize,
    comments: &[TypedComment],
) {
    let mut index = 0;
    while index < text.len() {
        let (kind, end) = match text.as_bytes()[index] {
            b' ' => (SyntaxKind::Whitespace, index + 1),
            b'\t' => (SyntaxKind::Indentation, index + 1),
            b'\r' if text.as_bytes().get(index + 1) == Some(&b'\n') => {
                (SyntaxKind::LineEnding, index + 2)
            }
            b'\r' | b'\n' => (SyntaxKind::LineEnding, index + 1),
            b'#' => match comments
                .binary_search_by_key(&(offset + index), |comment| comment.span.start as usize)
            {
                Ok(ordinal) => (
                    SyntaxKind::TypedComment,
                    comments[ordinal].span.end as usize - offset,
                ),
                Err(_) => (SyntaxKind::Punctuation, index + 1),
            },
            _ => (SyntaxKind::Punctuation, next_char_end(text, index)),
        };
        builder.token(WosyLanguage::kind_to_raw(kind), &text[index..end]);
        index = end;
    }
}

fn next_char_end(text: &str, index: usize) -> usize {
    text[index..]
        .char_indices()
        .nth(1)
        .map_or(text.len(), |(offset, _)| index + offset)
}

fn scan_comments(
    text: &str,
    configured: &[String],
    errors: &mut Vec<SyntaxError>,
) -> Vec<TypedComment> {
    let mut comments = Vec::new();
    if !text.as_bytes().contains(&b'#') {
        return comments;
    }
    let Ok(mut pairs) = WosyParser::parse(Rule::comment_scan, text) else {
        return comments;
    };
    let pair = pairs.next().expect("comment scan pair");
    collect_comments(pair, configured, errors, &mut comments);
    comments
}

fn collect_comments(
    pair: Pair<'_, Rule>,
    configured: &[String],
    errors: &mut Vec<SyntaxError>,
    comments: &mut Vec<TypedComment>,
) {
    if pair.as_rule() == Rule::comment {
        let span = pair.as_span();
        let mut children = pair.into_inner();
        let category_pair = children
            .find(|child| matches!(child.as_rule(), Rule::typed_comment | Rule::untyped_comment))
            .expect("comment category pair");
        let typed = category_pair.as_rule() == Rule::typed_comment;
        let mut fields = category_pair.into_inner();
        let category = fields.next().expect("comment category");
        let payload = fields.next();
        let category_text = category.as_str();
        let raw_payload = payload.map_or_else(String::new, |pair| pair.as_str().to_owned());
        let valid = typed
            && !category_text.is_empty()
            && configured.iter().any(|item| item == category_text);
        if !valid {
            errors.push(SyntaxError {
                span: ByteSpan::new(span.start() as u32, span.end() as u32),
                message: "invalid or unconfigured typed comment".to_owned(),
            });
        }
        comments.push(TypedComment {
            span: ByteSpan::new(span.start() as u32, span.end() as u32),
            category: category_text.to_owned(),
            raw_payload,
            valid,
        });
        return;
    }
    for child in pair.into_inner() {
        collect_comments(child, configured, errors, comments);
    }
}

fn kind(rule: Rule) -> SyntaxKind {
    match rule {
        Rule::source => SyntaxKind::Root,
        Rule::boundary_start => SyntaxKind::BoundaryStart,
        Rule::boundary_end => SyntaxKind::BoundaryEnd,
        Rule::extern_decl => SyntaxKind::ExternDecl,
        Rule::extern_function => SyntaxKind::ExternFunction,
        Rule::function_decl => SyntaxKind::FunctionDecl,
        Rule::callable_literal => SyntaxKind::CallableLiteral,
        Rule::generic_decl => SyntaxKind::GenericDecl,
        Rule::generic_function_decl => SyntaxKind::GenericFunctionDecl,
        Rule::overload_decl => SyntaxKind::OverloadDecl,
        Rule::overload_arm => SyntaxKind::OverloadArm,
        Rule::fixed_array_suffix => SyntaxKind::FixedArraySuffix,
        Rule::erased_array_suffix => SyntaxKind::ErasedArraySuffix,
        Rule::fixed_array_length => SyntaxKind::FixedArrayLength,
        Rule::array_literal => SyntaxKind::ArrayLiteral,
        Rule::generated_array_literal => SyntaxKind::GeneratedArrayLiteral,
        Rule::indexed_call => SyntaxKind::IndexedCall,
        Rule::binding_decl => SyntaxKind::BindingDecl,
        Rule::local_binding => SyntaxKind::LocalBinding,
        Rule::allocation_binding | Rule::raw_declaration_binding => SyntaxKind::ReceiverList,
        Rule::runtime_receiver | Rule::raw_declaration_receiver => SyntaxKind::Receiver,
        Rule::allocator_qualifier => SyntaxKind::AllocatorQualifier,
        Rule::fallible_allocation_operator => SyntaxKind::FallibleAllocationOperator,
        Rule::namespace_decl => SyntaxKind::NamespaceDecl,
        Rule::item => SyntaxKind::Item,
        Rule::type_spec | Rule::runtime_element_type => SyntaxKind::TypeSpec,
        Rule::callable_type => SyntaxKind::CallableType,
        Rule::callable_type_suffix => SyntaxKind::CallableTypeSuffix,
        Rule::type_name => SyntaxKind::TypeName,
        Rule::qualified_type => SyntaxKind::QualifiedType,
        Rule::raw_pointer_type | Rule::runtime_raw_element => SyntaxKind::RawPointerType,
        Rule::checked_pointer_type => SyntaxKind::CheckedPointerType,
        Rule::parenthesized_type => SyntaxKind::ParenthesizedType,
        Rule::unsafe_marker => SyntaxKind::Unsafe,
        Rule::identifier => SyntaxKind::Identifier,
        Rule::parameters | Rule::match_bindings => SyntaxKind::Parameters,
        Rule::ignored_callable_parameter => SyntaxKind::IgnoredCallableParameter,
        Rule::block => SyntaxKind::Block,
        Rule::block_item => SyntaxKind::BlockItem,
        Rule::unsafe_block_item => SyntaxKind::Expression,
        Rule::final_output_list => SyntaxKind::FinalOutputList,
        Rule::expression => SyntaxKind::Expression,
        Rule::call => SyntaxKind::Call,
        Rule::qualified_call => SyntaxKind::QualifiedCall,
        Rule::generic_type_arguments => SyntaxKind::GenericTypeArguments,
        Rule::generic_type_argument => SyntaxKind::GenericTypeArgument,
        Rule::qualified_member => SyntaxKind::QualifiedMember,
        Rule::assignment_target | Rule::non_indexed_assignment_target => SyntaxKind::AssignmentTarget,
        Rule::unsafe_expr => SyntaxKind::Unsafe,
        Rule::comptime_expr => SyntaxKind::ComptimeExpr,
        Rule::comptime_keyword => SyntaxKind::Punctuation,
        Rule::assignment => SyntaxKind::Assignment,
        Rule::compound_targets => SyntaxKind::AssignmentTargets,
        Rule::compound_operator => SyntaxKind::CompoundAssignmentOperator,
        Rule::compound_value => SyntaxKind::OutputList,
        Rule::top_level_item => SyntaxKind::TopLevelItem,
        Rule::bit_field_decl => SyntaxKind::BitFieldDecl,
        Rule::bit_field_member => SyntaxKind::BitFieldMember,
        Rule::bit_field_padding => SyntaxKind::BitFieldPadding,
        Rule::bit_field_width => SyntaxKind::BitFieldWidth,
        Rule::struct_decl => SyntaxKind::StructDecl,
        Rule::enum_decl => SyntaxKind::EnumDecl,
        Rule::copy_modifier => SyntaxKind::CopyModifier,
        Rule::enum_variant => SyntaxKind::EnumVariant,
        Rule::enum_payload => SyntaxKind::EnumPayload,
        Rule::match_expr => SyntaxKind::MatchExpr,
        Rule::match_arm => SyntaxKind::MatchArm,
        Rule::enum_constructor => SyntaxKind::EnumConstructor,
        Rule::struct_field => SyntaxKind::StructField,
        Rule::callable_output => SyntaxKind::CallableOutput,
        Rule::receiver_list => SyntaxKind::ReceiverList,
        Rule::receiver => SyntaxKind::Receiver,
        Rule::output_list => SyntaxKind::OutputList,
        Rule::assignment_targets => SyntaxKind::AssignmentTargets,
        Rule::struct_literal => SyntaxKind::StructLiteral,
        Rule::struct_literal_field => SyntaxKind::StructLiteralField,
        Rule::field_access => SyntaxKind::FieldAccess,
        Rule::dereferenced_field => SyntaxKind::DereferencedField,
        Rule::dereference => SyntaxKind::Dereference,
        Rule::raw_address => SyntaxKind::RawAddress,
        Rule::checked_address => SyntaxKind::CheckedAddress,
        Rule::parenthesized_dereference_place => SyntaxKind::ParenthesizedDereferencePlace,
        Rule::indexed_place | Rule::indexed_value_place | Rule::checked_indexed_field_place => SyntaxKind::IndexedPlace,
        Rule::index_suffix => SyntaxKind::IndexSuffix,
        Rule::index_field_suffix => SyntaxKind::IndexFieldSuffix,
        Rule::direct_field_chain_tail => SyntaxKind::DirectFieldChainTail,
        Rule::place_target => SyntaxKind::PlaceTarget,
        Rule::primary => SyntaxKind::Primary,
        Rule::error_item => SyntaxKind::Error,
        Rule::parenthesized => SyntaxKind::Parenthesized,
        Rule::boolean => SyntaxKind::Boolean,
        Rule::logical_or
        | Rule::logical_and
        | Rule::comparison
        | Rule::additive
        | Rule::multiplicative
        | Rule::bit_or
        | Rule::bit_xor
        | Rule::bit_and
        | Rule::shift => SyntaxKind::Binary,
        Rule::unary => SyntaxKind::Unary,
        Rule::or_operator
        | Rule::and_operator
        | Rule::bit_or_operator
        | Rule::bit_xor_operator
        | Rule::bit_and_operator
        | Rule::shift_operator
        | Rule::unary_operator
        | Rule::comparison_operator
        | Rule::add_operator
        | Rule::multiply_operator
        | Rule::operator => SyntaxKind::Operator,
        Rule::integer => SyntaxKind::Integer,
        Rule::float => SyntaxKind::Float,
        Rule::char => SyntaxKind::Char,
        Rule::string => SyntaxKind::String,
        Rule::comment => SyntaxKind::TypedComment,
        _ => SyntaxKind::Punctuation,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const BASE: &str = "%%start\nenv = extern wasm \"env\" {\n\tunit(i32) print_i32;\n};\n\ni32(i32) add_one = fn(value) {\n\tvalue + 1\n};\n\n# INTENT: Exercise raw typed-comment preservation.\nunit() main = fn {\n\tenv.print_i32(add_one(41));\n};\n%%end";

    fn identity() -> SourceIdentity {
        SourceIdentity::new("p".into(), "pkg".into(), "src/main.w".into(), "r1".into())
    }
    #[test]
    fn borrowed_snapshot_preserves_pretty_json_bytes() {
        for (text, valid) in [
            ("%%start\r\nstr label = \"Olá\\t日本語\";\r\n%%end", true),
            ("%%start\nsomething ?????;\ni32 value = 4;\n%%end", false),
        ] {
            let fresh = parse_with_snapshot(identity(), text.into(), &[]);
            let result = fresh.result();
            assert_eq!(result.is_valid(), valid, "{:?}", result.errors);
            let root = result.canonical_cst();
            assert_eq!(
                serde_json::to_vec_pretty(&fresh.snapshot_json_serializable()).unwrap(),
                serde_json::to_vec_pretty(&root.snapshot()).unwrap(),
            );
            let tail = root
                .root
                .descendants()
                .find(|node| {
                    let range = node.text_range();
                    usize::from(range.start()) > 0 && !range.is_empty()
                })
                .expect("nonempty nested syntax after the root starts");
            let subtree = CanonicalCstRoot::new(root.source.clone(), tail);

            for tree in [&root, &subtree] {
                assert_eq!(
                    serde_json::to_vec_pretty(&tree.snapshot_json_serializable()).unwrap(),
                    serde_json::to_vec_pretty(&tree.snapshot()).unwrap(),
                );
            }
        }
    }

    #[test]
    fn baseline_and_lossless() {
        let result = parse(identity(), BASE.into(), &["INTENT".into()]);
        assert!(result.is_valid());
        assert_eq!(result.reconstruct(), BASE);
        assert_eq!(result.range(), ByteSpan::new(0, BASE.len() as u32));
    }
    #[test]
    fn owned_snapshot_text_matches_rowan_at_every_depth_after_restore() {
        fn compare(node: &CstNode, owned: &CanonicalCstSnapshotNode) {
            assert_eq!(owned.kind, node.kind());
            assert_eq!(owned.text, node.text().to_string());
            assert_eq!(owned.children.len(), node.children_with_tokens().count());
            for (actual, saved) in node.children_with_tokens().zip(&owned.children) {
                match (actual, saved) {
                    (rowan::NodeOrToken::Node(child), CanonicalCstSnapshotElement::Node(saved)) =>
                        compare(&child, saved),
                    (rowan::NodeOrToken::Token(token), CanonicalCstSnapshotElement::Token { kind, text }) => {
                        assert_eq!(*kind, token.kind());
                        assert_eq!(text, token.text());
                    }
                    _ => panic!("snapshot changed the kind of an element"),
                }
            }
        }
        let text = "%%start\r\n#WHY: 日本語\r\nstr label = \"Olá\";\r\ni32 sum = (1 + (2 + 3));\r\n%%end";
        let result = parse(identity(), text.into(), &["WHY".into()]);
        assert!(result.is_valid(), "{:?}", result.errors);
        let tree = result.canonical_cst().freeze().restore();
        compare(&tree.root, &tree.snapshot().root);
        let nested = tree.root.descendants().find(|n| n.kind() == SyntaxKind::Parenthesized).unwrap();
        assert!(usize::from(nested.text_range().start()) > "日本語".len());
        let subtree = CanonicalCstRoot::new(tree.source, nested);
        compare(&subtree.root, &subtree.snapshot().root);
    }
    #[test]
    fn fixed_array_types_and_literals_are_structural_and_lossless() {
        let text = "%%start\nu8[2][3] values = [[1, 2], [3, 4], [5, 6]];\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::FixedArraySuffix)
                .count(),
            2
        );
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::ArrayLiteral)
                .count(),
            4
        );
    }

    #[test]
    fn indexed_places_and_addresses_are_structural_and_lossless() {
        let text = "%%start\nu8[2][3] matrix = [[1, 2, 3], [4, 5, 6]];\nu64 row = 0;\nu64 column = 1;\nu8 value = matrix[row][column];\n*u8 shared = &matrix[row][column];\n*!u8 mutable = &!matrix[row][column];\nunsafe { *?u8 raw = &?matrix[row][column]; };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::IndexedPlace)
                .count(),
            4
        );
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::IndexSuffix)
                .count(),
            8
        );
    }

    #[test]
    fn checked_address_preserves_alternating_indexes_and_fields_in_source_order() {
        let text = "%%start
*u8 borrow = &rows[1].inner[2].payload[3].value;
*!u8 mut_ref = &!rows[1].inner[2].payload[3].value;
%%end";
        let parsed = parse(identity(), text.into(), &[]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        let places: Vec<_> = parsed.root.descendants().filter(|node| node.kind() == SyntaxKind::IndexedPlace).collect();
        assert_eq!(places.len(), 2);
        for place in places {
            let suffixes: Vec<_> = place.children().map(|node| (node.kind(), node.text().to_string())).collect();
            assert_eq!(suffixes, [(SyntaxKind::IndexSuffix, "[1]".into()), (SyntaxKind::IndexFieldSuffix, ".inner".into()),
                (SyntaxKind::IndexSuffix, "[2]".into()), (SyntaxKind::IndexFieldSuffix, ".payload".into()),
                (SyntaxKind::IndexSuffix, "[3]".into()), (SyntaxKind::IndexFieldSuffix, ".value".into())]);
        }
    }

    #[test]
    fn checked_address_keeps_index_after_nested_indexed_fields() {
        for operator in ["&", "&!"] {
            for suffix in ["", "[lane]"] {
                let text = format!("%%start\n*u64 selected = {operator}rows[0].tips[1].payload[index]{suffix};\n%%end");
                let parsed = parse(identity(), text.clone().into(), &[]);
                assert!(parsed.is_valid(), "{:?}", parsed.errors);
                assert_eq!(parsed.reconstruct(), text);
                let place = parsed.root.descendants()
                    .find(|node| node.kind() == SyntaxKind::IndexedPlace).unwrap();
                let actual: Vec<_> = place.children()
                    .map(|node| (node.kind(), node.text().to_string())).collect();
                let mut expected = vec![
                    (SyntaxKind::IndexSuffix, "[0]".into()),
                    (SyntaxKind::IndexFieldSuffix, ".tips".into()),
                    (SyntaxKind::IndexSuffix, "[1]".into()),
                    (SyntaxKind::IndexFieldSuffix, ".payload".into()),
                    (SyntaxKind::IndexSuffix, "[index]".into()),
                ];
                if !suffix.is_empty() {
                    expected.push((SyntaxKind::IndexSuffix, suffix.into()));
                }
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn named_field_chains_keep_lossless_suffixes_and_legacy_members() {
        let text = "%%start\nu8 x = map.finish # note: field\n .center.x;\nmap.home.x = x;\n*u8 v = &map.home.x;\nu8 y = map.home.x[0];\nu8 z = map.home;\nTag t = defs.Tag::up;\n%%end";
        let parsed = parse(identity(), text.into(), &["note".to_owned()]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        let tails: Vec<_> = parsed.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::DirectFieldChainTail)
            .map(|node| node.text().to_string())
            .collect();
        assert_eq!(tails, [".center.x", ".x ", ".x", ".x"]);
        let members: Vec<_> = parsed.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::QualifiedMember)
            .filter(|node| node.children().next().is_none())
            .map(|node| node.text().to_string())
            .collect();
        assert_eq!(members, ["map.home", "defs.Tag::up"]);
    }

    #[test]
    fn named_index_then_field_reads_and_writes_keep_lossless_suffixes() {
        let text = "%%start\nu8 value = actors [ 0 ] # note: field\n . x;\nactors[1].x = value;\nu8 old = actors[1];\nu8 member = holder.actors[0];\n%%end";
        let parsed = parse(identity(), text.into(), &["note".to_owned()]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        let places: Vec<_> = parsed.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::IndexedPlace)
            .collect();
        let expected = [
            vec![SyntaxKind::IndexSuffix, SyntaxKind::IndexFieldSuffix],
            vec![SyntaxKind::IndexSuffix, SyntaxKind::IndexFieldSuffix],
            vec![SyntaxKind::IndexSuffix],
            vec![SyntaxKind::QualifiedMember, SyntaxKind::IndexSuffix],
        ];
        assert_eq!(places.len(), expected.len());
        for (place, expected) in places.iter().zip(expected) {
            assert_eq!(place.children().map(|child| child.kind()).collect::<Vec<_>>(), expected);
        }
        let suffix = places[0].children().last().expect("indexed field suffix");
        assert_eq!(suffix.text().to_string(), ". x");
    }

    #[test]
    fn mutable_typed_place_writes_are_structural_and_lossless() {
        let text = "%%start\nu8[2] bytes = [1, 2];\nstruct Record { u8 value; u8[2] bytes; }\nRecord record = { .value = 3; .bytes = [4, 5]; };\n*!u8 writer = &!bytes[0];\nbytes[1] = 6;\nrecord.value = 7;\n*writer = 8;\nrecord.bytes[0] = 9;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::AssignmentTarget)
                .count(),
            4
        );
    }

    #[test]
    fn negative_fixed_array_length_is_lossless_and_structural() {
        let text = "%%start\nu8[-1] value = [0];\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let length = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::FixedArrayLength)
            .expect("fixed array length");
        assert_eq!(length.text(), "-1");
    }
    #[test]
    fn comment_payload_and_tabs() {
        let result = parse(identity(), BASE.into(), &["INTENT".into()]);
        assert_eq!(result.comments[0].category, "INTENT");
        assert_eq!(
            result.comments[0].raw_payload,
            " Exercise raw typed-comment preservation."
        );
        assert!(result.reconstruct().contains('\t'));
    }

    #[test]
    fn accepts_space_indentation_and_preserves_source() {
        let text = "%%start\ni32() main = fn {\n  1 + 2\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid());
        assert_eq!(result.reconstruct(), text);
    }

    #[test]
    fn accepts_tab_indentation_and_expression_spaces() {
        let text = "%%start\ni32() main = fn {\n\t1 + 2\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid());
        assert_eq!(result.reconstruct(), text);
    }

    #[test]
    fn untyped_and_malformed_comments_keep_structured_fields() {
        let text =
            "# note\n# : malformed payload\n# INTENT:\n# INTENT:  exact  \n# \"quoted # text\"";
        let result = parse(identity(), text.into(), &["INTENT".into()]);
        assert_eq!(result.comments.len(), 5);
        assert_eq!(result.comments[0].category, "note");
        assert_eq!(result.comments[0].raw_payload, "");
        assert_eq!(result.comments[1].category, "");
        assert_eq!(result.comments[1].raw_payload, " malformed payload");
        assert_eq!(result.comments[2].raw_payload, "");
        assert_eq!(result.comments[3].raw_payload, "  exact  ");
        assert_eq!(result.comments[3].span, ByteSpan::new(39, 57));
        assert_eq!(result.comments[4].category, "\"quoted # text\"");
        assert_eq!(result.reconstruct(), text);
    }
    #[test]
    fn gap_comment_tokens_have_exact_ranges_in_valid_and_recovered_source() {
        for text in [
            "%%start\n# NOTE: begin\nu8 value = 1; # NOTE: end\n%%end",
            "broken Ω \"# not a comment\" # NOTE: begin\r\n# NOTE: end",
        ] {
            let result = parse(identity(), text.into(), &["NOTE".to_owned()]);
            assert_eq!(result.reconstruct(), text);
            let comments = result
                .root
                .descendants_with_tokens()
                .filter_map(|element| element.into_token())
                .filter(|token| token.kind() == SyntaxKind::TypedComment)
                .map(|token| {
                    let range = token.text_range();
                    ByteSpan::new(range.start().into(), range.end().into())
                })
                .collect::<Vec<_>>();
            assert_eq!(comments.len(), 2);
            assert_eq!(
                comments,
                result.comments.iter().map(|comment| comment.span).collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn recovery_is_lossless() {
        let text = "%%start\n# nope\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(!result.is_valid());
        assert_eq!(result.reconstruct(), text);
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Error));
    }

    #[test]
    fn recovery_retains_adjacent_items_and_precise_structure() {
        let text = "%%start\ni32 before = 1;\n# INTENT: retained while recovering.\nbroken source;\ni32 after = 2;\n%%end";
        let result = parse(identity(), text.into(), &["INTENT".into()]);
        assert!(!result.is_valid());
        assert_eq!(result.reconstruct(), text);
        assert_eq!(result.comments.len(), 1);
        assert_eq!(result.comments[0].category, "INTENT");
        assert_eq!(
            result.comments[0].raw_payload,
            " retained while recovering."
        );
        let error = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Error)
            .expect("recovered error node");
        let error_span = byte_span(&error);
        assert_eq!(
            error_span,
            ByteSpan::new(
                text.find("broken source;").expect("error text") as u32,
                (text.find("broken source;").expect("error text") + "broken source;".len()) as u32
            )
        );
        assert_eq!(result.errors[0].span, error_span);
        assert!(result.root.descendants_with_tokens().any(|element| {
            element.kind() == SyntaxKind::TypedComment
                && element.to_string() == "# INTENT: retained while recovering."
        }));
        let top_level: Vec<_> = result
            .root
            .descendants_with_tokens()
            .filter(|element| {
                matches!(
                    element.kind(),
                    SyntaxKind::BoundaryStart
                        | SyntaxKind::BindingDecl
                        | SyntaxKind::Error
                        | SyntaxKind::BoundaryEnd
                )
            })
            .collect();
        assert_eq!(
            top_level
                .iter()
                .map(|element| element.kind())
                .collect::<Vec<_>>(),
            vec![
                SyntaxKind::BoundaryStart,
                SyntaxKind::BindingDecl,
                SyntaxKind::Error,
                SyntaxKind::BindingDecl,
                SyntaxKind::BoundaryEnd,
            ]
        );
    }

    #[test]
    fn recovery_synchronizes_at_boundary_end() {
        let text = "%%start\nbroken source\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(!result.is_valid());
        let error = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Error)
            .expect("recovered error node");
        assert_eq!(byte_span(&error), ByteSpan::new(8, 22));
        assert_eq!(result.errors[0].span, ByteSpan::new(8, 22));
        assert!(result.root.descendants_with_tokens().any(|element| {
            element.kind() == SyntaxKind::BoundaryEnd && element.to_string() == "%%end"
        }));
        assert_eq!(result.reconstruct(), text);
    }
    #[test]
    fn raw_kinds_cover_declared_values() {
        let kinds = [
            SyntaxKind::Root,
            SyntaxKind::Error,
            SyntaxKind::Whitespace,
            SyntaxKind::LineEnding,
            SyntaxKind::Indentation,
            SyntaxKind::TypedComment,
            SyntaxKind::BoundaryStart,
            SyntaxKind::BoundaryEnd,
            SyntaxKind::ExternDecl,
            SyntaxKind::ExternFunction,
            SyntaxKind::NamespaceDecl,
            SyntaxKind::FunctionDecl,
            SyntaxKind::CallableType,
            SyntaxKind::TypeName,
            SyntaxKind::Identifier,
            SyntaxKind::Parameters,
            SyntaxKind::Block,
            SyntaxKind::Expression,
            SyntaxKind::FinalOutputList,
            SyntaxKind::Call,
            SyntaxKind::QualifiedCall,
            SyntaxKind::Binary,
            SyntaxKind::Operator,
            SyntaxKind::Integer,
            SyntaxKind::Char,
            SyntaxKind::String,
            SyntaxKind::Punctuation,
            SyntaxKind::StructDecl,
            SyntaxKind::StructField,
            SyntaxKind::CallableOutput,
            SyntaxKind::ReceiverList,
            SyntaxKind::Receiver,
            SyntaxKind::OutputList,
            SyntaxKind::AssignmentTargets,
            SyntaxKind::StructLiteral,
            SyntaxKind::StructLiteralField,
            SyntaxKind::FieldAccess,
            SyntaxKind::DereferencedField,
            SyntaxKind::Dereference,
            SyntaxKind::RawAddress,
            SyntaxKind::GenericTypeArguments,
            SyntaxKind::GenericTypeArgument,
            SyntaxKind::QualifiedType,
            SyntaxKind::Unary,
            SyntaxKind::GenericDecl,
            SyntaxKind::GenericFunctionDecl,
            SyntaxKind::OverloadDecl,
            SyntaxKind::OverloadArm,
            SyntaxKind::CheckedPointerType,
            SyntaxKind::ParenthesizedType,
            SyntaxKind::CheckedAddress,
        ];
        for kind in kinds {
            assert_eq!(
                WosyLanguage::kind_from_raw(WosyLanguage::kind_to_raw(kind)),
                kind
            );
        }
    }

    #[test]
    fn punctuation_is_preserved_as_punctuation() {
        let result = parse(identity(), BASE.into(), &["INTENT".into()]);
        assert!(result.root.descendants_with_tokens().any(|element| {
            element.kind() == SyntaxKind::Punctuation && element.to_string() == "="
        }));
        assert!(result.root.descendants_with_tokens().any(|element| {
            element.kind() == SyntaxKind::TypedComment && element.to_string().starts_with('#')
        }));
    }

    #[test]
    fn expression_operators_have_structural_precedence_and_lossless_tokens() {
        let text = "%%start\ni32 value = 1 | 2 ^ 3 & 4 << 1 + 2 * 3;\nbool flags = !!!true && false || true;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);

        let binary = result
            .root
            .descendants()
            .find(|node| {
                node.kind() == SyntaxKind::Binary && node.text().to_string().contains("1 |")
            })
            .expect("outer bitwise-or node");
        assert_eq!(binary.text(), "1 | 2 ^ 3 & 4 << 1 + 2 * 3");
        assert!(binary.children().any(|node| {
            node.kind() == SyntaxKind::Binary && node.text().to_string().contains("2 ^")
        }));
        assert!(result.root.descendants().any(|node| {
            node.kind() == SyntaxKind::Unary && node.text().to_string() == "!!!true"
        }));
        assert!(result.root.descendants().any(|node| {
            node.kind() == SyntaxKind::Unary && node.text().to_string() == "!!true"
        }));
        assert!(result.root.descendants().any(|node| {
            node.kind() == SyntaxKind::Unary && node.text().to_string() == "!true"
        }));
        for operator in ["|", "^", "&", "<<", "+", "*", "&&", "||", "!"] {
            assert!(
                result.root.descendants_with_tokens().any(|element| {
                    matches!(
                        element,
                        rowan::NodeOrToken::Token(token)
                            if token.kind() == SyntaxKind::Operator && token.text() == operator
                    )
                }),
                "missing operator token {operator}"
            );
        }
    }

    #[test]
    fn binary_tiers_are_elided_without_an_operator_and_lossless_with_one() {
        let operands = [
            "value",
            "!value",
            "~value",
            "-value",
            "&?bytes[0]",
            "&bytes[0]",
            "&!bytes[0]",
            "bytes[0]",
        ];
        for operand in operands {
            let text = format!(
                "%%start\nu8[1] bytes = [0];\ni32 value = 1;\n{} result = {};\n%%end",
                if operand.starts_with('&') {
                    "*?u8"
                } else {
                    "i32"
                },
                operand
            );
            let result = parse(identity(), text.clone(), &[]);
            assert!(result.is_valid(), "{operand}: {:?}", result.errors);
            assert_eq!(result.reconstruct(), text, "{operand}");
            assert!(
                result
                    .root
                    .descendants()
                    .all(|node| node.kind() != SyntaxKind::Binary),
                "{operand} retained a redundant Binary tier"
            );
        }

        for operator in [
            "||", "&&", "|", "^", "&", "==", "!=", "<", "<=", ">", ">=", "<<", ">>", "+", "-", "*",
            "/", "%",
        ] {
            let text = format!("%%start\ni32 result = 1 {operator} 2;\n%%end");
            let result = parse(identity(), text.clone(), &[]);
            assert!(result.is_valid(), "{operator}: {:?}", result.errors);
            assert_eq!(result.reconstruct(), text, "{operator}");
            let binary = result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::Binary)
                .collect::<Vec<_>>();
            assert_eq!(binary.len(), 1, "{operator}");
            assert!(
                binary[0]
                    .children_with_tokens()
                    .any(|element| element.kind() == SyntaxKind::Operator),
                "{operator} Binary node is missing its operator"
            );
        }
    }

    #[test]
    fn unary_negation_is_structural_lossless_and_span_exact() {
        let text = "%%start\ni32 negative = -7;\ni32 grouped = -(7);\ni32 nested = -~-!7;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);

        let unary_nodes = result
            .root
            .descendants()
            .filter(|node| node.kind() == SyntaxKind::Unary)
            .collect::<Vec<_>>();
        assert_eq!(
            unary_nodes
                .iter()
                .map(|node| node.text().to_string())
                .collect::<Vec<_>>(),
            vec!["-7", "-(7)", "-~-!7", "~-!7", "-!7", "!7"]
        );
        assert_eq!(byte_span(&unary_nodes[0]), ByteSpan::new(23, 25));
        assert_eq!(byte_span(&unary_nodes[1]), ByteSpan::new(41, 45));
        assert_eq!(byte_span(&unary_nodes[2]), ByteSpan::new(60, 65));

        let nested = &unary_nodes[2];
        assert_eq!(
            nested
                .descendants_with_tokens()
                .filter_map(|element| match element {
                    rowan::NodeOrToken::Token(token) if token.kind() == SyntaxKind::Operator => {
                        Some((token.text().to_owned(), token.text_range()))
                    }
                    _ => None,
                })
                .collect::<Vec<_>>()
                .iter()
                .map(|(text, range)| {
                    (
                        text.clone(),
                        ByteSpan::new(u32::from(range.start()), u32::from(range.end())),
                    )
                })
                .collect::<Vec<_>>(),
            vec![
                ("-".to_owned(), ByteSpan::new(60, 61)),
                ("~".to_owned(), ByteSpan::new(61, 62)),
                ("-".to_owned(), ByteSpan::new(62, 63)),
                ("!".to_owned(), ByteSpan::new(63, 64)),
            ]
        );

        let integer = result
            .root
            .descendants_with_tokens()
            .find_map(|element| match element {
                rowan::NodeOrToken::Token(token)
                    if token.kind() == SyntaxKind::Integer && token.text() == "7" =>
                {
                    Some(token)
                }
                _ => None,
            })
            .expect("negative integer token");
        assert_eq!(u32::from(integer.text_range().start()), 24);
        assert_eq!(u32::from(integer.text_range().end()), 25);
    }

    #[test]
    fn binary_tiers_are_left_associative_and_parentheses_override_them() {
        let text = "%%start\ni32 value = 8 >> 1 >> 1;\ni32 grouped = 8 >> (1 >> 1);\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        let outer_shift = result
            .root
            .descendants()
            .find(|node| {
                node.kind() == SyntaxKind::Binary && node.text().to_string() == "8 >> 1 >> 1"
            })
            .expect("left-associative shift node");
        assert_eq!(
            outer_shift
                .descendants_with_tokens()
                .filter(|element| {
                    matches!(
                        element,
                        rowan::NodeOrToken::Token(token)
                            if token.kind() == SyntaxKind::Operator && token.text() == ">>"
                    )
                })
                .count(),
            2
        );
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Parenthesized && node.text() == "(1 >> 1)"));
    }

    #[test]
    fn namespace_and_qualified_call_are_structural_and_lossless() {
        let text =
            "%%start\nmath = namespace app \"src/math.w\";\ni32 result = math.add(20, 22);\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid());
        assert_eq!(result.reconstruct(), text);
        let namespace = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::NamespaceDecl)
            .expect("namespace declaration");
        assert_eq!(byte_span(&namespace), ByteSpan::new(8, 42));
        let call = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Call)
            .expect("qualified call");
        assert_eq!(byte_span(&call), ByteSpan::new(56, 72));
        assert!(call
            .children()
            .any(|node| node.kind() == SyntaxKind::QualifiedCall));
    }

    #[test]
    fn generic_call_arguments_are_structural_lossless_and_ordered() {
        let text = "%%start\nu32 result = core.wrap<u32>(value, \"exact\");\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let call = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Call)
            .expect("generic call");
        assert_eq!(call.text(), "core.wrap<u32>(value, \"exact\")");
        let generic = call
            .children()
            .find(|node| node.kind() == SyntaxKind::GenericTypeArguments)
            .expect("generic type arguments");
        assert_eq!(generic.text(), "<u32>");
        assert_eq!(byte_span(&generic), ByteSpan::new(30, 35));
        let argument = generic
            .children()
            .find(|node| node.kind() == SyntaxKind::GenericTypeArgument)
            .expect("generic type argument");
        assert_eq!(argument.text(), "u32");
        assert_eq!(byte_span(&argument), ByteSpan::new(31, 34));
        let children: Vec<_> = call
            .children_with_tokens()
            .filter_map(|element| match element {
                rowan::NodeOrToken::Node(node) => Some(node.kind()),
                rowan::NodeOrToken::Token(_) => None,
            })
            .collect();
        assert_eq!(
            children,
            vec![
                SyntaxKind::QualifiedCall,
                SyntaxKind::GenericTypeArguments,
                SyntaxKind::Expression,
                SyntaxKind::Expression,
            ]
        );
    }

    #[test]
    fn generic_function_declaration_is_structural_lossless_and_span_exact() {
        let text = "%%start\ngeneric T;\nT(T) identity = fn(value) {\n\tvalue\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let declaration = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::GenericFunctionDecl)
            .expect("generic function declaration");
        assert_eq!(byte_span(&declaration), ByteSpan::new(8, 56));
        assert_eq!(
            declaration
                .children()
                .map(|node| node.kind())
                .collect::<Vec<_>>(),
            vec![SyntaxKind::GenericDecl, SyntaxKind::FunctionDecl]
        );
        let generic = declaration.children().next().expect("generic declaration");
        assert_eq!(generic.text(), "generic T;");
        assert_eq!(byte_span(&generic), ByteSpan::new(8, 18));
        assert!(generic.descendants_with_tokens().any(|element| {
            element.kind() == SyntaxKind::Identifier && element.to_string() == "T"
        }));
    }

    #[test]
    fn overload_declaration_retains_ordinary_and_generic_arms_in_source_order() {
        let text = "%%start\ncast = overload {\n\ti32(i64) => fn(value) {\n\t\tvalue\n\t};\n\n\tgeneric T;\n\tT(T) => fn(value) {\n\t\tvalue\n\t};\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let overload = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::OverloadDecl)
            .expect("overload declaration");
        let arms = overload
            .children()
            .filter(|node| node.kind() == SyntaxKind::OverloadArm)
            .collect::<Vec<_>>();
        assert_eq!(arms.len(), 2);
        assert_eq!(arms[0].text(), "i32(i64) => fn(value) {\n\t\tvalue\n\t};");
        assert_eq!(
            arms[1]
                .children()
                .map(|node| node.kind())
                .collect::<Vec<_>>(),
            vec![
                SyntaxKind::GenericDecl,
                SyntaxKind::CallableType,
                SyntaxKind::Parameters,
                SyntaxKind::Block
            ]
        );
        assert_eq!(
            arms[1].text(),
            "generic T;\n\tT(T) => fn(value) {\n\t\tvalue\n\t};"
        );
        assert!(byte_span(&arms[0]).end < byte_span(&arms[1]).start);
        assert_eq!(
            byte_span(&arms[0]),
            ByteSpan::new(
                text.find("i32(i64)").expect("ordinary arm") as u32,
                text.find("\n\n\tgeneric T;").expect("ordinary arm end") as u32
            )
        );
        assert_eq!(
            byte_span(&arms[1]),
            ByteSpan::new(
                text.find("generic T;").expect("generic arm") as u32,
                text.find("\n};\n%%end").expect("generic arm end") as u32
            )
        );
        let generic = arms[1].children().next().expect("arm generic declaration");
        assert_eq!(
            byte_span(&generic),
            ByteSpan::new(
                text.find("generic T;").expect("generic declaration") as u32,
                text.find("generic T;").expect("generic declaration") as u32 + 10
            )
        );
    }

    #[test]
    fn consecutive_and_malformed_generic_declarations_recover_losslessly() {
        let consecutive =
            "%%start\ngeneric T;\ngeneric U;\nU(U) identity = fn(value) { value };\n%%end";
        let consecutive_result = parse(identity(), consecutive.into(), &[]);
        assert!(!consecutive_result.is_valid());
        assert_eq!(consecutive_result.reconstruct(), consecutive);
        assert!(consecutive_result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Error));

        let malformed = "%%start\ngeneric ;\ni32() after = fn { 1 };\n%%end";
        let malformed_result = parse(identity(), malformed.into(), &[]);
        assert!(!malformed_result.is_valid());
        assert_eq!(malformed_result.reconstruct(), malformed);
        assert!(malformed_result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::FunctionDecl));
    }

    #[test]
    fn malformed_overload_arm_recovers_losslessly() {
        let text = "%%start\ncast = overload {\n\tgeneric T;\n\tT(T) => fn(value) { value }\n};\ni32() after = fn { 1 };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(!result.is_valid());
        assert_eq!(result.reconstruct(), text);
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Error));
        assert!(result.root.descendants().any(|node| {
            node.kind() == SyntaxKind::FunctionDecl && node.text().to_string().contains("after")
        }));
    }

    #[test]
    fn qualified_types_preserve_tokens_and_spans_in_every_type_position() {
        let text = "%%start\nchild = namespace app \"src/child.w\";\n*?child.Pair(child.Pair) convert = fn(value) { value };\nchild.Pair item = { .value = 1; };\ncore.wrap<child.Pair>(item, \"exact\");\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let qualified = result
            .root
            .descendants()
            .filter(|node| node.kind() == SyntaxKind::QualifiedType)
            .collect::<Vec<_>>();
        assert_eq!(qualified.len(), 4);
        assert!(qualified.iter().all(|node| node.text() == "child.Pair"));
        let first = &qualified[0];
        assert_eq!(byte_span(first), ByteSpan::new(47, 57));
        let tokens = first
            .children_with_tokens()
            .filter_map(|element| match element {
                rowan::NodeOrToken::Token(token) => Some((token.kind(), token.text().to_string())),
                rowan::NodeOrToken::Node(_) => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            tokens,
            vec![
                (SyntaxKind::Identifier, "child".to_owned()),
                (SyntaxKind::Punctuation, ".".to_owned()),
                (SyntaxKind::Identifier, "Pair".to_owned()),
            ]
        );
    }

    #[test]
    fn malformed_generic_call_recovers_losslessly() {
        let text = "%%start\nu32 result = core.wrap<$>(value, \"exact\");\nu32 after = 1;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(!result.is_valid());
        assert_eq!(result.reconstruct(), text);
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Error));
        assert!(result
            .errors
            .iter()
            .any(|error| { error.span.start <= text.find("core.wrap").expect("call") as u32 }));
    }

    #[test]
    fn unsafe_block_is_structured_and_lossless() {
        let text = "%%start\nunit() main = fn {\n\tunsafe {\n\t\tenv.read();\n\t}\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let unsafe_node = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Unsafe)
            .expect("unsafe expression");
        assert!(unsafe_node
            .children()
            .any(|node| node.kind() == SyntaxKind::Block));
        assert_eq!(byte_span(&unsafe_node), ByteSpan::new(28, 53));
    }

    #[test]
    fn unsafe_helper_preserves_unterminated_final_expression() {
        let text = "%%start\ni32(i32, *?Iovec, *?u32) fd_write_once = fn(\n\tdescriptor,\n\tiovec_address,\n\tbyte_count_address\n) {\n\tunsafe {\n\t\twasi.fd_write(descriptor, iovec_address, 1, byte_count_address)\n\t}\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let block = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Block)
            .expect("unsafe helper block");
        assert_eq!(
            block.children().map(|node| node.kind()).collect::<Vec<_>>(),
            vec![SyntaxKind::BlockItem]
        );
        let block_item = block.children().next().expect("unsafe helper block item");
        let expression = block_item
            .children()
            .find(|node| node.kind() == SyntaxKind::Expression)
            .expect("unsafe block item expression");
        let unsafe_node = expression
            .children()
            .find(|node| node.kind() == SyntaxKind::Unsafe)
            .expect("nested unsafe expression");
        let unsafe_start = text.find("unsafe {").expect("unsafe block") as u32;
        let unsafe_end = text.find("\n\t}\n};").expect("unsafe close") as u32 + 4;
        assert_eq!(
            byte_span(&block_item),
            ByteSpan::new(unsafe_start, unsafe_end)
        );
        assert_eq!(byte_span(&expression), byte_span(&unsafe_node));
        let output_list = unsafe_node
            .children()
            .find_map(|node| {
                (node.kind() == SyntaxKind::Block).then(|| {
                    node.descendants()
                        .find(|descendant| descendant.kind() == SyntaxKind::OutputList)
                        .expect("unsafe helper output list")
                })
            })
            .expect("unsafe helper unsafe block");
        assert_eq!(
            output_list
                .children()
                .filter(|node| node.kind() == SyntaxKind::Expression)
                .map(|node| node.text().to_string().trim().to_owned())
                .collect::<Vec<_>>(),
            vec!["wasi.fd_write(descriptor, iovec_address, 1, byte_count_address)"]
        );
    }

    #[test]
    fn empty_blocks_and_struct_literals_are_lossless_nodes() {
        let text = "%%start\nstruct Empty {}\nEmpty value = {};\nunit() empty = fn {};\nunit() example = fn { if (true) { } else {\r\n\t}; if (false) {}; unsafe {}; };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);

        let empty = result.root.descendants().filter_map(|node| {
            (matches!(node.kind(), SyntaxKind::Block | SyntaxKind::StructLiteral)
                && node.children().next().is_none()).then_some(node)
        }).map(|node| {
            let span = byte_span(&node);
            assert_eq!(&text[span.start as usize..span.end as usize], node.text().to_string());
            (node.kind(), node.text().to_string())
        }).collect::<Vec<_>>();
        assert_eq!(empty, [
            (SyntaxKind::StructLiteral, "{}".to_owned()),
            (SyntaxKind::Block, "{}".to_owned()),
            (SyntaxKind::Block, "{ }".to_owned()),
            (SyntaxKind::Block, "{\r\n\t}".to_owned()),
            (SyntaxKind::Block, "{}".to_owned()),
            (SyntaxKind::Block, "{}".to_owned()),
        ]);
    }

    #[test]
    fn unit_if_is_structured_lossless_and_span_exact() {
        let text = "%%start\nunit() main = fn {\n\tif (true) {\n\t\tprint();\n\t}\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let conditional = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::UnitIfExpr)
            .expect("unit if expression");
        assert_eq!(conditional.text(), "if (true) {\n\t\tprint();\n\t}");
        assert_eq!(byte_span(&conditional), ByteSpan::new(28, 53));
    }

    #[test]
    fn nested_unit_conditionals_preserve_ordinary_named_calls() {
        let depth = 20;
        let mut body = "if(1);".to_owned();
        for _ in 0..depth {
            body = format!("if (true) {{ {body} }}\nwhile(2);");
        }
        let text = format!("%%start\nunit() main = fn {{\n{body}\n}};\n%%end");
        let result = parse(identity(), text.clone(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::UnitIfExpr)
                .count(),
            depth
        );
        let calls = result
            .root
            .descendants()
            .filter(|node| node.kind() == SyntaxKind::Call)
            .map(|node| node.text().to_string())
            .collect::<Vec<_>>();
        assert_eq!(calls.first().map(String::as_str), Some("if(1)"));
        assert_eq!(calls.len(), depth + 1);
        assert!(calls[1..].iter().all(|call| call == "while(2)"));
    }

    #[test]
    fn conditional_else_keeps_trivia_and_failed_else_recovers() {
        let text = "%%start\nunit() f = fn {\nif (true) {} # note: before else\nelse {};\nif (true) {} # note: before next\nif(1);\n};\n%%end";
        let result = parse(identity(), text.into(), &["note".to_owned()]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let conditionals = result
            .root
            .descendants()
            .filter(|node| matches!(node.kind(), SyntaxKind::IfExpr | SyntaxKind::UnitIfExpr))
            .map(|node| (node.kind(), node.text().to_string()))
            .collect::<Vec<_>>();
        assert_eq!(
            conditionals,
            vec![
                (
                    SyntaxKind::IfExpr,
                    "if (true) {} # note: before else\nelse {}".to_owned()
                ),
                (SyntaxKind::UnitIfExpr, "if (true) {}".to_owned())
            ]
        );

        let invalid = "%%start\nbroken = if (true) { 0 } else ;\nu8 kept = 1;\n%%end";
        let recovered = parse(identity(), invalid.into(), &[]);
        assert!(!recovered.is_valid());
        assert_eq!(recovered.reconstruct(), invalid);
        assert!(recovered.root.descendants().any(|node| {
            node.kind() == SyntaxKind::BindingDecl && node.text().to_string().contains("kept")
        }));
    }

    #[test]
    fn qualified_member_read_and_assignment_are_structural_and_lossless() {
        let text = "%%start\nmath = namespace app \"src/math.w\";\ni32 result = math.value;\nmath.value = result;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid());
        assert_eq!(result.reconstruct(), text);
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::QualifiedMember));
        let assignment = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Assignment)
            .expect("qualified assignment");
        assert_eq!(byte_span(&assignment), ByteSpan::new(68, 87));
        assert!(assignment.descendants().any(|node| {
            node.kind() == SyntaxKind::AssignmentTarget
                && node
                    .children()
                    .any(|child| child.kind() == SyntaxKind::QualifiedMember)
        }));
    }

    #[test]
    fn accepts_lossless_wasi_fd_write_declaration_and_utf8_calls() {
        let text = "%%start\nwasi = extern wasm \"wasi_snapshot_preview1\" { i32(i32, i32) fd_write; };\ni32 out = wasi.fd_write(1, \"Olá\\n\");\ni32 err = wasi.fd_write(2, \"erro\\n\");\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert!(!result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::RawPointerType));
        assert!(!result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Unsafe));
        assert!(result
            .root
            .descendants_with_tokens()
            .any(|element| element.kind() == SyntaxKind::String));
    }

    #[test]
    fn fallible_allocation_has_an_exact_operator_node() {
        let text = "%%start\n$heap u8[] values =? [1, 2];\nu8[] ordinary = [3, 4];\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let bindings: Vec<_> = result.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::BindingDecl)
            .collect();
        assert_eq!(bindings.len(), 2);
        let mode = bindings[0].children_with_tokens().find(|element| element.kind() == SyntaxKind::FallibleAllocationOperator);
        assert_eq!(mode.map(|element| element.to_string()).as_deref(), Some("=?"));
        assert!(bindings[1].children_with_tokens().all(|element| element.kind() != SyntaxKind::FallibleAllocationOperator));
    }

    #[test]
    fn qualified_struct_field_is_lossless_and_distinct_from_siblings() {
        let text = "%%start\nstruct Packet { u8[] owned; u8[] plain; }\nPacket packet = { $heap .owned = [1, 2], .plain = [3, 4], };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let fields: Vec<_> = result.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::StructLiteralField)
            .collect();
        assert_eq!(fields.len(), 2);
        let qualifier = fields[0].children()
            .find(|child| child.kind() == SyntaxKind::AllocatorQualifier)
            .expect("exact qualifier of first field");
        assert_eq!(qualifier.text(), "$heap");
        assert!(fields[1].children().all(|child| child.kind() != SyntaxKind::AllocatorQualifier));
    }

    #[test]
    fn raw_pointer_storage_declaration_does_not_contain_an_initializer() {
        let text = "%%start\n*?u8 storage;\nunsafe { storage = core.alloc(1, 1, core.global_region()); };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let binding = result.root.descendants()
            .find(|node| node.kind() == SyntaxKind::BindingDecl)
            .expect("authored declaration");
        assert!(binding.descendants().any(|node| node.kind() == SyntaxKind::RawPointerType));
        assert!(binding.descendants().all(|node| node.kind() != SyntaxKind::OutputList));
    }

    #[test]
    fn preserves_raw_pointer_type_structure_and_utf8_source() {
        let text = "%%start\nraw = extern wasm \"raw\" { unsafe *?u8(i32, *?u8) read; };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::RawPointerType)
                .count(),
            2
        );
    }

    #[test]
    fn checked_references_addresses_and_grouped_types_are_structural_and_lossless() {
        let text = "%%start\nstruct Record {\n\tu8 field;\n}\nu8 value = 0;\nu8[4] bytes = [0, 0, 0, 0];\n*u8 shared = &value;\n*!u8 mutable = &!value;\n*u8 field = &record.field;\n*u8[4] references = null;\n*(u8[4]) whole = &bytes;\n*!(u8[4]) mutable_whole = &!bytes;\nunsafe {\n\t*?u8 raw = &?value;\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);

        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::CheckedPointerType)
                .count(),
            6
        );
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::CheckedAddress)
                .count(),
            5
        );
        let array_of_references = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::TypeSpec && node.text() == "*u8[4]")
            .expect("array of references type");
        assert!(array_of_references
            .children()
            .any(|node| { node.kind() == SyntaxKind::CheckedPointerType && node.text() == "*u8" }));
        assert!(array_of_references
            .children()
            .any(|node| node.kind() == SyntaxKind::FixedArraySuffix));

        let reference_to_array = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::CheckedPointerType && node.text() == "*(u8[4])")
            .expect("reference to array type");
        let grouped = reference_to_array
            .children()
            .find(|node| node.kind() == SyntaxKind::ParenthesizedType)
            .expect("grouped array type");
        assert_eq!(grouped.text(), "(u8[4])");
        assert!(grouped
            .descendants()
            .any(|node| node.kind() == SyntaxKind::FixedArraySuffix));
    }

    #[test]
    fn parenthesized_checked_reborrows_preserve_place_structure_and_source() {
        let text = "%%start\n*!u8 parent = &!value;\n*u8 reader = &value;\n&!(*parent).field;\n&!(*parent);\n&(*reader);\n&( *reader );\n&!*parent;\n&*reader;\n(*reader);\n%%end";
        let source = identity();
        let result = parse(source.clone(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert_eq!(result.canonical_cst().source, source);
        let snapshot = result.canonical_cst().snapshot();
        let rebuilt = CanonicalCstRoot::from_snapshot(snapshot.clone());
        assert_eq!(rebuilt.snapshot(), snapshot);
        assert_eq!(rebuilt.root.text().to_string(), text);

        for (spelling, kind) in [
            ("&!(*parent).field", SyntaxKind::PlaceTarget),
            ("&!(*parent)", SyntaxKind::ParenthesizedDereferencePlace),
            ("&(*reader)", SyntaxKind::ParenthesizedDereferencePlace),
            ("&( *reader )", SyntaxKind::ParenthesizedDereferencePlace),
            ("&!*parent", SyntaxKind::PlaceTarget),
            ("&*reader", SyntaxKind::PlaceTarget),
        ] {
            let start = text.rfind(spelling).expect("address") as u32;
            let address = result
                .root
                .descendants()
                .find(|node| {
                    node.kind() == SyntaxKind::CheckedAddress
                        && byte_span(node) == ByteSpan::new(start, start + spelling.len() as u32)
                })
                .expect("checked address with exact span");
            let place = address
                .children()
                .find(|node| node.kind() == kind)
                .expect("place");
            assert_eq!(place.kind(), kind);
            assert!(place
                .descendants()
                .any(|node| node.kind() == SyntaxKind::Dereference));
            if spelling == "&!(*parent).field" {
                assert!(place
                    .descendants()
                    .any(|node| node.kind() == SyntaxKind::DereferencedField));
            }
            if kind == SyntaxKind::ParenthesizedDereferencePlace {
                let place_start = start + spelling.find('(').expect("opening parenthesis") as u32;
                assert_eq!(
                    byte_span(&place),
                    ByteSpan::new(place_start, start + spelling.len() as u32)
                );
                let tokens: Vec<_> = place
                    .descendants_with_tokens()
                    .filter_map(|element| element.into_token())
                    .map(|token| token.text().to_string())
                    .collect();
                assert_eq!(tokens.first().map(String::as_str), Some("("));
                assert_eq!(tokens.last().map(String::as_str), Some(")"));
                assert_eq!(tokens.concat(), &spelling[spelling.find('(').unwrap()..]);
            }
        }
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Parenthesized
                && node.text().to_string() == "(*reader)"));
    }

    #[test]
    fn value_field_reads_keep_call_and_place_shapes() {
        let text = "%%start\nmake(2);\nmake(42).value;\n(make(42)).value;\nitem.value;\n(*ptr).value;\n%%end";
        let parsed = parse(identity(), text.into(), &[]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        let nodes = parsed.root.descendants().filter(|node| node.kind() == SyntaxKind::ValueField)
            .collect::<Vec<_>>();
        assert_eq!(nodes.len(), 2);
        for (node, receiver) in nodes.iter().zip([SyntaxKind::Call, SyntaxKind::Parenthesized]) {
            assert_eq!(node.children().next().unwrap().kind(), receiver);
            assert!(node.children_with_tokens().any(|element|
                element.kind() == SyntaxKind::Identifier && element.to_string() == "value"));
        }
        for (kind, spelling) in [
            (SyntaxKind::Call, "make(2)"),
            (SyntaxKind::QualifiedMember, "item.value"),
            (SyntaxKind::DereferencedField, "(*ptr).value"),
        ] {
            assert!(parsed.root.descendants().any(|node| node.kind() == kind && node.text() == spelling));
        }
    }

    #[test]
    fn value_field_reads_keep_exact_trivia_and_receiver_boundaries() {
        let direct = "make (42) # note: direct\n . value";
        let grouped = "(make(42)) # note: grouped\r\n .value # note: index\n [1]";
        let arithmetic = "(*ptr + 1).field";
        let text = format!("%%start\n{direct};\n{grouped};\n{arithmetic};\n%%end");
        let parsed = parse(identity(), text.clone(), &["note".to_owned()]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        for (spelling, receiver, comment_count) in [
            (direct, "make (42)", 1),
            (grouped, "(make(42))", 2),
            (arithmetic, "(*ptr + 1)", 0),
        ] {
            let start = text.find(spelling).unwrap() as u32;
            let projection = parsed.root.descendants().find(|node| {
                node.kind() == SyntaxKind::ValueField
                    && byte_span(node) == ByteSpan::new(start, start + spelling.len() as u32)
            }).expect("lossless projection");
            let head = projection.children().next().expect("value receiver");
            assert_eq!(byte_span(&head), ByteSpan::new(start, start + receiver.len() as u32));
            assert_eq!(projection.descendants_with_tokens().filter(|element|
                element.kind() == SyntaxKind::TypedComment).count(), comment_count);
            assert!(!projection.descendants().any(|node| node.kind() == SyntaxKind::DereferencedField));
        }
    }

    #[test]
    fn value_field_indexing_preserves_direct_and_grouped_receivers() {
        for projection in ["make().bytes[first()][second()]", "(make()).bytes[first()][second()]"] {
            let text = format!("%%start\nu8 result = {projection};\n%%end");
            let parsed = parse(identity(), text.clone(), &[]);
            assert!(parsed.is_valid(), "{:?}", parsed.errors);
            assert_eq!(parsed.reconstruct(), text);
            let value = parsed.root.descendants().find(|node| node.kind() == SyntaxKind::ValueField)
                .expect("temporary field value");
            assert_eq!(value.text(), projection);
            let slots = value.children().filter(|node| node.kind() == SyntaxKind::IndexSuffix)
                .map(|node| node.text().to_string()).collect::<Vec<_>>();
            assert_eq!(slots, ["[first()]", "[second()]"]);
        }
    }

    #[test]
    fn value_field_temporaries_do_not_parse_as_places() {
        for statement in [
            "(make(42)).value = 5;",
            "(make(42)).value[1] = 5;",
            "&(make(42)).value;",
            "&!(make(42)).value;",
            "&?(make(42)).value[1];",
            "(*ptr + 1).field = 5;",
        ] {
            let text = format!("%%start\n{statement}\n%%end");
            let parsed = parse(identity(), text.clone(), &[]);
            assert_eq!(parsed.errors.len(), 1, "{statement}: {:?}", parsed.errors);
            assert_eq!(parsed.reconstruct(), text);
            assert!(!parsed.root.descendants().any(|node| node.kind() == SyntaxKind::ValueField));
        }
    }

    #[test]
    fn parenthesized_primaries_keep_field_index_and_trivia_boundaries() {
        let text = "%%start\n(*base) # note: outer\n + 1;\n(*base) # note: field\n . member # note: index\n [1] [2];\n(*base).member # note: trailing\n ;\n(*base).member[1] = 2;\n&!(*base).member[1];\n%%end";
        let parsed = parse(identity(), text.into(), &["note".to_owned()]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        for (spelling, outer, expected_children) in [
            (
                "(*base)",
                SyntaxKind::Parenthesized,
                &[SyntaxKind::Expression][..],
            ),
            (
                "(*base) # note: field\n . member # note: index\n [1] [2]",
                SyntaxKind::IndexedPlace,
                &[
                    SyntaxKind::DereferencedField,
                    SyntaxKind::IndexSuffix,
                    SyntaxKind::IndexSuffix,
                ],
            ),
            (
                "(*base).member",
                SyntaxKind::FieldAccess,
                &[SyntaxKind::DereferencedField],
            ),
        ] {
            let start = text.find(spelling).expect("spelling") as u32;
            let node = parsed
                .root
                .descendants()
                .find(|node| {
                    node.kind() == outer
                        && byte_span(node) == ByteSpan::new(start, start + spelling.len() as u32)
                })
                .expect("original primary kind and exact range");
            assert_eq!(
                node.children().map(|child| child.kind()).collect::<Vec<_>>(),
                expected_children
            );
        }
        assert!(parsed.root.descendants().any(|node| {
            node.kind() == SyntaxKind::AssignmentTarget
                && node.text() == "(*base).member[1] "
                && node.descendants().any(|suffix| {
                    suffix.kind() == SyntaxKind::IndexSuffix && suffix.text() == "[1]"
                })
        }));
        assert!(parsed.root.descendants().any(|node| {
            node.kind() == SyntaxKind::PlaceTarget && node.text() == "(*base).member[1]"
        }));
    }

    #[test]
    fn incomplete_parenthesized_suffixes_restore_recovery_boundary() {
        for suffix in [".", ".member[", ".member[1]["] {
            let text = format!("%%start\n(*base){suffix};\nu8 kept = 1;\n%%end");
            let parsed = parse(identity(), text.clone(), &[]);
            assert!(!parsed.is_valid());
            assert_eq!(parsed.reconstruct(), text);
            assert!(parsed.root.descendants().any(|node| {
                node.kind() == SyntaxKind::BindingDecl && node.text() == "u8 kept = 1;"
            }));
        }
    }

    #[test]
    fn malformed_parenthesized_checked_reborrows_recover_losslessly() {
        for spelling in [
            "&!(*parent",
            "&(*reader",
            "^&(*reader)",
            "&^(*reader)",
            "&(parent + 1)",
            "&?(*reader)",
        ] {
            let text = format!("%%start\n{spelling};\n%%end");
            let result = parse(identity(), text.clone(), &[]);
            assert!(!result.is_valid(), "{spelling}");
            assert_eq!(result.reconstruct(), text);
        }
    }

    #[test]
    fn checked_reborrow_keeps_parenthesized_comments_and_byte_spans() {
        let text = "%%start\n&!(# INTENT: Inside the reborrow.\n\t*parent );\n%%end";
        let result = parse(identity(), text.into(), &["INTENT".into()]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let address = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::CheckedAddress)
            .expect("checked reborrow");
        let start = text.find("&!(").unwrap() as u32;
        assert_eq!(
            byte_span(&address),
            ByteSpan::new(start, text.find(");").unwrap() as u32 + 1)
        );
        let place = address
            .children()
            .find(|node| node.kind() == SyntaxKind::ParenthesizedDereferencePlace)
            .expect("parenthesized dereference");
        assert_eq!(byte_span(&place).start, start + 2);
        let tokens: Vec<_> = place
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .collect();
        assert!(tokens
            .iter()
            .any(|token| token.kind() == SyntaxKind::TypedComment
                && token.text() == "# INTENT: Inside the reborrow."));
        assert!(tokens
            .iter()
            .any(|token| token.kind() == SyntaxKind::Indentation && token.text() == "\t"));
        assert_eq!(
            tokens.iter().map(|token| token.text()).collect::<String>(),
            place.text().to_string()
        );
    }

    #[test]
    fn accepts_indexed_checked_address_formation() {
        let result = parse(
            identity(),
            "%%start\nu8[4] bytes = [1, 2, 3, 4];\n*u8 reference = &bytes[0];\n%%end".into(),
            &[],
        );
        assert!(result.is_valid(), "{:?}", result.errors);
    }

    #[test]
    fn checked_dereference_reads_are_structural_and_lossless() {
        let text = "%%start\nstruct Record {\n\tu32 value;\n}\nu32 value = 1;\nRecord item = { .value = 2; };\n*u32 shared = &value;\n*!Record mutable = &!item;\nu32 read = *shared;\nu32 field = (*mutable).value;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::Dereference)
                .count(),
            2
        );
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::DereferencedField));
    }

    #[test]
    fn local_binding_assignment_and_ordinary_while_call_are_structural() {
        let text = "%%start\ni32(i32) while = fn(start) {\n\ti32 value = start;\n\tvalue = value + 1;\n\tvalue\n};\ni32 result = while(2);\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        for kind in [
            SyntaxKind::LocalBinding,
            SyntaxKind::Assignment,
            SyntaxKind::Call,
        ] {
            assert!(result.root.descendants().any(|node| node.kind() == kind));
        }
        let call = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Call)
            .unwrap();
        assert_eq!(call.text().to_string(), "while(2)");
        assert_eq!(WosyLanguage::kind_to_raw(SyntaxKind::LocalBinding).0, 39);
        assert_eq!(WosyLanguage::kind_to_raw(SyntaxKind::Assignment).0, 41);
        assert_eq!(
            WosyLanguage::kind_from_raw(rowan::SyntaxKind(41)),
            SyntaxKind::Assignment
        );
        assert!(serde_json::from_str::<SyntaxKind>(r#""While""#).is_err());
    }

    #[test]
    fn retired_while_block_form_is_rejected_losslessly() {
        for text in [
            "%%start\nunit() repeat = fn { while (true) {} };\n%%end",
            "%%start\nunit() repeat = fn { while (true) {}; };\n%%end",
        ] {
            let result = parse(identity(), text.into(), &[]);
            assert!(!result.is_valid());
            assert_eq!(result.reconstruct(), text);
            let start = text.find("while").unwrap() as u32;
            assert!(result.errors.iter().any(|error| {
                error.span.start <= start && error.span.end > start
            }));
        }
    }

    #[test]
    fn final_output_list_preserves_order_and_spans() {
        let text = "%%start\n(i32, i32)(i32) pair = fn(value) {\n\tprint(value);\n\tvalue, value + 1\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);

        let final_list = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::FinalOutputList)
            .expect("final output list");
        let start = text.find("value, value + 1").expect("final list") as u32;
        let end = text.find("\n};").expect("function close") as u32 + 1;
        assert_eq!(byte_span(&final_list), ByteSpan::new(start, end));
        let output_list = final_list
            .children()
            .find(|node| node.kind() == SyntaxKind::OutputList)
            .expect("output list child");
        assert_eq!(
            output_list
                .children()
                .filter(|node| node.kind() == SyntaxKind::Expression)
                .map(|node| node.text().to_string().trim().to_owned())
                .collect::<Vec<_>>(),
            vec!["value", "value + 1"]
        );
        assert_eq!(
            output_list
                .children()
                .filter(|node| node.kind() == SyntaxKind::Expression)
                .map(|node| byte_span(&node))
                .collect::<Vec<_>>(),
            vec![
                ByteSpan::new(start, start + 5),
                ByteSpan::new(start + 7, end)
            ]
        );
        assert_eq!(byte_span(&output_list), byte_span(&final_list));
    }

    #[test]
    fn conditional_followed_by_comma_is_an_ordered_final_expression() {
        let text = "%%start\n(u8, u8)(bool) pair = fn(flag) { if (flag) { 1 } else { 2 }, 3 };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let body = result.root.descendants().find(|node| node.kind() == SyntaxKind::Block)
            .expect("callable body");
        let list = body.children().find(|node| node.kind() == SyntaxKind::FinalOutputList)
            .expect("body output list");
        let list = list.children().find(|node| node.kind() == SyntaxKind::OutputList)
            .expect("ordered outputs");
        assert_eq!(list.children().filter(|node| node.kind() == SyntaxKind::Expression)
            .map(|node| node.text().to_string().trim().to_owned()).collect::<Vec<_>>(),
            vec!["if (flag) { 1 } else { 2 }", "3"]);
    }

    #[test]
    fn final_single_expression_and_terminated_items_keep_distinct_forms() {
        let single = "%%start\ni32() one = fn {\n\t1\n};\n%%end";
        let single_result = parse(identity(), single.into(), &[]);
        assert!(single_result.is_valid(), "{:?}", single_result.errors);
        assert_eq!(
            single_result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::FinalOutputList)
                .count(),
            1
        );

        let terminated = "%%start\nunit() many = fn {\n\tprint();\n\tlog();\n};\n%%end";
        let terminated_result = parse(identity(), terminated.into(), &[]);
        assert!(
            terminated_result.is_valid(),
            "{:?}",
            terminated_result.errors
        );
        assert_eq!(
            terminated_result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::FinalOutputList)
                .count(),
            0
        );
        assert_eq!(
            terminated_result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::BlockItem)
                .count(),
            2
        );
    }

    #[test]
    fn unterminated_control_flow_precedes_final_output_list() {
        let text = "%%start\ni32(i32, i32) f = fn(input) {\n\tif (input < 2) {\n\t\tinput = input + 1;\n\t}\n\tif (input == 2) {\n\t\tinput;\n\t} else {\n\t\tinput;\n\t}\n\tinput, input + 1\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);

        let function = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::FunctionDecl)
            .expect("function declaration");
        let block = function
            .children()
            .find(|node| node.kind() == SyntaxKind::Block)
            .expect("function block");
        assert_eq!(
            block.children().map(|node| node.kind()).collect::<Vec<_>>(),
            vec![
                SyntaxKind::BlockItem,
                SyntaxKind::BlockItem,
                SyntaxKind::FinalOutputList,
            ]
        );

        let final_list = block
            .children()
            .find(|node| node.kind() == SyntaxKind::FinalOutputList)
            .expect("final output list");
        let start = text.find("input, input + 1").expect("final list") as u32;
        let end = text.find("\n};").expect("function close") as u32 + 1;
        assert_eq!(byte_span(&final_list), ByteSpan::new(start, end));
        assert_eq!(
            final_list
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::Expression)
                .map(|node| node.text().to_string().trim().to_owned())
                .collect::<Vec<_>>(),
            vec!["input", "input + 1"]
        );
    }

    #[test]
    fn direct_block_conditionals_keep_wrappers_and_delimiter_trivia() {
        let text = "%%start\nunit() f = fn {\n\tif (true) { 1; } # doc: statement\n\tif (false) { 2; }  ;\n\tif (true) { if (false) { 3 } else { 4 } } else { 5 } # doc: tail\n};\n%%end";
        let result = parse(identity(), text.into(), &["doc".into()]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let block = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::Block)
            .unwrap();
        let entries: Vec<_> = block.children().collect();
        assert_eq!(
            entries.iter().map(CstNode::kind).collect::<Vec<_>>(),
            [SyntaxKind::BlockItem, SyntaxKind::BlockItem, SyntaxKind::FinalOutputList]
        );
        let expression = |node: &CstNode| node.children().next().unwrap();
        assert_eq!(expression(&entries[0]).kind(), SyntaxKind::Expression);
        assert!(
            expression(&entries[0]).text().to_string().contains("# doc: statement")
        );
        assert_eq!(expression(&entries[1]).text().to_string(), "if (false) { 2; }");
        assert_eq!(entries[1].text().to_string(), "if (false) { 2; }  ;");
        let outputs = expression(&entries[2]);
        assert_eq!(outputs.kind(), SyntaxKind::OutputList);
        assert_eq!(expression(&outputs).kind(), SyntaxKind::Expression);
        assert_eq!(
            entries[2].text().to_string(),
            "if (true) { if (false) { 3 } else { 4 } } else { 5 } # doc: tail\n"
        );
        assert_eq!(outputs.text().to_string(), entries[2].text().to_string());
        assert_eq!(
            expression(&outputs).text().to_string(),
            "if (true) { if (false) { 3 } else { 4 } } else { 5 }"
        );
        assert_eq!(result.comments.len(), 2);
    }

    #[test]
    fn direct_conditional_fallback_and_ordered_multi_output_are_unchanged() {
        let text = "%%start\ni32(i32) if = fn(input) { input };\n(i32, i32)() f = fn {\n\tif(1);\n\tif(2),\n\tif (true) { 3 } else { 4 }\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let block = result
            .root
            .descendants()
            .filter(|node| node.kind() == SyntaxKind::FunctionDecl)
            .nth(1)
            .unwrap()
            .children()
            .find(|node| node.kind() == SyntaxKind::Block)
            .unwrap();
        assert_eq!(
            block.children().map(|entry| entry.kind()).collect::<Vec<_>>(),
            [SyntaxKind::BlockItem, SyntaxKind::FinalOutputList]
        );
        let outputs = block
            .children()
            .find(|entry| entry.kind() == SyntaxKind::FinalOutputList)
            .unwrap()
            .children()
            .next()
            .unwrap();
        assert_eq!(
            outputs
                .children()
                .map(|node| node.children().next().unwrap().kind())
                .collect::<Vec<_>>(),
            [SyntaxKind::Primary, SyntaxKind::IfExpr]
        );
        assert!(outputs
            .descendants()
            .any(|node| node.kind() == SyntaxKind::Call && node.text() == "if(2)"));
    }

    #[test]
    fn nested_direct_conditions_keep_identifier_calls_in_their_tails() {
        let text = "%%start\ni32(i32) if = fn(input) { input };\ni32() f = fn { if (true) { if (false) { if(2) } else { if(3) } } else { if(4) } };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let tail_calls = result
            .root
            .descendants()
            .filter(|node| node.kind() == SyntaxKind::Call)
            .map(|node| node.text().to_string())
            .collect::<Vec<_>>();
        assert_eq!(tail_calls, ["if(2)", "if(3)", "if(4)"]);
    }

    #[test]
    fn direct_conditional_does_not_widen_malformed_block_recovery() {
        for text in [
            "%%start\ni32() f = fn { if (true) { 1 } else { };\n%%end",
        ] {
            let result = parse(identity(), text.into(), &[]);
            assert!(!result.is_valid());
            assert_eq!(result.reconstruct(), text);
            assert_eq!(result.errors.len(), 1);
            assert_eq!(
                result.errors[0].span,
                ByteSpan::new(
                    "%%start\n".len() as u32,
                    (text.rfind(';').unwrap() + 1) as u32,
                )
            );
            assert_eq!(
                result.errors[0].message,
                "source does not match the base grammar"
            );
            assert!(!result
                .root
                .descendants()
                .any(|node| node.kind() == SyntaxKind::FunctionDecl));
        }
    }

    #[test]
    fn compound_assignment_keeps_one_place_one_operand_and_exact_operator() {
        let text = "%%start\nu8 old = (items[next()] += 3);\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let node = result.root.descendants().find(|node| node.kind() == SyntaxKind::Assignment).unwrap();
        let targets = node.children().find(|node| node.kind() == SyntaxKind::AssignmentTargets).unwrap();
        let operand = node.children().find(|node| node.kind() == SyntaxKind::OutputList).unwrap();
        assert_eq!(targets.text().to_string().trim(), "items[next()]");
        assert_eq!(operand.text().to_string().trim(), "3");
        let ops: Vec<_> = node.descendants_with_tokens().filter(|element| {
            element.kind() == SyntaxKind::CompoundAssignmentOperator
        }).collect();
        assert!(!ops.is_empty());
        assert!(ops.iter().all(|op| op.to_string() == "+="));
    }

    #[test]
    fn nested_function_and_literal_are_distinct_lossless_occurrences() {
        let text = "%%start\ni32(i32) twice = fn(amount) {\n\ti32(i32) add = fn(value) { value + amount };\n\tevaluate(fn(other) { add(other) })\n};\n%%end";
        let parsed = parse(identity(), text.into(), &[]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        let functions = parsed.root.descendants().filter(|n| n.kind() == SyntaxKind::FunctionDecl)
            .collect::<Vec<_>>();
        assert_eq!(functions.len(), 2);
        assert_eq!(functions[1].text().to_string(), "i32(i32) add = fn(value) { value + amount };");
        let literal = parsed.root.descendants().find(|n| n.kind() == SyntaxKind::CallableLiteral).unwrap();
        assert_eq!(literal.text().to_string(), "fn(other) { add(other) }");
        let span = byte_span(&literal);
        assert_eq!(&text[span.start as usize..span.end as usize], literal.text().to_string());
    }

    #[test]
    fn generated_callable_array_and_indexed_invocation_are_lossless() {
        let text = r#"%%start
u64 count = 5;
u64()[] operations = [fn(index) { fn() { index } }; count];
u64 answer = operations[3]();
%%end"#;
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let generator = result.root.descendants()
            .find(|node| node.kind() == SyntaxKind::GeneratedArrayLiteral).unwrap();
        let operands = generator.children().filter(|node| node.kind() == SyntaxKind::Expression)
            .map(|node| node.text().to_string()).collect::<Vec<_>>();
        assert_eq!(operands, ["fn(index) { fn() { index } }", "count"]);
        let call = result.root.descendants()
            .find(|node| node.kind() == SyntaxKind::IndexedCall).unwrap();
        assert_eq!(call.text().to_string(), "operations[3]()");
    }

    #[test]
    fn ignored_callable_parameters_are_lossless_and_positional() {
        let text = "%%start\nu64(u64, u64, u64) pick = fn(_, _value, _) { _value };\n%%end";
        let parsed = parse(identity(), text.into(), &[]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        let observed = parsed.root.descendants_with_tokens()
            .filter(|element| element.kind() == SyntaxKind::IgnoredCallableParameter)
            .collect::<Vec<_>>();
        assert_eq!(observed.len(), 2);
        assert!(observed.iter().all(|item| item.to_string() == "_"));
    }

    #[test]
    fn top_level_executable_items_are_structural_and_ordered() {
        let text = "%%start\ni32 value = 0;\nvalue = 1;\nvalue;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        let items: Vec<_> = result
            .root
            .descendants()
            .filter(|node| node.kind() == SyntaxKind::TopLevelItem)
            .collect();
        assert_eq!(items.len(), 2);
        assert_eq!(items[0].text(), "value = 1;");
        assert_eq!(items[1].text(), "value;");
        assert!(byte_span(&items[0]).start < byte_span(&items[1]).start);
    }

    #[test]
    fn structured_values_and_raw_addresses_are_lossless() {
        let text = "%%start\nstruct WasiIovec {\n\t*?u8 buf;\n\tu32 len;\n}\n\nWasiIovec item = {\n\t.buf = null;\n\t.len = 0;\n};\n\nunsafe {\n\t*?WasiIovec address = &?item;\n\t*?u8 bytes = (*address).buf;\n\titem.len = 4;\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);

        let struct_decl = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::StructDecl)
            .expect("struct declaration");
        assert_eq!(byte_span(&struct_decl), ByteSpan::new(8, 49));
        let fields: Vec<_> = struct_decl
            .children()
            .filter(|node| node.kind() == SyntaxKind::StructField)
            .map(|node| node.text().to_string())
            .collect();
        assert_eq!(fields, vec!["*?u8 buf;", "u32 len;"]);
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::StructLiteral));
        assert_eq!(
            result
                .root
                .descendants()
                .filter(|node| node.kind() == SyntaxKind::StructLiteralField)
                .count(),
            2
        );
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::DereferencedField));
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::RawAddress));
        assert!(result
            .root
            .descendants()
            .any(|node| node.kind() == SyntaxKind::AssignmentTarget));
    }

    #[test]
    fn designated_struct_fields_accept_base_spec_delimiters() {
        for initializer in ["{ .first = 1, .second = 2, }", "{ .first = 1, .second = 2 }"] {
            let text = format!("%%start\nstruct Row {{ u32 first; u32 second; }}\nRow row = {initializer};\n%%end");
            let result = parse(identity(), text.clone().into(), &[]);
            assert!(result.is_valid(), "{:?}", result.errors);
            assert_eq!(result.reconstruct(), text);
            let literal = result.root.descendants()
                .find(|node| node.kind() == SyntaxKind::StructLiteral).unwrap();
            assert_eq!(literal.children()
                .filter(|node| node.kind() == SyntaxKind::StructLiteralField).count(), 2);
        }

        let missing_separator = "%%start\nRow row = { .first = 1 .second = 2 };\n%%end";
        assert!(!parse(identity(), missing_separator.into(), &[]).is_valid());
    }

    #[test]
    fn enum_construction_distinguishes_local_and_qualified_variant_names() {
        let text = "%%start
 Result a = Result::ok(1);
 other.Result b = other.Result::err(2, 3);
%%end";
        let parsed = parse(identity(), text.into(), &[]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        assert_eq!(parsed.reconstruct(), text);
        let arguments: Vec<_> = parsed.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::EnumConstructor)
            .map(|node| node.children().filter(|child| child.kind() == SyntaxKind::Expression).count())
            .collect();
        assert_eq!(arguments, [1, 2]);
    }

    #[test]
    fn match_cst_preserves_scrutinee_and_arm_bindings() {
        let text = "%%start
 i32 answer = match (&!value) { empty { 0 } data(x, y) { *x } };
%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let matched = result.root.descendants()
            .find(|node| node.kind() == SyntaxKind::MatchExpr).unwrap();
        assert!(matched.children().any(|node| node.kind() == SyntaxKind::Expression));
        let arms = matched.children().filter(|node| node.kind() == SyntaxKind::MatchArm)
            .collect::<Vec<_>>();
        assert_eq!(arms.len(), 2);
        assert!(arms[1].children().any(|node| node.kind() == SyntaxKind::Parameters));
    }

    #[test]
    fn enum_variant_payloads_preserve_order_without_affecting_empty_variants() {
        let text = "%%start\n enum Result { empty; value(i32, std.utf8); }\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let payloads = result.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::EnumPayload).collect::<Vec<_>>();
        assert_eq!(payloads.len(), 1);
        let types = payloads[0].children()
            .filter(|node| node.kind() == SyntaxKind::TypeSpec)
            .map(|node| node.text().to_string().trim().to_owned()).collect::<Vec<_>>();
        assert_eq!(types, ["i32", "std.utf8"]);
    }

    #[test]
    fn aggregate_copy_modifiers_have_canonical_spans() {
        let text = "%%start\nstruct copy Point { i32 x; }\nenum copy Status { ok; }\nstruct Copycat { i32 x; }\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let modifiers = result
            .root
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .filter(|token| token.kind() == SyntaxKind::CopyModifier)
            .collect::<Vec<_>>();
        assert_eq!(modifiers.len(), 2);
        for (index, modifier) in modifiers.iter().enumerate() {
            let start = text.match_indices("copy").nth(index).unwrap().0 as u32;
            assert_eq!(
                ByteSpan::new(
                    modifier.text_range().start().into(),
                    modifier.text_range().end().into()
                ),
                ByteSpan::new(start, start + 4)
            );
            assert_eq!(
                modifier.parent().unwrap().kind(),
                if index == 0 {
                    SyntaxKind::StructDecl
                } else {
                    SyntaxKind::EnumDecl
                }
            );
        }
    }

    #[test]
    fn runtime_declaration_keeps_typed_element_shape_and_its_outer_extent() {
        let text = "%%start\n*?i32[count] addresses;\ni32[2][count] matrix;\nmodule.Item[count] records;\nu32[3] values;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let receivers = result.root.descendants()
            .filter(|node| node.kind() == SyntaxKind::Receiver)
            .collect::<Vec<_>>();
        assert_eq!(receivers.len(), 4);
        for (receiver, ty, extent) in [
            (&receivers[0], "*?i32", "count"),
            (&receivers[1], "i32[2]", "count"),
            (&receivers[2], "module.Item", "count"),
            (&receivers[3], "u32", "3"),
        ] {
            assert_eq!(receiver.children().find(|n| n.kind() == SyntaxKind::TypeSpec).unwrap().text().to_string().trim(), ty);
            assert_eq!(receiver.children().find(|n| n.kind() == SyntaxKind::Expression).unwrap().text().to_string().trim(), extent);
        }
    }

    #[test]
    fn typed_multiple_output_receivers_are_structural_and_lossless() {
        let text = "%%start\nunsafe {\n\ti32 first, i32 second = pair();\n};\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let receiver_list = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::ReceiverList)
            .expect("receiver list");
        assert_eq!(
            receiver_list
                .children()
                .filter(|node| node.kind() == SyntaxKind::Receiver)
                .count(),
            2
        );
        let output_list = result
            .root
            .descendants()
            .find(|node| node.kind() == SyntaxKind::OutputList)
            .expect("output list");
        assert_eq!(byte_span(&output_list), ByteSpan::new(42, 48));
    }

    #[test]
    fn integer_radix_spellings_are_lossless_and_span_exact() {
        let text = "%%start\ni128 value = 0xAB_CD + 0b1010_0011 + 0o7_1;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let integers = result
            .root
            .descendants_with_tokens()
            .filter_map(|element| match element {
                rowan::NodeOrToken::Token(token) if token.kind() == SyntaxKind::Integer => Some((
                    token.text().to_owned(),
                    byte_span(&token.parent().expect("integer parent")),
                )),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(integers.len(), 3);
        assert_eq!(integers[0].0, "0xAB_CD");
        assert_eq!(integers[1].0, "0b1010_0011");
        assert_eq!(integers[2].0, "0o7_1");
    }

    #[test]
    fn character_literals_are_structural_lossless_and_span_exact() {
        let text = "%%start\nchar value = '\\u{1F600}';\nchar newline = '\\n';\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let literals = result
            .root
            .descendants_with_tokens()
            .filter_map(|element| match element {
                rowan::NodeOrToken::Token(token) if token.kind() == SyntaxKind::Char => Some((
                    token.text().to_owned(),
                    byte_span(&token.parent().expect("parent")),
                )),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(literals[0].0, "'\\u{1F600}'");
        assert_eq!(literals[0].1, ByteSpan::new(21, 32));
        assert_eq!(literals[1].0, "'\\n'");
    }

    #[test]
    fn floating_literals_are_lossless_and_span_exact() {
        let text = "%%start\nf32 a = 1_2.3_4e-1_0;\nf64 b = 2E+3;\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let literals = result
            .root
            .descendants_with_tokens()
            .filter_map(|element| match element {
                rowan::NodeOrToken::Token(token) if token.kind() == SyntaxKind::Float => Some((
                    token.text().to_owned(),
                    byte_span(&token.parent().expect("parent")),
                )),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(literals[0].0, "1_2.3_4e-1_0");
        assert_eq!(literals[1].0, "2E+3");
        assert_eq!(literals[0].1, ByteSpan::new(16, 28));
        assert_eq!(literals[1].1, ByteSpan::new(38, 42));
    }
    #[test]
    fn compile_time_fragment_keeps_its_identifier_body_and_canonical_selector() {
        let text = "%%start\ni32 value = 1 + comptime schema_bundle { 42 };\n%%end";
        let result = parse(identity(), text.into(), &[]);
        assert!(result.is_valid(), "{:?}", result.errors);
        assert_eq!(result.reconstruct(), text);
        let syntax = result.root.descendants().find_map(|node| comptime_fragment_syntax(&node)).unwrap();
        assert_eq!(syntax.identifier.text(), "schema_bundle");
        assert_eq!(syntax.body.to_string(), "{ 42 }");
        assert!(result.canonical_cst().unique_executable_selector(syntax.span, SyntaxKind::ComptimeExpr).is_some());
    }

    #[test]
    fn executable_selectors_round_trip_across_annotated_sibling_fragments() {
        let text = "%%start\n#WHY: réviser\ni32 a = 1 + comptime left { 42 };\n#WHY: irmão\ni32 b = 2 + comptime right { 42 };\n%%end";
        let result = parse(identity(), text.into(), &["WHY".into()]);
        assert!(result.is_valid(), "{:?}", result.errors);
        let canonical = result.canonical_cst();
        let mut counts = std::collections::HashMap::new();
        for element in canonical.root.descendants_with_tokens() {
            let range = element.text_range();
            let span = ByteSpan::new(u32::from(range.start()), u32::from(range.end()));
            *counts.entry((element.kind(), span)).or_insert(0_usize) += 1;
        }
        assert_eq!(counts.keys().filter(|(kind, _)| *kind == SyntaxKind::ComptimeExpr).count(), 2);
        assert_eq!(counts.keys().filter(|(kind, _)| *kind == SyntaxKind::TypedComment).count(), 2);
        for ((kind, span), count) in counts {
            let selector = canonical.unique_executable_selector(span, kind);
            if count != 1 || kind == SyntaxKind::TypedComment {
                assert!(selector.is_none(), "{kind:?} {span:?}");
            } else {
                let path = selector.expect("each unique executable span has a selector");
                let (_, actual_kind, actual_span) = canonical.locate_executable_selector(&path).unwrap();
                assert_eq!((actual_kind, actual_span), (kind, span));
            }
        }
    }

}
