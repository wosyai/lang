//! Shared source-grounded variant regions for ordinary Build and authored proof.
//! The resolver owns enum identity and exhaustiveness; each consumer types the
//! selector operands for its own execution or proof semantics.
use super::{analysis_budget::charge_call_work, typecheck::{concrete_integer_literal, expression_span, integer_literal_fits_type, is_integer_type}, *};

pub(super) struct AuthoredMatch {
    selector: ScalarExpression,
    lexical_selector: Option<ScalarExpression>,
    arms: Vec<Arm>,
    span: ByteSpan,
}

struct Arm {
    variant: String,
    body: ScalarBlock,
    binders: Vec<(String, ByteSpan)>,
    span: ByteSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Payload {
    Literal(BigInt),
    Entry(String),
}

pub(super) struct MatchArm<'a> {
    #[cfg_attr(not(feature = "internal-checker"), allow(dead_code))]
    pub(super) tag: u32,
    pub(super) body: &'a ScalarBlock,
    pub(super) binders: Vec<(&'a str, &'a ScalarType)>,
    pub(super) binder_spans: Vec<ByteSpan>,
}

pub(super) type Selector<'a> = ResolvedSelector<'a, Payload>;
pub(super) type RuntimeSelector<'a> = ResolvedSelector<'a, (&'a ScalarExpression, &'a ScalarType)>;

pub(super) enum ResolvedSelector<'a, P> {
    Variant {
        #[cfg_attr(not(feature = "internal-checker"), allow(dead_code))]
        tag: u32,
        #[cfg_attr(not(feature = "internal-checker"), allow(dead_code))]
        payload: Vec<P>,
        span: ByteSpan,
    },
    If { condition: &'a ScalarExpression, then_branch: Box<ResolvedSelector<'a, P>>, else_branch: Box<ResolvedSelector<'a, P>> },
}

pub(super) struct ResolvedMatch<'a, P> {
    pub(super) enumeration: &'a ScalarEnum,
    pub(super) selector: ResolvedSelector<'a, P>,
    pub(super) arms: Vec<MatchArm<'a>>,
}

pub(super) struct MatchError {
    pub(super) span: ByteSpan,
    pub(super) message: &'static str,
    #[cfg_attr(not(feature = "internal-checker"), allow(dead_code))]
    pub(super) invalid: bool,
}

impl MatchError {
    fn invalid(span: ByteSpan, message: &'static str) -> Self { Self { span, message, invalid: true } }
    fn unsupported(span: ByteSpan, message: &'static str) -> Self { Self { span, message, invalid: false } }
    fn budget(span: ByteSpan) -> Self { Self::unsupported(span, "authored match exceeds static analysis limits") }
}

fn charge(work: &mut usize, cost: usize, span: ByteSpan) -> Result<(), MatchError> {
    charge_call_work(work, cost).ok_or_else(|| MatchError::budget(span))
}

impl AuthoredMatch {
    pub(super) fn prepare(node: &CstNode) -> Result<Self, MatchError> {
        Self::prepare_with_initializer(node, None)
    }

    pub(super) fn prepare_with_initializer(node: &CstNode, initializer: Option<CstNode>) -> Result<Self, MatchError> {
        let span = wosy_syntax::byte_span(node);
        let mut work = 0;
        charge(&mut work, u32::from(node.text_range().len()) as usize / 32 + 1, span)?;
        let mut pending = vec![node.clone()];
        if let Some(initializer) = &initializer {
            charge(&mut work, u32::from(initializer.text_range().len()) as usize / 32 + 1, span)?;
            pending.push(initializer.clone());
        }
        while let Some(node) = pending.pop() {
            for child in node.children() {
                charge(&mut work, 1, span)?;
                pending.push(child);
            }
        }
        let child = |node: &CstNode, kind| node.children().find(|child| child.kind() == kind)
            .ok_or_else(|| MatchError::invalid(wosy_syntax::byte_span(node), "incomplete authored match"));
        let authored_selector = derive_expression(&child(node, SyntaxKind::Expression)?);
        let (selector, lexical_selector) = match initializer {
            Some(initializer) => (derive_expression(&initializer), Some(authored_selector)),
            None => (authored_selector, None),
        };
        let mut arms = Vec::new();
        for node in node.children().filter(|node| matches!(node.kind(), SyntaxKind::ProofMatchArm | SyntaxKind::MatchArm)) {
            let span = wosy_syntax::byte_span(&node);
            let binders = node.children().find(|node| node.kind() == SyntaxKind::Parameters)
                .into_iter().flat_map(|parameters| parameters.children_with_tokens())
                .filter_map(|element| element.into_token())
                .filter(|token| token.kind() == SyntaxKind::Identifier)
                .map(|token| (token.text().to_owned(), super::token_span(&token))).collect::<Vec<_>>();
            let unique = binders.iter().map(|(name, _)| name).collect::<HashSet<_>>();
            if unique.len() != binders.len() {
                return Err(MatchError::invalid(span, "duplicate enum payload binder"));
            }
            let variant = direct_token(&node, SyntaxKind::Identifier)
                .ok_or_else(|| MatchError::invalid(span, "missing enum variant pattern"))?.text().to_owned();
            let body = derive_block(&child(&node, SyntaxKind::Block)?);
            arms.push(Arm { variant, body, binders, span });
        }
        Ok(Self { selector, lexical_selector, arms, span })
    }

    pub(super) fn lexical_selector(&self) -> Option<&ScalarExpression> {
        self.lexical_selector.as_ref()
    }

    pub(super) fn resolve<'a>(&'a self, source: &SourceIdentity, enums: &'a [ScalarEnum],
        inputs: &impl Fn(&str, &ScalarType) -> bool, work: &mut usize,
    ) -> Result<ResolvedMatch<'a, Payload>, MatchError> {
        self.resolve_region(source, enums, work, &|value, ty| {
            let span = expression_span(value);
            if !is_integer_type(ty) {
                return Err(MatchError::unsupported(span, "authored match supports integer payloads"));
            }
            if let ScalarExpression::Name { name, .. } = value {
                if !inputs(name, ty) {
                    return Err(MatchError::invalid(span, "payload input does not have the declared integer type"));
                }
                Ok(Payload::Entry(name.clone()))
            } else {
                let literal = concrete_integer_literal(value).ok_or_else(|| MatchError::unsupported(
                    span, "authored payload must be an integer literal or proof input"))?;
                if !integer_literal_fits_type(literal.as_ref(), ty) {
                    return Err(MatchError::invalid(span, "payload literal does not fit the declared integer type"));
                }
                Ok(Payload::Literal(literal.into_owned()))
            }
        })
    }

    pub(super) fn resolve_runtime<'a>(&'a self, source: &SourceIdentity, enums: &'a [ScalarEnum],
        work: &mut usize,
    ) -> Result<ResolvedMatch<'a, (&'a ScalarExpression, &'a ScalarType)>, MatchError> {
        self.resolve_region(source, enums, work, &|value, ty| Ok((value, ty)))
    }

    fn resolve_region<'a, P>(&'a self, source: &SourceIdentity, enums: &'a [ScalarEnum],
        work: &mut usize, map_payload: &impl Fn(&'a ScalarExpression, &'a ScalarType) -> Result<P, MatchError>,
    ) -> Result<ResolvedMatch<'a, P>, MatchError> {
        let mut resolver = Resolver { enums, source, enumeration: None, variants: HashMap::new(), work };
        let selector = resolver.resolve(&self.selector, map_payload)?;
        let enumeration = resolver.enumeration.ok_or_else(|| MatchError::unsupported(self.span,
            "authored match requires a resolved enum selector"))?;
        let mut tags = resolver.variants;
        charge(work, self.arms.len(), self.span)?;
        if self.arms.len() != enumeration.variants().len() {
            return Err(MatchError::invalid(self.span, "authored match must cover every enum variant exactly once"));
        }
        let mut arms = Vec::with_capacity(self.arms.len());
        for arm in &self.arms {
            let variant = tags.remove(arm.variant.as_str()).ok_or_else(|| MatchError::invalid(arm.span,
                "duplicate or unknown enum variant pattern"))?;
            charge(work, variant.payload.len(), arm.span)?;
            if variant.payload.len() != arm.binders.len() {
                let error = if variant.payload.is_empty() {
                    MatchError::unsupported(arm.span, "tag-only variant has no payload binder")
                } else { MatchError::invalid(arm.span, "variant pattern does not match the payload arity") };
                return Err(error);
            }
            let binders = arm.binders.iter().zip(&variant.payload).map(|((name, _), slot)| {
                if !is_integer_type(slot) {
                    return Err(MatchError::unsupported(arm.span, "authored match supports integer payloads"));
                }
                Ok((name.as_str(), slot))
            }).collect::<Result<_, _>>()?;
            arms.push(MatchArm { tag: variant.tag, body: &arm.body, binders, binder_spans: arm.binders.iter().map(|(_, span)| *span).collect() });
        }
        Ok(ResolvedMatch { selector, arms, enumeration })
    }
}

struct Resolver<'a, 'w> {
    enums: &'a [ScalarEnum],
    source: &'w SourceIdentity,
    enumeration: Option<&'a ScalarEnum>,
    variants: HashMap<&'a str, &'a ScalarEnumVariant>,
    work: &'w mut usize,
}

impl<'a> Resolver<'a, '_> {
    fn resolve<P>(&mut self, expression: &'a ScalarExpression,
        map_payload: &impl Fn(&'a ScalarExpression, &'a ScalarType) -> Result<P, MatchError>,
    ) -> Result<ResolvedSelector<'a, P>, MatchError> {
        fn output(block: &ScalarBlock) -> Result<&ScalarExpression, MatchError> {
            let invalid = || MatchError::unsupported(block.span, "authored selector branches must return only a variant");
            let ([ScalarBlockItem::Expression(value)], [false], [returned]) = (
                block.items.as_slice(), block.terminated_items.as_slice(), block.final_output_values.as_slice()
            ) else { return Err(invalid()); };
            if !block.final_expression(returned.position).is_some_and(|(result, _)| std::ptr::eq(value, result)) { return Err(invalid()); }
            Ok(value)
        }
        enum Step<'a> {
            Visit(&'a ScalarExpression),
            Else(&'a ScalarBlock),
            Build(&'a ScalarExpression),
        }
        let mut pending = vec![Step::Visit(expression)];
        let mut complete = Vec::new();
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(value) => {
                    let span = expression_span(value);
                    charge(self.work, 1, span)?;
                    if let ScalarExpression::If { condition, then_branch, else_branch, .. } = value {
                        pending.push(Step::Build(condition));
                        pending.push(Step::Else(else_branch));
                        pending.push(Step::Visit(output(then_branch)?));
                    } else {
                        complete.push(self.variant(value, span, map_payload)?);
                    }
                }
                Step::Else(block) => pending.push(Step::Visit(output(block)?)),
                Step::Build(condition) => {
                    let invalid = || MatchError::unsupported(expression_span(condition), "incomplete authored selector");
                    let else_branch = Box::new(complete.pop().ok_or_else(invalid)?);
                    let then_branch = Box::new(complete.pop().ok_or_else(invalid)?);
                    complete.push(ResolvedSelector::If { condition, then_branch, else_branch });
                }
            }
        }
        if complete.len() != 1 { return Err(MatchError::unsupported(expression_span(expression), "incomplete authored selector")); }
        complete.pop().ok_or_else(|| MatchError::unsupported(expression_span(expression), "incomplete authored selector"))
    }

    fn variant<P>(&mut self, expression: &'a ScalarExpression, span: ByteSpan,
        map_payload: &impl Fn(&'a ScalarExpression, &'a ScalarType) -> Result<P, MatchError>,
    ) -> Result<ResolvedSelector<'a, P>, MatchError> {
        let selected = match expression {
            ScalarExpression::Member { receiver, name, .. } => Some((receiver, name, &[][..])),
            ScalarExpression::EnumConstructor { enumeration, variant, arguments, .. } =>
                Some((enumeration, variant, arguments.as_slice())),
            ScalarExpression::Call { receiver: Some(receiver), name, type_arguments, arguments, .. }
                if type_arguments.is_empty() => Some((receiver, name, arguments.as_slice())),
            _ => None,
        };
        if let Some((receiver, name, arguments)) = selected {
            match self.enumeration {
                Some(enumeration) if enumeration.name == *receiver => {},
                Some(_) => return Err(MatchError::invalid(span, "authored match selector mixes enum declarations")),
                None => {
                    charge(self.work, self.enums.len(), span)?;
                    let mut declarations = self.enums.iter().filter(|enumeration| enumeration.name == *receiver);
                    let enumeration = declarations.next().ok_or_else(|| MatchError::unsupported(span,
                        "authored match selector must name a local enum variant"))?;
                    if declarations.next().is_some() || &enumeration.id.source != self.source {
                        return Err(MatchError::invalid(span, "ambiguous authored match enum declaration"));
                    }
                    self.enumeration = Some(enumeration);
                    charge(self.work, enumeration.variants().len(), span)?;
                    self.variants = enumeration.variants().iter()
                        .map(|variant| (variant.name.as_str(), variant)).collect();
                    if self.variants.len() != enumeration.variants().len() {
                        return Err(MatchError::invalid(span, "ambiguous enum variant declarations"));
                    }
                }
            };
            let selected = self.variants.get(name.as_str()).ok_or_else(|| MatchError::invalid(span, "unknown authored match selector variant"))?;
            charge(self.work, selected.payload.len().max(arguments.len()), span)?;
            if selected.payload.len() != arguments.len() {
                return Err(MatchError::invalid(span, "enum constructor does not match the payload arity"));
            }
            let payload = arguments.iter().zip(&selected.payload)
                .map(|(value, slot)| map_payload(value, slot)).collect::<Result<_, _>>()?;
            return Ok(ResolvedSelector::Variant { tag: selected.tag, payload, span });
        }
        Err(MatchError::unsupported(span, "authored match requires a local enum variant or conditional selector"))
    }
}
