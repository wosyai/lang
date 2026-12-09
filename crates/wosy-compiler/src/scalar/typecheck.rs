use super::inference::CheckedMember;
use super::*;
use std::borrow::Cow;

pub(super) struct ScalarProgramTyping<'a> {
    pub source: &'a SourceIdentity,
    pub structs: &'a [ScalarStruct],
    pub enums: &'a [ScalarEnum],
    pub target_layout: ScalarTargetLayout,
}

impl ScalarProgramTyping<'_> {
    fn local_utf8_id(&self) -> Option<&ScalarStructId> {
        if self.source.package != "std" {
            return None;
        }
        self.structs
            .iter()
            .find(|structure| structure.name == "utf8" && &structure.id.source == self.source)
            .map(|structure| &structure.id)
    }
}

type ProjectStructIndex = std::rc::Rc<std::cell::OnceCell<
    BTreeMap<std::rc::Rc<ScalarStructId>, (usize, usize)>,
>>;

pub(super) struct ScalarModuleTyping<'a> {
    pub source: &'a SourceIdentity,
    pub members: &'a BTreeMap<String, ScalarType>,
    pub inferred_storage: &'a InferredModuleStorage,
    pub namespace_bindings: &'a [ScalarNamespaceBinding],
    pub structs: &'a [ScalarStruct],
    pub enums: &'a [ScalarEnum],
    pub target_layout: ScalarTargetLayout,
    pub struct_index: ProjectStructIndex,
}

pub(super) fn split_module_typing(
    modules: &mut [ScalarModule],
) -> (Vec<ScalarModuleTyping<'_>>, Vec<&mut [ScalarItem]>) {
    let struct_index = ProjectStructIndex::default();
    modules
        .iter_mut()
        .map(|module| {
            (
                ScalarModuleTyping {
                    source: &module.source,
                    members: &module.members,
                    inferred_storage: &module.inferred_storage,
                    namespace_bindings: &module.namespace_bindings,
                    structs: &module.structs,
                    enums: &module.enums,
                    target_layout: module.target_layout,
                    struct_index: struct_index.clone(),
                },
                module.items.as_mut_slice(),
            )
        })
        .unzip()
}

impl<'a> ScalarModuleTyping<'a> {
    fn member_type(&self, name: &str) -> Option<&'a ScalarType> {
        self.members.get(name).or_else(|| {
            (!is_module_private_name(name)).then(|| self.inferred_storage.get(name))
                .flatten().map(|(_, ty)| ty)
        })
    }
}

#[cfg(test)]
mod callable_context_tests;
#[cfg(test)]
mod source_context_tests;
#[cfg(test)]
mod tail_conditional_tests;

pub(super) fn validate_module_type(
    source: &SourceIdentity,
    ty: &ScalarType,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    match ty {
        ScalarType::Named { span, .. } | ScalarType::Qualified { span, .. } => diagnostics.push(
            source_diagnostic(source, "B0003", "unknown scalar type", *span),
        ),
        ScalarType::Callable {
            outputs,
            parameters,
        } => {
            for output in &outputs.outputs {
                validate_module_type(source, &output.ty, output.span, diagnostics);
            }
            for parameter in parameters {
                validate_module_type(source, parameter, span, diagnostics);
            }
        }
        ScalarType::Unit
        | ScalarType::Bool
        | ScalarType::I8
        | ScalarType::I16
        | ScalarType::I32
        | ScalarType::I64
        | ScalarType::I128
        | ScalarType::U8
        | ScalarType::U16
        | ScalarType::U32
        | ScalarType::U64
        | ScalarType::U128
        | ScalarType::F32
        | ScalarType::F64
        | ScalarType::Char
        | ScalarType::ArtifactId | ScalarType::StorageRegion => {}
        ScalarType::CheckedReference { inner, .. } | ScalarType::RawPointer(inner) => {
            validate_module_type(source, inner, span, diagnostics)
        }
        ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
            validate_module_type(source, element, span, diagnostics)
        }
        ScalarType::Struct(_) | ScalarType::Enum(_) => {}
        ScalarType::Error => {}
    }
}

pub(super) fn validate_module_generic_type(
    module: &ScalarModuleTyping<'_>,
    ty: &ScalarType,
    span: ByteSpan,
    generic_parameters: &[ScalarGenericParameter],
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    match ty {
        ScalarType::Named { name, .. }
            if generic_parameters
                .iter()
                .any(|parameter| parameter.name == *name) => {}
        ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. } => {
            validate_module_generic_type(module, inner, span, generic_parameters, diagnostics)
        }
        ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
            validate_module_generic_type(module, element, span, generic_parameters, diagnostics)
        }
        ScalarType::Callable {
            outputs,
            parameters,
        } => {
            for output in &outputs.outputs {
                validate_module_generic_type(
                    module,
                    &output.ty,
                    output.span,
                    generic_parameters,
                    diagnostics,
                );
            }
            for parameter in parameters {
                validate_module_generic_type(
                    module,
                    parameter,
                    span,
                    generic_parameters,
                    diagnostics,
                );
            }
        }
        _ => validate_module_type(&module.source, ty, span, diagnostics),
    }
}

pub(super) fn validate_extern(
    source: &SourceIdentity,
    extern_decl: &ScalarExtern,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    let valid_binding = extern_decl.kind == "wasm"
        && matches!(extern_decl.actual_module, ScalarExternModule::Valid(_))
        && !extern_decl.functions.is_empty();
    if !valid_binding {
        diagnostics.push(source_diagnostic(
            source,
            "B0003",
            "unsupported extern declaration",
            extern_decl.span,
        ));
    }
    for function in &extern_decl.functions {
        validate_identifier_style(source, &function.name, function.name_span, diagnostics);
        validate_module_type(
            source,
            &function.signature,
            function.signature_span,
            diagnostics,
        );
        if contains_fixed_array(&function.signature) {
            diagnostics.push(source_diagnostic(
                source,
                "B0003",
                "direct FFI arrays are not supported",
                function.signature_span,
            ));
        }
        if contains_checked_reference(&function.signature) {
            diagnostics.push(source_diagnostic(
                source,
                "B0003",
                "direct FFI checked references are not supported",
                function.signature_span,
            ));
        }
    }
}

fn contains_checked_reference(ty: &ScalarType) -> bool {
    match ty {
        ScalarType::CheckedReference { .. } => true,
        ScalarType::RawPointer(inner) | ScalarType::Array { element: inner, .. } => {
            contains_checked_reference(inner)
        }
        ScalarType::Callable {
            outputs,
            parameters,
        } => {
            outputs
                .outputs
                .iter()
                .any(|output| contains_checked_reference(&output.ty))
                || parameters.iter().any(contains_checked_reference)
        }
        _ => false,
    }
}

fn contains_fixed_array(ty: &ScalarType) -> bool {
    match ty {
        ScalarType::Array { .. } => true,
        ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. } => {
            contains_fixed_array(inner)
        }
        ScalarType::Callable {
            outputs,
            parameters,
        } => {
            outputs
                .outputs
                .iter()
                .any(|output| contains_fixed_array(&output.ty))
                || parameters.iter().any(contains_fixed_array)
        }
        _ => false,
    }
}

fn call_output_sequence_in_module(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    overloads: &ScalarTypingView<'_>,
) -> Option<ScalarOutputSequence> {
    let ScalarExpression::Call {
        receiver,
        name,
        type_arguments,
        arguments,
        ..
    } = expression
    else {
        return None;
    };
    let (callable, target, target_view) = match receiver {
        None => (scope.get(name), module, *overloads),
        Some(binding) => {
            let namespace = module
                .namespace_bindings
                .iter()
                .find(|namespace| namespace.binding == *binding);
            if let Some(namespace) = namespace {
                let target = modules
                    .iter()
                    .find(|candidate| candidate.source == &namespace.target)?;
                (
                    Some(target.member_type(name)?),
                    target,
                    overloads.imported(&target.source),
                )
            } else {
                if !type_arguments.is_empty() {
                    return None;
                }
                let member = overloads.extern_member(Some(binding), name)?;
                let ScalarType::Callable { outputs, .. } = &member.signature else {
                    return None;
                };
                return Some(outputs.clone());
            }
        }
    };
    if let Some(overload_header) = overloads.first(&target.source, name) {
        let argument_types = arguments
            .iter()
            .map(|argument| overload_argument_type(argument, scope))
            .collect::<Option<Vec<_>>>()?;
        let ScalarType::Callable { outputs, .. } =
            resolve_overload_candidate(overload_header, &argument_types, None)
                .ok()?
                .0
        else {
            return None;
        };
        return Some(outputs);
    }
    let callable = callable?;
    if let Some(parameters) = target_view.generics(name) {
        let ScalarType::Callable { outputs, .. } =
            substitute_generic_callable(callable, parameters, type_arguments)?
        else {
            return None;
        };
        return Some(outputs);
    }
    let ScalarType::Callable { outputs, .. } = callable else {
        return None;
    };
    Some(outputs.clone())
}

fn call_output_sequence(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    overloads: &ScalarTypingView<'_>,
) -> Option<ScalarOutputSequence> {
    let ScalarExpression::Call {
        receiver,
        name,
        type_arguments,
        arguments,
        ..
    } = expression
    else {
        return None;
    };
    let callable = if receiver.is_none() {
        scope.get(name)
    } else {
        overloads
            .extern_member(receiver.as_deref(), name)
            .map(|member| &member.signature)
    }?;
    let extern_callable = overloads.extern_member(receiver.as_deref(), name).is_some();
    if extern_callable && !type_arguments.is_empty() {
        return None;
    }
    if let Some(overload_header) = receiver
        .is_none()
        .then(|| overloads.first(&program.source, name))
        .flatten()
    {
        let argument_types = arguments
            .iter()
            .map(|argument| overload_argument_type(argument, scope))
            .collect::<Option<Vec<_>>>()?;
        let ScalarType::Callable { outputs, .. } =
            resolve_overload_candidate(overload_header, &argument_types, None)
                .ok()?
                .0
        else {
            return None;
        };
        return Some(outputs);
    }
    let generic_parameters = receiver.is_none().then(|| overloads.generics(name));
    if let Some(Some(parameters)) = generic_parameters {
        let ScalarType::Callable { outputs, .. } =
            substitute_generic_callable(callable, parameters, type_arguments)?
        else {
            return None;
        };
        return Some(outputs);
    }
    let ScalarType::Callable { outputs, .. } = callable else {
        return None;
    };
    Some(outputs.clone())
}

fn scalar_call_result(outputs: &ScalarOutputSequence) -> ScalarType {
    outputs
        .outputs
        .first()
        .map_or(ScalarType::Unit, |output| output.ty.clone())
}

fn scalar_call_result_in_module(outputs: &ScalarOutputSequence) -> ScalarType {
    outputs
        .outputs
        .first()
        .map_or(ScalarType::Unit, |output| output.ty.clone())
}

pub(super) fn expression_span(expression: &ScalarExpression) -> ByteSpan {
    match expression {
        ScalarExpression::CallableLiteral(literal) => literal.span,
        ScalarExpression::Match { span, .. } => *span,
        ScalarExpression::EnumConstructor { span, .. } => *span,
        ScalarExpression::Assignment(assignment) => assignment.span,
        ScalarExpression::RuntimeMatch(site) => site.span(),
        ScalarExpression::Name { span, .. }
        | ScalarExpression::Contextual { span, .. }
        | ScalarExpression::Integer { span, .. }
        | ScalarExpression::InvalidInteger { span, .. }
        | ScalarExpression::Float { span, .. }
        | ScalarExpression::InvalidFloat { span }
        | ScalarExpression::Boolean { span, .. }
        | ScalarExpression::Char { span, .. }
        | ScalarExpression::Utf8 { span, .. }
        | ScalarExpression::RawAddress { span, .. }
        | ScalarExpression::CheckedAddress { span, .. }
        | ScalarExpression::Dereference { span, .. }
        | ScalarExpression::IndexedRead { span, .. }
        | ScalarExpression::IndexedInvoke { span, .. }
        | ScalarExpression::ValueField { span, .. }
        | ScalarExpression::StructLiteral { span, .. }
        | ScalarExpression::ArrayLiteral { span, .. }
        | ScalarExpression::AnonymousCallable { span, .. }
        | ScalarExpression::GeneratedArray { span, .. }
        | ScalarExpression::IndexedCall { span, .. }
        | ScalarExpression::Binary { span, .. }
        | ScalarExpression::Unary { span, .. }
        | ScalarExpression::Call { span, .. }
        | ScalarExpression::If { span, .. }
        | ScalarExpression::UnitIf { span, .. } => *span,
        ScalarExpression::Member { span, .. } => *span,
        ScalarExpression::Block(block) => block.span,
    }
}

pub(super) fn validate_output_receivers_in_module(
    expression: &ScalarExpression,
    receivers: &[ScalarOutputReceiver],
    binding_span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    inference: &ScalarInferenceBuilder,
    overloads: &ScalarTypingView<'_>,
) {
    let Some(outputs) = inference.assignment_result(expression)
        .or_else(|| inference.checked_non_core_call_outputs(expression))
        .cloned()
        .or_else(|| call_output_sequence_in_module(expression, scope, module, modules, overloads))
    else {
        return;
    };
    if receivers.len() > outputs.outputs.len() {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            if matches!(expression, ScalarExpression::Assignment(_)) {
                "assignment has fewer previous values than receivers"
            } else {
                "call has fewer outputs than receivers"
            },
            binding_span,
        ));
    }
    for (receiver, output) in receivers.iter().zip(&outputs.outputs) {
        expect_module_type(module, &output.ty, &receiver.ty, receiver.span, diagnostics);
    }
}

fn validate_output_receivers(
    expression: &ScalarExpression,
    receivers: &[ScalarOutputReceiver],
    binding_span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    inference: &ScalarInferenceBuilder,
    overloads: &ScalarTypingView<'_>,
) {
    let Some(outputs) = inference.assignment_result(expression)
        .or_else(|| inference.checked_non_core_call_outputs(expression))
        .cloned()
        .or_else(|| call_output_sequence(expression, scope, program, overloads))
    else {
        return;
    };
    if receivers.len() > outputs.outputs.len() {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            if matches!(expression, ScalarExpression::Assignment(_)) {
                "assignment has fewer previous values than receivers"
            } else {
                "call has fewer outputs than receivers"
            },
            binding_span,
        ));
    }
    for (receiver, output) in receivers.iter().zip(&outputs.outputs) {
        expect_type(
            program,
            &output.ty,
            &receiver.ty,
            receiver.span,
            diagnostics,
        );
    }
}

pub(super) type InferredLexicalNames = (BTreeSet<String>, BTreeMap<String, (String, ByteSpan)>);

struct BlockLexicalScope<'a> {
    types: Cow<'a, BTreeMap<String, ScalarType>>,
    names: Cow<'a, BTreeSet<String>>,
    folded_names: Cow<'a, BTreeMap<String, (String, ByteSpan)>>,
}

impl<'a> BlockLexicalScope<'a> {
    fn new(
        types: &'a BTreeMap<String, ScalarType>,
        names: &'a BTreeSet<String>,
        folded_names: &'a BTreeMap<String, (String, ByteSpan)>,
    ) -> Self {
        Self {
            types: Cow::Borrowed(types),
            names: Cow::Borrowed(names),
            folded_names: Cow::Borrowed(folded_names),
        }
    }

    fn install_inferred_names(&mut self, inferred_names: Option<InferredLexicalNames>) {
        if let Some((names, folded)) = inferred_names {
            self.names = Cow::Owned(names);
            self.folded_names = Cow::Owned(folded);
        }
    }

    fn item_type(
        &mut self,
        item: &ScalarBlockItem,
        typing: TailConditionalTyping<'_>,
        diagnostics: &mut Vec<super::Diagnostic>,
        unsafe_context: bool,
        overloads: &ScalarTypingView<'_>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) -> ScalarType {
        match (item, typing) {
            (ScalarBlockItem::Expression(expression), _) => typing.expression_type(
                expression,
                None,
                &self.types,
                &self.names,
                &self.folded_names,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
            (ScalarBlockItem::Assignment(assignment), TailConditionalTyping::Program(program)) => {
                let (ty, inferred_names) = assignment_type(
                    assignment,
                    self.types.to_mut(),
                    &self.names,
                    &self.folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                    false,
                );
                self.install_inferred_names(inferred_names);
                ty
            }
            (
                ScalarBlockItem::Assignment(assignment),
                TailConditionalTyping::Module { module, modules },
            ) => {
                let (ty, inferred_names) = assignment_type_in_module(
                    assignment,
                    self.types.to_mut(),
                    &self.names,
                    &self.folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                    false,
                );
                self.install_inferred_names(inferred_names);
                ty
            }
            (ScalarBlockItem::LocalBinding(_) | ScalarBlockItem::LocalFunction(_), _) => typing.block_item_type(
                item,
                self.types.to_mut(),
                self.names.to_mut(),
                self.folded_names.to_mut(),
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
        }
    }
}

fn validate_lexical_callable_declaration(
    function: &super::ScalarFunction,
    types: &mut BTreeMap<String, ScalarType>,
    names: &mut BTreeSet<String>,
    folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) {
    // Reserving the declaration before checking the child body permits recursion.
    // A rejected spelling never shadows or replaces existing storage.
    let accepted = match typing {
        TailConditionalTyping::Program(program) => {
            validate_program_identifier_style(program, &function.name, function.name_span, diagnostics);
            declare_program_name(program, &function.name, function.name_span, names, folded_names, diagnostics)
        }
        TailConditionalTyping::Module { module, .. } => {
            validate_identifier_style(&module.source, &function.name, function.name_span, diagnostics);
            declare_module_name(module, &function.name, function.name_span, names, folded_names, diagnostics)
        }
    };
    if !accepted {
        return;
    }
    types.insert(function.name.clone(), function.signature.clone());
    let parent = BlockLexicalScope::new(types, names, folded_names);
    inference.with_lexical_callable(function.span, |child| {
        validate_lexical_callable_body(
            &function.body, &function.parameters, &function.parameter_spans, &function.signature,
            function.span, &parent, typing, diagnostics, overloads, child,
        );
    });
}

fn check_callable_literal(
    literal: &super::ScalarCallableLiteral,
    expected: Option<&ScalarType>,
    types: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if expected.is_some_and(is_error_type) {
        return ScalarType::Error;
    }
    let Some(expected @ ScalarType::Callable { .. }) = expected else {
        diagnostics.push(typing.diagnostic(
            "B0004", "callable literal requires an expected callable type", literal.span,
        ));
        return ScalarType::Error;
    };
    let parent = BlockLexicalScope::new(types, names, folded_names);
    let before = diagnostics.len();
    inference.with_lexical_callable(literal.span, |child| {
        validate_lexical_callable_body(
            &literal.body, &literal.parameters, &literal.parameter_spans, expected,
            literal.span, &parent, typing, diagnostics, overloads, child,
        );
    });
    if diagnostics.len() == before { expected.clone() } else { ScalarType::Error }
}

// A child callable has its own executing lexical scope. Use this routine only
// under the child preparation/inference key. The parent has already registered
// a named callable's signature, permitting recursion, but never its formals.
fn validate_lexical_callable_body(
    body: &ScalarBlock,
    parameters: &[String],
    parameter_spans: &[ByteSpan],
    signature: &ScalarType,
    site: ByteSpan,
    enclosing: &BlockLexicalScope<'_>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    child_inference: &mut ScalarInferenceBuilder<'_>,
) {
    let ScalarType::Callable { parameters: input_types, outputs } = signature else {
        diagnostics.push(typing.diagnostic(
            "B0004", "callable literal requires an expected callable type", site,
        ));
        return;
    };
    if parameters.len() != input_types.len() || parameters.len() != parameter_spans.len() {
        diagnostics.push(typing.diagnostic(
            "B0004", "function parameter arity does not match its type", site,
        ));
        return;
    }
    let mut local = BlockLexicalScope::new(&enclosing.types, &enclosing.names, &enclosing.folded_names);
    typing.declare_parameter_occurrences(
        parameters, parameter_spans, input_types, local.types.to_mut(),
        local.names.to_mut(), local.folded_names.to_mut(), diagnostics,
    );
    let unsafe_context = body.unsafe_context;
    let [head, remainder @ ..] = outputs.outputs.as_slice() else {
        let ty = match typing {
            TailConditionalTyping::Program(program) => block_type(
                body, &local.types, &local.names, &local.folded_names, program,
                diagnostics, false, overloads, child_inference,
            ),
            TailConditionalTyping::Module { module, modules } => block_type_in_module(
                body, &local.types, &local.names, &local.folded_names, module, modules,
                diagnostics, false, overloads, child_inference,
            ),
        };
        typing.expect_type(&ScalarType::Unit, &ty, body.span, diagnostics);
        return;
    };
    if remainder.is_empty() {
        let ty = match typing {
            TailConditionalTyping::Program(program) => block_type_expected(
                body, &head.ty, &local.types, &local.names, &local.folded_names, program,
                diagnostics, false, overloads, child_inference,
            ),
            TailConditionalTyping::Module { module, modules } => block_type_in_module_expected(
                body, Some(&head.ty), &local.types, &local.names, &local.folded_names, module, modules,
                diagnostics, false, overloads, child_inference,
            ),
        };
        typing.expect_type(&head.ty, &ty, body.span, diagnostics);
        return;
    }
    check_final_output_prefix(
        body, local.types.to_mut(), local.names.to_mut(), local.folded_names.to_mut(),
        typing, diagnostics, unsafe_context, overloads, child_inference,
    );
    if let Some(tail) = body.tail_conditional() {
        validate_tail_conditional_return(
            tail, &outputs.outputs, &local.types, &local.names, &local.folded_names,
            typing, diagnostics, unsafe_context, overloads, child_inference,
        );
        return;
    }
    if let Some(tail) = body.tail_match() {
        tail_match_types(
            tail, &outputs.outputs, &local.types, &local.names, &local.folded_names,
            typing, diagnostics, unsafe_context, overloads, child_inference,
        );
        return;
    }
    if let Some(tail) = body.tail_assignment() {
        tail_assignment_types(
            tail, &outputs.outputs, &local.types, &local.names, &local.folded_names,
            typing, diagnostics, unsafe_context, overloads, child_inference,
        );
        return;
    }
    if body.final_output_values.len() == 1 {
        if let Some((expression @ ScalarExpression::Call { .. }, value)) = body.final_expressions().next() {
            typing.validate_sole_final_call(
                expression, value.span, outputs, &local.types, &local.names, &local.folded_names,
                diagnostics, overloads, child_inference,
            );
            return;
        }
    }
    if body.final_output_values.len() != outputs.outputs.len() {
        diagnostics.push(typing.diagnostic(
            "B0004", "function output arity does not match its final output list", body.span,
        ));
    }
    for ((expression, value), output) in body.final_expressions().zip(&outputs.outputs) {
        let actual = typing.expression_type(
            expression, Some(&output.ty), &local.types, &local.names, &local.folded_names,
            diagnostics, unsafe_context, overloads, child_inference,
        );
        typing.expect_type(&output.ty, &actual, value.span, diagnostics);
    }
}

pub(super) fn block_type_in_module(
    block: &ScalarBlock,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let mut scope = BlockLexicalScope::new(scope, visible_names, folded_names);
    let unsafe_context = unsafe_context || block.unsafe_context;
    let mut result = ScalarType::Unit;
    for (index, item) in block.items.iter().enumerate() {
        result = scope.item_type(
            item,
            TailConditionalTyping::Module { module, modules },
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        );
        if index + 1 == block.items.len() && block.terminated_items[index] {
            result = ScalarType::Unit;
        }
    }
    result
}

pub(super) fn block_type_in_module_expected(
    block: &ScalarBlock,
    expected: Option<&ScalarType>,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let mut scope = BlockLexicalScope::new(scope, visible_names, folded_names);
    let unsafe_context = unsafe_context || block.unsafe_context;
    let mut result = ScalarType::Unit;
    for (index, item) in block.items.iter().enumerate() {
        result = match item {
            ScalarBlockItem::Expression(expression)
                if index + 1 == block.items.len() && !block.terminated_items[index] =>
            {
                expression_type_in_module_expected(
                    expression,
                    expected,
                    &scope.types,
                    &scope.names,
                    &scope.folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                )
            }
            _ => scope.item_type(
                item,
                TailConditionalTyping::Module { module, modules },
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
        };
        if index + 1 == block.items.len() && block.terminated_items[index] {
            result = ScalarType::Unit;
        }
    }
    result
}

#[derive(Clone, Copy)]
pub(super) enum TailConditionalTyping<'a> {
    Program(&'a ScalarProgramTyping<'a>),
    Module {
        module: &'a ScalarModuleTyping<'a>,
        modules: &'a [ScalarModuleTyping<'a>],
    },
}

impl TailConditionalTyping<'_> {
    fn expect_type(
        self,
        expected: &ScalarType,
        actual: &ScalarType,
        span: ByteSpan,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        match self {
            Self::Program(program) => expect_type(program, expected, actual, span, diagnostics),
            Self::Module { module, .. } => expect_module_type(module, expected, actual, span, diagnostics),
        }
    }

    pub(super) fn binding_primary_type(
        self,
        binding: &ScalarBinding,
        scope: &BTreeMap<String, ScalarType>,
        visible_names: &BTreeSet<String>,
        folded_names: &BTreeMap<String, (String, ByteSpan)>,
        diagnostics: &mut Vec<Diagnostic>,
        unsafe_context: bool,
        overloads: &ScalarTypingView<'_>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) -> ScalarType {
        if let Some(span) = binding.fallible_assignment.filter(|_| {
            binding.receivers.iter().any(|receiver| receiver.allocator.is_some())
        }) {
            let valid = matches!(binding.receivers.as_slice(), [receiver] if
                (matches!(receiver.ty, ScalarType::RuntimeArray { .. }) &&
                    matches!(&binding.value, ScalarExpression::ArrayLiteral { .. } | ScalarExpression::GeneratedArray { .. })) ||
                (matches!(receiver.ty, ScalarType::Struct(_)) &&
                    matches!(&binding.value, ScalarExpression::StructLiteral { .. } | ScalarExpression::Call { .. })) ||
                (matches!(receiver.ty, ScalarType::Array { .. }) &&
                    matches!(&binding.value, ScalarExpression::ArrayLiteral { .. } | ScalarExpression::GeneratedArray { .. })));
            if !valid {
                diagnostics.push(self.diagnostic("B0003",
                    "fallible allocation requires one materializing destination and its initializer", span));
                return ScalarType::Error;
            }
        }
        self.validate_named_array_allocator(binding, scope, diagnostics, inference);
        for receiver in &binding.receivers {
            if let Some(length) = &receiver.allocation_length {
                diagnostics.push(self.diagnostic(
                    "B0003",
                    "initialized runtime arrays take their extent from the initializer; declare the receiver with []",
                    expression_span(length),
                ));
            }
        }
        if binding.output_origin == ScalarBindingOutputOrigin::SingleExpression
            && binding.receivers.len() > 1
            && matches!(binding.value, ScalarExpression::Match { .. } | ScalarExpression::If { .. })
        {
            return tail_match_types(&binding.value, &binding.output_sequence.outputs, scope,
                visible_names, folded_names, self, diagnostics, unsafe_context, overloads,
                inference).remove(0);
        }
        if binding.output_origin == ScalarBindingOutputOrigin::SingleExpression
            && binding.receivers.len() > 1
            && matches!(binding.value, ScalarExpression::Call { .. })
        {
            return inference.with_call_receivers(
                &binding.value, binding.receivers.iter().map(|r| Some(r.ty.clone())).collect(),
                OverloadReceivers::RequiredPrefix,
                |inference| self.expression_type(&binding.value, Some(&binding.declared_type), scope,
                    visible_names, folded_names, diagnostics, unsafe_context, overloads, inference),
            );
        }
        self.expression_type(&binding.value, Some(&binding.declared_type), scope, visible_names,
            folded_names, diagnostics, unsafe_context, overloads, inference)
    }

    pub(super) fn validate_sole_final_call(
        self,
        expression: &ScalarExpression,
        span: ByteSpan,
        outputs: &ScalarOutputSequence,
        scope: &BTreeMap<String, ScalarType>,
        visible_names: &BTreeSet<String>,
        folded_names: &BTreeMap<String, (String, ByteSpan)>,
        diagnostics: &mut Vec<super::Diagnostic>,
        overloads: &ScalarTypingView<'_>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) -> Vec<ScalarType> {
        let preliminary_outputs = match self {
            Self::Program(program) => call_output_sequence(expression, scope, program, overloads),
            Self::Module { module, modules } => {
                call_output_sequence_in_module(expression, scope, module, modules, overloads)
            }
        };
        let expected = match &preliminary_outputs {
            Some(actual) => actual.outputs.first().map(|output| &output.ty),
            None => Some(&outputs.outputs[0].ty),
        };
        let diagnostics_before_call = diagnostics.len();
        let actual = inference.with_call_receivers(
            expression, outputs.outputs.iter().map(|output| Some(output.ty.clone())).collect(),
            OverloadReceivers::Exact,
            |inference| self.expression_type(
                expression, expected, scope, visible_names, folded_names, diagnostics,
                false, overloads, inference,
            ),
        );
        if is_error_type(&actual) || diagnostics.len() != diagnostics_before_call {
            return vec![ScalarType::Error; outputs.outputs.len()];
        }
        let Some(actual_outputs) = inference.checked_non_core_call_outputs(expression)
            .or(preliminary_outputs.as_ref())
        else {
            return vec![ScalarType::Error; outputs.outputs.len()];
        };
        if actual_outputs.outputs.len() != outputs.outputs.len() {
            diagnostics.push(self.diagnostic(
                "B0004",
                "function output arity does not match its final output list",
                span,
            ));
        }
        for (actual, expected) in actual_outputs.outputs.iter().zip(&outputs.outputs) {
            match self {
                Self::Program(program) => {
                    expect_type(program, &expected.ty, &actual.ty, span, diagnostics);
                }
                Self::Module { module, .. } => {
                    expect_module_type(module, &expected.ty, &actual.ty, span, diagnostics);
                }
            }
        }
        if diagnostics.len() != diagnostics_before_call {
            return vec![ScalarType::Error; outputs.outputs.len()];
        }
        actual_outputs.outputs.iter().map(|output| output.ty.clone()).collect()
    }

    pub(super) fn validate_secondary_binding_initializers(
        self,
        binding: &ScalarBinding,
        scope: &BTreeMap<String, ScalarType>,
        visible_names: &BTreeSet<String>,
        folded_names: &BTreeMap<String, (String, ByteSpan)>,
        diagnostics: &mut Vec<super::Diagnostic>,
        unsafe_context: bool,
        overloads: &ScalarTypingView<'_>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) {
        if binding.output_origin != ScalarBindingOutputOrigin::IndependentExpressions {
            return;
        }
        for (position, receiver) in binding.receivers.iter().enumerate().skip(1) {
            let ScalarBindingOutput::Evaluate(expression) = binding.output_source(position) else {
                unreachable!("independent binding output evaluates its source")
            };
            let actual = self.expression_type(
                expression,
                Some(&receiver.ty),
                scope,
                visible_names,
                folded_names,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let span = expression_span(expression);
            match self {
                Self::Program(program) => {
                    expect_type(program, &receiver.ty, &actual, span, diagnostics);
                }
                Self::Module { module, .. } => {
                    expect_module_type(module, &receiver.ty, &actual, span, diagnostics);
                }
            }
        }
    }

    /// A callable handle represents authored code and (possibly) live closure
    /// state; there is no unwritten element value of that type. Walk fields
    /// and variant lanes by value, never through reference or pointer edges.
    pub(super) fn validate_named_array_allocator(
        self,
        binding: &ScalarBinding,
        scope: &BTreeMap<String, ScalarType>,
        diagnostics: &mut Vec<Diagnostic>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) {
        for receiver in &binding.receivers {
            let records = matches!(binding.receivers.as_slice(), [_]);
            self.validate_array_allocator_selection(
                &receiver.ty, records, receiver.allocator.as_ref(), scope, diagnostics, inference,
            );
        }
    }

    fn validate_array_allocator_selection(
        self,
        destination: &ScalarType,
        records: bool,
        qualifier: Option<&ScalarExpression>,
        scope: &BTreeMap<String, ScalarType>,
        diagnostics: &mut Vec<Diagnostic>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) {
        let Some(allocator @ ScalarExpression::Name { name, span }) = qualifier else { return };
        if !matches!(destination, ScalarType::RuntimeArray { .. })
            && !(records && matches!(destination, ScalarType::Struct(_) | ScalarType::Array { .. }))
        {
            diagnostics.push(self.diagnostic("B0003",
                "qualified materialization needs an independent physical destination", *span));
            return;
        }
        let Some(ty) = scope.get(name) else {
            diagnostics.push(self.diagnostic("B0003", "allocation qualifier must name an allocator instance", *span));
            return;
        };
        let instance = match ty {
            ScalarType::CheckedReference { inner, .. } => inner.as_ref(),
            other => other,
        };
        let ScalarType::Struct(id) = instance else {
            diagnostics.push(self.diagnostic("B0003", "allocation qualifier must name an allocator instance", *span));
            return;
        };
        inference.record_expression_type(allocator, ty, false);
        let record = match self {
            Self::Program(program) => program.structs.iter().find(|record| &record.id == id),
            Self::Module { modules, .. } => modules.iter().flat_map(|m| m.structs)
                .find(|record| &record.id == id),
        };
        if !record.is_some_and(|record| allocator_protocol(record).is_some()) {
            diagnostics.push(self.diagnostic("B0003",
                "allocator requires exact alloc and free or free_all callable fields", *span));
        }
    }

    pub(super) fn validate_array_construction(
        self,
        binding: &ScalarBinding,
        diagnostics: &mut Vec<super::Diagnostic>,
    ) {
        for receiver in &binding.receivers {
            let element = match &receiver.ty {
                ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => element,
                _ => continue,
            };
            let needs_initializer = match self {
                Self::Program(program) => element_contains_callable(
                    element, program.structs.iter(), program.enums.iter(),
                ),
                Self::Module { modules, .. } => element_contains_callable(
                    element, modules.iter().flat_map(|module| module.structs.iter()),
                    modules.iter().flat_map(|module| module.enums.iter()),
                ),
            };
            if needs_initializer {
                diagnostics.push(self.diagnostic(
                    "B0003",
                    "array whose element contains a callable requires a complete initializer",
                    receiver.span,
                ));
            }
        }
    }

    pub(super) fn declare_parameters(
        self,
        function: &ScalarFunction,
        parameters: &[ScalarType],
        scope: &mut BTreeMap<String, ScalarType>,
        visible_names: &mut BTreeSet<String>,
        folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
        diagnostics: &mut Vec<super::Diagnostic>,
    ) {
        self.declare_parameter_occurrences(
            &function.parameters, &function.parameter_spans, parameters,
            scope, visible_names, folded_names, diagnostics,
        );
    }

    fn declare_parameter_occurrences(
        self,
        names: &[String],
        spans: &[ByteSpan],
        parameters: &[ScalarType],
        scope: &mut BTreeMap<String, ScalarType>,
        visible_names: &mut BTreeSet<String>,
        folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
        diagnostics: &mut Vec<super::Diagnostic>,
    ) {
        debug_assert_eq!(names.len(), spans.len());
        for (index, name) in names.iter().enumerate() {
            if ignored_callable_parameter(name) {
                continue;
            }
            let span = spans[index];
            match self {
                Self::Program(program) => {
                    validate_program_identifier_style(program, name, span, diagnostics);
                }
                Self::Module { module, .. } => {
                    validate_identifier_style(module.source, name, span, diagnostics);
                }
            }
            let Some(ty) = parameters.get(index) else {
                continue;
            };
            let declared = match self {
                Self::Program(program) => declare_program_name(
                    program,
                    name,
                    span,
                    visible_names,
                    folded_names,
                    diagnostics,
                ),
                Self::Module { module, .. } => declare_module_name(
                    module,
                    name,
                    span,
                    visible_names,
                    folded_names,
                    diagnostics,
                ),
            };
            if declared {
                scope.insert(name.clone(), ty.clone());
            }
        }
    }

    fn expression_type(
        self,
        expression: &ScalarExpression,
        expected: Option<&ScalarType>,
        scope: &BTreeMap<String, ScalarType>,
        visible_names: &BTreeSet<String>,
        folded_names: &BTreeMap<String, (String, ByteSpan)>,
        diagnostics: &mut Vec<super::Diagnostic>,
        unsafe_context: bool,
        overloads: &ScalarTypingView<'_>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) -> ScalarType {
        match (self, expected) {
            (Self::Program(program), None) => expression_type(
                expression,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
            (Self::Program(program), Some(expected)) => expression_type_expected(
                expression,
                expected,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
            (Self::Module { module, modules }, None) => expression_type_in_module(
                expression,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
            (Self::Module { module, modules }, Some(expected)) => {
                expression_type_in_module_expected(
                    expression,
                    Some(expected),
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                )
            }
        }
    }

    fn block_item_type(
        self,
        item: &ScalarBlockItem,
        scope: &mut BTreeMap<String, ScalarType>,
        visible_names: &mut BTreeSet<String>,
        folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
        diagnostics: &mut Vec<super::Diagnostic>,
        unsafe_context: bool,
        overloads: &ScalarTypingView<'_>,
        inference: &mut ScalarInferenceBuilder<'_>,
    ) -> ScalarType {
        match self {
            Self::Program(program) => block_item_type(
                item,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
            Self::Module { module, modules } => block_item_type_in_module(
                item,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
        }
    }

    fn diagnostic(self, code: &str, message: &str, span: ByteSpan) -> super::Diagnostic {
        match self {
            Self::Program(program) => diagnostic(program, code, message, span),
            Self::Module { module, .. } => module_diagnostic(module, code, message, span),
        }
    }
}

pub(super) fn validate_tail_conditional_return(
    tail: ScalarTailConditional<'_>,
    expected: &[ScalarOutput],
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) {
    let span = tail.span;
    let actual = tail_conditional_types(
        tail,
        expected,
        scope,
        visible_names,
        folded_names,
        typing,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    for (output, actual) in expected.iter().zip(&actual) {
        match typing {
            TailConditionalTyping::Program(program) => {
                expect_type(program, &output.ty, actual, span, diagnostics);
            }
            TailConditionalTyping::Module { module, .. } => {
                expect_module_type(module, &output.ty, actual, span, diagnostics);
            }
        }
    }
}

pub(super) fn tail_conditional_types(
    tail: ScalarTailConditional<'_>,
    expected: &[ScalarOutput],
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<ScalarType> {
    debug_assert!(expected.len() > 1);
    let diagnostics_before = diagnostics.len();
    let condition_type = typing.expression_type(
        tail.condition,
        None,
        scope,
        visible_names,
        folded_names,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    if !is_error_type(&condition_type) && !scalar_type_equal(&condition_type, &ScalarType::Bool) {
        diagnostics.push(typing.diagnostic(
            "B0005",
            "conditional expression requires bool",
            tail.span,
        ));
    }
    let mut check_arm = |block| {
        conditional_arm_types(
            block,
            expected,
            scope,
            visible_names,
            folded_names,
            typing,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        )
    };
    let mut actual = check_arm(tail.then_branch);
    let else_types = check_arm(tail.else_branch);
    for (then_type, else_type) in actual.iter_mut().zip(else_types) {
        if is_error_type(then_type) || is_error_type(&else_type) {
            *then_type = ScalarType::Error;
        } else if !scalar_type_equal(then_type, &else_type) {
            diagnostics.push(typing.diagnostic(
                "B0006",
                "conditional branches must have equal types",
                tail.span,
            ));
        }
    }
    inference.record_expression_type(tail.expression, &actual[0], true);
    if diagnostics.len() == diagnostics_before
        && scalar_type_equal(&condition_type, &ScalarType::Bool)
    {
        inference.record_tail_conditional_outputs(tail.expression, &actual);
    }
    actual
}

pub(super) fn check_final_output_prefix(
    block: &ScalarBlock,
    scope: &mut BTreeMap<String, ScalarType>,
    visible_names: &mut BTreeSet<String>,
    folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) {
    let final_start = block.items.len() - block.final_output_values.len();
    for item in &block.items[..final_start] {
        match item {
            ScalarBlockItem::Expression(
                expression @ (ScalarExpression::If { .. } | ScalarExpression::UnitIf { .. }),
            ) => typing.expression_type(
                expression,
                Some(&ScalarType::Unit),
                scope,
                visible_names,
                folded_names,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
            _ => typing.block_item_type(
                item,
                scope,
                visible_names,
                folded_names,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
        };
    }
}

fn conditional_arm_types(
    block: &ScalarBlock,
    expected: &[ScalarOutput],
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<ScalarType> {
    let mut scope = BlockLexicalScope::new(scope, visible_names, folded_names);
    let unsafe_context = unsafe_context || block.unsafe_context;
    let final_start = block.items.len() - block.final_output_values.len();
    for item in &block.items[..final_start] {
        match item {
            ScalarBlockItem::Expression(
                expression @ (ScalarExpression::If { .. } | ScalarExpression::UnitIf { .. }),
            ) => typing.expression_type(
                expression,
                Some(&ScalarType::Unit),
                &scope.types,
                &scope.names,
                &scope.folded_names,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
            _ => scope.item_type(
                item,
                typing,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
        };
    }
    if let Some(expression) = block.tail_assignment() {
        return tail_assignment_types(expression, expected, &scope.types, &scope.names, &scope.folded_names,
            typing, diagnostics, unsafe_context, overloads, inference);
    }
    if let Some(expression) = block.tail_match() {
        return tail_match_types(expression, expected, &scope.types, &scope.names, &scope.folded_names,
            typing, diagnostics, unsafe_context, overloads, inference);
    }
    if let Some(tail) = block.tail_conditional() {
        return tail_conditional_types(
            tail,
            expected,
            &scope.types,
            &scope.names,
            &scope.folded_names,
            typing,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        );
    }
    if expected.len() > 1 && block.final_output_values.len() == 1
        && expected.iter().all(|out| is_integer_type(&out.ty) || is_float_type(&out.ty) || matches!(out.ty, ScalarType::Bool | ScalarType::Char)) {
        let (expression, value) = block.final_expressions().next().expect("single final expression");
        if matches!(expression, ScalarExpression::Call { .. }) {
            return typing.validate_sole_final_call(
                expression,
                value.span,
                &ScalarOutputSequence { outputs: expected.to_vec(), span: block.span },
                &scope.types,
                &scope.names,
                &scope.folded_names,
                diagnostics,
                overloads,
                inference,
            );
        }
    }
    if block.final_output_values.len() != expected.len() {
        diagnostics.push(
            typing.diagnostic(
                "B0004",
                "function output arity does not match its final output list",
                block
                    .final_output_values
                    .first()
                    .map_or(block.span, |output| output.span),
            ),
        );
    }
    let mut actual = Vec::with_capacity(expected.len());
    for ((expression, _), output) in block.final_expressions().zip(expected) {
        actual.push(typing.expression_type(
            expression,
            Some(&output.ty),
            &scope.types,
            &scope.names,
            &scope.folded_names,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ));
    }
    actual.resize(expected.len(), ScalarType::Error);
    actual
}

pub(super) fn block_item_type_in_module(
    item: &ScalarBlockItem,
    scope: &mut BTreeMap<String, ScalarType>,
    visible_names: &mut BTreeSet<String>,
    folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    match item {
        ScalarBlockItem::LocalFunction(function) => {
            validate_lexical_callable_declaration(
                function, scope, visible_names, folded_names, TailConditionalTyping::Module { module, modules },
                diagnostics, overloads, inference,
            );
            ScalarType::Unit
        },
        ScalarBlockItem::LocalBinding(binding) => {
            if let Some(operator) = pending_fallible_operator(binding, &|id| {
                modules.iter().find(|owner| owner.source == &id.source)
                    .and_then(|owner| owner.structs.iter().find(|structure| &structure.id == id))
                    .filter(|structure| &structure.id == id)
            }, scope) {
                diagnostics.push(fallible_assignment_diagnostic(module.source, operator));
                scope.insert(binding.name.clone(), ScalarType::Error);
                return ScalarType::Unit;
            }
            for receiver in &binding.receivers {
                if receiver.contextual_storage.is_some() { inference.record_runtime_contextual_local(); }
                validate_identifier_style(
                    &module.source,
                    &receiver.name,
                    receiver.name_span,
                    diagnostics,
                );
            }
            if binding.is_allocation {
                TailConditionalTyping::Module { module, modules }.validate_array_construction(binding, diagnostics);
                TailConditionalTyping::Module { module, modules }.validate_named_array_allocator(binding, &scope, diagnostics, inference);
                for receiver in &binding.receivers {
                    let Some(length) = &receiver.allocation_length else {
                        continue;
                    };
                    let actual = expression_type_in_module_expected(
                        length,
                        Some(&ScalarType::U64),
                        scope,
                        visible_names,
                        folded_names,
                        module,
                        modules,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    );
                    expect_module_type(
                        module,
                        &ScalarType::U64,
                        &actual,
                        receiver.span,
                        diagnostics,
                    );
                }
                if declare_module_name(
                    module,
                    &binding.name,
                    binding.span,
                    visible_names,
                    folded_names,
                    diagnostics,
                ) {
                    for receiver in &binding.receivers {
                        scope.insert(receiver.name.clone(), receiver.ty.clone());
                    }
                }
                return ScalarType::Unit;
            }
            let widening = widened_local_literal_type(binding);
            if !unsafe_context {
                inference.nominate_inline_elements(binding);
            }
            let actual = if let Some(candidate) = super::anonymous_callable::candidate_generated_callable(binding)
                .filter(|_| !unsafe_context && inference.nominate_generated_callable())
            {
                inference.record_expression_type(candidate.factory, &candidate.factory_signature(), true);
                let count_type = expression_type_in_module_expected(
                    candidate.count, Some(&ScalarType::U64), scope, visible_names, folded_names,
                    module, modules, diagnostics, unsafe_context, overloads, inference,
                );
                expect_module_type(module, &ScalarType::U64, &count_type, expression_span(candidate.count), diagnostics);
                inference.record_expression_type(&binding.value, &binding.declared_type, true);
                binding.declared_type.clone()
            } else if !unsafe_context && binding.receivers.len() == 1 && binding.fallible_assignment.is_none()
                && matches!(&binding.value, ScalarExpression::GeneratedArray { factory, .. } if matches!(factory.as_ref(), ScalarExpression::Name { .. }))
            {
                let ScalarExpression::GeneratedArray { factory, count, span } = &binding.value else { unreachable!() };
                let supported = !unsafe_context && binding.receivers.len() == 1
                    && binding.fallible_assignment.is_none() && matches!(factory.as_ref(), ScalarExpression::Name { .. });
                let expected = match (&binding.declared_type, count.as_ref()) {
                    (ScalarType::Array { element, length, .. }, ScalarExpression::Integer { value, .. })
                        if supported && u64::try_from(value).ok() == Some(*length) => Some(element.as_ref()),
                    (ScalarType::RuntimeArray { element, .. }, _)
                        if supported && super::generated_runtime_scalar_binding(binding) => Some(element.as_ref()),
                    _ => None,
                };
                let signature = expected.and_then(|element| {
                    let signature = expression_type_in_module(
                        factory, scope, visible_names, folded_names, module, modules, diagnostics,
                        unsafe_context, overloads, inference,
                    );
                    match &signature {
                        ScalarType::Callable { parameters, outputs }
                            if parameters.as_slice() == [ScalarType::U64]
                                && matches!(outputs.outputs.as_slice(), [ScalarOutput { ty, .. }] if ty == element)
                                && super::anonymous_callable::closed_scalar_signature(&signature) => Some(signature),
                        _ => None,
                    }
                });
                if signature.is_none() {
                    diagnostics.push(module_diagnostic(module, "B0003",
                        "generated fixed array requires a closed matching scalar u64 factory and exact fixed count", *span));
                    ScalarType::Error
                } else {
                    let count_type = expression_type_in_module_expected(
                        count, Some(&ScalarType::U64), scope, visible_names, folded_names, module, modules,
                        diagnostics, unsafe_context, overloads, inference,
                    );
                    expect_module_type(module, &ScalarType::U64, &count_type, expression_span(count), diagnostics);
                    inference.record_expression_type(&binding.value, &binding.declared_type, true);
                    binding.declared_type.clone()
                }
            } else if let Some(expected) = widening.as_ref() {
                expression_type_in_module_expected(
                    &binding.value, Some(expected), scope, visible_names, folded_names,
                    module, modules, diagnostics, unsafe_context, overloads, inference,
                )
            } else {
                TailConditionalTyping::Module { module, modules }.binding_primary_type(
                    binding, scope, visible_names, folded_names, diagnostics, unsafe_context,
                    overloads, inference,
                )
            };

            #[cfg(feature = "internal-checker")]
            if matches!(binding.receivers.as_slice(), [receiver] if receiver.contextual_storage.is_none())
                && actual == binding.declared_type
                && (actual == ScalarType::Bool || is_integer_type(&actual))
            {
                inference.note_ordinary_snapshot_read(&binding.value, scope);
            }
            validate_output_receivers_in_module(
                &binding.value,
                &binding.receivers,
                binding.span,
                scope,
                module,
                modules,
                diagnostics,
                inference,
                overloads,
            );
            expect_module_type(
                module,
                widening.as_ref().or_else(|| super::widened_fixed_copy(binding, &actual).map(|_| &actual))
                    .unwrap_or(&binding.declared_type),
                &actual,
                binding.span,
                diagnostics,
            );
            TailConditionalTyping::Module { module, modules }
                .validate_secondary_binding_initializers(
                    binding,
                    scope,
                    visible_names,
                    folded_names,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            if binding.contextual_storage().is_some() {
                return ScalarType::Unit;
            }
            if declare_module_name(
                module,
                &binding.name,
                binding.span,
                visible_names,
                folded_names,
                diagnostics,
            ) {
                scope.insert(binding.name.clone(), binding.declared_type.clone());
                for receiver in &binding.receivers {
                    scope.insert(receiver.name.clone(), receiver.ty.clone());
                }
            }
            ScalarType::Unit
        }
        ScalarBlockItem::Expression(expression) => expression_type_in_module(
            expression,
            scope,
            visible_names,
            folded_names,
            module,
            modules,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
        ScalarBlockItem::Assignment(assignment) => {
            let (ty, inferred_names) = assignment_type_in_module(
                assignment,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
                false,
            );
            if let Some((names, folded)) = inferred_names {
                *visible_names = names;
                *folded_names = folded;
            }
            ty
        }
    }
}

// Assignment receivers constrain each result of the selected match arm,
// not just the first value. A mixed RHS uses the explicit arm sequence width;
// a sole RHS can also forward an already typed multi-result call from its arms.
// A match contributes its actual ordered result sequence, irrespective of
// how many assignment destinations are already declared. The receiver only
// supplies type context; it may not decide the number of produced values.
fn assignment_branch_types(
    expression: &ScalarExpression,
    expected: &[Option<ScalarType>],
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<ScalarType> {
    if let ScalarExpression::If { condition, then_branch, else_branch, span } = expression {
        let scope = BlockLexicalScope::new(scope, names, folded_names);
        let before = diagnostics.len();
        let condition_ty = typing.expression_type(condition, Some(&ScalarType::Bool), &scope.types,
            &scope.names, &scope.folded_names, diagnostics, unsafe_context, overloads, inference);
        typing.expect_type(&ScalarType::Bool, &condition_ty, *span, diagnostics);
        let first = assignment_branch_arm_types(then_branch, expected, &scope.types, &scope.names,
            &scope.folded_names, typing, diagnostics, unsafe_context, overloads, inference);
        let second = assignment_branch_arm_types(else_branch, expected, &scope.types, &scope.names,
            &scope.folded_names, typing, diagnostics, unsafe_context, overloads, inference);
        if !match_output_sequences_equal(&first, &second) {
            diagnostics.push(typing.diagnostic("B0003", "conditional branches must return the same sequence of types", *span));
        }
        if let Some(first) = first.first() {
            inference.record_expression_type(expression, first, true);
        }
        if first.len() > 1 && before == diagnostics.len() {
            inference.record_tail_conditional_outputs(expression, &first);
        }
        return first;
    }
    assignment_match_types(expression, expected, scope, names, folded_names, typing,
        diagnostics, unsafe_context, overloads, inference)
}

fn assignment_match_types(
    expression: &ScalarExpression,
    expected: &[Option<ScalarType>],
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<ScalarType> {
    let ScalarExpression::Match { scrutinee, arms, span, .. } = expression else {
        unreachable!("expected assignment match");
    };
    let before = diagnostics.len();
    let ty = typing.expression_type(scrutinee, None, scope, names, folded_names,
        diagnostics, unsafe_context, overloads, inference);
    let enums: Box<dyn Iterator<Item = &ScalarEnum> + '_> = match typing {
        TailConditionalTyping::Program(program) => Box::new(program.enums.iter()),
        TailConditionalTyping::Module { module, modules } =>
            Box::new(module.enums.iter().chain(modules.iter().flat_map(|entry| entry.enums))),
    };
    let actual = check_match_arm_sequences(ty, enums, arms, *span, scope, names, folded_names,
        typing, diagnostics, |block, types, names, folded, diagnostics|
            assignment_branch_arm_types(block, expected, types, names, folded, typing,
                diagnostics, unsafe_context, overloads, inference));
    if let Some(first) = actual.first() {
        inference.record_expression_type(expression, first, true);
    }
    if actual.len() > 1 && diagnostics.len() == before {
        inference.record_tail_conditional_outputs(expression, &actual);
    }
    actual
}

fn assignment_branch_arm_types(
    block: &ScalarBlock,
    expected: &[Option<ScalarType>],
    types: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<ScalarType> {
    let mut scope = BlockLexicalScope::new(types, names, folded);
    let unsafe_context = unsafe_context || block.unsafe_context;
    let final_start = block.items.len() - block.final_output_values.len();
    for item in &block.items[..final_start] {
        match item {
            ScalarBlockItem::Expression(
                expression @ (ScalarExpression::If { .. } | ScalarExpression::UnitIf { .. }),
            ) => typing.expression_type(expression, Some(&ScalarType::Unit), &scope.types,
                &scope.names, &scope.folded_names, diagnostics, unsafe_context, overloads, inference),
            _ => scope.item_type(item, typing, diagnostics, unsafe_context, overloads, inference),
        };
    }
    if block.final_output_values.is_empty() {
        return vec![ScalarType::Unit];
    }
    let mut outputs = Vec::new();
    for (value, _) in block.final_expressions() {
        let offset = outputs.len();
        if matches!(value, ScalarExpression::Match { .. } | ScalarExpression::If { .. }) {
            outputs.extend(assignment_branch_types(value, expected.get(offset..).unwrap_or_default(),
                &scope.types, &scope.names, &scope.folded_names, typing, diagnostics,
                unsafe_context, overloads, inference));
            continue;
        }
        let context = expected.get(offset).and_then(Option::as_ref);
        if context.is_none() && is_float_literal_arithmetic(value, inference) {
            diagnostics.push(typing.diagnostic("B0003",
                "floating-point branch output requires an f32 or f64 type constraint", expression_span(value)));
            outputs.push(ScalarType::Error);
            continue;
        }
        let source = match typing {
            TailConditionalTyping::Program(program) => &program.source,
            TailConditionalTyping::Module { module, .. } => &module.source,
        };
        // The match may itself be one of several operands, so its arms must
        // determine their own output width; an outer suffix is not an arity.
        let receivers = assignment_call_receivers(value, source, overloads,
            expected.get(offset..).unwrap_or_default(), false);
        let mut type_value = |inference: &mut ScalarInferenceBuilder<'_>| {
            typing.expression_type(value, context, &scope.types, &scope.names, &scope.folded_names,
                diagnostics, unsafe_context, overloads, inference)
        };
        let actual = match receivers {
            Some((receivers, shape)) => inference.with_call_receivers(value, receivers, shape, type_value),
            None => type_value(inference),
        };
        let lanes = inference.assignment_result(value)
            .or_else(|| inference.checked_non_core_call_outputs(value));
        let actual_types = lanes.map(|lanes| lanes.outputs.iter().map(|out| out.ty.clone()).collect())
            .unwrap_or_else(|| vec![actual]);
        for ty in actual_types {
            let ty = match expected.get(outputs.len()).and_then(Option::as_ref) {
                Some(context) => {
                    typing.expect_type(context, &ty, expression_span(value), diagnostics);
                    // Storage follows the validated receiver representation, e.g.
                    // a fixed literal initializing an owning runtime array.
                    context.clone()
                }
                None => ty,
            };
            outputs.push(ty);
        }
    }
    outputs
}

/// An output candidate may use the receiver context for its own segment,
/// but the positions after that segment belong to later operands. Candidate
/// signatures define segment width even when overload arms have different arities.
fn assignment_call_receivers(
    value: &ScalarExpression,
    source: &SourceIdentity,
    overloads: &ScalarTypingView<'_>,
    remaining: &[Option<ScalarType>],
    last: bool,
) -> Option<(Vec<Option<ScalarType>>, OverloadReceivers)> {
    let ScalarExpression::Call { receiver, name, .. } = value else { return None; };
    if remaining.len() < 2 {
        return None;
    }
    overloads.for_call(source, receiver.as_deref(), name)?;
    let shape = if last { OverloadReceivers::RequiredPrefix } else { OverloadReceivers::AvailableSegment };
    Some((remaining.to_vec(), shape))
}

pub(super) fn assignment_type_in_module(
    assignment: &ScalarAssignment,
    scope: &mut BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
    capture_result: bool,
) -> (ScalarType, Option<InferredLexicalNames>) {
    let expected = assignment
        .targets
        .iter()
        .map(|target| {
            assignment_target_type_in_module(
                target,
                scope,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            )
        })
        .collect::<Vec<_>>();
    if let Some(compound) = &assignment.compound {
        match expected.first().and_then(Option::as_ref) {
            None => diagnostics.push(module_diagnostic(module, "B0001",
                "compound assignment requires existing destination storage", assignment.targets[0].target_span)),
            Some(ty) if !is_error_type(ty) && !is_integer_type(ty) && !is_float_type(ty) =>
                diagnostics.push(module_diagnostic(module, "B0002",
                    "compound arithmetic assignment requires a numeric destination", compound.span)),
            Some(_) => {}
        }
    }
    let previous = capture_result.then(|| {
        let mut outputs = Vec::with_capacity(expected.len());
        for (target, old) in assignment.targets.iter().zip(&expected) {
            if let Some(ty) = old {
                outputs.push(ScalarOutput { ty: ty.clone(), span: target.target_span });
            } else {
                diagnostics.push(module_diagnostic(module, "B0001",
                    "assignment result requires existing destination storage", target.target_span));
            }
        }
        ScalarOutputSequence { outputs, span: assignment.span }
    });
    validate_assignment_target_distinctness_in_module(assignment, scope, module, diagnostics);
    let mut position = 0;
    let outputs = assignment
        .values
        .iter()
        .enumerate()
        .map(|(operand, value)| {
            if matches!(value, ScalarExpression::Match { .. } | ScalarExpression::If { .. }) {
                let types = assignment_branch_types(value, expected.get(position..).unwrap_or_default(),
                    scope, visible_names, folded_names, TailConditionalTyping::Module { module, modules }, diagnostics,
                    unsafe_context, overloads, inference);
                position += types.len();
                let span = expression_span(value);
                return Some(types.into_iter().map(|ty| ScalarOutput { ty, span }).collect());
            }
            let mut type_value = |inference: &mut ScalarInferenceBuilder<'_>| expression_type_in_module_expected(
                value,
                expected.get(position).and_then(Option::as_ref),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let receivers = assignment_call_receivers(
                value, &module.source, overloads,
                expected.get(position..).unwrap_or_default(),
                operand + 1 == assignment.values.len(),
            );
            let actual = match receivers {
                Some((receivers, shape)) => inference.with_call_receivers(value, receivers, shape, type_value),
                None => type_value(inference),
            };
            let sequence = match inference.assignment_result(value)
                .or_else(|| inference.checked_non_core_call_outputs(value))
                .cloned().or_else(|| call_output_sequence_in_module(value, scope, module, modules, overloads)) {
                Some(outputs) => Some(outputs.outputs),
                None if matches!(value, ScalarExpression::Call { .. })
                    && is_error_type(&actual) =>
                {
                    None
                }
                None => Some(vec![ScalarOutput {
                    ty: actual,
                    span: expression_span(value),
                }]),
            };
            position += sequence.as_ref().map_or(1, Vec::len);
            sequence
        })
        .collect::<Option<Vec<_>>>()
        .map(|outputs| ScalarOutputSequence {
            outputs: outputs.into_iter().flatten().collect(),
            span: assignment.span,
        });
    let mut inferred_names = None;
    if let Some(outputs) = outputs {
        inference.record_assignment_outputs(&module.source, assignment, &outputs);
        if assignment.compound.is_some() && outputs.outputs.len() != 1 {
            diagnostics.push(module_diagnostic(module, "B0004",
                "compound assignment requires exactly one operand output", assignment.span));
        }
        if assignment.targets.len() > outputs.outputs.len() {
            diagnostics.push(module_diagnostic(
                module,
                "B0004",
                "call has fewer outputs than assignment targets",
                assignment.span,
            ));
        }
        for ((index, (target, expected)), output) in assignment
            .targets
            .iter()
            .zip(&expected)
            .enumerate()
            .zip(&outputs.outputs)
        {
            if let Some(expected) = expected {
                expect_module_type(
                    module,
                    expected,
                    &output.ty,
                    if index == 0 {
                        assignment.span
                    } else {
                        target.target_span
                    },
                    diagnostics,
                );
            } else if let (None, ScalarPlace::Name { name, span }) = (&assignment.compound, &target.place) {
                validate_identifier_style(&module.source, name, *span, diagnostics);
                let (names, folded) = inferred_names
                    .get_or_insert_with(|| (visible_names.clone(), folded_names.clone()));
                if declare_module_name(
                    module,
                    name,
                    *span,
                    names,
                    folded,
                    diagnostics,
                ) {
                    scope.insert(name.clone(), output.ty.clone());
                    inference.record_place_type(&target.place, &output.ty);
                }
            }
        }
    }
    let ty = match previous {
        Some(previous) => {
            let first = previous.outputs.first().map(|out| out.ty.clone()).unwrap_or(ScalarType::Error);
            inference.record_assignment_result(assignment, previous);
            first
        }
        None => ScalarType::Unit,
    };
    (ty, inferred_names)
}

fn assignment_target_type_in_module(
    target: &ScalarAssignmentTarget,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Option<ScalarType> {
    if let Some(receiver) = &target.receiver {
        if let Some(namespace) = module
            .namespace_bindings
            .iter()
            .find(|namespace| namespace.binding == *receiver)
        {
            let Some(target_module) = modules
                .iter()
                .find(|candidate| candidate.source == &namespace.target)
            else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0001",
                    "unknown assignment target",
                    target
                        .receiver_span
                        .expect("qualified assignment receiver span"),
                ));
                return Some(ScalarType::Error);
            };
            let Some(expected) = target_module.member_type(&target.target).cloned() else {
                diagnostics.push(unknown_member_diagnostic(
                    module,
                    target.target_span,
                    &target_module.source,
                ));
                return Some(ScalarType::Error);
            };
            if is_const_binding_name(&target.target) {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0007",
                    "assignment targets a SCREAMING_SNAKE_CASE const binding",
                    target.target_span,
                ));
            }
            inference.record_place_type(&target.place, &expected);
            if let ScalarPlace::Field { base, .. } = &target.place {
                if matches!(base.as_ref(), ScalarPlace::Name { .. }) {
                    inference.record_resolved_namespace_place(base, target_module.source);
                }
            }
            return Some(expected);
        }
    }
    match &target.place {
        ScalarPlace::Name { name, span } => {
            let expected = scope.get(name).cloned();
            if expected.is_some() && is_const_binding_name(name) {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0007",
                    "assignment targets a SCREAMING_SNAKE_CASE const binding",
                    *span,
                ));
            }
            if let Some(ty) = &expected {
                inference.record_place_type(&target.place, ty);
            }
            expected
        }
        place => Some(writable_place_type_in_module(
            place,
            target.span,
            scope,
            module,
            modules,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        )),
    }
}

fn validate_assignment_target_distinctness_in_module(
    assignment: &ScalarAssignment,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    let same_root = |left: &str, right: &str| {
        if scope.contains_key(left) || scope.contains_key(right) { return left == right; }
        let namespace = |name: &str| module.namespace_bindings.iter().find(|item| item.binding == name);
        match (namespace(left), namespace(right)) {
            (Some(left), Some(right)) => left.target == right.target,
            _ => left == right,
        }
    };
    for (span, message) in assignment_target_distinctness(assignment, scope, same_root) {
        diagnostics.push(module_diagnostic(module, "B0002", message, span));
    }
}

fn widened_local_literal_type(binding: &ScalarBinding) -> Option<ScalarType> {
    let (element, values, span) = super::widened_local_literal(binding).or_else(|| super::guarded_runtime_literal(binding))?;
    Some(ScalarType::Array {
        element: Box::new(element.clone()), length: values.len() as u64,
        length_span: span, span,
    })
}

fn array_len_address<'a>(
    expression: &ScalarExpression,
    arguments: &'a [ScalarExpression],
    scope: &BTreeMap<String, ScalarType>,
) -> Option<&'a ScalarExpression> {
    let ScalarExpression::Call { type_arguments, .. } = expression else { return None };
    let [address @ ScalarExpression::CheckedAddress {
        mutability: ScalarReferenceMutability::Shared, place, ..
    }] = arguments else { return None };
    if !type_arguments.is_empty() { return None; }
    match place {
        ScalarPlace::Name { .. } => Some(address),
        ScalarPlace::Dereference { pointer, .. } => {
            let ScalarExpression::Name { name, .. } = pointer.as_ref() else { return None };
            // Runtime views must acquire an exact extent transport after normal
            // checked reference analysis; a source pointer alone proves no count.
            matches!(scope.get(name), Some(ScalarType::CheckedReference { inner, .. })
                if matches!(inner.as_ref(), ScalarType::Array { .. } | ScalarType::RuntimeArray { .. }))
                .then_some(address)
        }
        _ => None,
    }
}

fn is_array_len_operand(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::CheckedReference { inner, .. }
        if matches!(inner.as_ref(), ScalarType::Array { .. } | ScalarType::RuntimeArray { .. }))
}

fn qualified_array_len_operand(
    expression: &ScalarExpression,
    arguments: &[ScalarExpression],
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Option<ScalarType> {
    let ScalarExpression::Call { type_arguments, .. } = expression else { return None; };
    if !type_arguments.is_empty() { return None; }
    let [address @ ScalarExpression::CheckedAddress { mutability: ScalarReferenceMutability::Shared,
        place: place @ ScalarPlace::Field { base, field: ScalarFieldReference::Unresolved { name, .. }, .. },
        .. }] = arguments else { return None; };
    let ScalarPlace::Name { name: qualifier, .. } = base.as_ref() else { return None; };
    if scope.contains_key(qualifier) { return None; }
    let namespace = module.namespace_bindings.iter().find(|namespace| &namespace.binding == qualifier)?;
    let owner = modules.iter().find(|candidate| candidate.source == &namespace.target)?;
    let ty = owner.members.get(name)?;
    if !matches!(ty, ScalarType::Array { .. } | ScalarType::RuntimeArray { .. }) {
        return None;
    }
    inference.record_resolved_namespace_place(base, owner.source);
    inference.record_place_type(place, ty);
    let reference = ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Shared,
        inner: Box::new(ty.clone()),
    };
    inference.record_expression_type(address, &reference, false);
    Some(reference)
}

fn type_core_free_all(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Option<ScalarType> {
    let ScalarExpression::Call { receiver, name, arguments, type_arguments, span, .. } = expression else {
        return None;
    };
    if receiver.as_deref() != Some("core") || name != "free_all" {
        return None;
    }
    let [allocator] = arguments.as_slice() else {
        diagnostics.push(typing.diagnostic("B0004", "core.free_all requires one allocator instance", *span));
        return Some(ScalarType::Error);
    };
    if !type_arguments.is_empty() {
        diagnostics.push(typing.diagnostic("B0004", "core.free_all does not accept type arguments", *span));
        return Some(ScalarType::Error);
    }
    let actual = typing.expression_type(
        allocator, None, scope, names, folded_names, diagnostics, unsafe_context, overloads, inference,
    );
    if is_error_type(&actual) { return Some(ScalarType::Error); }
    let ScalarType::Struct(id) = &actual else {
        diagnostics.push(typing.diagnostic("B0003", "core.free_all requires a struct allocator instance", expression_span(allocator)));
        return Some(ScalarType::Error);
    };
    let found = match typing {
        TailConditionalTyping::Program(program) => program.structs.iter().find(|record| &record.id == id),
        TailConditionalTyping::Module { modules, .. } => modules.iter().flat_map(|module| module.structs).find(|record| &record.id == id),
    };
    if !found.is_some_and(|record| allocator_protocol_field(record, "alloc").is_some()
        && allocator_protocol_field(record, "free_all").is_some())
    {
        diagnostics.push(typing.diagnostic("B0003", "core.free_all requires allocator fields alloc and free_all with their exact callable types", expression_span(allocator)));
        return Some(ScalarType::Error);
    }
    inference.record_core_call_signature(expression, vec![actual], &ScalarType::Unit, *span);
    Some(ScalarType::Unit)
}

fn type_core_region_memory(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Option<ScalarType> {
    let ScalarExpression::Call { receiver, name, type_arguments, arguments, span, .. } = expression else {
        return None;
    };
    if receiver.as_deref() != Some("core") {
        return None;
    }
    #[derive(Clone, Copy, Eq, PartialEq)]
    enum RegionOperation { Domain, Allocate, Release }
    use RegionOperation::*;
    let operation = match name.as_str() {
        "global_region" => Domain,
        "alloc" => Allocate,
        "free" if arguments.len() != 1 => Release,
        _ => return None,
    };
    let necessary = match operation { Domain => 0, Allocate => 3, Release => 2 };
    if arguments.len() != necessary || !type_arguments.is_empty() {
        diagnostics.push(typing.diagnostic("B0004", match operation {
            Domain => "core.global_region accepts no arguments",
            Allocate => "raw core.alloc requires size, alignment, and a storage region",
            Release => "raw core.free requires a raw pointer and its storage region",
        }, *span));
        return Some(ScalarType::Error);
    }
    let before = diagnostics.len();
    if operation != Domain && !unsafe_context {
        diagnostics.push(typing.diagnostic("B0012", &format!("core.{name} requires an unsafe block"), *span));
    }
    let mut parameters = Vec::with_capacity(necessary);
    for (index, argument) in arguments.iter().enumerate() {
        let byte_pointer = ScalarType::RawPointer(Box::new(ScalarType::U8));
        let expected = if operation == Release && index == 0 {
            is_null_expression(argument).then_some(&byte_pointer)
        } else if index + 1 == necessary {
            Some(&ScalarType::StorageRegion)
        } else {
            Some(&ScalarType::U64)
        };
        let actual = typing.expression_type(argument, expected, scope, names, folded_names,
            diagnostics, unsafe_context, overloads, inference);
        if operation == Release && index == 0 {
            if !is_error_type(&actual) && !matches!(actual, ScalarType::RawPointer(_)) {
                diagnostics.push(typing.diagnostic("B0003", "raw core.free requires a raw pointer",
                    expression_span(argument)));
            }
        } else if let Some(expected) = expected {
            typing.expect_type(expected, &actual, expression_span(argument), diagnostics);
        }
        parameters.push(actual);
    }
    if diagnostics.len() != before || parameters.iter().any(is_error_type) {
        return Some(ScalarType::Error);
    }
    let result = match operation {
        Domain => ScalarType::StorageRegion,
        Allocate => ScalarType::RawPointer(Box::new(ScalarType::U8)),
        Release => ScalarType::Unit,
    };
    inference.record_core_call_signature(expression, parameters, &result, *span);
    Some(result)
}

fn type_core_memory_in_module(
    expression: &ScalarExpression,
    operation: &str,
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let diagnostics_before_call = diagnostics.len();
    if matches!(operation, "alloc" | "invalidate" | "rebind") && !unsafe_context {
        diagnostics.push(module_diagnostic(
            module,
            "B0012",
            &format!("core.{operation} requires an unsafe block"),
            span,
        ));
    }
    let (parameters, result) = match operation {
        "free" => {
            let [pointer] = arguments else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0004",
                    "core.free requires one pointer",
                    span,
                ));
                return ScalarType::Error;
            };
            let actual = expression_type_in_module(
                pointer,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            // Only the raw overload requires the caller's unsafe promise.
            // The checked overload still generates its normal ownership event.
            if !unsafe_context && matches!(actual, ScalarType::RawPointer(_)) {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0012",
                    "core.free requires an unsafe block",
                    span,
                ));
            }
            if !matches!(
                actual,
                ScalarType::CheckedReference { .. }
            ) && !is_error_type(&actual)
            {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "checked core.free requires a checked allocation place",
                    expression_span(pointer),
                ));
                return ScalarType::Error;
            }
            if matches!(actual, ScalarType::CheckedReference { .. })
                && !matches!(
                    pointer,
                    ScalarExpression::CheckedAddress { .. } | ScalarExpression::Name { .. }
                )
            {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "core.free requires a checked allocation place",
                    expression_span(pointer),
                ));
                return ScalarType::Error;
            }
            (vec![actual], ScalarType::Unit)
        }
        "invalidate" | "rebind" => {
            let expected_arity = if operation == "invalidate" { 1 } else { 3 };
            if arguments.len() != expected_arity {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0004",
                    &format!("core.{operation} requires {expected_arity} arguments"),
                    span,
                ));
                return ScalarType::Error;
            }
            let address = &arguments[0];
            let actual = expression_type_in_module(
                address,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            if !is_error_type(&actual) && !matches!(actual, ScalarType::CheckedReference { .. }) {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    &format!("core.{operation} requires a checked reference to an allocation"),
                    expression_span(address),
                ));
            }
            let parameters = if operation == "rebind" {
                let raw = &arguments[1];
                let raw_type = expression_type_in_module(
                    raw,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                if !is_error_type(&raw_type) && !matches!(raw_type, ScalarType::RawPointer(_)) {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0003",
                        "core.rebind requires a raw backing address",
                        expression_span(raw),
                    ));
                }
                let length = &arguments[2];
                let length_type = expression_type_in_module_expected(
                    length,
                    Some(&ScalarType::U64),
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                expect_module_type(
                    module,
                    &ScalarType::U64,
                    &length_type,
                    expression_span(length),
                    diagnostics,
                );
                vec![actual, raw_type, length_type]
            } else {
                vec![actual]
            };
            (parameters, ScalarType::Unit)
        }
        "array_len" => {
            let [argument] = arguments else {
                diagnostics.push(module_diagnostic(module, "B0004", "core.array_len requires one checked array reference", span));
                return ScalarType::Error;
            };
            let actual = expression_type_in_module(argument, scope, visible_names, folded_names, module, modules, diagnostics, unsafe_context, overloads, inference);
            if !is_array_len_operand(&actual) && !is_error_type(&actual)
            {
                diagnostics.push(module_diagnostic(module, "B0003", "core.array_len requires a checked array reference", expression_span(argument)));
                return ScalarType::Error;
            }
            (vec![actual], ScalarType::U64)
        }
        "system_panic" => {
            if !arguments.is_empty() {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0004",
                    "core.system_panic accepts no arguments",
                    span,
                ));
                return ScalarType::Error;
            }
            (Vec::new(), ScalarType::Unit)
        }
        _ => unreachable!(),
    };
    if diagnostics.len() == diagnostics_before_call {
        inference.record_core_call_signature(expression, parameters, &result, span);
    }
    result
}

fn type_core_memory(
    expression: &ScalarExpression,
    operation: &str,
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let diagnostics_before_call = diagnostics.len();
    if matches!(operation, "alloc" | "invalidate" | "rebind") && !unsafe_context {
        diagnostics.push(diagnostic(
            program,
            "B0012",
            &format!("core.{operation} requires an unsafe block"),
            span,
        ));
    }
    let (parameters, result) = match operation {
        "free" => {
            let [pointer] = arguments else {
                diagnostics.push(diagnostic(
                    program,
                    "B0004",
                    "core.free requires one pointer",
                    span,
                ));
                return ScalarType::Error;
            };
            let actual = expression_type(
                pointer,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            // Only the raw overload requires the caller's unsafe promise.
            // The checked overload still generates its normal ownership event.
            if !unsafe_context && matches!(actual, ScalarType::RawPointer(_)) {
                diagnostics.push(diagnostic(
                    program,
                    "B0012",
                    "core.free requires an unsafe block",
                    span,
                ));
            }
            if !matches!(
                actual,
                ScalarType::CheckedReference { .. }
            ) && !is_error_type(&actual)
            {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "checked core.free requires a checked allocation place",
                    expression_span(pointer),
                ));
                return ScalarType::Error;
            }
            if matches!(actual, ScalarType::CheckedReference { .. })
                && !matches!(
                    pointer,
                    ScalarExpression::CheckedAddress { .. } | ScalarExpression::Name { .. }
                )
            {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "core.free requires a checked allocation place",
                    expression_span(pointer),
                ));
                return ScalarType::Error;
            }
            (vec![actual], ScalarType::Unit)
        }
        "invalidate" | "rebind" => {
            let expected_arity = if operation == "invalidate" { 1 } else { 3 };
            if arguments.len() != expected_arity {
                diagnostics.push(diagnostic(
                    program,
                    "B0004",
                    &format!("core.{operation} requires {expected_arity} arguments"),
                    span,
                ));
                return ScalarType::Error;
            }
            let address = &arguments[0];
            let actual = expression_type(
                address,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            if !is_error_type(&actual) && !matches!(actual, ScalarType::CheckedReference { .. }) {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    &format!("core.{operation} requires a checked reference to an allocation"),
                    expression_span(address),
                ));
            }
            let parameters = if operation == "rebind" {
                let raw = &arguments[1];
                let raw_type = expression_type(
                    raw,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                if !is_error_type(&raw_type) && !matches!(raw_type, ScalarType::RawPointer(_)) {
                    diagnostics.push(diagnostic(
                        program,
                        "B0003",
                        "core.rebind requires a raw backing address",
                        expression_span(raw),
                    ));
                }
                let length = &arguments[2];
                let length_type = expression_type_expected(
                    length,
                    &ScalarType::U64,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                expect_type(
                    program,
                    &ScalarType::U64,
                    &length_type,
                    expression_span(length),
                    diagnostics,
                );
                vec![actual, raw_type, length_type]
            } else {
                vec![actual]
            };
            (parameters, ScalarType::Unit)
        }
        "array_len" => {
            let [argument] = arguments else {
                diagnostics.push(diagnostic(program, "B0004", "core.array_len requires one checked array reference", span));
                return ScalarType::Error;
            };
            let actual = expression_type(argument, scope, visible_names, folded_names, program, diagnostics, unsafe_context, overloads, inference);
            if !is_array_len_operand(&actual) && !is_error_type(&actual)
            {
                diagnostics.push(diagnostic(program, "B0003", "core.array_len requires a checked array reference", expression_span(argument)));
                return ScalarType::Error;
            }
            (vec![actual], ScalarType::U64)
        }
        "system_panic" => {
            if !arguments.is_empty() {
                diagnostics.push(diagnostic(
                    program,
                    "B0004",
                    "core.system_panic accepts no arguments",
                    span,
                ));
                return ScalarType::Error;
            }
            (Vec::new(), ScalarType::Unit)
        }
        _ => unreachable!(),
    };
    if diagnostics.len() == diagnostics_before_call {
        inference.record_core_call_signature(expression, parameters, &result, span);
    }
    result
}

fn type_core_int_conversion_in_module(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if type_arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    if !is_integer_type(destination) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} has an invalid integer destination type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let diagnostics_before_call = diagnostics.len();
    let source_context = integer_conversion_source_context(operation, destination, &arguments[0]);
    let actual = expression_type_in_module_expected(
        &arguments[0],
        source_context.as_ref(),
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    let source_width = integer_width(&actual);
    let destination_width = integer_width(destination);
    if !is_error_type(&actual) && (source_width.is_none() || destination_width.is_none()) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} requires integer source and destination types"),
            expression_span(&arguments[0]),
        ));
    }
    if source_width.is_some_and(|source| {
        destination_width.is_some_and(|destination| match operation {
            "int_trunc" => source <= destination,
            "int_extend" => source >= destination,
            _ => unreachable!(),
        })
    }) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} requires a destination with the appropriate integer width"),
            type_arguments[0].span,
        ));
    }
    if is_error_type(&actual) || source_width.is_none() {
        ScalarType::Error
    } else {
        if diagnostics.len() == diagnostics_before_call {
            inference.record_core_call_signature(expression, vec![actual], destination, span);
        }
        destination.clone()
    }
}

fn is_bitcast_scalar(ty: &ScalarType) -> bool {
    is_integer_type(ty)
        || matches!(
            ty,
            ScalarType::Char | ScalarType::Bool | ScalarType::F32 | ScalarType::F64
        )
}

fn packed_bitcast_backing<'a>(
    ty: &ScalarType,
    mut structures: impl Iterator<Item = &'a ScalarStruct>,
) -> Option<&'a ScalarType> {
    let ScalarType::Struct(id) = ty else { return None };
    structures.find(|entry| entry.id == *id)?.bit_backing.as_ref()
}

fn type_core_bitcast_in_module(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if type_arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    let packed_destination = packed_bitcast_backing(destination, modules.iter().flat_map(|entry| entry.structs.iter()));
    if !is_bitcast_scalar(destination) && packed_destination.is_none() {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} has an invalid bitcast destination type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let diagnostics_before_call = diagnostics.len();
    let actual = expression_type_in_module_expected(
        &arguments[0],
        None,
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    if is_error_type(&actual) {
        return ScalarType::Error;
    }
    let packed_source = packed_bitcast_backing(&actual, modules.iter().flat_map(|entry| entry.structs.iter()));
    if packed_source.is_some() || packed_destination.is_some() {
        if !packed_source.is_some_and(|backing| scalar_type_equal(backing, destination))
            && !packed_destination.is_some_and(|backing| scalar_type_equal(backing, &actual))
        {
            diagnostics.push(module_diagnostic(module, "B0003",
                "a packed bit cast requires the exact unsigned backing type", type_arguments[0].span));
            return ScalarType::Error;
        }
        if diagnostics.len() == diagnostics_before_call {
            inference.record_core_call_signature(expression, vec![actual], destination, span);
        }
        return destination.clone();
    }
    if !is_bitcast_scalar(&actual) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} requires a compatible scalar source type"),
            expression_span(&arguments[0]),
        ));
        return ScalarType::Error;
    }
    let sizes_match = match (
        layout_for_type(&actual, module.target_layout),
        layout_for_type(destination, module.target_layout),
    ) {
        (Ok(source), Ok(destination)) => source.size == destination.size,
        _ => false,
    };
    if !sizes_match {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} requires source and destination types of equal size"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if diagnostics.len() == diagnostics_before_call {
        inference.record_core_call_signature(expression, vec![actual], destination, span);
    }
    destination.clone()
}

fn type_core_pointer_cast_in_module(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let diagnostics_before_call = diagnostics.len();
    if !unsafe_context {
        diagnostics.push(module_diagnostic(
            module,
            "B0012",
            &format!("core.{operation} requires an unsafe block"),
            span,
        ));
    }
    if type_arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    let source_context = match destination {
        ScalarType::RawPointer(_) => destination.clone(),
        ScalarType::CheckedReference { inner, .. } => ScalarType::RawPointer(inner.clone()),
        _ => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                &format!("core.{operation} has an invalid pointer destination type"),
                type_arguments[0].span,
            ));
            return ScalarType::Error;
        }
    };
    if arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let actual = expression_type_in_module_expected(
        &arguments[0],
        Some(&source_context),
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    if is_error_type(&actual) {
        return ScalarType::Error;
    }
    if !matches!(actual, ScalarType::RawPointer(_)) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} requires a raw pointer source type"),
            expression_span(&arguments[0]),
        ));
        return ScalarType::Error;
    }
    if diagnostics.len() == diagnostics_before_call {
        inference.record_core_call_signature(expression, vec![actual], destination, span);
    }
    destination.clone()
}
fn float_conversion_destination_matches(operation: &str, destination: &ScalarType) -> bool {
    match operation {
        "uint_to_float" | "sint_to_float" => is_float_type(destination),
        "float_to_sint_trunc" => matches!(
            destination,
            ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::I128
        ),
        "float_to_uint_trunc" => matches!(
            destination,
            ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128
        ),
        "float_trunc" => *destination == ScalarType::F32,
        "float_extend" => *destination == ScalarType::F64,
        _ => unreachable!(),
    }
}

fn float_conversion_source_matches(operation: &str, actual: &ScalarType) -> bool {
    match operation {
        "uint_to_float" => matches!(
            actual,
            ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 | ScalarType::U128
        ),
        "sint_to_float" => matches!(
            actual,
            ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::I128
        ),
        "float_to_sint_trunc" | "float_to_uint_trunc" | "float_trunc" | "float_extend" => {
            is_float_type(actual)
        }
        _ => unreachable!(),
    }
}

fn float_conversion_direction_mismatched(
    operation: &str,
    destination: &ScalarType,
    actual: &ScalarType,
) -> bool {
    if !is_float_type(destination) || !is_float_type(actual) {
        return false;
    }
    match operation {
        "float_trunc" => !(*destination == ScalarType::F32 && *actual == ScalarType::F64),
        "float_extend" => !(*destination == ScalarType::F64 && *actual == ScalarType::F32),
        _ => false,
    }
}

fn type_core_float_conversion_in_module(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if type_arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    if !float_conversion_destination_matches(operation, destination) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} has an invalid destination type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let diagnostics_before_call = diagnostics.len();
    let source_context = integer_conversion_source_context(operation, destination, &arguments[0]);
    let actual = expression_type_in_module_expected(
        &arguments[0],
        source_context.as_ref(),
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    let source_valid = float_conversion_source_matches(operation, &actual);
    if !is_error_type(&actual) && !source_valid {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} requires a compatible source type"),
            expression_span(&arguments[0]),
        ));
    }
    if float_conversion_direction_mismatched(operation, destination, &actual) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} requires a destination with the appropriate float width"),
            type_arguments[0].span,
        ));
    }
    if is_error_type(&actual) || !source_valid {
        ScalarType::Error
    } else {
        if diagnostics.len() == diagnostics_before_call {
            inference.record_core_call_signature(expression, vec![actual], destination, span);
        }
        destination.clone()
    }
}

fn type_core_float_conversion(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if type_arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    if !float_conversion_destination_matches(operation, destination) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} has an invalid destination type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let diagnostics_before_call = diagnostics.len();
    let source_context = integer_conversion_source_context(operation, destination, &arguments[0]);
    let actual = match source_context {
        Some(source) => expression_type_expected(
            &arguments[0],
            &source,
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
        None => expression_type(
            &arguments[0],
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
    };
    let source_valid = float_conversion_source_matches(operation, &actual);
    if !is_error_type(&actual) && !source_valid {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} requires a compatible source type"),
            expression_span(&arguments[0]),
        ));
    }
    if float_conversion_direction_mismatched(operation, destination, &actual) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} requires a destination with the appropriate float width"),
            type_arguments[0].span,
        ));
    }
    if is_error_type(&actual) || !source_valid {
        ScalarType::Error
    } else {
        if diagnostics.len() == diagnostics_before_call {
            inference.record_core_call_signature(expression, vec![actual], destination, span);
        }
        destination.clone()
    }
}

fn type_core_int_conversion(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if type_arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    if !is_integer_type(destination) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} has an invalid integer destination type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let diagnostics_before_call = diagnostics.len();
    let source_context = integer_conversion_source_context(operation, destination, &arguments[0]);
    let actual = match source_context {
        Some(source) => expression_type_expected(
            &arguments[0],
            &source,
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
        None => expression_type(
            &arguments[0],
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
    };
    let source_width = integer_width(&actual);
    let destination_width = integer_width(destination);
    if !is_error_type(&actual) && (source_width.is_none() || destination_width.is_none()) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} requires integer source and destination types"),
            expression_span(&arguments[0]),
        ));
    }
    if source_width.is_some_and(|source| {
        destination_width.is_some_and(|destination| match operation {
            "int_trunc" => source <= destination,
            "int_extend" => source >= destination,
            _ => unreachable!(),
        })
    }) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} requires a destination with the appropriate integer width"),
            type_arguments[0].span,
        ));
    }
    if is_error_type(&actual) || source_width.is_none() {
        ScalarType::Error
    } else {
        if diagnostics.len() == diagnostics_before_call {
            inference.record_core_call_signature(expression, vec![actual], destination, span);
        }
        destination.clone()
    }
}

fn type_core_bitcast(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if type_arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    let packed_destination = packed_bitcast_backing(destination, program.structs.iter());
    if !is_bitcast_scalar(destination) && packed_destination.is_none() {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} has an invalid bitcast destination type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let diagnostics_before_call = diagnostics.len();
    let actual = expression_type(
        &arguments[0],
        scope,
        visible_names,
        folded_names,
        program,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    if is_error_type(&actual) {
        return ScalarType::Error;
    }
    let packed_source = packed_bitcast_backing(&actual, program.structs.iter());
    if packed_source.is_some() || packed_destination.is_some() {
        if !packed_source.is_some_and(|backing| scalar_type_equal(backing, destination))
            && !packed_destination.is_some_and(|backing| scalar_type_equal(backing, &actual))
        {
            diagnostics.push(diagnostic(program, "B0003",
                "a packed bit cast requires the exact unsigned backing type", type_arguments[0].span));
            return ScalarType::Error;
        }
        if diagnostics.len() == diagnostics_before_call {
            inference.record_core_call_signature(expression, vec![actual], destination, span);
        }
        return destination.clone();
    }
    if !is_bitcast_scalar(&actual) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} requires a compatible scalar source type"),
            expression_span(&arguments[0]),
        ));
        return ScalarType::Error;
    }
    let sizes_match = match (
        layout_for_type(&actual, program.target_layout),
        layout_for_type(destination, program.target_layout),
    ) {
        (Ok(source), Ok(destination)) => source.size == destination.size,
        _ => false,
    };
    if !sizes_match {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} requires source and destination types of equal size"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if diagnostics.len() == diagnostics_before_call {
        inference.record_core_call_signature(expression, vec![actual], destination, span);
    }
    destination.clone()
}

fn type_core_pointer_cast(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let diagnostics_before_call = diagnostics.len();
    if !unsafe_context {
        diagnostics.push(diagnostic(
            program,
            "B0012",
            &format!("core.{operation} requires an unsafe block"),
            span,
        ));
    }
    if type_arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one destination type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let destination = &type_arguments[0].ty;
    let source_context = match destination {
        ScalarType::RawPointer(_) => destination.clone(),
        ScalarType::CheckedReference { inner, .. } => ScalarType::RawPointer(inner.clone()),
        _ => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                &format!("core.{operation} has an invalid pointer destination type"),
                type_arguments[0].span,
            ));
            return ScalarType::Error;
        }
    };
    if arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one value argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let actual = expression_type_expected(
        &arguments[0],
        &source_context,
        scope,
        visible_names,
        folded_names,
        program,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    if is_error_type(&actual) {
        return ScalarType::Error;
    }
    if !matches!(actual, ScalarType::RawPointer(_)) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} requires a raw pointer source type"),
            expression_span(&arguments[0]),
        ));
        return ScalarType::Error;
    }
    if diagnostics.len() == diagnostics_before_call {
        inference.record_core_call_signature(expression, vec![actual], destination, span);
    }
    destination.clone()
}
fn type_core_raw_memory_in_module(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let diagnostics_before_call = diagnostics.len();
    if !unsafe_context {
        diagnostics.push(module_diagnostic(
            module,
            "B0012",
            &format!("core.{operation} requires an unsafe block"),
            span,
        ));
    }
    if type_arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            &format!("core.{operation} requires one pointee type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let pointee = &type_arguments[0].ty;
    if matches!(operation, "load" | "store")
        && matches!(
            pointee,
            ScalarType::Unit | ScalarType::Callable { .. } | ScalarType::Error
        )
    {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            &format!("core.{operation} has an invalid pointee type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if operation == "offset" && arguments.len() != 2 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            "core.offset requires a pointer and an offset",
            span,
        ));
        return ScalarType::Error;
    }
    if operation == "load" && arguments.len() != 1 {
        diagnostics.push(module_diagnostic(
            module,
            "B0004",
            "core.load requires one pointer",
            span,
        ));
        return ScalarType::Error;
    }
    if operation == "store" && arguments.len() != 2 {
        diagnostics.push(module_diagnostic(module,
            "B0004", "core.store requires one pointer and one value", span));
        return ScalarType::Error;
    }
    let pointer = expression_type_in_module(
        &arguments[0],
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    let mut valid = true;
    if !is_error_type(&pointer) {
        match &pointer {
            ScalarType::RawPointer(inner) => {
                if !is_error_type(pointee) && !scalar_type_equal(inner, pointee) {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0003",
                        &format!("core.{operation} requires a raw pointer to the pointee type"),
                        expression_span(&arguments[0]),
                    ));
                    valid = false;
                }
            }
            _ => {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    &format!("core.{operation} requires a raw pointer"),
                    expression_span(&arguments[0]),
                ));
                valid = false;
            }
        }
    }
    let expected_operand = match operation {
        "offset" => Some(&ScalarType::I64),
        "store" => Some(pointee),
        _ => None,
    };
    let operand = expected_operand.map(|expected| {
        let operand = expression_type_in_module_expected(
            &arguments[1], Some(expected), scope, visible_names, folded_names, module, modules,
            diagnostics, unsafe_context, overloads, inference,
        );
        expect_module_type(module, expected, &operand, expression_span(&arguments[1]), diagnostics);
        if is_error_type(&operand) || !scalar_type_equal(&operand, expected) {
            valid = false;
        }
        operand
    });
    if !valid || is_error_type(&pointer) || is_error_type(pointee) {
        return ScalarType::Error;
    }
    let result = match operation {
        "offset" => ScalarType::RawPointer(Box::new(pointee.clone())),
        "store" => ScalarType::Unit,
        _ => pointee.clone(),
    };
    if diagnostics.len() == diagnostics_before_call {
        let parameters = match operand {
            Some(operand) => vec![pointer, operand],
            None => vec![pointer],
        };
        inference.record_core_call_signature(expression, parameters, &result, span);
    }
    result
}

fn type_core_raw_memory(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let diagnostics_before_call = diagnostics.len();
    if !unsafe_context {
        diagnostics.push(diagnostic(
            program,
            "B0012",
            &format!("core.{operation} requires an unsafe block"),
            span,
        ));
    }
    if type_arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            &format!("core.{operation} requires one pointee type argument"),
            span,
        ));
        return ScalarType::Error;
    }
    let pointee = &type_arguments[0].ty;
    if matches!(operation, "load" | "store")
        && matches!(
            pointee,
            ScalarType::Unit | ScalarType::Callable { .. } | ScalarType::Error
        )
    {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            &format!("core.{operation} has an invalid pointee type"),
            type_arguments[0].span,
        ));
        return ScalarType::Error;
    }
    if operation == "offset" && arguments.len() != 2 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            "core.offset requires a pointer and an offset",
            span,
        ));
        return ScalarType::Error;
    }
    if operation == "load" && arguments.len() != 1 {
        diagnostics.push(diagnostic(
            program,
            "B0004",
            "core.load requires one pointer",
            span,
        ));
        return ScalarType::Error;
    }
    if operation == "store" && arguments.len() != 2 {
        diagnostics.push(diagnostic(program,
            "B0004", "core.store requires one pointer and one value", span));
        return ScalarType::Error;
    }
    let pointer = expression_type(
        &arguments[0],
        scope,
        visible_names,
        folded_names,
        program,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    let mut valid = true;
    if !is_error_type(&pointer) {
        match &pointer {
            ScalarType::RawPointer(inner) => {
                if !is_error_type(pointee) && !scalar_type_equal(inner, pointee) {
                    diagnostics.push(diagnostic(
                        program,
                        "B0003",
                        &format!("core.{operation} requires a raw pointer to the pointee type"),
                        expression_span(&arguments[0]),
                    ));
                    valid = false;
                }
            }
            _ => {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    &format!("core.{operation} requires a raw pointer"),
                    expression_span(&arguments[0]),
                ));
                valid = false;
            }
        }
    }
    let expected_operand = match operation {
        "offset" => Some(&ScalarType::I64),
        "store" => Some(pointee),
        _ => None,
    };
    let operand = expected_operand.map(|expected| {
        let operand = expression_type_expected(
            &arguments[1], expected, scope, visible_names, folded_names, program,
            diagnostics, unsafe_context, overloads, inference,
        );
        expect_type(program, expected, &operand, expression_span(&arguments[1]), diagnostics);
        if is_error_type(&operand) || !scalar_type_equal(&operand, expected) {
            valid = false;
        }
        operand
    });
    if !valid || is_error_type(&pointer) || is_error_type(pointee) {
        return ScalarType::Error;
    }
    let result = match operation {
        "offset" => ScalarType::RawPointer(Box::new(pointee.clone())),
        "store" => ScalarType::Unit,
        _ => pointee.clone(),
    };
    if diagnostics.len() == diagnostics_before_call {
        let parameters = match operand {
            Some(operand) => vec![pointer, operand],
            None => vec![pointer],
        };
        inference.record_core_call_signature(expression, parameters, &result, span);
    }
    result
}

fn type_core_layout_query(
    expression: &ScalarExpression,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Option<ScalarType> {
    let ScalarExpression::Call { receiver, name, type_arguments, arguments, span, .. } = expression else {
        return None;
    };
    if receiver.as_deref() != Some("core") || !matches!(name.as_str(), "size_of" | "align_of") {
        return None;
    }
    if type_arguments.len() != 1 || !arguments.is_empty() {
        diagnostics.push(typing.diagnostic("B0004",
            &format!("core.{name} requires one type argument and no value arguments"), *span));
        return Some(ScalarType::Error);
    }
    inference.record_core_call_signature(expression, Vec::new(), &ScalarType::U64, *span);
    Some(ScalarType::U64)
}

fn type_core_float_rounding(
    expression: &ScalarExpression,
    expected: Option<&ScalarType>,
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Option<ScalarType> {
    let ScalarExpression::Call { receiver, name, type_arguments, arguments, span, .. } = expression else {
        return None;
    };
    if receiver.as_deref() != Some("core")
        || CoreOperationId::from_name(name).and_then(CoreOperationId::float_rounding_intrinsic).is_none() {
        return None;
    }
    let [operand] = arguments.as_slice() else {
        diagnostics.push(typing.diagnostic("B0004",
            &format!("core.{name} requires one floating-point operand"), *span));
        return Some(ScalarType::Error);
    };
    if !type_arguments.is_empty() {
        diagnostics.push(typing.diagnostic("B0004",
            &format!("core.{name} does not accept type arguments"), type_arguments[0].span));
        return Some(ScalarType::Error);
    }
    let expected = expected.filter(|ty| is_float_type(ty));
    let diagnostics_before = diagnostics.len();
    let actual = typing.expression_type(operand, expected, scope, names, folded_names,
        diagnostics, unsafe_context, overloads, inference);
    if is_error_type(&actual) {
        if diagnostics.len() == diagnostics_before {
            diagnostics.push(typing.diagnostic("B0003",
                &format!("core.{name} needs an f32 or f64 operand context"), expression_span(operand)));
        }
        return Some(ScalarType::Error);
    }
    if !is_float_type(&actual) {
        diagnostics.push(typing.diagnostic("B0003",
            &format!("core.{name} requires an f32 or f64 operand"), expression_span(operand)));
        return Some(ScalarType::Error);
    }
    inference.record_core_call_signature(expression, vec![actual.clone()], &actual, *span);
    Some(actual)
}

fn type_core_integer_arithmetic(
    expression: &ScalarExpression,
    operation: &str,
    type_arguments: &[ScalarTypeArgument],
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let [type_argument] = type_arguments else {
        diagnostics.push(typing.diagnostic("B0004",
            &format!("core.{operation} requires one integer type argument"), span));
        return ScalarType::Error;
    };
    // A nominal parameter that is in the callable's value signature is
    // still symbolic here. Its concrete arithmetic obligation is discharged
    // when the complete specialization is materialized, before LLVM emission.
    let symbolic = matches!(&type_argument.ty, ScalarType::Named { .. })
        && scope.values().any(|scoped| scalar_type_equal(scoped, &type_argument.ty));
    if integer_width(&type_argument.ty).is_none() && !symbolic {
        diagnostics.push(typing.diagnostic("B0003",
            &format!("core.{operation} requires an integer type"), type_argument.span));
        return ScalarType::Error;
    }
    let [left, right] = arguments else {
        diagnostics.push(typing.diagnostic("B0004",
            &format!("core.{operation} requires two operands"), span));
        return ScalarType::Error;
    };
    let before = diagnostics.len();
    let ty = &type_argument.ty;
    for operand in [left, right] {
        let actual = typing.expression_type(operand, Some(ty), scope, names,
            folded_names, diagnostics, unsafe_context, overloads, inference);
        typing.expect_type(ty, &actual, expression_span(operand), diagnostics);
        if is_error_type(&actual) && diagnostics.len() == before {
            return ScalarType::Error;
        }
    }
    if diagnostics.len() != before {
        return ScalarType::Error;
    }
    inference.record_core_call_signature(expression, vec![ty.clone(), ty.clone()], ty, span);
    ty.clone()
}

fn integer_conversion_source_context(
    operation: &str,
    destination: &ScalarType,
    expression: &ScalarExpression,
) -> Option<ScalarType> {
    if matches!(
        operation,
        "float_to_sint_trunc" | "float_to_uint_trunc" | "float_trunc" | "float_extend"
    ) {
        return float_conversion_source_context(operation, expression);
    }
    let value = match expression {
        ScalarExpression::Integer { value, .. } => value.clone(),
        ScalarExpression::Unary {
            operator: UnaryOperator::Negate,
            operand,
            ..
        } => match operand.as_ref() {
            ScalarExpression::Integer { value, .. } => -value,
            _ => return None,
        },
        _ => return None,
    };
    let source_types: &[ScalarType] = match operation {
        "int_trunc" => &[
            ScalarType::I64,
            ScalarType::U64,
            ScalarType::I128,
            ScalarType::U128,
        ],
        "int_extend" => &[
            ScalarType::I32,
            ScalarType::U32,
            ScalarType::I64,
            ScalarType::U64,
            ScalarType::I128,
            ScalarType::U128,
        ],
        "uint_to_float" => &[ScalarType::U32, ScalarType::U64, ScalarType::U128],
        "sint_to_float" => &[ScalarType::I32, ScalarType::I64, ScalarType::I128],
        _ => unreachable!(),
    };
    source_types
        .iter()
        .find(|source| {
            let Some(source_width) = integer_width(source) else {
                return false;
            };
            let width_matches = match operation {
                "int_trunc" | "int_extend" => {
                    let Some(destination_width) = integer_width(destination) else {
                        return false;
                    };
                    match operation {
                        "int_trunc" => source_width > destination_width,
                        "int_extend" => source_width < destination_width,
                        _ => unreachable!(),
                    }
                }
                "uint_to_float" | "sint_to_float" => true,
                _ => unreachable!(),
            };
            width_matches && integer_literal_fits_type(&value, source)
        })
        .cloned()
}

fn is_float_arithmetic_operator(operator: &BinaryOperator) -> bool {
    matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
        | BinaryOperator::Divide | BinaryOperator::Remainder)
}

// Leaves and obvious non-float shapes need no cache access. Check both
// children shallowly before following a composite, so ordinary arithmetic
// spines with a named or integer operand have no recursive shape walk.
fn is_homogeneous_integer_operator(operator: &BinaryOperator) -> bool {
    matches!(
        operator,
        BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) | BinaryOperator::BitAnd
            | BinaryOperator::BitOr
            | BinaryOperator::BitXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
    )
}

fn is_integer_literal_operand(expression: &ScalarExpression) -> bool {
    match expression {
        ScalarExpression::Integer { .. } => true,
        ScalarExpression::Unary {
            operator: UnaryOperator::Negate | UnaryOperator::BitwiseNot,
            operand,
            ..
        } => matches!(operand.as_ref(), ScalarExpression::Integer { .. }),
        _ => false,
    }
}

fn check_integer_mode_operands(
    left: &ScalarExpression,
    right: &ScalarExpression,
    expected: Option<&ScalarType>,
    mut check: impl FnMut(&ScalarExpression, Option<&ScalarType>) -> ScalarType,
) -> (ScalarType, ScalarType) {
    if let Some(expected) = expected.filter(|ty| is_integer_type(ty) || is_float_type(ty)) {
        (check(left, Some(expected)), check(right, Some(expected)))
    } else {
        infer_homogeneous_integer_operands(left, right, check)
    }
}

fn integer_mode_result(left: ScalarType, right: ScalarType, mismatch: impl FnOnce()) -> ScalarType {
    if left == right && is_integer_type(&left) {
        left
    } else {
        if !is_error_type(&left) && !is_error_type(&right) {
            mismatch();
        }
        ScalarType::Error
    }
}

fn raw_pointer_binary_result(
    operator: &BinaryOperator,
    left: &ScalarType,
    right: &ScalarType,
    unsafe_context: bool,
    mut diagnose: impl FnMut(&str, &str),
) -> Option<ScalarType> {
    let left_raw = matches!(left, ScalarType::RawPointer(_));
    let right_raw = matches!(right, ScalarType::RawPointer(_));
    if !(left_raw || right_raw) || !matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract) {
        return None;
    }
    if !unsafe_context {
        diagnose("B0012", "raw pointer arithmetic requires an unsafe block");
        return Some(ScalarType::Error);
    }
    match operator {
        BinaryOperator::Add | BinaryOperator::Subtract if left_raw && is_integer_type(right) => {
            Some(left.clone())
        }
        BinaryOperator::Subtract if left_raw && right_raw && scalar_type_equal(left, right) => Some(ScalarType::I64),
        _ => {
            diagnose("B0003", "raw pointer arithmetic requires a pointer and an integer, or subtraction of matching raw pointers");
            Some(ScalarType::Error)
        }
    }
}

fn infer_homogeneous_integer_operands(
    left: &ScalarExpression,
    right: &ScalarExpression,
    mut check: impl FnMut(&ScalarExpression, Option<&ScalarType>) -> ScalarType,
) -> (ScalarType, ScalarType) {
    let left_literal = is_integer_literal_operand(left);
    let right_literal = is_integer_literal_operand(right);
    if left_literal && !right_literal {
        let right_type = check(right, None);
        let left_type = check(left, is_integer_type(&right_type).then_some(&right_type));
        (left_type, right_type)
    } else {
        let left_type = check(left, None);
        let right_type = check(
            right,
            (!left_literal && right_literal && is_integer_type(&left_type)).then_some(&left_type),
        );
        (left_type, right_type)
    }
}

fn float_literal_leaf(expression: &ScalarExpression) -> Option<bool> {
    match expression {
        ScalarExpression::Float { .. } => Some(true),
        ScalarExpression::Unary { operator: UnaryOperator::Negate, .. } => None,
        ScalarExpression::Binary { operator, .. } if is_float_arithmetic_operator(operator) => None,
        _ => Some(false),
    }
}

fn is_float_literal_arithmetic(
    expression: &ScalarExpression,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> bool {
    if let Some(shape) = float_literal_leaf(expression) {
        return shape;
    }
    match expression {
        ScalarExpression::Unary { operand, .. } => {
            if let Some(shape) = float_literal_leaf(operand) {
                return shape;
            }
            inference.memoized_float_literal_shape(expression, |inference| {
                is_float_literal_arithmetic(operand, inference)
            })
        }
        ScalarExpression::Binary { left, right, .. } => {
            match (float_literal_leaf(left), float_literal_leaf(right)) {
                (Some(false), _) | (_, Some(false)) => return false,
                (Some(true), Some(true)) => return true,
                _ => {}
            }
            inference.memoized_float_literal_shape(expression, |inference| {
                is_float_literal_arithmetic(left, inference)
                    && is_float_literal_arithmetic(right, inference)
            })
        }
        _ => unreachable!("only composite float literal candidates reach the shape walk"),
    }
}

// A branch consisting solely of an unsuffixed float expression can receive
// its width from the other branch, just as an arithmetic operand can.
fn is_contextual_float_arm(
    block: &ScalarBlock,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> bool {
    match (block.items.as_slice(), block.terminated_items.as_slice()) {
        ([ScalarBlockItem::Expression(expression)], [false]) => {
            is_float_literal_arithmetic(expression, inference)
        }
        _ => false,
    }
}

fn float_literal_arithmetic_operands(
    operator: &BinaryOperator,
    left: &ScalarExpression,
    right: &ScalarExpression,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> (bool, bool) {
    if !is_float_arithmetic_operator(operator) {
        return (false, false);
    }
    (
        is_float_literal_arithmetic(left, inference),
        is_float_literal_arithmetic(right, inference),
    )
}

// The sibling fixes the width: contextual literals do not choose a numeric
// type or convert a typed operand. Check each operand only once.
fn infer_float_literal_arithmetic(
    literal_operands: (bool, bool),
    left: &ScalarExpression,
    right: &ScalarExpression,
    mut check: impl FnMut(&ScalarExpression, Option<&ScalarType>) -> ScalarType,
) -> Option<Result<ScalarType, ()>> {
    let (literal, sibling) = match literal_operands {
        (true, false) => (left, right),
        (false, true) => (right, left),
        (true, true) => return Some(Err(())),
        (false, false) => return None,
    };
    let ty = check(sibling, None);
    Some(if is_error_type(&ty) {
        Ok(ty)
    } else if is_float_type(&ty) {
        Ok(check(literal, Some(&ty)))
    } else {
        Err(())
    })
}

fn required_binary_arithmetic_type<'a>(
    expected: Option<&'a ScalarType>,
    left: &'a ScalarType,
) -> Option<&'a ScalarType> {
    expected.or_else(|| {
        if integer_width(left).is_some() || is_float_type(left) {
            Some(left)
        } else {
            Some(&ScalarType::I32)
        }
    })
}

fn float_conversion_source_context(
    operation: &str,
    expression: &ScalarExpression,
) -> Option<ScalarType> {
    let is_float_literal = match expression {
        ScalarExpression::Float { .. } => true,
        ScalarExpression::Unary {
            operator: UnaryOperator::Negate,
            operand,
            ..
        } => matches!(operand.as_ref(), ScalarExpression::Float { .. }),
        _ => false,
    };
    if !is_float_literal {
        return None;
    }
    match operation {
        "float_trunc" => Some(ScalarType::F64),
        "float_extend" => Some(ScalarType::F32),
        "float_to_sint_trunc" | "float_to_uint_trunc" => {
            let value = match expression {
                ScalarExpression::Float { value, .. } => *value,
                ScalarExpression::Unary {
                    operator: UnaryOperator::Negate,
                    operand,
                    ..
                } => match operand.as_ref() {
                    ScalarExpression::Float { value, .. } => -*value,
                    _ => return None,
                },
                _ => return None,
            };
            [ScalarType::F32, ScalarType::F64]
                .into_iter()
                .find(|source| float_literal_fits_type(value, source))
        }
        _ => unreachable!(),
    }
}

fn float_literal_fits_type(value: f64, ty: &ScalarType) -> bool {
    match ty {
        ScalarType::F32 => (value as f32).is_finite(),
        ScalarType::F64 => value.is_finite(),
        _ => false,
    }
}

pub(super) fn concrete_integer_literal(expression: &ScalarExpression) -> Option<std::borrow::Cow<'_, BigInt>> {
    match expression {
        ScalarExpression::Integer { value, .. } => Some(std::borrow::Cow::Borrowed(value)),
        ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. } => {
            let ScalarExpression::Integer { value, .. } = operand.as_ref() else {
                return None;
            };
            Some(std::borrow::Cow::Owned(-value))
        }
        _ => None,
    }
}

pub(super) fn integer_literal_fits_type(value: &BigInt, ty: &ScalarType) -> bool {
    integer_bounds(ty).is_some_and(|(minimum, maximum)| value >= &minimum && value <= &maximum)
}

pub(super) fn integer_bounds(ty: &ScalarType) -> Option<(BigInt, BigInt)> {
    Some(match ty {
        ScalarType::I8 => (BigInt::from(i8::MIN), BigInt::from(i8::MAX)),
        ScalarType::I16 => (BigInt::from(i16::MIN), BigInt::from(i16::MAX)),
        ScalarType::I32 => (BigInt::from(i32::MIN), BigInt::from(i32::MAX)),
        ScalarType::I64 => (BigInt::from(i64::MIN), BigInt::from(i64::MAX)),
        ScalarType::I128 => (BigInt::from(i128::MIN), BigInt::from(i128::MAX)),
        ScalarType::U8 => (BigInt::from(0), BigInt::from(u8::MAX)),
        ScalarType::U16 => (BigInt::from(0), BigInt::from(u16::MAX)),
        ScalarType::U32 => (BigInt::from(0), BigInt::from(u32::MAX)),
        ScalarType::U64 => (BigInt::from(0), BigInt::from(u64::MAX)),
        ScalarType::U128 => (BigInt::from(0), BigInt::from(u128::MAX)),
        _ => return None,
    })
}

// Numeric bounds come only from the fixed-width checked integer type.
// Two in-type operands can cross its full modulus at most once.
#[cfg(any(test, feature = "internal-checker"))]
pub(super) fn wrapping_integer_sum(
    left: &BigInt, right: &BigInt, min: &BigInt, max: &BigInt,
) -> Option<BigInt> {
    if left < min || left > max || right < min || right > max { return None; }
    let sum = left + right;
    Some(if &sum < min { sum + (max - min + 1u8) }
        else if &sum > max { sum - (max - min + 1u8) }
        else { sum })
}

// Numeric bounds come only from the fixed-width checked integer type.
// Two in-type operands can cross its full modulus at most once.


pub(super) fn expression_type_in_module(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = check_expression_type_in_module(
        expression,
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    inference.record_expression_type(expression, &ty, false);
    ty
}

// Ordinary compilation validates analysis syntax and types, but does not
// require singleton Check output or carry any hypothetical effects to lowering.
fn check_match_arm_sequences<'a>(
    scrutinee: ScalarType,
    enums: impl Iterator<Item = &'a ScalarEnum>,
    arms: &[ScalarMatchArm],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    mut evaluate: impl FnMut(&ScalarBlock, &BTreeMap<String, ScalarType>, &BTreeSet<String>, &BTreeMap<String, (String, ByteSpan)>, &mut Vec<Diagnostic>) -> Vec<ScalarType>,
) -> Vec<ScalarType> {
    let (id, access) = match &scrutinee {
        ScalarType::Error => return vec![ScalarType::Error],
        ScalarType::Enum(id) => (id, None),
        ScalarType::CheckedReference { inner, mutability } => match inner.as_ref() {
            ScalarType::Enum(id) => (id, Some(*mutability)),
            _ => { diagnostics.push(typing.diagnostic("B0003", "match expects an enum or checked reference to an enum", span)); return vec![ScalarType::Error]; }
        },
        _ => { diagnostics.push(typing.diagnostic("B0003", "match expects an enum or checked reference to an enum", span)); return vec![ScalarType::Error]; }
    };
    let Some(declaration) = enums.into_iter().find(|item| item.id == *id) else {
        diagnostics.push(typing.diagnostic("B0003", "match enum declaration not found", span));
        return vec![ScalarType::Error];
    };
    let mut seen = BTreeSet::new();
    let mut result: Option<Vec<ScalarType>> = None;
    for arm in arms {
        let Some(variant) = declaration.variants.iter().find(|variant| variant.name == arm.variant) else {
            diagnostics.push(typing.diagnostic("B0003", "unknown enum variant in match", arm.variant_span));
            continue;
        };
        if !seen.insert(variant.tag) {
            diagnostics.push(typing.diagnostic("B0003", "match variant appears more than once", arm.variant_span));
        }
        if arm.bindings.len() != variant.payload.len() {
            diagnostics.push(typing.diagnostic("B0003", "match binding count does not match the variant payload", arm.variant_span));
            continue;
        }
        let mut types = scope.clone();
        let mut names = names.clone();
        let mut folded_names = folded_names.clone();
        for ((name, name_span), ty) in arm.bindings.iter().zip(variant.payload.iter()) {
            if name == "_" {
                diagnostics.push(typing.diagnostic("B0003", "underscore is reserved as a local binding name", *name_span));
                continue;
            }
            let declared = match typing {
                TailConditionalTyping::Program(program) => {
                    validate_program_identifier_style(program, name, *name_span, diagnostics);
                    declare_program_name(program, name, *name_span, &mut names, &mut folded_names, diagnostics)
                }
                TailConditionalTyping::Module { module, .. } => {
                    validate_identifier_style(module.source, name, *name_span, diagnostics);
                    declare_module_name(module, name, *name_span, &mut names, &mut folded_names, diagnostics)
                }
            };
            if !declared {
                continue;
            }
            let ty = match access {
                Some(mutability) => ScalarType::CheckedReference { mutability, inner: Box::new(ty.clone()) },
                None => ty.clone(),
            };
            types.insert(name.clone(), ty);
        }
        let actual = evaluate(&arm.body, &types, &names, &folded_names, diagnostics);
        match &result {
            Some(expected) if !match_output_sequences_equal(expected, &actual) => {
                diagnostics.push(typing.diagnostic("B0003", "match arms must return the same sequence of types", arm.body.span))
            }
            None => result = Some(actual),
            _ => {}
        }
    }
    if seen.len() != declaration.variants.len() {
        diagnostics.push(typing.diagnostic("B0003", "match must cover every enum variant", span));
    }
    result.unwrap_or_else(|| vec![ScalarType::Error])
}

fn match_output_sequences_equal(left: &[ScalarType], right: &[ScalarType]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(left, right)|
        is_error_type(left) || is_error_type(right) || scalar_type_equal(left, right))
}

#[cfg(test)]
fn check_match_arms<'a>(
    scrutinee: ScalarType,
    enums: impl Iterator<Item = &'a ScalarEnum>,
    arms: &[ScalarMatchArm],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    mut evaluate: impl FnMut(&ScalarBlock, &BTreeMap<String, ScalarType>, &BTreeSet<String>, &BTreeMap<String, (String, ByteSpan)>, &mut Vec<Diagnostic>) -> ScalarType,
) -> ScalarType {
    check_match_arm_sequences(scrutinee, enums, arms, span, scope, names, folded_names, typing, diagnostics,
        |block, types, names, folded_names, diagnostics| vec![evaluate(block, types, names, folded_names, diagnostics)])
        .into_iter().next().unwrap_or(ScalarType::Error)
}

pub(super) fn tail_assignment_types(
    expression: &ScalarExpression,
    expected: &[ScalarOutput],
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<ScalarType> {
    let start = diagnostics.len();
    typing.expression_type(expression, None, scope, visible_names, folded_names,
        diagnostics, unsafe_context, overloads, inference);
    let span = expression_span(expression);
    let actual = inference.assignment_result(expression).expect("typed assignment outputs").clone();
    if actual.outputs.len() < expected.len() {
        diagnostics.push(typing.diagnostic("B0004", "assignment has fewer previous values than return positions", span));
    }
    for (expected, actual) in expected.iter().zip(&actual.outputs) {
        match typing {
            TailConditionalTyping::Program(program) => expect_type(program, &expected.ty, &actual.ty, span, diagnostics),
            TailConditionalTyping::Module { module, .. } => expect_module_type(module, &expected.ty, &actual.ty, span, diagnostics),
        }
    }
    let mut types = actual.outputs.into_iter().take(expected.len()).map(|output| output.ty).collect::<Vec<_>>();
    types.resize(expected.len(), ScalarType::Error);
    if diagnostics.len() == start {
        inference.record_tail_conditional_outputs(expression, &types);
    }
    types
}

fn check_value_field_output_type(
    mut receiver: ScalarType,
    field_span: ByteSpan,
    indices: &[ScalarExpression],
    scope: &BTreeMap<String, ScalarType>,
    names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    for index in indices {
        let span = expression_span(index);
        let index_type = typing.expression_type(index, Some(&ScalarType::U64), scope, names,
            folded_names, diagnostics, unsafe_context, overloads, inference);
        typing.expect_type(&ScalarType::U64, &index_type, span, diagnostics);
        match receiver {
            ScalarType::Array { element, length, .. } => {
                inference.record_value_field_index(index, length);
                receiver = *element;
            }
            ScalarType::Error => return ScalarType::Error,
            _ => {
                diagnostics.push(typing.diagnostic("B0003",
                    "an indexed call field must contain a fixed array", span));
                return ScalarType::Error;
            }
        }
    }
    // Only a scalar copy may escape the proven temporary. Verify the
    // selected element, rather than treating its containing array as output.
    if super::reference::aggregate::ordinary_value(&receiver) {
        receiver
    } else {
        diagnostics.push(typing.diagnostic("B0003",
            "field value must be an ordinary copy scalar", field_span));
        ScalarType::Error
    }
}

pub(super) fn tail_match_types(
    expression: &ScalarExpression,
    expected: &[ScalarOutput],
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<ScalarType> {
    let context: Vec<_> = expected.iter().map(|output| Some(output.ty.clone())).collect();
    let mut actual = assignment_branch_types(expression, &context, scope, visible_names,
        folded_names, typing, diagnostics, unsafe_context, overloads, inference);
    if actual.len() < expected.len() {
        diagnostics.push(typing.diagnostic("B0004", "branch expression has fewer outputs than receiving positions", expression_span(expression)));
        actual.resize(expected.len(), ScalarType::Error);
    }
    actual.truncate(expected.len());
    actual
}

// Ordinary compilation validates analysis syntax and types, but does not
// require singleton Check output or carry any hypothetical effects to lowering.
fn check_runtime_analysis_directive(
    directive: Result<super::analysis_directive::CheckerDirective<'_>, super::analysis_directive::CheckerDirectiveShapeError>,
    expression: &ScalarExpression,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    inference: &mut ScalarInferenceBuilder<'_>,
    mut check: impl FnMut(&ScalarExpression, Option<&ScalarType>, &mut Vec<super::Diagnostic>, &mut ScalarInferenceBuilder<'_>) -> ScalarType,
) -> ScalarType {
    use super::analysis_directive::CheckerFileContent;
    let directive = match directive {
        Ok(directive) => directive,
        Err(error) => {
            diagnostics.push(module_diagnostic(module, "B0003", error.kind.message(), error.span));
            return ScalarType::Error;
        }
    };
    let before = diagnostics.len();
    let cond = check(directive.condition, Some(&ScalarType::Bool), diagnostics, inference);
    expect_module_type(module, &ScalarType::Bool, &cond, expression_span(directive.condition), diagnostics);
    let [Some(stdout), Some(stderr), Some(code)] = [directive.output.stdout, directive.output.stderr, directive.output.code] else {
        diagnostics.push(module_diagnostic(module, "B0003", "checker output requires stdout, stderr, code and files", expression_span(expression)));
        return ScalarType::Error;
    };
    let Some(files) = directive.output.files else {
        diagnostics.push(module_diagnostic(module, "B0003", "checker output requires stdout, stderr, code and files", expression_span(expression)));
        return ScalarType::Error;
    };
    let code_type = check(code, None, diagnostics, inference);
    if !is_error_type(&code_type) && !is_integer_type(&code_type) {
        diagnostics.push(module_diagnostic(module, "B0003", "checker output code requires an integer value", expression_span(code)));
    }
    fn text(
        node: &ScalarExpression, module: &ScalarModuleTyping<'_>, modules: &[ScalarModuleTyping<'_>],
        diagnostics: &mut Vec<super::Diagnostic>, inference: &mut ScalarInferenceBuilder<'_>,
        check: &mut impl FnMut(&ScalarExpression, Option<&ScalarType>, &mut Vec<super::Diagnostic>, &mut ScalarInferenceBuilder<'_>) -> ScalarType,
    ) {
        if matches!(node, ScalarExpression::Utf8 { .. }) { return; }
        let ty = check(node, None, diagnostics, inference);
        if !is_error_type(&ty) && utf8_type_from_context(module, modules, &ty).is_none() {
            diagnostics.push(module_diagnostic(module, "B0003", "checker output text requires a utf8 value", expression_span(node)));
        }
    }
    fn state(
        node: &ScalarExpression, module: &ScalarModuleTyping<'_>, diagnostics: &mut Vec<super::Diagnostic>,
        inference: &mut ScalarInferenceBuilder<'_>,
        check: &mut impl FnMut(&ScalarExpression, Option<&ScalarType>, &mut Vec<super::Diagnostic>, &mut ScalarInferenceBuilder<'_>) -> ScalarType,
    ) {
        match node {
            ScalarExpression::StructLiteral { fields, .. } => {
                let mut seen = BTreeSet::new();
                for field in fields {
                    if !seen.insert(field.name.as_str()) {
                        diagnostics.push(module_diagnostic(module, "B0003", "duplicate checker state field", field.name_span));
                    }
                    state(&field.value, module, diagnostics, inference, check);
                }
            }
            ScalarExpression::ArrayLiteral { elements, .. } => for element in elements {
                state(element, module, diagnostics, inference, check);
            },
            ScalarExpression::Utf8 { .. } => {}
            ScalarExpression::Call { receiver: Some(receiver), name, type_arguments, arguments, .. }
                if receiver == "core" && name == "source" && type_arguments.is_empty() && arguments.is_empty() => {}
            _ => { let _ = check(node, None, diagnostics, inference); }
        }
    }
    text(stdout, module, modules, diagnostics, inference, &mut check);
    text(stderr, module, modules, diagnostics, inference, &mut check);
    for file in files {
        text(file.path, module, modules, diagnostics, inference, &mut check);
        match file.content {
            CheckerFileContent::Text(node) => text(node, module, modules, diagnostics, inference, &mut check),
            CheckerFileContent::State(node) => state(node, module, diagnostics, inference, &mut check),
        }
    }
    if cond != ScalarType::Bool || diagnostics.len() != before { return ScalarType::Error; }
    inference.record_runtime_erased_directive(expression);
    ScalarType::Unit
}

fn check_expression_type_in_module(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    #[cfg(any(test, feature = "internal-checker"))]
    let analysis_mode = inference.checker_directives_enabled();
    #[cfg(not(any(test, feature = "internal-checker")))]
    let analysis_mode = false;
    if !analysis_mode {
        if let Some(directive) = super::analysis_directive::CheckerDirective::from_expression(expression) {
            return check_runtime_analysis_directive(
                directive, expression, module, modules, diagnostics, inference,
                |value, expected, diagnostics, inference| expression_type_in_module_expected(
                    value, expected, scope, visible_names, folded_names, module, modules,
                    diagnostics, unsafe_context, overloads, inference,
                ),
            );
        }
    }
    #[cfg(any(test, feature = "internal-checker"))]
    if inference.checker_directives_enabled() {
        if let Some(directive) = super::checker_directive::CheckerDirective::from_expression(expression) {
            let directive = match directive {
                Ok(directive) => directive,
                Err(error) => {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0003",
                        error.kind.message(),
                        error.span,
                    ));
                    return ScalarType::Error;
                }
            };
            let previous_diagnostics = diagnostics.len();
            let condition = expression_type_in_module_expected(
                directive.condition,
                Some(&ScalarType::Bool),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            expect_module_type(
                module,
                &ScalarType::Bool,
                &condition,
                expression_span(directive.condition),
                diagnostics,
            );
            #[cfg(feature = "internal-checker")]
            let configured_output = directive.output.explicit_with_state(|expression| {
                use super::checker_directive::{CheckerAggregateProjection, CheckerStateSelection, CheckerStateType};
                if let ScalarExpression::Member { receiver, name, enum_tag: None, .. } = expression {
                    let ScalarType::Struct(owner) = scope.get(receiver)? else { return None; };
                    let (owner, field) = checked_authored_snapshot_field(owner, name, modules)?;
                    let ty = &field.ty;
                    if *ty != ScalarType::Bool && !is_integer_type(ty) { return None; }
                    let selection = CheckerStateSelection::LexicalProjection {
                        receiver: receiver.as_str().into(),
                        component: CheckerAggregateProjection::Nominal { owner, field: field.id.index },
                    };
                    return Some((selection, CheckerStateType::Scalar(ty.clone())));
                }
                if let Some((name, index)) = super::checker_directive::direct_array_index(expression) {
                    let ScalarType::Array { element, length, .. } = scope.get(name)? else { return None; };
                    let ScalarExpression::Integer { value, .. } = index else { return None; };
                    let index = usize::try_from(value).ok()?;
                    if index >= 64 || u64::try_from(index).ok()? >= *length || *length > 64
                        || (element.as_ref() != &ScalarType::Bool && !is_integer_type(element))
                    {
                        return None;
                    }
                    let selection = CheckerStateSelection::LexicalProjection {
                        receiver: name.into(),
                        component: CheckerAggregateProjection::FixedArray { length: *length, index },
                    };
                    return Some((selection, CheckerStateType::Scalar(element.as_ref().clone())));
                }
                if !matches!(expression, ScalarExpression::Name { .. } | ScalarExpression::Contextual { .. })
                {
                    return None;
                }
                let ty = expression_type_in_module_expected(
                    expression, None, scope, visible_names, folded_names, module, modules, diagnostics,
                    unsafe_context, overloads, inference,
                );
                let selection = match expression {
                    ScalarExpression::Name { name, .. } => CheckerStateSelection::Lexical(name.as_str().into()),
                    ScalarExpression::Contextual { binding, .. } => CheckerStateSelection::Binding(binding.clone()),
                    _ => return None,
                };
                match ty {
                    ScalarType::Struct(id) if matches!(&selection, CheckerStateSelection::Lexical(_)) =>
                        Some((selection, CheckerStateType::Nominal(inference.shared_snapshot_type(id)))),
                    ScalarType::Array { .. } if matches!(&selection, CheckerStateSelection::Lexical(_)) =>
                        Some((selection, CheckerStateType::FixedArray)),
                    ty if ty == ScalarType::Bool || is_integer_type(&ty) =>
                        Some((selection, CheckerStateType::Scalar(ty))),
                    _ => None,
                }
            });
            #[cfg(not(feature = "internal-checker"))]
            let configured_output = directive.output.explicit_literal();
            let Some(output) = configured_output else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "checker directive requires supported concrete output selections",
                    expression_span(expression),
                ));
                return ScalarType::Error;
            };
            if !matches!(condition, ScalarType::Bool) || diagnostics.len() != previous_diagnostics {
                return ScalarType::Error;
            }
            inference.record_checker_directive(
                expression,
                super::checker_directive::CheckedDirectiveMarker {
                    operation: directive.operation,
                    output,
                },
            );
            return ScalarType::Unit;
        }
    }
    match expression {
        ScalarExpression::RuntimeMatch(site) => site.ty().clone(),
        ScalarExpression::GeneratedArray { span, .. } => {
            diagnostics.push(module_diagnostic(module, "B0003", "generated array requires an exact prepared fixed array owner", *span));
            ScalarType::Error
        }
        ScalarExpression::AnonymousCallable { span, .. } => {
            diagnostics.push(module_diagnostic(module, "B0003", "inline callable lacks its prepared fixed array owner", *span));
            ScalarType::Error
        }
        ScalarExpression::CallableLiteral(literal) => check_callable_literal(
            literal, None, scope, visible_names, folded_names, TailConditionalTyping::Module { module, modules },
            diagnostics, overloads, inference,
        ),
        ScalarExpression::Match { .. } => {
            assignment_match_types(expression, &[], scope, visible_names, folded_names,
                TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference)
                .into_iter().next().unwrap_or(ScalarType::Error)
        }
        ScalarExpression::EnumConstructor { enumeration, variant, arguments, span, .. } => {
            let Some((declaration, arm)) = super::resolution::enum_variant_in_module(module, modules, enumeration, variant) else {
                diagnostics.push(module_diagnostic(module, "B0003", "unknown enum variant constructor", *span));
                return ScalarType::Error;
            };
            if arguments.len() != arm.payload.len() {
                diagnostics.push(module_diagnostic(module, "B0003", "enum constructor argument count does not match the variant payload", *span));
                return ScalarType::Error;
            }
            for (argument, expected) in arguments.iter().zip(arm.payload.iter()) {
                let actual = expression_type_in_module_expected(argument, Some(expected), scope, visible_names, folded_names,
                    module, modules, diagnostics, unsafe_context, overloads, inference);
                if !is_error_type(&actual) && !scalar_type_equal(&actual, expected) {
                    diagnostics.push(module_diagnostic(module, "B0003", "enum constructor argument type does not match the variant payload", expression_span(argument)));
                }
            }
            inference.record_member(expression, CheckedMember::Enum {
                enumeration: declaration.id.clone(), tag: arm.tag,
            });
            ScalarType::Enum(declaration.id.clone())
        }
        ScalarExpression::Assignment(assignment) => {
            let mut effects_scope = scope.clone();
            assignment_type_in_module(assignment, &mut effects_scope, visible_names, folded_names,
                module, modules, diagnostics, unsafe_context, overloads, inference, true).0
        }
        ScalarExpression::ValueField { receiver, name, name_span, span, indices } => {
            if !matches!(receiver.as_ref(), ScalarExpression::Call { .. }) {
                diagnostics.push(module_diagnostic(module, "B0003", "field value receiver must be a call result", *span));
                return ScalarType::Error;
            }
            let ty = expression_type_in_module(
                receiver, scope, visible_names, folded_names,
                module, modules, diagnostics, unsafe_context, overloads, inference,
            );
            if is_error_type(&ty) {
                return ScalarType::Error;
            }
            match checked_value_field(&ty, name, |id| modules.get(overloads.module_ordinal_for_source(&id.source)?)?.structs.get(id.index).filter(|structure| &structure.id == id)) {
                Ok(field) => {
                    inference.record_value_field(expression, &field.id);
                    check_value_field_output_type(field.ty.clone(), *name_span, indices, scope, visible_names, folded_names,
                        TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference)
                }
                Err(message) => {
                    diagnostics.push(module_diagnostic(module, "B0003", message, *name_span));
                    ScalarType::Error
                }
            }
        }
        ScalarExpression::Name { name, span } if is_null_literal_name(name) => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "null requires a pointer context",
                *span,
            ));
            ScalarType::Error
        }
        ScalarExpression::RawAddress { place, span } => {
            if is_independently_unaddressable_packed_field(place, modules.iter().flat_map(|entry| entry.structs.iter())) {
                diagnostics.push(module_diagnostic(module, "B0003", "a packed field has no independent address; borrow the backing value instead", *span));
                return ScalarType::Error;
            }
            if !unsafe_context {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0012",
                    "raw address requires an unsafe block",
                    *span,
                ));
            }
            let ty = check_place_type_in_module(
                place,
                scope,
                module,
                modules,
                diagnostics,
                overloads,
                inference,
                PlaceTypeMode::RawAddress,
            );
            inference.record_place_type(place, &ty);
            ScalarType::RawPointer(Box::new(ty))
        }
        ScalarExpression::CheckedAddress {
            mutability,
            place,
            span,
        } => checked_address_type_in_module(
            *mutability,
            place,
            *span,
            scope,
            module,
            modules,
            diagnostics,
            overloads,
            inference,
        ),
        ScalarExpression::Dereference { place, span } => checked_dereference_type_in_module(
            place,
            *span,
            scope,
            module,
            modules,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
        ScalarExpression::IndexedInvoke { selected, arguments, span } => {
            let selected_type = expression_type_in_module(
                selected, scope, visible_names, folded_names, module, modules, diagnostics,
                unsafe_context, overloads, inference,
            );
            let ScalarType::Callable { parameters, outputs } = &selected_type else {
                if !is_error_type(&selected_type) {
                    diagnostics.push(module_diagnostic(module, "B0003", "indexed invocation requires a lexical callable array", *span));
                }
                return ScalarType::Error;
            };
            if !(super::anonymous_callable::closed_scalar_signature(&selected_type)
                || super::anonymous_callable::inline_checked_signature(&selected_type))
                || parameters.len() != arguments.len() || unsafe_context
            {
                diagnostics.push(module_diagnostic(module, "B0003", "indexed invocation requires a supported scalar callable and matching argument count", *span));
                return ScalarType::Error;
            }
            for (argument, expected) in arguments.iter().zip(parameters) {
                let actual = expression_type_in_module_expected(
                    argument, Some(expected), scope, visible_names, folded_names, module, modules, diagnostics,
                    unsafe_context, overloads, inference,
                );
                expect_module_type(module, expected, &actual, expression_span(argument), diagnostics);
            }
            outputs.outputs[0].ty.clone()
        }
        ScalarExpression::IndexedRead { place, .. } => projected_path_type_in_module(
            ProjectedAccess::read(unsafe_context), place,
            scope,
            module,
            modules,
            diagnostics,
            overloads,
            inference,
        ),
        ScalarExpression::IndexedCall { place, arguments, span } => {
            let callable = projected_path_type_in_module(ProjectedAccess::read(unsafe_context), place, scope, module, modules, diagnostics, overloads, inference);
            inference.record_place_type(place, &callable);
            validate_indexed_callable_arguments(
                expression, &callable, arguments, *span, scope, visible_names, folded_names,
                TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference,
            )
        }
        ScalarExpression::StructLiteral { .. } => ScalarType::Error,
        ScalarExpression::ArrayLiteral { span, .. } => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "array literal requires an array context",
                *span,
            ));
            ScalarType::Error
        }
        ScalarExpression::Contextual { ty, .. } => ty.clone(),
        ScalarExpression::Name { name, span } => scope.get(name).cloned().unwrap_or_else(|| {
            diagnostics.push(module_diagnostic(module, "B0001", "unknown name", *span));
            ScalarType::Error
        }),
        ScalarExpression::Member {
            receiver,
            name,
            enum_tag,
            name_span,
            span,
            ..
        } => {
            if let Some((enum_id, _)) = enum_member_in_module(module, modules, receiver, name) {
                let Some(tag) = *enum_tag else {
                    diagnostics.push(module_diagnostic(
                        module,
                        "M0002",
                        "unknown enum variant",
                        *name_span,
                    ));
                    return ScalarType::Error;
                };
                inference.record_member(
                    expression,
                    CheckedMember::Enum {
                        enumeration: enum_id.clone(),
                        tag,
                    },
                );
                return ScalarType::Enum(enum_id);
            }
            if let Some(receiver_type) = scope.get(receiver) {
                if matches!(receiver_type, ScalarType::Struct(_))
                    || matches!(
                        receiver_type,
                        ScalarType::RawPointer(inner)
                            if matches!(inner.as_ref(), ScalarType::Struct(_))
                    )
                {
                    let Some(field) = member_field_in_module(
                        receiver_type,
                        name,
                        *name_span,
                        *span,
                        module,
                        modules,
                        diagnostics,
                    ) else {
                        return ScalarType::Error;
                    };
                    inference.record_member(
                        expression,
                        if matches!(receiver_type, ScalarType::Struct(_)) {
                            CheckedMember::DirectField(field.id.clone())
                        } else {
                            CheckedMember::RawPointerField(field.id.clone())
                        },
                    );
                    return field.ty.clone();
                }
            }
            let Some(namespace) = module
                .namespace_bindings
                .iter()
                .find(|namespace| namespace.binding == *receiver)
            else {
                diagnostics.push(module_diagnostic(module, "B0001", "unknown name", *span));
                return ScalarType::Error;
            };
            let Some(target) = modules
                .iter()
                .find(|candidate| candidate.source == &namespace.target)
            else {
                diagnostics.push(module_diagnostic(module, "B0001", "unknown name", *span));
                return ScalarType::Error;
            };
            let Some(member) = target.member_type(name) else {
                diagnostics.push(unknown_member_diagnostic(
                    module,
                    *name_span,
                    &target.source,
                ));
                return ScalarType::Error;
            };
            inference.record_member(expression, CheckedMember::Module(target.source.clone()));
            member.clone()
        }
        ScalarExpression::Integer { value, span } => {
            validate_integer_range(module, value, *span, diagnostics);
            ScalarType::I32
        }
        ScalarExpression::Float { .. } => ScalarType::Error,
        ScalarExpression::InvalidFloat { .. } => ScalarType::Error,
        ScalarExpression::InvalidInteger {
            span: _,
            error_span,
        } => {
            if error_span.is_some() {
                ScalarType::Error
            } else {
                ScalarType::I32
            }
        }
        ScalarExpression::Boolean { .. } => ScalarType::Bool,
        ScalarExpression::Char { .. } => ScalarType::Char,
        ScalarExpression::Utf8 { span, .. } => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "string literal requires a std.utf8 context",
                *span,
            ));
            ScalarType::Error
        }
        ScalarExpression::Unary {
            operator,
            operand,
            span,
        } => {
            if matches!(operator, UnaryOperator::Negate) {
                if let ScalarExpression::Integer { value, .. } = operand.as_ref() {
                    let value = -value;
                    let diagnostics_before_range = diagnostics.len();
                    validate_integer_range(module, &value, *span, diagnostics);
                    if diagnostics.len() == diagnostics_before_range {
                        inference.record_folded_signed_integer_magnitude(operand);
                    }
                    return ScalarType::I32;
                }
            }
            let operand_type = expression_type_in_module(
                operand,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            match operator {
                UnaryOperator::LogicalNot => {
                    expect_module_type(
                        module,
                        &ScalarType::Bool,
                        &operand_type,
                        *span,
                        diagnostics,
                    );
                    ScalarType::Bool
                }
                UnaryOperator::BitwiseNot => {
                    expect_module_integer(module, &operand_type, *span, diagnostics);
                    operand_type
                }
                UnaryOperator::Negate => {
                    if !is_float_type(&operand_type) {
                        expect_module_integer(module, &operand_type, *span, diagnostics);
                    }
                    operand_type
                }
            }
        }
        ScalarExpression::Binary {
            operator,
            left,
            right,
            span,
        } => {
            if matches!(operator, BinaryOperator::IntegerMode(..)) {
                return check_expression_type_in_module_expected(
                    expression, None, scope, visible_names, folded_names, module, modules,
                    diagnostics, unsafe_context, overloads, inference,
                );
            }
            if is_homogeneous_integer_operator(operator) {
                return check_expression_type_in_module_expected(
                    expression, None, scope, visible_names, folded_names, module, modules,
                    diagnostics, unsafe_context, overloads, inference,
                );
            }
            let literal_operands = float_literal_arithmetic_operands(operator, left, right, inference);
            if let Some(inferred) = infer_float_literal_arithmetic(literal_operands, left, right, |operand, expected| {
                expression_type_in_module_expected(
                    operand, expected, scope, visible_names, folded_names, module, modules, diagnostics, unsafe_context, overloads, inference,
                )
            }) {
                return inferred.unwrap_or_else(|()| {
                    diagnostics.push(module_diagnostic(
                        module, "B0003", "floating-point arithmetic requires a matching f32 or f64 context", *span,
                    ));
                    ScalarType::Error
                });
            }
            let comparison = matches!(
                operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterEqual
            );
            if comparison && (is_null_expression(left)
                || is_null_expression(right)
                || matches!(left.as_ref(), ScalarExpression::Float { .. }))
            {
                return expression_type_in_module_expected(
                    expression,
                    None,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            let (left_type, right_type) = if is_float_arithmetic_operator(operator) && (is_integer_literal_operand(left) || is_integer_literal_operand(right)) {
                infer_homogeneous_integer_operands(left, right, |operand, expected| expression_type_in_module_expected(operand, expected, scope, visible_names, folded_names, module, modules, diagnostics, unsafe_context, overloads, inference))
            } else {
            let left_type = expression_type_in_module(
                left,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let right_type = if matches!(
                operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterEqual
            ) {
                expression_type_in_module_expected(
                    right,
                    Some(&left_type),
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                )
            } else {
                expression_type_in_module(
                    right,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                )
            };
                (left_type, right_type)
            };
            if is_error_type(&left_type) || is_error_type(&right_type) {
                return ScalarType::Error;
            }
            if let Some(result) = raw_pointer_binary_result(
                operator, &left_type, &right_type, unsafe_context, |code, message| {
                    diagnostics.push(module_diagnostic(module, code, message, *span));
                },
            ) {
                return result;
            }
            let comparison = matches!(
                operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterEqual
            );
            let boolean = matches!(operator, BinaryOperator::And | BinaryOperator::Or);
            let integer_operator = is_homogeneous_integer_operator(operator);
            if boolean {
                expect_module_type(module, &ScalarType::Bool, &left_type, *span, diagnostics);
                expect_module_type(module, &ScalarType::Bool, &right_type, *span, diagnostics);
                ScalarType::Bool
            } else if comparison {
                expect_module_type(module, &left_type, &right_type, *span, diagnostics);
                ScalarType::Bool
            } else if integer_operator {
                expect_module_integer(module, &left_type, *span, diagnostics);
                expect_module_integer(module, &right_type, *span, diagnostics);
                expect_module_type(module, &left_type, &right_type, *span, diagnostics);
                left_type
            } else {
                let required = required_binary_arithmetic_type(None, &left_type);
                if let Some(required) = required {
                    expect_module_type(module, required, &left_type, *span, diagnostics);
                }
                expect_module_type(module, &left_type, &right_type, *span, diagnostics);
                required.cloned().unwrap_or(left_type)
            }
        }
        ScalarExpression::Call {
            receiver,
            name,
            name_span,
            arguments,
            span,
            type_arguments,
            ..
        } => {
            if receiver.as_deref() == Some("core") && name == "this_artifact_id" {
                if !arguments.is_empty() {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0004",
                        "call argument arity does not match callable type",
                        *span,
                    ));
                    return ScalarType::Error;
                }
                let result = ScalarType::ArtifactId;
                inference.record_core_call_signature(expression, Vec::new(), &result, *span);
                return result;
            }
            if receiver.as_deref() == Some("core") && name == "declare_artifact" {
                if arguments.len() != 1 {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0004",
                        "call argument arity does not match callable type",
                        *span,
                    ));
                    return ScalarType::Error;
                }
                let diagnostics_before_call = diagnostics.len();
                let actual = expression_type_in_module_expected(
                    &arguments[0],
                    Some(&utf8_type_from_namespace_target(
                        module,
                        modules,
                        *span,
                        diagnostics,
                    )),
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                let expected = utf8_type_from_namespace_target(module, modules, *span, diagnostics);
                expect_module_type(module, &expected, &actual, *span, diagnostics);
                return if is_error_type(&actual) {
                    ScalarType::Error
                } else {
                    let result = ScalarType::ArtifactId;
                    if diagnostics.len() == diagnostics_before_call {
                        inference.record_core_call_signature(
                            expression,
                            vec![actual],
                            &result,
                            *span,
                        );
                    }
                    result
                };
            }
            if let Some(ty) = type_core_free_all(expression, scope, visible_names, folded_names,
                TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference)
            {
                return ty;
            }
            if let Some(ty) = type_core_region_memory(expression, scope, visible_names, folded_names,
                TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference)
            {
                return ty;
            }
            if receiver.as_deref() == Some("core")
                && matches!(
                    name.as_str(),
                    "alloc" | "free" | "invalidate" | "rebind" | "array_len" | "system_panic"
                )
            {
                return type_core_memory_in_module(
                    expression,
                    name,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if let Some(ty) = type_core_layout_query(expression, TailConditionalTyping::Module { module, modules }, diagnostics, inference) {
                return ty;
            }
            if let Some(ty) = type_core_float_rounding(expression, None, scope, visible_names, folded_names,
                TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference)
            {
                return ty;
            }
            if receiver.as_deref() == Some("core")
                && CoreOperationId::from_name(name).and_then(CoreOperationId::integer_arithmetic).is_some()
            {
                return type_core_integer_arithmetic(expression, name, type_arguments, arguments, *span,
                    scope, visible_names, folded_names, TailConditionalTyping::Module { module, modules },
                    diagnostics, unsafe_context, overloads, inference);
            }
            if receiver.as_deref() == Some("core")
                && matches!(name.as_str(), "int_trunc" | "int_extend")
            {
                return type_core_int_conversion_in_module(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core")
                && matches!(
                    name.as_str(),
                    "uint_to_float"
                        | "sint_to_float"
                        | "float_to_sint_trunc"
                        | "float_to_uint_trunc"
                        | "float_trunc"
                        | "float_extend"
                )
            {
                return type_core_float_conversion_in_module(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core") && name == "bitcast" {
                return type_core_bitcast_in_module(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core") && matches!(name.as_str(), "offset" | "load" | "store") {
                return type_core_raw_memory_in_module(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core") && name == "pointer_cast" {
                return type_core_pointer_cast_in_module(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if let Some(receiver_type) = receiver.as_ref().and_then(|binding| scope.get(binding)) {
                if let ScalarType::Struct(id) = receiver_type {
                    let structure = modules.iter().find_map(|candidate| {
                        candidate
                            .structs
                            .iter()
                            .find(|structure| structure.id == *id)
                    });
                    let field = structure.and_then(|structure| {
                        resolved_struct_field(receiver_type, name, std::slice::from_ref(structure))
                    });
                    let Some(field) = field else {
                        diagnostics.push(module_diagnostic(
                            module,
                            "B0001",
                            "unknown callable field",
                            *name_span,
                        ));
                        return ScalarType::Error;
                    };
                    let ScalarType::Callable {
                        outputs,
                        parameters,
                    } = &field.ty
                    else {
                        diagnostics.push(module_diagnostic(
                            module,
                            "B0003",
                            "struct field is not callable",
                            *name_span,
                        ));
                        return ScalarType::Error;
                    };
                    if !type_arguments.is_empty() || arguments.len() != parameters.len() {
                        diagnostics.push(module_diagnostic(
                            module,
                            "B0004",
                            "call argument arity does not match callable type",
                            *span,
                        ));
                        return ScalarType::Error;
                    }
                    let diagnostics_before_arguments = diagnostics.len();
                    let mut error_argument = false;
                    for (argument, parameter) in arguments.iter().zip(parameters) {
                        let actual = expression_type_in_module_expected(
                            argument,
                            Some(parameter),
                            scope,
                            visible_names,
                            folded_names,
                            module,
                            modules,
                            diagnostics,
                            unsafe_context,
                            overloads,
                            inference,
                        );
                        expect_module_type(
                            module,
                            parameter,
                            &actual,
                            expression_span(argument),
                            diagnostics,
                        );
                        error_argument |= is_error_type(&actual);
                    }
                    return if error_argument {
                        ScalarType::Error
                    } else {
                        if diagnostics.len() == diagnostics_before_arguments {
                            inference.record_call_signature(expression, parameters, outputs, None);
                        }
                        scalar_call_result_in_module(outputs)
                    };
                }
            }
            let overload = overloads.for_call(&module.source, receiver.as_deref(), name);
            if overload.is_some() {
                return expression_type_in_module_expected(
                    expression,
                    None,
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            let (callable, target, unsafe_callable, extern_callable, target_view) = match receiver {
                None => (scope.get(name), module, false, false, *overloads),
                Some(binding) => {
                    let namespace = module
                        .namespace_bindings
                        .iter()
                        .find(|namespace| namespace.binding == *binding);
                    if let Some(namespace) = namespace {
                        let Some(target) = modules
                            .iter()
                            .find(|module| module.source == &namespace.target)
                        else {
                            diagnostics.push(module_diagnostic(
                                module,
                                "B0001",
                                "unknown callable name",
                                *span,
                            ));
                            return ScalarType::Error;
                        };
                        let Some(callable) = target.member_type(name) else {
                            diagnostics.push(unknown_member_diagnostic(
                                module,
                                *name_span,
                                &target.source,
                            ));
                            return ScalarType::Error;
                        };
                        (
                            Some(callable),
                            target,
                            false,
                            false,
                            overloads.imported(&target.source),
                        )
                    } else {
                        let Some(function) = overloads
                            .extern_member(Some(binding), name)
                            .filter(|member| member.first_declaration)
                        else {
                            diagnostics.push(module_diagnostic(
                                module,
                                "B0001",
                                "unknown callable name",
                                *span,
                            ));
                            return ScalarType::Error;
                        };
                        (
                            Some(&function.signature),
                            module,
                            function.unsafe_marker,
                            true,
                            *overloads,
                        )
                    }
                }
            };
            let Some(callable) = callable else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0001",
                    "unknown callable name",
                    *span,
                ));
                return ScalarType::Error;
            };
            if extern_callable && !type_arguments.is_empty() {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0004",
                    "generic argument arity does not match callable declaration",
                    *span,
                ));
                return ScalarType::Error;
            }
            let generic_parameters = if extern_callable {
                None
            } else {
                target_view.generics(name)
            };
            let callable = if let Some(generic_parameters) = generic_parameters {
                let Some(callable) =
                    substitute_generic_callable(&callable, generic_parameters, type_arguments)
                else {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0004",
                        "generic argument arity does not match callable declaration",
                        *span,
                    ));
                    return ScalarType::Error;
                };
                callable
            } else {
                callable.clone()
            };
            let ScalarType::Callable {
                outputs,
                parameters,
            } = &callable
            else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0001",
                    "unknown callable name",
                    *span,
                ));
                return ScalarType::Error;
            };
            let diagnostics_before_arguments = diagnostics.len();
            if arguments.len() != parameters.len() {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0004",
                    "call argument arity does not match callable type",
                    *span,
                ));
            }
            let mut error_argument = false;
            for (argument, parameter) in arguments.iter().zip(parameters) {
                let actual = expression_type_in_module_expected(
                    argument,
                    Some(parameter),
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                let fixed_copy = !unsafe_callable && parameters.len() == 1 && type_arguments.is_empty()
                    && matches!(argument, ScalarExpression::Name { .. })
                    && super::fixed_copy_owning_signature(&parameters, &outputs)
                    && super::fixed_copy_to_runtime(parameter, &actual).is_some();
                if !fixed_copy {
                    expect_module_type(target, parameter, &actual, *span, diagnostics);
                }
                error_argument |= is_error_type(&actual);
            }
            if unsafe_callable && !unsafe_context {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0012",
                    "unsafe extern call requires an unsafe block",
                    *span,
                ));
            }
            if error_argument {
                ScalarType::Error
            } else {
                if diagnostics.len() == diagnostics_before_arguments {
                    inference.record_call_signature(expression, parameters, outputs, None);
                }
                scalar_call_result_in_module(outputs)
            }
        }
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            span,
        } => {
            let condition_type = expression_type_in_module(
                condition,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            expect_module_type(
                module,
                &ScalarType::Bool,
                &condition_type,
                *span,
                diagnostics,
            );
            let then_contextual = is_contextual_float_arm(then_branch, inference);
            let else_contextual = is_contextual_float_arm(else_branch, inference);
            let mut check_arm = |branch: &ScalarBlock, expected: Option<&ScalarType>| {
                if let Some(expected) = expected {
                    block_type_in_module_expected(
                        branch,
                        Some(expected),
                        scope,
                        visible_names,
                        folded_names,
                        module,
                        modules,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                } else {
                    block_type_in_module(
                        branch,
                        scope,
                        visible_names,
                        folded_names,
                        module,
                        modules,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                }
            };
            let (then_type, else_type) = if then_contextual && !else_contextual {
                let other = check_arm(else_branch, None);
                (check_arm(then_branch, is_float_type(&other).then_some(&other)), other)
            } else {
                let other = check_arm(then_branch, None);
                let expected = (else_contextual && is_float_type(&other)).then_some(&other);
                let contextual = check_arm(else_branch, expected);
                (other, contextual)
            };
            if !is_error_type(&condition_type)
                && !is_error_type(&then_type)
                && !is_error_type(&else_type)
                && !scalar_type_equal(&then_type, &else_type)
            {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0006",
                    "conditional branches must have equal types",
                    *span,
                ));
            }
            if is_error_type(&condition_type) || is_error_type(&then_type) {
                ScalarType::Error
            } else if is_error_type(&else_type) {
                ScalarType::Error
            } else {
                then_type
            }
        }
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            ..
        } => {
            let condition_type = expression_type_in_module(
                condition,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            expect_module_type(
                module,
                &ScalarType::Bool,
                &condition_type,
                expression_span(condition),
                diagnostics,
            );
            block_type_in_module(
                then_branch,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            ScalarType::Unit
        }
        ScalarExpression::Block(block) => block_type_in_module(
            block,
            scope,
            visible_names,
            folded_names,
            module,
            modules,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
    }
}

#[cfg(any(test, feature = "internal-checker"))]
pub(super) fn typecheck_proof_where(
    source: &SourceIdentity,
    target_layout: ScalarTargetLayout,
    expression: &ScalarExpression,
    inputs: impl Iterator<Item = (String, ScalarType)>,
) -> Result<(), Vec<super::Diagnostic>> {
    let members = BTreeMap::new();
    let module = ScalarModuleTyping {
        source, members: &members, namespace_bindings: &[], structs: &[], enums: &[], target_layout,
        struct_index: Default::default(), inferred_storage: &BTreeMap::new(),
    };
    let scope = inputs.collect::<BTreeMap<_, _>>();
    let visible = scope.keys().cloned().collect::<BTreeSet<_>>();
    let owners = ScalarAssignmentOwners::new(&[]);
    let overloads = ScalarOverloadEnvironment::single(source, &[]);
    let mut inference = ScalarInferenceBuilder::new(&owners);
    let mut diagnostics = Vec::new();
    let ty = expression_type_in_module_expected(
        expression, Some(&ScalarType::Bool), &scope, &visible, &BTreeMap::new(),
        &module, std::slice::from_ref(&module), &mut diagnostics, false, &overloads.typing(0), &mut inference,
    );
    if ty != ScalarType::Bool && diagnostics.is_empty() {
        diagnostics.push(module_diagnostic(&module, "B0003", "proof where clause must have type bool", expression_span(expression)));
    }
    if diagnostics.is_empty() { Ok(()) } else { Err(diagnostics) }
}

pub(super) fn expression_type_in_module_expected(
    expression: &ScalarExpression,
    expected: Option<&ScalarType>,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = check_expression_type_in_module_expected(
        expression,
        expected,
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    inference.record_expression_type(expression, &ty, expected.is_some());
    ty
}

fn check_expression_type_in_module_expected(
    expression: &ScalarExpression,
    expected: Option<&ScalarType>,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if let ScalarExpression::GeneratedArray { factory, count, span } = expression {
        return check_generated_array(
            factory, count, *span, expected, scope, visible_names, folded_names,
            TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference,
        );
    }
    if let ScalarExpression::CallableLiteral(literal) = expression {
        return check_callable_literal(
            literal, expected, scope, visible_names, folded_names, TailConditionalTyping::Module { module, modules },
            diagnostics, overloads, inference,
        );
    }

    if let ScalarExpression::Match { .. } = expression {
            return assignment_match_types(expression, &[expected.cloned()], scope, visible_names, folded_names,
                TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference)
                .into_iter().next().unwrap_or(ScalarType::Error);
    }

    if expected.is_some_and(is_error_type) {
        return ScalarType::Error;
    }
    if let Some(ty) = type_core_float_rounding(expression, expected, scope, visible_names, folded_names,
        TailConditionalTyping::Module { module, modules }, diagnostics, unsafe_context, overloads, inference)
    {
        return ty;
    }
    if let Some(entry) = inference.proof_entry_scope {
        match expression {
            ScalarExpression::Name { name, span } if name == "_" => {
                if let Some((ty, first, multiple)) = &mut inference.proof_rewrite_hole {
                    if let Some(first) = first {
                        *multiple |= first != span;
                    } else {
                        *first = Some(*span);
                    }
                    return (*ty).clone();
                }
            }
            ScalarExpression::Call { receiver: Some(receiver), name, type_arguments, arguments, span, .. }
                if receiver == "core" && name == "old" => {
                if let [argument] = arguments.as_slice() {
                    if type_arguments.is_empty() {
                        let visible = entry.keys().cloned().collect::<BTreeSet<_>>();
                        return expression_type_in_module_expected(argument, expected, entry, &visible, folded_names,
                            module, modules, diagnostics, unsafe_context, overloads, inference);
                    }
                }
                diagnostics.push(module_diagnostic(module, "B0004", "core.old requires one proof entry expression", *span));
                return ScalarType::Error;
            }
            _ => {}
        }
    }
    if let ScalarExpression::Call {
        receiver,
        name,
        name_span,
        type_arguments,
        arguments,
        ..
    } = expression
    {
        let overload = overloads.for_call(&module.source, receiver.as_deref(), name);
        if let Some(overload) = overload {
            if let Some(type_argument) = type_arguments.first() {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0004",
                    "overload calls do not accept explicit type arguments",
                    type_argument.span,
                ));
                return ScalarType::Error;
            }
            let diagnostics_before_arguments = diagnostics.len();
            let argument_types = inference.without_checked_occurrences(|inference| {
                arguments
                    .iter()
                    .map(|argument| {
                        expression_type_in_module(
                            argument,
                            scope,
                            visible_names,
                            folded_names,
                            module,
                            modules,
                            diagnostics,
                            unsafe_context,
                            overloads,
                            inference,
                        )
                    })
                    .collect()
            });
            let overload_arguments = arguments
                .iter()
                .zip(&argument_types)
                .map(|(argument, actual)| overload_argument_from_actual(argument, actual))
                .collect::<Vec<_>>();
            let (callable, selection) =
                match inference.resolve_contextual_overload(expression, overload, &overload_arguments, expected) {
                    Ok(resolved) => resolved,
                    Err(message) => {
                        diagnostics.push(module_diagnostic(module, "B0004", message, *name_span));
                        return ScalarType::Error;
                    }
                };
            let ScalarType::Callable {
                outputs,
                parameters,
            } = callable
            else {
                unreachable!("overload arms are callable")
            };
            for (argument, parameter) in arguments.iter().zip(&parameters) {
                let actual = expression_type_in_module_expected(
                    argument,
                    Some(parameter),
                    scope,
                    visible_names,
                    folded_names,
                    module,
                    modules,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                expect_module_type(
                    module,
                    parameter,
                    &actual,
                    expression_span(argument),
                    diagnostics,
                );
            }
            if diagnostics.len() == diagnostics_before_arguments {
                inference.record_call_signature(
                    expression,
                    &parameters,
                    &outputs,
                    Some((selection, overload.origin)),
                );
            }
            return scalar_call_result_in_module(&outputs);
        }
    }
    if let ScalarExpression::Unary {
        operator: UnaryOperator::Negate,
        operand,
        span,
    } = expression
    {
        if let Some(expected) = expected.filter(|ty| is_float_type(ty)) {
            let actual = expression_type_in_module_expected(
                operand,
                Some(expected),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            expect_module_type(module, expected, &actual, *span, diagnostics);
            return actual;
        }
        if let ScalarExpression::Integer { value, .. } = operand.as_ref() {
            if let Some(
                expected @ (ScalarType::I8
                | ScalarType::I16
                | ScalarType::I32
                | ScalarType::I64
                | ScalarType::I128
                | ScalarType::U8
                | ScalarType::U16
                | ScalarType::U32
                | ScalarType::U64
                | ScalarType::U128),
            ) = expected
            {
                let value = -value;
                let diagnostics_before_range = diagnostics.len();
                validate_integer_range_for_type(module, &value, *span, expected, diagnostics);
                if diagnostics.len() == diagnostics_before_range {
                    inference.record_folded_signed_integer_magnitude(operand);
                }
                return expected.clone();
            }
        }
    }
    if let ScalarExpression::If {
        condition,
        then_branch,
        else_branch,
        span,
    } = expression
    {
        let condition_type = expression_type_in_module(
            condition,
            scope,
            visible_names,
            folded_names,
            module,
            modules,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        );
        if !is_error_type(&condition_type) && !scalar_type_equal(&condition_type, &ScalarType::Bool)
        {
            diagnostics.push(module_diagnostic(
                module,
                "B0005",
                "conditional expression requires bool",
                *span,
            ));
        }
        let then_contextual = expected.is_none() && is_contextual_float_arm(then_branch, inference);
        let else_contextual = expected.is_none() && is_contextual_float_arm(else_branch, inference);
        let mut check_arm = |branch: &ScalarBlock, context: Option<&ScalarType>| {
            block_type_in_module_expected(
                branch,
                context,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            )
        };
        let (then_type, else_type) = if then_contextual && !else_contextual {
            let other = check_arm(else_branch, None);
            (check_arm(then_branch, is_float_type(&other).then_some(&other)), other)
        } else {
            let other = check_arm(then_branch, expected);
            let context = expected.or_else(|| (else_contextual && is_float_type(&other)).then_some(&other));
            let contextual = check_arm(else_branch, context);
            (other, contextual)
        };
        if let Some(joined) = runtime_array_join(expected, &then_type, &else_type) {
            return joined;
        }
        if !is_error_type(&then_type)
            && !is_error_type(&else_type)
            && !scalar_type_equal(&then_type, &else_type)
        {
            diagnostics.push(module_diagnostic(
                module,
                "B0006",
                "conditional branches must have equal types",
                *span,
            ));
        }
        return then_type;
    }
    if let ScalarExpression::Name { name, span } = expression {
        if is_null_literal_name(name) {
            if let Some(
                pointer @ ScalarType::RawPointer(_) | pointer @ ScalarType::CheckedReference { .. },
            ) = expected
            {
                return pointer.clone();
            }
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "null requires a pointer context",
                *span,
            ));
            return ScalarType::Error;
        }
    }
    if let ScalarExpression::Utf8 { span, .. } = expression {
        let Some(expected) = expected else {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "string literal requires a std.utf8 context",
                *span,
            ));
            return ScalarType::Error;
        };
        if let Some(utf8) = utf8_type_from_context(module, modules, expected) {
            return utf8;
        }
        let utf8 = utf8_type_from_namespace_target(module, modules, *span, diagnostics);
        expect_module_type(module, &utf8, expected, *span, diagnostics);
        return ScalarType::Error;
    }
    if let ScalarExpression::AnonymousCallable { .. } = expression {
        if inference.is_nominated_inline_element(expression) {
            if let Some(signature) = expected.filter(|ty| super::anonymous_callable::inline_fixed_signature(ty)) {
                return signature.clone();
            }
        }
    }
    if let ScalarExpression::ArrayLiteral { elements, span } = expression {
        let literal = expected.and_then(|ty| array_literal_type(ty, elements.len(), *span));
        let Some(ScalarType::Array { element, length, .. }) = literal.as_ref() else {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "array literal requires an array context",
                *span,
            ));
            return ScalarType::Error;
        };
        if elements.len() as u64 != *length {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "array literal element count does not match fixed array length",
                *span,
            ));
        }
        for value in elements {
            let actual = expression_type_in_module_expected(
                value,
                Some(element),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            expect_module_type(
                module,
                element,
                &actual,
                expression_span(value),
                diagnostics,
            );
        }
        return literal.expect("validated array literal type");
    }
    if let ScalarExpression::StructLiteral { fields, span } = expression {
        let Some(ScalarType::Struct(id)) = expected else {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "struct literal requires a struct context",
                *span,
            ));
            return ScalarType::Error;
        };
        let Some(structure) = modules
            .iter()
            .flat_map(|module| module.structs.iter())
            .find(|structure| structure.id == *id)
        else {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "invalid struct type",
                *span,
            ));
            return ScalarType::Error;
        };
        if structure.copy_policy == CopyPolicy::Copy {
            inference.record_copy_struct_literal(expression);
        }
        let mut seen = BTreeSet::new();
        let mut initialized = BTreeSet::new();
        for field in fields {
            if !seen.insert(field.name.clone()) {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0002",
                    "duplicate struct literal field",
                    field.name_span,
                ));
                continue;
            }
            let Some(declared) = structure.fields.iter().find(|item| item.name == field.name)
            else {
                diagnostics.push(module_diagnostic(
                    module,
                    "M0002",
                    "unknown struct field",
                    field.name_span,
                ));
                continue;
            };
            initialized.insert(field.name.clone());
            TailConditionalTyping::Module { module, modules }.validate_array_allocator_selection(
                &declared.ty, false, field.allocator.as_ref(), scope, diagnostics, inference,
            );
            let prior_diagnostics = diagnostics.len();
            let actual = expression_type_in_module_expected(
                &field.value,
                Some(&declared.ty),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            expect_module_type(module, &declared.ty, &actual, field.span, diagnostics);
            if diagnostics.len() == prior_diagnostics && scalar_type_equal(&declared.ty, &actual) {
                inference.record_literal_field(&field.value, &declared.id);
            }
        }
        if initialized.len() != structure.fields.len() {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "struct literal must initialize every field",
                *span,
            ));
        }
        return ScalarType::Struct(id.clone());
    }
    if let ScalarExpression::Integer { value, span } = expression {
        if let Some(
            expected @ (ScalarType::I8
            | ScalarType::I16
            | ScalarType::I32
            | ScalarType::I64
            | ScalarType::I128
            | ScalarType::U8
            | ScalarType::U16
            | ScalarType::U32
            | ScalarType::U64
            | ScalarType::U128),
        ) = expected
        {
            validate_integer_range_for_type(module, value, *span, expected, diagnostics);
            return expected.clone();
        }
    }
    if let ScalarExpression::Float { .. } = expression {
        if matches!(expected, Some(ScalarType::F32 | ScalarType::F64)) {
            if let ScalarExpression::Float { value, span, .. } = expression {
                if matches!(expected, Some(ScalarType::F32)) && !(*value as f32).is_finite() {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0010",
                        "floating-point literal is outside the f32 range",
                        *span,
                    ));
                    return ScalarType::Error;
                }
            }
            return expected.cloned().expect("float context");
        }
    }
    if let ScalarExpression::Block(block) = expression {
        return block_type_in_module_expected(
            block,
            expected,
            scope,
            visible_names,
            folded_names,
            module,
            modules,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        );
    }
    if let ScalarExpression::Binary {
        operator,
        left,
        right,
        span,
    } = expression
    {
        if matches!(operator, BinaryOperator::IntegerMode(..)) {
            let (left_type, right_type) = check_integer_mode_operands(left, right, expected, |operand, expected| {
                expression_type_in_module_expected(
                    operand, expected, scope, visible_names, folded_names, module, modules,
                    diagnostics, unsafe_context, overloads, inference,
                )
            });
            return integer_mode_result(left_type, right_type, || diagnostics.push(module_diagnostic(
                module, "B0003", "arithmetic mode requires two operands of the same integer type", *span,
            )));
        }
        let comparison = matches!(
            operator,
            BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterEqual
        );
        let boolean = matches!(operator, BinaryOperator::And | BinaryOperator::Or);
        let integer_operator = is_homogeneous_integer_operator(operator);
        let arithmetic_context = expected.filter(|ty| {
            matches!(
                ty,
                ScalarType::I8
                    | ScalarType::I16
                    | ScalarType::I32
                    | ScalarType::I64
                    | ScalarType::I128
                    | ScalarType::U8
                    | ScalarType::U16
                    | ScalarType::U32
                    | ScalarType::U64
                    | ScalarType::U128
                    | ScalarType::F32
                    | ScalarType::F64
            )
        });
        if arithmetic_context.is_none()
            && float_literal_arithmetic_operands(operator, left, right, inference) != (false, false)
        {
            return expression_type_in_module(
                expression, scope, visible_names, folded_names, module, modules, diagnostics,
                unsafe_context, overloads, inference,
            );
        }
        let bool_context = ScalarType::Bool;
        let (left_type, right_type) = if arithmetic_context.is_none() && (integer_operator || (is_float_arithmetic_operator(operator)
            && (is_integer_literal_operand(left) || is_integer_literal_operand(right)))) {
            infer_homogeneous_integer_operands(left, right, |operand, expected| {
                expression_type_in_module_expected(
                    operand, expected, scope, visible_names, folded_names, module, modules,
                    diagnostics, unsafe_context, overloads, inference,
                )
            })
        } else if comparison && is_null_expression(left) {
            let right_type = expression_type_in_module_expected(
                right,
                None,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let left_type = expression_type_in_module_expected(
                left,
                Some(&right_type),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            (left_type, right_type)
        } else if comparison && matches!(left.as_ref(), ScalarExpression::Float { .. }) {
            let right_type = expression_type_in_module(
                right,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let left_type = expression_type_in_module_expected(
                left,
                Some(&right_type),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            (left_type, right_type)
        } else if comparison && matches!(right.as_ref(), ScalarExpression::Float { .. }) {
            let left_type = expression_type_in_module(
                left,
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let right_type = expression_type_in_module_expected(
                right,
                Some(&left_type),
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            (left_type, right_type)
        } else {
            let left_type = expression_type_in_module_expected(
                left,
                if boolean {
                    Some(&bool_context)
                } else {
                    arithmetic_context
                },
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let right_type = expression_type_in_module_expected(
                right,
                if boolean {
                    Some(&bool_context)
                } else if comparison {
                    Some(&left_type)
                } else {
                    arithmetic_context
                },
                scope,
                visible_names,
                folded_names,
                module,
                modules,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            (left_type, right_type)
        };
        if boolean {
            expect_module_type(module, &ScalarType::Bool, &left_type, *span, diagnostics);
            expect_module_type(module, &ScalarType::Bool, &right_type, *span, diagnostics);
            return ScalarType::Bool;
        }
        if is_error_type(&left_type) || is_error_type(&right_type) {
            return ScalarType::Error;
        }
        if let Some(result) = raw_pointer_binary_result(
            operator, &left_type, &right_type, unsafe_context, |code, message| {
                diagnostics.push(module_diagnostic(module, code, message, *span));
            },
        ) {
            return result;
        }
        if comparison {
            expect_module_type(module, &left_type, &right_type, *span, diagnostics);
            return ScalarType::Bool;
        }
        if integer_operator {
            expect_module_integer(module, &left_type, *span, diagnostics);
            expect_module_integer(module, &right_type, *span, diagnostics);
            expect_module_type(module, &left_type, &right_type, *span, diagnostics);
            return left_type;
        }
        let required = required_binary_arithmetic_type(arithmetic_context, &left_type);
        if let Some(required) = required {
            expect_module_type(module, required, &left_type, *span, diagnostics);
        }
        expect_module_type(module, &left_type, &right_type, *span, diagnostics);
        return required.cloned().unwrap_or(left_type);
    }
    expression_type_in_module(
        expression,
        scope,
        visible_names,
        folded_names,
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    )
}

fn utf8_type_from_namespace_target(
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) -> ScalarType {
    let structure = module
        .namespace_bindings
        .iter()
        .filter_map(|binding| {
            modules
                .iter()
                .find(|candidate| candidate.source == &binding.target)
        })
        .flat_map(|target| target.structs.iter())
        .find(|structure| structure.name == "utf8");
    match structure {
        Some(structure) => ScalarType::Struct(structure.id.clone()),
        None => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "std.utf8 is unavailable",
                span,
            ));
            ScalarType::Error
        }
    }
}

fn utf8_type_from_context(
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    expected: &ScalarType,
) -> Option<ScalarType> {
    let ScalarType::Struct(expected_id) = expected else {
        return None;
    };
    module
        .namespace_bindings
        .iter()
        .filter(|binding| binding.target == expected_id.source)
        .filter_map(|binding| {
            modules
                .iter()
                .find(|candidate| candidate.source == &binding.target)
        })
        .flat_map(|target| target.structs.iter())
        .find(|structure| structure.id == *expected_id && structure.name == "utf8")
        .map(|structure| ScalarType::Struct(structure.id.clone()))
}

fn checked_project_struct<'a, 'm>(
    owner: &ScalarStructId,
    modules: &'m [ScalarModuleTyping<'a>],
) -> Option<(&'m std::rc::Rc<ScalarStructId>, &'a ScalarStruct)> {
    let index = modules.first()?.struct_index.get_or_init(|| {
        let mut index = BTreeMap::new();
        for (module, typing) in modules.iter().enumerate() {
            for (slot, structure) in typing.structs.iter().enumerate() {
                index.entry(std::rc::Rc::new(structure.id.clone())).or_insert((module, slot));
            }
        }
        index
    });
    let (shared_owner, &(module, slot)) = index.get_key_value(owner)?;
    Some((shared_owner, modules.get(module)?.structs.get(slot)?))
}



// A literal always has an exact fixed extent, even when the receiving
// context erases the extent. Preserve that evidence for storage lowering.
fn runtime_array_join(expected: Option<&ScalarType>, left: &ScalarType, right: &ScalarType) -> Option<ScalarType> {
    let expected = expected.filter(|ty| matches!(ty, ScalarType::RuntimeArray { .. }))?;
    (scalar_type_equal(expected, left) && scalar_type_equal(expected, right)).then(|| expected.clone())
}

fn array_literal_type(expected: &ScalarType, length: usize, span: ByteSpan) -> Option<ScalarType> {
    match expected {
        ScalarType::Array { .. } => Some(expected.clone()),
        ScalarType::RuntimeArray { element, .. } => Some(ScalarType::Array {
            element: element.clone(),
            length: length as u64,
            length_span: span,
            span,
        }),
        _ => None,
    }
}



#[cfg(feature = "internal-checker")]
fn checked_authored_snapshot_field<'a>(
    owner: &ScalarStructId, name: &str, modules: &[ScalarModuleTyping<'a>],
) -> Option<(std::rc::Rc<ScalarStructId>, &'a ScalarStructField)> {
    let (shared_owner, structure) = checked_project_struct(owner, modules)?;
    let field = structure.fields.iter().find(|field| field.name == name)?;
    Some((shared_owner.clone(), field))
}

fn checked_value_field<'a>(
    receiver: &ScalarType,
    name: &str,
    lookup: impl FnOnce(&ScalarStructId) -> Option<&'a ScalarStruct>,
) -> Result<&'a ScalarStructField, &'static str> {
    let ScalarType::Struct(id) = receiver else {
        return Err("field value receiver must be a copy struct");
    };
    let structure = lookup(id)
        .filter(|structure| &structure.id == id && structure.copy_policy == CopyPolicy::Copy)
        .ok_or("field value receiver must be a copy struct")?;
    structure.fields.iter().find(|field| field.name == name).ok_or("unknown struct field")
}

fn member_field_in_module<'a>(
    receiver: &ScalarType,
    name: &str,
    name_span: ByteSpan,
    span: ByteSpan,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'a>],
    diagnostics: &mut Vec<super::Diagnostic>,
) -> Option<&'a ScalarStructField> {
    let structure_id = match receiver {
        ScalarType::Struct(id) => id,
        ScalarType::RawPointer(inner) => match inner.as_ref() {
            ScalarType::Struct(id) => id,
            _ => {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "value has no field",
                    span,
                ));
                return None;
            }
        },
        _ => unreachable!("field receiver must be a struct or pointer to a struct"),
    };
    let Some(structure) = modules
        .iter()
        .flat_map(|module| module.structs.iter())
        .find(|structure| structure.id == *structure_id)
    else {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "value has no field",
            span,
        ));
        return None;
    };
    let Some(field) = structure.fields.iter().find(|field| field.name == name) else {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "value has no field",
            name_span,
        ));
        return None;
    };
    Some(field)
}

fn is_independently_unaddressable_packed_field<'a>(
    place: &ScalarPlace,
    mut structures: impl Iterator<Item = &'a ScalarStruct>,
) -> bool {
    let ScalarPlace::Field { field: ScalarFieldReference::Resolved(field), .. } = place else {
        return false;
    };
    structures.find(|candidate| candidate.id == field.structure)
        .and_then(|candidate| candidate.fields.get(field.index))
        .filter(|candidate| candidate.id == *field)
        .is_some_and(|candidate| candidate.packed_bits.is_some())
}

fn is_supported_checked_address_place(place: &ScalarPlace) -> bool {
    fn named_storage_projection(place: &ScalarPlace) -> bool {
        match place {
            ScalarPlace::Contextual { .. } => false,
            ScalarPlace::Name { .. } => true,
            ScalarPlace::Field { base, .. } | ScalarPlace::Index { base, .. } =>
                named_storage_projection(base),
            // This change is for typed named storage, not for projecting a
            // reborrow from an already dereferenced (possibly raw) pointer.
            ScalarPlace::Dereference { .. } => false,
        }
    }
    match place {
        ScalarPlace::Contextual { .. } => false,
        ScalarPlace::Name { .. } => true,
        ScalarPlace::Field { base, .. } => named_storage_projection(base),
        ScalarPlace::Dereference { raw_explicit, .. } => !*raw_explicit,
        ScalarPlace::Index { base, .. } => is_supported_checked_address_place(base),
    }
}

fn permits_named_checked_field_borrow(
    place: &ScalarPlace,
    mode: ScalarReferenceMutability,
    scope: &BTreeMap<String, ScalarType>,
) -> bool {
    let ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(_), .. } = place else {
        return false;
    };
    let ScalarPlace::Dereference { pointer, .. } = base.as_ref() else { return false };
    let ScalarExpression::Name { name, .. } = pointer.as_ref() else { return false };
    matches!(scope.get(name), Some(ScalarType::CheckedReference {
        mutability, inner,
    }) if (mode == ScalarReferenceMutability::Shared || *mutability == ScalarReferenceMutability::Mutable)
        && matches!(inner.as_ref(), ScalarType::Struct(_)))
}

fn named_checked_fixed_projection_index<'a>(
    place: &'a ScalarPlace,
    mode: ScalarReferenceMutability,
    scope: &BTreeMap<String, ScalarType>,
) -> Option<(&'a ScalarPlace, &'a ScalarExpression)> {
    let ScalarPlace::Index { base, index, .. } = place else { return None };
    let direct = matches!(base.as_ref(), ScalarPlace::Dereference { pointer, .. }
        if matches!(pointer.as_ref(), ScalarExpression::Name { name, .. }
            if matches!(scope.get(name), Some(ScalarType::CheckedReference { mutability, inner })
                if (mode == ScalarReferenceMutability::Shared || *mutability == ScalarReferenceMutability::Mutable)
                    && matches!(inner.as_ref(), ScalarType::Array { .. }))));
    (direct || permits_named_checked_field_borrow(base, mode, scope)).then_some((base, index))
}

fn named_checked_runtime_projection_index<'a>(
    place: &'a ScalarPlace,
    mode: ScalarReferenceMutability,
    scope: &BTreeMap<String, ScalarType>,
) -> Option<(&'a ScalarPlace, &'a ScalarExpression)> {
    let ScalarPlace::Index { base, index, .. } = place else { return None; };
    let ScalarPlace::Dereference { pointer, .. } = base.as_ref() else { return None; };
    let ScalarExpression::Name { name, .. } = pointer.as_ref() else { return None; };
    let ScalarType::CheckedReference { mutability, inner } = scope.get(name)? else { return None; };
    ((mode == ScalarReferenceMutability::Shared || *mutability == ScalarReferenceMutability::Mutable)
        && matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
            if super::reference::aggregate::ordinary_value(element)))
        .then_some((base, index))
}

fn checked_projected_element(
    place: &ScalarPlace,
    index: &ScalarExpression,
    index_type: ScalarType,
    base: ScalarType,
    mutability: ScalarReferenceMutability,
    inference: &mut ScalarInferenceBuilder<'_>,
    diagnose: impl FnOnce(&str),
) -> ScalarType {
    match base {
        ScalarType::Array { element, length, .. }
            if super::reference::aggregate::ordinary_value(&element)
                && index_type == ScalarType::U64
                && match index {
                    ScalarExpression::Integer { value, .. } => value >= &0.into() && value < &length.into(),
                    _ => true, // The prepared borrow checker must prove a concrete in-range value.
                } =>
        {
            inference.record_place_type(place, &element);
            ScalarType::CheckedReference { mutability, inner: element }
        }
        ScalarType::Error => ScalarType::Error,
        _ => {
            diagnose("checked projected borrow requires an in-range index into a fixed ordinary scalar array");
            ScalarType::Error
        }
    }
}

fn is_addressable_checked_reference_type(ty: &ScalarType) -> bool {
    !matches!(
        ty,
        ScalarType::Unit | ScalarType::Callable { .. } | ScalarType::Error
    )
}

fn checked_inline_copy_record<'a>(
    ty: &ScalarType, lookup: &dyn Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
) -> bool {
    matches!(ty, ScalarType::Struct(id) if lookup(id).is_some_and(|row| row.copy_policy == CopyPolicy::Copy))
        && super::reference::aggregate::ordinary_inline_projection_row(ty, lookup)
}

fn checked_address_type(
    mutability: ScalarReferenceMutability,
    place: &ScalarPlace,
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if let Some((base, index)) = named_checked_fixed_projection_index(place, mutability, scope) {
        let array = checked_dereference_type(base, span, scope, program, diagnostics, false, overloads, inference);
        let index_type = expression_type_expected(index, &ScalarType::U64, scope,
            &BTreeSet::new(), &BTreeMap::new(), program, diagnostics, false, overloads, inference);
        return checked_projected_element(place, index, index_type, array, mutability, inference,
            |message| diagnostics.push(diagnostic(program, "B0003", message, span)));
    }
    if permits_named_checked_field_borrow(place, mutability, scope) {
        let inner = checked_dereference_type(place, span, scope, program, diagnostics, false, overloads, inference);
        // Type the inline place without granting permission to borrow it.
        // Ownership still has to prove the live exclusive route.
        let inline_record = mutability == ScalarReferenceMutability::Mutable
            && checked_inline_copy_record(&inner, &|id| program.structs.iter().find(|row| row.id == *id));
        if super::reference::aggregate::ordinary_value(&inner) || inline_record {
            return ScalarType::CheckedReference { mutability, inner: Box::new(inner) };
        }
        if inner != ScalarType::Error {
            diagnostics.push(diagnostic(program, "B0003",
                "checked projected borrow requires an ordinary Copy field", span));
        }
        return ScalarType::Error;
    }
    if is_independently_unaddressable_packed_field(place, program.structs.iter()) {
        diagnostics.push(diagnostic(program, "B0003", "a packed field has no independent address; borrow the backing value instead", span));
        return ScalarType::Error;
    }
    if !is_supported_checked_address_place(place) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            "checked address requires a storage name or direct storage field",
            span,
        ));
        return ScalarType::Error;
    }
    let inner = if let ScalarPlace::Dereference { pointer, .. } = place {
        match expression_type(
            pointer,
            scope,
            &BTreeSet::new(),
            &BTreeMap::new(),
            program,
            diagnostics,
            false,
            overloads,
            inference,
        ) {
            ScalarType::CheckedReference {
                mutability: parent_mode,
                inner,
            } if mutability == ScalarReferenceMutability::Shared
                || parent_mode == ScalarReferenceMutability::Mutable =>
            {
                *inner
            }
            ScalarType::RawPointer(_) => {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "checked address requires a storage name or direct storage field",
                    span,
                ));
                return ScalarType::Error;
            }
            _ => {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "checked reborrow requires a compatible checked reference",
                    span,
                ));
                return ScalarType::Error;
            }
        }
    } else {
        place_type(place, scope, program, diagnostics, overloads, inference)
    };
    if !is_addressable_checked_reference_type(&inner) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            "checked address requires a storage name or direct storage field",
            span,
        ));
        return ScalarType::Error;
    }
    if matches!(place, ScalarPlace::Dereference { .. }) {
        inference.record_place_type(place, &inner);
    }
    ScalarType::CheckedReference {
        mutability,
        inner: Box::new(inner),
    }
}

fn checked_address_type_in_module(
    mutability: ScalarReferenceMutability,
    place: &ScalarPlace,
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if mutability == ScalarReferenceMutability::Shared || inference.nominates_private_mutable_projection() {
        if let ScalarPlace::Index { base, index, .. } = place {
            let mut cursor = base.as_ref();
            let rooted = loop {
                let ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(_), .. } = cursor
                    else { break false; };
                let ScalarPlace::Index { base, .. } = base.as_ref() else { break false; };
                if let ScalarPlace::Name { name, .. } = base.as_ref() {
                    break matches!(scope.get(name), Some(ScalarType::RuntimeArray { element, .. })
                        if matches!(element.as_ref(), ScalarType::Struct(_)));
                }
                cursor = base;
            };
            if rooted {
                let array = place_type_in_module(base, scope, module, modules, diagnostics, overloads, inference);
                let selector = expression_type_in_module_expected(index, Some(&ScalarType::U64), scope,
                    &BTreeSet::new(), &BTreeMap::new(), module, modules, diagnostics, false, overloads, inference);
                if let ScalarType::RuntimeArray { element, .. } = array {
                    if selector == ScalarType::U64 && super::reference::aggregate::ordinary_value(&element) {
                        inference.record_place_type(place, &element);
                        return ScalarType::CheckedReference { mutability, inner: element };
                    }
                }
                diagnostics.push(module_diagnostic(module, "B0003",
                    "checked indexed child borrow requires an ordinary element and a u64 selector", span));
                return ScalarType::Error;
            }
        }
    }
    if let Some((base, index)) = named_checked_runtime_projection_index(place, mutability, scope) {
        let array = checked_dereference_type_in_module(base, span, scope, module, modules,
            diagnostics, false, overloads, inference);
        let selector = expression_type_in_module_expected(index, Some(&ScalarType::U64), scope,
            &BTreeSet::new(), &BTreeMap::new(), module, modules, diagnostics, false, overloads, inference);
        if let ScalarType::RuntimeArray { element, .. } = array {
            if selector == ScalarType::U64 && matches!(index, ScalarExpression::Name { .. }) {
                inference.record_place_type(place, &element);
                return ScalarType::CheckedReference { mutability, inner: element };
            }
        }
        diagnostics.push(module_diagnostic(module, "B0003",
            "checked runtime element borrow requires an exact lexical u64 selector", span));
        return ScalarType::Error;
    }
    if let Some((base, index)) = named_checked_fixed_projection_index(place, mutability, scope) {
        let array = checked_dereference_type_in_module(base, span, scope, module, modules,
            diagnostics, false, overloads, inference);
        let index_type = expression_type_in_module_expected(index, Some(&ScalarType::U64), scope,
            &BTreeSet::new(), &BTreeMap::new(), module, modules, diagnostics, false, overloads, inference);
        return checked_projected_element(place, index, index_type, array, mutability, inference,
            |message| diagnostics.push(module_diagnostic(module, "B0003", message, span)));
    }
    if permits_named_checked_field_borrow(place, mutability, scope) {
        let inner = checked_dereference_type_in_module(place, span, scope, module, modules, diagnostics, false, overloads, inference);
        let inline_record = mutability == ScalarReferenceMutability::Mutable
            && checked_inline_copy_record(&inner, &|id|
                modules.get(overloads.module_ordinal_for_source(&id.source)?)?
                    .structs.get(id.index).filter(|structure| &structure.id == id));
        if super::reference::aggregate::ordinary_value(&inner) || inline_record {
            return ScalarType::CheckedReference { mutability, inner: Box::new(inner) };
        }
        if inner != ScalarType::Error {
            diagnostics.push(module_diagnostic(module, "B0003",
                "checked projected borrow requires an ordinary Copy field", span));
        }
        return ScalarType::Error;
    }
    if let ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. } = place {
        let mut parent = base.as_ref();
        let mut direct = true;
        let named_root = loop {
            let ScalarPlace::Index { base, .. } = parent else { break false; };
            match base.as_ref() {
                ScalarPlace::Name { name, .. } => break matches!(scope.get(name), Some(ScalarType::RuntimeArray { element, .. })
                    if matches!(element.as_ref(), ScalarType::Struct(id) if !direct || id == &field.structure)),
                ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(_), .. } => {
                    direct = false;
                    parent = base.as_ref();
                }
                _ => break false,
            }
        };
        if named_root {
            let inner = place_type_in_module(place, scope, module, modules, diagnostics, overloads, inference);
            let nested_copy = !direct
                && (mutability == ScalarReferenceMutability::Shared || inference.nominates_private_mutable_projection())
                && overloads.module_ordinal_for_source(&field.structure.source)
                    .and_then(|ordinal| modules.get(ordinal))
                    .and_then(|owner| owner.structs.get(field.structure.index))
                    .is_some_and(|row| row.id == field.structure && row.copy_policy == CopyPolicy::Copy);
            if (direct || nested_copy) && super::reference::aggregate::ordinary_value(&inner) {
                // The typed nested candidate does not establish the array extent or lifetime.
                // A closed projected-result occurrence must prove its actual backing.
                return ScalarType::CheckedReference { mutability, inner: Box::new(inner) };
            }
            // This nominates a checked borrow of a literal, lexical or
            // computed row candidate. The closed owner must authenticate
            // the checked row value, reaching install and actual uses.
            if matches!(base.as_ref(), ScalarPlace::Index { index, .. }
                    if matches!(index.as_ref(), ScalarExpression::Integer { value, .. }
                        if u64::try_from(value).is_ok())
                        || matches!(index.as_ref(), ScalarExpression::Name { name, .. }
                            if scope.get(name) == Some(&ScalarType::U64))
                        || matches!(index.as_ref(), ScalarExpression::Binary { .. }))
                && matches!(&inner, ScalarType::RuntimeArray { element, .. }
                    if matches!(element.as_ref(), ScalarType::Struct(_))
                        || super::reference::aggregate::ordinary_inline_row(element, &|id|
                            modules.get(overloads.module_ordinal_for_source(&id.source)?)?
                                .structs.get(id.index).filter(|structure| &structure.id == id)))
            {
                return ScalarType::CheckedReference { mutability, inner: Box::new(inner) };
            }
            if inner != ScalarType::Error {
                diagnostics.push(module_diagnostic(module, "B0003",
                    "checked runtime field borrow requires an ordinary Copy field", span));
            }
            return ScalarType::Error;
        }
    }
    // This nominates a checked field place for typing only. The solved private
    // runtime cohort still has to authenticate the actual formal, child loan,
    // lexical uses and original backing/extent before lowering.
    {
        if let ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. } = place {
            if let ScalarPlace::Index { base, index, .. } = base.as_ref() {
                if let (ScalarPlace::Dereference { pointer, .. }, ScalarExpression::Name { name: selector, .. }) =
                    (base.as_ref(), index.as_ref())
                {
                    if let ScalarExpression::Name { name: parent, .. } = pointer.as_ref() {
                        if scope.get(selector) == Some(&ScalarType::U64)
                            && matches!(scope.get(parent), Some(ScalarType::CheckedReference {
                                mutability: parent_mode, inner,
                            }) if *parent_mode == mutability && matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
                                if matches!(element.as_ref(), ScalarType::Struct(id) if id == &field.structure)))
                        {
                            let inner = check_place_type_in_module(
                                place, scope, module, modules, diagnostics, overloads, inference,
                                PlaceTypeMode::IndexedRead { unsafe_context: false },
                            );
                            if super::reference::aggregate::ordinary_value(&inner) {
                                inference.record_place_type(place, &inner);
                                return ScalarType::CheckedReference { mutability, inner: Box::new(inner) };
                            }
                            if inner != ScalarType::Error {
                                diagnostics.push(module_diagnostic(module, "B0003",
                                    "checked runtime field borrow requires an ordinary Copy field", span));
                            }
                            return ScalarType::Error;
                        }
                    }
                }
            }
        }
    }
    if is_independently_unaddressable_packed_field(place, modules.iter().flat_map(|entry| entry.structs.iter())) {
        diagnostics.push(module_diagnostic(module, "B0003", "a packed field has no independent address; borrow the backing value instead", span));
        return ScalarType::Error;
    }
    if !is_supported_checked_address_place(place) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "checked address requires a storage name or direct storage field",
            span,
        ));
        return ScalarType::Error;
    }
    let inner = if let ScalarPlace::Dereference { pointer, .. } = place {
        match expression_type_in_module(
            pointer,
            scope,
            &BTreeSet::new(),
            &BTreeMap::new(),
            module,
            modules,
            diagnostics,
            false,
            overloads,
            inference,
        ) {
            ScalarType::CheckedReference {
                mutability: parent_mode,
                inner,
            } if mutability == ScalarReferenceMutability::Shared
                || parent_mode == ScalarReferenceMutability::Mutable =>
            {
                *inner
            }
            ScalarType::RawPointer(_) => {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "checked address requires a storage name or direct storage field",
                    span,
                ));
                return ScalarType::Error;
            }
            _ => {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "checked reborrow requires a compatible checked reference",
                    span,
                ));
                return ScalarType::Error;
            }
        }
    } else {
        place_type_in_module(
            place,
            scope,
            module,
            modules,
            diagnostics,
            overloads,
            inference,
        )
    };
    if !is_addressable_checked_reference_type(&inner) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "checked address requires a storage name or direct storage field",
            span,
        ));
        return ScalarType::Error;
    }
    if matches!(place, ScalarPlace::Dereference { .. }) {
        inference.record_place_type(place, &inner);
    }
    ScalarType::CheckedReference {
        mutability,
        inner: Box::new(inner),
    }
}

fn place_is_direct_const_projection(mut place: &ScalarPlace) -> bool {
    loop {
        match place {
            ScalarPlace::Contextual { .. } => return false,
            ScalarPlace::Name { name, .. } => return is_const_binding_name(name),
            ScalarPlace::Field { base, .. } | ScalarPlace::Index { base, .. } => place = base,
            ScalarPlace::Dereference { .. } => return false,
        }
    }
}

fn is_local_struct_field_assignment<'a>(
    place: &ScalarPlace,
    ty: &ScalarType,
    scope: &BTreeMap<String, ScalarType>,
    globals: &BTreeMap<String, ScalarType>,
    lookup: impl Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
) -> bool {
    if !matches!(ty, ScalarType::Struct(_)) || !matches!(place, ScalarPlace::Field { .. }) {
        return false;
    }
    let mut root = place;
    while let ScalarPlace::Field { base, .. } = root {
        root = base;
    }
    let ScalarPlace::Name { name, .. } = root else { return false };
    !is_const_binding_name(name) && !globals.contains_key(name)
        && scope.get(name).is_some_and(|ty| super::reference::aggregate::ordinary_inline_row(ty, &lookup))
}

fn writable_place_type(
    place: &ScalarPlace,
    target_span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if place_is_direct_const_projection(place) {
        diagnostics.push(diagnostic(program, "B0007",
            "assignment targets a SCREAMING_SNAKE_CASE const binding", target_span));
        return ScalarType::Error;
    }
    if writable_place_contains_raw_dereference(
        place,
        scope,
        program,
        diagnostics,
        overloads,
        inference,
    ) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            "assignment through raw pointer dereference is not supported",
            target_span,
        ));
        return ScalarType::Error;
    }
    let ty = projected_path_type(ProjectedAccess::write(unsafe_context), place, scope, program, diagnostics, overloads, inference);
    if is_local_struct_field_assignment(place, &ty, scope, overloads.module_scope(), |id| {
        program.structs.iter().find(|row| row.id == *id)
    }) {
        return ty;
    }
    if matches!(ty, ScalarType::Struct(_) | ScalarType::Array { .. })
        && !(is_direct_fixed_array_element(place, scope)
            && copy_policy(&ty, program.structs, program.enums, &BTreeSet::new())
                == Ok(CopyPolicy::Copy))
    {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            "assignment place requires a scalar leaf type",
            target_span,
        ));
        return ScalarType::Error;
    }
    ty
}

fn writable_place_type_in_module(
    place: &ScalarPlace,
    target_span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if place_is_direct_const_projection(place) {
        diagnostics.push(module_diagnostic(module, "B0007",
            "assignment targets a SCREAMING_SNAKE_CASE const binding", target_span));
        return ScalarType::Error;
    }
    if writable_place_contains_raw_dereference_in_module(
        place,
        scope,
        module,
        modules,
        diagnostics,
        overloads,
        inference,
    ) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "assignment through raw pointer dereference is not supported",
            target_span,
        ));
        return ScalarType::Error;
    }
    let ty = projected_path_type_in_module(
        ProjectedAccess::write(unsafe_context), place,
        scope,
        module,
        modules,
        diagnostics,
        overloads,
        inference,
    );
    if is_local_struct_field_assignment(place, &ty, scope, module.members, |id| {
        modules.iter().find(|owner| owner.source == &id.source)
            .and_then(|owner| owner.structs.iter().find(|row| row.id == *id))
    }) {
        return ty;
    }
    if matches!(ty, ScalarType::Struct(_) | ScalarType::Array { .. }) {
        let fixed = is_direct_fixed_array_element(place, scope);
        let nominated = matches!(ty, ScalarType::Struct(_))
            && matches!(place, ScalarPlace::Index { base, .. } if
                inference.allows_private_runtime_write_candidate(base.as_ref()));
        let policy = copy_policy_with(
            &ty,
            &BTreeSet::new(),
            &mut |id| modules.iter().find(|candidate| candidate.source == &id.source)
                .and_then(|owner| owner.structs.iter().find(|structure| structure.id == *id))
                .map(|structure| structure.copy_policy),
            &mut |id| modules.iter().find(|candidate| candidate.source == &id.source)
                .and_then(|owner| owner.enums.iter().find(|enumeration| enumeration.id == *id))
                .map(|enumeration| enumeration.copy_policy),
        );
        if (fixed && policy == Ok(CopyPolicy::Copy))
            || (nominated && matches!(policy, Ok(CopyPolicy::Copy | CopyPolicy::Move)))
        { return ty; }
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "assignment place requires a scalar leaf type",
            target_span,
        ));
        return ScalarType::Error;
    }
    ty
}

fn writable_place_contains_raw_dereference(
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> bool {
    match place {
        ScalarPlace::Contextual { .. } => false,
        ScalarPlace::Name { .. } => false,
        ScalarPlace::Field { base, .. } | ScalarPlace::Index { base, .. } => {
            writable_place_contains_raw_dereference(
                base,
                scope,
                program,
                diagnostics,
                overloads,
                inference,
            )
        }
        ScalarPlace::Dereference { raw_explicit: true, .. } => false,
        ScalarPlace::Dereference { pointer, .. } => inference.probe_raw_dereference(|inference| {
            expression_type(
                pointer,
                scope,
                &BTreeSet::new(),
                &BTreeMap::new(),
                program,
                diagnostics,
                true,
                overloads,
                inference,
            )
        }),
    }
}

fn writable_place_contains_raw_dereference_in_module(
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> bool {
    match place {
        ScalarPlace::Contextual { .. } => false,
        ScalarPlace::Name { .. } => false,
        ScalarPlace::Field { base, .. } | ScalarPlace::Index { base, .. } => {
            writable_place_contains_raw_dereference_in_module(
                base,
                scope,
                module,
                modules,
                diagnostics,
                overloads,
                inference,
            )
        }
        ScalarPlace::Dereference { raw_explicit: true, .. } => false,
        ScalarPlace::Dereference { pointer, .. } => inference.probe_raw_dereference(|inference| {
            expression_type_in_module(
                pointer,
                scope,
                &BTreeSet::new(),
                &BTreeMap::new(),
                module,
                modules,
                diagnostics,
                true,
                overloads,
                inference,
            )
        }),
    }
}

#[derive(Clone, Copy)]
struct ProjectedAccess {
    writable: bool,
    unsafe_context: bool,
}

impl ProjectedAccess {
    fn read(unsafe_context: bool) -> Self { Self { writable: false, unsafe_context } }
    fn write(unsafe_context: bool) -> Self { Self { writable: true, unsafe_context } }
}

fn projected_path_type(
    access: ProjectedAccess,
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = match place {
        ScalarPlace::Name { .. } | ScalarPlace::Contextual { .. } => check_place_type(
            place,
            scope,
            program,
            diagnostics,
            overloads,
            inference,
            PlaceTypeMode::Ordinary,
        ),
        ScalarPlace::Dereference { pointer, span, raw_explicit } => match expression_type(
            pointer,
            scope,
            &BTreeSet::new(),
            &BTreeMap::new(),
            program,
            diagnostics,
            access.unsafe_context,
            overloads,
            inference,
        ) {
            ScalarType::RawPointer(inner) if *raw_explicit && access.unsafe_context => *inner,
            ScalarType::RawPointer(_) if *raw_explicit => {
                diagnostics.push(diagnostic(program, "B0012", "raw pointer dereference requires an unsafe block", *span));
                ScalarType::Error
            }
            ScalarType::CheckedReference {
                mutability, inner,
            } if !*raw_explicit && (!access.writable || mutability == ScalarReferenceMutability::Mutable) => *inner,
            ScalarType::Error => ScalarType::Error,
            _ => {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    if access.writable { "assignment dereference requires a mutable checked reference" } else { "indexed dereference requires a checked reference" },
                    *span,
                ));
                ScalarType::Error
            }
        },
        ScalarPlace::Field { base, field, span } => {
            let ScalarType::Struct(structure) =
                projected_path_type(access, base, scope, program, diagnostics, overloads, inference)
            else {
                diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                return ScalarType::Error;
            };
            let ScalarFieldReference::Resolved(field) = field else {
                diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                return ScalarType::Error;
            };
            let Some(field) = program
                .structs
                .iter()
                .find(|candidate| candidate.id == structure && field.structure == structure)
                .and_then(|candidate| candidate.fields.get(field.index))
                .filter(|candidate| candidate.id == *field)
            else {
                diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                return ScalarType::Error;
            };
            field.ty.clone()
        }
        ScalarPlace::Index {
            base,
            index,
            span,
            index_span,
        } => {
            let base_type =
                projected_path_type(access, base, scope, program, diagnostics, overloads, inference);
            let index_type = expression_type_expected(
                index,
                &ScalarType::U64,
                scope,
                &BTreeSet::new(),
                &BTreeMap::new(),
                program,
                diagnostics,
                access.unsafe_context,
                overloads,
                inference,
            );
            expect_type(
                program,
                &ScalarType::U64,
                &index_type,
                *index_span,
                diagnostics,
            );
            match base_type {
                ScalarType::RuntimeArray { .. } if matches!(base.as_ref(), ScalarPlace::Dereference { .. }) => {
                    diagnostics.push(diagnostic(program, "B0003",
                        "checked runtime array write requires the extent of the dereferenced backing", *span));
                    ScalarType::Error
                }
                ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
                    *element
                }
                ScalarType::RawPointer(inner) if access.unsafe_context => *inner,
                ScalarType::RawPointer(_) => {
                    diagnostics.push(diagnostic(program, "B0012", "raw pointer indexing requires an unsafe block", *span));
                    ScalarType::Error
                }
                ScalarType::Error => ScalarType::Error,
                _ => {
                    diagnostics.push(diagnostic(
                        program,
                        "B0003",
                        "indexed place requires a fixed array",
                        *span,
                    ));
                    ScalarType::Error
                }
            }
        }
    };
    inference.record_place_type(place, &ty);
    ty
}

// A namespace member is a module storage root, not a field at
// an offset from the namespace binding (the namespace has no runtime storage).
fn check_namespace_place_in_module(
    place: &ScalarPlace,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<Diagnostic>,
    inference: &mut ScalarInferenceBuilder<'_>,
    access: ProjectedAccess,
) -> Option<ScalarType> {
    let ScalarPlace::Field { base, field: ScalarFieldReference::Unresolved { name, span }, .. } = place else {
        return None;
    };
    let ScalarPlace::Name { name: receiver, .. } = base.as_ref() else { return None; };
    let namespace = module.namespace_bindings.iter().find(|binding| binding.binding == *receiver)?;
    let target = modules.iter().find(|target| target.source == &namespace.target)?;
    let Some(ty) = target.member_type(name) else {
        diagnostics.push(unknown_member_diagnostic(module, *span, target.source));
        return Some(ScalarType::Error);
    };
    if access.writable && is_const_binding_name(name) {
        diagnostics.push(module_diagnostic(module, "B0007",
            "assignment targets a SCREAMING_SNAKE_CASE const binding", *span));
        return Some(ScalarType::Error);
    }
    inference.record_resolved_namespace_place(base, target.source);
    inference.record_place_type(place, ty);
    Some(ty.clone())
}

fn projected_path_type_in_module(
    access: ProjectedAccess,
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if let Some(ty) = check_namespace_place_in_module(place, module, modules, diagnostics, inference, access) {
        return ty;
    }
    let ty = match place {
        ScalarPlace::Name { .. } | ScalarPlace::Contextual { .. } => check_place_type_in_module(
            place,
            scope,
            module,
            modules,
            diagnostics,
            overloads,
            inference,
            PlaceTypeMode::Ordinary,
        ),
        ScalarPlace::Dereference { pointer, span, raw_explicit } => match expression_type_in_module(
            pointer,
            scope,
            &BTreeSet::new(),
            &BTreeMap::new(),
            module,
            modules,
            diagnostics,
            access.unsafe_context,
            overloads,
            inference,
        ) {
            ScalarType::RawPointer(inner) if *raw_explicit && access.unsafe_context => *inner,
            ScalarType::RawPointer(_) if *raw_explicit => {
                diagnostics.push(module_diagnostic(module, "B0012", "raw pointer dereference requires an unsafe block", *span));
                ScalarType::Error
            }
            ScalarType::CheckedReference {
                mutability, inner,
            } if !*raw_explicit && (!access.writable || mutability == ScalarReferenceMutability::Mutable) => *inner,
            ScalarType::Error => ScalarType::Error,
            _ => {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    if access.writable { "assignment dereference requires a mutable checked reference" } else { "indexed dereference requires a checked reference" },
                    *span,
                ));
                ScalarType::Error
            }
        },
        ScalarPlace::Field { base, field, span } => {
            let ScalarType::Struct(structure) = projected_path_type_in_module(
                access, base,
                scope,
                module,
                modules,
                diagnostics,
                overloads,
                inference,
            ) else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "value has no field",
                    *span,
                ));
                return ScalarType::Error;
            };
            let ScalarFieldReference::Resolved(field) = field else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "value has no field",
                    *span,
                ));
                return ScalarType::Error;
            };
            let Some(field) = modules
                .iter()
                .flat_map(|candidate| candidate.structs.iter())
                .find(|candidate| candidate.id == structure && field.structure == structure)
                .and_then(|candidate| candidate.fields.get(field.index))
                .filter(|candidate| candidate.id == *field)
            else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "value has no field",
                    *span,
                ));
                return ScalarType::Error;
            };
            field.ty.clone()
        }
        ScalarPlace::Index {
            base,
            index,
            span,
            index_span,
        } => {
            let base_type = projected_path_type_in_module(
                access, base,
                scope,
                module,
                modules,
                diagnostics,
                overloads,
                inference,
            );
            let index_type = expression_type_in_module_expected(
                index,
                Some(&ScalarType::U64),
                scope,
                &BTreeSet::new(),
                &BTreeMap::new(),
                module,
                modules,
                diagnostics,
                access.unsafe_context,
                overloads,
                inference,
            );
            expect_module_type(
                module,
                &ScalarType::U64,
                &index_type,
                *index_span,
                diagnostics,
            );
            match base_type {
                ScalarType::RuntimeArray { element, .. }
                    if !access.writable && !access.unsafe_context
                        && inference.nominate_private_runtime_shared_read(base, &index_type) =>
                {
                    *element
                }
                ScalarType::RuntimeArray { ref element, .. } if matches!(base.as_ref(), ScalarPlace::Dereference { .. })
                    && !inference.allows_private_runtime_write_candidate(base.as_ref())
                    && !inference.nominates_local_runtime_write(base, index, &index_type, element,
                        matches!(element.as_ref(), ScalarType::Struct(id) if modules.iter()
                            .find(|candidate| candidate.source == &id.source)
                            .and_then(|owner| owner.structs.iter().find(|row| row.id == *id))
                            .is_some_and(|row| row.copy_policy == CopyPolicy::Copy)), scope) => {
                    diagnostics.push(module_diagnostic(module, "B0003",
                        "checked runtime array write requires the extent of the dereferenced backing", *span));
                    ScalarType::Error
                }
                ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
                    *element
                }
                ScalarType::RawPointer(inner) if access.unsafe_context => *inner,
                ScalarType::RawPointer(_) => {
                    diagnostics.push(module_diagnostic(module, "B0012", "raw pointer indexing requires an unsafe block", *span));
                    ScalarType::Error
                }
                ScalarType::Error => ScalarType::Error,
                _ => {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0003",
                        "indexed place requires a fixed array",
                        *span,
                    ));
                    ScalarType::Error
                }
            }
        }
    };
    inference.record_place_type(place, &ty);
    ty
}

#[derive(Clone, Copy)]
enum PlaceTypeMode {
    Ordinary,
    RawAddress,
    IndexedRead { unsafe_context: bool },
}

impl PlaceTypeMode {
    fn projected(self) -> Self {
        // RawAddress historically authorizes only the outer dereference.
        match self {
            Self::RawAddress => Self::Ordinary,
            _ => self,
        }
    }

    fn unsafe_pointer_expression(self) -> bool {
        match self {
            Self::IndexedRead { unsafe_context } => unsafe_context,
            _ => true,
        }
    }
}

pub(super) fn place_type(
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = check_place_type(
        place,
        scope,
        program,
        diagnostics,
        overloads,
        inference,
        PlaceTypeMode::Ordinary,
    );
    inference.record_place_type(place, &ty);
    ty
}

fn check_place_type(
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
    mode: PlaceTypeMode,
) -> ScalarType {
    match place {
        ScalarPlace::Contextual { ty, .. } if !matches!(mode, PlaceTypeMode::RawAddress) => ty.clone(),
        ScalarPlace::Contextual { span, .. } => {
            diagnostics.push(diagnostic(program, "B0003", "contextual address is not supported", *span));
            ScalarType::Error
        }
        ScalarPlace::Name { name, span } => scope.get(name).cloned().unwrap_or_else(|| {
            diagnostics.push(diagnostic(program, "B0001", "unknown name", *span));
            ScalarType::Error
        }),
        ScalarPlace::Field {
            base, field, span, ..
        } => {
            let base_type = check_place_type(
                base, scope, program, diagnostics, overloads, inference, mode.projected(),
            );
            inference.record_place_type(base, &base_type);
            let id = match base_type {
                ScalarType::Struct(id) => id,
                ScalarType::RawPointer(inner) => match inner.as_ref() {
                    ScalarType::Struct(id) => id.clone(),
                    _ => {
                        diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                        return ScalarType::Error;
                    }
                },
                _ => {
                    diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                    return ScalarType::Error;
                }
            };
            let ScalarFieldReference::Resolved(field) = field else {
                diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                return ScalarType::Error;
            };
            let Some(resolved_field) = program
                .structs
                .get(id.index)
                .filter(|structure| field.structure == structure.id)
                .and_then(|structure| structure.fields.get(field.index))
                .filter(|resolved_field| resolved_field.id == *field)
            else {
                diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                return ScalarType::Error;
            };
            resolved_field.ty.clone()
        }
        ScalarPlace::Dereference { pointer, span, raw_explicit } => match expression_type(
            pointer,
            scope,
            &BTreeSet::new(),
            &BTreeMap::new(),
            program,
            diagnostics,
            mode.unsafe_pointer_expression(),
            overloads,
            inference,
        ) {
            ScalarType::RawPointer(_) if matches!(mode, PlaceTypeMode::IndexedRead { unsafe_context: false }) => {
                diagnostics.push(diagnostic(program, "B0012", "raw dereference requires an unsafe block", *span));
                ScalarType::Error
            }
            ScalarType::RawPointer(inner) => *inner,
            ScalarType::CheckedReference { inner, .. } if !*raw_explicit && !matches!(mode, PlaceTypeMode::Ordinary) => *inner,
            _ => {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "cannot dereference value",
                    *span,
                ));
                ScalarType::Error
            }
        },
        ScalarPlace::Index {
            base,
            index,
            span,
            index_span,
        } => {
            let base_type = check_place_type(
                base, scope, program, diagnostics, overloads, inference, mode.projected(),
            );
            inference.record_place_type(base, &base_type);
            let index_type = expression_type_expected(
                index,
                &ScalarType::U64,
                scope,
                &BTreeSet::new(),
                &BTreeMap::new(),
                program,
                diagnostics,
                false,
                overloads,
                inference,
            );
            expect_type(
                program,
                &ScalarType::U64,
                &index_type,
                *index_span,
                diagnostics,
            );
            match base_type {
                ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
                    *element
                }
                ScalarType::RawPointer(inner) if matches!(mode, PlaceTypeMode::RawAddress) => *inner,
                ScalarType::Error => ScalarType::Error,
                _ => {
                    diagnostics.push(diagnostic(
                        program,
                        "B0003",
                        "indexed place requires a fixed array",
                        *span,
                    ));
                    ScalarType::Error
                }
            }
        }
    }
}

pub(super) fn place_type_in_module(
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = check_place_type_in_module(
        place,
        scope,
        module,
        modules,
        diagnostics,
        overloads,
        inference,
        PlaceTypeMode::Ordinary,
    );
    inference.record_place_type(place, &ty);
    ty
}

pub(super) fn indexed_read_prefix_type_in_module(
    place: &ScalarPlace, scope: &BTreeMap<String, ScalarType>, module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>], unsafe_context: bool,
    overloads: &ScalarTypingView<'_>, inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    check_place_type_in_module(place, scope, module, modules, &mut Vec::new(), overloads, inference,
        PlaceTypeMode::IndexedRead { unsafe_context })
}

fn check_place_type_in_module(
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
    mode: PlaceTypeMode,
) -> ScalarType {
    if let Some(ty) = check_namespace_place_in_module(
        place, module, modules, diagnostics, inference, ProjectedAccess::read(false),
    ) {
        return ty;
    }
    match place {
        ScalarPlace::Contextual { ty, .. } if !matches!(mode, PlaceTypeMode::RawAddress) => ty.clone(),
        ScalarPlace::Contextual { span, .. } => {
            diagnostics.push(module_diagnostic(module, "B0003", "contextual address is not supported", *span));
            ScalarType::Error
        }
        ScalarPlace::Name { name, span } => scope.get(name).cloned().unwrap_or_else(|| {
            diagnostics.push(module_diagnostic(module, "B0001", "unknown name", *span));
            ScalarType::Error
        }),
        ScalarPlace::Dereference { pointer, span, raw_explicit } => match expression_type_in_module(
            pointer,
            scope,
            &BTreeSet::new(),
            &BTreeMap::new(),
            module,
            modules,
            diagnostics,
            mode.unsafe_pointer_expression(),
            overloads,
            inference,
        ) {
            ScalarType::RawPointer(_) if matches!(mode, PlaceTypeMode::IndexedRead { unsafe_context: false }) => {
                diagnostics.push(module_diagnostic(module, "B0012", "raw dereference requires an unsafe block", *span));
                ScalarType::Error
            }
            ScalarType::RawPointer(inner) => *inner,
            ScalarType::CheckedReference { inner, .. } if !*raw_explicit && !matches!(mode, PlaceTypeMode::Ordinary) => *inner,
            _ => {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "cannot dereference value",
                    *span,
                ));
                ScalarType::Error
            }
        },
        ScalarPlace::Field {
            base, field, span, ..
        } => {
            let base_type = check_place_type_in_module(
                base,
                scope,
                module,
                modules,
                diagnostics,
                overloads,
                inference,
                mode.projected(),
            );
            inference.record_place_type(base, &base_type);
            let id = match base_type {
                ScalarType::Struct(id) => id,
                ScalarType::RawPointer(inner) => match inner.as_ref() {
                    ScalarType::Struct(id) => id.clone(),
                    _ => {
                        diagnostics.push(module_diagnostic(
                            module,
                            "B0003",
                            "value has no field",
                            *span,
                        ));
                        return ScalarType::Error;
                    }
                },
                _ => {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0003",
                        "value has no field",
                        *span,
                    ));
                    return ScalarType::Error;
                }
            };
            let ScalarFieldReference::Resolved(field) = field else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "value has no field",
                    *span,
                ));
                return ScalarType::Error;
            };
            if field.structure != id {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "value has no field",
                    *span,
                ));
                return ScalarType::Error;
            }
            let resolved = modules
                .iter()
                .flat_map(|module| module.structs.iter())
                .find(|structure| field.structure == structure.id)
                .and_then(|structure| structure.fields.get(field.index))
                .filter(|resolved_field| resolved_field.id == *field)
                .map(|field| field.ty.clone());
            match resolved {
                Some(ty) => ty,
                None => {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0003",
                        "value has no field",
                        *span,
                    ));
                    ScalarType::Error
                }
            }
        }
        ScalarPlace::Index {
            base,
            index,
            span,
            index_span,
        } => {
            let base_type = check_place_type_in_module(
                base,
                scope,
                module,
                modules,
                diagnostics,
                overloads,
                inference,
                mode.projected(),
            );
            inference.record_place_type(base, &base_type);
            let index_type = expression_type_in_module_expected(
                index,
                Some(&ScalarType::U64),
                scope,
                &BTreeSet::new(),
                &BTreeMap::new(),
                module,
                modules,
                diagnostics,
                false,
                overloads,
                inference,
            );
            expect_module_type(
                module,
                &ScalarType::U64,
                &index_type,
                *index_span,
                diagnostics,
            );
            match base_type {
                ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
                    *element
                }
                ScalarType::RawPointer(inner) if matches!(mode, PlaceTypeMode::RawAddress) => *inner,
                ScalarType::Error => ScalarType::Error,
                _ => {
                    diagnostics.push(module_diagnostic(
                        module,
                        "B0003",
                        "indexed place requires a fixed array",
                        *span,
                    ));
                    ScalarType::Error
                }
            }
        }
    }
}

fn checked_dereference_target_type(
    pointer: &ScalarExpression,
    span: ByteSpan,
    raw_explicit: bool,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    match expression_type(
        pointer,
        scope,
        &BTreeSet::new(),
        &BTreeMap::new(),
        program,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    ) {
        ScalarType::CheckedReference { inner, .. } if !raw_explicit => match inner.as_ref() {
            ScalarType::Unit => {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "cannot read unit through checked reference",
                    span,
                ));
                ScalarType::Error
            }
            _ => *inner,
        },
        ScalarType::RawPointer(inner) if raw_explicit && unsafe_context => *inner,
        ScalarType::RawPointer(_) if raw_explicit => {
            diagnostics.push(diagnostic(
                program, "B0012", "raw pointer dereference requires an unsafe block", span,
            ));
            ScalarType::Error
        }
        ScalarType::Error => ScalarType::Error,
        ScalarType::RawPointer(_) => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                "checked dereference requires a checked reference",
                span,
            ));
            ScalarType::Error
        }
        _ => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                "cannot dereference value",
                span,
            ));
            ScalarType::Error
        }
    }
}

fn checked_dereference_type(
    place: &ScalarPlace,
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = match place {
        ScalarPlace::Contextual { .. } => ScalarType::Error,
        ScalarPlace::Dereference { pointer, span, raw_explicit } => checked_dereference_target_type(
            pointer,
            *span,
            *raw_explicit,
            scope,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
        ScalarPlace::Field {
            base,
            field,
            span: field_span,
        } => {
            let ScalarPlace::Dereference { pointer, span, raw_explicit } = base.as_ref() else {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "checked dereference requires a direct struct field",
                    span,
                ));
                return ScalarType::Error;
            };
            let base_type = checked_dereference_target_type(
                pointer,
                *span,
                *raw_explicit,
                scope,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            inference.record_place_type(base, &base_type);
            let ScalarFieldReference::Resolved(field) = field else {
                let ScalarFieldReference::Unresolved { span, .. } = field else {
                    unreachable!("field reference")
                };
                diagnostics.push(diagnostic(program, "B0003", "value has no field", *span));
                return ScalarType::Error;
            };
            let ScalarType::Struct(structure) = base_type else {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "value has no field",
                    *field_span,
                ));
                return ScalarType::Error;
            };
            let candidate = program
                .structs
                .iter()
                .find(|candidate| candidate.id == structure)
                .and_then(|candidate| candidate.fields.get(field.index))
                .filter(|candidate| candidate.id == *field)
                .cloned();
            let Some(candidate) = candidate else {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "value has no field",
                    *field_span,
                ));
                return ScalarType::Error;
            };
            if candidate.ty == ScalarType::Unit {
                let field_name_span =
                    ByteSpan::new(field_span.end - candidate.name.len() as u32, field_span.end);
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "cannot read unit through checked reference",
                    field_name_span,
                ));
                ScalarType::Error
            } else {
                candidate.ty
            }
        }
        ScalarPlace::Name { .. } => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                "checked dereference requires a dereference place",
                span,
            ));
            ScalarType::Error
        }
        ScalarPlace::Index { .. } => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                "checked dereference requires a dereference place",
                span,
            ));
            ScalarType::Error
        }
    };
    inference.record_place_type(place, &ty);
    ty
}

fn checked_dereference_type_in_module(
    place: &ScalarPlace,
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    module: &ScalarModuleTyping<'_>,
    modules: &[ScalarModuleTyping<'_>],
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let (dereference, pointer, dereference_span, raw_explicit, field) = match place {
        ScalarPlace::Contextual { .. } => return ScalarType::Error,
        ScalarPlace::Dereference { pointer, span, raw_explicit } => (place, pointer, *span, *raw_explicit, None),
        ScalarPlace::Field {
            base,
            field,
            span: field_span,
        } => {
            let ScalarPlace::Dereference {
                pointer,
                span: dereference_span,
                raw_explicit,
            } = base.as_ref()
            else {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "checked dereference requires a direct struct field",
                    *field_span,
                ));
                return ScalarType::Error;
            };
            (
                base.as_ref(),
                pointer,
                *dereference_span,
                *raw_explicit,
                Some((field, *field_span)),
            )
        }
        ScalarPlace::Name { .. } => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "checked dereference requires a dereference place",
                span,
            ));
            return ScalarType::Error;
        }
        ScalarPlace::Index { .. } => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "checked dereference requires a dereference place",
                span,
            ));
            return ScalarType::Error;
        }
    };
    let inner = match expression_type_in_module(
        pointer,
        scope,
        &BTreeSet::new(),
        &BTreeMap::new(),
        module,
        modules,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    ) {
        ScalarType::CheckedReference { inner, .. } if !raw_explicit => match inner.as_ref() {
            ScalarType::Unit => {
                diagnostics.push(module_diagnostic(
                    module,
                    "B0003",
                    "cannot read unit through checked reference",
                    dereference_span,
                ));
                return ScalarType::Error;
            }
            _ => *inner,
        },
        ScalarType::RawPointer(inner) if raw_explicit && unsafe_context => *inner,
        ScalarType::RawPointer(_) if raw_explicit => {
            diagnostics.push(module_diagnostic(
                module, "B0012", "raw pointer dereference requires an unsafe block", dereference_span,
            ));
            ScalarType::Error
        }
        ScalarType::Error => ScalarType::Error,
        ScalarType::RawPointer(_) => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "checked dereference requires a checked reference",
                dereference_span,
            ));
            return ScalarType::Error;
        }
        _ => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "cannot dereference value",
                dereference_span,
            ));
            return ScalarType::Error;
        }
    };
    inference.record_place_type(dereference, &inner);
    let (field, field_span) = match field {
        None => return inner,
        Some((ScalarFieldReference::Resolved(field), field_span)) => (field, field_span),
        Some((ScalarFieldReference::Unresolved { span, .. }, _)) => {
            diagnostics.push(module_diagnostic(
                module,
                "B0003",
                "value has no field",
                *span,
            ));
            return ScalarType::Error;
        }
    };
    let ScalarType::Struct(structure) = inner else {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "value has no field",
            field_span,
        ));
        return ScalarType::Error;
    };
    let candidate = modules
        .iter()
        .flat_map(|candidate| candidate.structs.iter())
        .find(|candidate| candidate.id == structure)
        .and_then(|candidate| candidate.fields.get(field.index))
        .filter(|candidate| candidate.id == *field)
        .cloned();
    let Some(candidate) = candidate else {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "value has no field",
            field_span,
        ));
        return ScalarType::Error;
    };
    if candidate.ty == ScalarType::Unit {
        let field_name_span =
            ByteSpan::new(field_span.end - candidate.name.len() as u32, field_span.end);
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "cannot read unit through checked reference",
            field_name_span,
        ));
        ScalarType::Error
    } else {
        inference.record_place_type(place, &candidate.ty);
        candidate.ty
    }
}

pub(super) fn expect_module_type(
    module: &ScalarModuleTyping<'_>,
    expected: &ScalarType,
    actual: &ScalarType,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if !is_error_type(expected) && !is_error_type(actual) && !scalar_type_equal(expected, actual) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "expression type does not match expected type",
            span,
        ));
    }
}

pub(super) fn is_integer_type(ty: &ScalarType) -> bool {
    matches!(
        ty,
        ScalarType::I8
            | ScalarType::I16
            | ScalarType::I32
            | ScalarType::I64
            | ScalarType::I128
            | ScalarType::U8
            | ScalarType::U16
            | ScalarType::U32
            | ScalarType::U64
            | ScalarType::U128
    )
}

fn is_float_type(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::F32 | ScalarType::F64)
}

pub(super) fn integer_width(ty: &ScalarType) -> Option<u32> {
    match ty {
        ScalarType::I8 | ScalarType::U8 => Some(8),
        ScalarType::I16 | ScalarType::U16 => Some(16),
        ScalarType::I32 | ScalarType::U32 => Some(32),
        ScalarType::I64 | ScalarType::U64 => Some(64),
        ScalarType::I128 | ScalarType::U128 => Some(128),
        _ => None,
    }
}

fn expect_module_integer(
    module: &ScalarModuleTyping<'_>,
    actual: &ScalarType,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if !is_error_type(actual) && !is_integer_type(actual) {
        diagnostics.push(module_diagnostic(
            module,
            "B0003",
            "integer operation requires integer operands",
            span,
        ));
    }
}

pub(super) fn module_diagnostic(
    module: &ScalarModuleTyping<'_>,
    code: &str,
    message: &str,
    span: ByteSpan,
) -> super::Diagnostic {
    source_diagnostic(&module.source, code, message, span)
}

fn is_guarded_struct_field_type(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::Bool | ScalarType::Char) || is_integer_type(ty) || is_float_type(ty)
}

fn guarded_numeric_rhs(ty: &ScalarType, expression: &ScalarExpression) -> bool {
    if !matches!(ty, ScalarType::U64 | ScalarType::I32 | ScalarType::Bool)
        || !super::fallible_composite_expression(expression)
    { return false; }
    let mut stack = vec![(expression, ty)];
    let mut calls = false;
    while let Some((node, ty)) = stack.pop() {
        match node {
            ScalarExpression::Name { .. } => {}
            ScalarExpression::Integer { .. } if *ty != ScalarType::Bool => {}
            ScalarExpression::Boolean { .. } if *ty == ScalarType::Bool => {}
            ScalarExpression::Call { type_arguments, .. } if type_arguments.is_empty() => calls = true,
            ScalarExpression::Unary { operator, operand, .. }
                if super::fallible_total_unary_bound(ty, operator).is_some() => stack.push((operand, ty)),
            ScalarExpression::Binary { operator, left, right, .. }
                if (*ty == ScalarType::Bool && matches!(operator, BinaryOperator::And | BinaryOperator::Or))
                    || (*ty != ScalarType::Bool && matches!(operator, BinaryOperator::BitAnd | BinaryOperator::BitOr | BinaryOperator::BitXor))
                    || *ty == ScalarType::U64 && *operator == BinaryOperator::Add =>
            {
                stack.push((right, ty));
                stack.push((left, ty));
            }
            ScalarExpression::If { condition, then_branch, else_branch, .. } => {
                for arm in [else_branch, then_branch] {
                    let [ScalarBlockItem::Expression(value)] = arm.items.as_slice() else { return false; };
                    if arm.unsafe_context { return false; }
                    stack.push((value, ty));
                }
                stack.push((condition, &ScalarType::Bool));
            }
            _ => return false,
        }
    }
    calls
}

pub(super) fn guarded_runtime_predicate(expression: &ScalarExpression) -> bool {
    let atom = |value: &ScalarExpression| matches!(value,
        ScalarExpression::Name { .. } | ScalarExpression::Integer { .. });
    match expression {
        ScalarExpression::Name { .. } | ScalarExpression::Boolean { .. } => true,
        ScalarExpression::Binary { operator: BinaryOperator::Equal | BinaryOperator::NotEqual,
            left, right, .. } => atom(left) && atom(right),
        _ => false,
    }
}

pub(super) fn guarded_runtime_rhs(expression: &ScalarExpression) -> bool {
    let mut nodes = vec![expression];
    while let Some(node) = nodes.pop() {
        match node {
            ScalarExpression::Call { arguments, type_arguments, .. }
                if type_arguments.is_empty()
                    && matches!(arguments.as_slice(), [ScalarExpression::Name { .. } | ScalarExpression::Integer { .. }]) => {},
            ScalarExpression::If { condition, then_branch, else_branch, .. }
                if guarded_runtime_predicate(condition) =>
            {
                for arm in [else_branch, then_branch] {
                    let [ScalarBlockItem::Expression(value)] = arm.items.as_slice() else { return false; };
                    if arm.unsafe_context { return false; }
                    nodes.push(value);
                }
            }
            _ => return false,
        }
    }
    true
}

pub(super) fn guarded_fixed_payload<'a>(
    root: &ScalarType,
    structure: &impl Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
) -> bool {
    // Passive inline layouts carry no allocator, reference or raw-pointer
    // custody. Moving such a value into a guarded destination moves its bytes
    // with the usual place invalidation, whether allocation succeeds or fails.
    let mut pending = vec![root.clone()];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(ty) = pending.pop() {
        match ty {
            ScalarType::Struct(id) => {
                if seen.insert(id.clone()) {
                    let Some(row) = structure(&id) else { return false; };
                    if row.fields.is_empty() { return false; }
                    pending.extend(row.fields.iter().map(|field| field.ty.clone()));
                }
            }
            ScalarType::Array { element, length, .. } if length != 0 => pending.push(*element),
            ty if is_guarded_struct_field_type(&ty) => {}
            _ => return false,
        }
    }
    true
}

fn guarded_inline_struct_literal<'a>(
    id: &ScalarStructId,
    fields: &[ScalarStructLiteralField],
    structure: &impl Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
    scope: &BTreeMap<String, ScalarType>,
) -> bool {
    let mut pending = vec![(id, fields)];
    while let Some((id, fields)) = pending.pop() {
        let Some(row) = structure(id) else { return false; };
        // Nested literals construct fresh inline storage; they do not copy an existing owner.
        if fields.is_empty() || row.fields.is_empty() { return false; }
        let member_types = row.fields.iter().map(|field| (field.name.as_str(), &field.ty))
            .collect::<BTreeMap<_, _>>();
        for field in fields {
            let Some(ty) = member_types.get(field.name.as_str()).copied() else { return false; };
            match (ty, &field.value) {
                (ScalarType::Struct(inner), ScalarExpression::StructLiteral { fields, .. }) =>
                    pending.push((inner, fields)),
                (ScalarType::Array { element, length, .. }, ScalarExpression::ArrayLiteral { elements, .. })
                    if is_guarded_struct_field_type(element)
                        && *length != 0 && *length == elements.len() as u64 =>
                {
                    if !elements.iter().all(|value| guarded_inline_leaf(element, value, scope)) { return false; }
                }
                (ScalarType::Struct(_) | ScalarType::Array { .. }, ScalarExpression::Name { name, .. })
                    if scope.get(name) == Some(ty) && guarded_fixed_payload(ty, structure) => {}
                (_, value) if guarded_inline_leaf(ty, value, scope) => {}
                _ => return false,
            }
        }
    }
    true
}

fn guarded_inline_leaf(ty: &ScalarType, value: &ScalarExpression, scope: &BTreeMap<String, ScalarType>) -> bool {
    if !is_guarded_struct_field_type(ty) { return false; }
    match value {
        ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. } |
        ScalarExpression::Char { .. } | ScalarExpression::Float { .. } => true,
        ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. } =>
            matches!(operand.as_ref(), ScalarExpression::Float { .. }),
        ScalarExpression::Name { name, .. } => scope.get(name) == Some(ty),
        expression => matches!(ty, ScalarType::U64 | ScalarType::I32 | ScalarType::Bool)
            && (matches!(expression, ScalarExpression::Call { type_arguments, .. } if type_arguments.is_empty())
                || guarded_numeric_rhs(ty, expression)),
    }
}

// Evaluate these with normal scalar semantics. The guarded assignment only
// suppresses allocator failure, never ordinary arithmetic behavior.
fn guarded_plain_scalar_rhs(expression: &ScalarExpression, scope: &BTreeMap<String, ScalarType>) -> bool {
    guarded_scalar_terms(expression, |name| scope.get(name).is_some_and(is_guarded_struct_field_type))
}

pub(super) fn guarded_scalar_without_calls(expression: &ScalarExpression) -> bool {
    guarded_scalar_terms(expression, |_| true)
}

fn guarded_scalar_terms(expression: &ScalarExpression, lexical: impl Fn(&str) -> bool) -> bool {
    let mut pending = vec![expression];
    while let Some(value) = pending.pop() {
        match value {
            ScalarExpression::Name { name, .. } if lexical(name) => {}
            ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. }
            | ScalarExpression::Char { .. } | ScalarExpression::Float { .. } => {}
            ScalarExpression::Unary { operand, .. } => pending.push(operand),
            ScalarExpression::Binary { left, right, .. } => pending.extend([left.as_ref(), right.as_ref()]),
            _ => return false,
        }
    }
    true
}

// Guarded array initialization accepts portable inline values with ordinary
// move/copy behavior; resource-bearing or reference-bearing slots need their
// own custody protocol rather than an untyped aggregate store.
fn guarded_fixed_initializer<'a>(
    root: &ScalarType,
    expression: &ScalarExpression,
    structure: &impl Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
    scope: &BTreeMap<String, ScalarType>,
) -> bool {
    if !guarded_fixed_payload(root, structure) { return false; }
    let mut pending = vec![(root.clone(), expression)];
    while let Some((ty, value)) = pending.pop() {
        match (&ty, value) {
            (ScalarType::Struct(_) | ScalarType::Array { .. }, ScalarExpression::Name { name, .. })
                if scope.get(name) == Some(&ty) => {}
            (ScalarType::Struct(id), ScalarExpression::StructLiteral { fields, .. }) => {
                let Some(row) = structure(id) else { return false; };
                if fields.is_empty() { return false; }
                for field in fields {
                    let Some(member) = row.fields.iter().find(|member| member.name == field.name)
                    else { return false; };
                    pending.push((member.ty.clone(), &field.value));
                }
            }
            (ScalarType::Array { element, length, .. }, ScalarExpression::ArrayLiteral { elements, .. })
                if *length != 0 && *length == elements.len() as u64 =>
            {
                for value in elements { pending.push((element.as_ref().clone(), value)); }
            }
            (ty, value) if guarded_inline_leaf(ty, value, scope)
                || (is_guarded_struct_field_type(ty) && guarded_plain_scalar_rhs(value, scope)) => {}
            _ => return false,
        }
    }
    true
}

fn pending_fallible_operator<'a>(
    binding: &ScalarBinding,
    structure: &impl Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
    scope: &BTreeMap<String, ScalarType>,
) -> Option<ByteSpan> {
    // The Dev2 typed allocator route validates its receiver and initializer
    // in binding_primary_type. Dev4's guarded-value specialization is not
    // an additional source-language restriction on declared allocators.
    if binding.fallible_allocation_span.is_some() { return None; }
    let operator = binding.fallible_assignment?;
    let [receiver] = binding.receivers.as_slice() else { return Some(operator) };
    let array_element = |element: &ScalarType, value: &ScalarExpression| match value {
        ScalarExpression::Integer { .. } => true,
        ScalarExpression::Name { name, .. } => scope.get(name) == Some(element),
        ScalarExpression::Call { type_arguments, .. } => type_arguments.is_empty(),
        _ => guarded_numeric_rhs(element, value),
    };
    if let Some((element, values, _)) = super::guarded_runtime_literal(binding) {
        return (!values.iter().all(|value| array_element(element, value))).then_some(operator);
    }
    match (&receiver.ty, &binding.value) {
        (ty, ScalarExpression::Integer { .. } | ScalarExpression::Name { .. })
            if is_integer_type(ty) => None,
        (ty, expression) if is_guarded_struct_field_type(ty)
            && guarded_plain_scalar_rhs(expression, scope) => None,
        (ty @ (ScalarType::Struct(_) | ScalarType::Array { .. }), name @ ScalarExpression::Name { .. })
            if guarded_fixed_initializer(ty, name, structure, scope) => None,
        (ty, ScalarExpression::Call { type_arguments, .. })
            if (is_integer_type(ty) || *ty == ScalarType::Bool) && type_arguments.is_empty() => None,
        (ty, expression) if guarded_numeric_rhs(ty, expression) => None,
        (ScalarType::RuntimeArray { element, .. }, expression)
            if super::reference::aggregate::ordinary_value(element) && guarded_runtime_rhs(expression) => None,
        (ty @ ScalarType::Array { .. }, literal @ ScalarExpression::ArrayLiteral { .. })
            if guarded_fixed_initializer(ty, literal, structure, scope) => None,
        (ScalarType::Struct(id), ScalarExpression::StructLiteral { fields, .. }) => {
            if super::has_inline_aggregate_field(fields) {
                return (!guarded_inline_struct_literal(id, fields, structure, scope)).then_some(operator);
            }
            let Some(row) = structure(id) else { return Some(operator); };
            if row.fields.iter().any(|field| matches!(&field.ty, ScalarType::Struct(_) | ScalarType::Array { .. })) {
                return (!guarded_inline_struct_literal(id, fields, structure, scope)).then_some(operator);
            }
            let structure = row;
            if fields.is_empty() || structure.fields.is_empty()
                || !structure.fields.iter().all(|field| is_guarded_struct_field_type(&field.ty))
            { return Some(operator); }
            let member_types = structure.fields.iter().map(|member| (member.name.as_str(), &member.ty))
                .collect::<BTreeMap<_, _>>();
            if fields.iter().all(|field| match &field.value {
                ScalarExpression::Integer { .. }
                | ScalarExpression::Boolean { .. }
                | ScalarExpression::Char { .. }
                | ScalarExpression::Float { .. } => true,
                ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. } =>
                    matches!(operand.as_ref(), ScalarExpression::Float { .. }),
                ScalarExpression::Name { name, .. } => scope.get(name).is_some_and(is_guarded_struct_field_type),
                expression => member_types.get(field.name.as_str()).is_some_and(|ty|
                    matches!(ty, ScalarType::U64 | ScalarType::I32 | ScalarType::Bool)
                    && (matches!(expression, ScalarExpression::Call { type_arguments, .. } if type_arguments.is_empty())
                        || guarded_numeric_rhs(ty, expression))),
            }) { None } else { Some(operator) }
        }
        _ => Some(operator),
    }
}

fn fallible_assignment_diagnostic(source: &SourceIdentity, span: ByteSpan) -> super::Diagnostic {
    source_diagnostic(
        source,
        "B0003",
        "fallible allocation requires a local integer initialized by a literal or a same-type integer binding, or a local struct of integer, bool, char, or float fields initialized by literals or same-type lexical bindings",
        span,
    )
}

fn source_diagnostic(
    source: &SourceIdentity,
    code: &str,
    message: &str,
    span: ByteSpan,
) -> super::Diagnostic {
    super::Diagnostic {
        code: code.to_owned(),
        severity: super::DiagnosticSeverity::Error,
        message: message.to_owned(),
        labels: vec![super::DiagnosticLabel {
            kind: super::DiagnosticLabelKind::Primary,
            span: SourceSpan::new(source.clone(), span),
            message: message.to_owned(),
        }],
        notes: Vec::new(),
    }
}

fn fold_name(name: &str) -> String {
    name.bytes()
        .map(|byte| byte.to_ascii_lowercase() as char)
        .collect()
}

fn element_contains_callable<'a>(
    element: &ScalarType,
    structs: impl Iterator<Item = &'a ScalarStruct> + Clone,
    enums: impl Iterator<Item = &'a ScalarEnum> + Clone,
) -> bool {
    let mut visited_structs = BTreeSet::new();
    let mut visited_enums = BTreeSet::new();
    let mut pending = vec![element];
    while let Some(ty) = pending.pop() {
        match ty {
            ScalarType::Callable { .. } => return true,
            ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
                pending.push(element);
            }
            ScalarType::Struct(id) if visited_structs.insert(id.clone()) => {
                if let Some(decl) = structs.clone().find(|decl| decl.id == *id) {
                    pending.extend(decl.fields.iter().map(|field| &field.ty));
                }
            }
            ScalarType::Enum(id) if visited_enums.insert(id.clone()) => {
                if let Some(decl) = enums.clone().find(|decl| decl.id == *id) {
                    pending.extend(decl.variants.iter().flat_map(|variant| variant.payload.iter()));
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn declare_module_name(
    module: &ScalarModuleTyping<'_>,
    name: &str,
    span: ByteSpan,
    names: &mut BTreeSet<String>,
    folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
    diagnostics: &mut Vec<super::Diagnostic>,
) -> bool {
    if !names.insert(name.to_owned()) {
        diagnostics.push(module_diagnostic(
            module,
            "B0002",
            "duplicate declaration",
            span,
        ));
        return false;
    }
    let folded = fold_name(name);
    if let Some((first_name, first_span)) = folded_names.get(&folded) {
        if first_name != name {
            names.remove(name);
            diagnostics.push(module_collision_diagnostic(module, span, *first_span));
            return false;
        }
    } else {
        folded_names.insert(folded, (name.to_owned(), span));
    }
    true
}

pub(super) fn validate_identifier_style(
    source: &SourceIdentity,
    name: &str,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if name == "_" {
        diagnostics.push(source_diagnostic(
            source, "B0003", "underscore is reserved outside ignored formal parameters", span,
        ));
        return;
    }
    if !is_declared_identifier_style(name) {
        diagnostics.push(source_diagnostic(
            source,
            "B0003",
            "identifier must use snake_case, PascalCase, or SCREAMING_SNAKE_CASE",
            span,
        ));
    }
}

fn validate_program_identifier_style(
    program: &ScalarProgramTyping<'_>,
    name: &str,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if name == "_" {
        diagnostics.push(diagnostic(
            program, "B0003", "underscore is reserved outside ignored formal parameters", span,
        ));
        return;
    }
    if !is_declared_identifier_style(name) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            "identifier must use snake_case, PascalCase, or SCREAMING_SNAKE_CASE",
            span,
        ));
    }
}

fn is_declared_identifier_style(name: &str) -> bool {
    let bytes = name.as_bytes();
    let snake_case = bytes
        .iter()
        .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || *byte == b'_');
    let pascal_case =
        bytes[0].is_ascii_uppercase() && bytes[1..].iter().all(|byte| byte.is_ascii_alphanumeric());
    let screaming_snake_case = bytes.iter().any(|byte| byte.is_ascii_uppercase())
        && bytes
            .iter()
            .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || *byte == b'_');
    snake_case || pascal_case || screaming_snake_case
}

fn module_collision_diagnostic(
    module: &ScalarModuleTyping<'_>,
    span: ByteSpan,
    first_span: ByteSpan,
) -> super::Diagnostic {
    let mut diagnostic = module_diagnostic(
        module,
        "B0008",
        "declaration collides with an existing name under ASCII case folding",
        span,
    );
    diagnostic.labels.push(super::DiagnosticLabel {
        kind: super::DiagnosticLabelKind::Secondary,
        span: SourceSpan::new((*module.source).clone(), first_span),
        message: "first conflicting declaration".to_owned(),
    });
    diagnostic
}

fn unknown_member_diagnostic(
    importer: &ScalarModuleTyping<'_>,
    member_span: ByteSpan,
    target: &SourceIdentity,
) -> super::Diagnostic {
    super::Diagnostic {
        code: "M0002".to_owned(),
        severity: super::DiagnosticSeverity::Error,
        message: "unknown module member".to_owned(),
        labels: vec![
            super::DiagnosticLabel {
                kind: super::DiagnosticLabelKind::Primary,
                span: SourceSpan::new((*importer.source).clone(), member_span),
                message: "unknown module member".to_owned(),
            },
            super::DiagnosticLabel {
                kind: super::DiagnosticLabelKind::Secondary,
                span: SourceSpan::new(target.clone(), ByteSpan::new(0, 0)),
                message: "module resolved here".to_owned(),
            },
        ],
        notes: Vec::new(),
    }
}

pub(super) fn is_module_private_name(name: &str) -> bool {
    name.starts_with('_')
}

fn validate_unit_if_positions(program: &ScalarProgram, diagnostics: &mut Vec<super::Diagnostic>) {
    validate_unit_if_positions_in_items(&program.items, &program.source, diagnostics);
}

pub(super) fn validate_unit_if_positions_in_module(
    items: &[ScalarItem],
    source: &SourceIdentity,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    validate_unit_if_positions_in_items(items, source, diagnostics);
}

fn validate_unit_if_positions_in_items(
    items: &[ScalarItem],
    source: &SourceIdentity,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    for item in items {
        match item {
            ScalarItem::Binding(binding) => {
                validate_unit_if_position(&binding.value, false, source, diagnostics)
            }
            ScalarItem::Function(function) => {
                validate_unit_if_positions_in_block(&function.body, source, diagnostics)
            }
            ScalarItem::Executable(item) => {
                validate_unit_if_positions_in_item(item, true, source, diagnostics)
            }
            ScalarItem::Namespace(_) | ScalarItem::Extern(_) => {}
        }
    }
}

fn validate_unit_if_positions_in_block(
    block: &ScalarBlock,
    source: &SourceIdentity,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    for (index, item) in block.items.iter().enumerate() {
        let statement = index + 1 != block.items.len() || block.terminated_items[index];
        validate_unit_if_positions_in_item(item, statement, source, diagnostics);
    }
}

fn validate_unit_if_positions_in_item(
    item: &ScalarBlockItem,
    statement: bool,
    source: &SourceIdentity,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    match item {
        ScalarBlockItem::LocalFunction(function) => {
            validate_unit_if_positions_in_block(&function.body, source, diagnostics);
        }
        ScalarBlockItem::LocalBinding(binding) => {
            validate_unit_if_position(&binding.value, false, source, diagnostics)
        }
        ScalarBlockItem::Expression(expression) => {
            validate_unit_if_position(expression, statement, source, diagnostics)
        }
        ScalarBlockItem::Assignment(assignment) => {
            for value in &assignment.values {
                validate_unit_if_position(value, false, source, diagnostics);
            }
        }
    }
}

fn validate_unit_if_position(
    expression: &ScalarExpression,
    statement: bool,
    source: &SourceIdentity,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    match expression {
        ScalarExpression::RuntimeMatch(_) | ScalarExpression::Contextual { .. } => {},
        ScalarExpression::AnonymousCallable { .. } => {}
        ScalarExpression::CallableLiteral(literal) => {
            validate_unit_if_positions_in_block(&literal.body, source, diagnostics);
        }
        ScalarExpression::Match { scrutinee, arms, .. } => {
            validate_unit_if_position(scrutinee, false, source, diagnostics);
            for arm in arms { validate_unit_if_positions_in_block(&arm.body, source, diagnostics); }
        }
        ScalarExpression::EnumConstructor { arguments, .. } => {
            for argument in arguments { validate_unit_if_position(argument, false, source, diagnostics); }
        }
        ScalarExpression::Assignment(assignment) => {
            for (_, value) in assignment.rhs().evaluations() {
                validate_unit_if_position(value, false, source, diagnostics);
            }
        }
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            span,
        } => {
            if !statement {
                diagnostics.push(super::Diagnostic {
                    code: "B0003".to_owned(),
                    severity: super::DiagnosticSeverity::Error,
                    message: "if without else is only valid as a unit statement".to_owned(),
                    labels: vec![super::DiagnosticLabel {
                        kind: super::DiagnosticLabelKind::Primary,
                        span: SourceSpan::new(source.clone(), *span),
                        message: "if without else is only valid as a unit statement".to_owned(),
                    }],
                    notes: Vec::new(),
                });
            }
            validate_unit_if_position(condition, false, source, diagnostics);
            validate_unit_if_positions_in_block(then_branch, source, diagnostics);
        }
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            validate_unit_if_position(condition, false, source, diagnostics);
            validate_unit_if_positions_in_block(then_branch, source, diagnostics);
            validate_unit_if_positions_in_block(else_branch, source, diagnostics);
        }
        ScalarExpression::Binary { left, right, .. } => {
            validate_unit_if_position(left, false, source, diagnostics);
            validate_unit_if_position(right, false, source, diagnostics);
        }
        ScalarExpression::Unary { operand, .. } => {
            validate_unit_if_position(operand, false, source, diagnostics);
        }
        ScalarExpression::IndexedInvoke { selected, arguments, .. } => {
            validate_unit_if_position(selected, false, source, diagnostics);
            for argument in arguments { validate_unit_if_position(argument, false, source, diagnostics); }
        }
        ScalarExpression::ValueField { receiver, indices, .. } => {
            validate_unit_if_position(receiver, false, source, diagnostics);
            for index in indices {
                validate_unit_if_position(index, false, source, diagnostics);
            }
        }
        ScalarExpression::Call { arguments, .. } => {
            for argument in arguments {
                validate_unit_if_position(argument, false, source, diagnostics);
            }
        }
        ScalarExpression::RawAddress { place, .. }
        | ScalarExpression::CheckedAddress { place, .. }
        | ScalarExpression::Dereference { place, .. } => {
            validate_unit_if_position_in_place(place, source, diagnostics)
        }
        ScalarExpression::IndexedRead { place, .. } => {
            validate_unit_if_position_in_place(place, source, diagnostics)
        }
        ScalarExpression::StructLiteral { fields, .. } => {
            for field in fields {
                validate_unit_if_position(&field.value, false, source, diagnostics);
            }
        }
        ScalarExpression::GeneratedArray { factory, count, .. } => {
            validate_unit_if_position(factory, false, source, diagnostics);
            validate_unit_if_position(count, false, source, diagnostics);
        }
        ScalarExpression::IndexedCall { place, arguments, .. } => {
            validate_unit_if_position_in_place(place, source, diagnostics);
            for argument in arguments {
                validate_unit_if_position(argument, false, source, diagnostics);
            }
        }
        ScalarExpression::ArrayLiteral { elements, .. } => {
            for element in elements {
                validate_unit_if_position(element, false, source, diagnostics);
            }
        }
        ScalarExpression::Block(block) => {
            validate_unit_if_positions_in_block(block, source, diagnostics)
        }
        ScalarExpression::Name { .. }
        | ScalarExpression::Member { .. }
        | ScalarExpression::Integer { .. }
        | ScalarExpression::InvalidInteger { .. }
        | ScalarExpression::Float { .. }
        | ScalarExpression::InvalidFloat { .. }
        | ScalarExpression::Boolean { .. }
        | ScalarExpression::Char { .. }
        | ScalarExpression::Utf8 { .. } => {}
    }
}

fn validate_unit_if_position_in_place(
    place: &ScalarPlace,
    source: &SourceIdentity,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    match place {
        ScalarPlace::Contextual { .. } => {},
        ScalarPlace::Dereference { pointer, .. } => {
            validate_unit_if_position(pointer, false, source, diagnostics)
        }
        ScalarPlace::Field { base, .. } => {
            validate_unit_if_position_in_place(base, source, diagnostics)
        }
        ScalarPlace::Index { base, index, .. } => {
            validate_unit_if_position_in_place(base, source, diagnostics);
            validate_unit_if_position(index, false, source, diagnostics);
        }
        ScalarPlace::Name { .. } => {}
    }
}

pub(super) fn operator(value: &str) -> BinaryOperator {
    match value {
        "+|" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Add, super::IntegerArithmeticMode::Saturating),
        "-@" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Subtract, super::IntegerArithmeticMode::Wrapping),
        "-|" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Subtract, super::IntegerArithmeticMode::Saturating),
        "*@" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Multiply, super::IntegerArithmeticMode::Wrapping),
        "*|" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Multiply, super::IntegerArithmeticMode::Saturating),
        "/@" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Divide, super::IntegerArithmeticMode::Wrapping),
        "/|" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Divide, super::IntegerArithmeticMode::Saturating),
        "%@" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Remainder, super::IntegerArithmeticMode::Wrapping),
        "%|" => BinaryOperator::IntegerMode(super::IntegerArithmeticKind::Remainder, super::IntegerArithmeticMode::Saturating),
        "+" => BinaryOperator::Add,
        "+@" => BinaryOperator::IntegerMode(IntegerArithmeticKind::Add, IntegerArithmeticMode::Wrapping),
        "-" => BinaryOperator::Subtract,
        "*" => BinaryOperator::Multiply,
        "/" => BinaryOperator::Divide,
        "%" => BinaryOperator::Remainder,
        "==" => BinaryOperator::Equal,
        "!=" => BinaryOperator::NotEqual,
        "<" => BinaryOperator::Less,
        "<=" => BinaryOperator::LessEqual,
        ">" => BinaryOperator::Greater,
        ">=" => BinaryOperator::GreaterEqual,
        "&&" => BinaryOperator::And,
        "||" => BinaryOperator::Or,
        "&" => BinaryOperator::BitAnd,
        "|" => BinaryOperator::BitOr,
        "^" => BinaryOperator::BitXor,
        "<<" => BinaryOperator::ShiftLeft,
        ">>" => BinaryOperator::ShiftRight,
        _ => panic!("operator grammar"),
    }
}

pub(super) fn validate(
    program: &ScalarProgram,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Vec<super::Diagnostic> {
    let mut diagnostics = Vec::new();
    validate_unit_if_positions(program, &mut diagnostics);
    let items = &program.items;
    let typing = ScalarProgramTyping {
        source: &program.source,
        structs: &program.structs,
        enums: &program.enums,
        target_layout: program.target_layout,
    };
    let program = &typing;
    let mut declarations = BTreeMap::new();
    let mut declaration_names = BTreeSet::new();
    let mut folded_declarations = BTreeMap::new();
    let mut struct_names = BTreeSet::new();
    for structure in program.structs {
        if structure.name == "_" {
            validate_program_identifier_style(program, &structure.name, structure.span, &mut diagnostics);
        }
        if !declare_program_name(
            program,
            &structure.name,
            structure.span,
            &mut struct_names,
            &mut folded_declarations,
            &mut diagnostics,
        ) {
            continue;
        }
        let mut field_names = BTreeSet::new();
        for field in &structure.fields {
            if field.name == "_" {
                validate_program_identifier_style(program, &field.name, field.name_span, &mut diagnostics);
            }
            if field_names.insert(field.name.clone()) {
                validate_type(program, &field.ty, field.name_span, &mut diagnostics);
            } else {
                diagnostics.push(diagnostic(
                    program,
                    "B0002",
                    "duplicate declaration",
                    field.name_span,
                ));
            }
        }
    }
    for declaration in program.enums {
        validate_program_identifier_style(program, &declaration.name, declaration.name_span, &mut diagnostics);
        if !declare_program_name(program, &declaration.name, declaration.span, &mut struct_names,
            &mut folded_declarations, &mut diagnostics) { continue; }
        let mut names = BTreeSet::new();
        let mut folded = BTreeMap::new();
        for variant in &declaration.variants {
            validate_program_identifier_style(program, &variant.name, variant.name_span, &mut diagnostics);
            if !declare_program_name(program, &variant.name, variant.name_span, &mut names,
                &mut folded, &mut diagnostics) {
                continue;
            }
            for ty in &variant.payload {
                validate_type(program, ty, variant.name_span, &mut diagnostics);
            }
        }
    }
    for item in items {
        let (name, span, ty) = match item {
            ScalarItem::Namespace(namespace) => {
                validate_program_identifier_style(
                    program,
                    &namespace.binding,
                    namespace.binding_span,
                    &mut diagnostics,
                );
                (&namespace.binding, namespace.span, None)
            }
            ScalarItem::Extern(extern_decl) => {
                validate_program_identifier_style(
                    program,
                    &extern_decl.binding,
                    extern_decl.binding_span,
                    &mut diagnostics,
                );
                (&extern_decl.binding, extern_decl.span, None)
            }
            ScalarItem::Binding(binding) => {
                for receiver in &binding.receivers {
                    validate_program_identifier_style(
                        program,
                        &receiver.name,
                        receiver.name_span,
                        &mut diagnostics,
                    );
                }
                (&binding.name, binding.span, Some(&binding.declared_type))
            }
            ScalarItem::Function(function) => {
                validate_program_identifier_style(
                    program,
                    &function.name,
                    function.name_span,
                    &mut diagnostics,
                );
                (&function.name, function.span, Some(&function.signature))
            }
            ScalarItem::Executable(_) => continue,
        };
        if declare_program_name(
            program,
            name,
            span,
            &mut declaration_names,
            &mut folded_declarations,
            &mut diagnostics,
        ) {
            if let Some(ty) = ty {
                declarations.insert(name.clone(), ty.clone());
                if let ScalarItem::Binding(binding) = item {
                    for receiver in &binding.receivers {
                        declarations.insert(receiver.name.clone(), receiver.ty.clone());
                    }
                }
                if let ScalarItem::Function(function) = item {
                    if !function.overload_arms.is_empty() {
                        for arm in &function.overload_arms {
                            if arm.generic_parameters.is_empty() {
                                validate_type(program, &arm.signature, arm.span, &mut diagnostics);
                            } else {
                                validate_generic_type(
                                    program,
                                    &arm.signature,
                                    arm.span,
                                    &arm.generic_parameters,
                                    &mut diagnostics,
                                );
                            }
                        }
                    } else if function.generic_parameters.is_empty() {
                        validate_type(program, ty, span, &mut diagnostics);
                    } else {
                        validate_generic_type(
                            program,
                            ty,
                            span,
                            &function.generic_parameters,
                            &mut diagnostics,
                        );
                    }
                } else {
                    validate_type(program, ty, span, &mut diagnostics);
                }
            }
        }
    }
    for item in items {
        if let ScalarItem::Extern(extern_decl) = item {
            validate_extern(&program.source, extern_decl, &mut diagnostics);
        }
    }
    let mut scope = declarations.clone();
    let mut startup_names = declaration_names.clone();
    let mut startup_folded = folded_declarations.clone();
    for item in items {
        inference.set_validation_root(item);
        match item {
            ScalarItem::Namespace(_) | ScalarItem::Extern(_) => {}
            ScalarItem::Binding(binding) => {
                if binding.is_allocation {
                    TailConditionalTyping::Program(program).validate_array_construction(binding, &mut diagnostics);
                TailConditionalTyping::Program(program).validate_named_array_allocator(binding, &scope, &mut diagnostics, inference);
                    for receiver in &binding.receivers {
                        let Some(length) = &receiver.allocation_length else {
                            continue;
                        };
                        let actual = expression_type_expected(
                            length,
                            &ScalarType::U64,
                            &scope,
                            &BTreeSet::new(),
                            &BTreeMap::new(),
                            program,
                            &mut diagnostics,
                            false,
                            overloads,
                            inference,
                        );
                        expect_type(
                            program,
                            &ScalarType::U64,
                            &actual,
                            receiver.span,
                            &mut diagnostics,
                        );
                    }
                    continue;
                }
                let actual = TailConditionalTyping::Program(program).binding_primary_type(
                    binding, &scope, &BTreeSet::new(), &BTreeMap::new(),
                    &mut diagnostics, false, overloads, inference,
                );
                validate_output_receivers(
                    &binding.value,
                    &binding.receivers,
                    binding.span,
                    &scope,
                    program,
                    &mut diagnostics,
                    inference,
                    overloads,
                );
                expect_type(
                    program,
                    &binding.declared_type,
                    &actual,
                    binding.span,
                    &mut diagnostics,
                );
                TailConditionalTyping::Program(program).validate_secondary_binding_initializers(
                    binding,
                    &scope,
                    &BTreeSet::new(),
                    &BTreeMap::new(),
                    &mut diagnostics,
                    false,
                    overloads,
                    inference,
                );
            }
            ScalarItem::Function(function) => {
                let typing = TailConditionalTyping::Program(program);
                let is_overload = !function.overload_arms.is_empty();
                let bodies = if is_overload {
                    function.overload_arms.as_slice()
                } else {
                    std::slice::from_ref(function)
                };
                for function in bodies {
                    inference.set_private_mutable_projection_body(function);
                    let ScalarType::Callable {
                        outputs,
                        parameters,
                    } = &function.signature
                    else {
                        continue;
                    };
                    let multi_result_tail =
                        outputs.outputs.len() > 1 && (function.body.tail_conditional().is_some()
                            || function.body.tail_match().is_some());
                    let arity_mismatch = function.parameters.len() != parameters.len();
                    let inherited_overload_tail_order = is_overload && multi_result_tail;
                    if arity_mismatch && inherited_overload_tail_order {
                        diagnostics.push(diagnostic(
                            program,
                            "B0004",
                            "function parameter arity does not match its type",
                            function.span,
                        ));
                    }
                    let mut scope = BlockLexicalScope::new(
                        &declarations,
                        &declaration_names,
                        &folded_declarations,
                    );
                    if !function.parameters.is_empty() {
                        typing.declare_parameters(
                            function,
                            parameters,
                            scope.types.to_mut(),
                            scope.names.to_mut(),
                            scope.folded_names.to_mut(),
                            &mut diagnostics,
                        );
                    }
                    if outputs.outputs.len() > 1 && !function.body.final_output_values.is_empty() {
                        let tail = function.body.tail_conditional();
                        let unsafe_context = (tail.is_some() || function.body.tail_match().is_some() || function.body.tail_assignment().is_some())
                                && function.body.unsafe_context;
                        if function.body.items.len() != function.body.final_output_values.len() {
                            check_final_output_prefix(
                                &function.body,
                                scope.types.to_mut(),
                                scope.names.to_mut(),
                                scope.folded_names.to_mut(),
                                typing,
                                &mut diagnostics,
                                unsafe_context,
                                overloads,
                                inference,
                            );
                        }
                        if let Some(tail) = tail {
                            validate_tail_conditional_return(
                                tail,
                                &outputs.outputs,
                                &scope.types,
                                &scope.names,
                                &scope.folded_names,
                                typing,
                                &mut diagnostics,
                                unsafe_context,
                                overloads,
                                inference,
                            );
                        } else if let Some(expression) = function.body.tail_assignment() {
                            tail_assignment_types(expression, &outputs.outputs, &scope.types,
                                &scope.names, &scope.folded_names, typing, &mut diagnostics,
                                function.body.unsafe_context, overloads, inference);
                        } else if let Some(expression) = function.body.tail_match() {
                            tail_match_types(expression, &outputs.outputs, &scope.types,
                                &scope.names, &scope.folded_names, typing, &mut diagnostics,
                                unsafe_context, overloads, inference);
                        } else if function.body.final_output_values.len() == 1
                            && matches!(
                                function
                                    .body
                                    .final_expressions()
                                    .next()
                                    .expect("final output")
                                    .0,
                                ScalarExpression::Call { .. }
                            )
                        {
                            let (expression, value) = function
                                .body
                                .final_expressions()
                                .next()
                                .expect("final output");
                            typing.validate_sole_final_call(
                                expression,
                                value.span,
                                outputs,
                                &scope.types,
                                &scope.names,
                                &scope.folded_names,
                                &mut diagnostics,
                                overloads,
                                inference,
                            );
                        } else {
                            if (is_overload || function.body.final_output_values.len() > 1)
                                && function.body.final_output_values.len() != outputs.outputs.len()
                            {
                                diagnostics.push(diagnostic(
                                    program,
                                    "B0004",
                                    "function output arity does not match its final output list",
                                    function.body.span,
                                ));
                            }
                            for ((expression, value), output) in
                                function.body.final_expressions().zip(&outputs.outputs)
                            {
                                let actual = expression_type_expected(
                                    expression,
                                    &output.ty,
                                    &scope.types,
                                    &scope.names,
                                    &scope.folded_names,
                                    program,
                                    &mut diagnostics,
                                    false,
                                    overloads,
                                    inference,
                                );
                                expect_type(
                                    program,
                                    &output.ty,
                                    &actual,
                                    value.span,
                                    &mut diagnostics,
                                );
                            }
                        }
                    } else if let Some(output) = outputs.outputs.first() {
                        let actual = block_type_expected(
                            &function.body,
                            &output.ty,
                            &scope.types,
                            &scope.names,
                            &scope.folded_names,
                            program,
                            &mut diagnostics,
                            false,
                            overloads,
                            inference,
                        );
                        expect_type(
                            program,
                            &output.ty,
                            &actual,
                            function.body.span,
                            &mut diagnostics,
                        );
                    } else {
                        let actual = block_type(
                            &function.body,
                            &scope.types,
                            &scope.names,
                            &scope.folded_names,
                            program,
                            &mut diagnostics,
                            false,
                            overloads,
                            inference,
                        );
                        expect_type(
                            program,
                            &ScalarType::Unit,
                            &actual,
                            function.body.span,
                            &mut diagnostics,
                        );
                    }
                    if arity_mismatch && !inherited_overload_tail_order {
                        diagnostics.push(diagnostic(
                            program,
                            "B0004",
                            "function parameter arity does not match its type",
                            function.span,
                        ));
                    }
                }
            }
            ScalarItem::Executable(executable) => {
                let _ = block_item_type(
                    executable,
                    &mut scope,
                    &mut startup_names,
                    &mut startup_folded,
                    program,
                    &mut diagnostics,
                    false,
                    overloads,
                    inference,
                );
            }
        }
    }
    for span in unused_binding_spans(items) {
        diagnostics.push(diagnostic(
            program,
            "B0009",
            "local binding or parameter has no required static use",
            span,
        ));
    }
    diagnostics
}

struct StaticUseAnalyzer<'tree> {
    visible: BTreeMap<&'tree str, ByteSpan>,
    scope_changes: Vec<(&'tree str, Option<ByteSpan>)>,
    declarations: Vec<ByteSpan>,
    used_spans: HashSet<ByteSpan>,
}

impl<'tree> StaticUseAnalyzer<'tree> {
    fn new(function: &'tree ScalarFunction) -> Self {
        let mut analyzer = Self {
            visible: BTreeMap::new(),
            scope_changes: Vec::new(),
            declarations: Vec::new(),
            used_spans: HashSet::new(),
        };
        for (index, name) in function.parameters.iter().enumerate() {
            if ignored_callable_parameter(name) {
                continue;
            }
            if let Some(span) = function.parameter_spans.get(index) {
                analyzer.visible.insert(name.as_str(), *span);
                analyzer.declarations.push(*span);
            }
        }
        analyzer
    }

    fn block(&mut self, block: &'tree ScalarBlock) {
        let checkpoint = self.scope_changes.len();
        for item in &block.items {
            self.item(item, true);
        }
        while self.scope_changes.len() > checkpoint {
            let (name, previous) = self.scope_changes.pop().unwrap();
            if let Some(span) = previous {
                self.visible.insert(name, span);
            } else {
                self.visible.remove(name);
            }
        }
    }

    fn callable_body(
        &mut self,
        parameters: &'tree [String],
        spans: &'tree [ByteSpan],
        body: &'tree ScalarBlock,
    ) {
        let mut previous = Vec::new();
        for (name, span) in parameters.iter().zip(spans) {
            if !ignored_callable_parameter(name) {
                previous.push((name.as_str(), self.visible.insert(name, *span)));
                self.declarations.push(*span);
            }
        }
        // The parent view remains visible: an actual reference in the
        // child counts as use of that authored parent binding, not a
        // declaration of anonymous duplicate storage.
        self.block(body);
        for (name, binding) in previous.into_iter().rev() {
            if let Some(span) = binding {
                self.visible.insert(name, span);
            } else {
                self.visible.remove(name);
            }
        }
    }

    fn item(&mut self, item: &'tree ScalarBlockItem, nested: bool) {
        match item {
            ScalarBlockItem::LocalFunction(function) => {
                let name = function.name.as_str();
                let previous = self.visible.insert(name, function.name_span);
                if nested {
                    self.scope_changes.push((name, previous));
                }
                self.declarations.push(function.name_span);
                self.callable_body(&function.parameters, &function.parameter_spans, &function.body);
            }
            ScalarBlockItem::LocalBinding(binding) => {
                for receiver in &binding.receivers {
                    if let Some(name) = &receiver.allocator {
                        self.expression(name);
                    }
                }
                if binding.is_allocation {
                    for receiver in &binding.receivers {
                        if let Some(length) = &receiver.allocation_length {
                            self.expression(length);
                        }
                    }
                } else {
                    self.expression(&binding.value);
                }
                if binding.contextual_storage().is_none() {
                    let name = binding.name.as_str();
                    let previous = self.visible.insert(name, binding.span);
                    if nested {
                        self.scope_changes.push((name, previous));
                    }
                    self.declarations.push(binding.span);
                }
            }
            ScalarBlockItem::Expression(expression) => self.expression(expression),
            ScalarBlockItem::Assignment(assignment) => {
                for (_, value) in assignment.rhs().evaluations() {
                    self.expression(value);
                }
                for (position, target) in assignment.targets.iter().enumerate() {
                    if position == 0 || !matches!(&target.place, ScalarPlace::Name { .. }) {
                        self.place(&target.place);
                    }
                }
            }
        }
    }

    fn expression(&mut self, expression: &'tree ScalarExpression) {
        match expression {
            ScalarExpression::Contextual { .. } => {},
            ScalarExpression::RuntimeMatch(site) => site.for_each_input_name(|name| self.use_name(name)),
            ScalarExpression::AnonymousCallable { .. } => {}
            ScalarExpression::GeneratedArray { factory, count, .. } => {
                self.expression(factory);
                self.expression(count);
            }
            ScalarExpression::Name { name, .. } => self.use_name(name),
            ScalarExpression::Member { receiver, .. } => self.use_name(receiver),
            ScalarExpression::CallableLiteral(literal) => {
                self.callable_body(&literal.parameters, &literal.parameter_spans, &literal.body);
            }
            ScalarExpression::Match { scrutinee, arms, .. } => {
                self.expression(scrutinee);
                for arm in arms {
                    let mut prior = Vec::with_capacity(arm.bindings.len());
                    for (name, span) in &arm.bindings {
                        prior.push((name.as_str(), self.visible.insert(name, *span)));
                    }
                    self.block(&arm.body);
                    for (name, previous) in prior.into_iter().rev() {
                        if let Some(span) = previous { self.visible.insert(name, span); }
                        else { self.visible.remove(name); }
                    }
                }
            }
            ScalarExpression::EnumConstructor { arguments, .. } => {
                for argument in arguments { self.expression(argument); }
            }
            ScalarExpression::Assignment(assignment) => {
                for (_, value) in assignment.rhs().evaluations() {
                    self.expression(value);
                }
                for target in &assignment.targets {
                    self.place(&target.place);
                }
            }
            ScalarExpression::Unary { operand, .. } => self.expression(operand),
            ScalarExpression::ValueField { receiver, indices, .. } => {
                self.expression(receiver);
                indices.iter().for_each(|index| self.expression(index));
            }
            ScalarExpression::Binary { left, right, .. } => {
                self.expression(left);
                self.expression(right);
            }
            ScalarExpression::Call {
                receiver,
                name,
                arguments,
                ..
            } => {
                if let Some(receiver) = receiver {
                    self.use_name(receiver);
                } else {
                    self.use_name(name);
                }
                for argument in arguments {
                    self.expression(argument);
                }
            }
            ScalarExpression::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.expression(condition);
                self.block(then_branch);
                self.block(else_branch);
            }
            ScalarExpression::UnitIf {
                condition,
                then_branch,
                ..
            } => {
                self.expression(condition);
                self.block(then_branch);
            }
            ScalarExpression::Block(block) => self.block(block),
            ScalarExpression::RawAddress { place, .. }
            | ScalarExpression::CheckedAddress { place, .. }
            | ScalarExpression::Dereference { place, .. } => self.place(place),
            ScalarExpression::IndexedInvoke { selected, arguments, .. } => {
                self.expression(selected);
                for argument in arguments { self.expression(argument); }
            }
            ScalarExpression::IndexedRead { place, .. } => self.place(place),
            ScalarExpression::StructLiteral { fields, .. } => {
                for field in fields {
                    if let Some(allocator) = &field.allocator {
                        self.expression(allocator);
                    }
                    self.expression(&field.value);
                }
            }
            ScalarExpression::IndexedCall { place, arguments, .. } => {
                self.place(place);
                for argument in arguments {
                    self.expression(argument);
                }
            }
            ScalarExpression::ArrayLiteral { elements, .. } => {
                for element in elements {
                    self.expression(element);
                }
            }
            ScalarExpression::Integer { .. }
            | ScalarExpression::InvalidInteger { .. }
            | ScalarExpression::Float { .. }
            | ScalarExpression::InvalidFloat { .. }
            | ScalarExpression::Boolean { .. }
            | ScalarExpression::Char { .. }
            | ScalarExpression::Utf8 { .. } => {}
        }
    }

    fn place(&mut self, place: &'tree ScalarPlace) {
        match place {
            ScalarPlace::Contextual { .. } => {},
            ScalarPlace::Name { name, .. } => self.use_name(name),
            ScalarPlace::Field { base, .. } => self.place(base),
            ScalarPlace::Dereference { pointer, .. } => self.expression(pointer),
            ScalarPlace::Index { base, index, .. } => {
                self.place(base);
                self.expression(index);
            }
        }
    }

    fn use_name(&mut self, name: &str) {
        if let Some(span) = self.visible.get(name) {
            self.used_spans.insert(*span);
        }
    }

    fn unused(self) -> Vec<ByteSpan> {
        self.declarations
            .into_iter()
            .filter(|span| !self.used_spans.contains(span))
            .collect()
    }
}

pub(super) fn unused_binding_spans(items: &[ScalarItem]) -> Vec<ByteSpan> {
    items
        .iter()
        .filter_map(|item| match item {
            ScalarItem::Function(function) => {
                let mut analyzer = StaticUseAnalyzer::new(function);
                if let Some(plan) = &function.runtime_enum_match {
                    plan.for_each_formal_read(|_, declaration| { analyzer.used_spans.insert(declaration); });
                }
                for item in &function.body.items {
                    analyzer.item(item, false);
                }
                Some(analyzer.unused())
            }
            ScalarItem::Namespace(_)
            | ScalarItem::Extern(_)
            | ScalarItem::Binding(_)
            | ScalarItem::Executable(_) => None,
        })
        .flatten()
        .collect()
}

fn validate_type(
    program: &ScalarProgramTyping<'_>,
    ty: &ScalarType,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    match ty {
        ScalarType::Named { name, span }
            if !program.structs.iter().any(|item| item.name == *name) =>
        {
            diagnostics.push(diagnostic(program, "B0003", "unknown scalar type", *span))
        }
        ScalarType::Named { .. } | ScalarType::Qualified { .. } => {}
        ScalarType::Struct(_) | ScalarType::Enum(_) => {}
        ScalarType::Callable {
            outputs,
            parameters,
        } => {
            for output in &outputs.outputs {
                validate_type(program, &output.ty, output.span, diagnostics);
            }
            for parameter in parameters {
                validate_type(program, parameter, span, diagnostics);
            }
        }
        ScalarType::Unit
        | ScalarType::Bool
        | ScalarType::I8
        | ScalarType::I16
        | ScalarType::I32
        | ScalarType::I64
        | ScalarType::I128
        | ScalarType::U8
        | ScalarType::U16
        | ScalarType::U32
        | ScalarType::U64
        | ScalarType::U128
        | ScalarType::F32
        | ScalarType::F64
        | ScalarType::Char
        | ScalarType::ArtifactId | ScalarType::StorageRegion => {}
        ScalarType::RawPointer(inner) if matches!(inner.as_ref(), ScalarType::U8) => {}
        ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. } => {
            validate_type(program, inner, span, diagnostics)
        }
        ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
            validate_type(program, element, span, diagnostics)
        }
        ScalarType::Error => {}
    }
}

fn validate_generic_type(
    program: &ScalarProgramTyping<'_>,
    ty: &ScalarType,
    span: ByteSpan,
    generic_parameters: &[ScalarGenericParameter],
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    match ty {
        ScalarType::Named { name, .. }
            if generic_parameters
                .iter()
                .any(|parameter| parameter.name == *name) => {}
        ScalarType::RawPointer(inner) | ScalarType::CheckedReference { inner, .. } => {
            validate_generic_type(program, inner, span, generic_parameters, diagnostics)
        }
        ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
            validate_generic_type(program, element, span, generic_parameters, diagnostics)
        }
        ScalarType::Callable {
            outputs,
            parameters,
        } => {
            for output in &outputs.outputs {
                validate_generic_type(
                    program,
                    &output.ty,
                    output.span,
                    generic_parameters,
                    diagnostics,
                );
            }
            for parameter in parameters {
                validate_generic_type(program, parameter, span, generic_parameters, diagnostics);
            }
        }
        _ => validate_type(program, ty, span, diagnostics),
    }
}

pub(super) fn block_type(
    block: &ScalarBlock,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let mut scope = BlockLexicalScope::new(scope, visible_names, folded_names);
    let unsafe_context = unsafe_context || block.unsafe_context;
    let mut result = ScalarType::Unit;
    for (index, item) in block.items.iter().enumerate() {
        result = scope.item_type(
            item,
            TailConditionalTyping::Program(program),
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        );
        if index + 1 == block.items.len() && block.terminated_items[index] {
            result = ScalarType::Unit;
        }
    }
    result
}

fn block_type_expected(
    block: &ScalarBlock,
    expected: &ScalarType,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let mut scope = BlockLexicalScope::new(scope, visible_names, folded_names);
    let unsafe_context = unsafe_context || block.unsafe_context;
    let mut result = ScalarType::Unit;
    for (index, item) in block.items.iter().enumerate() {
        result = match item {
            ScalarBlockItem::Expression(expression)
                if index + 1 == block.items.len() && !block.terminated_items[index] =>
            {
                expression_type_expected(
                    expression,
                    expected,
                    &scope.types,
                    &scope.names,
                    &scope.folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                )
            }
            _ => scope.item_type(
                item,
                TailConditionalTyping::Program(program),
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            ),
        };
        if index + 1 == block.items.len() && block.terminated_items[index] {
            result = ScalarType::Unit;
        }
    }
    result
}

fn block_item_type(
    item: &ScalarBlockItem,
    scope: &mut BTreeMap<String, ScalarType>,
    visible_names: &mut BTreeSet<String>,
    folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    match item {
        ScalarBlockItem::LocalFunction(function) => {
            validate_lexical_callable_declaration(
                function, scope, visible_names, folded_names, TailConditionalTyping::Program(program),
                diagnostics, overloads, inference,
            );
            ScalarType::Unit
        },
        ScalarBlockItem::LocalBinding(binding) => {
            if let Some(operator) = pending_fallible_operator(binding, &|id| {
                program.structs.iter().find(|structure| &structure.id == id)
            }, scope) {
                diagnostics.push(fallible_assignment_diagnostic(program.source, operator));
                scope.insert(binding.name.clone(), ScalarType::Error);
                return ScalarType::Unit;
            }
            for receiver in &binding.receivers {
                validate_program_identifier_style(
                    program,
                    &receiver.name,
                    receiver.name_span,
                    diagnostics,
                );
            }
            if binding.is_allocation {
                TailConditionalTyping::Program(program).validate_array_construction(binding, diagnostics);
                TailConditionalTyping::Program(program).validate_named_array_allocator(binding, &scope, diagnostics, inference);
                for receiver in &binding.receivers {
                    let Some(length) = &receiver.allocation_length else {
                        continue;
                    };
                    let actual = expression_type_expected(
                        length,
                        &ScalarType::U64,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    );
                    expect_type(
                        program,
                        &ScalarType::U64,
                        &actual,
                        receiver.span,
                        diagnostics,
                    );
                }
                if declare_program_name(
                    program,
                    &binding.name,
                    binding.span,
                    visible_names,
                    folded_names,
                    diagnostics,
                ) {
                    for receiver in &binding.receivers {
                        scope.insert(receiver.name.clone(), receiver.ty.clone());
                    }
                }
                return ScalarType::Unit;
            }
            let widening = widened_local_literal_type(binding);
            let actual = if let Some(expected) = widening.as_ref() {
                expression_type_expected(
                    &binding.value, expected, scope, visible_names, folded_names, program,
                    diagnostics, unsafe_context, overloads, inference,
                )
            } else {
                TailConditionalTyping::Program(program).binding_primary_type(
                    binding, scope, visible_names, folded_names, diagnostics, unsafe_context,
                    overloads, inference,
                )
            };
            validate_output_receivers(
                &binding.value,
                &binding.receivers,
                binding.span,
                scope,
                program,
                diagnostics,
                inference,
                overloads,
            );
            expect_type(
                program,
                widening.as_ref().or_else(|| super::widened_fixed_copy(binding, &actual).map(|_| &actual))
                    .unwrap_or(&binding.declared_type),
                &actual,
                binding.span,
                diagnostics,
            );
            TailConditionalTyping::Program(program).validate_secondary_binding_initializers(
                binding,
                scope,
                visible_names,
                folded_names,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            if binding.contextual_storage().is_some() {
                return ScalarType::Unit;
            }
            if declare_program_name(
                program,
                &binding.name,
                binding.span,
                visible_names,
                folded_names,
                diagnostics,
            ) {
                scope.insert(binding.name.clone(), binding.declared_type.clone());
                for receiver in &binding.receivers {
                    scope.insert(receiver.name.clone(), receiver.ty.clone());
                }
            }
            ScalarType::Unit
        }
        ScalarBlockItem::Expression(expression) => expression_type(
            expression,
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
        ScalarBlockItem::Assignment(assignment) => {
            let (ty, inferred_names) = assignment_type(
                assignment,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
                false,
            );
            if let Some((names, folded)) = inferred_names {
                *visible_names = names;
                *folded_names = folded;
            }
            ty
        }
    }
}

pub(super) fn assignment_type(
    assignment: &ScalarAssignment,
    scope: &mut BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
    capture_result: bool,
) -> (ScalarType, Option<InferredLexicalNames>) {
    let expected = assignment
        .targets
        .iter()
        .map(|target| {
            assignment_target_type(target, scope, program, diagnostics, unsafe_context, overloads, inference)
        })
        .collect::<Vec<_>>();
    if let Some(compound) = &assignment.compound {
        match expected.first().and_then(Option::as_ref) {
            None => diagnostics.push(diagnostic(program, "B0001",
                "compound assignment requires existing destination storage", assignment.targets[0].target_span)),
            Some(ty) if !is_error_type(ty) && !is_integer_type(ty) && !is_float_type(ty) =>
                diagnostics.push(diagnostic(program, "B0002",
                    "compound arithmetic assignment requires a numeric destination", compound.span)),
            Some(_) => {}
        }
    }
    let previous = capture_result.then(|| {
        let mut outputs = Vec::with_capacity(expected.len());
        for (target, old) in assignment.targets.iter().zip(&expected) {
            if let Some(ty) = old {
                outputs.push(ScalarOutput { ty: ty.clone(), span: target.target_span });
            } else {
                diagnostics.push(diagnostic(program, "B0001",
                    "assignment result requires existing destination storage", target.target_span));
            }
        }
        ScalarOutputSequence { outputs, span: assignment.span }
    });
    validate_assignment_target_distinctness(assignment, scope, program, diagnostics);
    let mut position = 0;
    let outputs = assignment
        .values
        .iter()
        .enumerate()
        .map(|(operand, value)| {
            if matches!(value, ScalarExpression::Match { .. } | ScalarExpression::If { .. }) {
                let types = assignment_branch_types(value, expected.get(position..).unwrap_or_default(),
                    scope, visible_names, folded_names, TailConditionalTyping::Program(program), diagnostics,
                    unsafe_context, overloads, inference);
                position += types.len();
                let span = expression_span(value);
                return Some(types.into_iter().map(|ty| ScalarOutput { ty, span }).collect());
            }
            let mut type_value = |inference: &mut ScalarInferenceBuilder<'_>| match expected.get(position).and_then(Option::as_ref) {
                Some(expected) => expression_type_expected(
                    value,
                    expected,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                ),
                None => expression_type(
                    value,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                ),
            };
            let receivers = assignment_call_receivers(
                value, &program.source, overloads,
                expected.get(position..).unwrap_or_default(),
                operand + 1 == assignment.values.len(),
            );
            let actual = match receivers {
                Some((receivers, shape)) => inference.with_call_receivers(value, receivers, shape, type_value),
                None => type_value(inference),
            };
            let sequence = match inference.assignment_result(value)
                .or_else(|| inference.checked_non_core_call_outputs(value))
                .cloned().or_else(|| call_output_sequence(value, scope, program, overloads)) {
                Some(outputs) => Some(outputs.outputs),
                None if matches!(value, ScalarExpression::Call { .. })
                    && is_error_type(&actual) =>
                {
                    None
                }
                None => Some(vec![ScalarOutput {
                    ty: actual,
                    span: expression_span(value),
                }]),
            };
            position += sequence.as_ref().map_or(1, Vec::len);
            sequence
        })
        .collect::<Option<Vec<_>>>()
        .map(|outputs| ScalarOutputSequence {
            outputs: outputs.into_iter().flatten().collect(),
            span: assignment.span,
        });
    let mut inferred_names = None;
    if let Some(outputs) = outputs {
        inference.record_assignment_outputs(&program.source, assignment, &outputs);
        if assignment.compound.is_some() && outputs.outputs.len() != 1 {
            diagnostics.push(diagnostic(program, "B0004",
                "compound assignment requires exactly one operand output", assignment.span));
        }
        if assignment.targets.len() > outputs.outputs.len() {
            diagnostics.push(diagnostic(
                program,
                "B0004",
                "call has fewer outputs than assignment targets",
                assignment.span,
            ));
        }
        for ((index, (target, expected)), output) in assignment
            .targets
            .iter()
            .zip(&expected)
            .enumerate()
            .zip(&outputs.outputs)
        {
            if let Some(expected) = expected {
                expect_type(
                    program,
                    expected,
                    &output.ty,
                    if index == 0 {
                        assignment.span
                    } else {
                        target.target_span
                    },
                    diagnostics,
                );
            } else if let (None, ScalarPlace::Name { name, span }) = (&assignment.compound, &target.place) {
                validate_program_identifier_style(program, name, *span, diagnostics);
                let (names, folded) = inferred_names
                    .get_or_insert_with(|| (visible_names.clone(), folded_names.clone()));
                if declare_program_name(
                    program,
                    name,
                    *span,
                    names,
                    folded,
                    diagnostics,
                ) {
                    scope.insert(name.clone(), output.ty.clone());
                    inference.record_place_type(&target.place, &output.ty);
                }
            }
        }
    }
    let ty = match previous {
        Some(previous) => {
            let first = previous.outputs.first().map(|out| out.ty.clone()).unwrap_or(ScalarType::Error);
            inference.record_assignment_result(assignment, previous);
            first
        }
        None => ScalarType::Unit,
    };
    (ty, inferred_names)
}

fn assignment_target_type(
    target: &ScalarAssignmentTarget,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> Option<ScalarType> {
    match &target.place {
        ScalarPlace::Name { name, span } => {
            let expected = scope.get(name).cloned();
            if expected.is_some() && is_const_binding_name(name) {
                diagnostics.push(diagnostic(
                    program,
                    "B0007",
                    "assignment targets a SCREAMING_SNAKE_CASE const binding",
                    *span,
                ));
            }
            if let Some(ty) = &expected {
                inference.record_place_type(&target.place, ty);
            }
            expected
        }
        place => Some(writable_place_type(
            place,
            target.span,
            scope,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        )),
    }
}

fn validate_assignment_target_distinctness(
    assignment: &ScalarAssignment,
    scope: &BTreeMap<String, ScalarType>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    for (span, message) in assignment_target_distinctness(assignment, scope, |left, right| left == right) {
        diagnostics.push(diagnostic(program, "B0002", message, span));
    }
}

// Only inline value storage contributes an independent root here. This does
// not infer anything from the spelling of a pointer, namespace or projection;
// those continue to need separate prepared alias/relationship evidence.
fn direct_inline_assignment_root<'a>(
    target: &'a ScalarAssignmentTarget,
    scope: &BTreeMap<String, ScalarType>,
) -> Option<&'a str> {
    use super::reference::aggregate::ordinary_value;
    match &target.place {
        ScalarPlace::Name { name, .. } if scope.get(name).is_some_and(ordinary_value) => Some(name),
        ScalarPlace::Index { base, .. } => {
            let ScalarPlace::Name { name, .. } = base.as_ref() else { return None; };
            matches!(scope.get(name), Some(ScalarType::Array { element, .. }) if ordinary_value(element))
                .then_some(name.as_str())
        }
        _ => None,
    }
}

fn assignment_target_distinctness<'a>(
    assignment: &'a ScalarAssignment,
    scope: &BTreeMap<String, ScalarType>,
    same_named_root: impl Fn(&str, &str) -> bool + 'a,
) -> impl Iterator<Item = (ByteSpan, &'static str)> + 'a {
    let targets = if assignment.targets.len() > 1 { assignment.targets.as_slice() } else { &[] };
    let facts = targets.iter().map(|target| (
        scalar_place_identity(&target.place),
        place_contains_dynamic_index(&target.place),
        direct_inline_assignment_root(target, scope),
        &target.place,
    )).collect::<Vec<_>>();
    facts.into_iter()
        .scan(Vec::new(), move |previous, (identity, dynamic, root, place)| {
            let span = targets[previous.len()].target_span;
            let failures = previous.iter().filter_map(|(previous_identity, previous_dynamic, previous_root, previous_place)| {
                if &identity == previous_identity {
                    Some((span, "duplicate assignment target"))
                } else if !matches!((root, *previous_root), (Some(left), Some(right)) if left != right)
                    && (!assignment_places_known_distinct(place, previous_place, &same_named_root, dynamic || *previous_dynamic))
                {
                    Some((span, "assignment targets require a distinctness proof"))
                } else {
                    None
                }
            }).collect::<Vec<_>>();
            previous.push((identity, dynamic, root, place.clone()));
            Some(failures)
        })
        .flatten()
}

fn place_contains_dynamic_index(place: &ScalarPlace) -> bool {
    match place {
        ScalarPlace::Name { .. } | ScalarPlace::Contextual { .. } | ScalarPlace::Dereference { .. } => false,
        ScalarPlace::Field { base, .. } => place_contains_dynamic_index(base),
        ScalarPlace::Index { base, index, .. } => {
            place_contains_dynamic_index(base)
                || !matches!(index.as_ref(), ScalarExpression::Integer { .. })
        }
    }
}

fn assignment_places_known_distinct(
    left: &ScalarPlace,
    right: &ScalarPlace,
    same_named_root: impl Fn(&str, &str) -> bool,
    dynamic: bool,
) -> bool {
    enum Selector<'a> {
        Field(&'a ScalarFieldReference),
        Index(&'a ScalarExpression),
    }
    fn path<'a>(mut place: &'a ScalarPlace, selectors: &mut Vec<Selector<'a>>) -> &'a ScalarPlace {
        loop {
            match place {
                ScalarPlace::Field { base, field, .. } => {
                    selectors.push(Selector::Field(field));
                    place = base;
                }
                ScalarPlace::Index { base, index, .. } => {
                    selectors.push(Selector::Index(index));
                    place = base;
                }
                root => return root,
            }
        }
    }
    let mut lhs = Vec::new();
    let mut rhs = Vec::new();
    let left_root = path(left, &mut lhs);
    let right_root = path(right, &mut rhs);
    match (left_root, right_root) {
        (ScalarPlace::Name { name: left, .. }, ScalarPlace::Name { name: right, .. }) => {
            if !same_named_root(left, right) {
                return !dynamic;
            }
        }
        (ScalarPlace::Dereference { pointer: left, .. }, ScalarPlace::Dereference { pointer: right, .. })
            if matches!((left.as_ref(), right.as_ref()), (ScalarExpression::Name { name: left, .. }, ScalarExpression::Name { name: right, .. }) if left == right) => {}
        // Indirect roots are classified after pointer expressions are evaluated.
        // The reference-flow checker, not a comparison of source spellings,
        // authenticates the referent and its loan.
        _ => return !dynamic,
    }
    for (left, right) in lhs.into_iter().rev().zip(rhs.into_iter().rev()) {
        match (left, right) {
            (Selector::Field(ScalarFieldReference::Resolved(left)),
             Selector::Field(ScalarFieldReference::Resolved(right))) => {
                if left != right { return true; }
            }
            (Selector::Field(ScalarFieldReference::Unresolved { name: left, .. }),
             Selector::Field(ScalarFieldReference::Unresolved { name: right, .. })) => {
                if left != right { return true; }
            }
            (Selector::Index(ScalarExpression::Integer { value: left, .. }),
             Selector::Index(ScalarExpression::Integer { value: right, .. })) if left != right => return true,
            (Selector::Index(left), Selector::Index(right))
                if scalar_expression_identity(left) == scalar_expression_identity(right) => {}
            _ => return false,
        }
    }
    // An identical path or an ancestor/descendant pair overlaps.
    false
}

pub(super) fn expression_type(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = check_expression_type(
        expression,
        scope,
        visible_names,
        folded_names,
        program,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    inference.record_expression_type(expression, &ty, false);
    ty
}

fn check_expression_type(
    expression: &ScalarExpression,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    match expression {
        ScalarExpression::RuntimeMatch(site) => site.ty().clone(),
        ScalarExpression::GeneratedArray { span, .. } => {
            diagnostics.push(diagnostic(program, "B0003", "generated array requires an exact prepared fixed array owner", *span));
            ScalarType::Error
        }
        ScalarExpression::AnonymousCallable { span, .. } => {
            diagnostics.push(diagnostic(program, "B0003", "inline callable lacks its prepared fixed array owner", *span));
            ScalarType::Error
        }
        ScalarExpression::CallableLiteral(literal) => check_callable_literal(
            literal, None, scope, visible_names, folded_names, TailConditionalTyping::Program(program),
            diagnostics, overloads, inference,
        ),
        ScalarExpression::Match { .. } => {
            assignment_match_types(expression, &[], scope, visible_names, folded_names,
                TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference)
                .into_iter().next().unwrap_or(ScalarType::Error)
        }
        ScalarExpression::EnumConstructor { enumeration, variant, arguments, span, .. } => {
            let Some((declaration, arm)) = program.enums.iter().find(|item| item.name == *enumeration).and_then(|item| item.variants.iter().find(|arm| arm.name == *variant).map(|arm| (item, arm))) else {
                diagnostics.push(diagnostic(program, "B0003", "unknown enum variant constructor", *span));
                return ScalarType::Error;
            };
            if arguments.len() != arm.payload.len() {
                diagnostics.push(diagnostic(program, "B0003", "enum constructor argument count does not match the variant payload", *span));
                return ScalarType::Error;
            }
            for (argument, expected) in arguments.iter().zip(arm.payload.iter()) {
                let actual = expression_type_expected(argument, expected, scope, visible_names, folded_names,
                    program, diagnostics, unsafe_context, overloads, inference);
                if !is_error_type(&actual) && !scalar_type_equal(&actual, expected) {
                    diagnostics.push(diagnostic(program, "B0003", "enum constructor argument type does not match the variant payload", expression_span(argument)));
                }
            }
            inference.record_member(expression, CheckedMember::Enum {
                enumeration: declaration.id.clone(), tag: arm.tag,
            });
            ScalarType::Enum(declaration.id.clone())
        }
        ScalarExpression::Assignment(assignment) => {
            let mut effects_scope = scope.clone();
            assignment_type(assignment, &mut effects_scope, visible_names, folded_names,
                program, diagnostics, unsafe_context, overloads, inference, true).0
        }
        ScalarExpression::ValueField { receiver, name, name_span, span, indices } => {
            if !matches!(receiver.as_ref(), ScalarExpression::Call { .. }) {
                diagnostics.push(diagnostic(program, "B0003", "field value receiver must be a call result", *span));
                return ScalarType::Error;
            }
            let ty = expression_type(
                receiver, scope, visible_names, folded_names,
                program, diagnostics, unsafe_context, overloads, inference,
            );
            if is_error_type(&ty) {
                return ScalarType::Error;
            }
            match checked_value_field(&ty, name, |id| program.structs.get(id.index).filter(|structure| &structure.id == id)) {
                Ok(field) => {
                    inference.record_value_field(expression, &field.id);
                    check_value_field_output_type(field.ty.clone(), *name_span, indices, scope, visible_names, folded_names,
                        TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference)
                }
                Err(message) => {
                    diagnostics.push(diagnostic(program, "B0003", message, *name_span));
                    ScalarType::Error
                }
            }
        }
        ScalarExpression::RawAddress { place, span } => {
            if is_independently_unaddressable_packed_field(place, program.structs.iter()) {
                diagnostics.push(diagnostic(program, "B0003", "a packed field has no independent address; borrow the backing value instead", *span));
                return ScalarType::Error;
            }
            if !unsafe_context {
                diagnostics.push(diagnostic(
                    program,
                    "B0012",
                    "raw address requires an unsafe block",
                    *span,
                ));
            }
            let ty = check_place_type(
                place,
                scope,
                program,
                diagnostics,
                overloads,
                inference,
                PlaceTypeMode::RawAddress,
            );
            inference.record_place_type(place, &ty);
            ScalarType::RawPointer(Box::new(ty))
        }
        ScalarExpression::CheckedAddress {
            mutability,
            place,
            span,
        } => checked_address_type(
            *mutability,
            place,
            *span,
            scope,
            program,
            diagnostics,
            overloads,
            inference,
        ),
        ScalarExpression::Dereference { place, span } => checked_dereference_type(
            place,
            *span,
            scope,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
        ScalarExpression::IndexedInvoke { span, .. } => {
            diagnostics.push(diagnostic(program, "B0003", "indexed invocation requires an exact prepared lexical callable array", *span));
            ScalarType::Error
        }
        ScalarExpression::IndexedRead { place, .. } => {
            projected_path_type(ProjectedAccess::read(unsafe_context), place, scope, program, diagnostics, overloads, inference)
        }
        ScalarExpression::IndexedCall { place, arguments, span } => {
            let callable = projected_path_type(ProjectedAccess::read(unsafe_context), place, scope, program, diagnostics, overloads, inference);
            inference.record_place_type(place, &callable);
            validate_indexed_callable_arguments(
                expression, &callable, arguments, *span, scope, visible_names, folded_names,
                TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference,
            )
        }
        ScalarExpression::StructLiteral { .. } => ScalarType::Error,
        ScalarExpression::ArrayLiteral { span, .. } => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                "array literal requires an array context",
                *span,
            ));
            ScalarType::Error
        }
        ScalarExpression::Name { name, span } if is_null_literal_name(name) => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                "null requires a pointer context",
                *span,
            ));
            ScalarType::Error
        }
        ScalarExpression::Contextual { ty, .. } => ty.clone(),
        ScalarExpression::Name { name, span } => scope.get(name).cloned().unwrap_or_else(|| {
            diagnostics.push(diagnostic(program, "B0001", "unknown name", *span));
            ScalarType::Error
        }),
        ScalarExpression::Member {
            receiver,
            name,
            enum_tag,
            name_span,
            span,
            ..
        } => match program
            .enums
            .iter()
            .find(|enumeration| enumeration.name == *receiver && enumeration.variants.iter().all(|variant| variant.payload.is_empty()))
        {
            Some(enumeration) => {
                if let Some(tag) = *enum_tag {
                    inference.record_member(
                        expression,
                        CheckedMember::Enum {
                            enumeration: enumeration.id.clone(),
                            tag,
                        },
                    );
                    ScalarType::Enum(enumeration.id.clone())
                } else {
                    diagnostics.push(diagnostic(
                        program,
                        "M0002",
                        "unknown enum variant",
                        *name_span,
                    ));
                    ScalarType::Error
                }
            }
            None => {
                let receiver_type = scope.get(receiver);
                let Some(field) =
                    member_field(receiver_type, name, *name_span, *span, program, diagnostics)
                else {
                    return ScalarType::Error;
                };
                inference.record_member(
                    expression,
                    if matches!(receiver_type, Some(ScalarType::Struct(_))) {
                        CheckedMember::DirectField(field.id.clone())
                    } else {
                        CheckedMember::RawPointerField(field.id.clone())
                    },
                );
                field.ty.clone()
            }
        },
        ScalarExpression::Integer { value, span } => {
            validate_integer_range_program(program, value, *span, diagnostics);
            ScalarType::I32
        }
        ScalarExpression::Float { .. } => ScalarType::Error,
        ScalarExpression::InvalidFloat { .. } => ScalarType::Error,
        ScalarExpression::InvalidInteger {
            span: _,
            error_span,
        } => {
            if error_span.is_some() {
                ScalarType::Error
            } else {
                ScalarType::I32
            }
        }
        ScalarExpression::Boolean { .. } => ScalarType::Bool,
        ScalarExpression::Char { .. } => ScalarType::Char,
        ScalarExpression::Utf8 { span, .. } => {
            diagnostics.push(diagnostic(
                program,
                "B0003",
                "string literal requires a std.utf8 context",
                *span,
            ));
            ScalarType::Error
        }
        ScalarExpression::Unary {
            operator,
            operand,
            span,
        } => {
            if matches!(operator, UnaryOperator::Negate) {
                if let ScalarExpression::Integer { value, .. } = operand.as_ref() {
                    let value = -value;
                    let diagnostics_before_range = diagnostics.len();
                    validate_integer_range_program(program, &value, *span, diagnostics);
                    if diagnostics.len() == diagnostics_before_range {
                        inference.record_folded_signed_integer_magnitude(operand);
                    }
                    return ScalarType::I32;
                }
            }
            let operand_type = expression_type(
                operand,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            match operator {
                UnaryOperator::LogicalNot => {
                    expect_type(
                        program,
                        &ScalarType::Bool,
                        &operand_type,
                        *span,
                        diagnostics,
                    );
                    ScalarType::Bool
                }
                UnaryOperator::BitwiseNot => {
                    expect_integer(program, &operand_type, *span, diagnostics);
                    operand_type
                }
                UnaryOperator::Negate => {
                    if !is_float_type(&operand_type) {
                        expect_integer(program, &operand_type, *span, diagnostics);
                    }
                    operand_type
                }
            }
        }
        ScalarExpression::Binary {
            operator,
            left,
            right,
            span,
        } => {
            if matches!(operator, BinaryOperator::IntegerMode(..)) {
                let (left_type, right_type) = check_integer_mode_operands(left, right, None, |operand, expected| {
                    if let Some(expected) = expected {
                        expression_type_expected(operand, expected, scope, visible_names, folded_names, program,
                            diagnostics, unsafe_context, overloads, inference)
                    } else {
                        expression_type(operand, scope, visible_names, folded_names, program,
                            diagnostics, unsafe_context, overloads, inference)
                    }
                });
                return integer_mode_result(left_type, right_type, || diagnostics.push(diagnostic(
                    program, "B0003", "arithmetic mode requires two operands of the same integer type", *span,
                )));
            }
            let literal_operands = float_literal_arithmetic_operands(operator, left, right, inference);
            if let Some(inferred) = infer_float_literal_arithmetic(literal_operands, left, right, |operand, expected| {
                if let Some(expected) = expected {
                    expression_type_expected(
                        operand, expected, scope, visible_names, folded_names, program, diagnostics, unsafe_context, overloads, inference,
                    )
                } else {
                    expression_type(
                        operand, scope, visible_names, folded_names, program, diagnostics, unsafe_context, overloads, inference,
                    )
                }
            }) {
                return inferred.unwrap_or_else(|()| {
                    diagnostics.push(diagnostic(
                        program, "B0003", "floating-point arithmetic requires a matching f32 or f64 context", *span,
                    ));
                    ScalarType::Error
                });
            }
            let comparison = matches!(
                operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterEqual
            );
            if comparison && (is_null_expression(left) || is_null_expression(right)) {
                return expression_type_expected(
                    expression,
                    &ScalarType::Bool,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            let (left_type, right_type) = if is_homogeneous_integer_operator(operator) || (is_float_arithmetic_operator(operator) && (is_integer_literal_operand(left) || is_integer_literal_operand(right))) {
                infer_homogeneous_integer_operands(left, right, |operand, expected| {
                    if let Some(expected) = expected {
                        expression_type_expected(
                            operand, expected, scope, visible_names, folded_names, program,
                            diagnostics, unsafe_context, overloads, inference,
                        )
                    } else {
                        expression_type(
                            operand, scope, visible_names, folded_names, program, diagnostics,
                            unsafe_context, overloads, inference,
                        )
                    }
                })
            } else {
                let left_type = expression_type(
                    left,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                let right_type = if comparison {
                    expression_type_expected(
                        right,
                        &left_type,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                } else {
                    expression_type(
                        right,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                };
                (left_type, right_type)
            };
            if is_error_type(&left_type) || is_error_type(&right_type) {
                return ScalarType::Error;
            }
            if let Some(result) = raw_pointer_binary_result(
                operator, &left_type, &right_type, unsafe_context, |code, message| {
                    diagnostics.push(diagnostic(program, code, message, *span));
                },
            ) {
                return result;
            }
            let comparison = matches!(
                operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterEqual
            );
            let boolean = matches!(operator, BinaryOperator::And | BinaryOperator::Or);
            let integer_operator = is_homogeneous_integer_operator(operator);
            if boolean {
                expect_type(program, &ScalarType::Bool, &left_type, *span, diagnostics);
                expect_type(program, &ScalarType::Bool, &right_type, *span, diagnostics);
                ScalarType::Bool
            } else if comparison {
                expect_type(program, &left_type, &right_type, *span, diagnostics);
                ScalarType::Bool
            } else if integer_operator {
                expect_integer(program, &left_type, *span, diagnostics);
                expect_integer(program, &right_type, *span, diagnostics);
                expect_type(program, &left_type, &right_type, *span, diagnostics);
                left_type
            } else {
                let required = required_binary_arithmetic_type(None, &left_type);
                if let Some(required) = required {
                    expect_type(program, required, &left_type, *span, diagnostics);
                }
                expect_type(program, &left_type, &right_type, *span, diagnostics);
                required.cloned().unwrap_or(left_type)
            }
        }
        ScalarExpression::Call {
            receiver,
            name,
            name_span,
            arguments,
            span,
            type_arguments,
            ..
        } => {
            if receiver.as_deref() == Some("core") && name == "this_artifact_id" {
                if !arguments.is_empty() {
                    diagnostics.push(diagnostic(
                        program,
                        "B0004",
                        "call argument arity does not match callable type",
                        *span,
                    ));
                    return ScalarType::Error;
                }
                let result = ScalarType::ArtifactId;
                inference.record_core_call_signature(expression, Vec::new(), &result, *span);
                return result;
            }
            if receiver.as_deref() == Some("core") && name == "declare_artifact" {
                if arguments.len() != 1 {
                    diagnostics.push(diagnostic(
                        program,
                        "B0004",
                        "call argument arity does not match callable type",
                        *span,
                    ));
                    return ScalarType::Error;
                }
                let Some(utf8_id) = program.local_utf8_id() else {
                    diagnostics.push(diagnostic(
                        program,
                        "B0003",
                        "std.utf8 is unavailable",
                        *span,
                    ));
                    return ScalarType::Error;
                };
                let expected = ScalarType::Struct(utf8_id.clone());
                let diagnostics_before_argument = diagnostics.len();
                let actual = expression_type_expected(
                    &arguments[0],
                    &expected,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                expect_type(program, &expected, &actual, *span, diagnostics);
                if is_error_type(&actual) || diagnostics.len() != diagnostics_before_argument {
                    return ScalarType::Error;
                }
                let result = ScalarType::ArtifactId;
                inference.record_core_call_signature(expression, vec![expected], &result, *span);
                return result;
            }
            if let Some(ty) = type_core_free_all(expression, scope, visible_names, folded_names,
                TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference)
            {
                return ty;
            }
            if let Some(ty) = type_core_region_memory(expression, scope, visible_names, folded_names,
                TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference)
            {
                return ty;
            }
            if receiver.as_deref() == Some("core")
                && matches!(
                    name.as_str(),
                    "alloc" | "free" | "invalidate" | "rebind" | "array_len" | "system_panic"
                )
            {
                return type_core_memory(
                    expression,
                    name,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if let Some(ty) = type_core_layout_query(expression, TailConditionalTyping::Program(program), diagnostics, inference) {
                return ty;
            }
            if let Some(ty) = type_core_float_rounding(expression, None, scope, visible_names, folded_names,
                TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference)
            {
                return ty;
            }
            if receiver.as_deref() == Some("core")
                && CoreOperationId::from_name(name).and_then(CoreOperationId::integer_arithmetic).is_some()
            {
                return type_core_integer_arithmetic(expression, name, type_arguments, arguments, *span,
                    scope, visible_names, folded_names, TailConditionalTyping::Program(program),
                    diagnostics, unsafe_context, overloads, inference);
            }
            if receiver.as_deref() == Some("core")
                && matches!(name.as_str(), "int_trunc" | "int_extend")
            {
                return type_core_int_conversion(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core")
                && matches!(
                    name.as_str(),
                    "uint_to_float"
                        | "sint_to_float"
                        | "float_to_sint_trunc"
                        | "float_to_uint_trunc"
                        | "float_trunc"
                        | "float_extend"
                )
            {
                return type_core_float_conversion(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core") && name == "bitcast" {
                return type_core_bitcast(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core") && matches!(name.as_str(), "offset" | "load" | "store") {
                return type_core_raw_memory(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if receiver.as_deref() == Some("core") && name == "pointer_cast" {
                return type_core_pointer_cast(
                    expression,
                    name,
                    type_arguments,
                    arguments,
                    *span,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
            }
            if let Some(receiver_type) = receiver.as_ref().and_then(|binding| scope.get(binding)) {
                if matches!(receiver_type, ScalarType::Struct(_)) {
                    let Some(field) = resolved_struct_field(receiver_type, name, &program.structs)
                    else {
                        diagnostics.push(diagnostic(
                            program,
                            "B0001",
                            "unknown callable field",
                            *name_span,
                        ));
                        return ScalarType::Error;
                    };
                    let ScalarType::Callable {
                        outputs,
                        parameters,
                    } = &field.ty
                    else {
                        diagnostics.push(diagnostic(
                            program,
                            "B0003",
                            "struct field is not callable",
                            *name_span,
                        ));
                        return ScalarType::Error;
                    };
                    if !type_arguments.is_empty() || arguments.len() != parameters.len() {
                        diagnostics.push(diagnostic(
                            program,
                            "B0004",
                            "call argument arity does not match callable type",
                            *span,
                        ));
                        return ScalarType::Error;
                    }
                    let diagnostics_before_arguments = diagnostics.len();
                    let mut error_argument = false;
                    for (argument, parameter) in arguments.iter().zip(parameters) {
                        let actual = expression_type_expected(
                            argument,
                            parameter,
                            scope,
                            visible_names,
                            folded_names,
                            program,
                            diagnostics,
                            unsafe_context,
                            overloads,
                            inference,
                        );
                        expect_type(
                            program,
                            parameter,
                            &actual,
                            expression_span(argument),
                            diagnostics,
                        );
                        error_argument |= is_error_type(&actual);
                    }
                    return if error_argument {
                        ScalarType::Error
                    } else {
                        if diagnostics.len() == diagnostics_before_arguments {
                            inference.record_call_signature(expression, parameters, outputs, None);
                        }
                        scalar_call_result(outputs)
                    };
                }
            }
            if let Some(overload) = receiver
                .is_none()
                .then(|| overloads.first(&program.source, name))
                .flatten()
            {
                let diagnostics_before_arguments = diagnostics.len();
                let argument_types = inference.without_checked_occurrences(|inference| {
                    arguments
                        .iter()
                        .map(|argument| {
                            expression_type(
                                argument,
                                scope,
                                visible_names,
                                folded_names,
                                program,
                                diagnostics,
                                unsafe_context,
                                overloads,
                                inference,
                            )
                        })
                        .collect()
                });
                let overload_arguments = arguments
                    .iter()
                    .zip(&argument_types)
                    .map(|(argument, actual)| overload_argument_from_actual(argument, actual))
                    .collect::<Vec<_>>();
                let (callable, selection) =
                    match inference.resolve_contextual_overload(expression, overload, &overload_arguments, None) {
                        Ok(resolved) => resolved,
                        Err(message) => {
                            diagnostics.push(diagnostic(program, "B0004", message, *name_span));
                            return ScalarType::Error;
                        }
                    };
                let ScalarType::Callable {
                    outputs,
                    parameters,
                } = callable
                else {
                    unreachable!("overload arms are callable")
                };
                for (argument, parameter) in arguments.iter().zip(&parameters) {
                    let actual = expression_type_expected(
                        argument,
                        parameter,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    );
                    expect_type(
                        program,
                        parameter,
                        &actual,
                        expression_span(argument),
                        diagnostics,
                    );
                }
                if diagnostics.len() == diagnostics_before_arguments {
                    inference.record_call_signature(
                        expression,
                        &parameters,
                        &outputs,
                        Some((selection, overload.origin)),
                    );
                }
                return scalar_call_result(&outputs);
            }
            let lookup_name = receiver
                .as_ref()
                .map_or_else(|| name.clone(), |receiver| format!("{receiver}.{name}"));
            let callable = scope.get(&lookup_name).cloned().or_else(|| {
                overloads
                    .extern_member(receiver.as_deref(), name)
                    .map(|member| member.signature.clone())
            });
            let unsafe_callable = overloads
                .extern_member(receiver.as_deref(), name)
                .is_some_and(|member| member.any_unsafe);
            let Some(callable) = callable else {
                diagnostics.push(diagnostic(program, "B0001", "unknown callable name", *span));
                return ScalarType::Error;
            };
            let extern_callable = overloads.extern_member(receiver.as_deref(), name).is_some();
            if extern_callable && !type_arguments.is_empty() {
                diagnostics.push(diagnostic(
                    program,
                    "B0004",
                    "generic argument arity does not match callable declaration",
                    *span,
                ));
                return ScalarType::Error;
            }
            let generic_parameters = (receiver.is_none()).then(|| overloads.generics(name));
            let callable = if let Some(Some(generic_parameters)) = generic_parameters {
                let Some(callable) =
                    substitute_generic_callable(&callable, generic_parameters, type_arguments)
                else {
                    diagnostics.push(diagnostic(
                        program,
                        "B0004",
                        "generic argument arity does not match callable declaration",
                        *span,
                    ));
                    return ScalarType::Error;
                };
                callable
            } else {
                callable
            };
            let ScalarType::Callable {
                outputs,
                parameters,
            } = callable
            else {
                diagnostics.push(diagnostic(program, "B0001", "unknown callable name", *span));
                return ScalarType::Error;
            };
            let diagnostics_before_arguments = diagnostics.len();
            if arguments.len() != parameters.len() {
                diagnostics.push(diagnostic(
                    program,
                    "B0004",
                    "call argument arity does not match callable type",
                    *span,
                ));
            }
            let mut error_argument = false;
            for (argument, parameter) in arguments.iter().zip(&parameters) {
                let actual = expression_type_expected(
                    argument,
                    parameter,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                let fixed_copy = !unsafe_callable && parameters.len() == 1 && type_arguments.is_empty()
                    && matches!(argument, ScalarExpression::Name { .. })
                    && super::fixed_copy_owning_signature(&parameters, &outputs)
                    && super::fixed_copy_to_runtime(parameter, &actual).is_some();
                if !fixed_copy {
                    expect_type(program, parameter, &actual, *span, diagnostics);
                }
                error_argument |= is_error_type(&actual);
            }
            if unsafe_callable && !unsafe_context {
                diagnostics.push(diagnostic(
                    program,
                    "B0012",
                    "unsafe extern call requires an unsafe block",
                    *span,
                ));
            }
            if error_argument {
                ScalarType::Error
            } else {
                if diagnostics.len() == diagnostics_before_arguments {
                    inference.record_call_signature(expression, &parameters, &outputs, None);
                }
                scalar_call_result(&outputs)
            }
        }
        ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            span,
        } => {
            let condition_type = expression_type(
                condition,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            if !is_error_type(&condition_type)
                && !scalar_type_equal(&condition_type, &ScalarType::Bool)
            {
                diagnostics.push(diagnostic(
                    program,
                    "B0005",
                    "conditional expression requires bool",
                    *span,
                ));
            }
            let then_contextual = is_contextual_float_arm(then_branch, inference);
            let else_contextual = is_contextual_float_arm(else_branch, inference);
            let mut check_arm = |branch: &ScalarBlock, expected: Option<&ScalarType>| {
                if let Some(expected) = expected {
                    block_type_expected(
                        branch,
                        expected,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                } else {
                    block_type(
                        branch,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                }
            };
            let (then_type, else_type) = if then_contextual && !else_contextual {
                let other = check_arm(else_branch, None);
                (check_arm(then_branch, is_float_type(&other).then_some(&other)), other)
            } else {
                let other = check_arm(then_branch, None);
                let expected = (else_contextual && is_float_type(&other)).then_some(&other);
                let contextual = check_arm(else_branch, expected);
                (other, contextual)
            };
            if !is_error_type(&condition_type)
                && !is_error_type(&then_type)
                && !is_error_type(&else_type)
                && !scalar_type_equal(&then_type, &else_type)
            {
                diagnostics.push(diagnostic(
                    program,
                    "B0006",
                    "conditional branches must have equal types",
                    *span,
                ));
            }
            if is_error_type(&condition_type) || is_error_type(&then_type) {
                ScalarType::Error
            } else if is_error_type(&else_type) {
                ScalarType::Error
            } else {
                then_type
            }
        }
        ScalarExpression::UnitIf {
            condition,
            then_branch,
            ..
        } => {
            let condition_type = expression_type(
                condition,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            expect_type(
                program,
                &ScalarType::Bool,
                &condition_type,
                expression_span(condition),
                diagnostics,
            );
            block_type(
                then_branch,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            ScalarType::Unit
        }
        ScalarExpression::Block(block) => block_type(
            block,
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        ),
    }
}

fn expect_type(
    program: &ScalarProgramTyping<'_>,
    expected: &ScalarType,
    actual: &ScalarType,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if !is_error_type(expected) && !is_error_type(actual) && !scalar_type_equal(expected, actual) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            "expression type does not match expected type",
            span,
        ));
    }
}

fn expect_integer(
    program: &ScalarProgramTyping<'_>,
    actual: &ScalarType,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if !is_error_type(actual) && !is_integer_type(actual) {
        diagnostics.push(diagnostic(
            program,
            "B0003",
            "integer operation requires integer operands",
            span,
        ));
    }
}

fn validate_indexed_callable_arguments(
    expression: &ScalarExpression,
    callable: &ScalarType,
    arguments: &[ScalarExpression],
    span: ByteSpan,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ScalarType::Callable { parameters, outputs } = callable else {
        if !is_error_type(callable) {
            diagnostics.push(typing.diagnostic("B0003", "indexed value is not callable", span));
        }
        return ScalarType::Error;
    };
    if arguments.len() != parameters.len() {
        diagnostics.push(typing.diagnostic("B0004", "indexed call argument arity differs from its type", span));
        return ScalarType::Error;
    }
    let initial_diagnostics = diagnostics.len();
    for (argument, parameter) in arguments.iter().zip(parameters) {
        let ty = typing.expression_type(
            argument, Some(parameter), scope, visible_names, folded_names, diagnostics,
            unsafe_context, overloads, inference,
        );
        typing.expect_type(parameter, &ty, expression_span(argument), diagnostics);
    }
    if diagnostics.len() != initial_diagnostics {
        return ScalarType::Error;
    }
    inference.record_call_signature(expression, parameters, outputs, None);
    scalar_call_result(outputs)
}

fn constant_unsigned_extent_block(block: &ScalarBlock) -> Option<u64> {
    // The single final output is also stored in items. Reject preceding
    // statements rather than treating them as irrelevant to constant evaluation.
    let ([_], [ScalarBlockItem::Expression(expression)], [false]) =
        (&block.final_output_values[..], &block.items[..], &block.terminated_items[..])
    else {
        return None;
    };
    constant_unsigned_extent(expression)
}

fn constant_extent_condition(expression: &ScalarExpression) -> Option<bool> {
    match expression {
        ScalarExpression::Boolean { value, .. } => Some(*value),
        ScalarExpression::Unary { operator: UnaryOperator::LogicalNot, operand, .. } => {
            constant_extent_condition(operand).map(|value| !value)
        }
        ScalarExpression::Binary { operator: BinaryOperator::And, left, right, .. } => {
            if constant_extent_condition(left)? { constant_extent_condition(right) } else { Some(false) }
        }
        ScalarExpression::Binary { operator: BinaryOperator::Or, left, right, .. } => {
            if constant_extent_condition(left)? { Some(true) } else { constant_extent_condition(right) }
        }
        _ => None,
    }
}

/// Derive fixed extent from total u64 arithmetic over authored constants.
/// Exceeding a regular operation's valid domain is never fixed evidence;
/// do not execute a callable or infer that a source identifier is constant.
fn constant_unsigned_extent(expression: &ScalarExpression) -> Option<u64> {
    match expression {
        ScalarExpression::Integer { value, .. } => u64::try_from(value.clone()).ok(),
        ScalarExpression::If { condition, then_branch, else_branch, .. } => {
            let branch = if constant_extent_condition(condition)? { then_branch } else { else_branch };
            constant_unsigned_extent_block(branch)
        }
        ScalarExpression::Binary { operator, left, right, .. } => {
            let left = constant_unsigned_extent(left)?;
            let right = constant_unsigned_extent(right)?;
            match operator {
                BinaryOperator::Add => left.checked_add(right),
                BinaryOperator::Subtract => left.checked_sub(right),
                BinaryOperator::Multiply => left.checked_mul(right),
                BinaryOperator::Divide => left.checked_div(right),
                BinaryOperator::Remainder => left.checked_rem(right),
                BinaryOperator::BitAnd => Some(left & right),
                BinaryOperator::BitOr => Some(left | right),
                BinaryOperator::BitXor => Some(left ^ right),
                BinaryOperator::ShiftLeft => left.checked_shl(u32::try_from(right).ok()?),
                BinaryOperator::ShiftRight => left.checked_shr(u32::try_from(right).ok()?),
                _ => None,
            }
        }
        ScalarExpression::Unary { operator: UnaryOperator::BitwiseNot, operand, .. } => {
            constant_unsigned_extent(operand).map(|bits| !bits)
        }
        _ => None,
    }
}

fn check_generated_array(
    factory: &ScalarExpression,
    count: &ScalarExpression,
    span: ByteSpan,
    expected: Option<&ScalarType>,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    typing: TailConditionalTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let Some((element, exact)) = expected.and_then(|array| match array {
        ScalarType::Array { element, length, .. } => Some((element, Some(*length))),
        ScalarType::RuntimeArray { element, .. } => Some((element, None)),
        _ => None,
    }) else {
        diagnostics.push(typing.diagnostic(
            "B0003", "generated array requires an element type context", span,
        ));
        return ScalarType::Error;
    };
    let signature = ScalarType::Callable {
        parameters: vec![ScalarType::U64],
        outputs: ScalarOutputSequence {
            outputs: vec![ScalarOutput { ty: element.as_ref().clone(), span }],
            span,
        },
    };
    let factory_type = typing.expression_type(
        factory, Some(&signature), scope, visible_names, folded_names,
        diagnostics, unsafe_context, overloads, inference,
    );
    typing.expect_type(&signature, &factory_type, expression_span(factory), diagnostics);
    let count_type = typing.expression_type(
        count, Some(&ScalarType::U64), scope, visible_names, folded_names,
        diagnostics, unsafe_context, overloads, inference,
    );
    let length_span = expression_span(count);
    typing.expect_type(&ScalarType::U64, &count_type, length_span, diagnostics);
    let fixed = constant_unsigned_extent(count);
    if exact.is_some_and(|required| fixed != Some(required)) {
        diagnostics.push(typing.diagnostic(
            "B0003", "generated extent does not match the fixed array receiver", length_span,
        ));
        return ScalarType::Error;
    }
    match fixed {
        Some(length) => ScalarType::Array { element: element.clone(), length, length_span, span },
        None => ScalarType::RuntimeArray { element: element.clone(), span },
    }
}

fn expression_type_expected(
    expression: &ScalarExpression,
    expected: &ScalarType,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    let ty = check_expression_type_expected(
        expression,
        expected,
        scope,
        visible_names,
        folded_names,
        program,
        diagnostics,
        unsafe_context,
        overloads,
        inference,
    );
    inference.record_expression_type(expression, &ty, true);
    ty
}

fn check_expression_type_expected(
    expression: &ScalarExpression,
    expected: &ScalarType,
    scope: &BTreeMap<String, ScalarType>,
    visible_names: &BTreeSet<String>,
    folded_names: &BTreeMap<String, (String, ByteSpan)>,
    program: &ScalarProgramTyping<'_>,
    diagnostics: &mut Vec<super::Diagnostic>,
    unsafe_context: bool,
    overloads: &ScalarTypingView<'_>,
    inference: &mut ScalarInferenceBuilder<'_>,
) -> ScalarType {
    if let ScalarExpression::GeneratedArray { factory, count, span } = expression {
        return check_generated_array(
            factory, count, *span, Some(expected), scope, visible_names, folded_names,
            TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference,
        );
    }
    if let ScalarExpression::CallableLiteral(literal) = expression {
        return check_callable_literal(
            literal, Some(expected), scope, visible_names, folded_names, TailConditionalTyping::Program(program),
            diagnostics, overloads, inference,
        );
    }

    if let ScalarExpression::Match { .. } = expression {
            return assignment_match_types(expression, &[Some(expected.clone())], scope, visible_names, folded_names,
                TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference)
                .into_iter().next().unwrap_or(ScalarType::Error);
    }

    if is_error_type(expected) {
        return ScalarType::Error;
    }
    if matches!(expression, ScalarExpression::Utf8 { .. })
        && matches!(expected, ScalarType::Struct(id) if program.local_utf8_id() == Some(id))
    {
        return expected.clone();
    }
    if let Some(ty) = type_core_float_rounding(expression, Some(expected), scope, visible_names, folded_names,
        TailConditionalTyping::Program(program), diagnostics, unsafe_context, overloads, inference)
    {
        return ty;
    }
    if let ScalarExpression::Call {
        receiver: None,
        name,
        name_span,
        type_arguments,
        arguments,
        ..
    } = expression
    {
        if let Some(overload) = overloads.first(&program.source, name) {
            if let Some(type_argument) = type_arguments.first() {
                diagnostics.push(diagnostic(
                    program,
                    "B0004",
                    "overload calls do not accept explicit type arguments",
                    type_argument.span,
                ));
                return ScalarType::Error;
            }
            let diagnostics_before_arguments = diagnostics.len();
            let argument_types = inference.without_checked_occurrences(|inference| {
                arguments
                    .iter()
                    .map(|argument| {
                        expression_type(
                            argument,
                            scope,
                            visible_names,
                            folded_names,
                            program,
                            diagnostics,
                            unsafe_context,
                            overloads,
                            inference,
                        )
                    })
                    .collect()
            });
            let overload_arguments = arguments
                .iter()
                .zip(&argument_types)
                .map(|(argument, actual)| overload_argument_from_actual(argument, actual))
                .collect::<Vec<_>>();
            let (callable, selection) =
                match inference.resolve_contextual_overload(expression, overload, &overload_arguments, Some(expected)) {
                    Ok(resolved) => resolved,
                    Err(message) => {
                        diagnostics.push(diagnostic(program, "B0004", message, *name_span));
                        return ScalarType::Error;
                    }
                };
            let ScalarType::Callable {
                outputs,
                parameters,
            } = callable
            else {
                unreachable!("overload arms are callable")
            };
            for (argument, parameter) in arguments.iter().zip(&parameters) {
                let actual = expression_type_expected(
                    argument,
                    parameter,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                expect_type(
                    program,
                    parameter,
                    &actual,
                    expression_span(argument),
                    diagnostics,
                );
            }
            if diagnostics.len() == diagnostics_before_arguments {
                inference.record_call_signature(
                    expression,
                    &parameters,
                    &outputs,
                    Some((selection, overload.origin)),
                );
            }
            return scalar_call_result(&outputs);
        }
    }
    if let ScalarExpression::Unary {
        operator,
        operand,
        span,
    } = expression
    {
        if matches!(operator, UnaryOperator::Negate) {
            if let ScalarExpression::Integer { value, .. } = operand.as_ref() {
                let value = -value;
                if is_integer_type(expected) {
                    let diagnostics_before_range = diagnostics.len();
                    validate_integer_range_for_type_program(
                        program,
                        &value,
                        *span,
                        expected,
                        diagnostics,
                    );
                    if diagnostics.len() == diagnostics_before_range {
                        inference.record_folded_signed_integer_magnitude(operand);
                    }
                    return expected.clone();
                }
            }
        }
        let operand_type = expression_type_expected(
            operand,
            if matches!(operator, UnaryOperator::LogicalNot) {
                &ScalarType::Bool
            } else {
                expected
            },
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        );
        match operator {
            UnaryOperator::LogicalNot => {
                expect_type(
                    program,
                    &ScalarType::Bool,
                    &operand_type,
                    *span,
                    diagnostics,
                );
                ScalarType::Bool
            }
            UnaryOperator::BitwiseNot => {
                expect_integer(program, &operand_type, *span, diagnostics);
                expect_type(program, expected, &operand_type, *span, diagnostics);
                operand_type
            }
            UnaryOperator::Negate => {
                if !is_float_type(&operand_type) {
                    expect_integer(program, &operand_type, *span, diagnostics);
                }
                expect_type(program, expected, &operand_type, *span, diagnostics);
                operand_type
            }
        }
    } else {
        if let ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            span,
        } = expression
        {
            let condition_type = expression_type(
                condition,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            if !is_error_type(&condition_type)
                && !scalar_type_equal(&condition_type, &ScalarType::Bool)
            {
                diagnostics.push(diagnostic(
                    program,
                    "B0005",
                    "conditional expression requires bool",
                    *span,
                ));
            }
            let then_type = block_type_expected(
                then_branch,
                expected,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            let else_type = block_type_expected(
                else_branch,
                expected,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
            if let Some(joined) = runtime_array_join(Some(expected), &then_type, &else_type) {
                return joined;
            }
            if !is_error_type(&then_type)
                && !is_error_type(&else_type)
                && !scalar_type_equal(&then_type, &else_type)
            {
                diagnostics.push(diagnostic(
                    program,
                    "B0006",
                    "conditional branches must have equal types",
                    *span,
                ));
            }
            return then_type;
        }
        if matches!(expression, ScalarExpression::Name { name, .. } if is_null_literal_name(name))
            && matches!(
                expected,
                ScalarType::RawPointer(_) | ScalarType::CheckedReference { .. }
            )
        {
            return expected.clone();
        }
        if matches!(expression, ScalarExpression::Integer { .. })
            && matches!(
                expected,
                ScalarType::I8
                    | ScalarType::I16
                    | ScalarType::I32
                    | ScalarType::I64
                    | ScalarType::I128
                    | ScalarType::U8
                    | ScalarType::U16
                    | ScalarType::U32
                    | ScalarType::U64
                    | ScalarType::U128
            )
        {
            if let ScalarExpression::Integer { value, span } = expression {
                validate_integer_range_for_type_program(
                    program,
                    value,
                    *span,
                    expected,
                    diagnostics,
                );
            }
            return expected.clone();
        }
        if matches!(expression, ScalarExpression::Float { .. })
            && matches!(expected, ScalarType::F32 | ScalarType::F64)
        {
            if let ScalarExpression::Float { value, span, .. } = expression {
                if *expected == ScalarType::F32 && !(*value as f32).is_finite() {
                    diagnostics.push(diagnostic(
                        program,
                        "B0010",
                        "floating-point literal is outside the f32 range",
                        *span,
                    ));
                    return ScalarType::Error;
                }
            }
            return expected.clone();
        }
        if let ScalarExpression::Block(block) = expression {
            return block_type_expected(
                block,
                expected,
                scope,
                visible_names,
                folded_names,
                program,
                diagnostics,
                unsafe_context,
                overloads,
                inference,
            );
        }
        if let ScalarExpression::Binary {
            operator,
            left,
            right,
            span,
        } = expression
        {
            if matches!(operator, BinaryOperator::IntegerMode(..)) {
                let (left_type, right_type) = check_integer_mode_operands(left, right, Some(expected), |operand, expected| {
                    if let Some(expected) = expected {
                        expression_type_expected(operand, expected, scope, visible_names, folded_names, program,
                            diagnostics, unsafe_context, overloads, inference)
                    } else {
                        expression_type(operand, scope, visible_names, folded_names, program,
                            diagnostics, unsafe_context, overloads, inference)
                    }
                });
                return integer_mode_result(left_type, right_type, || diagnostics.push(diagnostic(
                    program, "B0003", "arithmetic mode requires two operands of the same integer type", *span,
                )));
            }
            let comparison = matches!(
                operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterEqual
            );
            let boolean = matches!(operator, BinaryOperator::And | BinaryOperator::Or);
            let arithmetic_context = matches!(
                expected,
                ScalarType::I8
                    | ScalarType::I16
                    | ScalarType::I32
                    | ScalarType::I64
                    | ScalarType::I128
                    | ScalarType::U8
                    | ScalarType::U16
                    | ScalarType::U32
                    | ScalarType::U64
                    | ScalarType::U128
                    | ScalarType::F32
                    | ScalarType::F64
            );
            let integer_operator = is_homogeneous_integer_operator(operator);
            let bool_context = ScalarType::Bool;
            let (left_type, right_type) = if comparison && is_null_expression(left) {
                let right_type = expression_type(
                    right,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                let left_type = expression_type_expected(
                    left,
                    &right_type,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                (left_type, right_type)
            } else if comparison && matches!(left.as_ref(), ScalarExpression::Float { .. }) {
                let right_type = expression_type(
                    right,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                let left_type = expression_type_expected(
                    left,
                    &right_type,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                (left_type, right_type)
            } else if comparison && matches!(right.as_ref(), ScalarExpression::Float { .. }) {
                let left_type = expression_type(
                    left,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                let right_type = expression_type_expected(
                    right,
                    &left_type,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                (left_type, right_type)
            } else {
                let left_type = if boolean {
                    expression_type_expected(
                        left,
                        &bool_context,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                } else if comparison {
                    expression_type(
                        left,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                } else {
                    expression_type_expected(
                        left,
                        expected,
                        scope,
                        visible_names,
                        folded_names,
                        program,
                        diagnostics,
                        unsafe_context,
                        overloads,
                        inference,
                    )
                };
                let right_type = expression_type_expected(
                    right,
                    if boolean {
                        &bool_context
                    } else if comparison {
                        &left_type
                    } else {
                        expected
                    },
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                (left_type, right_type)
            };
            if boolean {
                expect_type(program, &bool_context, &left_type, *span, diagnostics);
                expect_type(program, &bool_context, &right_type, *span, diagnostics);
                return ScalarType::Bool;
            }
            if is_error_type(&left_type) || is_error_type(&right_type) {
                return ScalarType::Error;
            }
            if let Some(result) = raw_pointer_binary_result(
                operator, &left_type, &right_type, unsafe_context, |code, message| {
                    diagnostics.push(diagnostic(program, code, message, *span));
                },
            ) {
                return result;
            }
            if comparison {
                expect_type(program, &left_type, &right_type, *span, diagnostics);
                return ScalarType::Bool;
            }
            if integer_operator {
                expect_integer(program, &left_type, *span, diagnostics);
                expect_integer(program, &right_type, *span, diagnostics);
                expect_type(program, &left_type, &right_type, *span, diagnostics);
                return left_type;
            }
            let required = required_binary_arithmetic_type(arithmetic_context.then_some(expected), &left_type);
            if let Some(required) = required {
                expect_type(program, required, &left_type, *span, diagnostics);
            }
            expect_type(program, &left_type, &right_type, *span, diagnostics);
            return required.cloned().unwrap_or(left_type);
        }
        if let ScalarExpression::ArrayLiteral { elements, span } = expression {
            let literal = array_literal_type(expected, elements.len(), *span);
            let Some(ScalarType::Array { element, length, .. }) = literal.as_ref() else {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "array literal requires an array context",
                    *span,
                ));
                return ScalarType::Error;
            };
            if elements.len() as u64 != *length {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "array literal element count does not match fixed array length",
                    *span,
                ));
            }
            for value in elements {
                let actual = expression_type_expected(
                    value,
                    element,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                expect_type(
                    program,
                    element,
                    &actual,
                    expression_span(value),
                    diagnostics,
                );
            }
            return literal.expect("validated array literal type");
        }
        if let ScalarExpression::StructLiteral { fields, span } = expression {
            let ScalarType::Struct(id) = expected else {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "struct literal requires a struct context",
                    *span,
                ));
                return ScalarType::Error;
            };
            let Some(structure) = program
                .structs
                .get(id.index)
                .filter(|structure| structure.id == *id)
            else {
                diagnostics.push(diagnostic(program, "B0003", "invalid struct type", *span));
                return ScalarType::Error;
            };
            let mut seen = BTreeSet::new();
            let mut initialized = BTreeSet::new();
            for field in fields {
                if !seen.insert(field.name.clone()) {
                    diagnostics.push(diagnostic(
                        program,
                        "B0002",
                        "duplicate struct literal field",
                        field.name_span,
                    ));
                    continue;
                }
                let Some(declared) = structure.fields.iter().find(|item| item.name == field.name)
                else {
                    diagnostics.push(diagnostic(
                        program,
                        "M0002",
                        "unknown struct field",
                        field.name_span,
                    ));
                    continue;
                };
                initialized.insert(field.name.clone());
                TailConditionalTyping::Program(program).validate_array_allocator_selection(
                    &declared.ty, false, field.allocator.as_ref(), scope, diagnostics, inference,
                );
                let actual = expression_type_expected(
                    &field.value,
                    &declared.ty,
                    scope,
                    visible_names,
                    folded_names,
                    program,
                    diagnostics,
                    unsafe_context,
                    overloads,
                    inference,
                );
                expect_type(program, &declared.ty, &actual, field.span, diagnostics);
            }
            if initialized.len() != structure.fields.len() {
                diagnostics.push(diagnostic(
                    program,
                    "B0003",
                    "struct literal must initialize every field",
                    *span,
                ));
            }
            return expected.clone();
        }
        expression_type(
            expression,
            scope,
            visible_names,
            folded_names,
            program,
            diagnostics,
            unsafe_context,
            overloads,
            inference,
        )
    }
}

pub(super) fn is_null_literal_name(name: &str) -> bool {
    name == "null"
}

fn is_null_expression(expression: &ScalarExpression) -> bool {
    match expression {
        ScalarExpression::Name { name, .. } => is_null_literal_name(name),
        ScalarExpression::If {
            then_branch,
            else_branch,
            ..
        } => is_null_block(then_branch) && is_null_block(else_branch),
        ScalarExpression::Block(block) => is_null_block(block),
        _ => false,
    }
}

fn is_null_block(block: &ScalarBlock) -> bool {
    match (block.items.last(), block.terminated_items.last()) {
        (Some(ScalarBlockItem::Expression(expression)), Some(false)) => {
            is_null_expression(expression)
        }
        _ => false,
    }
}

fn member_field<'a>(
    receiver: Option<&ScalarType>,
    name: &str,
    name_span: ByteSpan,
    span: ByteSpan,
    program: &ScalarProgramTyping<'a>,
    diagnostics: &mut Vec<super::Diagnostic>,
) -> Option<&'a ScalarStructField> {
    let Some(receiver) = receiver else {
        diagnostics.push(diagnostic(program, "B0001", "unknown name", span));
        return None;
    };
    let structure = match receiver {
        ScalarType::Struct(id) => program.structs.get(id.index),
        ScalarType::RawPointer(inner) => match inner.as_ref() {
            ScalarType::Struct(id) => program.structs.get(id.index),
            _ => None,
        },
        _ => None,
    };
    let Some(structure) = structure else {
        diagnostics.push(diagnostic(program, "B0001", "unknown field", name_span));
        return None;
    };
    let Some(field) = structure.fields.iter().find(|field| field.name == name) else {
        diagnostics.push(diagnostic(program, "B0001", "unknown field", name_span));
        return None;
    };
    Some(field)
}

fn validate_integer_range(
    module: &ScalarModuleTyping<'_>,
    value: &BigInt,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if value > &BigInt::from(i32::MAX) {
        diagnostics.push(module_diagnostic(
            module,
            "B0010",
            "integer literal is outside the resolved target type range",
            span,
        ));
    }
}

fn validate_integer_range_for_type(
    module: &ScalarModuleTyping<'_>,
    value: &BigInt,
    span: ByteSpan,
    ty: &ScalarType,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    let (minimum, maximum) = match ty {
        ScalarType::I8 => (BigInt::from(i8::MIN), BigInt::from(i8::MAX)),
        ScalarType::I16 => (BigInt::from(i16::MIN), BigInt::from(i16::MAX)),
        ScalarType::I32 => (BigInt::from(i32::MIN), BigInt::from(i32::MAX)),
        ScalarType::I64 => (BigInt::from(i64::MIN), BigInt::from(i64::MAX)),
        ScalarType::I128 => (BigInt::from(i128::MIN), BigInt::from(i128::MAX)),
        ScalarType::U8 => (BigInt::from(0), BigInt::from(u8::MAX)),
        ScalarType::U16 => (BigInt::from(0), BigInt::from(u16::MAX)),
        ScalarType::U32 => (BigInt::from(0), BigInt::from(u32::MAX)),
        ScalarType::U64 => (BigInt::from(0), BigInt::from(u64::MAX)),
        ScalarType::U128 => (BigInt::from(0), BigInt::from(u128::MAX)),
        _ => return,
    };
    if value < &minimum || value > &maximum {
        diagnostics.push(module_diagnostic(
            module,
            "B0010",
            "integer literal is outside the resolved target type range",
            span,
        ));
    }
}

fn validate_integer_range_program(
    program: &ScalarProgramTyping<'_>,
    value: &BigInt,
    span: ByteSpan,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    if value > &BigInt::from(i32::MAX) {
        diagnostics.push(diagnostic(
            program,
            "B0010",
            "integer literal is outside the resolved target type range",
            span,
        ));
    }
}

fn validate_integer_range_for_type_program(
    program: &ScalarProgramTyping<'_>,
    value: &BigInt,
    span: ByteSpan,
    ty: &ScalarType,
    diagnostics: &mut Vec<super::Diagnostic>,
) {
    let (minimum, maximum) = match ty {
        ScalarType::I8 => (BigInt::from(i8::MIN), BigInt::from(i8::MAX)),
        ScalarType::I16 => (BigInt::from(i16::MIN), BigInt::from(i16::MAX)),
        ScalarType::I32 => (BigInt::from(i32::MIN), BigInt::from(i32::MAX)),
        ScalarType::I64 => (BigInt::from(i64::MIN), BigInt::from(i64::MAX)),
        ScalarType::I128 => (BigInt::from(i128::MIN), BigInt::from(i128::MAX)),
        ScalarType::U8 => (BigInt::from(0), BigInt::from(u8::MAX)),
        ScalarType::U16 => (BigInt::from(0), BigInt::from(u16::MAX)),
        ScalarType::U32 => (BigInt::from(0), BigInt::from(u32::MAX)),
        ScalarType::U64 => (BigInt::from(0), BigInt::from(u64::MAX)),
        ScalarType::U128 => (BigInt::from(0), BigInt::from(u128::MAX)),
        _ => return,
    };
    if value < &minimum || value > &maximum {
        diagnostics.push(diagnostic(
            program,
            "B0010",
            "integer literal is outside the resolved target type range",
            span,
        ));
    }
}

fn is_const_binding_name(name: &str) -> bool {
    name != "_"
        && name.bytes().any(|byte| byte.is_ascii_uppercase())
        && name
            .bytes()
            .all(|byte| byte.is_ascii_uppercase() || byte == b'_' || byte.is_ascii_digit())
}

pub(super) fn diagnostic(
    program: &ScalarProgramTyping<'_>,
    code: &str,
    message: &str,
    span: ByteSpan,
) -> super::Diagnostic {
    source_diagnostic(&program.source, code, message, span)
}

fn declare_program_name(
    program: &ScalarProgramTyping<'_>,
    name: &str,
    span: ByteSpan,
    names: &mut BTreeSet<String>,
    folded_names: &mut BTreeMap<String, (String, ByteSpan)>,
    diagnostics: &mut Vec<super::Diagnostic>,
) -> bool {
    if !names.insert(name.to_owned()) {
        diagnostics.push(diagnostic(program, "B0002", "duplicate declaration", span));
        return false;
    }
    let folded = fold_name(name);
    if let Some((first_name, first_span)) = folded_names.get(&folded) {
        if first_name != name {
            names.remove(name);
            let mut collision = diagnostic(
                program,
                "B0008",
                "declaration collides with an existing name under ASCII case folding",
                span,
            );
            collision.labels.push(super::DiagnosticLabel {
                kind: super::DiagnosticLabelKind::Secondary,
                span: SourceSpan::new((*program.source).clone(), *first_span),
                message: "first conflicting declaration".to_owned(),
            });
            diagnostics.push(collision);
            return false;
        }
    } else {
        folded_names.insert(folded, (name.to_owned(), span));
    }
    true
}

#[cfg(test)]
mod match_scope_tests {
    use super::*;

    #[test]
    fn match_pattern_scope_types_follow_access_and_reports_missing_variants() {
        let source = SourceIdentity::new("test".into(), "sample".into(), "match.w".into(), "1".into());
        let source_text = "%%start\nenum Item { ready(i32); unavailable; }\n%%end";
        let parsed = wosy_syntax::parse(source.clone(), source_text.to_owned(), &[]);
        let declarations = derive_scalar_declarations_from_cst(parsed.canonical_cst());
        let declaration = &declarations.enums[0];

        let expression_text = "%%start\ni32() result = fn { match (&slot) { ready(value) { 7 } } };\n%%end";
        let parsed_expression = wosy_syntax::parse(source.clone(), expression_text.to_owned(), &[]);
        let node = parsed_expression.canonical_cst().root.descendants()
            .find(|node| node.kind() == SyntaxKind::MatchExpr).unwrap();
        let ScalarExpression::Match { arms, span, .. } = derive_expression(&node)
            else { panic!("expected match expression"); };

        for mode in [None, Some(ScalarReferenceMutability::Shared), Some(ScalarReferenceMutability::Mutable)] {
            let nominal = ScalarType::Enum(declaration.id.clone());
            let scrutinee = mode.map_or_else(|| nominal.clone(), |mutability|
                ScalarType::CheckedReference { mutability, inner: Box::new(nominal.clone()) });
            let expected = mode.map_or(ScalarType::I32, |mutability|
                ScalarType::CheckedReference { mutability, inner: Box::new(ScalarType::I32) });
            let mut diagnostics = Vec::new();
            let typing = ScalarProgramTyping {
                source: &source, structs: &declarations.structs, enums: &declarations.enums,
                target_layout: ScalarTargetLayout::NATIVE64,
            };
            let result = check_match_arms(scrutinee, std::iter::once(declaration), &arms,
                span, &BTreeMap::new(), &BTreeSet::new(), &BTreeMap::new(),
                TailConditionalTyping::Program(&typing), &mut diagnostics,
                |_, types, names, folded_names, _| {
                    assert!(folded_names.contains_key("value"));
                    assert_eq!(types.get("value"), Some(&expected));
                    assert!(names.contains("value"));
                    ScalarType::I32
                });
            assert_eq!(result, ScalarType::I32);
            assert_eq!(diagnostics.len(), 1);
            assert!(diagnostics[0].message.contains("every enum variant"));
        }
    }
}

fn is_direct_fixed_array_element(
    place: &ScalarPlace,
    scope: &BTreeMap<String, ScalarType>,
) -> bool {
    let ScalarPlace::Index { base, .. } = place else {
        return false;
    };
    let ScalarPlace::Name { name, .. } = base.as_ref() else {
        return false;
    };
    !is_const_binding_name(name) && matches!(scope.get(name), Some(ScalarType::Array { .. }))
}
