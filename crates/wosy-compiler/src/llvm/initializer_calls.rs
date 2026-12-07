use super::*;
use crate::scalar::{ConcreteCallSelection, ScalarOutputSequence};
use wosy_syntax::{ByteSpan, SourceIdentity, SourceSpan};

#[derive(Default)]
pub(super) struct InitializerSymbols {
    functions: HashMap<SourceIdentity, HashMap<ByteSpan, (String, String)>>,
    externs: HashMap<SourceSpan, String>,
    callable_bindings: HashMap<SourceSpan, String>,
    field_receivers: HashMap<SourceSpan, String>,
}

impl InitializerSymbols {
    pub(super) fn function(
        &mut self,
        source: &SourceIdentity,
        function: &ScalarFunction,
        symbol: String,
    ) {
        if let Some(functions) = self.functions.get_mut(source) {
            functions.insert(function.name_span, (function.name.clone(), symbol));
        } else {
            self.functions.insert(
                source.clone(),
                HashMap::from([(function.name_span, (function.name.clone(), symbol))]),
            );
        }
    }

    pub(super) fn external(&mut self, source: &SourceIdentity, span: ByteSpan, symbol: &str) {
        self.externs
            .insert(SourceSpan::new(source.clone(), span), symbol.to_owned());
    }

    pub(super) fn callable_binding(
        &mut self,
        source: &SourceIdentity,
        binding: &crate::ScalarBinding,
    ) {
        if matches!(binding.declared_type, ScalarType::Callable { .. }) {
            self.callable_bindings
                .insert(SourceSpan::new(source.clone(), binding.name_span), binding.name.clone());
        }
        if matches!(binding.declared_type, ScalarType::Struct(_)) {
            self.field_receivers.insert(SourceSpan::new(source.clone(), binding.name_span), binding.name.clone());
        }
        for receiver in binding.receivers.iter().skip(1) {
            if matches!(receiver.ty, ScalarType::Struct(_)) {
                self.field_receivers.insert(SourceSpan::new(source.clone(), receiver.name_span), receiver.name.clone());
            }
            if matches!(receiver.ty, ScalarType::Callable { .. }) {
                self.callable_bindings
                    .insert(SourceSpan::new(source.clone(), receiver.name_span), receiver.name.clone());
            }
        }
    }

    fn callable_binding_name(&self, declaration: &SourceSpan) -> Option<&str> {
        self.callable_bindings.get(declaration).map(String::as_str)
    }

    fn function_entry(&self, declaration: &SourceSpan) -> Result<&(String, String), String> {
        self.function_entry_at(&declaration.source, declaration.range)
    }

    fn function_entry_at(
        &self,
        source: &SourceIdentity,
        range: ByteSpan,
    ) -> Result<&(String, String), String> {
        self.functions
            .get(source)
            .and_then(|functions| functions.get(&range))
            .ok_or_else(|| {
                format!(
                    "internal error: missing LLVM initializer declaration {:?}",
                    SourceSpan::new(source.clone(), range)
                )
            })
    }
}

pub(super) fn prepared_initializer_overloads<'a>(
    regions: impl Iterator<Item = &'a ModuleInitializationRegion>,
    symbols: &InitializerSymbols,
) -> Result<HashMap<SourceIdentity, Vec<(String, ScalarOverloadSelection)>>, String> {
    let mut selections = HashMap::<_, Vec<_>>::new();
    for region in regions {
        for target in region.call_targets()? {
            if let ModuleInitializationCallTarget::Direct {
                declaration,
                concrete: ConcreteCallSelection::Overload(selection),
            } = target?
            {
                let (name, _) = symbols.function_entry(declaration)?;
                selections
                    .entry(declaration.source.clone())
                    .or_default()
                    .push((name.clone(), selection.clone()));
            }
        }
    }
    Ok(selections)
}

pub(super) fn collect_body_overload_reservations(
    input: GenericInitializerInput<'_>,
    module: usize,
    items: &[ScalarItem],
    region: &ModuleInitializationRegion,
    symbols: &InitializerSymbols,
    selections: &mut HashMap<SourceIdentity, Vec<(String, ScalarOverloadSelection)>>,
) -> Result<(), String> {
    let mut initializer = if input.prepared_render() {
        None
    } else {
        Some(region.legacy_reservation_targets()?.peekable())
    };
    let mut reserve = |declaration: &SourceSpan, selection: &ScalarOverloadSelection| {
        let (name, _) = symbols.function_entry(declaration)?;
        selections
            .entry(declaration.source.clone())
            .or_default()
            .push((name.clone(), selection.clone()));
        Ok::<_, String>(())
    };
    for (item, declaration) in items.iter().enumerate() {
        if let Some(initializer) = &mut initializer {
            while initializer.peek().is_some_and(|&(root, _, _)| root == item) {
                if let Some((
                    _,
                    _,
                    ModuleInitializationCallTarget::Direct {
                        declaration,
                        concrete: ConcreteCallSelection::Overload(selection),
                    },
                )) = initializer.next()
                {
                    reserve(declaration, selection)?;
                }
            }
        }
        if matches!(declaration, ScalarItem::Function(_)) {
            input.visit_body_overloads(module, item, |target| {
                if let ResolvedCallTarget::ModuleCallable {
                    source,
                    declaration_span,
                    concrete: ConcreteCallSelection::Overload(selection),
                } = target
                {
                    reserve(
                        &SourceSpan::new(source.clone(), *declaration_span),
                        selection,
                    )?;
                }
                Ok(())
            })?;
        }
    }
    Ok(())
}

pub(super) enum IndirectCall<'a> {
    Body {
        target: &'a ResolvedCallTarget,
        signature: Option<(&'a [ScalarType], &'a ScalarOutputSequence)>,
    },
    Initializer {
        target: &'a ModuleInitializationCallTarget,
        signature: Option<(&'a [ScalarType], &'a ScalarOutputSequence)>,
    },
}

impl<'a> IndirectCall<'a> {
    pub(super) fn signature(&self) -> Option<(&'a [ScalarType], &'a ScalarOutputSequence)> {
        // Match only actual storage-bearing targets. A function declaration has
        // its own concrete signature and may not take this dispatch path.
        match self {
            Self::Body {
                target: ResolvedCallTarget::LocalCallable(_)
                    | ResolvedCallTarget::ModuleCallable { .. }
                    | ResolvedCallTarget::CallableField { .. },
                signature,
            }
            | Self::Initializer {
                target: ModuleInitializationCallTarget::CallableBinding(_)
                    | ModuleInitializationCallTarget::CallableField { .. },
                signature,
            } => *signature,
            _ => None,
        }
    }
}

pub(super) enum PreparedCall<'symbols> {
    Core(CoreOperationId),
    Symbol(Cow<'symbols, str>),
    Indirect(IndirectCall<'symbols>),
}

impl PreparedCall<'_> {
    pub(super) fn symbol(&self) -> Option<&str> {
        match self {
            Self::Symbol(symbol) => Some(symbol),
            Self::Core(_) | Self::Indirect(_) => None,
        }
    }
}

impl<'ctx, 'module> EmitState<'ctx, 'module> {
    /// Return the exact named implementation only for an authenticated module
    /// declaration, not a mutable alias or a lexical binding of identical text.
    pub(super) fn prepared_named_callable_source(
        &self,
        expression: &ScalarExpression,
    ) -> Option<&'module str> {
        use crate::scalar::control::PlainNameIdentity;
        if !self.prepared_render {
            return None;
        }
        let identity = if let Some(nodes) = self.body_call_nodes {
            match expression {
                ScalarExpression::Name { .. } => match nodes.plain_name(expression)? {
                    PlainNameIdentity::ModuleValue(declaration) => Cow::Borrowed(declaration),
                    PlainNameIdentity::Lexical(_) | PlainNameIdentity::Null => return None,
                },
                ScalarExpression::Member { .. } => Cow::Borrowed(nodes.qualified_callable_value(expression)?),
                _ => return None,
            }
        } else if let Some(nodes) = self.initializer_nodes {
            match expression {
                ScalarExpression::Name { .. } => Cow::Owned(nodes.named_module_value(expression)?),
                ScalarExpression::Member { .. } => {
                    let member = nodes.member(expression).ok()?;
                    let crate::scalar::control::InitializationMember::Module { declaration, .. } =
                        member.identity else { return None };
                    if !matches!(member.ty, ScalarType::Callable { .. }) {
                        return None;
                    }
                    Cow::Borrowed(declaration)
                }
                _ => return None,
            }
        } else {
            return None;
        };
        let symbols: &'module InitializerSymbols = self.initializer_symbols?;
        if symbols.callable_binding_name(identity.as_ref()).is_some() {
            return None;
        }
        symbols.function_entry(identity.as_ref()).ok().map(|(_, symbol)| symbol.as_str())
    }

    pub(super) fn indirect_storage(
        &self,
        context: &'ctx Context,
        call: &IndirectCall<'_>,
        receiver: Option<&str>,
        name: &str,
    ) -> Result<Option<StorageBinding<'ctx>>, String> {
        let module_slot = |declaration: &SourceSpan| {
            let binding = self.initializer_symbols?.callable_binding_name(declaration)?;
            self.named_module_slot(declaration, binding)
        };
        let field_slot = |field, base| self.checked_callable_field(context, field, base);
        Ok(match call {
            IndirectCall::Body { target: ResolvedCallTarget::LocalCallable(binding), .. } => {
                self.storage.checked_get(name, binding.declaration_span).cloned()
            }
            IndirectCall::Body { target: ResolvedCallTarget::ModuleCallable {
                source, declaration_span, ..
            }, .. } => module_slot(&SourceSpan::new(source.clone(), *declaration_span)),
            IndirectCall::Initializer { target: ModuleInitializationCallTarget::CallableBinding(declaration), .. } =>
                module_slot(declaration).or_else(|| self.storage.checked_get(name, declaration.range).cloned()),
            IndirectCall::Body { target: ResolvedCallTarget::CallableField { receiver_place, field }, .. } => {
                let crate::ScalarPlace::Name { name, .. } = &receiver_place.place else {
                    return Ok(None);
                };
                let Some(base) = self.storage.checked_get(name, receiver_place.binding.declaration_span).cloned() else {
                    return Ok(None);
                };
                field_slot(field, base)?
            }
            IndirectCall::Initializer { target: ModuleInitializationCallTarget::CallableField {
                receiver: declaration, field,
            }, .. } => {
                let base = self.initializer_symbols
                    .and_then(|symbols| symbols.field_receivers.get(declaration))
                    .and_then(|name| self.named_module_slot(declaration, name))
                    .or_else(|| self.storage.checked_get(receiver?, declaration.range).cloned());
                let Some(base) = base else { return Ok(None) };
                field_slot(field, base)?
            }
            _ => None,
        })
    }

    fn checked_callable_field(
        &self,
        context: &'ctx Context,
        field: &crate::scalar::ScalarStructFieldId,
        base: StorageBinding<'ctx>,
    ) -> Result<Option<StorageBinding<'ctx>>, String> {
        let (pointer, ty) = base;
        if !matches!(ty, ScalarType::Struct(id) if id == field.structure) {
            return Ok(None);
        }
        let ty = structure(self.structs, field.structure.clone())?.fields
            .get(field.index)
            .filter(|candidate| candidate.id == *field)
            .map(|candidate| candidate.ty.clone())
            .ok_or("missing authenticated callable field")?;
        let location = memory::resolved_field_pointer(context, self, pointer, field)?;
        Ok(Some((location, ty)))
    }

    fn named_module_slot(
        &self,
        declaration: &SourceSpan,
        binding: &str,
    ) -> Option<StorageBinding<'ctx>> {
        let (global, ty) = if self.project_names.is_some() {
                self.all_globals.get(&project_global_name(&declaration.source, binding))?
            } else {
                self.globals.get(binding)?
            };
        Some((global.as_pointer_value(), ty.clone()))
    }

    pub(super) fn has_prepared_calls(&self) -> bool {
        self.prepared_render && (self.initializer_nodes.is_some() || self.body_call_nodes.is_some())
    }

    pub(super) fn prepared_call(
        &self,
        expression: &ScalarExpression,
    ) -> Result<Option<PreparedCall<'module>>, String> {
        if !self.prepared_render {
            return Ok(None);
        }
        let selected = if let Some(nodes) = self.body_call_nodes {
            let target = nodes.target(expression)?;
            match target {
                ResolvedCallTarget::Core(operation) => PreparedCall::Core(*operation),
                ResolvedCallTarget::ModuleCallable {
                    source,
                    declaration_span,
                    concrete,
                } => {
                    let declaration = SourceSpan::new(source.clone(), *declaration_span);
                    if self.symbols().callable_bindings.contains_key(&declaration) {
                        PreparedCall::Indirect(IndirectCall::Body {
                            target,
                            signature: nodes.indirect_signature(expression),
                        })
                    } else {
                        let ScalarExpression::Call { type_arguments, .. } = expression else {
                            unreachable!("callable body call node");
                        };
                        let (_, base) = self.symbols().function_entry(&declaration)?;
                        let symbol = match concrete {
                            ConcreteCallSelection::Declaration if !type_arguments.is_empty() => {
                                let lookup = match self.generic_substitutions {
                                    Some(substitutions) => generic_specialization_key(
                                        base, &type_arguments.iter().map(|row|
                                            crate::scalar::substitute_type(&row.ty, substitutions)
                                        ).collect::<Vec<_>>(),
                                    ),
                                    None => specialization_lookup_key(base, type_arguments),
                                };
                                self.call_targets
                                    .get(&lookup)
                                    .map(|symbol| Cow::Borrowed(symbol.as_str()))
                                    .ok_or_else(|| format!("unknown LLVM callable {base}"))?
                            }
                            _ => self.direct_symbol(base, concrete)?,
                        };
                        PreparedCall::Symbol(symbol)
                    }
                }
                ResolvedCallTarget::ExternCallable {
                    source,
                    declaration_span,
                } => PreparedCall::Symbol(
                    self.external_symbol(&SourceSpan::new(source.clone(), *declaration_span))?,
                ),
                ResolvedCallTarget::LocalCallable(_) | ResolvedCallTarget::CallableField { .. } => {
                    PreparedCall::Indirect(IndirectCall::Body {
                            target,
                            signature: nodes.indirect_signature(expression),
                        })
                }
            }
        } else if let Some(nodes) = self.initializer_nodes {
            match nodes.target(expression)? {
                ModuleInitializationCallTarget::Core(operation) => PreparedCall::Core(*operation),
                target => match self.initializer_symbol(target)? {
                    Some(symbol) => PreparedCall::Symbol(symbol),
                    None => PreparedCall::Indirect(IndirectCall::Initializer {
                        target,
                        signature: nodes.indirect_signature(expression),
                    }),
                },
            }
        } else {
            return Ok(None);
        };
        if let Some(symbol) = selected.symbol() {
            if !self.functions.contains_key(symbol) {
                let region = if self.body_call_nodes.is_some() {
                    "body"
                } else {
                    "initializer"
                };
                return Err(format!(
                    "internal error: missing LLVM {region} symbol {symbol}"
                ));
            }
        }
        Ok(Some(selected))
    }

    fn bound_overload(
        &self,
        expression: &ScalarExpression,
    ) -> Result<Option<(&SourceIdentity, ByteSpan, &ScalarOverloadSelection)>, String> {
        if let Some(nodes) = self.body_call_nodes {
            return Ok(match nodes.target(expression)? {
                ResolvedCallTarget::ModuleCallable {
                    source,
                    declaration_span,
                    concrete: ConcreteCallSelection::Overload(selection),
                } => Some((source, *declaration_span, selection)),
                _ => None,
            });
        }
        if let Some(nodes) = self.initializer_nodes {
            return Ok(match nodes.target(expression)? {
                ModuleInitializationCallTarget::Direct {
                    declaration,
                    concrete: ConcreteCallSelection::Overload(selection),
                } => Some((&declaration.source, declaration.range, selection)),
                _ => None,
            });
        }
        Err("internal error: missing bound LLVM call context".into())
    }

    pub(super) fn raw_call_symbol(
        &self,
        expression: &ScalarExpression,
        qualified: &str,
        type_arguments: &[crate::scalar::ScalarTypeArgument],
    ) -> Result<Option<&String>, String> {
        if let Some((source, range, selection)) = self.bound_overload(expression)? {
            let (_, base) = self.symbols().function_entry_at(source, range)?;
            let key = selected_overload_lookup_key(base, selection);
            return self
                .call_targets
                .get(&key)
                .map(Some)
                .ok_or_else(|| format!("unknown LLVM callable {qualified}"));
        }
        Ok(self.call_targets.get(qualified).or_else(|| {
            self.call_targets
                .get(&specialization_lookup_key(qualified, type_arguments))
        }))
    }

    pub(super) fn direct_aggregate_symbol(
        &self,
        expression: &ScalarExpression,
        initializer_target: Option<&ModuleInitializationCallTarget>,
    ) -> Result<&str, String> {
        let (source, range, concrete) = if let Some(target) = initializer_target {
            let ModuleInitializationCallTarget::Direct { declaration, concrete } = target else {
                return Err("missing closed initializer callable declaration".into());
            };
            (&declaration.source, declaration.range, concrete)
        } else {
            let nodes = self.body_call_nodes.ok_or_else(|| "missing closed aggregate body binding".to_owned())?;
            let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } =
                nodes.target(expression)?
            else {
                return Err("missing closed aggregate callable declaration".into());
            };
            (source, *declaration_span, concrete)
        };
        let (_, base) = self.symbols().function_entry_at(source, range)?;
        match concrete {
            ConcreteCallSelection::Declaration => Ok(base.as_str()),
            ConcreteCallSelection::Overload(selection) => self.call_targets
                .get(&self.concrete_overload_key(base, selection))
                .map(String::as_str)
                .ok_or_else(|| format!("missing closed aggregate selected definition {base}")),
        }
    }

    fn symbols(&self) -> &'module InitializerSymbols {
        self.initializer_symbols
            .expect("prepared LLVM symbol table")
    }

    fn concrete_overload_key(&self, base: &str, selected: &ScalarOverloadSelection) -> String {
        if let Some(substitutions) = self.generic_substitutions {
            let concrete = ScalarOverloadSelection {
                arm_index: selected.arm_index,
                substitutions: selected.substitutions.iter().map(|(name, ty)|
                    (name.clone(), crate::scalar::substitute_type(ty, substitutions))
                ).collect(),
            };
            selected_overload_lookup_key(base, &concrete)
        } else {
            selected_overload_lookup_key(base, selected)
        }
    }

    fn direct_symbol(
        &self,
        base: &'module str,
        concrete: &ConcreteCallSelection,
    ) -> Result<Cow<'module, str>, String> {
        match concrete {
            ConcreteCallSelection::Declaration => Ok(Cow::Borrowed(base)),
            ConcreteCallSelection::Overload(selection) => {
                let key = self.concrete_overload_key(base, selection);
                self.call_targets
                    .get(&key)
                    .map(|symbol| Cow::Borrowed(symbol.as_str()))
                    .ok_or_else(|| {
                        if self.body_call_nodes.is_some() {
                            format!("unknown LLVM callable {base}")
                        } else {
                            format!("internal error: missing LLVM initializer overload {key}")
                        }
                    })
            }
        }
    }

    fn external_symbol(&self, declaration: &SourceSpan) -> Result<Cow<'module, str>, String> {
        self.symbols()
            .externs
            .get(declaration)
            .map(|symbol| Cow::Borrowed(symbol.as_str()))
            .ok_or_else(|| {
                let region = if self.body_call_nodes.is_some() {
                    "body"
                } else {
                    "initializer"
                };
                format!("internal error: missing LLVM {region} extern {declaration:?}")
            })
    }

    fn initializer_symbol(
        &self,
        target: &ModuleInitializationCallTarget,
    ) -> Result<Option<Cow<'module, str>>, String> {
        let symbols = self.symbols();
        let name = match target {
            ModuleInitializationCallTarget::Direct {
                declaration,
                concrete,
            } => {
                let (_, base) = symbols.function_entry(declaration)?;
                self.direct_symbol(base, concrete)?
            }
            ModuleInitializationCallTarget::Generic {
                declaration,
                type_arguments,
            } => {
                let (_, base) = symbols.function_entry(declaration)?;
                Cow::Owned(generic_specialization_name(base, type_arguments))
            }
            ModuleInitializationCallTarget::Extern(declaration) => {
                self.external_symbol(declaration)?
            }
            ModuleInitializationCallTarget::Core(_)
            | ModuleInitializationCallTarget::CallableBinding(_)
            | ModuleInitializationCallTarget::CallableField { .. } => return Ok(None),
        };
        Ok(Some(name))
    }

    pub(super) fn prepared_call_output(
        &self,
        expression: &ScalarExpression,
    ) -> Result<Option<ScalarType>, String> {
        let target = self.prepared_call(expression)?.expect("prepared call node");
        match target {
            PreparedCall::Core(operation) => {
                let ScalarExpression::Call { type_arguments, .. } = expression else {
                    unreachable!("prepared call node");
                };
                use CoreOperationId::*;
                Ok(match operation {
                    ArrayLen => Some(ScalarType::U64),
                    IntTrunc | IntExtend | UintToFloat | SintToFloat | FloatToSintTrunc
                    | FloatToUintTrunc | FloatTrunc | FloatExtend | Bitcast | PointerCast => {
                        type_arguments.first().map(|argument| argument.ty.clone())
                    }
                    _ => None,
                })
            }
            PreparedCall::Indirect(call) => Ok(call
                .signature()
                .and_then(|(_, outputs)| outputs.outputs.first())
                .map(|output| output.ty.clone())),
            PreparedCall::Symbol(symbol) => {
                let Some(ScalarType::Callable { outputs, .. }) = self.signatures.get(symbol.as_ref())
                else {
                    return Err(self.missing_prepared_signature(&symbol));
                };
                Ok(outputs.outputs.first().map(|output| output.ty.clone()))
            }
        }
    }

    pub(super) fn missing_prepared_signature(&self, symbol: &str) -> String {
        let region = if self.body_call_nodes.is_some() {
            "body"
        } else {
            "initializer"
        };
        format!("internal error: missing LLVM {region} callable signature {symbol}")
    }
}
