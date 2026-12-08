use super::*;
use crate::scalar::ConcreteCallSelection;
use wosy_syntax::{ByteSpan, SourceIdentity, SourceSpan};

struct FunctionSymbol<'input> {
    identity: (String, String),
    ordinary_body: Option<(&'input ScalarFunction, &'input ScalarReferenceCfg)>,
    closed_shared_reader: bool,
    local_purity: std::cell::Cell<Option<bool>>,
}

#[derive(Default)]
pub(super) struct InitializerSymbols<'input> {
    functions: HashMap<SourceIdentity, HashMap<ByteSpan, FunctionSymbol<'input>>>,
    externs: HashMap<SourceSpan, String>,
    callable_bindings: std::collections::HashSet<SourceSpan>,
    pub(super) module_replacement_owners: HashMap<SourceSpan, BTreeSet<(String, Vec<(usize, bool)>)>>,
    pub(super) module_scalar_aliases: HashMap<SourceSpan, Vec<SourceSpan>>,
    pub(super) inline_array_arms: HashMap<*const ScalarExpression, String>,
    pub(super) generated_array_factories: HashMap<*const ScalarExpression, (String, bool)>,
}

impl<'input> InitializerSymbols<'input> {
    pub(super) fn function(
        &mut self,
        source: &SourceIdentity,
        function: &ScalarFunction,
        symbol: String,
    ) {
        let entry = FunctionSymbol {
            identity: (function.name.clone(), symbol),
            ordinary_body: None,
            closed_shared_reader: false,
            local_purity: std::cell::Cell::new(None),
        };
        if let Some(functions) = self.functions.get_mut(source) {
            functions.insert(function.name_span, entry);
        } else {
            self.functions.insert(source.clone(), HashMap::from([(function.name_span, entry)]));
        }
    }

    pub(super) fn scalar_local_target(
        &mut self, source: &SourceIdentity, function: &'input ScalarFunction, cfg: &'input ScalarReferenceCfg,
        closed_shared_reader: bool,
    ) {
        // No CFG analysis until a prepared initializer or replacement resolves
        // this exact declaration as a local callable value.
        let entry = self.functions.get_mut(source).and_then(|functions| functions.get_mut(&function.name_span))
            .expect("registered ordinary callable declaration");
        entry.ordinary_body = Some((function, cfg));
        entry.closed_shared_reader = closed_shared_reader;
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
                .insert(SourceSpan::new(source.clone(), binding.name_span));
        }
        for receiver in binding.receivers.iter().skip(1) {
            if matches!(receiver.ty, ScalarType::Callable { .. }) {
                self.callable_bindings
                    .insert(SourceSpan::new(source.clone(), receiver.name_span));
            }
        }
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
            .map(|entry| &entry.identity)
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
    symbols: &InitializerSymbols<'_>,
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
    symbols: &InitializerSymbols<'_>,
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

pub(super) enum PreparedCall<'symbols> {
    Core(CoreOperationId),
    Symbol(Cow<'symbols, str>),
    Local((u32, u32)),
    Indirect,
}

impl PreparedCall<'_> {
    pub(super) fn symbol(&self) -> Option<&str> {
        match self {
            Self::Symbol(symbol) => Some(symbol),
            Self::Core(_) | Self::Local(_) | Self::Indirect => None,
        }
    }
}

impl<'ctx, 'module> EmitState<'ctx, 'module> {
    pub(super) fn module_scalar_alias_target(&self, alias: &SourceSpan) -> Option<&'module SourceSpan> {
        self.module_scalar_alias_targets(alias)?.first()
    }

    pub(super) fn module_scalar_alias_targets(&self, alias: &SourceSpan) -> Option<&'module [SourceSpan]> {
        self.initializer_symbols?.module_scalar_aliases.get(alias).map(Vec::as_slice)
    }

    pub(super) fn closed_module_scalar_alias(&self, alias: &SourceSpan) -> Option<&'module str> {
        let targets = self.module_scalar_alias_targets(alias)?;
        for target in targets {
            let entry = self.symbols().functions.get(&target.source)?.get(&target.range)?;
            if !entry.ordinary_body.is_some_and(|(function, cfg)| {
                super::local_callable::closed_scalar_target(function, cfg)
            }) {
                return None;
            }
        }
        self.module_array_constructor_symbol(targets.first()?).ok()
    }
    pub(super) fn require_module_replacement_owners(
        &self,
        declaration: &SourceSpan,
        arguments: &[ScalarExpression],
    ) -> Result<(), String> {
        if !self.initializer_nodes.is_some_and(|nodes| nodes.source() == &declaration.source) {
            return Ok(());
        }
        self.require_module_replacement_owners_with(declaration, arguments, None)
    }

    fn require_module_replacement_owners_with(
        &self,
        declaration: &SourceSpan,
        arguments: &[ScalarExpression],
        selected: Option<&BTreeSet<String>>,
    ) -> Result<(), String> {
        if self.symbols().module_replacement_owners.get(declaration).is_some_and(|owners| {
            owners.iter().any(|(owner, conditions)| {
                !self.module_replacement_owner_available_in(&declaration.source, owner)
                    && !selected.is_some_and(|owners| owners.contains(owner))
                    && !conditions.iter().any(|&(index, required)| matches!(
                        arguments.get(index), Some(ScalarExpression::Boolean { value, .. })
                            if *value != required
                    ))
            })
        }) {
            return Err("module array backing is unavailable after a move or release".into());
        }
        Ok(())
    }

    pub(super) fn module_replacement_owner_available(&self, owner: &str) -> bool {
        self.module_replacement_slot_available(self.globals, owner, owner)
    }

    fn module_replacement_owner_available_in(&self, source: &SourceIdentity, owner: &str) -> bool {
        if self.initializer_nodes.is_some_and(|nodes| nodes.source() == source) {
            return self.module_replacement_owner_available(owner);
        }
        self.project_names.is_some_and(|project| {
            project.positions.get(source).is_some_and(|&position| {
                let key = project_runtime_array_name(source, owner);
                self.module_replacement_slot_available(&project.scopes[position].globals, owner, &key)
            })
        })
    }

    fn module_replacement_slot_available(&self, globals: &GlobalNames<'_, '_>, name: &str, key: &str) -> bool {
        self.runtime_array_owners.get(key) == Some(&true)
            && globals.get(name).is_some_and(|(global, _)| {
                self.storage.get(key).is_some_and(|(slot, _)| *slot == global.as_pointer_value())
            })
    }

    pub(super) fn forget_module_callable_owner(&mut self, owner: &str) {
        let Some(nodes) = self.initializer_nodes else { return; };
        for (alias, targets) in &mut self.module_callable_selections {
            if &alias.source != nodes.source() { continue; }
            for available in targets.values_mut() {
                available.remove(owner);
            }
        }
    }

    pub(super) fn require_selected_module_owners(
        &self,
        alias: &SourceSpan,
        arguments: &[ScalarExpression],
    ) -> Result<(), String> {
        let targets = self.module_callable_selections.get(alias)
            .ok_or("module callable alias lacks available selected targets")?;
        for (target, available) in targets {
            self.require_module_replacement_owners_with(target, arguments, Some(available))?;
        }
        Ok(())
    }

    pub(super) fn module_array_constructor_symbol(&self, declaration: &SourceSpan) -> Result<&'module str, String> {
        self.symbols().function_entry(declaration).map(|(_, symbol)| symbol.as_str())
    }

    pub(super) fn has_prepared_calls(&self) -> bool {
        self.prepared_render && (self.initializer_nodes.is_some() || self.body_call_nodes.is_some())
    }

    pub(super) fn direct_automatic_result(&self, call: &ScalarExpression) -> Option<super::automatic_presence::AutomaticResult<'module>> {
        if !self.prepared_render { return None; }
        let (source, span) = if let Some(nodes) = self.body_call_nodes {
            let ResolvedCallTarget::ModuleCallable {
                source, declaration_span, concrete: ConcreteCallSelection::Declaration,
            } = nodes.target(call).ok()? else { return None; };
            (source, *declaration_span)
        } else {
            let ModuleInitializationCallTarget::Direct {
                declaration, concrete: ConcreteCallSelection::Declaration,
            } = self.initializer_nodes?.target(call).ok()? else { return None; };
            (&declaration.source, declaration.range)
        };
        let entry = self.symbols().functions.get(source)?.get(&span)?;
        let (function, _) = entry.ordinary_body?;
        super::automatic_presence::automatic_result(function)
    }

    pub(super) fn prepared_call(
        &self,
        expression: &ScalarExpression,
    ) -> Result<Option<PreparedCall<'module>>, String> {
        if !self.prepared_render {
            return Ok(None);
        }
        let selected = if let Some(nodes) = self.body_call_nodes {
            match nodes.target(expression)? {
                ResolvedCallTarget::Core(operation) => PreparedCall::Core(*operation),
                ResolvedCallTarget::ModuleCallable {
                    source,
                    declaration_span,
                    concrete,
                } => {
                    let declaration = SourceSpan::new(source.clone(), *declaration_span);
                    if self.symbols().callable_bindings.contains(&declaration) {
                        PreparedCall::Indirect
                    } else {
                        let ScalarExpression::Call { type_arguments, .. } = expression else {
                            unreachable!("callable body call node");
                        };
                        let (_, base) = self.symbols().function_entry(&declaration)?;
                        let symbol = match concrete {
                            ConcreteCallSelection::Declaration if !type_arguments.is_empty() => {
                                let lookup = specialization_lookup_key(base, type_arguments);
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
                ResolvedCallTarget::LocalCallable(binding) => {
                    let key = (binding.declaration_span.start, binding.declaration_span.end);
                    if let Some(slot) = self.local_callable_slots.get(&key) {
                        if slot.parameters.iter().any(|ty| matches!(ty, ScalarType::CheckedReference { .. }))
                            && !nodes.local_shared_call_closed(expression)
                        {
                            return Err("local shared callable family has no closed checked-read authority".into());
                        }
                        PreparedCall::Local(key)
                    } else {
                        PreparedCall::Indirect
                    }
                }
                ResolvedCallTarget::CallableField { .. } => PreparedCall::Indirect,
            }
        } else if let Some(nodes) = self.initializer_nodes {
            let target = nodes.target(expression)?;
            if let ModuleInitializationCallTarget::Direct { declaration, .. } = target {
                let ScalarExpression::Call { arguments, .. } = expression else {
                    unreachable!("prepared initializer call");
                };
                self.require_module_replacement_owners(declaration, arguments)?;
            }
            match target {
                ModuleInitializationCallTarget::Core(operation) => PreparedCall::Core(*operation),
                target => match self.initializer_symbol(target)? {
                    Some(symbol) => PreparedCall::Symbol(symbol),
                    None => PreparedCall::Indirect,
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
            ConcreteCallSelection::Declaration => {
                if let ScalarExpression::Call { type_arguments, .. } = expression {
                    if !type_arguments.is_empty() {
                        let key = specialization_lookup_key(base, type_arguments);
                        return self.call_targets.get(&key).map(String::as_str)
                            .ok_or_else(|| format!("missing closed aggregate specialization {key}"));
                    }
                }
                Ok(base.as_str())
            }
            ConcreteCallSelection::Overload(selection) => self.call_targets
                .get(&selected_overload_lookup_key(base, selection))
                .map(String::as_str)
                .ok_or_else(|| format!("missing closed aggregate selected definition {base}")),
        }
    }

    pub(super) fn inline_array_arm_symbol(&self, expression: &ScalarExpression) -> Option<&str> {
        self.symbols().inline_array_arms.get(&std::ptr::from_ref(expression)).map(String::as_str)
    }

    pub(super) fn closed_local_callable_symbol(&self, expression: &ScalarExpression) -> Option<&str> {
        self.closed_local_callable_symbol_with_reader(expression, true)
    }

    pub(super) fn closed_local_scalar_callable_symbol(&self, expression: &ScalarExpression) -> Option<&str> {
        self.closed_local_callable_symbol_with_reader(expression, false)
    }

    fn closed_local_callable_symbol_with_reader(&self, expression: &ScalarExpression, allow_reader: bool) -> Option<&str> {
        let declaration = self.body_call_nodes?.callable_value_declaration(expression)?;
        let entry = self.symbols().functions.get(&declaration.source)?.get(&declaration.range)?;
        if !allow_reader && entry.closed_shared_reader { return None; }
        let closed = entry.local_purity.get().unwrap_or_else(|| {
            let closed = entry.closed_shared_reader || entry.ordinary_body.is_some_and(|(function, cfg)| {
                super::local_callable::closed_scalar_target(function, cfg)
            });
            entry.local_purity.set(Some(closed));
            closed
        });
        closed.then_some(entry.identity.1.as_str())
    }

    fn symbols(&self) -> &'module InitializerSymbols<'module> {
        self.initializer_symbols
            .expect("prepared LLVM symbol table")
    }

    fn direct_symbol(
        &self,
        base: &'module str,
        concrete: &ConcreteCallSelection,
    ) -> Result<Cow<'module, str>, String> {
        match concrete {
            ConcreteCallSelection::Declaration => Ok(Cow::Borrowed(base)),
            ConcreteCallSelection::Overload(selection) => {
                let key = selected_overload_lookup_key(base, selection);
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
            PreparedCall::Indirect => Ok(None),
            PreparedCall::Local(key) => Ok(self.local_callable_slots.get(&key)
                .and_then(|slot| slot.outputs.outputs.first()).map(|output| output.ty.clone())),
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
