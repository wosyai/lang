//! Source binding lifetime obligations for the ordinary and managed
//! callable ABI. Declaration-specific scope owns a root; an inherited
//! view names the same cell without acquiring a second declaring root.

use super::*;
use crate::scalar::ReferenceBindingId;
use super::closure_cells::CapturePromotionIndex;
use super::closure_runtime::{ActiveCaptureCells, CaptureNode, CaptureRuntime};

pub(super) type CapturedDeclarations = BTreeMap<(u32, u32), (ReferenceBindingId, ScalarType)>;

pub(super) struct CaptureLifetimes<'ctx, 'plan> {
    pub(super) plan: &'plan CapturePromotionIndex,
    pub(super) live: ActiveCaptureCells<'ctx>,
    pub(super) runtime: CaptureRuntime<'ctx>,
    pub(super) keep_exported_globals: bool,
    trace: closure_capture_layout::CaptureTraceRegistry<'ctx>,
    drop: CapturePayloadDropRegistry<'ctx>,
    declaring: CapturedDeclarations,
    external: Vec<Vec<(PointerValue<'ctx>, closure_capture_layout::DescriptorFootprint)>>,
}

impl<'ctx, 'plan> CaptureLifetimes<'ctx, 'plan> {
    pub(super) fn new(
        context: &'ctx Context,
        module: &Module<'ctx>,
        plan: &'plan CapturePromotionIndex,
        source: &wosy_syntax::SourceIdentity,
        function: wosy_syntax::ByteSpan,
        symbol: &str,
    ) -> Result<Self, String> {
        let declaring = plan.for_body(source, function)?;
        Ok(Self {
            plan,
            declaring,
            external: Vec::new(),
            keep_exported_globals: false,
            runtime: CaptureRuntime::link(context, module)?,
            trace: closure_capture_layout::CaptureTraceRegistry::new(symbol),
            drop: CapturePayloadDropRegistry::new(symbol),
            live: ActiveCaptureCells::default(),
        })
    }

    pub(super) fn select_initializer(
        &mut self,
        source: &wosy_syntax::SourceIdentity,
    ) -> Result<CapturedDeclarations, String> {
        let declarations = self.plan.for_body(source, wosy_syntax::ByteSpan::new(0, 0))?;
        Ok(std::mem::replace(&mut self.declaring, declarations))
    }

    pub(super) fn restore_initializer(&mut self, declarations: CapturedDeclarations) {
        self.declaring = declarations;
    }

    pub(super) fn enter_scope(&mut self) {
        self.live.enter();
        self.external.push(Vec::new());
    }

    pub(super) fn leave_external_scope(
        &mut self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
    ) -> Result<(), String> {
        let external = self.external.pop().ok_or("missing external capture root scope")?;
        let transaction = closure_capture_layout::CaptureRootTransaction {
            context, builder, runtime: &self.runtime,
        };
        for (slot, footprint) in external.into_iter().rev() {
            transaction.release(slot, &footprint)?;
        }
        Ok(())
    }

    pub(super) fn leave_managed_scope(&mut self, builder: &Builder<'ctx>) -> Result<(), String> {
        for root in self.live.leave()? {
            self.runtime.release_storage(builder, root)?;
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn leave_scope(
        &mut self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
    ) -> Result<(), String> {
        self.leave_external_scope(context, builder)?;
        self.leave_managed_scope(builder)
    }

    pub(super) fn names_external_slot(&self, slot: PointerValue<'ctx>) -> bool {
        self.external.iter().flatten().any(|(address, _)| *address == slot)
    }

    pub(super) fn names_managed_slot(&self, slot: PointerValue<'ctx>) -> bool {
        self.live.nodes().values().any(|node| node.payload == slot)
    }

    pub(super) fn adopt_external_slot(
        &mut self,
        slot: PointerValue<'ctx>,
        footprint: closure_capture_layout::DescriptorFootprint,
    ) -> Result<(), String> {
        if footprint != closure_capture_layout::DescriptorFootprint::None {
            let scope = self.external.last_mut().ok_or("callable slot has no external root scope")?;
            scope.push((slot, footprint));
        }
        Ok(())
    }

    pub(super) fn register_external_slot(
        &mut self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        slot: PointerValue<'ctx>,
        footprint: closure_capture_layout::DescriptorFootprint,
    ) -> Result<(), String> {
        if footprint == closure_capture_layout::DescriptorFootprint::None {
            return Ok(());
        }
        let scope = self.external.last_mut().ok_or("callable slot has no external root scope")?;
        let tx = closure_capture_layout::CaptureRootTransaction {
            context, builder, runtime: &self.runtime,
        };
        tx.acquire(slot, &footprint)?;
        scope.push((slot, footprint));
        Ok(())
    }

    /// Reserve the exact heap slot at the declaring execution, never in a
    /// separately captured copy. The receiver writes and publishes it with
    /// its typed layout after this step; a second reservation is an error.
    pub(super) fn if_promoted(
        &mut self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        token: wosy_syntax::ByteSpan,
        ty: &ScalarType,
        layouts: &crate::scalar::layout::ScalarLayoutIndex<'_>,
        target: ScalarTargetLayout,
    ) -> Result<Option<CaptureNode<'ctx>>, String> {
        let Some((identity, stored_type)) = self.declaring.get(&(token.start, token.end))
        else { return Ok(None) };
        if stored_type != ty {
            return Err("promoted cell allocation did not match its exact authored carrier type".into());
        }
        let shape = if matches!(ty, ScalarType::RuntimeArray { .. }) {
            let layout = module.get_data_layout();
            let target_data = inkwell::targets::TargetData::create(
                layout.as_str().to_str().map_err(|error| error.to_string())?,
            );
            let descriptor = runtime_array::descriptor_type(context);
            (target_data.get_abi_size(&descriptor), u64::from(target_data.get_abi_alignment(&descriptor)))
        } else {
            allocation_layout(ty, layouts, target)?
        };
        let node = self.runtime.reserve_storage(context, builder, shape)?;
        self.live.record(identity.clone(), node, true)?;
        Ok(Some(node))
    }

    pub(super) fn publish_declared(
        &self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        node: CaptureNode<'ctx>,
        trace: Option<FunctionValue<'ctx>>,
        drop: Option<FunctionValue<'ctx>>,
    ) -> Result<(), String> {
        if !self.live.owns_declaring_root(node)
        {
            return Err("cannot initialize an unrelated capture node through this lexical scope".into());
        }
        self.runtime.publish_storage(context, builder, node, trace, drop)
    }

    pub(super) fn publish_typed<'module>(
        &self,
        context: &'ctx Context,
        state: &mut EmitState<'ctx, 'module>,
        node: CaptureNode<'ctx>,
        ty: &ScalarType,
    ) -> Result<(), String> {
        let footprint = closure_capture_layout::FootprintResolver {
            structs: state.structs, layouts: state.layouts, target: state.target_layout,
        }.describe(ty)?;
        let trace = self.trace.entry(context, state.module, &self.runtime, &footprint)?;
        let drop = self.drop.entry(context, state, ty)?;
        self.publish_declared(context, state.builder, node, trace, drop)
    }

    pub(super) fn is_declaring_cell(&self, token: wosy_syntax::ByteSpan) -> bool {
        self.declaring.contains_key(&(token.start, token.end))
    }
}

/// The ordinary move-only data inside a capture must be destroyed once by
/// its declaring node. Callable values inside that storage are graph edges:
/// never schedule independent descriptor release in this callback.
struct CapturePayloadDropRegistry<'ctx> {
    scope: String,
    entries: std::cell::RefCell<Vec<(ScalarType, FunctionValue<'ctx>)>>,
}

impl<'ctx> CapturePayloadDropRegistry<'ctx> {
    fn new(scope: &str) -> Self {
        Self { scope: scope.to_owned(), entries: Default::default() }
    }

    fn entry<'module>(
        &self,
        context: &'ctx Context,
        state: &mut EmitState<'ctx, 'module>,
        ty: &ScalarType,
    ) -> Result<Option<FunctionValue<'ctx>>, String> {
        if !runtime_array::has_inline_owner(state, ty)? {
            return Ok(None);
        }
        let mut entries = self.entries.borrow_mut();
        if let Some((_, ready)) = entries.iter().find(|(known, _)| known == ty) {
            return Ok(Some(*ready));
        }
        let ordinal = entries.len().to_string();
        let symbol = encoded_llvm_name("wosy_capture_payload_drop", [self.scope.as_str(), ordinal.as_str()]);
        if state.module.get_function(&symbol).is_some() || state.module.get_global(&symbol).is_some() {
            return Err("capture payload drop glue collides with a declaration".into());
        }
        let function_ty = context.void_type().fn_type(&[context.ptr_type(AddressSpace::default()).into()], false);
        let drop = state.module.add_function(&symbol, function_ty, Some(Linkage::Private));
        let previous = state.builder.get_insert_block().ok_or("payload drop requested outside a source block")?;
        state.builder.position_at_end(context.append_basic_block(drop, "entry"));
        let slot = drop.get_first_param().expect("payload address parameter").into_pointer_value();
        runtime_array::drop_inline_owners(context, state, slot, ty)?;
        state.builder.build_return(None).map_err(builder_error)?;
        state.builder.position_at_end(previous);
        entries.push((ty.clone(), drop));
        Ok(Some(drop))
    }
}
