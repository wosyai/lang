//! Typed owned-descriptor slots for capture cells and aggregate places.
//! Only a descriptor reached through its actual active typed storage can
//! contribute an environment edge. Raw/checked pointers are not such edges.

use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum DescriptorFootprint {
    None,
    Callable,
    Record(Vec<(u64, DescriptorFootprint)>),
    Variant(BTreeMap<u32, Vec<(u64, DescriptorFootprint)>>),
    FixedArray { count: u64, stride: u64, element: Box<Self> },
    RuntimeArray { stride: u64, element: Box<Self> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Nominal {
    Record(crate::ScalarStructId),
    Variant(crate::ScalarEnumId),
}

pub(super) struct FootprintResolver<'a> {
    pub(super) structs: &'a [&'a ScalarStruct],
    pub(super) layouts: &'a crate::scalar::layout::ScalarLayoutIndex<'a>,
    pub(super) target: ScalarTargetLayout,
}

impl FootprintResolver<'_> {
    pub(super) fn describe(&self, ty: &ScalarType) -> Result<DescriptorFootprint, String> {
        self.walk(ty, &mut Vec::new())
    }

    fn walk(
        &self,
        ty: &ScalarType,
        active: &mut Vec<Nominal>,
    ) -> Result<DescriptorFootprint, String> {
        use DescriptorFootprint as Shape;
        Ok(match ty {
            ScalarType::Callable { .. } => Shape::Callable,
            ScalarType::Struct(id) => {
                let nominal = Nominal::Record(id.clone());
                if active.contains(&nominal) {
                    return Err("recursive inline record in capture cell layout".into());
                }
                active.push(nominal);
                let record = structure(self.structs, id.clone())?;
                let layout = self.layouts.aggregate(id).ok_or("capture record has no prepared layout")?;
                if record.fields.len() != layout.fields.len() {
                    return Err("capture record declaration and layout disagree".into());
                }
                let mut fields = Vec::new();
                for (field, facts) in record.fields.iter().zip(&layout.fields) {
                    let item = self.walk(&field.ty, active)?;
                    if item != Shape::None {
                        fields.push((facts.offset.ok_or("captured callable field has no byte offset")?, item));
                    }
                }
                active.pop();
                if fields.is_empty() { Shape::None } else { Shape::Record(fields) }
            }
            ScalarType::Enum(id) => {
                let nominal = Nominal::Variant(id.clone());
                if active.contains(&nominal) {
                    return Err("recursive inline variant in capture cell layout".into());
                }
                active.push(nominal);
                let layout = self.layouts.enumeration(id).ok_or("capture variant has no prepared layout")?;
                if layout.variant_types.len() != layout.variant_fields.len() {
                    return Err("capture variant declaration and layout disagree".into());
                }
                let mut variants = BTreeMap::new();
                // Layout lowers each authored enum variant to its ordinal
                // tag. This is the same tag order as construction and match.
                for (tag, (variant, offsets)) in layout.variant_types.iter().zip(&layout.variant_fields).enumerate() {
                    if variant.len() != offsets.len() {
                        return Err("capture variant payload and layout disagree".into());
                    }
                    let mut fields = Vec::new();
                    for (ty, &offset) in variant.iter().zip(offsets) {
                        let item = self.walk(ty, active)?;
                        if item != Shape::None {
                            fields.push((offset, item));
                        }
                    }
                    variants.insert(u32::try_from(tag).map_err(|_| "capture enum tag exceeds i32")?, fields);
                }
                active.pop();
                if variants.values().all(Vec::is_empty) { Shape::None } else { Shape::Variant(variants) }
            }
            ScalarType::Array { element, length, .. } => {
                if *length == 0 {
                    return Ok(Shape::None);
                }
                let field = self.walk(element, active)?;
                if field == Shape::None { Shape::None } else {
                    let (stride, _) = allocation_layout(element, self.layouts, self.target)?;
                    Shape::FixedArray { count: *length, stride, element: Box::new(field) }
                }
            }
            ScalarType::RuntimeArray { element, .. } => {
                let field = self.walk(element, active)?;
                if field == Shape::None { Shape::None } else {
                    let (stride, _) = allocation_layout(element, self.layouts, self.target)?;
                    Shape::RuntimeArray { stride, element: Box::new(field) }
                }
            }
            ScalarType::Named { .. } | ScalarType::Qualified { .. } | ScalarType::Error =>
                return Err(format!("owned capture requires a resolved storage type: {ty:?}")),
            _ => Shape::None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_syntax::ByteSpan;

    #[test]
    fn trace_plan_does_not_treat_a_pointer_to_a_callable_as_an_owned_descriptor() {
        let span = ByteSpan::new(1, 2);
        let signature = ScalarType::Callable {
            outputs: crate::ScalarOutputSequence { outputs: vec![], span },
            parameters: vec![],
        };
        let array = ScalarType::Array {
            element: Box::new(signature.clone()), length: 7, length_span: span, span,
        };
        for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let layout = ScalarTargetLayouts::new(target);
            let layouts = crate::scalar::layout::ScalarLayoutIndex::program(&layout);
            let plan = FootprintResolver { structs: &[], layouts: &layouts, target };
            assert_eq!(plan.describe(&array).unwrap(), DescriptorFootprint::FixedArray {
                count: 7, stride: 2 * target.pointer_size, element: Box::new(DescriptorFootprint::Callable),
            });
            assert_eq!(plan.describe(&ScalarType::RawPointer(Box::new(signature.clone()))).unwrap(),
                DescriptorFootprint::None);
        }
    }
}
// Typed traversal is shared between root bookkeeping and tracing edges in
// promoted storage. Dispatch an action only at an actual callable slot.
pub(super) fn visit_descriptors<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    location: PointerValue<'ctx>,
    layout: &DescriptorFootprint,
    visit_view: &mut impl FnMut(&Builder<'ctx>, PointerValue<'ctx>) -> Result<(), String>,
) -> Result<(), String> {
    use DescriptorFootprint as Shape;
    let integer = context.i64_type();
    let byte_address = |parent, offset: inkwell::values::IntValue<'ctx>| {
        // Offsets come from the prepared nominal shape; iteration remains
        // bounded by the authored array extent or the live descriptor.
        unsafe { builder.build_gep(context.i8_type(), parent, &[offset], "captured_desc_addr") }
            .map_err(builder_error)
    };
    let offset_address = |parent, offset| byte_address(parent, integer.const_int(offset, false));
    match layout {
        Shape::None => Ok(()),
        Shape::Callable => {
            let ty = memory::callable_descriptor_type(context);
            let env = builder.build_struct_gep(ty, location, 1, "captured_desc_slot")
                .map_err(builder_error)?;
            let pointer = context.ptr_type(AddressSpace::default());
            let view = builder.build_load(pointer, env, "captured_desc_view")
                .map_err(builder_error)?.into_pointer_value();
            visit_view(builder, view)
        }
        Shape::Record(fields) => {
            for (offset, field) in fields {
                let field_addr = offset_address(location, *offset)?;
                visit_descriptors(context, builder, field_addr, field, visit_view)?;
            }
            Ok(())
        }
        Shape::Variant(variants) => {
            let begin = builder.get_insert_block().ok_or("descriptor visitor has no block")?;
            let function = begin.get_parent().ok_or("descriptor visitor has no function")?;
            let merge = context.append_basic_block(function, "capture_variant_end");
            let unexpected = context.append_basic_block(function, "capture_variant_invalid");
            let tag = builder.build_load(context.i32_type(), location, "captured_variant_tag")
                .map_err(builder_error)?.into_int_value();
            let cases = variants.iter().map(|(&tag, fields)| {
                let label = context.i32_type().const_int(u64::from(tag), false);
                let block = if fields.is_empty() { merge } else {
                    context.append_basic_block(function, "capture_variant_fields")
                };
                (label, block)
            }).collect::<Vec<_>>();
            builder.build_switch(tag, unexpected, &cases).map_err(builder_error)?;
            builder.position_at_end(unexpected);
            builder.build_unreachable().map_err(builder_error)?;
            for ((_, target), fields) in cases.into_iter().zip(variants.values()) {
                if fields.is_empty() {
                    continue;
                }
                builder.position_at_end(target);
                for (offset, field) in fields {
                    let field = (offset_address(location, *offset)?, field);
                    visit_descriptors(context, builder, field.0, field.1, visit_view)?;
                }
                builder.build_unconditional_branch(merge).map_err(builder_error)?;
            }
            builder.position_at_end(merge);
            Ok(())
        }
        Shape::FixedArray { count, stride, element } => visit_elements(
            context, builder, location, integer.const_int(*count, false), *stride, element, visit_view,
        ),
        Shape::RuntimeArray { stride, element } => {
            let ty = runtime_array::descriptor_type(context);
            let descriptor = builder.build_load(ty, location, "captured_array")
                .map_err(builder_error)?.into_struct_value();
            let data = runtime_array::data(builder, descriptor.into())?;
            let extent = runtime_array::extent(builder, descriptor.into())?;
            visit_elements(context, builder, data, extent, *stride, element, visit_view)
        }
    }
}

fn visit_elements<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    storage: PointerValue<'ctx>,
    count: inkwell::values::IntValue<'ctx>,
    stride: u64,
    layout: &DescriptorFootprint,
    visit_view: &mut impl FnMut(&Builder<'ctx>, PointerValue<'ctx>) -> Result<(), String>,
) -> Result<(), String> {
    let before = builder.get_insert_block().ok_or("descriptor iteration has no entry block")?;
    let function = before.get_parent().ok_or("descriptor iteration has no function")?;
    let header = context.append_basic_block(function, "capture_array_header");
    let body = context.append_basic_block(function, "capture_array_element");
    let end = context.append_basic_block(function, "capture_array_end");
    builder.build_unconditional_branch(header).map_err(builder_error)?;
    builder.position_at_end(header);
    let word = context.i64_type();
    let phi = builder.build_phi(word, "capture_array_index").map_err(builder_error)?;
    phi.add_incoming(&[(&word.const_zero(), before)]);
    let index = phi.as_basic_value().into_int_value();
    let available = builder.build_int_compare(IntPredicate::ULT, index, count, "capture_array_has_element")
        .map_err(builder_error)?;
    builder.build_conditional_branch(available, body, end).map_err(builder_error)?;
    builder.position_at_end(body);
    let offset = builder.build_int_mul(index, word.const_int(stride, false), "capture_array_offset")
        .map_err(builder_error)?;
    let address = unsafe { builder.build_gep(context.i8_type(), storage, &[offset], "capture_array_slot") }
        .map_err(builder_error)?;
    visit_descriptors(context, builder, address, layout, visit_view)?;
    let last = builder.get_insert_block().ok_or("descriptor iteration lost its current block")?;
    let next = builder.build_int_add(index, word.const_int(1, false), "capture_array_next")
        .map_err(builder_error)?;
    builder.build_unconditional_branch(header).map_err(builder_error)?;
    phi.add_incoming(&[(&next, last)]);
    builder.position_at_end(end);
    Ok(())
}

/// One generated callback per checked descriptor footprint. This index is
/// local to a concrete LLVM partition, never a runtime cache.
pub(super) struct CaptureTraceRegistry<'ctx> {
    scope: String,
    emitted: std::cell::RefCell<Vec<(DescriptorFootprint, FunctionValue<'ctx>)>>,
}

impl<'ctx> CaptureTraceRegistry<'ctx> {
    pub(super) fn new(scope: &str) -> Self {
        Self { scope: scope.to_owned(), emitted: Default::default() }
    }

    pub(super) fn entry(
        &self,
        context: &'ctx Context,
        partition: &Module<'ctx>,
        runtime: &closure_runtime::CaptureRuntime<'ctx>,
        shape: &DescriptorFootprint,
    ) -> Result<Option<FunctionValue<'ctx>>, String> {
        if *shape == DescriptorFootprint::None { return Ok(None) }
        let mut definitions = self.emitted.borrow_mut();
        if let Some((_, ready)) = definitions.iter().find(|(known, _)| known == shape) {
            return Ok(Some(*ready));
        }
        let item = definitions.len().to_string();
        let name = encoded_llvm_name("wosy_capture_payload_trace", [self.scope.as_str(), item.as_str()]);
        if partition.get_function(&name).is_some() || partition.get_global(&name).is_some() {
            return Err("reserved capture payload callback collides with a declaration".into());
        }
        let ptr = context.ptr_type(AddressSpace::default());
        let fn_type = context.void_type().fn_type(&[ptr.into()], false);
        let function = partition.add_function(&name, fn_type, Some(Linkage::Private));
        let builder = context.create_builder();
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let payload = function.get_first_param().expect("typed payload parameter").into_pointer_value();
        visit_descriptors(context, &builder, payload, shape, &mut |builder, view| {
            let owner = builder.build_call(runtime.view_owner, &[view.into()], "trace_owner")
                .map_err(builder_error)?.try_as_basic_value().basic()
                .ok_or("capture view owner query returned no pointer")?;
            builder.build_call(runtime.mark_edge, &[owner.into()], "").map_err(builder_error)?;
            Ok(())
        })?;
        builder.build_return(None).map_err(builder_error)?;
        definitions.push((shape.clone(), function));
        Ok(Some(function))
    }
}
/// Explicit transition of graph roots at a typed storage boundary. It is
/// invoked after all value-producing side effects of the assignment, so no
/// caller can read a replaced source slot between bookkeeping and its store.
pub(super) struct CaptureRootTransaction<'run, 'ctx> {
    pub(super) context: &'ctx Context,
    pub(super) builder: &'run Builder<'ctx>,
    pub(super) runtime: &'run closure_runtime::CaptureRuntime<'ctx>,
}

impl<'ctx> CaptureRootTransaction<'_, 'ctx> {
    pub(super) fn acquire(
        &self,
        storage: PointerValue<'ctx>,
        footprint: &DescriptorFootprint,
    ) -> Result<(), String> {
        self.visit(storage, footprint, self.runtime.hold)
    }

    pub(super) fn release(
        &self,
        storage: PointerValue<'ctx>,
        footprint: &DescriptorFootprint,
    ) -> Result<(), String> {
        self.visit(storage, footprint, self.runtime.release)
    }

    fn visit(
        &self,
        storage: PointerValue<'ctx>,
        footprint: &DescriptorFootprint,
        operation: FunctionValue<'ctx>,
    ) -> Result<(), String> {
        visit_descriptors(self.context, self.builder, storage, footprint, &mut |builder, view| {
            let queried = builder.build_call(self.runtime.view_owner, &[view.into()], "capture_slot_owner")
                .map_err(builder_error)?;
            let owner = queried.try_as_basic_value().basic()
                .ok_or("capture slot owner query produced no pointer")?;
            builder.build_call(operation, &[owner.into()], "").map_err(builder_error)?;
            Ok(())
        })
    }

    /// New roots are acquired before any previous root is released, even
    /// when both values carry the same descriptor. After this hook the
    /// caller installs the exact staged value without another evaluation.
    pub(super) fn before_external_slot_replacement(
        &self,
        next: PointerValue<'ctx>,
        previous: Option<PointerValue<'ctx>>,
        footprint: &DescriptorFootprint,
    ) -> Result<(), String> {
        self.acquire(next, footprint)?;
        if let Some(previous) = previous {
            self.release(previous, footprint)?;
        }
        Ok(())
    }

    /// Trace-owned storage does not create external roots. Its complete
    /// typed storage has already been committed; transient roots used to
    /// construct it are released only after this point.
    pub(super) fn after_owned_cell_replacement(&self) -> Result<(), String> {
        self.builder.build_call(self.runtime.collect, &[], "").map_err(builder_error)?;
        Ok(())
    }
}
