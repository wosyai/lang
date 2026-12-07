//! The lexical capture bridge links only into a partition which constructs an
//! owned frame. Capture-free and proven-local bodies do not request it.

use super::*;
use inkwell::memory_buffer::MemoryBuffer;

const SOURCE: &str = include_str!("owned_capture_runtime.ll");
const COMPILER_SYMBOLS: &[&str] = &[
    "__wosy_capture_new",
    "__wosy_capture_initialize",
    "__wosy_capture_payload",
    "__wosy_capture_hold",
    "__wosy_capture_view_owner",
    "__wosy_capture_hold_view",
    "__wosy_capture_mark_edge",
    "__wosy_capture_collect",
    "__wosy_capture_release",
];

pub(super) struct CaptureRuntime<'ctx> {
    pub(super) new: FunctionValue<'ctx>,
    pub(super) initialize: FunctionValue<'ctx>,
    pub(super) payload: FunctionValue<'ctx>,
    pub(super) hold: FunctionValue<'ctx>,
    pub(super) view_owner: FunctionValue<'ctx>,
    pub(super) hold_view: FunctionValue<'ctx>,
    pub(super) mark_edge: FunctionValue<'ctx>,
    pub(super) collect: FunctionValue<'ctx>,
    pub(super) release: FunctionValue<'ctx>,
}

impl<'ctx> CaptureRuntime<'ctx> {
    pub(super) fn link(
        context: &'ctx Context,
        partition: &Module<'ctx>,
    ) -> Result<Self, String> {
        let current = COMPILER_SYMBOLS.iter().map(|name| partition.get_function(name)).collect::<Vec<_>>();
        if current.iter().all(Option::is_none) {
            let contents = MemoryBuffer::create_from_memory_range_copy(SOURCE.as_bytes(), "owned_captures");
            let runtime = context.create_module_from_ir(contents)
                .map_err(|error| error.to_string())?;
            runtime.set_data_layout(&partition.get_data_layout());
            runtime.set_triple(&partition.get_triple());
            runtime.verify().map_err(|error| error.to_string())?;
            partition.link_in_module(runtime).map_err(|error| error.to_string())?;
            for name in COMPILER_SYMBOLS {
                let function = partition.get_function(name)
                    .ok_or_else(|| format!("missing linked capture runtime operation {name}"))?;
                function.set_linkage(Linkage::Internal);
            }
        }
        let find = |name: &str| {
            let function = partition.get_function(name)
                .ok_or_else(|| format!("capture runtime collision at {name}"))?;
            if function.get_linkage() != Linkage::Internal || function.count_basic_blocks() == 0 {
                return Err(format!("capture runtime operation {name} is not its linker-owned definition"));
            }
            Ok(function)
        };
        Ok(Self {
            new: find("__wosy_capture_new")?,
            initialize: find("__wosy_capture_initialize")?,
            payload: find("__wosy_capture_payload")?,
            hold: find("__wosy_capture_hold")?,
            view_owner: find("__wosy_capture_view_owner")?,
            hold_view: find("__wosy_capture_hold_view")?,
            mark_edge: find("__wosy_capture_mark_edge")?,
            collect: find("__wosy_capture_collect")?,
            release: find("__wosy_capture_release")?,
        })
    }
}


#[derive(Clone, Copy)]
pub(super) struct CaptureNode<'ctx> {
    pub(super) identity: PointerValue<'ctx>,
    pub(super) payload: PointerValue<'ctx>,
}

/// Active compiler-side managed storage. Each authored declaration gets one
/// node in its dynamic invocation. Inherited legs carry the same node but
/// cannot release the declaring invocation's root on their own scope exit.
#[derive(Default)]
pub(super) struct ActiveCaptureCells<'ctx> {
    live: BTreeMap<crate::scalar::ReferenceBindingId, CaptureNode<'ctx>>,
    scopes: Vec<Vec<(crate::scalar::ReferenceBindingId, bool)>>,
}

impl<'ctx> ActiveCaptureCells<'ctx> {
    pub(super) fn enter(&mut self) {
        self.scopes.push(Vec::new());
    }

    pub(super) fn record(
        &mut self,
        identity: crate::scalar::ReferenceBindingId,
        node: CaptureNode<'ctx>,
        declares_root: bool,
    ) -> Result<(), String> {
        if self.live.contains_key(&identity) {
            return Err("duplicate managed storage for one live capture binding".into());
        }
        self.scopes.last_mut().ok_or("capture storage has no lexical scope")?
            .push((identity.clone(), declares_root));
        self.live.insert(identity, node);
        Ok(())
    }

    pub(super) fn nodes(&self) -> &BTreeMap<crate::scalar::ReferenceBindingId, CaptureNode<'ctx>> {
        &self.live
    }

    pub(super) fn owns_declaring_root(&self, node: CaptureNode<'ctx>) -> bool {
        self.scopes.iter().flatten().any(|(id, declares_root)| {
            *declares_root && self.live.get(id).is_some_and(|present|
                present.identity == node.identity && present.payload == node.payload)
        })
    }

    /// The roots returned here, and only those, are released by the source
    /// block's cleanup. Return/assignment obligations have been handed on.
    pub(super) fn leave(&mut self) -> Result<Vec<CaptureNode<'ctx>>, String> {
        let scope = self.scopes.pop().ok_or("capture storage scope was not entered")?;
        let mut owned = Vec::new();
        for (identity, declares_root) in scope.into_iter().rev() {
            let released = self.live.remove(&identity)
                .ok_or("managed storage disappeared before its lexical scope exit")?;
            if declares_root {
                owned.push(released);
            }
        }
        Ok(owned)
    }
}

// No Clone or Copy: the runtime acquired exactly one temporary root.
pub(super) struct SelectedFrameRoot<'ctx>(PointerValue<'ctx>);

impl<'ctx> CaptureRuntime<'ctx> {
    pub(super) fn reserve_storage(
        &self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        layout: (u64, u64),
    ) -> Result<CaptureNode<'ctx>, String> {
        let word = context.i64_type();
        let args = [word.const_int(layout.0, false).into(), word.const_int(layout.1, false).into()];
        let created = builder.build_call(self.new, &args, "capture_allocation").map_err(builder_error)?;
        let identity = created.try_as_basic_value().basic()
            .ok_or("managed capture allocation returned no node")?.into_pointer_value();
        let payload = builder.build_call(self.payload, &[identity.into()], "capture_payload")
            .map_err(builder_error)?.try_as_basic_value().basic()
            .ok_or("managed capture allocation returned no payload")?.into_pointer_value();
        Ok(CaptureNode { identity, payload })
    }

    pub(super) fn publish_storage(
        &self,
        context: &'ctx Context,
        builder: &Builder<'ctx>,
        node: CaptureNode<'ctx>,
        trace: Option<FunctionValue<'ctx>>,
        drop: Option<FunctionValue<'ctx>>,
    ) -> Result<(), String> {
        let pointer = |callback: Option<FunctionValue<'ctx>>| {
            callback.map(|function| function.as_global_value().as_pointer_value())
                .unwrap_or_else(|| context.ptr_type(AddressSpace::default()).const_null())
        };
        let params = [node.identity.into(), pointer(trace).into(), pointer(drop).into()];
        builder.build_call(self.initialize, &params, "").map_err(builder_error)?;
        Ok(())
    }

    pub(super) fn adopt_temporary_view(
        &self,
        builder: &Builder<'ctx>,
        view: PointerValue<'ctx>,
    ) -> Result<SelectedFrameRoot<'ctx>, String> {
        let owner = builder.build_call(self.view_owner, &[view.into()], "temporary_capture_root")
            .map_err(builder_error)?.try_as_basic_value().basic()
            .ok_or("temporary capture did not return its owner")?.into_pointer_value();
        Ok(SelectedFrameRoot(owner))
    }

    pub(super) fn retain_selected_view(
        &self,
        builder: &Builder<'ctx>,
        selected_view: PointerValue<'ctx>,
    ) -> Result<SelectedFrameRoot<'ctx>, String> {
        let held = builder.build_call(self.hold_view, &[selected_view.into()], "selected_capture_root")
            .map_err(builder_error)?.try_as_basic_value().basic()
            .ok_or("selected capture retention did not return its owner")?.into_pointer_value();
        Ok(SelectedFrameRoot(held))
    }

    pub(super) fn release_selected_view(
        &self,
        builder: &Builder<'ctx>,
        selected: SelectedFrameRoot<'ctx>,
    ) -> Result<(), String> {
        builder.build_call(self.release, &[selected.0.into()], "").map_err(builder_error)?;
        Ok(())
    }

    pub(super) fn release_storage(
        &self,
        builder: &Builder<'ctx>,
        node: CaptureNode<'ctx>,
    ) -> Result<(), String> {
        builder.build_call(self.release, &[node.identity.into()], "").map_err(builder_error)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn links_owned_capture_runtime_into_partition_once_and_hides_symbols() {
        let context = Context::create();
        let module = context.create_module("owned_captures");
        configure_pointer_layout(&module, ScalarTargetLayout::WASM32).unwrap();
        assert!(module.get_function("__wosy_capture_new").is_none());
        let initial = CaptureRuntime::link(&context, &module).unwrap();
        declare_core_runtime(&context, &module);
        let repeat = CaptureRuntime::link(&context, &module).unwrap();
        assert_eq!(initial.new, repeat.new);
        assert_eq!(initial.release, repeat.release);
        let text = module.print_to_string().to_string();
        assert_eq!(text.matches("define internal ptr @__wosy_capture_new(").count(), 1, "{text}");
        module.verify().unwrap();
    }
}
