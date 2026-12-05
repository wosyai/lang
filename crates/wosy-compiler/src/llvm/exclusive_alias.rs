//! Transfer the typed exclusive-loan contract to LLVM memory accesses without
//! changing pointer ABI contracts or adding a runtime test.
use std::collections::BTreeMap;

use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Module;
use inkwell::values::{BasicValue, BasicValueEnum, FunctionValue, InstructionOpcode, InstructionValue};

use crate::scalar::ScalarReferenceMutability;
use crate::ScalarType;

fn operand<'ctx>(instruction: InstructionValue<'ctx>, index: u32) -> Option<BasicValueEnum<'ctx>> {
    instruction.get_operand(index)?.value()
}

// Only follow an ordinary entry-block stack slot whose address is used
// solely for direct loads and its one initialization from a formal.
fn entry_slot_formal<'ctx>(
    slot: BasicValueEnum<'ctx>,
    formals: &[BasicValueEnum<'ctx>],
    function: FunctionValue<'ctx>,
) -> Option<usize> {
    let allocation = slot.as_instruction_value()?;
    if allocation.get_opcode() != InstructionOpcode::Alloca
        || allocation.get_parent() != function.get_first_basic_block()
    {
        return None;
    }
    let mut origin = None;
    let mut next = allocation.get_first_use();
    while let Some(usage) = next {
        next = usage.get_next_use();
        let user = usage.get_user();
        let instruction = if user.is_instruction_value() {
            user.into_instruction_value()
        } else {
            BasicValueEnum::try_from(user).ok()?.as_instruction_value()?
        };
        match instruction.get_opcode() {
            InstructionOpcode::Load if operand(instruction, 0) == Some(slot) => {}
            InstructionOpcode::Store
                if operand(instruction, 1) == Some(slot)
                    && instruction.get_parent() == function.get_first_basic_block()
                    && origin.is_none() =>
            {
                let stored = operand(instruction, 0)?;
                origin = Some(formals.iter().position(|value| *value == stored)?);
            }
            _ => return None,
        }
    }
    origin
}

fn address_formal<'ctx>(
    mut value: BasicValueEnum<'ctx>,
    formals: &[BasicValueEnum<'ctx>],
    function: FunctionValue<'ctx>,
) -> Option<usize> {
    loop {
        if let Some(index) = formals.iter().position(|arg| *arg == value) {
            return Some(index);
        }
        let instruction = value.as_instruction_value()?;
        match instruction.get_opcode() {
            InstructionOpcode::IntToPtr | InstructionOpcode::BitCast | InstructionOpcode::GetElementPtr => {
                value = operand(instruction, 0)?;
            }
            InstructionOpcode::Load => return entry_slot_formal(operand(instruction, 0)?, formals, function),
            _ => return None,
        }
    }
}

pub(super) fn annotate<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    functions: &BTreeMap<String, FunctionValue<'ctx>>,
    signatures: &BTreeMap<String, ScalarType>,
) -> Result<(), String> {
    let scope_kind = context.get_kind_id("alias.scope");
    let noalias_kind = context.get_kind_id("noalias");
    for (name, function) in functions {
        let Some(entry) = function.get_first_basic_block() else { continue };
        let Some(ScalarType::Callable { parameters, .. }) = signatures.get(name) else { continue };
        let references = parameters.iter().enumerate().filter_map(|(i, ty)| match ty {
            ScalarType::CheckedReference { mutability, .. } => Some((i, *mutability)),
            _ => None,
        }).collect::<BTreeMap<_, _>>();
        if references.len() < 2 || !references.values().any(|value| *value == ScalarReferenceMutability::Mutable) {
            continue;
        }
        let formals = function.get_param_iter().collect::<Vec<_>>();
        let mut accesses = Vec::new();
        for instruction in function.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
            let address = match instruction.get_opcode() {
                InstructionOpcode::Load => operand(instruction, 0),
                InstructionOpcode::Store => operand(instruction, 1),
                _ => None,
            };
            if let Some((address, formal)) = address.and_then(|address| {
                address_formal(address, &formals, *function).map(|formal| (address, formal))
            }) {
                if address.is_pointer_value() && references.contains_key(&formal) {
                    accesses.push((instruction, formal));
                }
            }
        }
        // Do not introduce any marker without two traced arguments.
        let used = accesses.iter().map(|(_, formal)| *formal).collect::<std::collections::BTreeSet<_>>();
        if used.len() < 2 { continue; }
        let domain = context.metadata_node(&[context.metadata_string(&format!("wosy.exclusive.{name}")).into()]);
        let scopes = used.iter().map(|formal| {
            let scope = context.metadata_node(&[
                context.metadata_string(&format!("wosy.exclusive.{name}.arg{formal}")).into(), domain.into(),
            ]);
            (*formal, scope)
        }).collect::<BTreeMap<_, _>>();
        let decl = Intrinsic::find("llvm.experimental.noalias.scope.decl")
            .and_then(|intrinsic| intrinsic.get_declaration(module, &[]))
            .ok_or_else(|| "LLVM noalias scope declaration unavailable".to_owned())?;
        let builder = context.create_builder();
        builder.position_before(&entry.get_first_instruction().ok_or_else(|| "missing function entry".to_owned())?);
        for scope in scopes.values() {
            let list = context.metadata_node(&[(*scope).into()]);
            builder.build_call(decl, &[list.into()], "").map_err(|error| error.to_string())?;
        }
        for (instruction, formal) in accesses {
            let scope = context.metadata_node(&[scopes[&formal].into()]);
            instruction.set_metadata(scope, scope_kind).map_err(|error| format!("{error:?}"))?;
            let peers = scopes.iter().filter(|(other, _)| **other != formal
                && (references[&formal] == ScalarReferenceMutability::Mutable
                    || references[other] == ScalarReferenceMutability::Mutable))
                .map(|(_, scope)| (*scope).into()).collect::<Vec<_>>();
            if !peers.is_empty() {
                instruction.set_metadata(context.metadata_node(&peers), noalias_kind)
                    .map_err(|error| format!("{error:?}"))?;
            }
        }
    }
    Ok(())
}
