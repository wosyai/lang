//! Transfer the typed exclusive-loan contract to LLVM memory accesses without
//! changing pointer ABI contracts or adding a runtime test.
use std::collections::{BTreeMap, HashMap, HashSet};

use inkwell::attributes::{Attribute, AttributeLoc};
use inkwell::basic_block::BasicBlock;
use inkwell::module::Linkage;

use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Module;
use inkwell::values::{BasicValue, BasicValueEnum, CallSiteValue, FunctionValue, InstructionOpcode, InstructionValue};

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

// Whole-invocation noalias is stronger than an ordinary last-use loan.
// Only infer it for a closed recurrence that carries the same two live
// checked loans in the same roles on its only backedge.
fn checked_helper_has_no_external_access(callee: FunctionValue<'_>) -> bool {
    if callee.get_name().to_bytes() != super::CHECKED_NON_NULL.as_bytes()
        || callee.get_linkage() != Linkage::Internal
    {
        return false;
    }
    let Some(entry) = callee.get_first_basic_block() else { return false };
    for block in callee.get_basic_blocks() {
        for inst in block.get_instructions() {
            match inst.get_opcode() {
                InstructionOpcode::Alloca | InstructionOpcode::ICmp | InstructionOpcode::Br
                | InstructionOpcode::Return | InstructionOpcode::Unreachable => {}
                InstructionOpcode::Load | InstructionOpcode::Store => {
                    let Some(address) = operand(inst, u32::from(inst.get_opcode() == InstructionOpcode::Store)) else { return false };
                    if !address.as_instruction_value().is_some_and(|alloca|
                        alloca.get_opcode() == InstructionOpcode::Alloca && alloca.get_parent() == Some(entry))
                    {
                        return false;
                    }
                }
                InstructionOpcode::Call => {
                    let Some(panic) = CallSiteValue::try_from(inst).ok().and_then(|call| call.get_called_fn_value())
                        else { return false };
                    if panic.get_name().to_bytes() != super::CORE_SYSTEM_PANIC_SYMBOL.as_bytes()
                        || panic.count_params() != 0
                        || panic.get_enum_attribute(
                            AttributeLoc::Function, Attribute::get_named_enum_kind_id("noreturn"),
                        ).is_none()
                    {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

fn invariant_tail_loans<'ctx>(
    function: FunctionValue<'ctx>,
    formals: &[BasicValueEnum<'ctx>],
    references: &BTreeMap<usize, ScalarReferenceMutability>,
    forwarded: Option<FunctionValue<'ctx>>,
    accesses: &[(InstructionValue<'ctx>, usize)],
) -> bool {
    if function.get_type().get_return_type().is_some()
        || references.len() != 2
        || formals.iter().enumerate().any(|(i, value)| value.is_pointer_value() != references.contains_key(&i))
        || (forwarded.is_none() && !accesses.iter().any(|(access, i)| access.get_opcode() == InstructionOpcode::Store
            && references[i] == ScalarReferenceMutability::Mutable))
    {
        return false;
    }
    let Some(entry) = function.get_first_basic_block() else { return false };
    let mut recurrence = None;
    let mut terminal_panics = HashSet::new();
    for block in function.get_basic_blocks() {
        for inst in block.get_instructions() {
            match inst.get_opcode() {
                InstructionOpcode::Call => {
                    let Some(callee) = CallSiteValue::try_from(inst).ok().and_then(|call| call.get_called_fn_value())
                        else { return false };
                    if callee == forwarded.unwrap_or(function) {
                        if recurrence.is_some() || !references.keys().all(|&i| {
                            operand(inst, i as u32).and_then(|value| address_formal(value, formals, function)) == Some(i)
                                && operand(inst, i as u32).is_some_and(|value| {
                                    // A GEP derived from the same formal isn't the same loan.
                                    value == formals[i] || value.as_instruction_value()
                                        .is_some_and(|load| load.get_opcode() == InstructionOpcode::Load)
                                })
                        }) {
                            return false;
                        }
                        let Some(next) = inst.get_next_instruction() else { return false };
                        match next.get_opcode() {
                            InstructionOpcode::Return => {}
                            InstructionOpcode::Br if next.get_operands().filter_map(|operand| operand?.block())
                                .all(|target| target.get_first_instruction().is_some_and(|ret| ret.get_opcode() == InstructionOpcode::Return))
                                && next.get_num_operands() == 1 => {}
                            _ => return false,
                        }
                        recurrence = Some((block, inst));
                    } else if callee.get_name().to_bytes() == super::CORE_SYSTEM_PANIC_SYMBOL.as_bytes()
                        && callee.count_params() == 0
                        && inst.get_next_instruction().is_some_and(|next| next.get_opcode() == InstructionOpcode::Unreachable)
                    {
                        terminal_panics.insert(block);
                    } else if !checked_helper_has_no_external_access(callee) {
                        return false;
                    }
                }
                InstructionOpcode::Load | InstructionOpcode::Store => {
                    let is_store = inst.get_opcode() == InstructionOpcode::Store;
                    let Some(address) = operand(inst, u32::from(is_store)) else { return false };
                    let stack_slot = address.as_instruction_value().is_some_and(|alloca|
                        alloca.get_opcode() == InstructionOpcode::Alloca && alloca.get_parent() == Some(entry));
                    if !stack_slot && !accesses.iter().any(|(access, _)| *access == inst) {
                        return false;
                    }
                    if (!is_store && inst.get_type().is_pointer_type())
                        || (is_store && operand(inst, 0).is_some_and(|value| value.is_pointer_value()))
                    {
                        if !stack_slot || entry_slot_formal(address, formals, function).is_none() {
                            return false;
                        }
                    }
                }
                InstructionOpcode::IntToPtr | InstructionOpcode::PtrToInt | InstructionOpcode::AddrSpaceCast
                | InstructionOpcode::AtomicCmpXchg | InstructionOpcode::AtomicRMW | InstructionOpcode::Fence
                | InstructionOpcode::Invoke | InstructionOpcode::CallBr | InstructionOpcode::VAArg => return false,
                _ => {}
            }
        }
    }
    let Some((tail, _)) = recurrence else { return false };

    // After either loan is used, every normal continuation reaches the
    // invariant self call. A terminating panic does not permit more accesses.
    fn reaches_tail<'ctx>(
        block: BasicBlock<'ctx>, tail: BasicBlock<'ctx>, panics: &HashSet<BasicBlock<'ctx>>,
        visiting: &mut HashSet<BasicBlock<'ctx>>, memo: &mut HashMap<BasicBlock<'ctx>, bool>,
    ) -> bool {
        if block == tail || panics.contains(&block) { return true }
        if let Some(result) = memo.get(&block) { return *result }
        if !visiting.insert(block) { return false }
        let result = block.get_terminator().is_some_and(|terminator| {
            terminator.get_opcode() == InstructionOpcode::Br
                && terminator.get_operands().filter_map(|operand| operand?.block())
                    .all(|target| reaches_tail(target, tail, panics, visiting, memo))
        });
        visiting.remove(&block);
        memo.insert(block, result);
        result
    }
    let mut memo = HashMap::new();
    accesses.iter().all(|(access, _)| access.get_parent()
        .is_some_and(|block| reaches_tail(block, tail, &terminal_panics, &mut HashSet::new(), &mut memo)))
}

pub(super) fn annotate<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    functions: &BTreeMap<String, FunctionValue<'ctx>>,
    signatures: &BTreeMap<String, ScalarType>,
) -> Result<(), String> {
    let scope_kind = context.get_kind_id("alias.scope");
    let noalias_kind = context.get_kind_id("noalias");
    let mut stable = Vec::new();
    let mut wrappers = Vec::new();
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
        if accesses.is_empty() {
            wrappers.push((*function, formals, references));
            continue;
        }
        if used.len() < 2 { continue; }
        if invariant_tail_loans(*function, &formals, &references, None, &accesses) {
            stable.push((*function, references.clone()));
        }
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
    // A closed forwarding wrapper must pass the identical, same-role loans
    // intact to an already-verified recurrence. This carries the contract
    // through inlining without assuming every caller of a checked API is closed.
    loop {
        let mut added = Vec::new();
        wrappers.retain(|(function, formals, references)| {
            if stable.iter().any(|(callee, expected)| expected == references
                && invariant_tail_loans(*function, formals, references, Some(*callee), &[]))
            {
                added.push((*function, references.clone()));
                false
            } else {
                true
            }
        });
        if added.is_empty() { break }
        stable.extend(added);
    }
    let kind = Attribute::get_named_enum_kind_id("noalias");
    for (function, references) in stable {
        for (index, mutability) in references {
            if mutability == ScalarReferenceMutability::Mutable {
                function.add_attribute(AttributeLoc::Param(index as u32), context.create_enum_attribute(kind, 0));
            }
        }
    }
    Ok(())
}
