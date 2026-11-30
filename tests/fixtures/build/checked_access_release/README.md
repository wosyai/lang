# Dev4 checked-access evidence

| Spec | Requirement | Implementation | Evidence |
| --- | --- | --- | --- |
| D-0033 and stdlib checked access | Ordinary Wosy code owns the null and bounds failure policy, including with no explicit stdlib import | The release component supplies `check_non_null_address` and `check_index_in_extent`. LLVM supplies the evaluated address and full `u64` index and count. | `main.w` builds and runs with no explicit import. `null_dereference.w`, `runtime_bound_read.w`, `wide_fixed_write.w`, and `callable_bound.w` build and terminate with exit 1. |
| D-0033 and base-language array extents | Observe the actual construction count and preserve its full width. Guard checked array views before observing their count. | `core.array_len` reads local runtime extents, uses the declared count for fixed arrays, and guards checked dereferences before exposing their extent. | `extent.w` checks local runtime arrays, module fixed arrays, and checked views. `null_extent.w` traps even with a type-known fixed extent. |
| D-0033 and base-language type checking | Reject invalid sources before emitting an artifact | The type checker diagnoses a Boolean index at the index expression. | `invalid_index_type.w` expects B0003 and the source location from Build. |
| D-0033 and array/stored-place evaluation | Preserve single evaluation, place identity, and callable selection order | The prepared LLVM routes use the selected address and its real extent for reads, writes, and calls. | `main.w`, `runtime_rebound.w`, `selected_values.w`, `shared_field.w`, `exclusive_field.w`, `combined_selection.w`, and `callable_selection.w`. |
| D-0033 and D-0014 | Erase symbolic requirements and remove ordinary trap branches only when the checker proves the failure impossible | The standalone Dev4 CLI supplies Build/Run and links the runtime guards. It has neither the symbolic Check command nor the `core.require` operation. | Pending integrated proof-elision and requirement-erasure evidence. This fixture covers guarded runtime behavior. |

The fixture runs every source through `wosy build` on Native64 and WASI.
It uses `wosy run` when Build succeeds and checks the exit status plus exact
empty streams for both ordinary completion and runtime traps.
