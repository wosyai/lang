# Exclusive reborrow at a call after a branch

These standalone inputs separate the lifetime of the local handle `view`
from the lifetime of its owner, either a scalar or element zero of a fixed
array. They are diagnostic reproductions, not a passing manifest. To replay,
use a fresh copy of the `runtime_array_native` or `runtime_array_wasm`
project and its builder and runner; set the target root to `src/main.w` and
use one input as that file. Build first. Run only the three **valid**
variants if they build. Their entry points check both calls, not just normal
process termination.

| Variant | Requirement | Observed at 87282482 on Native Linux and WASI |
|---|---|---|
| plain | Same live parent, no earlier join: results 14 and 14. | Built and ran for both owner kinds. |
| neutral | A nested branch updates only an ordinary scalar; neither holder nor owner changes. Results 14 and 14. | Both builds rejected the child at 10:43 (B0003). This is not the expected language result. |
| alternate | One reachable arm selects a different, still-live owner. Results must be 14 and 18, never 14 twice. A singleton certificate cannot represent both alternatives. | Both builds rejected at 10:43. No runtime result obtained. |
| expired | The alternate owner goes out of scope before the child is created. Must not run. | Rejected at 10:43, identically to the valid alternate. This alone is not evidence of proving death of the owner. |
| conflict | A direct write to the owner occurs while the exclusive handle is still needed. Must not run. | Rejected at the write 9:5 with origin at 6:17. The array case also reported two later missing origins. |

The hashes and observations describe the existing compiler, not a correction.
The live path in the neutral case enters the nested branch for input 13;
input 11 skips it. A later write to `status` overwrites its provisional value.
These cases do not exercise runtime-array extent propagation or the complete
application. No case makes a successful build of either invalid input an
acceptable outcome.

### Named child: before and after last use

For each owner kind, run `bound` and `bound-after`, but **only build**
`bound-conflict`. All three use a named exclusive child initialized from
the same parent. In `bound-conflict` the parent is written before the
callee reads the child; in `bound-after` the write is after the call.
These sources intentionally omit the unrelated earlier join so that a
rejection at the write can be distinguished from failure to form the child.

On both targets, the plain, bound and bound-after controls checked results
14 and 14. All four bound-conflict builds reported the parent at 10:45 and
the origin of its competing child at 10:33. A subsequent missing-origin
diagnostic at 10:78 was not used as the oracle. This proves the ordering
control on this path, not that the parent can already be recovered across
the earlier join.
