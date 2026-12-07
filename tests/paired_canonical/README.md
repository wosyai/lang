This is an integration fixture, not an alternate implementation of Check.

* Extract Dev3 commit recorded in `dev3.pin` with `git archive` into a scratch directory.
  Run `python stage_emitter.py <scratch>` and build its normal `wosy` binary
  (default features). Do not patch an active checkout.
* Build the Dev6 example: `cargo build --release -p wosy-daemon --example paired_check_graph_fixture`.
* Run `python acceptance.py <patched-wosy> <Dev3-wosy-with-provider> <independent-incumbent-wosy> <Dev6-example>`.
  The provider binary must use the same Dev3 source pin and expose the private evaluator. The incumbent runs its normal standalone Check.
* The fixture separately invokes the canonical loader, the Dev6 graph consumer,
  and the real checker. It compares fresh, resumed, leaf-edited, and cold
  reports using independently opened SurrealKV stores. It examines the real
  evaluator's consumed-checkpoint receipt, not execution time. The pinned evaluator produces and consumes continuations for both ordinary startup and named proofs.
* This is deliberately not proof that the installed CLI uses the adapter.
  `../installed_main_flow_check.py` exercises the packaged normal CLI, including
  output, lock custody, missing/corrupt companion, and valid/refuted source proofs.

Packaged CLI v2 acceptance (distinct from the isolated probe above): apply
`dev3-installed-v2.patch` to a pristine disposable archive of Dev3
as selected by `dev3.pin`. Build the Dev6 owner binary first; install it at
`libexec/wosy-main-flow-owner`. Build the archived CLI with its exact BLAKE3
digest in `WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3`, install at `bin/wosy`,
then run `../installed_main_flow_check.py <bin/wosy> <unpaired-incumbent>`.
The ordinary command keeps the canonical prepared evaluator and report
publisher in the original process. Only the selected graph/inputs and the
producer-owned continuation cross the project-store custody channel.

To run packaged parity automatically, invoke `run_packaged.sh DEV3_GIT_DIR
SHARED_CARGO_TARGET STAGING_PARENT`. This builds its *own* unbound oracle from
the exact same source pin. The staging parent must share a filesystem with
the Cargo target so the small temporary installation can hardlink executables.
Set `WOSY_BUILD_SLOT` to the shared build wrapper and `WOSY_B3SUM` to a
BLAKE3 file-hashing program if `b3sum` is not installed.

The uninstrumented installed binary is tested separately from a disposable
observer binary. The observer records the canonical evaluator's actual
receipt after the owner commits it: reopening in fresh processes, valid and
refuted proofs, leaf invalidation, and byte-identical diagnostics against the
independent incumbent. The uninstrumented package also runs a real Native64
Parse/Build/Run/Check/Run lifecycle with its declared builder and runner, and
checks that running Check neither rewrites the Build manifest nor changes the
artifact. This is command independence and parity evidence, not evidence that
the four commands already share preparation nodes.

## Distinguish source reuse from Check query reuse

The Dev6 Linux CLI's ordinary opt-in Parse reads an acknowledged authored CST
from the existing Build source store, only for the same project, target, entry
path, source digest and parser policy. It leaves other project files out of the
root-only Parse key. The incremental-generations test uses the public command
and checks warm/cold byte equality, an unrelated dependency edit, parser-policy
mismatch, and fresh diagnostics after an entry edit.

The daemon regression `ordinary_edit_reparses_only_changed_leaf_and_keeps_independent_subgraphs`
uses real client preparation and daemon publication. An edit to an imported leaf
parses 1 of 5 files, reuses the other 4 authored CSTs, changes semantic module roots
only for the leaf and its two dependents, keeps the two independent module roots,
and produces the same graph root as preparing cold. This test isn't a claim
about Check queries: the pinned installed Check provider still prepares its own
input and restores an exact whole-startup continuation.

Acceptance for incremental Check must additionally edit one provider in a
project with two independent providers, on each supported layout. An observer
at the actual Dev3 query work/restore boundary must independently report the
changed provider and its consumers recomputed and the unrelated owners restored
without evaluation. The resulting report and diagnostics must match a cold
Check of the same edited project. A fresh receipt after invalidating the whole
startup is not evidence of this.
