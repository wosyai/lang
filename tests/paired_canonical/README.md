This is an integration fixture, not an alternate implementation of Check.

* Extract Dev3 commit `5caeb472` with `git archive` into a scratch directory.
  Run `python stage_emitter.py <scratch>` and build its normal `wosy` binary
  (default features). Do not patch an active checkout.
* Build the Dev6 example: `cargo build --release -p wosy-daemon --example paired_check_graph_fixture`.
* Run `python acceptance.py <patched-wosy> <Dev3-wosy-with-provider> <independent-incumbent-wosy> <Dev6-example>`.
  The provider binary must use the same Dev3 source pin and expose the private evaluator. The incumbent runs its normal standalone Check.
* The fixture separately invokes the canonical loader, the Dev6 graph consumer,
  and the real checker. It compares fresh, resumed, leaf-edited, and cold
  reports using independently opened SurrealKV stores. It examines the real
  evaluator's consumed-checkpoint receipt, not execution time. In the pinned evaluator, named proofs produce no resumable checkpoint: parity for named proofs is verified separately from actual transitive startup reuse.
* This is deliberately not proof that the installed CLI uses the adapter.
  `../installed_main_flow_check.py` exercises the packaged normal CLI, including
  output, lock custody, missing/corrupt companion, and valid/refuted source proofs.

Packaged CLI v2 acceptance (distinct from the isolated probe above): apply
`dev3-installed-v2.patch` to a pristine disposable archive of Dev3
`5caeb472`. Build the Dev6 owner binary first; install it at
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
