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
