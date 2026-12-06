This is an integration fixture, not an alternate implementation of Check.

* Extract Dev3 commit `5caeb472` with `git archive` into a scratch directory.
  Run `python stage_emitter.py <scratch>` and build its normal `wosy` binary
  (default features). Do not patch an active checkout.
* Build the Dev6 example: `cargo build --release -p wosy-daemon --example paired_check_graph_fixture`.
* Run `python acceptance.py <patched-wosy> <unpaired-official-Dev3-wosy> <Dev6-example>`.
  The official executable must have the same Dev3 source pin and built-in Check.
* The fixture separately invokes the canonical loader, the Dev6 graph consumer,
  and the real checker. It compares fresh, resumed, leaf-edited, and cold
  reports using independently opened SurrealKV stores. It examines the real
  evaluator's consumed-checkpoint receipt, not execution time.
* This is deliberately not proof that the installed CLI uses the adapter.
  `../installed_main_flow_check.py` exercises the packaged normal CLI, including
  output, lock custody, missing/corrupt companion, and valid/refuted source proofs.
