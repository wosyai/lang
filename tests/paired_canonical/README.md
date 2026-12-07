# Installed canonical Check exchange

The release driver applies `dev3-installed-v3.patch` to a disposable archive
of `dev3.pin`. The separate `dev3-typed-boolean-query.patch` supplies the
evaluator-side Boolean receipt seam, without changing its evaluation rules.
The typed float patch extends that seam to comparisons over observable binary32
and binary64 atoms, with width and bits preserved. The reached-atom patch lets the original
short-circuit walk reuse exact pure atom results only on the edge it visits.
Check keeps the same Dev3 preparation, evaluator and diagnostic
publisher as the unpaired compiler. The Dev6 companion holds the normal local
store custody. It never synthesizes Check results or parses proof payloads.

The store interns immutable typed-query results in SurrealKV. The key binds
the evaluator image, selected target/profile configuration, provider-owned
semantic query key, and exact immutable results of previously confirmed
direct dependencies. Neither the selected source revision nor a mutable
whole-program startup slot is a query key. A cache offer does not count as
a restore; the evaluator reports a restore only after accepting its bytes.
Cold paths still use the same evaluator; other Check states are not covered
by this codec until their evaluator supplies typed identities and receipts.

Run `run_packaged.sh DEV3_GIT_DIR SHARED_CARGO_TARGET STAGING_PARENT`. In the
development environment set `WOSY_BUILD_SLOT` to the Linux build wrapper
and make the installed Clang available on the parent command's `PATH`
for the real configured Build/Run fixture;
only compile/link sections and actual public Build invocations acquire it. The tests exercise installed
custody and stdout/stderr/exit parity, malformed input, mixed warm/cold
query work across fresh processes, and build/run independence. Test-only
receipt logging is separately linked, never part of the release executable.

The mixed-revision fixture changes provider A while providing independent
B and C plus D depending on A. Verification requires A and D to evaluate,
B and C to restore without evaluating those queries, and ordinary Check
publication to match an independent cold run for Native64 and WASM32.
The mixed Boolean/integer variant requires the same behavior for a pure
Boolean comparison and its downstream negation. Literal Booleans, observed
scalar storage reads, integer comparisons, negation and Boolean equality
and float comparisons can supply receipts. For short-circuit initializers
without reached calls, atom receipts avoid evaluating reused pure atoms;
the original Dev3 walk still selects the edge and does not visit skipped
operands. Calls, lexical values and unobserved state remain evaluated normally. This is
not the full Phase 6 graph.

Pure consumers that depend only on an exact resolved primitive bind a typed
value fact separately from the producer's proof receipt. The companion admits
that fact only from a producer saved or accepted in the current evaluator
exchange. The canonical evaluator still decides what was reached and
observed. Equality preserves kind, width, exact bits and evaluator identity,
not arbitrary normalized diagnostic or proof data. The installed matrix
compares a rewritten producer yielding the same value and another yielding a
different value, before checking cold diagnostic parity on both layouts.


The separate `tests/ordinary_incremental_lifecycle.py` witness expects an
installed executable that exposes the canonical Check provider and the
ordinary incremental Build path together. It exercises all four real
commands with incremental mode enabled on one workspace. It requires Check
and Parse to leave the selected Build generation untouched and verifies
the unchanged LLVM is actually restored for a second Build. It does not
claim that an opaque configured builder was skipped.

The ordinary tool-input matrix qualifies the unified executable separately
from the Check observation image. It exercises real native and WASI builders
when command contents, recursively read files, or the environment change
without changing the retained LLVM. It also changes authored source and
runner configuration after a successful builder run and verifies that neither
candidate can replace the previously selected generation. A runner change can
leave the LLVM unchanged without authorizing reuse of an opaque builder's binary.
