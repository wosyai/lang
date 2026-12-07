# Standard Check custody integration (not yet released)

The installed Dev3 CLI is the sole public owner of `wosy check`. Its
existing flags define the request; Dev6 must not add another command,
another parser on the production path, or a project setting. The existing
single-owner bounded requests (the default limit of one or explicit
`--max-errors`, with or without `--main-flow-only`) and
`--main-flow-only --all-errors` select this custody path.
Unbounded package and multi-owner dependency requests remain distinct
requests, not fallbacks for failures in that path.

The packaged Dev3 CLI at `bin/wosy` has the companion BLAKE3 bound at
build time as `WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3`. It verifies and
executes the open companion file at `libexec/wosy-main-flow-owner`.
A private inherited Unix socket carries the selected request and the
running Dev3 image's BLAKE3. The companion checks the channel peer is its
parent, derives the provider from that process's executable, and verifies
it is the installed sibling `bin/wosy`, never a request path. This one-way
package binding has no mutual binary hash cycle. PATH, working directory,
and repository data are not executable selectors. The companion fixes the
semantic policy, result schema, and codec IDs; the verified running image
is part of the compatibility epoch. Dev6 owns the
SurrealKV immutable query records. Dev3 owns checker
semantics. An invalid/unavailable provider is an error, not a second
dispatch to an uncached checker.

## Release acceptance

From a clean install and an unrelated current directory, exercise the
public CLI using ordinary project files:

1. A: cold Check succeeds; B: a fresh PID with the same storage produces
   identical output and accepts retained typed queries instead of re-evaluating them.
2. C: edit only an imported startup file. In another fresh PID, Check
   re-evaluates only the affected covered queries, returns the authored status/output,
   and equals Check against a separate clean project containing C.
3. Repeat for Native64 and WASM32 profiles. Here WASM32 describes the
   checked target layout; the installed CLI is native.
4. Swap/corrupt the installed provider and verify deterministic rejection,
   no published authored result, and no unbound fallback. A fake provider
   on PATH or in the project must not be selected. Verify callable inputs
   separately before claiming they are supported by paired custody.

`official_provider_three_processes` verifies items 1–3 at the explicit
pin seam with a real SurrealKV store and Dev3 provider, not at the installed
command boundary. It does not prove packaging, installation, or ordinary
CLI dispatch.

This source tree has no release/installer pipeline. Its documented install
boundary is an existing `wosy` on PATH (Getting Started); Cargo declares
the public `wosy-cli` binary `wosy` and the private companion
`wosy-main-flow-owner` (supported on Linux). The release maintainer must stage the
Dev3-owned public CLI and its bound provider using the actual release
mechanism. The checkout does not acquire that authority by creating an
alternative installer. The public smoke test is
`python3 tests/installed_main_flow_check.py /absolute/path/to/staged/wosy /absolute/path/to/unpaired/wosy`.
It checks observable A/B/C/cold output and incumbent parity from unrelated fixture directories,
and holds the actual project custody lock to verify the installed command
fails without dispatching an uncached checker;
for actual custody/skip evidence pair it with the release integration's
origin assertion. The pin mismatch is exercised separately at the real
provider seam by `official_provider_rejects_wrong_image_pin`.

## Canonical Check protocol v4

The public CLI loads its ordinary configured Check inputs once under the
project custody lock. The request and selection must agree on exact scope
and nonzero cap (or explicit unbounded MainFlow). It sends the selected
graph, texts, manifest identity and effective target/profile settings.
Dev6 checks the selected graph and
scopes immutable query results to this compiler image and target/profile
configuration, not to the whole source revision. The evaluator supplies
its own typed query identities and direct dependency receipts. Dev6 offers
unchanged results; only an evaluator-confirmed decode counts as reuse.
The ordinary Dev3 publisher still owns all diagnostics and authored effects.
The existing bounded ordered checker decides what is reached before the
quota; neither a prior unbounded receipt nor a later producer may provide
that decision.

The two-pin integration patch and reproduction instructions live in
`tests/paired_canonical/`. A release build tests ordinary Check behavior;
a separately linked observer tests evaluator decisions in fresh processes.
Editing one provider must re-evaluate it and its downstream query while
restoring independent providers, with exactly the cold diagnostics. This
is observed for typed startup integer queries and admitted pure Boolean
queries, not for every preparation step, named proof, or Check mode. Parse, Build, Check, and Run
do not yet share one fully incremental preparation graph.
