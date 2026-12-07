# Standard Check custody integration (not yet released)

The installed Dev3 CLI is the sole public owner of `wosy check`. Its
existing flags define the request; Dev6 must not add another command,
another parser on the production path, or a project setting. Only the
existing `wosy check [TARGET] --profile PROFILE --main-flow-only --all-errors`
(without `--dependencies`)
request uses this custody path. Package/capped modes remain distinct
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
SurrealKV record and resumes only exact authored input. Dev3 owns checker
semantics. An invalid/unavailable provider is an error, not a second
dispatch to an uncached checker.

## Release acceptance

From a clean install and an unrelated current directory, exercise the
public CLI using ordinary project files:

1. A: cold Check succeeds; B: a fresh PID with the same storage produces
   identical output and loads the post-startup receipt without walking startup.
2. C: edit only an imported startup file. In another fresh PID, Check
   invalidates the previous receipt, returns the authored status/output,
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

## Canonical Check protocol v2
The public CLI loads its ordinary configured Check inputs once under the
project custody lock. It sends the selected graph, texts, manifest identity
and effective target/profile settings. Dev6 verifies source revisions and
binds the exact graph and evaluator image to an opaque continuation. Dev3
runs its already prepared evaluator once, then uses the original report/effect
publisher. Dev6 never converts a stored continuation into a verdict. Only one
current continuation is retained per target/profile in the project store.

The two-pin integration patch and reproduction instructions live in
`tests/paired_canonical/`. The staged normal CLI and independent Check
have byte-identical diagnostics. A separate test build observes the real
evaluator receipt for proof-free and named-proof continuations, including
consumption across fresh processes and a cache miss after a leaf-only edit.
The uninstrumented binary is used for the ordinary command lifecycle.
This path does not yet prove that Parse, Build, Check, and Run share one
canonical incremental preparation graph.
