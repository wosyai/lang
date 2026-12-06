# Standard Check custody integration (not yet released)

The installed Dev3 CLI is the sole public owner of `wosy check`. Its
existing flags define the request; Dev6 must not add another command,
another parser on the production path, or a project setting. Only the
existing `wosy check [TARGET] --profile PROFILE --main-flow-only --all-errors`
(without `--dependencies`)
request uses this custody path. Package/capped modes remain distinct
requests, not fallbacks for failures in that path.

The owner chooses the provider by release identity. The packager must bind
one absolute installed companion artifact and its exact BLAKE3 to the
owner. The wrapper verifies that same open file before execution; PATH,
working directory, and repository data are not provider selectors. The
release owner binds semantic policy, result schema, and codec IDs; an
incompatible release must not consume a prior result. Dev6 owns the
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
one `wosy-cli` binary named `wosy`. The release maintainer must stage the
Dev3-owned public CLI and its bound provider using the actual release
mechanism. The checkout does not acquire that authority by creating an
alternative installer. The public smoke test is
`python3 tests/installed_main_flow_check.py /absolute/path/to/staged/wosy`.
It checks observable A/B/C/cold output from an unrelated fixture directory,
and holds the actual project custody lock to verify the installed command
fails without dispatching an uncached checker;
for actual custody/skip evidence pair it with the release integration's
origin assertion. The pin mismatch is exercised separately at the real
provider seam by `official_provider_rejects_wrong_image_pin`.
