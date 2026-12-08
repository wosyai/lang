# Installed-pipeline qualification source

This is a source-only, reproducible candidate, not a release or a merge of the
development fronts. The recipe records the exact provider and storage revisions,
the necessary source reconciliation, and the hash of each resulting file. It
copies identical files from the pinned inputs instead of archiving another
compiler. Build products, credentials, and cache contents are not part of it.

    mkdir /tmp/wosy-candidate
    python3 compose_source.py source_recipe.json /path/to/dev3-git /path/to/dev6-git /tmp/wosy-candidate

The resulting crate tree is the exact source for the linked Linux qualification.
Bind the owner executable BLAKE3 in the frontend build as documented for the
installed Check package. This binding alone selects all installed phases;
there is no separate installation toggle. Call the public commands without
setting `WOSY_INCREMENTAL`.

`shared_cst_witness.py /path/to/installed/bin/wosy` exercises ordinary Build,
Parse, Check, and Run in disposable projects. It checks that the regular bounded
Check can read exact previously acknowledged authored CSTs, skips a retained file
only on exact parser policy and source revision, and preserves selected Build
bytes on a rejected Check. The candidate includes a fixture observer to report
actual CST reuse. This is not an installer or a user-facing observer. An
uninstrumented release must not contain the fixture observer.

At checkpoint creation the two executable targets type-check; full physical
qualification of this particular candidate is separate. The already qualified
installed bounded Check tests are maintained in their existing package driver.

The separate `independent_source_recipe.json` is a V7 follow-on, not a
replacement for the V6 witness. Both executable targets type-check. In
V7 the ordinary Check custody process accepts one authored tree from a real
parser miss, by exact file identity, byte revision and parser policy. A fresh
Check owns only that file, not a new Build-selected project graph. Another
fresh Check can reuse it; ordinary Parse and both local Build preparation
stages can consume the same retained per-file data. No proof result or
executable is inferred from a successful parser receipt.

Apply that recipe with the same `compose_source.py`, then run
`independent_cst_witness.py` against an exact linked installation. It also
checks the distinction between a dormant Check input and the Build artifact.
The physical outcome is separate from source and metadata verification.

The latest independent recipe also validates a distinct dormant/proof-only
role in the wire graph. The initialized prefix must consist exactly of
sources reached by the executable entry. Unbounded ordinary package Check
uses the same existing evaluator profile with eligible memo queries. Set
`WOSY_TEST_ALL_ERRORS=1` when running the independent qualification witness
to require real CST reuse under that public flag too. The independent file
index also participates in the retention census; that alone does not claim
logical sweep or physical compaction.

For repeatable Linux qualification, use `run_candidate.sh` with the independent
recipe and the shared build launcher. The optional `WOSY_B3SUM` names the
locally installed BLAKE3 utility, and clang/Wasmtime must already be on PATH.

    WOSY_BUILD_SLOT=/path/to/with-linux-build-slot bash run_candidate.sh \
      independent_source_recipe.json /path/to/dev3-git /path/to/dev6-git \
      /path/to/shared-target /path/to/staging-parent debug

Both installed executables use the chosen Cargo profile. The verifier requires
their receipts to name the same source-local library outputs rather than
trusting successful links alone. Set the final argument to `release` for an
optimized qualification of the same fixture. Only compilation and scoped
retirement of generated links use the slot; the ordinary commands under test
enter it only when they build. The package is removed after the witness; this
driver does not install or publish a production distribution.

The installed Check selection now carries its ordered graph without a
second copy of every source file. The owner binds each graph entry to a
CST admitted in that request, validates exact source revision and parser
policy, and validates the namespace graph against those authored bytes
one file at a time. The selected cut cannot use an unobserved or omitted
file. This removes the duplicate source-text send from an unchanged Check;
it does not claim that the frontend and owner already share all typed
preparation or that the retained tree has no transport cost.

The current recipe gives selected Check derivations an independent immutable
root: the exact selected file graph owns its admitted authored file nodes and
its actually confirmed query results. One atomic update moves the published
scope marker. A second demand on that same source/configuration and evaluator
adds any newly confirmed queries; an identical or narrower demand does not
rewrite the root. The retention census follows this root without treating it as
a selected Build artifact or cached diagnostic report.

The present recipe also admits a successful ordinary Parse into the same
authored file frontier. The installed witness starts with Parse alone,
then checks that the first default Check reuses its entry but not the unseen
import. Subsequent Check restores both. Neither command selects a Build
artifact or changes the existing public Parse view.

The disposable qualification enables `installed-cache-fixture` to observe
the canonical parser and evaluator acknowledgements. A normal package build
does not enable it; its request path contains no receipt-file observer. The
MainFlow-only annotation witness changes an authored payload without changing executable
statements, observes the changed file's CST being regenerated, and checks
whether equal query identities are actually restored rather than just
returning equal diagnostics.

The separate global daemon candidate is an isolated transport qualification,
not the production Build/Run path. It uses the same package-bound owner and
same persisted authored and Check records in a single account cache directory
over a Unix socket. The test starts one explicitly scoped private daemon for
two disposable projects, checks both target layouts, verifies that neither
project opened its own SurrealKV store, and stops the daemon before removing
the staging tree. Only the qualification feature selects this draft on the
client. Nothing in the standard installation starts a new daemon yet.

    WOSY_BUILD_SLOT=/path/to/with-linux-build-slot bash run_global_candidate.sh \
      global_daemon_recipe.json /path/to/dev3-git /path/to/dev6-git \
      /path/to/shared-target /path/to/staging-parent debug

### Rooted Build protocol candidate

`rooted_build_recipe.json` restores the same selection and source for both
installed images, including rooted Build inputs, sparse/complete
publication exchanges, and an IPC-independent shared-graph test.
Only an explicitly selected test-instrumented installation uses the
shared Build graph. The candidate does **not** change the production
default or claim reuse of an external builder output. The package's standalone filesystem-socket preflight
remains a separate gate; an inherited socket-pair test does not replace it.

After composing this recipe, compile the existing `wosy` test harness
with `installed-cache-fixture` through the build lane. Run the resulting
executable outside the lane with
`--exact installed_main_flow::retained_graph_test::same_graph_accepts_authored_and_check_sessions_for_distinct_projects`.
The test verifies the real shared graph implementation with isolated
Native64 and WASM32 projects, not Unix pathname socket deployment.

The rooted Build recipe also tests selected structured IR through the
existing authenticated conversation. The daemon's persistent graph
restores the same IR after reopening SurrealKV and after an edit to a
declared typed comment, while an executable edit derives new IR. The
client only renders the returned partition with the same textual LLVM
writer. The test asserts the actual retained-hit flag, not merely equal
bytes. Run alongside the original graph test by filtering the already
compiled `wosy` test harness with `installed_main_flow::retained_graph_test`
outside the build lane.


#### Named Build and signed catalogue qualification

The selected named-artifact test also exercises atomic publication: one
failed or missing variant does not replace the prior Run generation.
Its optional real-tool lane builds and executes both declared variants
on Native64 and WASI. Run the resulting harness with the installed
clang/LLD/Wasmtime on PATH and use the shared slot for compilation only.
This proves the in-process owner and named Build/Run publication path;
it does not prove the installed filesystem socket route.

The named consumer verifies each roster member against its own selected
artifact, profile, builder name, backend, output, and exports before invoking
a builder. Runner settings do not participate in this code-generation
comparison. For a directly observable project-relative builder, the selected
generation binds the entry's bytes into its builder identity. An observed
entry change prevents replacement of the old roster during Build and makes
the corresponding old generation stale on Run. A bare PATH command, external
wrapper, interpreter, descendant tool, or transitive read is not authenticated
by this entry observation; it grants no permission to skip a builder.

With the trusted OpenSSL 3 verifier feature, the `wosy_cli` library test
filter `artifact_reuse` covers exact artifact keys, signer authority from
the verified locked Git manifest, cold CAS admission, and warm
reauthentication after reopening SurrealKV. An edited signer declaration
or absent/mismatched binary cannot supply the selected artifact. The
daemon's catalogue stores metadata; it does not run builders or use
binary contents to decide which IR to reuse. A catalogue batch checks
every selected variant's authority, input identities, signature, and
payload digest before writing new blobs. After verified blobs are
durable, one SurrealKV commit publishes the metadata for the whole
batch. An ineligible member leaves the existing selection unchanged.
An interruption during durable storage may leave unindexed verified
bytes, but cannot acknowledge an incomplete batch.

The packaged Linux consumer branch asks the same owner for candidate metadata
only for a variant rooted in a locked dependency's admitted entry. It verifies
the exact key and Git revision again, then accepts a binary only from its
own verified project CAS. A missing or invalid candidate leaves that variant
in the ordinary LLVM/body demand. Exact signed Git and transport fixtures
exercise signature/source validation, sealed staging and selective LLVM
selection separately. They do not prove that ordinary source lowering
discovers every dependency entry, that a package is installed, or that
arbitrary external builders may be skipped. A retained compiler IR hit is
not a retained binary hit.

#### Package entrypoint without an instrumentation switch

The rooted recipe has a separate `installed-retained-owner` package feature.
With the installed companion digest bound at packaging time, Parse, Check,
Build and Run use that companion without reading the qualification switch
`WOSY_TEST_USER_DAEMON`. The legacy fixture continues to provide diagnostic
receipts independently; the retained package does not include that observer.

Use `WOSY_QUALIFY_RETAINED_PACKAGE=1` with `run_global_candidate.sh` and the
rooted recipe to test the actual installed entrypoint. The disposable test checks
Parse and Check without selecting an executable, Build then Run, no second
builder invocation on an unchanged Build, and a fresh runner manifest that
retains the same executable bytes. Its literal builder tests routing rather than
Native/WASI execution; the independent real-tool harness tests both layouts.
The feature-enabled package source has passed Cargo Check. A host that refuses
the required filesystem-local AF_UNIX socket cannot qualify this installed
entrypoint. The package feature does not publish an installation, and an
in-process fixture cannot establish installed signed artifact selection.

#### Per-variant executable and LLVM retention

A retained Build now checks the exact variant's code-generation inputs and the
committed local executable bytes before deciding which LLVM bodies to request.
It does not send LLVM for a current verified binary. A new Run configuration
still publishes new metadata while retaining the same physical executable.
The selected roster can add or remove members: Build can reuse a verified
member from the old roster, while Run always requires the exact current set.

The exact in-process test exercises unchanged selection, a missing output,
runner edits, a one-variant builder change, and adding/removing a variant in
both Native64 and WASI project layouts. It compares actual LLVM transfer
membership, builder invocations and retained binary paths. This uses the
literal fixture builder; clang/LLD/Wasmtime qualification is separate.

The catalogue's accepted-source publication stores its root protection in the
same durable graph transaction as the qualified artifact offer, after binary
custody. Publication against a signed dependency additionally compares the
exact locked-input identity against the selected authored root. A declared
artifact can use an independently admitted entry without changing the owner of
the containing authored graph; an unrelated application edit then need not
invalidate the dependency's cut. The fixture supplies the internal lowering
output directly rather than asserting that ordinary source lowering already
provides it.

Generated roster directories have explicit writer and reader leases.
After Build publishes a complete selection, cleanup may reclaim only
version-marked generations that no current binary or manifest references
and that no cooperating reader or producer still holds. Unmarked directories
are not assumed to be generated cache data.

#### Rooted recipe: current qualification

The rooted recipe retains one immutable authored, executable, annotation,
dependency, comptime, Build and Check graph. Completing Check does not run a
final artifact builder. Completing Build does not run Check. Independently
completed results can be combined only for the same admitted source, target,
profile and verified effective comptime result.

The qualification fixtures cover:

- The configured Check owner consumes a real WASI evaluator result, emits the
  authored diagnostic effect and selects its graph without publishing a final
  executable. Separately, the ordinary capped package request and the
  all-errors MainFlow request exercise the same configured owner, with exact
  authored effects, both layouts, and Check/Build projection independence.
- A Native64 primary and a WASI dependency keep their exact target/profile
  ownership and ordered effects under a single global diagnostic cap. The
  configured owner rejects a mismatched dependency layout. The same result
  and retained authored packets survive reopening without a Build.
- A native artifact built by Clang activates the acknowledged source generation
  and its dirty-worktree pin. The typed WASI roster restores independently
  verified LLVM and binary bytes. A wrong terminal cannot attach its Check
  facts to the current graph.
- A standalone or inline typed annotation changes the authored graph without
  invalidating the executable partition. CRLF namespace offsets remain exact.
- Reopening exclusive storage can reclaim withdrawn graph nodes and verified
  orphaned CAS bytes. An active read, a current selection, or a reflected pin
  remains an independent protection. Old snapshot reclamation also preserves
  the precise file still serving the independent Parse frontier for its
  authenticated parser policy. A runner-only edit can publish a revised
  execution manifest during Build without rebuilding the retained binary.

- A temporarily too-young orphan is retried after its grace period without
  another edit or source retirement. The preparation quota only rejects
  the excess, preserving an admitted reservation. Retired markers are
  paged in rotation so a retained marker cannot starve later batches.
- An explicit LLVM cache byte policy reclaims an unused receipt without
  losing either current Native64 or WASI Build attachment. No policy is
  enabled by default; encoded graph bytes are not a physical disk cap.
- Both production binaries type-check with the installed retained-owner and
  trusted signature-verifier features, without the fixture feature.

Independent Parse replacements also nominate their old unreferenced files.
The idle owner skips selections held by a Build or another read, preserves
the current Parse index, and detaches only the retired file's verified
namespace relation. Shared namespace facts remain reusable. The fixture
retires a Parse-only revision, reopens the store, then safely reselects an
older authored revision still held by Build. A missing historical file
behind the independent index is an ordinary canonical cache miss; a
present record with contradictory bytes is rejected.

The project-owned Check/Build activation now also calls the existing local
SQLite source collector when a retired generation remains. An unchanged
request avoids the full mark pass. The transaction retains every selected,
pending, and pinned source, verifies exact content, and removes only
unreferenced local CST rows. The configured Check fixture observes the old
row gone and the new Check graph live on both layouts. This does not run
VACUUM, remove project files, or promise a reduction in physical file size.

The real three-module compiler fixture emits a structured receipt for cold
publication/queries, reopened queries, and a one-file edit. It reports peak
Linux observation-runner RSS, not daemon-only RSS. Its invariant is exactly
three bodies derived cold, none after reopening, and one after the edit;
the measured times are observations, not CI thresholds.

Run the ignored Linux storage-pressure fixture individually. It records
publication latency, kernel process I/O around compaction including flush,
table file sizes, and the SurrealKV write-stall events it actually observes.
This is a small compiler-node workload, not a production storage benchmark.
Zero physical I/O or unchanged table file sizes on a temporary filesystem
do not assert that compaction or deletion did not run. The fixture reopens
the store and checks that removed records are unavailable and retained
content still authenticates.

The Linux tool-facing CST publication atomically replaces
`.wosy/cst/current.json` without truncating the previously published inode.
Readers already holding it still see the prior complete revision; new
readers see the replacement. Its compact format, newline, and existing
permissions remain unchanged. The archived CST's separate format and
failure behavior also pass their existing tests.

These are in-process protocol and real toolchain qualifications. They do not
establish the installed two-process transport or publish a release. For that
gate, use the existing `run_global_candidate.sh` procedure above, with
`WOSY_QUALIFY_RETAINED_PACKAGE=1`, one selected Cargo profile, and a host that
permits the local daemon socket. The script refuses an unauthorized socket
before consuming the build slot; do not substitute a fixture for this gate.
The prepared installed harness also restarts the exact packaged owner
against its retained data for each target layout and requires warm Build
and Run to leave the prior committed executable intact. That transport
case has not been executed in the restricted Linux environment.

The installed WOSY CLI and its pinned owner now use the same v12 framed
request protocol. The control envelope has an explicit length. Authored
payloads, canonical Check coordination and typed deliveries use bounded
chunks and an integrity seal, with no new cap on the total report. Build and
semantic operations retain their existing framed bodies. The direct fixtures
exercise a multi-chunk exchange, corruption and truncation rejection, and
canonical MainFlow, package, and dependency Check results. The installed
two-process release gate is separate and still requires an eligible host.

The installed owner allocates a named SurrealKV host I/O pool before opening
the store. Set `WOSY_DAEMON_IO_WORKERS` to an explicit positive count to
control this pool independently of background storage admission; otherwise use
the smaller of available CPUs, configured storage slots, and the engine pool
limit. Authored frontier point reads use SurrealKV's asynchronous API while
both verified reads and traversal stay in one read transaction. Retained
payload serialization uses a bounded admission buffer. The storage fixture
can be run on real disk using `WOSY_STORAGE_FIXTURE_PARENT`; its exact test
reports process peak RSS, publication latency, compaction I/O and observed
engine write stalls, without assuming bytes physically shrink during one pass.

The installed authored exchange decodes the incoming token sequence directly
into one verified canonical tree rather than allocating a second vector of all
token strings. Transport reads and hashes complete bounded chunks. The fixture
checks a 512 KiB exact CST, malformed event sequences, corrupted seals, and
Native64/WASIp1 configured Check, including mixed-target dependencies.

Every command still authenticates the connected process and exact installed
image. The daemon and client now reuse a bounded BLAKE3 receipt for the same
already-open, unchanged Linux executable, avoiding repeated full-image
reads within the lifetime of that process. The exact test checks rehashing
after editing or replacing the file and preservation of the open-file offset.

An admitted ordinary Check waits for its current proof read or publication
slot rather than failing simply because another project is using storage.
Each session can have only one outstanding compiler-owner request, and final
snapshot publication keeps its existing deadline. The capacity contract of
speculative Build probes is unchanged.

Concurrent canonical Check owners now elect one evaluator for an exact
missing query input. A waiter reloads the committed result after the maker
publishes, and still has to confirm that the canonical evaluator accepted
it. A query that produces no retainable proof explicitly releases the
election. Distinct typed inputs can proceed independently; no database
worker is held while a compiler derives a missing result.

An installed Check also observes the authenticated connection during the
inert analysis portion without consuming protocol bytes. A disconnected
consumer cannot publish effects or activate a selection. Pending elections
release, completed immutable results remain reusable, and the compiler
stops before preparing or evaluating the next independent owner.

Client pin intents and graph confirmations are now separately persisted.
A read-only cache list only reports a current exact pin generation after
the retained owner confirmed durable graph publication. An interrupted
or stale acknowledgment cannot be presented as a durable pin. Earlier
intent records are preserved, but no confirmation is invented.

After loss of the daemon's recomputable authored frontier, the configured
Check client can resubmit exact acknowledged CST files from the read-only
local SQLite catalog. A changed source revision, parser policy, or local
generation cannot qualify. The direct production-path fixture verifies both
files on Native64 and WASIp1, from an empty daemon graph, without changing
the local SQLite bytes or inventing a Build source acknowledgement.

A cold configured Check now selects its own current semantic snapshot after
validating that its settled authored roster still matches the workspace.
Check acknowledges only the shared source preparation and publishes the
Check projection. It never creates a Build projection or final executable.
After daemon cache loss it replays the previously acknowledged source and
restores a Check-only snapshot. Direct fixtures exercise Native64 and WASIp1,
package quota, dependency ordering, and the real declared WASI comptime runner.

The installed Parse route also restores an exactly acknowledged entry from
that same read-only CST catalog if its authenticated daemon has lost the
entry. This does not invoke the parser or manufacture a Check/Build result.
The two-layout direct fixture runs both owner routes against separate empty
stores and verifies the local CST bytes are unchanged.

The installed Check client waits for the paired v13 owner's completion
receipt after releasing project source-state custody. The public-client
fixture immediately reacquires the project reservation, without joining the
owner thread first, and covers cold and interrupted source recovery on Native
and WASI. Releasing the reservation is not a claim of durable artifact output.

The Phase 6 compiler also generates the read-only compiler reference catalog
during project initialization and regenerates it with `wosy references sync`.
The manifest identifies the installed compiler and exact base grammar. No
high-to-base lowering rule is advertised before its Rust implementation exists.
Unmanaged contents are refused, not deleted.

An installed Check evaluates and commits its immutable result without taking
project write custody. If a concurrent Build still owns the local catalogue,
Check completes without pretending it selected a new workspace snapshot. A
later unopposed request can select the reusable result. The public-client
fixture verifies both cases and proves that the competing Check did not
create a writable project catalogue.

Project scripts resolve built-in names first, then an explicit nested
`[scripts]` declaration. They launch the ordinary CLI commands without a
shell, with configured profiles, argument bindings and compile-time overrides.
Independent steps launch together; a dependent waits for every prerequisite
to succeed. Fixtures cover graph rejection, subcommands, failure propagation
and Check reports anchored under the script's configured output directory.
The base-language scaffold includes `wosy start`, not the later replay or
high-language renderer workflows.

Script and output tables are execution and presentation inputs, not compiler
source inputs. The installed owner still authenticates the exact manifest
received from the client. Reuse compares its compiler projection instead.
An actual configured Check retained the exact authored root, source generation,
and proved semantic snapshot after changing only its script's report directory;
changing source code then produced a different authored root.

For a script wave requesting both Build and a typed Check of the same target,
the frontend prepares their common authored inputs without computing either
terminal. Typed Check reads an acknowledged exact source while Build holds
client write custody; changed live input is refused rather than substituted.
A real declared WASI evaluator ran using that read-only cut, returned its
verified value, and Check emitted the requested effect without a final Build.

Build/Run artifact configuration also ignores these presentation-only edits,
without ignoring a changed runner or workspace package/pin evidence. The
portable IR key is the exact emitted LLVM contents; the workspace-specific
retained partition receipt is separately required as authority. The direct
CLI suite reports 73 passing, 1 real WASI case separately passing, and 2
filesystem-socket tests intentionally excluded on this platform. The full
installed release gate is not equivalent to those direct fixtures.

Script Check reports mark their generated contents with a filesystem digest.
A second run keeps an equal report in place and securely exchanges a changed
report only if the preceding generated bytes and inode still match.
Unmanaged or edited files are preserved, and direct Check retains its
no-overwrite policy. The focused fixture verifies exact reuse, replacement,
and refusal after a local edit; no obsolete report is left in the output tree.

Script reports also support nested relative paths. Preflight rejects
file/directory collisions and symlinked subdirectories, and each staged
report stays bound to its exact target and previously opened directory.
The direct Check output contract does not change.

Every script step is checked against the installed built-in CLI argument
schema before launching the plan. Typos and later-phase commands not provided
by this compiler cannot trigger a partially executed script.

The catalog identifies the compiler that exports it, rather than the CLI
version. Git pin observation stops at the filesystem boundary and ignores
uninitialized .git directories without HEAD while checking real linked
worktrees through Git. Local qualification: 73 CLI, 38 library, and 26
storage tests passed; the declared WASI Check evaluator also passed separately.
The installed end-to-end gate still requires the actual local daemon socket
on an authorized Linux environment.

### Common typed geometry qualification

Both the named Build projection and the canonical Check preparation consume
aggregate field layouts from the same compiler-owned query. The typed storage
geometry is identified by the actual compiler image, target layout and ordered
field storage layouts, not by data names, authored source revision, or an
unrelated body. Its exact input layout facts are separate graph nodes. An
unresolved/cyclic/overflowing input still follows the ordinary compiler
diagnostic path and never publishes a successful geometry result.

The owner fixture exercises Native64 Build → Check and WASI Check → Build,
with one storage slot, after physically reopening SurrealKV. A body-only edit
preserves the geometry identity; a real field change obtains a different
identity and does not overwrite the retained prior result. The normal
non-installed regression still exercises the exact typed Check routes. These
fixtures are a qualification for this family only, not a claim that complete
resolution, occurrence typing, and control-flow preparation are shared or that
the installed two-process filesystem-socket gate has run.
