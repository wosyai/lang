# Semantic Prepare data

`PreparedScalarProject` owns the resolved project and the typed occurrence
records used by its existing lowering. Its semantic views expose ordered
regions, operations (including constants), typed invocation, local/storage
selection, projections, closure captures and module initialization from those
records without calling Check, Build or LLVM. Graph edges distinguish branch
conditions; a multi-destination assignment snapshots previous values only
after evaluating its right-hand sides and freezing its destinations.

## Addresses, revision events, and provenance

Module addresses include the project, resolved package instance and module path.
Callable templates use their nominal declaration and normalized signature;
concrete instances include type arguments in binder order. Occurrence ordinals,
local slots and closure sites returned by a view are **snapshot-relative**.
Snapshots associate them with a producer-owned graph revision event, which
must not be derived from a file-content hash. Even a later revision that
restores identical bytes is a different event. Moving text can retain an
identity when the typed structure establishes exact correspondence; a
structural edit with ambiguous correspondence invalidates that correspondence.
Current source locations remain available for diagnostic provenance.

## Reads and independence

A query session borrows exactly one Prepare snapshot. It records the values
actually observed. A failed namespace binding does not record a member read
inside that namespace. A direct resolved invocation records the candidate
set as well as the selection, so introducing a competing candidate is
observable even when the original signature is unedited. Target layout and
nominal definition are separate facts. `Absent` differs from `Unavailable`:
an unavailable comparison is never evidence that a result can be reused.

Portable receipts are versioned and carry no source locations. Snapshot-relative
query positions are not portable occurrence identities. A consumer attaching a
result to a source occurrence must also authenticate its surviving identity;
equal result bytes are not proof that two sites are the same. The Base does
not persist results or implement proof, ownership, or cache policy, and its
facts are not those analyses' verdicts. Borrowed source information is never
serialized as a substitute for a semantic receipt.

## Cost model

Prepare adds indexed symbol/declaration coordinates and sparse metadata for
facts such as literal payloads, nominal fields and explicit type arguments.
A new query session does not copy the prepared trees. Reading a callable view
streams already ordered occurrence rows; graph or shape materialization is
on demand. Cross-revision matching borrows both live preparations and
does not retain a second tree or allocate an ID per unobserved occurrence.
Continuity falls back conservatively to a fresh identity where evidence is
insufficient; it does not run the compiler on another source tree.

The narrowly focused compiler tests cover positive/negative reads, layout
independence on Native64/WASI, assignment phases, short-circuit execution
edges, distinct closure captures, overload identity and candidate insertion,
and lineage under text movement or ambiguous edits.

Call observations include actual external linkage and explicit core type
arguments. A fallible binding's graph separates materialization from the
initializers that may only execute if storage exists. Storage, operand
edges, operation values and the CFG are independently observable facts.
The Build consumer and semantic invocation view use the same prepared
call-ordinal target lookup.

Operation, operand, storage, invocation and flow receipts accept the same
executable selector for a callable template, module initialization or
lexical path. A named indirect field call retains its precise receiver
storage and field. Single-parent operand reads use an index built lazily
from the Prepare edges once per body and do not rescan the whole graph.

A capture receipt observes the captured binding's owner, its exact storage
slot and its type, not only the closure's environment index. Member
projection reads preserve enum tags and distinguish an implicit raw-pointer
receiver from an ordinary receiver. Call selection precedes argument
evaluation, including where an argument may change the selected storage.
