# What the parent read establishes

Each input changes one expression from its sibling in the parent directory:
`read_byte(&!(*view))` becomes `*view`. The latter is an ordinary read,
not issuance of a child. The owner is either a scalar or element zero
of a fixed array. The `inspect` CFG comes from the public standalone analyzer.

| Direct read after the join | Result on both layouts at 87282482 |
|---|---|
| Same owner, nested scalar-only branch | Accepted. The read of the holder has one Fresh origin, rooted in `scratch`. |
| Two valid owners on different arms | Accepted. Both Fresh origins survive at the holder read: `scratch` and `other`, with distinct declarations. |
| Second owner declared inside its arm | Rejected. The CFG contains both issuance facts, but the observed holder read has only the first origin. The diagnostics include a conflicting place. |

The exposed point summary on the rejected example is **not** a certificate
for every incoming edge. The accepted and rejected direct reads can both
have a singleton there. On the original child-forming expressions, the
historical builder rejected before replay: partial points were present but
`initial_points` was empty. Do not use the successful direct read to
authorize a child, or a historical rejection as its expected semantics.

To replay with an ordinary Cargo build, use a disposable checkout of the
compiler, copy `observe.rs` into `crates/wosy-compiler/examples/` as
`reborrow_cfg.rs`, and run `cargo build --locked -p wosy-compiler --example
reborrow_cfg`. From the fixture directory, run `python3 cfg/check.py
/path/to/target/debug/examples/reborrow_cfg`. The script pairs six inputs
with their originals and invokes the observer on both layouts. It does not
execute invalid WOSY programs, inspect private edge state, or change Build.

For the **original child-forming inputs**, run `python3 cfg/prefix.py
/path/to/reborrow_cfg`. It prints the public CFG events on every structural
path from entry to the holder read. It pairs each authored parent loan with
its owner declaration and installation in the distinct holder. Matching
ScopeEnter/ScopeExit point IDs is unnecessary: the events carry their
lexical scope IDs. The output shows which entered scopes remain open at the
read. It does not use the holder's merged `possible_origins` as a substitute
for these events.

* **Neutral**: three structural paths share one issuance, in scope 0; the
  scope stack at use is [0, 3].
* **Alternate**: the two paths have different last installations. Their
  owners were both declared in scope 0, still on the stack [0, 2].
* **Expired**: on one path the second installation names an owner declared
  in scope 1. That scope exits before the use; the stack is [0, 2].

This directly distinguishes the cases **without changing the rejected
expression**. The path count is structural, not an assertion that each
combination of Boolean edges executes. Membership in an active lexical
scope says nothing by itself about initialization, moves, conflicting
loans, invalidation or release. The script only reports fixture events;
it must not be used by the compiler to authorize an operation.

### Where the temporary is actually consumed

At compiler `87282482`, the original `plain` inputs have a complete CFG on
both layouts. For the scalar owner the holder read, child borrow, and
`read_byte` call are points 15, 16, and 17; for the array they are 17, 18,
and 19. The call's sole `argument_points` entry is the child borrow itself.
Its Fresh loan names the parent loan, and both Fresh entries name the same
allocation. The parent is **not** the binding of the local handle `view`.
The call point also shows `possible_origins: [1]` even though its declared
result is a byte, and the following byte binding has `possible_origins:
null`. An origin on a call point is not proof that its scalar result carries
a loan.

In the four corresponding `neutral` observations the prefix ends at the
holder read: there is no child borrow or `read_byte` call to match.
`initial_points` is empty. Consequently a consumer lookup in that graph
cannot establish the temporary's lifetime after the earlier join.
