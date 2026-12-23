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
