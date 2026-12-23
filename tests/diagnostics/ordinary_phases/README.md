# Locating the ordinary-library interruption

Three existing positive Rust tests stopped before their IR assertions. This
observer brackets public compiler calls. It does not replace the tests,
change the default Rust thread stack, or treat an abort as an expected pass.

| Original test | First input of the test | Bytes |
| --- | --- | ---: |
| `nested_binding_and_assignment_rhs_keep_one_canonical_tree` | 48 nested initializer expressions; not the later assignment variant | 2406 |
| `deeply_nested_aggregate_input_transfer_uses_each_authored_merge` | 80 nested branches surrounding the original transfer | 1833 |
| `deeply_nested_structured_owner_return_keeps_every_result_path` | 40 wrappers around the grounded return; not the later ungrounded variant | 2991 |

**Observed on Linux, compiler `872824821e25776f9ddde1073c8d04e7aee447ca`.**
Each source was passed to a fresh host process, once with the Native64 and
once with the Wasm32 layout. All six processes printed, in order:

```text
enter parse
parsed; enter declarations
derived; dispose parsed input
enter prepare
```

Each then reported a Rust thread stack overflow and aborted (shell status
134). None printed `enter analyze`. Thus parsing, declaration derivation,
and disposal of the parsed input returned. The observed interval is the
project-preparation call and handling its result, not LLVM emission. The
probe does not distinguish the innermost frame, prove a common underlying
cause, or execute either target's artifact. No stack override, depth cutoff
or change to the grammar, compiler, tests or expected phi counts was used.

## Reproduction

1. From the repo root, run
   `python3 tests/diagnostics/ordinary_phases/inputs.py /tmp/ordinary-inputs`
   with a new output directory. This uses the checked-in source templates.
2. In a disposable checkout of the indicated compiler, place `observe.rs` at
   `crates/wosy-compiler/examples/ordinary_phases.rs` and build the example
   with `CARGO_PROFILE_RELEASE_OPT_LEVEL=0 CARGO_PROFILE_RELEASE_DEBUG=0 cargo build --locked --release -j1 -p wosy-compiler --example ordinary_phases`.
   The measured probe was linked directly with freshly compiled compiler and
   syntax release libraries at optimization level zero. Another link can have
   a different binary hash or frame layout; report its own outcome.
3. Leave `RUST_MIN_STACK` unset. For each of `deep_rhs`,
   `deep_conditional_transfer`, and `deep_structured_owner_return`, invoke
   the binary with `/tmp/ordinary-inputs/NAME.w src/NAME.w native`; repeat
   with `wasm`. Do not run an entire suite or increase its stack to obtain a
   later marker. These are observations, not a release gate.

The measured observer binary SHA-256 was
`0df1b245b08dca431b6de59e3bebdd3882abca718a4bce6d0cd18d631461b01c`.
Input SHA-256 in the same order as the table:

```text
00f5ac33c91c9d6db8e8f314a5ca8d362673e525b9aad4d29fd53c2a8f90145a
3e2cb6c775d08227e9b871ac264881379a40400fe30382c4b5850bbe3f70d687
d8aa7647c388cb716afaf43e54b2ec01c634066d3c2c6b415d4051ee5d10da16
```

### Optional internal preparation markers

In a disposable checkout at `0f0471ea`, apply
`git apply --unidiff-zero tests/diagnostics/ordinary_phases/prepare-markers.patch`
using the patch from this evidence branch. Rebuild the same probe with the
same settings and inputs. The patch adds only diagnostic marker calls at
existing phase boundaries. It does not ship in the compiler, change its
stack configuration, or identify a failing phase without an actual run.
Its SHA-256 is
`71d793d30a82176b8c2d7aa7ce0b46d02e00a85de1fab0205315d0bec52ed764`.
