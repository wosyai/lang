# Native link boundary: acceptance notes

The executable is built by an external command *after* the compiler emits
the partition. An artifact identity or a successful builder exit does not
say whether a particular reference binds exclusively to the definition
whose body the compiler inspected. This distinction matters when closing a
caller analysis using effects observed in a particular callee.

## Reproduce the link contrast (Linux/ELF)

Use a real published Native fixture with its ordinary partition, runtime,
manifest and executable still together. Select the exact ordinary definition
from the artifact being inspected; do not guess a mangled name. With clang,
the GNU linker and nm available:

```sh
python3 project/scripts/inspect-native-export-boundary path/to/artifact-manifest.json EXACT_LLVM_SYMBOL
```

The probe reads the published artifact and relinks the same IR in two fresh
temporary executables. The ordinary definition must survive both links, while
its membership in the dynamic symbol table must differ. It neither executes
the new files nor replaces the published one. This is evidence of variability
in builder output, not a general rule about callable privacy or interposition.

## Minimum contract to revisit the blocked route (proposal, not implemented)

* The artifact/compiler boundary must identify whether the **particular call**
  is guaranteed to invoke the exact, immutable definition analyzed. Visibility
  alone need not establish that guarantee; a named global not present in
  `.dynsym` is not an input to the existing compilation.
* If an **existing**, non-interposable internal definition is used, bind to
  the actual selected function and its actual linkage, not the spelling of
  the name or the absence of a requested export table. Otherwise the selected
  builder must explicitly support a binding contract before emission and
  verify that same contract on its output before artifact publication. A
  post-link report alone cannot authorize already-emitted IR.
* Bind any guarantee to the selected caller, call occurrence, callee revision,
  target, partition and builder configuration; changed inputs invalidate it.
  Unknown, unsupported or conflicting evidence leaves this route unavailable.
  Do not silently internalize existing symbols, invent an empty export set,
  or apply a Wasm export map to a Native artifact.
* Even a verified binding is **not** a retirement certificate. Keep the
  independent construction, source move, exclusive loan, unique normal
  scope exit and exact backing release checks. Escaping or stale loans,
  relocated owners and a vacant field cannot use this lexical-only route.

Acceptance after the contract exists: the same emitted call with an explicit
matching guarantee can continue to ordinary ownership verification; missing,
wrong-target, changed-definition or unsupported guarantees stop before
lowering. Keep the global-transfer control independent. For a successfully
admitted lexical positive, inspect the same backing at construction and its
single release on the normal exit on both targets and run the resulting
program. Neither this probe nor a single successful run is proof of that.
