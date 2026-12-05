# Compile-time tool authority

This is an implementation contract for the configured evaluator tools, not a
new cache format or an extension of the WOSY specification.

## What the current owners can prove

- The selected profile and anchored watch observation identify the authored
  builder and runner declarations, parameters, permissions, mounts, and the
  files declared as comptime inputs. They do not identify an installed tool.
- The compiler image receipt and owned native comparison authenticate the
  WOSY compiler child, not a configured evaluator builder or runner.
- The selected process owner can report which command it launched, its status,
  and the terminal bytes it observed. This is evidence of that run. The
  current `Command` launch inherits the host environment and does not attest
  the closure of the command it launches.
- The toolchain string in the project manifest supplies the declared
  ordinary artifact builder identity (D-0018); it is not executable
  provenance. A runner declared as Python plus a project script can change
  behavior while both the configuration and the Python binary stay identical.

## Admission condition for retained evaluator terminals

A tool provider must bind the exact builder and runner that it dispatches
to immutable, authenticated tool selections. The identities must commit the
selected commands, executable and interpreter/script dependencies, loaded
toolchain dependencies, and the allowed runtime input policy. If the tool can
resolve additional host code or consume ambient inputs not covered by that
policy, the provider has not established a reusable identity. The runtime
must use the same selections that were authenticated; opening a pathname to
hash it and independently resolving that pathname to execute is insufficient.

Authenticate this authority before consulting the retained terminal index.
Populate the existing `ComptimeInputs.builder`, `.runner`, and `.toolchain`
fields from the provider's authority, not declarations or previously retained
terminal bytes. Keep authored watches and permissions separate. On a hit,
also validate the retained module and stdout against the live evaluator's
resolved type and inputs and the current publication cut. A validation error
does not authorize publication through another route.

There is no such closed-tool provider in the current configured process
boundary. The generic typed project path therefore runs the selected tools on
each Build; it may reuse the compiler partition only after the actual current
terminal is observed. Its real CLI control substitutes just the runner script
under the same manifest and Python executable and requires the new failure
to surface without publication or final builder invocation. The ordinary closed scalar pair, ordered sites and selected export tuples
also run their tools before accepting results. The retained member encoding
remains evidence of completed execution, not read authority. Exported LLVM
reuse depends on the freshly decoded typed values in addition to the
compiled projection; it remains independent of unrelated configuration.
This does not establish a closed-tool provider or turn ambient reads into
implicit watches.
