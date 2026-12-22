# Provas and Symbolic composition checkpoint

This branch starts at Provas `f6fe892d033f1c7f321a8df7d997104c667d5995`.
The second input is Symbolic `5679c86af6d72d47273212e6c32bed02d22a8b5a`.
After completing the ancestry in this checkout, plain git merge-base identifies their common base as
`a2f9f2d6965174c49dd1d69d54ed7431f3fccea4`. Both source trees and the base
tree were available in the isolated checkout. With those objects present,
the conflict inventory is reproduced by:

```sh
git merge-base 5679c86 f6fe892
git merge-tree --write-tree 5679c86 f6fe892
```

The merge-tree command exits with conflicts and identifies tree
`d6726610cc32d77fe3c4973eec8dd880da153203`. It reports five conflicted compiler files:

- `lib.rs` and `scalar.rs`: retain both proof exports and Symbolic/integer
  policy modules; neither side is a replacement for the other.
- `scalar/inference.rs`: reconcile the proof-facing expression/place type
  accessors with Symbolic's inference changes, not a textual union.
- `scalar/static_calls.rs`: the prepared project must retain both proof
  regions/instances and the exact live snapshot identity. Accept and propagate
  both through all preparation paths before scheduling a proof.
- `scalar/semantic/query.rs`: preserve the proof-instantiation context for
  queries of proof regions, and preserve the Symbolic ordinary accessors and
  integer-policy facts. Test proof-region reads and ordinary reads separately
  before routing either to the proof adapter.

After resolving and compiling that composition, the adapter may use
`ExecutionPartition::observed_call` and `completed_call` only for the
matching prepared snapshot, activation, and call ordinal. An unresolved or
hypothetical partition is not an observed closed return; it supplies no
certificate. Keep the adapter on the Check surface and use the existing
snapshot evaluator for typed terms. Validate a closed positive result, an
exact nondecreasing witness, an unresolved sibling, and mismatched
activation/snapshot before wiring publication of summaries. Verify separately
that Build is unchanged.

No merged source tree has been checked out or published. This inventory
does not validate compilation, the adapter, or public Check transport.
