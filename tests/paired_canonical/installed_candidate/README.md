# Installed-pipeline qualification source

This is a source-only, reproducible candidate, not a release or a merge of the
development fronts. The recipe records the exact provider and storage revisions,
the necessary source reconciliation, and the hash of each resulting file. It
copies identical files from the pinned inputs instead of archiving another
compiler. Build products, credentials, and cache contents are not part of it.

    mkdir /tmp/wosy-candidate
    python3 compose_source.py source_recipe.json /path/to/dev3-git /path/to/dev6-git /tmp/wosy-candidate

The resulting crate tree is the exact source for the linked Linux qualification.
Compile with the private install-time selection
`WOSY_INSTALLED_INCREMENTAL_PIPELINE=1`, bind the owner executable BLAKE3 in the
frontend build as documented for the installed Check package, and call the public
commands without setting `WOSY_INCREMENTAL`.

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
