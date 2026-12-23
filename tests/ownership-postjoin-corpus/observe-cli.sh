#!/bin/sh
# Observational baseline, not a compatibility gate. Caller supplies a freshly
# built and authenticated CLI, real clang and a new work directory.
set -eu
cli=$(realpath "$1")
out=$(realpath "$2")
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH= cd -- "$fixture/../.." && pwd)
sha256sum "$cli"
for scenario in replaced current; do
    project="$out/ordinary-$scenario"
    mkdir "$project"
    mkdir "$project/src" "$project/scripts"
    cp "$fixture/wosy.toml" "$project"
    cp "$fixture/main.w" "$project/src/main.w"
    cp "$fixture/$scenario.w" "$project/src/helper.w"
    cp -R "$repo/stdlib" "$project/stdlib"
    cp "$repo/crates/wosy-project/src/packages/init_templates/build-native" "$project/scripts"
    cp "$repo/crates/wosy-project/src/packages/init_templates/run-native" "$project/scripts"
    code=0
    (cd "$project" && "$cli" build) >"$project/build.stdout" 2>"$project/build.stderr" || code=$?
    printf 'ordinary %s build=%s\n' "$scenario" "$code"
    cat "$project/build.stderr"
    artifact="$project/.wosy/artifacts/app/dev/main"
    if [ "$code" -ne 0 ]; then
        test ! -e "$artifact/main" && test ! -e "$artifact/artifact-manifest.json" || exit 1
        echo 'no published binary or manifest'
    else
        sha256sum "$artifact/main" "$artifact/artifact-manifest.json"
        code=0
        (cd "$project" && "$cli" run) >"$project/run.stdout" 2>"$project/run.stderr" || code=$?
        printf 'ordinary %s run=%s\n' "$scenario" "$code"
        cat "$project/run.stderr"
    fi
done
sha256sum "$cli"
