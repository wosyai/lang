#!/usr/bin/env bash
# Use a Dev2 wosy binary, clang, wasm-ld, Wasmtime, Git and the Linux build gate.
set -euo pipefail
wosy=$(realpath "${1:?wosy binary required}")
gate=$(realpath "${2:?Linux build gate required}")
stdlib=$(cd -- "$(dirname -- "$0")/../stdlib" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/wosy-dev2-package.XXXXXX")
cleanup() { rm -rf -- "$tmp"; }
trap cleanup EXIT
mkdir "$tmp/stock" "$tmp/empty" "$tmp/app" "$tmp/upstream"
build() { "$gate" dev2-ordinary-stdlib-fixture -- "$wosy" build --profile "$1"; }
run() { "$wosy" run --profile "$1"; }
(
    cd "$tmp/stock"
    PATH="$tmp/empty" "$wosy" init
    test -f deps/std/src/checked_access.w
    test -f deps/.wosy-pins/std
    cmp "$stdlib/src/bootstrap.w" deps/std/src/bootstrap.w
    PATH="$tmp/empty" "$wosy" dep sync
    for profile in dev wasm; do
        build "$profile"
        run "$profile"
    done
)
git -C "$tmp/upstream" init -q
cp -R -- "$stdlib" "$tmp/upstream/stdlib"
git -C "$tmp/upstream" add stdlib
git -C "$tmp/upstream" -c user.name=Fixture -c user.email=fixture@example.invalid commit -qm 'Fixture standard library'
(
    cd "$tmp/app"
    "$wosy" init
    sed -i '/^\[dependencies.std\]$/,+2d' wosy.toml
    printf 'version = 1\n' > wosy.lock
    rm -rf -- deps/std deps/.wosy-pins
    "$wosy" dep add "$tmp/upstream" --path stdlib
    "$wosy" dep sync
    cat > src/main.w <<'WOSY'
%%start
u8(u8) mode = fn(value) {
	value +@ 10
};
u8(u64, u64) select = fn(size, index) {
	u8[size] bytes;
	bytes[0] = 42;
	bytes[1] = 43;
	bytes[index]
};
u8 a = mode(1);
u8 b = select(2, 1);
if (a != 11 || b != 43) { core.system_panic(); };
%%end
WOSY
    for profile in dev wasm; do
        build "$profile"
        run "$profile"
    done
    sed -i '0,/core.add_wrapping<u8>(left, right)/s//core.add_wrapping<u8>(core.add_wrapping<u8>(left, right), 1)/' deps/std/src/integer_modes.w
    "$wosy" dep snapshot
    "$wosy" dep sync
    for profile in dev wasm; do
        if run "$profile" >"$tmp/stale" 2>&1; then
            printf '%s accepted stale artifact after std policy modification\n' "$profile" >&2
            exit 1
        fi
        grep -Fq 'artifact manifest is stale' "$tmp/stale"
    done
    sed -i 's/a != 11/a != 12/' src/main.w
    for profile in dev wasm; do
        build "$profile"
        run "$profile"
    done
    sed -i 's/index >= count/index >= count || index == 1/' deps/std/src/checked_access.w
    "$wosy" dep snapshot
    "$wosy" dep sync
    for profile in dev wasm; do
        build "$profile"
        if run "$profile" >"$tmp/panic" 2>&1; then
            printf '%s used unpatched checked-access policy\n' "$profile" >&2
            exit 1
        fi
        if grep -Fq 'artifact manifest is stale' "$tmp/panic"; then
            cat "$tmp/panic" >&2
            exit 1
        fi
    done
)

mkdir "$tmp/no_fallback"
(
    cd "$tmp/no_fallback"
    "$wosy" init
    sed -i '/^git = /d' wosy.toml
    printf 'version = 1\n' > wosy.lock
    cp -R -- "$stdlib" ./stdlib
    cp "$tmp/app/src/main.w" src/main.w
    rm stdlib/src/checked_access.w
    if build dev >"$tmp/missing" 2>&1; then
        printf 'Build accepted missing checked_access.w\n' >&2
        exit 1
    fi
    grep -Fq "checked access requires checked_access.w in the project's resolved std package" "$tmp/missing"
    cp "$stdlib/src/checked_access.w" stdlib/src/checked_access.w
    rm stdlib/src/integer_modes.w
    if build dev >"$tmp/missing" 2>&1; then
        printf 'Build accepted missing integer_modes.w\n' >&2
        exit 1
    fi
    grep -Fq "integer modes require integer_modes.w in the project's resolved std package" "$tmp/missing"
)
