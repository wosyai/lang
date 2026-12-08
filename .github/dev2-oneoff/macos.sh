#!/usr/bin/env bash
set -euo pipefail
test "$RUNNER_ENVIRONMENT" = github-hosted
test "$(uname -s):$(uname -m)" = Darwin:arm64
cd "$GITHUB_WORKSPACE/exact"
test "$(git rev-parse HEAD)" = "$WOSY_TEST_SHA"
test -z "$(git status --porcelain --untracked-files=all)"
printf 'exact source %s, case %s\n' "$WOSY_TEST_SHA" "$WOSY_TEST_CASE"

export HOMEBREW_NO_AUTO_UPDATE=1
if ! test -x "$(brew --prefix llvm@18)/bin/llvm-config"; then brew install llvm@18; fi
if ! command -v wasmtime >/dev/null; then brew install wasmtime; fi
export LLVM_SYS_181_PREFIX="$(brew --prefix llvm@18)"
test "$("$LLVM_SYS_181_PREFIX/bin/llvm-config" --version | cut -d. -f1-2)" = 18.1
export PATH="$LLVM_SYS_181_PREFIX/bin:$PATH" RUSTC_WRAPPER='' RUSTFLAGS='' CARGO_BUILD_JOBS=2
command -v wasmtime
wasmtime --version
rustc --version
xcrun --sdk macosx --show-sdk-version

scratch="$(mktemp -d "$RUNNER_TEMP/wosy-dev2.XXXXXXXX")"
export CARGO_TARGET_DIR="$scratch/target"
cargo fetch --locked --target aarch64-apple-darwin
if [ "$WOSY_TEST_CASE" = darwin-git ]; then
    cargo test --release --locked --offline -p wosy-project --no-fail-fast
    cargo test --release --locked --offline -p wosy-cli --test darwin_git_dependencies
fi
cargo build --release --locked --offline -p wosy-cli
test -z "$(git status --porcelain --untracked-files=all)"
mkdir "$scratch/bin" "$scratch/assets" "$scratch/stock_app"
export WOSY_FIXTURE_ASSETS="$scratch/assets" WOSY_INSTALL_DIR="$scratch/installed"
cp "$CARGO_TARGET_DIR/release/wosy" "$scratch/assets/wosy"
asset=wosy-macos-arm64.tar.gz
tar -C "$scratch/assets" -czf "$scratch/assets/$asset" wosy
shasum -a 256 "$scratch/assets/$asset" | awk '{print $1}' > "$scratch/assets/$asset.sha256"
cp "$scratch/assets/$asset.sha256" "$scratch/assets/expected.sha256"
cat >"$scratch/bin/curl" <<'CURL'
#!/bin/sh
set -eu
src=
out=
while [ "$#" -gt 0 ]; do
    case "$1" in
        -fsSL) shift ;;
        --proto) [ "$2" = '=https' ]; shift 2 ;;
        -o) out=$2; shift 2 ;;
        https://github.com/wosyai/lang/releases/latest/download/wosy-macos-arm64.tar.gz) src=wosy-macos-arm64.tar.gz; shift ;;
        https://github.com/wosyai/lang/releases/latest/download/wosy-macos-arm64.tar.gz.sha256) src=wosy-macos-arm64.tar.gz.sha256; shift ;;
        *) exit 91 ;;
    esac
done
[ -n "$src" ] && [ -n "$out" ]
exec /bin/cp "$WOSY_FIXTURE_ASSETS/$src" "$out"
CURL
chmod 755 "$scratch/bin/curl"
installer="$PWD/install.sh"
PATH="$scratch/bin:/usr/bin:/bin" sh "$installer"
cmp "$WOSY_INSTALL_DIR/wosy" "$scratch/assets/wosy"
PATH="$scratch/bin:/usr/bin:/bin" sh "$installer"
cmp "$WOSY_INSTALL_DIR/wosy" "$scratch/assets/wosy"
printf '%064d\n' 0 > "$scratch/assets/$asset.sha256"
if PATH="$scratch/bin:/usr/bin:/bin" sh "$installer" > "$scratch/bad-checksum.log" 2>&1; then exit 92; fi
grep -F 'SHA-256 mismatch' "$scratch/bad-checksum.log"
cmp "$WOSY_INSTALL_DIR/wosy" "$scratch/assets/wosy"
printf 'PASS offline release-shape install, reinstall and checksum refusal\n'

# Only tools used by the stock template; deliberately no Python on PATH.
for cmd in sh clang wasm-ld wasmtime as ld; do
    executable="$(command -v "$cmd")"
    ln -s "$executable" "$scratch/bin/$cmd"
done
rm "$scratch/bin/curl"
cd "$scratch/stock_app"
export PATH="$scratch/bin"
! command -v python
! command -v python3
wosy="$WOSY_INSTALL_DIR/wosy"
"$wosy" init
"$wosy" parse
for profile in dev wasm; do
    "$wosy" build app --profile "$profile"
    "$wosy" run app --profile "$profile"
    printf 'PASS installed stock `init/parse/build/run` profile=%s on exact %s\n' "$profile" "$WOSY_TEST_SHA"
done
