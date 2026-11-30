#!/usr/bin/env bash
# One-off macOS arm64 release-shape qualification only; no release/artifact upload.
set -euo pipefail
test "$(uname -s):$(uname -m)" = Darwin:arm64
test "${RUNNER_ENVIRONMENT:-}" = github-hosted
base=7dc91bd4cd637c8a3798239d9e2481ccf47d56a4
wanted=6f407e78c0d1b2cd1d88d6f2837fbad348d90d5a
test "$(git rev-parse HEAD)" = "$base"
test "$(git write-tree)" = "$wanted"
git diff --exit-code
git diff --cached --exit-code HEAD -- install.sh install.ps1 .github/workflows
test "$(git hash-object --no-filters install.sh)" = "$(git rev-parse HEAD:install.sh)"
test "$("$LLVM_SYS_181_PREFIX/bin/llvm-config" --version | cut -d. -f1-2)" = 18.1
umask 077
runner_temp="$(cd "${RUNNER_TEMP:?}" && pwd -P)"
temp="$(mktemp -d "$runner_temp/wosy-installed-mac.XXXXXXXX")"
trap 'case "$temp" in "$runner_temp"/wosy-installed-mac.*) rm -rf -- "$temp";; *) exit 90;; esac' EXIT
unset WOSY_PRIVATE_DARWIN_LIFECYCLE_QA_CHILD WOSY_PRIVATE_DARWIN_LIFECYCLE_QA_REFUSAL
unset WOSY_PRIVATE_DARWIN_PAIR_FIXTURE_ROOT WOSY_PRIVATE_DARWIN_PAIR_EXPECT_ACCEPT
unset WOSY_PRIVATE_NAMED_REPLAY_ROOT WOSY_PRIVATE_NAMED_REPLAY_REFUSAL
export TMPDIR="$temp" CARGO_TARGET_DIR="$temp/target"
export PATH="$LLVM_SYS_181_PREFIX/bin:$PATH"
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0
installer="$PWD/install.sh"
asset=wosy-macos-arm64.tar.gz
mkdir "$temp/bin"
cat > "$temp/bin/curl" <<'CURL'
#!/bin/sh
set -eu
[ "$#" -eq 6 ] && [ "$1" = -fsSL ] && [ "$2" = --proto ] && [ "$3" = '=https' ] && [ "$5" = -o ]
case "$4" in
 https://github.com/wosyai/lang/releases/latest/download/wosy-macos-arm64.tar.gz) src=wosy-macos-arm64.tar.gz ;;
 https://github.com/wosyai/lang/releases/latest/download/wosy-macos-arm64.tar.gz.sha256) src=wosy-macos-arm64.tar.gz.sha256 ;;
 *) exit 42 ;;
esac
cp "$WOSY_FIXTURE_ASSETS/$src" "$6"
CURL
chmod 0755 "$temp/bin/curl"
package_install() {
    local mode="$1" input="$2" stage="$temp/$1"
    mkdir "$stage" "$stage/payload" "$stage/install"
    cp "$input" "$stage/payload/wosy"
    chmod 0755 "$stage/payload/wosy"
    TZ=UTC touch -t 198001010000 "$stage/payload/wosy"
    test "$(lipo -archs "$stage/payload/wosy")" = arm64
    COPYFILE_DISABLE=1 tar --format ustar --uid 0 --gid 0 --uname root --gname root \
        -cf - -C "$stage/payload" wosy | gzip -n > "$stage/$asset"
    test "$(tar -tzf "$stage/$asset")" = wosy
    shasum -a 256 "$stage/$asset" | awk '{print $1}' > "$stage/$asset.sha256"
    local archive_sha binary_sha
    archive_sha="$(cat "$stage/$asset.sha256")"
    binary_sha="$(shasum -a 256 "$input" | awk '{print $1}')"
    fixture_install "$stage"
    cmp "$input" "$stage/install/wosy"
    "$stage/install/wosy" --help > "$stage/help"
    grep -Eq '^Usage: wosy ' "$stage/help"
    fixture_install "$stage"
    cmp "$input" "$stage/install/wosy"
    printf '%064d\n' 0 > "$stage/$asset.sha256"
    if fixture_install "$stage" > "$stage/checksum-refusal" 2>&1; then return 31; fi
    grep -Fq 'SHA-256 mismatch; nothing installed' "$stage/checksum-refusal"
    cmp "$input" "$stage/install/wosy"
    printf '%s installer/reinstall/checksum PASS; archive=%s; executable=%s\n' "$mode" "$archive_sha" "$binary_sha"
}
fixture_install() {
    PATH="$temp/bin:/usr/bin:/bin" WOSY_INSTALL_DIR="$1/install" WOSY_FIXTURE_ASSETS="$1" sh "$installer"
}

cargo tree --offline --locked -p wosy-cli -e features > "$temp/default.features"
if grep -Fq private-darwin-git "$temp/default.features"; then exit 32; fi
cargo build --release --offline --locked -p wosy-cli
package_install default "$CARGO_TARGET_DIR/release/wosy"
mkdir "$temp/default_project"
(
    cd "$temp/default_project"
    wosy="$temp/default/install/wosy"
    "$wosy" init
    "$wosy" build
    "$wosy" run
    printf 'installed default init/build/run PASS\n'
    shasum -a 256 wosy.toml wosy.lock wosy.meta.json src/main.w > "$temp/default.before"
    if "$wosy" dep add ./never_contacted --path . > "$temp/default.refusal" 2>&1; then
        cat "$temp/default.refusal"
        exit 33
    fi
    if ! grep -Fq 'Git dependency sync and loading are currently supported only on Linux' "$temp/default.refusal"; then
        cat "$temp/default.refusal"
        exit 35
    fi
    shasum -a 256 wosy.toml wosy.lock wosy.meta.json src/main.w > "$temp/default.after"
    diff -u "$temp/default.before" "$temp/default.after"
    test ! -e deps
)
printf 'installed default init/build/run and existing Git refusal PASS\n'

cargo build --release --offline --locked -p wosy-cli --features private-darwin-git
package_install private "$CARGO_TARGET_DIR/release/wosy"
if cmp -s "$temp/default/install/wosy" "$temp/private/install/wosy"; then exit 34; fi
sandbox="$temp"
wosy="$temp/private/install/wosy"
project="$sandbox/mixed_graph"
mkdir "$project" "$project/vendor_a" "$project/vendor_b"
run() { (cd "$project"; "$wosy" "$@"); }
git_owned() {
  env -i PATH=/usr/bin:/bin GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_ALLOW_PROTOCOL=file \
    GIT_AUTHOR_NAME=Fixture GIT_AUTHOR_EMAIL=fixture@example.invalid \
    GIT_COMMITTER_NAME=Fixture GIT_COMMITTER_EMAIL=fixture@example.invalid \
    GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z \
    /usr/bin/git --git-dir="$repo" "$@"
}
init_repo() {
  git_owned init --bare --quiet --template= --object-format=sha1 --initial-branch=fixture
  printf '[core]\n\trepositoryformatversion = 0\n\tfilemode = true\n\tbare = true\n' > "$repo/config"
}
package() {
  name="$1"; decl="$2"; body="$3"
  manifest="$(
    { printf '[package]\nname = "%s"\nsource_root = "src"\n' "$name"
      if [ -n "$decl" ]; then printf '%s\n' "$decl"; fi
    } | git_owned hash-object -w --stdin
  )"
  lib="$(printf '%%%%start\n%s\n%%%%end\n' "$body" | git_owned hash-object -w --stdin)"
  src="$(printf '100644 blob %s\tlibrary.w\n' "$lib" | git_owned mktree)"
  printf '040000 tree %s\tsrc\n100644 blob %s\twosy.toml\n' "$src" "$manifest" | git_owned mktree
}
tree_for() {
  nested="$(printf '040000 tree %s\t%s\n040000 tree %s\t%s\n' "$1" "$2" "$3" "$4" | git_owned mktree)"
  printf '040000 tree %s\tpackages\n' "$nested" | git_owned mktree
}
repo="$project/vendor_b"
init_repo
bridge="$(package bridge '[dependencies.leaf]
path = "../leaf"' 'dep = namespace leaf "library.w"; i32(i32) answer = fn(x) { dep.answer(x) };')"
leaf="$(package leaf '' 'i32(i32) answer = fn(x) { x + 1 };')"
later_leaf="$(package leaf '' 'i32(i32) answer = fn(x) { x + 19 };')"
pin_b="$(printf 'origin B selected\n' | git_owned commit-tree "$(tree_for "$bridge" bridge "$leaf" leaf)")"
next_b="$(printf 'origin B moved\n' | git_owned commit-tree "$(tree_for "$bridge" bridge "$later_leaf" leaf)" -p "$pin_b")"
git_owned update-ref refs/heads/fixture "$pin_b"
repo="$project/vendor_a"
init_repo
outer="$(package outer '[dependencies.helper]
path = "../helper"
[dependencies.bridge]
git = "./vendor_b"
path = "packages/bridge"' 'localdep = namespace helper "library.w"; remotepkg = namespace bridge "library.w"; i32(i32) answer = fn(x) { remotepkg.answer(localdep.identity(x)) };')"
helper="$(package helper '' 'i32(i32) identity = fn(x) { x };')"
later_helper="$(package helper '' 'i32(i32) identity = fn(x) { x + 7 };')"
pin_a="$(printf 'origin A selected\n' | git_owned commit-tree "$(tree_for "$outer" outer "$helper" helper)")"
next_a="$(printf 'origin A moved\n' | git_owned commit-tree "$(tree_for "$outer" outer "$later_helper" helper)" -p "$pin_a")"
git_owned update-ref refs/heads/fixture "$pin_a"
test "$pin_a" != "$pin_b"
run init
run dep add ./vendor_a --path packages/outer
test ! -e "$project/deps"
test "$(grep -c '^\[dependencies\.' "$project/wosy.toml")" -eq 1
test "$(grep -Fc "rev = \"$pin_a\"" "$project/wosy.lock")" -eq 2
test "$(grep -Fc "rev = \"$pin_b\"" "$project/wosy.lock")" -eq 2
for name in outer helper bridge leaf; do grep -Fx "[packages.$name]" "$project/wosy.lock"; done
repo="$project/vendor_a"
git_owned update-ref refs/heads/fixture "$next_a" "$pin_a"
repo="$project/vendor_b"
git_owned update-ref refs/heads/fixture "$next_b" "$pin_b"
# A benign absent second repository must not create a partial live graph.
mv "$project/vendor_b" "$sandbox/retained-vendor-b"
before="$(shasum -a 256 "$project/wosy.toml" "$project/wosy.lock")"
if run dep sync > "$sandbox/absent.log" 2>&1; then exit 17; fi
grep -F 'held local Git origin absent' "$sandbox/absent.log"
test ! -e "$project/deps"
test "$(shasum -a 256 "$project/wosy.toml" "$project/wosy.lock")" = "$before"
mv "$sandbox/retained-vendor-b" "$project/vendor_b"
run dep sync
for name in outer helper bridge leaf; do
  case "$name" in
    outer|helper) repo="$project/vendor_a"; pin="$pin_a";;
    *) repo="$project/vendor_b"; pin="$pin_b";;
  esac
  blob="$(git_owned rev-parse "$pin:packages/$name/src/library.w")"
  cmp "$project/deps/$name/src/library.w" <(git_owned cat-file blob "$blob")
  test -f "$project/deps/.wosy-pins/$name"
done
printf '%%%%start\nlib = namespace outer "library.w";\ni32 answer = lib.answer(41);\n%%%%end\n' > "$project/src/main.w"
run build
run run
printf 'locally owned\n' > "$project/deps/note"
fingerprint() {
  (cd "$project"; shasum -a 256 wosy.toml wosy.lock deps/*/src/library.w deps/.wosy-pins/* deps/note;
   stat -f '%d:%i' wosy.toml wosy.lock deps/*/src/library.w deps/.wosy-pins/* deps/note)
}
stable="$(fingerprint)"
run dep sync
test "$(fingerprint)" = "$stable"
grep -Fx 'locally owned' "$project/deps/note"
printf 'Darwin mixed local Git graph: four exact packages, two distinct origin pins after both HEADs moved, atomic absence refusal, Build/Run, no-op and preserved user file PASS\n'
