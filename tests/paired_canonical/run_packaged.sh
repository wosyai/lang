#!/usr/bin/env bash
# Build exactly the Dev3 pin twice (incumbent then patched) against one Dev6
# owner. Only the staged bin/wosy is bound to the owner. No project checkout
# or game source is edited. Run with shared Cargo output on the same filesystem.
set -euo pipefail
if [[ $# != 3 ]]; then echo 'usage: run_packaged.sh DEV3_GIT_DIR SHARED_CARGO_TARGET STAGING_PARENT' >&2; exit 64; fi
if ! command -v clang >/dev/null; then
  echo 'The public Build/Run fixture requires clang on PATH before staging the paired CLI.' >&2
  exit 69
fi
scripts=$(cd "$(dirname "$0")" && pwd)
dev6=$(cd "$scripts/../.." && pwd)
dev6_commit=$(git -C "$dev6" rev-parse --verify HEAD)
verify_dev6_pin() {
  [[ $(git -C "$dev6" rev-parse --verify HEAD) == "$dev6_commit" ]] &&
    git -C "$dev6" diff --quiet "$dev6_commit" -- ||
    { echo "Dev6 source changed during packaged acceptance (expected $dev6_commit)." >&2; return 75; }
}
verify_dev6_pin
dev3=$(cd "$1" && pwd)
export CARGO_TARGET_DIR=$(cd "$2" && pwd)
parent=$(cd "$3" && pwd)
# The package pins exact Cargo executable inodes without copying images.
# Compare mount IDs, not devices: bind mounts can have the same device
# number without permitting a hardlink across them.
target_mount=$(findmnt -n -o ID --target "$CARGO_TARGET_DIR")
parent_mount=$(findmnt -n -o ID --target "$parent")
if [[ ! $target_mount =~ ^[0-9]+$ || $target_mount != "$parent_mount" ]]; then
  printf 'Packaged acceptance needs STAGING_PARENT on the same mount as SHARED_CARGO_TARGET (%s).\n' "$CARGO_TARGET_DIR" >&2
  exit 64
fi
stage=$(mktemp -d "$parent/wosy-canonical-release.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
mkdir -p "$stage"/{sources,bin,libexec,observed/bin,observed/libexec}
pin=$(<"$scripts/dev3.pin")
[[ "$pin" =~ ^[a-f0-9]{40}$ ]]
[[ $(git -C "$dev3" rev-parse "$pin^{commit}") == "$pin" ]]
git -C "$dev3" archive "$pin" | tar -x -C "$stage/sources"
# Build commands and relinking execute within the caller's shared slot. The
# standalone tests below never hold it. b3sum may be supplied via WOSY_B3SUM.
slot=(); shared_slot=no
if [[ -n ${WOSY_BUILD_SLOT:-} ]]; then slot=("$WOSY_BUILD_SLOT"); shared_slot=yes; fi
"${slot[@]}" bash -euc '
  stage=$1; dev6=$2; scripts=$3; shared_slot=$4
  discard_archive_images() {
    [[ $shared_slot == yes ]] || return 0
    # These three CLI images belong to a disposable source archive, not
    # to any active front. While holding the normal build slot, remove only
    # Cargo output links that are identical to an already pinned test image.
    # Dependencies, other executable inodes and the ordinary companion
    # build are untouched. The three test pins drain outside the build slot.
    local image owner
    owner="$stage/libexec/wosy-main-flow-owner"
    if [[ -f "$owner" ]]; then
      # Both the uninstrumented and observed stages still hold this inode
      # during acceptance; its Cargo aliases should not survive the run.
      if [[ "$CARGO_TARGET_DIR/release/wosy-main-flow-owner" -ef "$owner" ]]; then
        rm -- "$CARGO_TARGET_DIR/release/wosy-main-flow-owner"
      fi
      find "$CARGO_TARGET_DIR/release/deps" -maxdepth 1 -type f -name "wosy_main_flow_owner-*" \
        -samefile "$owner" -delete
    fi
    for image in "$stage/incumbent" "$stage/bin/wosy" "$stage/observed/bin/wosy"; do
      [[ -f $image ]] || continue
      if [[ "$CARGO_TARGET_DIR/debug/wosy" -ef "$image" ]]; then
        rm -- "$CARGO_TARGET_DIR/debug/wosy"
      fi
      find "$CARGO_TARGET_DIR/debug/deps" -maxdepth 1 -type f -name "wosy-*" \
        -samefile "$image" -delete
    done
    # Fully linked package images no longer need this private compiler
    # intermediate. The next free-slot pass recreates it from source.
    if [[ -f "$stage/paired.json" ]]; then
      python3 "$scripts/retire_archived_compiler.py" "$stage/paired.json" "$stage/sources" "$CARGO_TARGET_DIR"
    fi
  }
  trap discard_archive_images EXIT
  build_image() {
    local source=$1 name=$2 destination=$3 compiler=$4 log=$5
    shift 5
    cd "$source"
    if [[ $compiler == yes ]]; then
      # Cargo shares relative dep-info in this target. Do not let another
      # worktrees cache entry qualify as this source, or clean its outputs.
      local entry
      for entry in "$source"/crates/wosy-*/src/lib.rs "$source"/stdlib/src/release_component.rs; do
        [[ ! -f $entry ]] || touch -- "$entry"
      done
    fi
    if [[ $name == wosy ]]; then
      # Strip only final linked debug sections, not Rust libraries. The
      # resulting Cargo-emitted image is the same one we qualify below.
      cargo rustc --offline --locked -p wosy-cli --bin "$name" --message-format=json-render-diagnostics "$@" -- -C strip=debuginfo >"$log"
    else
      cargo build --offline --locked -p wosy-cli --bin "$name" --message-format=json-render-diagnostics "$@" >"$log"
    fi
    local image
    image=$(python3 "$scripts/verify_cargo_image.py" "$log" "$source" "$name" "$compiler")
    ln -- "$image" "$destination"
  }
  build_image "$dev6" wosy-main-flow-owner "$stage/libexec/wosy-main-flow-owner" yes "$stage/owner.json" --release
  cd "$stage/sources"
  unset WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3
  build_image "$stage/sources" wosy "$stage/incumbent" yes "$stage/incumbent.json"
  export GIT_CEILING_DIRECTORIES="$stage"
  before=$(git hash-object crates/wosy-cli/src/installed_main_flow.rs)
  git apply --check "$scripts/dev3-installed-v3.patch"
  git apply "$scripts/dev3-installed-v3.patch"
  git apply "$scripts/dev3-typed-boolean-query.patch"
  git apply "$scripts/dev3-typed-float-query.patch"
  git apply "$scripts/dev3-reached-boolean-atom.patch"
  git apply "$scripts/dev3-distinct-typed-value-facts.patch"
  git apply "$scripts/dev3-bounded-api.patch"
  git apply "$scripts/dev3-bounded-cli.patch"
  test "$before" != "$(git hash-object crates/wosy-cli/src/installed_main_flow.rs)"
  digest=$("${WOSY_B3SUM:-b3sum}" "$stage/libexec/wosy-main-flow-owner")
  export WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3=${digest%% *}
  [[ "$WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3" =~ ^[a-f0-9]{64}$ ]]
  build_image "$stage/sources" wosy "$stage/bin/wosy" yes "$stage/paired.json"
  # Keep the real package binary above uninstrumented. An independently
  # linked test binary observes only the receipt after owner commit.
  ln "$stage/libexec/wosy-main-flow-owner" "$stage/observed/libexec/wosy-main-flow-owner"
  python3 "$scripts/stage_receipt_observer.py" "$stage/sources"
  # This last image differs only in its instrumented CLI source and
  # follows the verified paired compiler within the same held build slot.
  build_image "$stage/sources" wosy "$stage/observed/bin/wosy" no "$stage/observed.json"
  ! cmp -s "$stage/bin/wosy" "$stage/observed/bin/wosy"

' bash "$stage" "$dev6" "$scripts" "$shared_slot"
# Keep the instrumented image only while measuring query receipts. Neither
# ordinary Build nor the uninstrumented Check comparison uses it afterwards.
PYTHONDONTWRITEBYTECODE=1 python3 -u "$dev6/tests/installed_main_flow_check.py" "$stage/bin/wosy" "$stage/incumbent" --observe-reuse-bin "$stage/observed/bin/wosy" --observations-only
rm -- "$stage/observed/bin/wosy"
PYTHONDONTWRITEBYTECODE=1 python3 -u "$dev6/tests/installed_main_flow_check.py" "$stage/bin/wosy" "$stage/incumbent" --include-lifecycle
verify_dev6_pin
printf 'Packaged MainFlow Check parity passed; Dev3 %s / Dev6 %s\n' "$pin" "$dev6_commit"
