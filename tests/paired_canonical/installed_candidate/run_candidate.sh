#!/usr/bin/env bash
# Compose a pinned source recipe and qualify one same-profile installed pair.
# Everything produced here is disposable; the only retained output is stdout.
set -euo pipefail
if (( $# != 6 )); then
  echo "usage: run_candidate.sh RECIPE DEV3_REPO DEV6_REPO SHARED_CARGO_TARGET STAGING_PARENT debug|release" >&2
  exit 64
fi
scripts=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
recipe=$(realpath -e -- "$1")
dev3=$(cd -- "$2" && pwd)
dev6=$(cd -- "$3" && pwd)
export CARGO_TARGET_DIR=$(cd -- "$4" && pwd)
parent=$(cd -- "$5" && pwd)
profile=$6
case "$profile" in debug|release) ;; *) exit 64 ;; esac
: "${WOSY_BUILD_SLOT:?a shared build-only launcher is required}"
export WOSY_BUILD_LANE=dev6
export PYTHONDONTWRITEBYTECODE=1
target_mount=$(findmnt -n -o ID --target "$CARGO_TARGET_DIR")
parent_mount=$(findmnt -n -o ID --target "$parent")
if [[ ! $target_mount =~ ^[0-9]+$ || $parent_mount != "$target_mount" ]]; then
  echo "candidate staging and Cargo output must share a mount for executable hardlinks" >&2
  exit 64
fi
stage=$(mktemp -d "$parent/wosy-installed-qualify.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
source_dir=$(mktemp -d "${TMPDIR:-/tmp}/wosy-recipe-source.XXXXXXXX")
trap 'rm -rf -- "$stage" "$source_dir"' EXIT
mkdir -p "$stage"/{bin,libexec}
python3 "$scripts/compose_source.py" "$recipe" "$dev3" "$dev6" "$source_dir"
"$WOSY_BUILD_SLOT" bash -euc '
  stage=$1; source_dir=$2; scripts=$3; profile=$4
  cd "$source_dir"
  args=(--features installed-cache-fixture)
  if [[ $profile == release ]]; then args+=(--release); fi
  # The restored private source has no prior Cargo outputs of its own.
  # Validating the receipts prevents a cache path from standing in for it.
  unset WOSY_INSTALLED_INCREMENTAL_PIPELINE
  unset WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3
  retire_aliases() {
    local bin keep pattern
    for bin in wosy wosy-main-flow-owner; do
      case $bin in
        wosy) keep="$stage/bin/$bin"; pattern="wosy-*" ;;
        *) keep="$stage/libexec/$bin"; pattern="wosy_main_flow_owner-*" ;;
      esac
      [[ -f $keep ]] || continue
      if [[ "$CARGO_TARGET_DIR/$profile/$bin" -ef "$keep" ]]; then
        rm -- "$CARGO_TARGET_DIR/$profile/$bin"
      fi
      find "$CARGO_TARGET_DIR/$profile/deps" -maxdepth 1 -type f -name "$pattern" -samefile "$keep" -delete
    done
    if [[ -f "$stage/owner.json" ]]; then
      python3 "$scripts/../retire_archived_compiler.py" "$stage/owner.json" "$source_dir" "$CARGO_TARGET_DIR" "$profile"
    fi
  }
  trap retire_aliases EXIT
  build_image() {
    local name=$1 destination=$2 receipt=$3 image
    cargo rustc --offline --locked -p wosy-cli --bin "$name" "${args[@]}" \
      --message-format=json-render-diagnostics -- -C strip=debuginfo >"$receipt"
    image=$(python3 "$scripts/../verify_cargo_image.py" "$receipt" "$source_dir" "$name" no)
    ln -- "$image" "$destination"
  }
  build_image wosy-main-flow-owner "$stage/libexec/wosy-main-flow-owner" "$stage/owner.json"
  digest=$("${WOSY_B3SUM:-b3sum}" "$stage/libexec/wosy-main-flow-owner")
  export WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3=${digest%% *}
  [[ $WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3 =~ ^[a-f0-9]{64}$ ]]
  build_image wosy "$stage/bin/wosy" "$stage/cli.json"
  python3 "$scripts/verify_shared_compiler.py" "$stage/owner.json" "$stage/cli.json" "$source_dir"
  sha256sum "$stage/bin/wosy" "$stage/libexec/wosy-main-flow-owner"
' bash "$stage" "$source_dir" "$scripts" "$profile"
env -u WOSY_INCREMENTAL python3 -u "$scripts/dependency_owner_query_reuse.py" "$stage/bin/wosy"
# Actual checks, parse and execution run without the Rust build slot.
# Only the fixture commands which do perform Build acquire it.
env -u WOSY_INCREMENTAL WOSY_TEST_ALL_ERRORS=1 \
  python3 -u "$scripts/independent_cst_witness.py" "$stage/bin/wosy"
env -u WOSY_INCREMENTAL python3 -u "$scripts/parse_check_seed.py" "$stage/bin/wosy"
env -u WOSY_INCREMENTAL python3 -u "$scripts/package_annotation_query_reuse.py" "$stage/bin/wosy"
