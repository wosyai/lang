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
# Fail before consuming the shared compiler slot when this host cannot
# run the actual filesystem-local Unix socket used by the installed daemon.
python3 - <<'PY'
import errno
import socket
import tempfile
from pathlib import Path

try:
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="wosy-ipc-") as temp:
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
            listener.bind(str(Path(temp) / "probe.sock"))
            listener.listen(1)
except OSError as error:
    print(f"Local AF_UNIX daemon qualification cannot run: {error}", file=__import__("sys").stderr)
    raise SystemExit(77 if error.errno in (errno.EPERM, errno.EACCES, errno.EAFNOSUPPORT) else 70)
PY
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
  case "${WOSY_QUALIFY_RETAINED_PACKAGE:-0}" in
    0) args=(--features installed-cache-fixture) ;;
    1) args=(--features installed-retained-owner,trusted-openssl3-verifier) ;;
    *) echo "invalid retained package qualification mode" >&2; exit 64 ;;
  esac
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
if [[ ${WOSY_QUALIFY_RETAINED_PACKAGE:-0} == 1 ]]; then
  env -u WOSY_TEST_USER_DAEMON -u WOSY_INCREMENTAL python3 -u "$scripts/retained_package_frontdoor.py" "$stage/bin/wosy"
else
  env -u WOSY_INCREMENTAL python3 -u "$scripts/global_parse_check.py" "$stage/bin/wosy"
fi
