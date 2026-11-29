#!/bin/sh
set -eu
artifact="${1%/*}/main"
shift 2
exec "$artifact" "$@"
