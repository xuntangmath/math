#!/bin/sh
# Run from anywhere. With no arguments, check all libraries.
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  for audit in checks/*/Audit.lean; do
    dir=${audit%/*}
    set -- "$@" "${dir##*/}"
  done
fi
for lib do
  case "$lib" in
    ''|*[!A-Za-z0-9]*) echo "Invalid library name $lib" >&2; exit 2 ;;
  esac
  test -f "$lib.lean" && test -f "checks/$lib/Audit.lean" || {
    echo "Unknown library $lib" >&2
    exit 2
  }
done
lake build "$@"
replay() {
  name=$1
  for source in "$name"/*.lean; do
    mod=${source##*/}
    set -- "$@" "$name.${mod%.lean}"
  done
  lake env lean -DwarningAsError=true --run checks/Replay.lean "$@"
}
for lib do
  lake env lean -DwarningAsError=true "checks/$lib/Audit.lean"
  replay "$lib"
done
