#!/bin/bash
# Builds modules of this folder in a container without network and with a memory limit.
# Usage: LEAN_PACKAGES=<folder with the packages> bash build.sh LOGNAME MEMORY_GB TIMELIMIT MODULE...
# LEAN_IMAGE is the container image with Lean 4.36.0 and Python 3. The build folder is made new each time.
here="$(cd "$(dirname "$0")" && pwd)"
pk="${LEAN_PACKAGES:?set LEAN_PACKAGES to the folder that contains mathlib and TauCeti}"
log="$here/logs/$1.log"; mem="$2"; limit="$3"; shift 3
rm -rf "$here/build"; mkdir -p "$here/build"
timeout "$limit" docker run --rm --name knot-lean-tutte --network none --memory "${mem}g" --memory-swap "${mem}g" \
  -v "$pk":/pkgs:ro -v "$here":/proj -w /proj "${LEAN_IMAGE:-knot-lean:4.36.0}" timeout "$limit" python3 -I build.py 3 "$@" > "$log" 2>&1
code=$?
echo "exit=$code" >> "$log"
exit $code
