#!/bin/bash
# This script builds the Lean proofs of this folder from the beginning, inside a Docker container
# that has no access to the network. At the end it says whether every file was accepted, whether
# a proof was left out (the word "sorry"), and which axioms the final statements use.
#
# Usage:   LEAN_PACKAGES=/path/to/packages bash build.sh [MODULE...]
# Without a module it builds the final statements of the paper: JonesFitting.CheckSlice JonesFitting.CheckThree JonesFitting.Check
#
# The settings are environment variables. Only the first one has to be set.
#   LEAN_PACKAGES    is the folder that contains the Lean packages, among them "mathlib" (compiled)
#                    and "TauCeti". The file README.md says how to get them.
#   LEAN_IMAGE       is the name of the Docker image that contains Lean 4.36.0 and Python 3.
#                    The Dockerfile in this folder makes it.
#   LEAN_CORES       names the processor cores that the container may use, for example 0-7.
#                    Without this setting it may use all of them.
#   LEAN_MEMORY_GB   is the largest amount of memory, in GB, that the container may use.
#   LEAN_TIME_LIMIT  is the time after which the build is stopped, for example 600s or 1h.
#                    A slow computer may need a larger value than the default.
#   LEAN_JOBS        is the number of files that are compiled at the same time.
#   LEAN_LOG         is the name of the log, which is written to logs/NAME.log. A log that already
#                    has this name is replaced.
image="${LEAN_IMAGE:-knot-lean:4.36.0}"
memory="${LEAN_MEMORY_GB:-6}"
limit="${LEAN_TIME_LIMIT:-1500s}"
jobs="${LEAN_JOBS:-3}"
logname="${LEAN_LOG:-rebuild}"
if [ "$#" -eq 0 ]; then set -- JonesFitting.CheckSlice JonesFitting.CheckThree JonesFitting.Check; fi

if [ -z "${LEAN_PACKAGES:-}" ]; then
  echo "Please set LEAN_PACKAGES to the folder that contains the Lean packages mathlib and TauCeti, as README.md explains." >&2
  exit 2
fi
if [ ! -d "$LEAN_PACKAGES/mathlib" ] || [ ! -d "$LEAN_PACKAGES/TauCeti" ]; then
  echo "LEAN_PACKAGES is set to \"$LEAN_PACKAGES\", but there is no such folder with the packages mathlib and TauCeti in it." >&2
  exit 2
fi

# Docker needs complete paths.
here="$(cd "$(dirname "$0")" && pwd)"
packages="$(cd "$LEAN_PACKAGES" && pwd)"
log="$here/logs/$logname.log"

# The container is limited to certain cores only if LEAN_CORES is set.
cores=()
if [ -n "${LEAN_CORES:-}" ]; then cores=(--cpuset-cpus "$LEAN_CORES"); fi

# The folder "build" receives the compiled files. It is made new, so that nothing old is reused.
rm -rf "$here/build"
mkdir -p "$here/build" "$here/logs"

echo "The build has started. Its output goes to $log"
docker run --rm --name knot-lean-h --network none --memory "${memory}g" --memory-swap "${memory}g" "${cores[@]}" \
  -v "$packages":/pkgs:ro -v "$here":/proj -w /proj "$image" \
  timeout "$limit" python3 -I build.py "$jobs" "$@" > "$log" 2>&1
code=$?
echo "exit=$code" >> "$log"

# The rest reads the log and reports the result.
if [ "$code" -eq 124 ]; then echo "The build was stopped by the time limit of $limit."; fi
grep -E '^(ALL OK|NOT COMPLETE)' "$log" || echo "The build did not reach its end; the log says why."
echo "Lines of the log with the word sorry: $(grep -c sorry "$log")"
lists="$(tr '\n' ' ' < "$log" | grep -oE 'depends on axioms: *\[[^]]*\]')"
echo "Statements with a list of axioms: $(printf '%s' "$lists" | grep -c 'depends')"
echo "Axioms in these lists: $(printf '%s' "$lists" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | sort -u | tr '\n' ' ')"
if grep -q sorry "$log" && [ "$code" -eq 0 ]; then code=1; fi
exit $code
