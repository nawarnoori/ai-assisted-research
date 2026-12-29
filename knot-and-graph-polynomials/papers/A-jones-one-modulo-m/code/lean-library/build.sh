#!/bin/bash
# This script builds the Lean files in the folder "our-work" inside a Docker container that has
# no access to the network, and reports the axioms of the statements.
#
# Usage:   LEAN_LIBRARY=/path/to/quantum-topology bash build.sh TARGET...
# A target is the name of a file in our-work/OurCheck, for example OurCheck.Divisibility.
# README.md lists the targets, with the time and the memory that they need.
#
# The settings are environment variables. Only the first one has to be set.
#   LEAN_LIBRARY     is the folder with the clone of the library "Quantum topology in Lean", in which
#                    Mathlib is compiled. README.md says how to get it. The build writes compiled
#                    files of the library into this folder.
#   LEAN_IMAGE       is the name of the Docker image that contains Lean 4.33.1.
#                    The Dockerfile in this folder makes it.
#   LEAN_CORES       names the processor cores that the container may use, for example 0-7.
#                    Without this setting it may use all of them.
#   LEAN_JOBS        is the number of threads that Lean uses.
#   LEAN_MEMORY_GB   is the largest amount of memory, in GB, that the container may use.
#   LEAN_TIME_LIMIT  is the time after which the build is stopped, for example 2h.
image="${LEAN_IMAGE:-knot-lean:4.33.1}"
jobs="${LEAN_JOBS:-4}"
memory="${LEAN_MEMORY_GB:-12}"
limit="${LEAN_TIME_LIMIT:-2h}"

if [ "$#" -eq 0 ]; then
  echo "Please name at least one target, for example OurCheck.Divisibility; README.md lists them." >&2
  exit 2
fi
if [ -z "${LEAN_LIBRARY:-}" ]; then
  echo "Please set LEAN_LIBRARY to the folder with the clone of the library quantum-topology, as README.md explains." >&2
  exit 2
fi
if [ ! -d "$LEAN_LIBRARY/library/.lake/packages/mathlib" ]; then
  echo "LEAN_LIBRARY is set to \"$LEAN_LIBRARY\", but there is no clone of quantum-topology with a downloaded Mathlib in it." >&2
  exit 2
fi

# Docker needs complete paths.
here="$(cd "$(dirname "$0")" && pwd)"
library="$(cd "$LEAN_LIBRARY" && pwd)"

# The container is limited to certain cores only if LEAN_CORES is set.
cores=()
if [ -n "${LEAN_CORES:-}" ]; then cores=(--cpuset-cpus "$LEAN_CORES"); fi

docker run --rm --name knot-lean-a --network none --memory "${memory}g" --memory-swap "${memory}g" "${cores[@]}" \
  -e LEAN_NUM_THREADS="$jobs" -e MATHLIB_NO_CACHE_ON_UPDATE=1 \
  -v "$library":/work/quantum-topology -v "$here/our-work":/work/our-work -w /work/our-work \
  "$image" timeout "$limit" lake build "$@"
