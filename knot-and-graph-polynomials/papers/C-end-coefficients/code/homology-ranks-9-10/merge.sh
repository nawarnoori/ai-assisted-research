#!/usr/bin/env bash
# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
# Put the output files of all processes together, check them and print the result.
# usage: merge.sh RANK SIZES FILE [FILE ...]
# The last line says COMPLETE, and the status is 0, only if every part is there exactly once with its end line and these two
# arguments, and every printed graph passes the checks in merge.py.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
exec python3 -I "$here/merge.py" "$1" "$2" "$("$here/betti9" count "$1" "$2")" "${@:3}"
