#!/bin/sh
# Write the check sums of all files in this folder to SHA256SUMS. Run it only after a deliberate change of a stored file.
# The public table link-table/links.txt is left out, because it is not part of this folder.
# Used for: the test of the stored files in ../verify.py.
cd "$(dirname "$0")" || exit 1
find . -type f ! -name SHA256SUMS ! -path ./link-table/links.txt | sed 's|^\./||' | LC_ALL=C sort | while read -r f; do sha256sum "$f"; done > SHA256SUMS
