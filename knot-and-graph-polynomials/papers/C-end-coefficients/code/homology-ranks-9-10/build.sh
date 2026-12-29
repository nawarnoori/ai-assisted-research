#!/usr/bin/env bash
# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
# Build the program so that it needs no libraries on the machine where it runs. x86-64-v2 (every server processor since about 2010) is enough.
set -eu
cd "$(dirname "$0")"
g++ -O3 -march=x86-64-v2 -std=c++20 -static src/betti9.cpp -o betti9.new
mv betti9.new betti9   # a running copy keeps the old file
