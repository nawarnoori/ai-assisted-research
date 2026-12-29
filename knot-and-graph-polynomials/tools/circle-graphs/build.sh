#!/usr/bin/env bash
# Builds all programs into bin/. Needs only g++ 11 or newer (or another C++20 compiler in the variable CXX).
# usage: ./build.sh             for this machine (fastest)
#        ./build.sh portable    without shared libraries, for any x86-64 processor since about 2010, to copy to other machines
set -eu
cd "$(dirname "$0")"
flags="-O3 -std=c++20 -Wall -pthread"
if [ "${1:-}" = portable ]; then flags="$flags -march=x86-64-v2 -static -Wl,--whole-archive -lpthread -Wl,--no-whole-archive"; else flags="$flags -march=native"; fi
mkdir -p bin
for p in enumerate kappa homology check-picture merge; do
    ${CXX:-g++} src/$p.cpp $flags -o bin/$p.new
    mv bin/$p.new bin/$p        # a running copy keeps the old file
done
