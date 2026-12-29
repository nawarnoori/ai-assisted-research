#!/bin/sh
# Compile paper.tex three times in the TeX Live container, without network and with a memory limit, on one core.
cd "$(dirname "$0")" || exit 1
mkdir -p build
for run in 1 2 3; do
  docker run --rm --network none --memory 4g --cpus=1 --user "$(id -u):$(id -g)" -e HOME=/tmp -e TEXMFVAR=/tmp \
    -v "$PWD":/p -w /p texlive/texlive:latest-small \
    nice -n19 pdflatex -interaction=nonstopmode -halt-on-error -output-directory build paper.tex > "build/run$run.txt" || { tail -30 "build/run$run.txt"; exit 1; }
done
grep -E "Overfull|undefined|Warning|^!|Output" build/run3.txt
cp build/paper.pdf paper-F-draft-2026-12-27n.pdf
