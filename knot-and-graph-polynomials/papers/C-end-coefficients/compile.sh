#!/bin/sh
# Compile paper.tex and supplement/search-rules.tex, three times each, with the Docker image texlive/texlive:latest-small,
# without network access and with a memory limit, on one core. The supplement reads the numbers of the paper from build/paper.aux.
# The log files go to build/.
cd "$(dirname "$0")" || exit 1
mkdir -p build
tex() {
  for run in 1 2 3; do
    timeout 300 docker run --rm --network none --memory 4g --cpus=1 --user "$(id -u):$(id -g)" -e HOME=/tmp -e TEXMFVAR=/tmp \
      -v "$PWD":/p -w /p texlive/texlive:latest-small \
      nice -n19 pdflatex -interaction=nonstopmode -halt-on-error -output-directory build "$1" > "build/run$run.txt" \
      || { tail -30 "build/run$run.txt"; exit 1; }
  done
  grep -E "Overfull|undefined|multiply|Warning|^!|Output" build/run3.txt
}
tex paper.tex
tex supplement/search-rules.tex
cp build/paper.pdf paper-C-draft-2026-12-27n.pdf
cp build/search-rules.pdf supplement-search-rules.pdf
