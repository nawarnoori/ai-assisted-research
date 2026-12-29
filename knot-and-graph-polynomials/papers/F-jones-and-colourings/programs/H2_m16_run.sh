#!/bin/bash
# regenerates every closed braid of M16's two runs (same generator, same seeds) and compares rho (M16's routine) with -lambda^2 (H2 routine); own V up to 9 strands
cd "$(dirname "$0")"
{ for j in "6 1 60000" "7 1 40000" "8 1 15000" "9 1 5000" "10 1 1200"; do ./H2_m16_words braid $j; done; for j in "7 2 20000" "8 2 10000" "9 2 3000" "10 2 600"; do ./H2_m16_words braid $j sweep; done; } | grep '^braid' | ./H2_lambda 9
