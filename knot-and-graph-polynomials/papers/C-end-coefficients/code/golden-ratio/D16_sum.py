#!/usr/bin/env python3
# Used for: Remark rem:golden.
# Build and run: see README.md of the folder code.
"""D16_sum.py: sums the outputs of the count runs of D16_mc (files D16_out/count_*.out) and lists the failures of all runs.
   python3 D16_sum.py > D16_out/summary.out"""
import re, glob, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
print('value of a picture at the bound phi^rank: the smallest sum, over the options at its places, of phi^(-rank loss) over the terms')
for mode, text in (('R', 'TERMS FULLY REDUCED'), ('U', 'TERMS AS THE PROOF NAMES THEM, NOT REDUCED')):
    groups = [('all pictures with 4 to 8 points', 'D16_out/count_%s_exh[4-8].out' % mode),
              ('all pictures with 9 points, 46 of the 47 trees (not the star)', 'D16_out/count_%s_exh9_part*.out' % mode),
              ('random pictures (modes random, planted, rich; seeds 2 and 3)', 'D16_out/count_%s_random*.out D16_out/count_%s_planted*.out D16_out/count_%s_rich*.out' % (mode, mode, mode)),
              ('pictures of D12c with value above 0.97 at some weights (D16_hard_pictures.txt)', 'D16_out/count_%s_file_hard.out' % mode),
              ('5,000 pictures found by the walk with the first picture alone (D16_primal_tight_pictures.txt)', 'D16_out/count_%s_file_primal_tight.out' % mode),
              ('named pictures of D12 to D14 (D16_named_pictures.txt)', 'D16_out/count_%s_file_named.out' % mode),
              ('stored pictures of D4 to D6 (D16_stored_pictures.txt)', 'D16_out/count_%s_file_stored.out' % mode),
              ('pictures of D16_primal_tight_pictures.txt with one more edge of H at every tree edge with two neighbours (D16_broken_pair_pictures.txt)', 'D16_out/count_%s_file_broken_pair.out' % mode)]
    tot = [0] * 14
    print()
    print(text)
    for name, pat in groups:
        files = sorted(set(f for q in pat.split() for f in glob.glob(q)))
        v = [0] * 14
        mxf = mxb = mxt = 0.0
        for f in files:
            s = open(f).read()
            m = re.search(r'reduced connected pictures checked: (\d+)', s)
            v[0] += int(m[1])
            m = re.search(r'D16 planar pictures: (\d+); value above 1 with the first picture alone: (\d+) \(largest value ([\d.]+)\); value above 1 with both pictures: (\d+) \(largest value ([\d.]+)', s)
            v[1] += int(m[1]); v[2] += int(m[2]); v[3] += int(m[4])
            mxf = max(mxf, float(m[3])); mxb = max(mxb, float(m[5]))
            m = re.search(r'every place is in case S1: in the first picture (\d+); in both pictures (\d+)', s)
            v[4] += int(m[1]); v[5] += int(m[2])
            m = re.search(r'not planar: (\d+); value above 1: (\d+)', s)
            v[6] += int(m[1]); v[7] += int(m[2])
            m = re.search(r'FAILURES: (\d+)', s)
            v[8] += int(m[1])
            m = re.search(r'no two adjacent vertices with two neighbours each: planar (\d+); not planar (\d+)', s)
            v[9] += int(m[1]); v[10] += int(m[2])
            m = re.search(r'has value above 1 at every vertex with two neighbours\): planar (\d+) \(largest value of the best step in a planar picture ([\d.]+)\); not planar (\d+); pictures with no vertex with two neighbours: (\d+)', s)
            v[11] += int(m[1]); v[12] += int(m[3]); v[13] += int(m[4])
            mxt = max(mxt, float(m[2]))
        for k in range(14):
            tot[k] += v[k]
        print('%s (%d files)' % (name, len(files)))
        print('   reduced connected pictures checked by the case analysis (both pictures of a planar one are counted): %d; failures: %d' % (v[0], v[8]))
        print('   planar pictures: %d; value above 1 with the first picture alone: %d (largest %.6f); with both pictures: %d (largest %.6f)' % (v[1], v[2], mxf, v[3], mxb))
        print('   planar pictures in which every place is in case S1: first picture %d, both pictures %d' % (v[4], v[5]))
        print('   planar pictures of value above 1 with the first picture alone that have no two adjacent vertices with two neighbours each: %d' % v[9])
        print('   pictures that are not planar: %d; of these with value above 1: %d; of these without two adjacent vertices with two neighbours each: %d' % (v[6], v[7], v[10]))
        print('   pictures without a good step at a vertex with two neighbours (test on the bipartite graph alone): planar %d (largest value of the best step %.6f); not planar %d; pictures with no vertex with two neighbours: %d' % (v[11], mxt, v[12], v[13]))
    print('TOTAL: checked %d; failures %d; planar %d; above 1 with the first picture alone %d, of these without such a pair of vertices %d; above 1 with both pictures %d; every place S1 in the first picture %d, in both %d; not planar %d, of these above 1: %d, of these without such a pair %d'
          % (tot[0], tot[8], tot[1], tot[2], tot[9], tot[3], tot[4], tot[5], tot[6], tot[7], tot[10]))
    print('TOTAL: pictures without a good step at a vertex with two neighbours: planar %d; not planar %d; pictures with no vertex with two neighbours: %d' % (tot[11], tot[12], tot[13]))
print()
print('WALKS')
for f in sorted(glob.glob('D16_out/walk_*.out')):
    s = open(f).read()
    m = re.search(r'evaluated \(repeats possible\): (\d+); restarts: (\d+); pictures of value above 1: (\d+) \(different ones written: (\d+)\)', s)
    m2 = re.search(r'largest value: ([\d.]+)', s)
    print('%s: pictures evaluated %s; of value above 1: %s (different ones written %s); largest value %s' % (f, m[1], m[3], m[4], m2[1]) if m else f + ': not finished')
print()
bad = 0
n = 0
for f in sorted(glob.glob('D16_out/*.out')):
    if f.endswith('summary.out') or f.endswith('phi_bound.out') or f.endswith('prop7_check.out') or '/opt' in f:
        continue
    s = open(f).read()
    n += 1
    m = re.search(r'FAILURES: (\d+)', s)
    if not m or int(m[1]) != 0:
        bad += 1
        print('NOT CLEAN: ' + f)
print('output files of D16_mc read: %d; files without the line "FAILURES: 0": %d' % (n, bad))
