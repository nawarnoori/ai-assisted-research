# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
"""Compare betti9 with D9 and D11. usage: compare.py FOLDER STORED
STORED holds the folders D9_out and D11_out with the outputs for single graphs, which are not in this package (see ../../README.md); the result of the comparison is in results/.
FOLDER holds rR.dump (betti9, BETTI_DUMP), cR*.txt and cR*.dump (listC: the search of program C with the homology step of betti9).
Test 1, homology step: listC against the stored tables of D9 and D11 for rank 8, every column and every pair of class sizes, repeats included.
Test 2, homology step without repeats: betti9 against the tables of D9 for ranks 2 to 7, in which isomorphic graphs were removed.
Test 3, search: the set of (invariant of the graph, class sizes, b, |f|) from the search of program E against that from program C."""
import glob, re, sys
import numpy as np
S = sys.argv[1]; P = sys.argv[2] + '/'
K = ['graphs', 'largest_f', 'largest_b', 'b>f', 'several_degrees', 'most_degrees', 'contractible_homology', 'wide']; MAX = {'largest_f', 'largest_b', 'most_degrees', 'bmore'}
def table(files):
    T = {}
    for f in files:
        for l in open(f):
            assert 'NOT CERTIFIED' not in l
            if not l.startswith('sizes'): continue
            t = T.setdefault(tuple(map(int, l.split()[2:4])), dict.fromkeys(K + ['bmore'], 0))
            for k in K + ['bmore']:
                x = int(re.search(r'\(largest (\d+)\)' if k == 'bmore' else re.escape(k) + r' (\d+)', l)[1]); t[k] = max(t[k], x) if k in MAX else t[k] + x
    return T
def dump(files):
    t = np.dtype([('h', '<u8'), ('n', '<i4'), ('m', '<i4'), ('b', '<i4'), ('f', '<i4')])
    return np.unique(np.concatenate([np.unique(np.fromfile(f, t)) for f in files]))
own = table(sorted(glob.glob(S + '/c8_*.txt'))); d9 = table([P + 'D9_out/rank8_logs.txt']); d11 = table([P + 'D11_out/rank8_full.txt'])
print('test 1, rank 8:', len(own), 'pairs of class sizes,', sum(t['graphs'] for t in own.values()), 'graphs with repeats; equal to D9:', own == d9, '; equal to D11:', own == d11)
for r in range(3, 9):
    a = dump([f'{S}/r{r}.dump']); b = dump(sorted(glob.glob(f'{S}/c{r}.dump')) + sorted(glob.glob(f'{S}/c{r}_*.dump')))
    print(f'test 3, rank {r}: {len(a)} different graphs from betti9, {len(b)} from program C, same set: {len(a) == len(b) and bool((a == b).all())}; invariants shared by two entries: {len(a) - len(np.unique(a["h"]))}')
    if r == 8: continue
    t9 = table([P + f'D9_out/rank{r}.log']); bad = 0; tot = 0
    for (n, m), t in t9.items():
        x = a[(a['n'] == n) & (a['m'] == m)]; tot += t['graphs']; more = x['b'] > x['f']
        bad += (len(x), x['f'].max(), x['b'].max(), more.sum(), x['b'][more].max() if more.any() else 0, (x['b'] == 0).sum()) != (t['graphs'], t['largest_f'], t['largest_b'], t['b>f'], t['bmore'], t['contractible_homology'])
    print(f'test 2, rank {r}: {len(t9)} pairs of class sizes and {tot} graphs in D9; pairs with a difference in number, largest |f|, largest b, number and largest b of the graphs with b > |f|, number contractible: {bad}')
