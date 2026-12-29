# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
"""Project the cost of a whole rank from a sample. usage: estimate.py PARTS_PER_SIZE SAMPLE_FILE"""
import collections, re, sys, statistics as st
per = int(sys.argv[1]); d = collections.defaultdict(list)
for l in open(sys.argv[2]):
    d[int(re.search(r' size (\d+)', l)[1])].append((float(re.search(r' seconds ([\d.]+)', l)[1]), int(re.search(r' graphs (\d+)', l)[1]), len(l)))
T = V = G = W = B = 0
for n, x in sorted(d.items()):
    for i in range(3):
        y = [a[i] for a in x]; e = per * st.mean(y); v = (per * st.stdev(y)) ** 2 / len(y) if len(y) > 1 else 0
        if i == 0: T += e; V += v; s = f'size {n}: {len(y)} parts, mean {st.mean(y):.2f} s, longest {max(y):.2f} s'
        elif i == 1: G += e; W += v; print(s, f', projected graphs {e:.0f}')
        else: B += e
print(f'projected: {T / 3600:.2f} core-hours (standard error {V ** .5 / 3600:.2f}), {G / 1e6:.0f} million graphs with repeats (standard error {W ** .5 / 1e6:.0f}), output {B / 1e6:.1f} MB')
