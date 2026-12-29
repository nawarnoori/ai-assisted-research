# Used for: Remark rem:golden.
# Build and run: see README.md of the folder code.
"""D19: the eight ways to use Lemma 3 in the counterexample of rank 8. usage: python3 D19_table.py > results/table_rank8.out"""
src = open(__file__.replace('D19_table', 'D19_verify')).read().split('rng = random.Random(7); nbad')[0]; exec(src)
T = '0-1 1-2 2-3 3-4 4-5 5-6 6-7 7-8 7-9 6-10 5-11 4-12 3-13 2-14 1-15'.split(); H = '0-15 0-12 0-8 8-12 8-9 9-12 9-10 10-12 10-11 11-12 12-15 12-14 12-13 13-14 14-15'.split()
E = [tuple(map(int, e.split('-'))) for e in T]; nb = {}
for i, (a, b) in enumerate(E): nb.setdefault(a, []).append((b, i)); nb.setdefault(b, []).append((a, i))
def path(a, b, q=None):
    if a == b: return []
    for c, i in nb[a]:
        if c != q:
            p = path(c, b, a)
            if p is not None: return [i] + p
    return None
adj = {'x' + h: set() for h in H}; adj.update({'y' + t: set() for t in T})
for h in H:
    for i in path(*map(int, h.split('-'))): adj['x' + h].add('y' + T[i]); adj['y' + T[i]].add('x' + h)
V = frozenset(adj); r = rank(adj, V); f = make_f(adj); rng = random.Random(3)
print('points 16, tree edges', len(T), 'chords', len(H), 'rank', r, 'f', f(V)); print('numbers of neighbours:', {v: len(adj[v]) for v in sorted(V)})
print('one vertex contains the neighbours of another of its class:', any(v != w and v[0] == w[0] and adj[w] <= adj[v] for v in V for w in V), '; components', len(comps(adj, V)))
for v in sorted(V):
    if len(adj[v]) == 2:
        for q in sorted(adj[v]):
            p = next(iter(adj[v] - {q})); o = []
            for S in (V - {q} - adj[q], V - {q, p} - adj[p]):
                R = reduce(adj, S, rng); o.append(f'rank {rank(adj, S)}, f {f(S)}, {len(S)} vertices, {len(R)} after reduction, rank then {rank(adj, R)}')
            print(f'v = {v}, q = {q}, p = {p}: G-N[q]: {o[0]} | G-q-N[p]: {o[1]} | least number of neighbours outside N(q) of a vertex u != q: {min(len(adj[u] - adj[q]) for u in V if u[0] == q[0] and u != q)}')
