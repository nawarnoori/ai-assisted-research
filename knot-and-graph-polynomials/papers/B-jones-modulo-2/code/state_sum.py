"""The Jones polynomial with integer coefficients, computed from a planar diagram code alone.

This is the state sum of the Kauffman bracket: the crossings are resolved one after another,
and a state is a matching of the open ends of arcs with a Laurent polynomial in A as its
coefficient.  The code comes from original/D8_check_bracket.py.  It uses neither the module M
nor any formula of the paper.

This is a module and is not run by itself. ../verify.py uses it for the tests of Section 4.
"""


def bracket(code):
    """The Kauffman bracket with value 1 on the diagram without crossings of the unknot."""
    left, states, open_ends = list(range(len(code))), {(): {0: 1}}, set()
    while left:
        c = max(left, key=lambda c: sum(a in open_ends for a in code[c]))
        left.remove(c)
        a, b, cc, d = code[c]
        new = {}
        for matching, poly in states.items():
            for pairs, e in ((((a, b), (cc, d)), 1), (((a, d), (b, cc)), -1)):
                partner = {}
                for x, y in matching:
                    partner[x], partner[y] = y, x
                loops = 0
                for x, y in pairs:
                    if x == y:
                        loops += 1
                        continue
                    px, py = partner.pop(x, None), partner.pop(y, None)
                    if px == y:
                        loops += 1
                        continue
                    ex, ey = x if px is None else px, y if py is None else py
                    partner[ex], partner[ey] = ey, ex
                key = tuple(sorted((x, y) for x, y in partner.items() if x < y))
                q = {k + e: v for k, v in poly.items()}
                for _ in range(loops):
                    r = {}
                    for k, v in q.items():
                        r[k + 2] = r.get(k + 2, 0) - v
                        r[k - 2] = r.get(k - 2, 0) - v
                    q = r
                target = new.setdefault(key, {})
                for k, v in q.items():
                    target[k] = target.get(k, 0) + v
        states = new
        for x in code[c]:
            open_ends ^= {x}
    assert list(states) == [()]
    p, q = {k: v for k, v in states[()].items() if v}, {}
    while p:                             # divide once by the loop value -A^2 - A^-2
        k = max(p)
        v = -p[k]
        q[k - 2] = v
        for j in (k, k - 4):
            p[j] = p.get(j, 0) + v
            if not p[j]:
                del p[j]
    return q


def jones(code, writhe):
    """The Jones polynomial as a dictionary from exponents of t to integers, t = A^-4."""
    result = {}
    for k, v in bracket(code).items():
        e = k - 3 * writhe
        assert e % 4 == 0
        result[-e // 4] = -v if writhe % 2 else v
    return {k: v for k, v in result.items() if v}
