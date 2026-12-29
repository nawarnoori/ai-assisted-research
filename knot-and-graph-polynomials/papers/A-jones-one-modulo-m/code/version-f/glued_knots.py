"""Builds the glued knots of Table 10 and of Theorem C from the planar diagram codes of the pieces.

Run from the folder of the paper (plain Python, about one minute):
    python3 code/version-f/glued_knots.py > outputs/version-f/glued.json
Input: outputs/version-f/codes.json (see read_codes.py). Output: planar diagram codes; for the knots G_n of Theorem C
also the two crossings c2 and c3 of the last copy of M. After every gluing the program tests the exact formula of
Theorem 12.1 or 13.2 and that the result is a single closed curve drawn on the sphere.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from diagrams import (braid, change, content, from_pd, g, glue, glue12, jones, minus1, mirror, mul,  # noqa: E402
                      link_R, to_pd)

# Crossings, counted from 0 in codes.json, whose change gives the unknot (together, if there are several).
UNKNOTTING = {"a": [7], "d": [0, 10], "e": [2], "f": [11], "Q_4'": [17], "Q_5": [182], "M": [23, 25, 27]}
# Crossings with the condition (*) of Theorem 12.1.
AGAINST = {"b": 11, "c": 2}
# For each modulus the pieces in order of gluing; a pair (name, ...) is the diagram M with pieces glued into it.
TABLE = {
    6: ("c", "b"), 8: ("Q_4'", "a"), 9: ("c", "c"), 10: ("Q_5", "a"), 12: ("Q_4'", "e"), 15: ("Q_5", "e"),
    16: ("Q_4'", "Q_4'"), 18: ("e", "d", "f"), 20: ("Q_5", "Q_4'"), 24: ("Q_4'", "d", "e"), 25: ("Q_5", "Q_5"),
    27: ("M", "e", "e", "e"), 30: ("Q_5", "d", "e"), 32: ("Q_4'", "d", "Q_4'"), 36: ("e", "d", "d", "e"),
    45: ("M", "e", "e", "Q_5"), 60: ("Q_5", "d", "d", "e"), 75: ("M", "e", "Q_5", "Q_5"),
    81: ("M", "M", "e", "e", "e", "e"), 125: ("M", "Q_5", "Q_5", "Q_5"),
}
TREFOIL = {1: minus1(jones(braid([1, 1, 1], 2))), -1: minus1(jones(braid([-1, -1, -1], 2)))}


def pieces(codes):
    """The diagrams of the pieces; Q_5 is the closure of a_5 s_1^-2 a_5^-1 s_1 s_2 s_3."""
    diagrams = {name: from_pd(codes[name]) for name in ("a", "b", "c", "d", "e", "f", "Q_4'", "M")}
    word = codes["braids"]["a_5"]
    diagrams["Q_5"] = braid(word + [-1, -1] + [-x for x in reversed(word)] + [1, 2, 3])
    return diagrams


def join(D, i, E, j):
    """Theorem 13.2, with the mirror image of E if the signs require it. Tests the formula."""
    if E[j][0] != D[i][0]:
        E = mirror(E)
    G, from_d, from_e = glue(D, i, E, j)
    assert mul(minus1(jones(G)), TREFOIL[D[i][0]]) == mul(minus1(jones(D)), minus1(jones(E)))
    return G, from_d, from_e


def chain(parts, D):
    G, place = D[parts[0]], UNKNOTTING[parts[0]][0]
    for number, name in enumerate(parts[1:], 1):
        G, _, new = join(G, place, D[name], UNKNOTTING[name][0])
        if number < len(parts) - 1:
            place = new[UNKNOTTING[name][1]]
    return G


def tree(parts, D):
    """Glue pieces into M; each piece M that is glued in brings two new places."""
    G, places = D["M"], list(UNKNOTTING["M"])
    for name in parts[1:]:
        place = places.pop(0)
        G, old, new = join(G, place, D[name], UNKNOTTING[name][0])
        places = [old[x] for x in places] + [new[x] for x in UNKNOTTING[name][1:]]
    assert not places
    return G


def against(parts, D):
    """Theorem 12.1, with its formula (1+t+t^2)(V_G - 1) = -t^(1-(e1+e2)/2) (W_1 - 1)(W_2 - 1)."""
    (A, i), (B, j) = [(D[name], AGAINST[name]) for name in parts]
    G = glue12(A, i, B, j)
    W = [minus1({k - 3 * link_R(X, c): v for k, v in jones(X).items()}) for X, c in ((A, i), (B, j))]
    shift = 1 - (A[i][0] + B[j][0]) // 2
    assert mul(minus1(jones(G)), {0: 1, 1: 1, 2: 1}) == {k + shift: -v for k, v in mul(*W).items()}
    return G


def build(modulus, D):
    parts = TABLE[modulus]
    return against(parts, D) if parts[0] == "c" else tree(parts, D) if parts[0] == "M" else chain(parts, D)


def family(name, D, steps=3):
    """The knots G_1, G_2, ... of Theorem C, starting from a knot with an unknotting crossing."""
    G, place, out = D[name], UNKNOTTING[name][0], []
    if G[place][0] < 0:
        G = mirror(G)
    for _ in range(steps):
        G, of_m, _ = join(D["M"], UNKNOTTING["M"][0], G, place)
        place, other = of_m[UNKNOTTING["M"][1]], of_m[UNKNOTTING["M"][2]]
        out.append((G, place, other))
    return out


if __name__ == "__main__":
    D = pieces(json.loads((HERE.parents[1] / "outputs/version-f/codes.json").read_text()))
    lines = []
    for modulus in TABLE:
        G = build(modulus, D)
        V = jones(G)
        assert content(minus1(V)) == g(V) == modulus and V != {0: 1}
        print(modulus, len(G), file=sys.stderr, flush=True)
        lines.append(f'"{modulus}": ' + json.dumps({"pieces": TABLE[modulus], "pd": to_pd(G)}, separators=(",", ":")))
    for m, name in ((2, "a"), (3, "e"), (4, "Q_4'"), (5, "Q_5")):
        for n, (G, second, third) in enumerate(family(name, D), 1):
            assert all(jones(change(G, places)) == {0: 1} for places in ([second], [third], [second, third]))
            print("family", m, n, len(G), file=sys.stderr, flush=True)
            lines.append(f'"G_{n} for {m}": ' + json.dumps({"start": name, "c2": second, "c3": third, "pd": to_pd(G)},
                                                           separators=(",", ":")))
    print("{" + ",\n".join(lines) + "}")
