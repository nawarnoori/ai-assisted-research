# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Is the HOMFLY-PT polynomial of any new knot for 5 equal to 1 modulo 5?

    sage -python /work/twist/all-lengths/homfly_modulo_5_of_new_knots.py FILE [...]   (SageMath image)

Each FILE holds lines "name,knot signature". Regina computes the polynomial in the
variables a and z; the script prints how many of its coefficients, after subtracting 1,
are not divisible by 5 (0 would mean "1 modulo 5"), and the largest number dividing all.
"""
import csv, sys, re, math
sys.path.insert(0, "/work/pylib")
import regina
for path in sys.argv[1:]:
    for name, signature in csv.reader(open(path)):
        poly = regina.Link.fromKnotSig(signature).homflyAZ()
        text = str(poly - type(poly)(1)) if False else str(poly)
        # Regina prints terms such as "-2 x^2 y^-4"; collect the coefficients of the monomials.
        terms = {}
        for sign, number, rest in re.findall(r"([+-]?)\s*(\d*)\s*((?:[xy](?:\^-?\d+)?\s*)*)", text):
            if not number and not rest.strip():
                continue
            value = int(number) if number else 1
            terms[rest.strip()] = terms.get(rest.strip(), 0) + (-value if sign == "-" else value)
        terms[""] = terms.get("", 0) - 1
        values = [v for v in terms.values() if v]
        g = 0
        for v in values:
            g = math.gcd(g, v)
        print(name, ": terms of P - 1:", len(values), "; not divisible by 5:", sum(1 for v in values if v % 5), "; largest common divisor:", g)
        print("   ", text[:150])
