"""Explicit braid words in the cosets used in Remark 5.7: the further sample of Remark 5.6.

Each word is a product of 1 to 6 conjugates g x g^-1, where x is c = (s1 s2 s3 s4)^10, its inverse, or a
cube s_i^(+-3) (with probability 1/4), and g is a random word of length 0 to 10; then a tail is appended:
  kind 'N'  : no tail (closure has d = n - 1),
  kind 'N1' : one letter s_j^(+-1) (closure has d = n - 2),
  kind 'N2' : two letters (closure has d = n - 3 or more).
Output lines: name n letters...   (the input format of jones_near_minus_one.rs with type n).

Usage: python3 generate_subgroup_words.py n kind seed count
"""
import sys, random
n, kind, seed, count = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
c10 = [1, 2, 3, 4] * 10
for k in range(count):
    word = []
    for _ in range(rng.randint(1, 6)):
        g = [rng.choice([1, -1]) * rng.randint(1, n - 1) for _ in range(rng.randint(0, 10))]
        if rng.random() < 0.25:
            i = rng.randint(1, n - 1) * rng.choice([1, -1])
            x = [i, i, i]
        else:
            x = c10 if rng.random() < 0.5 else [-a for a in reversed(c10)]
        word += g + x + [-a for a in reversed(g)]
    tail = []
    if kind == 'N1':
        tail = [rng.choice([1, -1]) * rng.randint(1, n - 1)]
    elif kind == 'N2':
        tail = [rng.choice([1, -1]) * rng.randint(1, n - 1) for _ in range(2)]
    print(f"w_{n}_{kind}_{seed}_{k} {n} " + " ".join(str(a) for a in word + tail))
