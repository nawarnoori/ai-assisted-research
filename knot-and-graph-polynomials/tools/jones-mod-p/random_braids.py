"""Write random braid words for the benchmarks: python3 random_braids.py STRANDS LENGTH COUNT > FILE

Every line is `NAME STRANDS LETTERS...`, the input of `jones --lines braid`. The seed is fixed, so the
same arguments always give the same words.
"""
import random
import sys

strands, length, count = map(int, sys.argv[1:])
random.seed(20261225)
for k in range(count):
    word = (random.choice((1, -1)) * random.randint(1, strands - 1) for _ in range(length))
    print(f"r{k}", strands, *word)
