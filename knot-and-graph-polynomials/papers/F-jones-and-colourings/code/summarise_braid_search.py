"""Summary of the complete search over closed 5-strand braids that are 3-move equivalent to a trivial link (Remark 6.4).

The search was made by the program braid-search (../../../tools/jones-mod-p, and its faster copy braid_search/ for 20 and 24 letters), once for each even number of letters from 6 to 24, for example
  braid-search --strands 5 --length 22 --class trivial --property span:10:3 --parts 600 --threads 10 --out FILE
A line "#block B done words W visited K" of its output says that part B has W words, of which K close to knots. The other lines give a
polynomial modulo 3 of width at most 10, "count,lowest power|coefficients,word". The files have several megabytes and are not included.

This program adds up the parts and lists the different polynomials, up to multiplication by t^18 and mirror image.
Usage: python3 summarise_braid_search.py FILE... > ../outputs/braid_search_reducible_class.txt
"""
import re
import sys


def standard(low, digits):
    """The smaller of the polynomial and its mirror image, with the lowest power modulo 18."""
    return min((low % 18, digits), (-(low + len(digits) - 1) % 18, digits[::-1]))


if __name__ == "__main__":
    print("# Complete search over closed braids with 5 strands that act trivially on 3-colourings and have exponent sum divisible by 3 (Remark 6.4).")
    print("# Made by code/summarise_braid_search.py from the output of braid-search (tools/jones-mod-p). For 20 and 24 letters a faster copy of the")
    print("# program was used (code/braid_search); its output was equal for all words with 18 letters, for one part with 22 letters and for one part with 24 letters.")
    print("# The words are those that the program visits: one or more for each class under rotation, mirror image, reversal and turning over.")
    found, last = {}, None
    for path in sys.argv[1:]:
        done, parts, length = {}, None, None
        for line in open(path):
            if line.startswith("#task"):
                length, parts = (int(re.search(r"%s (\d+)" % w, line).group(1)) for w in ("length", "parts"))
            elif line.startswith("#block"):
                block, words, knots = map(int, re.findall(r"\d+", line))
                assert done.setdefault(block, (words, knots)) == (words, knots)
            else:
                front, digits, word = re.match(r"(.*)\|([\d ]+),(.*)", line).groups()
                p = standard(int(front.split(",")[1]), digits.replace(" ", ""))
                found.setdefault(p, (length, word.strip(), set()))[2].add(length)
        assert sorted(done) == list(range(parts))
        print("letters %d: parts done %d of %d, words %d, knots %d" % (length, len(done), parts, sum(w for w, k in done.values()), sum(k for w, k in done.values())))
        last = (length, done)
    print("different polynomials of width at most 10: %d" % len(found))
    for (low, digits), (length, word, lengths) in sorted(found.items(), key=lambda x: (len(x[0][1]), x[0])):
        print("polynomial: lowest power %d modulo 18, coefficients %s; letters %s; word %s" % (low, digits, " ".join(map(str, sorted(lengths))), word))
    print("parts of the search with %d letters: part, words, knots" % last[0])
    for block, (words, knots) in sorted(last[1].items()):
        print(block, words, knots)
