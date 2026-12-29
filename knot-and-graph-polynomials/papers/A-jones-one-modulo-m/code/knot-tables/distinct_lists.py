# Paper A uses this for the searches that replace several crossings (test (c)). How to run it: see README.md of the paper folder.
"""List the distinct Jones polynomials among the lines written by the twist searches.

    python3 -I distinct_lists.py MINIMUM_G NEW_FILE [...] -- OLD_FILE [...]

Every file holds lines "name,knot_sig,rows,crossings,kind,g,lowest power|coefficients".
A knot and its mirror image have coefficient lists that are each other's reverse, so the
two are counted once. For every distinct list with g of at least MINIMUM_G in the new
files the script prints the line with the fewest crossings and says whether the same list
occurs in one of the old files. It tells knots apart only by their Jones polynomials.
"""
import csv
import sys


def key(text):
    coefficients = tuple(int(x) for x in text.split("|")[1].split())
    return min(coefficients, coefficients[::-1])


def lists(paths, minimum):
    found = {}
    for path in paths:
        for row in csv.reader(open(path)):
            if len(row) >= 7 and row[4] == "one" and int(row[5]) >= minimum:
                k = (int(row[5]), key(row[6]))
                if k not in found or int(row[3]) < int(found[k][0][3]):
                    found[k] = (row, path)
    return found


def main():
    minimum = int(sys.argv[1])
    split = sys.argv.index("--")
    new, old = lists(sys.argv[2:split], minimum), lists(sys.argv[split + 1:], minimum)
    print(f"{len(old)} distinct lists in the old files, {len(new)} in the new files")
    for k, (row, path) in sorted(new.items(), key=lambda item: int(item[1][0][3])):
        status = f"also in {old[k][1]}" if k in old else "NEW"
        print(f"g={row[5]} {row[0]} at {row[2]}: {row[3]} crossings drawn, {row[6]}; from {path}; {status}")


if __name__ == "__main__":
    main()
