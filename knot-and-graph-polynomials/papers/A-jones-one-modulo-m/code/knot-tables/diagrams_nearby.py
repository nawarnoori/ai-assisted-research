# nearby_adjacent.sh calls this. How to run the programs: see README.md of the paper folder.
"""Write many different drawings of one knot, as knot signatures.

    sage -python /work/diagrams_nearby.py NAME KNOT_SIGNATURE HEIGHT LIMIT > drawings.csv

Regina goes through every drawing that can be reached from the given one by Reidemeister
moves without ever using more than HEIGHT extra crossings. The script writes
    NAME_number,knot signature
for each drawing, and stops after LIMIT drawings.
"""
import sys

sys.path.insert(0, "/work/pylib")
import regina


def main():
    name, signature, height, limit = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    count = [0]

    def write(found_signature, link):
        count[0] += 1
        print(f"{name}_{count[0]},{found_signature}")
        return count[0] >= limit

    regina.Link.fromKnotSig(signature).rewrite(height, 1, write)
    print(f"{name}: {count[0]} drawings", file=sys.stderr)


if __name__ == "__main__":
    main()
