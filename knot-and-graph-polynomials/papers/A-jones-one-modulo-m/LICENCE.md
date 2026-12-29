# Licence

## Text, figures and data: CC BY 4.0

The text and the figures of the paper, of its supplement if it has one, and of the guides in this folder, and the data files that this project computed (the saved outputs of the programs included), are released under the Creative Commons Attribution 4.0 International licence (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/.

## Programs: MIT licence

The programs in this folder, the scripts and the Lean files included, are released under the MIT licence:

    MIT License

    Copyright (c) 2026 Nawar Noori

    Permission is hereby granted, free of charge, to any person obtaining a copy
    of this software and associated documentation files (the "Software"), to deal
    in the Software without restriction, including without limitation the rights
    to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
    copies of the Software, and to permit persons to whom the Software is
    furnished to do so, subject to the following conditions:

    The above copyright notice and this permission notice shall be included in all
    copies or substantial portions of the Software.

    THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
    AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
    LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
    OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
    SOFTWARE.

## Not covered by this licence

The extracts of tables made by other people that this project used are not in this folder. They come from B. Burton's census of the prime knots with at most 19 crossings, https://people.smp.uq.edu.au/BenjaminBurton/knots/, and from R. Maguire's Jones Polynomial Database, https://knots.dartmouth.edu/jones_polynomial/. We found no written terms for either. `README.md` says in its section "Public tables that are not included" where to get them.

Many files in `outputs/` and `code/`, and the paper itself, still use single names or codes of the census to say which knot is meant. The names and codes were given by B. Burton; the polynomials and the other numbers next to them were computed by this project.

### A braid by Gibson, Williamson and Yacobi

- `outputs/data/mod5_gwy1_commutator.json`

The braid in this file is built from the first braid in the file `MagmaCheck.m` of https://github.com/geordw/braids-project. That project is released under the MIT licence, with this notice:

    MIT License

    Copyright (c) 2025 Joel Gibson, Oded Yacobi, Geordie Williamson

    Permission is hereby granted, free of charge, to any person obtaining a copy
    of this software and associated documentation files (the "Software"), to deal
    in the Software without restriction, including without limitation the rights
    to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
    copies of the Software, and to permit persons to whom the Software is
    furnished to do so, subject to the following conditions:

    The above copyright notice and this permission notice shall be included in all
    copies or substantial portions of the Software.

    THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
    AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
    LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
    OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
    SOFTWARE.

### A diagram from KnotInfo

- `code/lean-library/our-work/OurWork/Certificates/Knot12n237.lean`

The list of crossings of the knot 12n_237 in this file comes from the table KnotInfo, https://knotinfo.org. The data of KnotInfo are published in the repository https://github.com/knotinfo-org/assets under the MIT licence, with the notice "Copyright (c) 2025 knotinfo-org". The conditions and the disclaimer of that licence are word for word those of the MIT licence printed above for the braid. The rest of the file is ours. The files in the same folder for knots whose names contain `nh` use diagrams that were made from Burton's census (see above).

### Not in this folder

The census and the Dartmouth tables with all extracts of them, the file `MagmaCheck.m`, Regina, SageMath and the Lean libraries are not included. `LARGE-FILES.md` and `README.md` say where they come from.
