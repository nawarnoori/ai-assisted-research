# Lean files of this paper

`our-work` holds our Lean files. They belong to the section "Machine-checked proofs" of the paper, which says what is proved and what is not. They are built on the library "Quantum topology in Lean", which is not copied here.

## How to run this on another computer

You need Docker, a network connection for the first two steps, and at least 30 GB of free disk space. The build itself runs without network.

**1. Make the Docker image.** The proofs were built with Lean 4.33.1 (`leanprover/lean4:v4.33.1`). The `Dockerfile` in this folder has the same instructions as the one that made our image. Run in this folder:

```
docker build -t knot-lean:4.33.1 .
```

The image takes about 4 GB. On Linux, read the comment in the `Dockerfile` on the user number first.

**2. Get the library.** We used https://github.com/formal-math-library/quantum-topology at commit `4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf`. It uses Mathlib (https://github.com/leanprover-community/mathlib4) at commit `0df444a360eaa60ab8c11dca51a86af692955474`; this and the commits of the other packages are fixed in its file `library/lake-manifest.json`. Run in a folder of your choice outside this one:

```
git clone https://github.com/formal-math-library/quantum-topology.git
cd quantum-topology
git checkout 4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf
docker run --rm -v "$PWD":/work -w /work/library knot-lean:4.33.1 lake exe cache get
```

The last line downloads the compiled files of Mathlib. We prepared our copy in the same way, but we have not run these exact lines on a second computer.

**3. Run the build.** Run in this folder, with the complete path of the clone from step 2:

```
LEAN_LIBRARY=/path/to/quantum-topology bash build.sh OurCheck.Divisibility OurCheck.SinglePower OurCheck.Consequences OurCheck.ResidueClasses
```

The first build also compiles the files of the library that our files use. For us this took about 48 minutes, with at most 6 processor cores and 16 GB of memory, so set `LEAN_MEMORY_GB=16` for the first build. The compiled files stay in the clone and are used again. The table gives our times when the library was already compiled.

| Targets | Content | Time | Memory |
|---|---|---|---|
| `OurCheck.Divisibility`, `OurCheck.SinglePower`, `OurCheck.Consequences`, `OurCheck.ResidueClasses` | the general statements and the counting | 87 seconds for all four | the default limit of 12 GB was enough |
| `OurCheck.Certificates` | two knots with 12 crossings | about 4 minutes | up to 14 GB |
| `OurCheck.Certificate17` | the 17-crossing diagram, modulo 5 | 20 to 25 minutes | up to 14.5 GB with 4 threads |
| `OurCheck.Certificate18` | the 18-crossing diagram, modulo 3 | 27 minutes with 6 threads | up to 21 GB |
| `OurCheck.CertificatesModuli` | one knot for each of the moduli 2, 3, 4 and 5 | 12 minutes, and 5 more for the knot with 15 crossings, after the certificates above | up to 10.4 GB |
| `OurCheck.PrimePowers`, `OurCheck.SinglePowerPrimePowers` | powers of 2, 3 and 5; the exponents k for powers of 2 and 3 | about one minute each, after the certificates above | we allowed 16 GB |

For the certificates set a larger limit, for example `LEAN_MEMORY_GB=28`. The other settings are explained at the top of `build.sh`.

**4. Read the result.** The build succeeded if its last line is `Build completed successfully`. For every statement a line `... depends on axioms: [propext, Classical.choice, Quot.sound]` is printed; these three are the standard axioms of Lean, and some statements need fewer.

**The word `sorry` does appear in the output, and this is intended.** It marks a proof that was left out in Lean. Each result is written twice: a file `Statements*.lean` contains only the statement, with `sorry` in place of the proof, and a file of proofs contains the same statement with its proof, under the same name with the ending `_proved`. The files in `OurCheck` check that both statements are the same and print the axioms of the proved one. A proof that was left out would appear there as the axiom `sorryAx`, so no line with `depends on axioms` may contain it.

## What was run in this folder

On 29 December 2026 the four targets in the first line of the table were built in this folder with `build.sh`; the library was already compiled. The log is `logs/rebuild-2026-12-29.log`: 23 statements, and no axiom except the three. **The other targets were not built again in this folder.** They were built on 24 December 2026 in the original project. The Lean files here differ from the original ones only by a comment in the first line.
