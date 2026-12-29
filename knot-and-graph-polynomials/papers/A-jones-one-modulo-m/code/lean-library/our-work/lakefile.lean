-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
import Lake

open Lake DSL

/-
Our own Lean files, kept outside the clone of the quantum-topology library. The library and
all its dependencies are required by path from the clone, so that nothing is downloaded and
the library's prebuilt files are used as they are.
-/
package ourwork where
  leanOptions := #[⟨`autoImplicit, false⟩]

require canon from "../quantum-topology/library"
require mathlib from "../quantum-topology/library/.lake/packages/mathlib"
require plausible from "../quantum-topology/library/.lake/packages/plausible"
require LeanSearchClient from "../quantum-topology/library/.lake/packages/LeanSearchClient"
require importGraph from "../quantum-topology/library/.lake/packages/importGraph"
require proofwidgets from "../quantum-topology/library/.lake/packages/proofwidgets"
require aesop from "../quantum-topology/library/.lake/packages/aesop"
require Qq from "../quantum-topology/library/.lake/packages/Qq"
require batteries from "../quantum-topology/library/.lake/packages/batteries"
require Cli from "../quantum-topology/library/.lake/packages/Cli"

/-- Statements, proofs and certificates. -/
lean_lib OurWork where
  globs := #[.submodules `OurWork]

/-- One file per result: compares the proof with the statement and prints its axioms. -/
@[default_target]
lean_lib OurCheck where
  globs := #[.submodules `OurCheck]

/-- Timing tests, not results. -/
lean_lib Bench where
  globs := #[.submodules `Bench]
