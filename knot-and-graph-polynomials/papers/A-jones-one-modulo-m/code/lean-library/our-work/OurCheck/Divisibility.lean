-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Each proof has the type of its statement; its axioms are printed.
-/
import OurWork.Divisibility.Statements
import OurWork.Divisibility.Proofs

example : type_of% @OurWork.jones_sub_one_factor_of_knot :=
  @OurWork.jones_sub_one_factor_of_knot_proved
#print axioms OurWork.jones_sub_one_factor_of_knot_proved

example : type_of% @OurWork.jones_sub_one_factor_of_modEq :=
  @OurWork.jones_sub_one_factor_of_modEq_proved
#print axioms OurWork.jones_sub_one_factor_of_modEq_proved
