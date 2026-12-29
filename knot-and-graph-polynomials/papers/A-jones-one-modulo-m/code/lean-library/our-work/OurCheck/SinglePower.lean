-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Each proof has the type of its statement; its axioms are printed.
-/
import OurWork.SinglePower.Statements
import OurWork.SinglePower.Proofs
import OurWork.SinglePower.SixthRootStatements
import OurWork.SinglePower.SixthRootProofs

example : type_of% @OurWork.six_mul_dvd_of_jones_single_power :=
  @OurWork.six_mul_dvd_of_jones_single_power_proved
#print axioms OurWork.six_mul_dvd_of_jones_single_power_proved

example : type_of% @OurWork.eval_I_of_jones_single_power :=
  @OurWork.eval_I_of_jones_single_power_proved
#print axioms OurWork.eval_I_of_jones_single_power_proved

example : type_of% @OurWork.eq_zero_of_jones_eq_power :=
  @OurWork.eq_zero_of_jones_eq_power_proved
#print axioms OurWork.eq_zero_of_jones_eq_power_proved

example : type_of% @OurWork.jones_sixthRoot_of_modEq := @OurWork.jones_sixthRoot_of_modEq_proved
#print axioms OurWork.jones_sixthRoot_of_modEq_proved
