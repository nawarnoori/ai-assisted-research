-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Each proof has the type of its statement; its axioms are printed.
-/
import OurWork.SinglePowerPrimePowers.Statements
import OurWork.SinglePowerPrimePowers.Proofs

example : type_of% @OurWork.exists_jones_T_mod_mul := @OurWork.exists_jones_T_mod_mul_proved
#print axioms OurWork.exists_jones_T_mod_mul_proved

example : type_of% @OurWork.exists_jones_T_two_pow := @OurWork.exists_jones_T_two_pow_proved
#print axioms OurWork.exists_jones_T_two_pow_proved

example : type_of% @OurWork.exists_jones_T_three_pow := @OurWork.exists_jones_T_three_pow_proved
#print axioms OurWork.exists_jones_T_three_pow_proved

example : type_of% @OurWork.six_mul_attained_two_pow := @OurWork.six_mul_attained_two_pow_proved
#print axioms OurWork.six_mul_attained_two_pow_proved

example : type_of% @OurWork.six_mul_attained_three_pow := @OurWork.six_mul_attained_three_pow_proved
#print axioms OurWork.six_mul_attained_three_pow_proved

example : type_of% @OurWork.exists_jones_T_mod_iff := @OurWork.exists_jones_T_mod_iff_proved
#print axioms OurWork.exists_jones_T_mod_iff_proved
