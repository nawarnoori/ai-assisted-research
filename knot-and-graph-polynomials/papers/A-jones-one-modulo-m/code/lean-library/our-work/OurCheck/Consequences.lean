-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Each proof has the type of its statement; its axioms are printed.
-/
import OurWork.Consequences.Statements
import OurWork.Consequences.Proofs

example : type_of% @OurWork.jones_connectedSum_mirror := @OurWork.jones_connectedSum_mirror_proved
#print axioms OurWork.jones_connectedSum_mirror_proved

example : type_of% @OurWork.jones_iteratedConnectedSum := @OurWork.jones_iteratedConnectedSum_proved
#print axioms OurWork.jones_iteratedConnectedSum_proved

example : type_of% @OurWork.natAbs_le_of_coeff_jones_ne_zero := @OurWork.natAbs_le_of_coeff_jones_ne_zero_proved
#print axioms OurWork.natAbs_le_of_coeff_jones_ne_zero_proved

example : type_of% @OurWork.four_mul_le_numCrossings := @OurWork.four_mul_le_numCrossings_proved
#print axioms OurWork.four_mul_le_numCrossings_proved

example : type_of% @OurWork.four_mul_le_crossingNumber := @OurWork.four_mul_le_crossingNumber_proved
#print axioms OurWork.four_mul_le_crossingNumber_proved

example : type_of% @OurWork.determinant_of_jones_single_power := @OurWork.determinant_of_jones_single_power_proved
#print axioms OurWork.determinant_of_jones_single_power_proved

example : type_of% @OurWork.not_three_dvd_determinant := @OurWork.not_three_dvd_determinant_proved
#print axioms OurWork.not_three_dvd_determinant_proved

example : type_of% @OurWork.isLeast_three_pow := @OurWork.isLeast_three_pow_proved
#print axioms OurWork.isLeast_three_pow_proved

example : type_of% @OurWork.dimH1Mod3_eq_zero_or_le := @OurWork.dimH1Mod3_eq_zero_or_le_proved
#print axioms OurWork.dimH1Mod3_eq_zero_or_le_proved
