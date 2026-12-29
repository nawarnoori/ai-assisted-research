-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Each proof has the type of its statement; its axioms are printed.
-/
import OurWork.ResidueClasses.Statements
import OurWork.ResidueClasses.Two

example : type_of% @OurWork.coeff_red := @OurWork.coeff_red_proved
#print axioms OurWork.coeff_red_proved

example : type_of% @OurWork.card_jonesClasses := @OurWork.card_jonesClasses_proved
#print axioms OurWork.card_jonesClasses_proved

example : type_of% @OurWork.card_jonesClasses_three := @OurWork.card_jonesClasses_three_proved
#print axioms OurWork.card_jonesClasses_three_proved

example : type_of% @OurWork.card_jonesWindow_le := @OurWork.card_jonesWindow_le_proved
#print axioms OurWork.card_jonesWindow_le_proved

example : type_of% @OurWork.card_jonesWindow_three_le := @OurWork.card_jonesWindow_three_le_proved
#print axioms OurWork.card_jonesWindow_three_le_proved

example : type_of% @OurWork.card_jonesClasses_two_le := @OurWork.card_jonesClasses_two_le_proved
#print axioms OurWork.card_jonesClasses_two_le_proved

example : type_of% @OurWork.card_jonesWindow_two_le := @OurWork.card_jonesWindow_two_le_proved
#print axioms OurWork.card_jonesWindow_two_le_proved

example : type_of% @OurWork.card_jonesWindow_shift := @OurWork.card_jonesWindow_shift_proved
#print axioms OurWork.card_jonesWindow_shift_proved
