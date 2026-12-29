-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Each proof has the type of its statement; its axioms are printed.
-/
import OurWork.Certificates.Statements
import OurWork.Certificates.Proofs

example : type_of% @OurWork.knot12n237_mod_two := @OurWork.knot12n237_mod_two_proved
#print axioms OurWork.knot12n237_mod_two_proved

example : type_of% @OurWork.six_mul_attained_two := @OurWork.six_mul_attained_two_proved
#print axioms OurWork.six_mul_attained_two_proved

example : type_of% @OurWork.card_jonesWindow_two_add_twelve := @OurWork.card_jonesWindow_two_add_twelve_proved
#print axioms OurWork.card_jonesWindow_two_add_twelve_proved

example : type_of% @OurWork.knot12nh509_mod_three := @OurWork.knot12nh509_mod_three_proved
#print axioms OurWork.knot12nh509_mod_three_proved
