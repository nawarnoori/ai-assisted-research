-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Knots with V = 1 modulo 2, 3, 4, 5: each proof has the type of its statement; its axioms are
printed.
-/
import OurWork.Certificates.StatementsModuli
import OurWork.Certificates.ProofsModuli

example : type_of% @OurWork.knot12nh229_mod_two := @OurWork.knot12nh229_mod_two_proved
#print axioms OurWork.knot12nh229_mod_two_proved

example : type_of% @OurWork.knot15nh015386_mod_four := @OurWork.knot15nh015386_mod_four_proved
#print axioms OurWork.knot15nh015386_mod_four_proved

example : type_of% @OurWork.knot16nh0186985_mod_four := @OurWork.knot16nh0186985_mod_four_proved
#print axioms OurWork.knot16nh0186985_mod_four_proved

example : type_of% @OurWork.exists_jones_one_mod_two := @OurWork.exists_jones_one_mod_two_proved
#print axioms OurWork.exists_jones_one_mod_two_proved

example : type_of% @OurWork.exists_jones_one_mod_three := @OurWork.exists_jones_one_mod_three_proved
#print axioms OurWork.exists_jones_one_mod_three_proved

example : type_of% @OurWork.exists_jones_one_mod_four := @OurWork.exists_jones_one_mod_four_proved
#print axioms OurWork.exists_jones_one_mod_four_proved

example : type_of% @OurWork.exists_jones_one_mod := @OurWork.exists_jones_one_mod_proved
#print axioms OurWork.exists_jones_one_mod_proved
