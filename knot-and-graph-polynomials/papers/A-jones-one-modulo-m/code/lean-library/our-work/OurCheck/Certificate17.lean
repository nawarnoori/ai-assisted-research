-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The 17-crossing knot for 5: each proof has the type of its statement; its axioms are printed.
-/
import OurWork.Certificates.Statements17
import OurWork.Certificates.Proofs17

example : type_of% @OurWork.knot17nh1956596_mod_five := @OurWork.knot17nh1956596_mod_five_proved
#print axioms OurWork.knot17nh1956596_mod_five_proved

example : type_of% @OurWork.exists_jones_one_mod_five := @OurWork.exists_jones_one_mod_five_proved
#print axioms OurWork.exists_jones_one_mod_five_proved
