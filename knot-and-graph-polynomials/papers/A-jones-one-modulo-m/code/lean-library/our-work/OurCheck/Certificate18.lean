-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The 18-crossing knot for 3: each proof has the type of its statement; its axioms are printed.
-/
import OurWork.Certificates.Statements18
import OurWork.Certificates.Proofs18

example : type_of% @OurWork.knot18nh00594480_mod_three := @OurWork.knot18nh00594480_mod_three_proved
#print axioms OurWork.knot18nh00594480_mod_three_proved

example : type_of% @OurWork.knot18nh00594480_mod_three_space := @OurWork.knot18nh00594480_mod_three_space_proved
#print axioms OurWork.knot18nh00594480_mod_three_space_proved

example : type_of% @OurWork.six_mul_attained_three := @OurWork.six_mul_attained_three_proved
#print axioms OurWork.six_mul_attained_three_proved

example : type_of% @OurWork.knot18nh00594480_mirror_sum := @OurWork.knot18nh00594480_mirror_sum_proved
#print axioms OurWork.knot18nh00594480_mirror_sum_proved
