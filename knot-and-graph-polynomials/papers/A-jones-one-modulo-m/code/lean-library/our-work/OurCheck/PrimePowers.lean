-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Each proof has the type of its statement; its axioms are printed.
-/
import OurWork.PrimePowers.Statements
import OurWork.PrimePowers.Proofs

example : type_of% @OurWork.jonesPolynomial_pow_eq_one := @OurWork.jonesPolynomial_pow_eq_one_proved
#print axioms OurWork.jonesPolynomial_pow_eq_one_proved

example : type_of% @OurWork.exists_jones_one_mod_mul := @OurWork.exists_jones_one_mod_mul_proved
#print axioms OurWork.exists_jones_one_mod_mul_proved

example : type_of% @OurWork.exists_jones_one_mod_pow := @OurWork.exists_jones_one_mod_pow_proved
#print axioms OurWork.exists_jones_one_mod_pow_proved

example : type_of% @OurWork.exists_jones_one_mod_prime_pow := @OurWork.exists_jones_one_mod_prime_pow_proved
#print axioms OurWork.exists_jones_one_mod_prime_pow_proved
