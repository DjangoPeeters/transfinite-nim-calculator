-- Run with `lake env lean scripts/SkeletonAxioms.lean`.
-- Theorems that depend on an unproved fact from Lenstra's paper list `sorryAx`.
-- Proved-from-skeleton results (kappaH_eq_sum, kappa_pow_self, rule_4_3) show which
-- unproved facts they rest on only indirectly; `lemma_2_5` must stay sorry-free.
import TransfiniteNim.Lenstra
import TransfiniteNim.ExcessSearch
open TransfiniteNim.Lenstra
#print axioms lemma_2_5
#print axioms kappaH_eq_oddSum_add
#print axioms alpha_eq_oddSum_add_finiteSummand
#print axioms kappaH_mul_eq
#print axioms kappaH_eq
#print axioms exists_excess
#print axioms lemma_3_4
#print axioms lt_kappa_iff
#print axioms isField_kappa_odd
#print axioms deg_ne_zero_iff_lt_closure
#print axioms alpha_ne_zero
#print axioms kappaH_eq_sum
#print axioms kappa_pow_self
#print axioms rule_4_3
#print axioms rule_4_4
#print axioms deg_kappa_odd
#print axioms dvd_two_pow_deg_alpha_sub_one
#print axioms kappa_lt_closure
#print axioms kappa_lt_kappa_of_lt
#print axioms isField_kappa
#print axioms deg_natCast
#print axioms deg_kappa_two_pow
#print axioms kappaH_prime_pow
#print axioms alpha_three
#print axioms kappaSet_two_mul_three_pow
#print axioms rule_4_4_zero
#print axioms rule_4_4_pos
#print axioms isPthPower_iff
#print axioms exists_non_pthPower
#print axioms kappa_two_pow_sq
#print axioms kappa_prime_pow_self
#print axioms kappa_pow_prime
#print axioms three_pow_dvd_two_pow_add_one
#print axioms exists_pow_eq_of_pow_eq
#print axioms alpha_fermat
#print axioms TransfiniteNim.cpp_excess_correct_of_3_4
