-- Run with `lake env lean scripts/SkeletonAxioms.lean`.
-- Theorems that depend on an unproved fact from Lenstra's paper list `sorryAx`.
-- Proved-from-skeleton results (kappaH_eq_sum, kappa_pow_self, rule_4_3) show which
-- unproved facts they rest on only indirectly; `lemma_2_5` must stay sorry-free.
import TransfiniteNim.Lenstra
open TransfiniteNim.Lenstra
#print axioms lemma_2_5
#print axioms alpha_ne_zero
#print axioms kappaH_eq_sum
#print axioms kappa_pow_self
#print axioms rule_4_3
#print axioms rule_4_4
#print axioms deg_kappa_odd
