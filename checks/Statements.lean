/- Copyright 2026 Nicolas Fernando Martini <nmartini.dev@gmail.com>
   SPDX-License-Identifier: Apache-2.0 -/
import E568

-- The quadratic hypothesis is taken verbatim from the pinned problem.
example :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∃ c₂ > (0 : ℝ), ∀ (n : ℕ),
        (SimpleGraph.graphRamsey G (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ c₂ * (n : ℝ) ^ 2) →
      ∃ K > (0 : ℕ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ v, 0 < H.degree v) → (SimpleGraph.graphRamsey G H)^332 ≤ K * H.edgeSet.ncard^497 :=
  @E568.erdos_568_partial

-- Only this conditional result has the upstream conclusion.
example :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      E568.TwoScaleCondition G → G.IsRamseySizeLinear :=
  @E568.linear_of_two_scale

#print axioms E568.finite_forcing
#print axioms E568.few_neighbors
#print axioms E568.two_scale
#print axioms E568.threshold_of_test
#print axioms E568.degeneracy
#print axioms E568.erdos_568_partial
#print axioms E568.linear_of_two_scale
