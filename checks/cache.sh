#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Fetch the transitive Mathlib imports of E568, Ramsey and EdgeColouring.
lake exe cache get \
  Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Algebra.Order.BigOperators.Ring.Finset \
  Mathlib.Basic.Real.Basic \
  Mathlib.Combinatorics.SimpleGraph.Acyclic \
  Mathlib.Combinatorics.SimpleGraph.Basic \
  Mathlib.Combinatorics.SimpleGraph.Clique \
  Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling \
  Mathlib.Combinatorics.SimpleGraph.Copy \
  Mathlib.Combinatorics.SimpleGraph.DegreeSum \
  Mathlib.Data.Fintype.CardEmbedding \
  Mathlib.Data.Set.Card \
  Mathlib.Order.Lattice.Nat \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring
