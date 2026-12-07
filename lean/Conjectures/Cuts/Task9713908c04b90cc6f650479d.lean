import Mathlib
import Conjectures.Cuts.Task85ed6f8b6e2169f99c82f19b
import Conjectures.Cuts.Taskda667fd712ba58ef7afb08f7

theorem Conjectures.Cuts.Task9713908c04b90cc6f650479d :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6
  by_cases h : x3 ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact Conjectures.Cuts.Task85ed6f8b6e2169f99c82f19b x1 x2 x3 h1 h2 h3 h4 h5 h6 h
  · exact Conjectures.Cuts.Taskda667fd712ba58ef7afb08f7 x1 x2 x3 h1 h2 h3 h4 h5 (by omega)
