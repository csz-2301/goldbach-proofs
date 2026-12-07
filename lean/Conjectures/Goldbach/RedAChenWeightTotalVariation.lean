import Mathlib

theorem Conjectures.Goldbach.RedAChenWeightTotalVariation :
    (by
  classical
  exact
    ∀ S C : Finset ℕ, C ⊆ S → ∀ W : ℕ → ℝ, (∀ p ∈ S, W p ≤ if p ∈ C then (1:ℝ) else 0) →
    ∑ p ∈ S, |W p| ≤ 2*(C.card:ℝ)-∑ p ∈ S, W p) := by
  intro S C hCS W hW
  have hsum : ∑ p ∈ S, (|W p| + W p) ≤ ∑ p ∈ S, (2 * (if p ∈ C then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    have hpW := hW p hp
    by_cases hpc : p ∈ C
    · simp only [hpc, ↓reduceIte] at hpW ⊢
      rcases le_total 0 (W p) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith
      · rw [abs_of_nonpos h0]; linarith
    · simp only [hpc, ↓reduceIte] at hpW ⊢
      rw [abs_of_nonpos hpW]; linarith
  have hrhs : ∑ p ∈ S, (2 * (if p ∈ C then (1 : ℝ) else 0)) = 2 * (C.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hCS]
    simp
  rw [Finset.sum_add_distrib, hrhs] at hsum
  linarith
