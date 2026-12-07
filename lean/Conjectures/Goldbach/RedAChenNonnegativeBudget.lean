import Mathlib

-- Multiply both budget hypotheses by the positive variables, then derive a
-- contradiction from the negated combined level.

theorem Conjectures.Goldbach.RedAChenNonnegativeBudget : (by
  classical
  exact
    ∀ θ θsw M : ℝ, 0 < θ → 0 < θsw → 2/θ ≤ M → (2/θsw)*(M/2-1) < M/2 → 2*θ+θsw > 2) := by
  intro θ θsw M hθ hθsw h1 h2
  have hMpos : 0 < M := by
    have hdiv : (0 : ℝ) < 2 / θ := div_pos (by norm_num) hθ
    exact lt_of_lt_of_le hdiv h1
  have hθM : (2 : ℝ) ≤ θ * M := by
    have h := h1
    rw [div_le_iff₀ hθ] at h
    nlinarith [mul_comm M θ]
  have h2' : (2 * (M / 2 - 1)) / θsw < M / 2 := by
    calc
      (2 * (M / 2 - 1)) / θsw = (2 / θsw) * (M / 2 - 1) := by ring
      _ < M / 2 := h2
  rw [div_lt_iff₀ hθsw] at h2'
  have hθswM : 2 * M - 4 < θsw * M := by
    nlinarith
  by_contra hnot
  have hle : 2 * θ + θsw ≤ 2 := le_of_not_gt hnot
  have hmul : (2 * θ + θsw) * M ≤ 2 * M :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hMpos)
  nlinarith
