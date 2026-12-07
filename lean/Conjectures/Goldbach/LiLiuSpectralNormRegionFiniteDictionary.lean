import Mathlib
import Conjectures.Goldbach.LiLiuSpectralZeroFreeFactor

theorem Conjectures.Goldbach.LiLiuSpectralNormRegionFiniteDictionary : (by
    classical
    exact ∀ (k : ℕ) (μ : Fin k → ℝ) (δ η : ℝ), 0 < δ → 0 < η → η < 1 / 2 →
      ((∀ q : Quaternion ℝ, 1 - η < q.re →
          ((List.finRange k).map (fun j =>
            (1 : Quaternion ℝ) - ((4 * (μ j) ^ 2 / δ ^ 2 : ℝ) : Quaternion ℝ) *
              (q * ((1 : Quaternion ℝ) - q)))).prod ≠ 0) ↔
        (∀ j : Fin k, 4 * (μ j) ^ 2 * η * (1 - η) ≤ δ ^ 2)) ∧
      ((∀ j : Fin k, |μ j| ≤ δ / (2 * Real.sqrt (η * (1 - η)))) ↔
        (∀ j : Fin k, 4 * (μ j) ^ 2 * η * (1 - η) ≤ δ ^ 2))) := by
  intro k μ δ η hδ hη hη2
  have hs : 0 < η * (1 - η) := mul_pos hη (by linarith)
  have hsqrt : 0 < Real.sqrt (η * (1 - η)) := Real.sqrt_pos.mpr hs
  let F : Fin k → Quaternion ℝ → Quaternion ℝ := fun j q =>
    (1 : Quaternion ℝ) - ((4 * (μ j) ^ 2 / δ ^ 2 : ℝ) : Quaternion ℝ) *
      (q * ((1 : Quaternion ℝ) - q))
  have hsingle : ∀ j : Fin k,
      ((∀ q : Quaternion ℝ, 1 - η < q.re → F j q ≠ 0) ↔
        4 * (μ j) ^ 2 * η * (1 - η) ≤ δ ^ 2) := by
    intro j
    by_cases hμ : μ j = 0
    · simp [F, hμ, hδ.le]
    · exact Conjectures.Goldbach.LiLiuSpectralZeroFreeFactor δ (μ j) η hδ hμ hη hη2
  constructor
  · constructor
    · intro h j
      have hj : ∀ q : Quaternion ℝ, 1 - η < q.re → F j q ≠ 0 := by
        intro q hq hfj
        have hp : ((List.finRange k).map (fun i => F i q)).prod ≠ 0 := h q hq
        apply hp
        rw [List.prod_eq_zero_iff]
        exact List.mem_map.mpr ⟨j, List.mem_finRange j, by simpa [F] using hfj⟩
      exact (hsingle j).mp hj
    · intro h q hq
      apply List.prod_ne_zero
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨j, _hjmem, hfj⟩ := hmem
      exact (hsingle j).mpr (h j) q hq (by simpa [F] using hfj)
  · constructor
    · intro h j
      have hle : |μ j| ≤ δ / (2 * Real.sqrt (η * (1 - η))) := h j
      have h2 : 0 < 2 * Real.sqrt (η * (1 - η)) := by positivity
      have hmul : |μ j| * (2 * Real.sqrt (η * (1 - η))) ≤ δ := by
        calc
          |μ j| * (2 * Real.sqrt (η * (1 - η)))
              ≤ (δ / (2 * Real.sqrt (η * (1 - η)))) *
                  (2 * Real.sqrt (η * (1 - η))) :=
                mul_le_mul_of_nonneg_right hle h2.le
          _ = δ := by field_simp
      have hsq : (|μ j| * (2 * Real.sqrt (η * (1 - η)))) ^ 2 ≤ δ ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg hδ.le]
        exact hmul
      have hsqeq : (|μ j| * (2 * Real.sqrt (η * (1 - η)))) ^ 2 =
          4 * (μ j) ^ 2 * (η * (1 - η)) := by
        rw [mul_pow, sq_abs]
        rw [show (2 * Real.sqrt (η * (1 - η))) ^ 2 = 4 * (η * (1 - η)) by
          rw [mul_pow, Real.sq_sqrt hs.le]
          norm_num]
        ring
      nlinarith [hsq, hsqeq]
    · intro h j
      have hle : 4 * (μ j) ^ 2 * (η * (1 - η)) ≤ δ ^ 2 := by
        nlinarith [h j]
      have hsqeq : (|μ j| * (2 * Real.sqrt (η * (1 - η)))) ^ 2 =
          4 * (μ j) ^ 2 * (η * (1 - η)) := by
        rw [mul_pow, sq_abs]
        rw [show (2 * Real.sqrt (η * (1 - η))) ^ 2 = 4 * (η * (1 - η)) by
          rw [mul_pow, Real.sq_sqrt hs.le]
          norm_num]
        ring
      have hsq : (|μ j| * (2 * Real.sqrt (η * (1 - η)))) ^ 2 ≤ δ ^ 2 := by
        nlinarith [hle, hsqeq]
      have hmul : |μ j| * (2 * Real.sqrt (η * (1 - η))) ≤ δ := by
        have := (sq_le_sq.mp hsq)
        rwa [abs_of_nonneg (by positivity), abs_of_nonneg hδ.le] at this
      exact (le_div_iff₀ (by positivity)).mpr hmul
