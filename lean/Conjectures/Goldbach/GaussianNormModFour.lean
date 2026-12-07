import Mathlib

theorem Conjectures.Goldbach.GaussianNormModFour : (by
    classical
    exact ∀ z : GaussianInt, Prime z → z.re ≠ 0 → z.im ≠ 0 →
      (z.norm).natAbs = 2 ∨ (z.norm).natAbs % 4 = 1) := by
  intro z hz hre him
  have hnorm_def : ∀ w : GaussianInt, w.norm = w.re * w.re + w.im * w.im := by
    intro w
    simp [Zsqrtd.norm_def]
  have hunit_norm : ∀ w : GaussianInt, IsUnit w → w.norm = 1 := by
    intro w ⟨u, hu⟩
    have hmul : w * (u⁻¹ : GaussianIntˣ) = 1 := by
      rw [← hu]
      exact_mod_cast u.mul_inv
    have hn : (w * (u⁻¹ : GaussianIntˣ)).norm = 1 := by
      rw [hmul]
      simp
    rw [Zsqrtd.norm_mul] at hn
    have hw0 : 0 ≤ w.norm := by rw [hnorm_def]; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have hv0 : 0 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := by
      rw [hnorm_def]
      nlinarith [sq_nonneg ((u⁻¹ : GaussianIntˣ) : GaussianInt).re,
        sq_nonneg ((u⁻¹ : GaussianIntˣ) : GaussianInt).im]
    have hv1 : 1 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := by
      rcases eq_or_lt_of_le hv0 with h0 | hpos
      · rw [← h0, mul_zero] at hn
        omega
      · omega
    nlinarith
  have hnot_unit_11 : ¬ IsUnit (⟨1, 1⟩ : GaussianInt) := by
    intro hu
    have h := hunit_norm _ hu
    rw [hnorm_def] at h
    norm_num at h
  rcases Int.even_or_odd z.re with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd z.im with ⟨b, hb⟩ | ⟨b, hb⟩
  · exfalso
    let y : GaussianInt := (⟨1, -1⟩ : GaussianInt) * ⟨a, b⟩
    have hfac : z = (⟨1, 1⟩ : GaussianInt) * y := by
      apply Zsqrtd.ext
      · simp [y]; omega
      · simp [y]; omega
    rcases hz.irreducible.isUnit_or_isUnit hfac with h1 | h2
    · exact hnot_unit_11 h1
    · have hy := hunit_norm y h2
      have ha0 : a ≠ 0 := by omega
      have hy_norm : y.norm = 2 * (a * a + b * b) := by
        dsimp [y]
        rw [Zsqrtd.norm_mul, hnorm_def, hnorm_def]
        ring
      have hsq : 1 ≤ a * a + b * b := by
        have h1 : 1 ≤ a * a := by
          rcases lt_trichotomy a 0 with hlt | heq | hgt
          · nlinarith
          · exact absurd heq ha0
          · nlinarith
        nlinarith [sq_nonneg b]
      omega
  · right
    have hz0 : 0 ≤ z.norm := by rw [hnorm_def]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hn : z.norm = 4 * (a * a + b * b + b) + 1 := by
      rw [hnorm_def, ha, hb]
      ring
    omega
  · right
    have hz0 : 0 ≤ z.norm := by rw [hnorm_def]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hn : z.norm = 4 * (a * a + a + b * b) + 1 := by
      rw [hnorm_def, ha, hb]
      ring
    omega
  · left
    let y : GaussianInt := ⟨a + b + 1, b - a⟩
    have hfac : z = (⟨1, 1⟩ : GaussianInt) * y := by
      apply Zsqrtd.ext
      · simp [y]; omega
      · simp [y]; omega
    rcases hz.irreducible.isUnit_or_isUnit hfac with h1 | h2
    · exact absurd h1 hnot_unit_11
    · have hy := hunit_norm y h2
      have hzn : z.norm = 2 := by
        rw [hfac, Zsqrtd.norm_mul, hy, hnorm_def]
        norm_num
      omega
