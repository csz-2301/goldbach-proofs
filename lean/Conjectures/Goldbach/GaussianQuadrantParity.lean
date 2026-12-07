import Mathlib

theorem Conjectures.Goldbach.GaussianQuadrantParity : (by
    classical
    exact ∀ z : GaussianInt, Prime z → 0 < z.re → 0 < z.im →
      (Even (z.re + z.im) ↔ z = (⟨1, 1⟩ : GaussianInt))) := by
  classical
  intro z hz hre him
  constructor
  · intro heven
    obtain ⟨k, hk⟩ := heven
    have hdvd : (2 : ℤ) ∣ (z.im - z.re) := by
      refine ⟨k - z.re, by linear_combination hk⟩
    have hy2 : (2 : ℤ) * ((z.im - z.re) / 2) = z.im - z.re := Int.mul_ediv_cancel' hdvd
    have hk2 : (2 : ℤ) * k = z.re + z.im := by linarith
    let y : ℤ := (z.im - z.re) / 2
    let w : GaussianInt := ⟨k, y⟩
    have hkre : k - y = z.re := by
      have h2 : (2 : ℤ) * (k - y) = 2 * z.re := by
        have hy' : (2 : ℤ) * y = z.im - z.re := hy2
        linarith
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
    have himk : k + y = z.im := by
      have h2 : (2 : ℤ) * (k + y) = 2 * z.im := by
        have hy' : (2 : ℤ) * y = z.im - z.re := hy2
        linarith
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
    have hz_eq : z = (⟨1, 1⟩ : GaussianInt) * w := by
      apply Zsqrtd.ext_iff.mpr
      constructor
      · simp only [Zsqrtd.re_mul]
        linarith [hkre]
      · simp only [Zsqrtd.im_mul]
        linarith [himk]
    have hnonunit : ¬ IsUnit (⟨1, 1⟩ : GaussianInt) := by
      intro hu
      have h1 : (⟨1, 1⟩ : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
      have h2 : (⟨1, 1⟩ : GaussianInt).norm.natAbs = 2 := by
        rw [Zsqrtd.norm_def]
        norm_num
      omega
    have hunit : IsUnit w := by
      have hdvd1 : z ∣ (⟨1, 1⟩ : GaussianInt) * w := ⟨1, by rw [mul_one, ← hz_eq]⟩
      rcases hz.2.2 (⟨1, 1⟩ : GaussianInt) w hdvd1 with hd | hd
      · obtain ⟨c, hc⟩ := hd
        have h2 : z * (c * w) = z * 1 := by
          calc z * (c * w) = (z * c) * w := by ring
            _ = (⟨1, 1⟩ : GaussianInt) * w := by rw [← hc]
            _ = z := hz_eq.symm
            _ = z * 1 := by ring
        have h1 : c * w = 1 := mul_left_cancel₀ hz.1 h2
        exact IsUnit.of_mul_eq_one c (by rw [mul_comm] at h1; exact h1)
      · exfalso
        obtain ⟨c, hc⟩ := hd
        apply hnonunit
        have h3 : z = ((⟨1, 1⟩ : GaussianInt) * c) * z := by
          calc z = (⟨1, 1⟩ : GaussianInt) * w := hz_eq
            _ = (⟨1, 1⟩ : GaussianInt) * (z * c) := by rw [hc]
            _ = ((⟨1, 1⟩ : GaussianInt) * c) * z := by ring
        have h2 : z * ((⟨1, 1⟩ : GaussianInt) * c) = z * 1 := by
          rw [mul_one, mul_comm z ((⟨1, 1⟩ : GaussianInt) * c), ← h3]
        have h1 : (⟨1, 1⟩ : GaussianInt) * c = 1 := mul_left_cancel₀ hz.1 h2
        exact IsUnit.of_mul_eq_one c h1
    have hnorm1 : w.norm = 1 := by
      have hnorm : w.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hunit
      have hnonneg : 0 ≤ w.norm := Zsqrtd.norm_nonneg (by norm_num : (-1 : ℤ) ≤ 0) w
      rw [← Int.natAbs_of_nonneg hnonneg]
      rw [hnorm]
      norm_num
    have hsq : k * k + y * y = 1 := by
      rw [Zsqrtd.norm_def] at hnorm1
      simpa [w] using hnorm1
    have hk_bounds : -1 ≤ k ∧ k ≤ 1 := by
      have hy : 0 ≤ y * y := mul_self_nonneg y
      constructor <;> nlinarith
    have hy_bounds : -1 ≤ y ∧ y ≤ 1 := by
      have hk' : 0 ≤ k * k := mul_self_nonneg k
      constructor <;> nlinarith
    obtain ⟨hk1, hk2'⟩ := hk_bounds
    obtain ⟨hy1, hy2'⟩ := hy_bounds
    have hz_re : z.re = k - y := hkre.symm
    have hz_im : z.im = k + y := himk.symm
    apply Zsqrtd.ext_iff.mpr
    constructor
    · interval_cases k <;> interval_cases y <;>
        simp only [hz_re] at hre ⊢ <;> omega
    · interval_cases k <;> interval_cases y <;>
        simp only [hz_im] at him ⊢ <;> omega
  · intro hz1
    rw [hz1]
    norm_num

