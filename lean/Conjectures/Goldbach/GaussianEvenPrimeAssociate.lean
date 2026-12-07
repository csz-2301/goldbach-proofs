import Mathlib

theorem Conjectures.Goldbach.GaussianEvenPrimeAssociate : (by
    classical
    exact ∀ z : GaussianInt, Prime z → Even (z.norm).natAbs →
      z.re.natAbs = 1 ∧ z.im.natAbs = 1) := by
  intro z hz heven
  have hzn_eq : z.norm = z.re * z.re + z.im * z.im := by
    simp [Zsqrtd.norm_def]
  have hzn_nn : 0 ≤ z.norm := by nlinarith
  have heven_int : Even z.norm := by
    rcases heven with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hzn_nn
    omega
  have hsum_even : Even (z.re + z.im) := by
    rcases heven_int with ⟨k, hk⟩
    have hsq : (z.re + z.im) * (z.re + z.im) = 2 * (k + z.re * z.im) := by linarith
    rcases Int.even_or_odd (z.re + z.im) with he | ⟨m, hm⟩
    · exact he
    · exfalso
      rw [hm] at hsq
      have hlin : 2 * (2 * m * m + 2 * m) + 1 = 2 * (k + z.re * z.im) := by linarith
      omega
  have hdvd : (⟨1, 1⟩ : GaussianInt) ∣ z := by
    rcases hsum_even with ⟨k, hk⟩
    refine ⟨⟨k, z.im - k⟩, ?_⟩
    apply Zsqrtd.ext
    · simp; omega
    · simp
  rcases hdvd with ⟨w, hw⟩
  have h11_not_unit : ¬ IsUnit (⟨1, 1⟩ : GaussianInt) := by
    rintro ⟨u, hu⟩
    have hm : (⟨1, 1⟩ : GaussianInt) * u.inv = 1 := by
      rw [← hu]; exact u.val_inv
    have h1 : (⟨1, 1⟩ : GaussianInt).norm * u.inv.norm = 1 := by
      have := congrArg Zsqrtd.norm hm
      rw [Zsqrtd.norm_mul] at this
      simpa [Zsqrtd.norm_def] using this
    have h2 : (⟨1, 1⟩ : GaussianInt).norm = 2 := by simp [Zsqrtd.norm_def]
    rw [h2] at h1
    omega
  have hw_unit : IsUnit w := by
    rcases hz.irreducible.isUnit_or_isUnit hw with h | h
    · exact absurd h h11_not_unit
    · exact h
  have hwn1 : w.norm = 1 := by
    rcases hw_unit with ⟨u, hu⟩
    have hm : w * u.inv = 1 := by
      rw [← hu]; exact u.val_inv
    have h1 : w.norm * u.inv.norm = 1 := by
      have := congrArg Zsqrtd.norm hm
      rw [Zsqrtd.norm_mul] at this
      simpa [Zsqrtd.norm_def] using this
    have hwn_nn : 0 ≤ w.norm := by simp [Zsqrtd.norm_def]; nlinarith
    have hun_nn : 0 ≤ u.inv.norm := by simp [Zsqrtd.norm_def]; nlinarith
    have hwn_pos : 1 ≤ w.norm := by
      by_contra h
      have h0 : w.norm = 0 := by omega
      rw [h0] at h1; omega
    have hun_pos : 1 ≤ u.inv.norm := by
      by_contra h
      have h0 : u.inv.norm = 0 := by omega
      rw [h0] at h1; omega
    nlinarith
  have hzn2 : z.norm = 2 := by
    rw [hw, Zsqrtd.norm_mul, hwn1]
    simp [Zsqrtd.norm_def]
  have hsq2 : z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs = 2 := by
    have h1 : (z.re.natAbs : ℤ) * (z.re.natAbs : ℤ) = z.re * z.re := by
      have := Int.natAbs_sq z.re
      simpa [sq] using this
    have h2 : (z.im.natAbs : ℤ) * (z.im.natAbs : ℤ) = z.im * z.im := by
      have := Int.natAbs_sq z.im
      simpa [sq] using this
    have h3 : ((z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs : ℕ) : ℤ) = 2 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1, h2]
      linarith
    exact Int.ofNat.inj h3
  have ha : z.re.natAbs ≤ 1 := by nlinarith
  have hb : z.im.natAbs ≤ 1 := by nlinarith
  have ha_cases : z.re.natAbs = 0 ∨ z.re.natAbs = 1 := by omega
  have hb_cases : z.im.natAbs = 0 ∨ z.im.natAbs = 1 := by omega
  rcases ha_cases with h0 | h1 <;> rcases hb_cases with k0 | k1
  · rw [h0, k0] at hsq2; omega
  · rw [h0, k1] at hsq2; omega
  · rw [h1, k0] at hsq2; omega
  · exact ⟨h1, k1⟩
