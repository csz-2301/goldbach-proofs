import Mathlib

theorem Conjectures.Goldbach.GaussianEvenCharacterization : (by
    classical
    exact ∀ z : GaussianInt,
      (Even (z.re + z.im) ↔ ((⟨1, 1⟩ : GaussianInt)) ∣ z) ∧
      (Even (z.re + z.im) ↔ Even z.norm)) := by
  intro z
  constructor
  · constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨k, z.im - k⟩, ?_⟩
      apply Zsqrtd.ext
      · simp; omega
      · simp
    · rintro ⟨w, hw⟩
      refine ⟨w.re, ?_⟩
      have hre := congrArg Zsqrtd.re hw
      have him := congrArg Zsqrtd.im hw
      simp at hre him
      omega
  · constructor
    · rintro ⟨k, hk⟩
      refine ⟨z.re * z.re - z.re * (2 * k) + 2 * k * k, ?_⟩
      have hn : z.norm = z.re * z.re + z.im * z.im := by
        simp [Zsqrtd.norm_def]
      rw [hn]
      have him : z.im = 2 * k - z.re := by omega
      rw [him]
      ring
    · rintro ⟨k, hk⟩
      have hn : z.norm = z.re * z.re + z.im * z.im := by
        simp [Zsqrtd.norm_def]
      rw [hn] at hk
      have hsq : (z.re + z.im) * (z.re + z.im) = 2 * (k + z.re * z.im) := by
        linarith
      rcases Int.even_or_odd (z.re + z.im) with he | ⟨m, hm⟩
      · exact he
      · exfalso
        rw [hm] at hsq
        have hlin : 2 * (2 * m * m + 2 * m) + 1 = 2 * (k + z.re * z.im) := by linarith
        omega
