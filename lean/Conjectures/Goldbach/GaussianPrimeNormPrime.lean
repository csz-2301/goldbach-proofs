import Mathlib

private lemma exists_prime_dvd_of_dvd_natCast {z : GaussianInt} (hz : Prime z) :
    ∀ m : ℕ, 0 < m → z ∣ (m : GaussianInt) → ∃ q : ℕ, q.Prime ∧ z ∣ (q : GaussianInt) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hzd
    by_cases hm1 : m = 1
    · subst hm1
      exact absurd (isUnit_of_dvd_one (by simpa using hzd)) hz.not_unit
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
      have hq_pos : 0 < q := hq.pos
      have hk_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hqm) hq_pos
      have hk_lt : m / q < m := Nat.div_lt_self hm hq.one_lt
      have hmul : (m : GaussianInt) = (q : GaussianInt) * ((m / q : ℕ) : GaussianInt) := by
        exact_mod_cast (Nat.mul_div_cancel' hqm).symm
      rw [hmul] at hzd
      rcases hz.dvd_or_dvd hzd with hzq | hzk
      · exact ⟨q, hq, hzq⟩
      · exact ih (m / q) hk_lt hk_pos hzk

theorem Conjectures.Goldbach.GaussianPrimeNormPrime : (by
    classical
    exact ∀ z : GaussianInt, Prime z → z.re ≠ 0 → z.im ≠ 0 → (z.norm).natAbs.Prime) := by
  intro z hz hre him
  have hzn_eq : z.norm = z.re * z.re + z.im * z.im := by
    simp [Zsqrtd.norm_def]
  have hzn_ge2 : 2 ≤ z.norm := by
    have h1 : 1 ≤ z.re * z.re := by cases lt_or_gt_of_ne hre <;> nlinarith
    have h2 : 1 ≤ z.im * z.im := by cases lt_or_gt_of_ne him <;> nlinarith
    linarith
  have hzn_nonneg : 0 ≤ z.norm := by linarith
  set N : ℕ := z.norm.natAbs
  have hN_cast : (N : ℤ) = z.norm := Int.natAbs_of_nonneg hzn_nonneg
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hzdvdN : z ∣ (N : GaussianInt) := by
    refine ⟨⟨z.re, -z.im⟩, ?_⟩
    apply Zsqrtd.ext
    · simp
      linarith
    · simp
      ring
  obtain ⟨q, hq, w, hqw⟩ := exists_prime_dvd_of_dvd_natCast hz N hN_pos hzdvdN
  have hwn_eq : w.norm = w.re * w.re + w.im * w.im := by
    simp [Zsqrtd.norm_def]
  have hwn_nonneg : 0 ≤ w.norm := by nlinarith
  have hnorm_mul : (q : GaussianInt).norm = z.norm * w.norm := by
    rw [hqw, Zsqrtd.norm_mul]
  have hq_norm : (q : GaussianInt).norm = (q : ℤ) * (q : ℤ) := by
    simp [Zsqrtd.norm_def]
  rw [hq_norm] at hnorm_mul
  have hmul_nat : q ^ 2 = N * w.norm.natAbs := by
    have h1 : ((q ^ 2 : ℕ) : ℤ) = ((N * w.norm.natAbs : ℕ) : ℤ) := by
      push_cast
      rw [hN_cast, abs_of_nonneg hwn_nonneg]
      linarith
    exact Int.ofNat.inj h1
  have hNdvd : N ∣ q ^ 2 := ⟨w.norm.natAbs, hmul_nat⟩
  rw [Nat.dvd_prime_pow hq] at hNdvd
  obtain ⟨k, hk_le, hNk⟩ := hNdvd
  have hk_ne0 : k ≠ 0 := by
    intro h0
    subst h0
    simp at hNk
    omega
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · simpa [hNk] using hq
  · exfalso
    rw [hNk] at hmul_nat
    have hwn1 : w.norm.natAbs = 1 := by
      have hq2_pos : 0 < q ^ 2 := pow_pos hq.pos 2
      nlinarith
    have hwn_int : w.re * w.re + w.im * w.im = 1 := by
      have : w.norm = 1 := by omega
      linarith
    have hqw_im : 0 = z.re * w.im + z.im * w.re := by
      have h := congrArg Zsqrtd.im hqw
      simpa [Zsqrtd.im_mul] using h
    have h3 : -1 ≤ w.re ∧ w.re ≤ 1 := by constructor <;> nlinarith
    have h4 : -1 ≤ w.im ∧ w.im ≤ 1 := by constructor <;> nlinarith
    have hw_re : w.re = -1 ∨ w.re = 0 ∨ w.re = 1 := by omega
    have hw_im : w.im = -1 ∨ w.im = 0 ∨ w.im = 1 := by omega
    rcases hw_re with hr | hr | hr <;> rcases hw_im with hi | hi | hi <;>
      (rw [hr, hi] at hwn_int hqw_im; omega)
