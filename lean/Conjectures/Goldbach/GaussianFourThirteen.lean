import Mathlib

private lemma exists_prime_dvd_of_dvd_natCast {z : GaussianInt} (hz : Prime z) :
    ∀ m : ℕ, 0 < m → z ∣ (m : GaussianInt) → ∃ q : ℕ, q.Prime ∧ z ∣ (q : GaussianInt) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hzd
    by_cases hm1 : m = 1
    · subst hm1
      exact absurd (isUnit_of_dvd_one (by simpa using hzd)) hz.not_isUnit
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

private lemma gaussian_prime_norm_prime (z : GaussianInt) (hz : Prime z)
    (hre : z.re ≠ 0) (him : z.im ≠ 0) : (z.norm).natAbs.Prime := by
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

private lemma gaussian_odd_sum_obstruction (z w : GaussianInt) (hz : Prime z) (hw : Prime w)
    (hodd : Odd ((z + w).re + (z + w).im)) :
    Associated z (⟨1, 1⟩ : GaussianInt) ∨ Associated w (⟨1, 1⟩ : GaussianInt) := by
  have hnotunit : ¬ IsUnit (⟨1, 1⟩ : GaussianInt) := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : (⟨1, 1⟩ : GaussianInt) * u.inv = 1 := by rw [← hu]; exact u.val_inv
    have hnorm := congrArg Zsqrtd.norm hmul
    rw [Zsqrtd.norm_mul] at hnorm
    have h1 : Zsqrtd.norm (⟨1, 1⟩ : GaussianInt) = 2 := by simp [Zsqrtd.norm_def]
    have h2 : Zsqrtd.norm (1 : GaussianInt) = 1 := by simp [Zsqrtd.norm_def]
    rw [h1, h2] at hnorm
    omega
  have heven_dvd : ∀ a : GaussianInt, Even (a.re + a.im) → (⟨1, 1⟩ : GaussianInt) ∣ a := by
    intro a ⟨k, hk⟩
    refine ⟨⟨k, a.im - k⟩, ?_⟩
    apply Zsqrtd.ext
    · simp [Zsqrtd.re_mul]; omega
    · simp [Zsqrtd.im_mul]
  have hassoc_of_even : ∀ a : GaussianInt, Prime a → Even (a.re + a.im) →
      Associated a (⟨1, 1⟩ : GaussianInt) := by
    intro a ha he
    obtain ⟨q, hq⟩ := heven_dvd a he
    rcases ha.irreducible.isUnit_or_isUnit hq with h1 | ⟨u, rfl⟩
    · exact absurd h1 hnotunit
    · exact Associated.symm ⟨u, hq.symm⟩
  have hsum : (z + w).re + (z + w).im = (z.re + z.im) + (w.re + w.im) := by
    simp [Zsqrtd.re_add, Zsqrtd.im_add]
    omega
  rw [hsum] at hodd
  rcases Int.even_or_odd (z.re + z.im) with hzE | hzO
  · exact Or.inl (hassoc_of_even z hz hzE)
  · rcases Int.even_or_odd (w.re + w.im) with hwE | hwO
    · exact Or.inr (hassoc_of_even w hw hwE)
    · rcases hzO with ⟨a, ha⟩
      rcases hwO with ⟨b, hb⟩
      rcases hodd with ⟨c, hc⟩
      omega

private lemma not_four_thirteen_of_assoc {z w : GaussianInt}
    (hw : Prime w) (hz : Associated z (⟨1, 1⟩ : GaussianInt))
    (hsum : z + w = (⟨4, 13⟩ : GaussianInt)) : False := by
  obtain ⟨u, hu⟩ := hz.symm
  have hmul : (u : GaussianInt) * u.inv = 1 := u.val_inv
  have hnorm := congrArg Zsqrtd.norm hmul
  rw [Zsqrtd.norm_mul] at hnorm
  have h1 : Zsqrtd.norm (1 : GaussianInt) = 1 := by simp [Zsqrtd.norm_def]
  rw [h1] at hnorm
  have hu_eq : (u : GaussianInt).norm = (u : GaussianInt).re * (u : GaussianInt).re +
      (u : GaussianInt).im * (u : GaussianInt).im := by simp [Zsqrtd.norm_def]
  have hu_nonneg : 0 ≤ (u : GaussianInt).norm := by nlinarith
  have hinv_eq : (u.inv : GaussianInt).norm = (u.inv : GaussianInt).re * (u.inv : GaussianInt).re +
      (u.inv : GaussianInt).im * (u.inv : GaussianInt).im := by simp [Zsqrtd.norm_def]
  have hinv_nonneg : 0 ≤ (u.inv : GaussianInt).norm := by nlinarith
  have hu_n1 : (u : GaussianInt).norm = 1 := by
    by_contra hne
    have hcases : (u : GaussianInt).norm = 0 ∨ 2 ≤ (u : GaussianInt).norm := by omega
    rcases hcases with h0 | hge
    · rw [h0] at hnorm; omega
    · have hinv_pos : 1 ≤ (u.inv : GaussianInt).norm := by
        by_contra hlt
        have h0 : (u.inv : GaussianInt).norm = 0 := by omega
        rw [h0] at hnorm; omega
      nlinarith
  have hu_norm1 : (u : GaussianInt).re * (u : GaussianInt).re +
      (u : GaussianInt).im * (u : GaussianInt).im = 1 := by linarith
  have hre_bnd : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by constructor <;> nlinarith
  have him_bnd : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by constructor <;> nlinarith
  have hre_cases : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨ (u : GaussianInt).re = 1 := by omega
  have him_cases : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨ (u : GaussianInt).im = 1 := by omega
  have hz_cases : z = ⟨1, 1⟩ ∨ z = ⟨-1, -1⟩ ∨ z = ⟨-1, 1⟩ ∨ z = ⟨1, -1⟩ := by
    rcases hre_cases with hr | hr | hr <;> rcases him_cases with hi | hi | hi
    all_goals try (rw [hr, hi] at hu_norm1; omega)
    all_goals
      have huval : (u : GaussianInt) = ⟨_, _⟩ := Zsqrtd.ext hr hi
      rw [← hu, huval]
      simp [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hre_sum := congrArg Zsqrtd.re hsum
  have him_sum := congrArg Zsqrtd.im hsum
  simp only [Zsqrtd.re_add, Zsqrtd.im_add] at hre_sum him_sum
  rcases hz_cases with rfl | rfl | rfl | rfl
  · have hw_eq : w = ⟨3, 12⟩ := Zsqrtd.ext (by simp at hre_sum ⊢; omega) (by simp at him_sum ⊢; omega)
    have hp := gaussian_prime_norm_prime w hw (by rw [hw_eq]; norm_num) (by rw [hw_eq]; norm_num)
    rw [hw_eq] at hp
    norm_num [Zsqrtd.norm_def] at hp
  · have hw_eq : w = ⟨5, 14⟩ := Zsqrtd.ext (by simp at hre_sum ⊢; omega) (by simp at him_sum ⊢; omega)
    have hp := gaussian_prime_norm_prime w hw (by rw [hw_eq]; norm_num) (by rw [hw_eq]; norm_num)
    rw [hw_eq] at hp
    norm_num [Zsqrtd.norm_def] at hp
  · have hw_eq : w = ⟨5, 12⟩ := Zsqrtd.ext (by simp at hre_sum ⊢; omega) (by simp at him_sum ⊢; omega)
    have hp := gaussian_prime_norm_prime w hw (by rw [hw_eq]; norm_num) (by rw [hw_eq]; norm_num)
    rw [hw_eq] at hp
    norm_num [Zsqrtd.norm_def] at hp
  · have hw_eq : w = ⟨3, 14⟩ := Zsqrtd.ext (by simp at hre_sum ⊢; omega) (by simp at him_sum ⊢; omega)
    have hp := gaussian_prime_norm_prime w hw (by rw [hw_eq]; norm_num) (by rw [hw_eq]; norm_num)
    rw [hw_eq] at hp
    norm_num [Zsqrtd.norm_def] at hp

theorem Conjectures.Goldbach.GaussianFourThirteen : (by
    classical
    exact ¬ ∃ z w : GaussianInt, Prime z ∧ Prime w ∧ z + w = (⟨4, 13⟩ : GaussianInt)) := by
  rintro ⟨z, w, hz, hw, hsum⟩
  have hodd : Odd ((z + w).re + (z + w).im) := by
    rw [hsum]
    exact ⟨8, by norm_num⟩
  rcases gaussian_odd_sum_obstruction z w hz hw hodd with hza | hwa
  · exact not_four_thirteen_of_assoc hw hza hsum
  · exact not_four_thirteen_of_assoc hz hwa (by rw [add_comm]; exact hsum)
