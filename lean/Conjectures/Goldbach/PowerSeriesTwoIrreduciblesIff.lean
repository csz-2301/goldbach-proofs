import Mathlib

private lemma ps_isUnit_iff (g : PowerSeries ℤ) :
    IsUnit g ↔ PowerSeries.coeff 0 g = 1 ∨ PowerSeries.coeff 0 g = -1 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, Int.isUnit_iff]

private lemma ps_coeff_mul_zero (A B : PowerSeries ℤ) :
    PowerSeries.coeff 0 (A * B) = PowerSeries.coeff 0 A * PowerSeries.coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
  simp

private lemma ps_coeff_mul_one (A B : PowerSeries ℤ) :
    PowerSeries.coeff 1 (A * B) =
      PowerSeries.coeff 0 A * PowerSeries.coeff 1 B +
      PowerSeries.coeff 1 A * PowerSeries.coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
  simp [Finset.sum_range_succ]

private lemma ps_coeff_mul_two (A B : PowerSeries ℤ) :
    PowerSeries.coeff 2 (A * B) =
      PowerSeries.coeff 0 A * PowerSeries.coeff 2 B +
      PowerSeries.coeff 1 A * PowerSeries.coeff 1 B +
      PowerSeries.coeff 2 A * PowerSeries.coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
  simp [Finset.sum_range_succ]

private lemma ps_coeff_mul_three (A B : PowerSeries ℤ) :
    PowerSeries.coeff 3 (A * B) =
      PowerSeries.coeff 0 A * PowerSeries.coeff 3 B +
      PowerSeries.coeff 1 A * PowerSeries.coeff 2 B +
      PowerSeries.coeff 2 A * PowerSeries.coeff 1 B +
      PowerSeries.coeff 3 A * PowerSeries.coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
  simp [Finset.sum_range_succ]

private lemma peel_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, n = p ^ k * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hpd : p ∣ n
    · have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨k, m, hkm, hndvd⟩ := ih (n / p) hdiv_lt hdiv_pos
      refine ⟨k + 1, m, ?_, hndvd⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
      rw [hkm] at hmul
      rw [pow_succ]
      linarith
    · exact ⟨0, n, by simp, hpd⟩

private lemma hensel_split (g : PowerSeries ℤ) (a b : ℤ)
    (h0 : PowerSeries.coeff 0 g = a * b)
    (ha : a ≠ 1 ∧ a ≠ -1) (hb : b ≠ 1 ∧ b ≠ -1)
    (hbez : ∃ u v : ℤ, a * u + b * v = 1) :
    ¬ Irreducible g := by
  obtain ⟨u, v, huv⟩ := hbez
  let step : ℕ → (ℕ → ℤ × ℤ) → (ℕ → ℤ × ℤ) := fun m prev =>
    let s : ℤ := ∑ i ∈ Finset.range m, (prev (i + 1)).1 * (prev (m - i)).2
    let c : ℤ := PowerSeries.coeff (m + 1) g - s
    fun k => if k = m + 1 then (v * c, u * c) else prev k
  let seq : ℕ → (ℕ → ℤ × ℤ) := Nat.rec (fun _ => (a, b)) step
  let AB : ℕ → ℤ × ℤ := fun n => seq n n
  have hseq_stable : ∀ n k, k ≤ n → seq n k = AB k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | succ m ih =>
      intro k hk
      by_cases hkm : k = m + 1
      · subst hkm; rfl
      · have hle : k ≤ m := by omega
        change (if k = m + 1 then _ else seq m k) = AB k
        rw [ite_eq_right (fun h => absurd h hkm)]
        exact ih k hle
  have hAB0 : AB 0 = (a, b) := rfl
  have hAB_succ : ∀ m : ℕ,
      let s : ℤ := ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2
      let c : ℤ := PowerSeries.coeff (m + 1) g - s
      AB (m + 1) = (v * c, u * c) := by
    intro m
    change (if m + 1 = m + 1 then _ else seq m (m + 1)) = _
    simp only [↓reduceIte]
    have hs_eq :
        ∑ i ∈ Finset.range m, (seq m (i + 1)).1 * (seq m (m - i)).2 =
        ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      rw [hseq_stable m (i + 1) (by omega), hseq_stable m (m - i) (by omega)]
    change (v * (PowerSeries.coeff (m + 1) g -
        ∑ i ∈ Finset.range m, (seq m (i + 1)).1 * (seq m (m - i)).2),
      u * (PowerSeries.coeff (m + 1) g -
        ∑ i ∈ Finset.range m, (seq m (i + 1)).1 * (seq m (m - i)).2)) = _
    rw [hs_eq]
  let A : PowerSeries ℤ := PowerSeries.mk (fun n => (AB n).1)
  let B : PowerSeries ℤ := PowerSeries.mk (fun n => (AB n).2)
  have hmul : g = A * B := by
    ext n
    cases n with
    | zero =>
      rw [ps_coeff_mul_zero]
      simp [A, B, hAB0, h0]
    | succ m =>
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [A, B, PowerSeries.coeff_mk, Nat.sub_self, Nat.sub_zero]
      have hsub : ∀ i ∈ Finset.range m, m + 1 - (i + 1) = m - i := fun i _ => by omega
      have hmid :
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m + 1 - (i + 1))).2 =
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsub i hi]
      rw [hmid]
      have hsucc := hAB_succ m
      have hA1 : (AB (m + 1)).1 = v * (PowerSeries.coeff (m + 1) g -
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2) := congrArg Prod.fst hsucc
      have hB1 : (AB (m + 1)).2 = u * (PowerSeries.coeff (m + 1) g -
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2) := congrArg Prod.snd hsucc
      have hA0 : (AB 0).1 = a := congrArg Prod.fst hAB0
      have hB0 : (AB 0).2 = b := congrArg Prod.snd hAB0
      rw [hA1, hB1, hA0, hB0]
      set S := ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2
      calc PowerSeries.coeff (m + 1) g
          = S + (a * u + b * v) * (PowerSeries.coeff (m + 1) g - S) := by rw [huv]; ring
        _ = S + a * (u * (PowerSeries.coeff (m + 1) g - S)) +
            v * (PowerSeries.coeff (m + 1) g - S) * b := by ring
  intro hirr
  rcases hirr.isUnit_or_isUnit hmul with hAu | hBu
  · rw [ps_isUnit_iff] at hAu
    simp [A, hAB0] at hAu
    rcases hAu with h1 | hm1
    · exact ha.1 h1
    · exact ha.2 hm1
  · rw [ps_isUnit_iff] at hBu
    simp [B, hAB0] at hBu
    rcases hBu with h1 | hm1
    · exact hb.1 h1
    · exact hb.2 hm1

private lemma irred_const_prime_pow (g : PowerSeries ℤ) (hg : Irreducible g)
    (h0 : PowerSeries.coeff 0 g ≠ 0) :
    ∃ p : ℕ, Prime p ∧ ∃ k : ℕ, 0 < k ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      PowerSeries.coeff 0 g = ε * (p : ℤ) ^ k := by
  set n : ℕ := (PowerSeries.coeff 0 g).natAbs
  have hn_ne0 : n ≠ 0 := Int.natAbs_ne_zero.mpr h0
  have hn_ne1 : n ≠ 1 := by
    intro h1
    have hu : IsUnit g := by
      rw [ps_isUnit_iff]
      have : (PowerSeries.coeff 0 g).natAbs = 1 := h1
      omega
    exact hg.not_isUnit hu
  have hn_ge2 : 2 ≤ n := by omega
  set p : ℕ := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn_ne1
  have hpn : p ∣ n := Nat.minFac_dvd n
  obtain ⟨k, m, hkm, hndvd⟩ := peel_prime_pow p hp n (by omega)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    simp at hkm
    rw [← hkm] at hndvd
    exact hndvd hpn
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1
    have hm_ne0 : m ≠ 0 := by
      intro h
      subst h
      simp at hkm
      omega
    have hm_ge2 : 2 ≤ m := by omega
    have hpk_ge2 : 2 ≤ p ^ k := by
      have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      have := hp.two_le
      omega
    have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
    let ε : ℤ := if 0 ≤ PowerSeries.coeff 0 g then 1 else -1
    have hsign : PowerSeries.coeff 0 g = ε * (n : ℤ) := by
      dsimp [ε]
      split_ifs with hpos
      · rw [one_mul]; exact (Int.natAbs_of_nonneg hpos).symm
      · have hneg : PowerSeries.coeff 0 g < 0 := lt_of_not_ge hpos
        have := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        dsimp [n]
        linarith
    have hmul0 : PowerSeries.coeff 0 g = (ε * (p ^ k : ℤ)) * (m : ℤ) := by
      rw [hsign, hkm]
      push_cast
      ring
    have hbez : ∃ u v : ℤ, (ε * (p ^ k : ℤ)) * u + (m : ℤ) * v = 1 := by
      have hgcd : Int.gcd (p ^ k : ℤ) (m : ℤ) = 1 := by
        simpa [Int.gcd] using hcop
      have hcomb := Int.gcd_eq_gcd_ab (p ^ k : ℤ) (m : ℤ)
      rw [hgcd] at hcomb
      norm_num at hcomb
      refine ⟨ε * Int.gcdA (p ^ k : ℤ) (m : ℤ), Int.gcdB (p ^ k : ℤ) (m : ℤ), ?_⟩
      have hε2 : ε * ε = 1 := by dsimp [ε]; split_ifs <;> norm_num
      have h1 : (ε * (p ^ k : ℤ)) * (ε * Int.gcdA (p ^ k : ℤ) (m : ℤ)) +
          (m : ℤ) * Int.gcdB (p ^ k : ℤ) (m : ℤ) =
          (ε * ε) * ((p ^ k : ℤ) * Int.gcdA (p ^ k : ℤ) (m : ℤ)) +
          (m : ℤ) * Int.gcdB (p ^ k : ℤ) (m : ℤ) := by ring
      rw [h1, hε2, one_mul]
      linarith
    have hpk_ge2_z : (2 : ℤ) ≤ (p : ℤ) ^ k := by exact_mod_cast hpk_ge2
    have ha_ne : ε * (p ^ k : ℤ) ≠ 1 ∧ ε * (p ^ k : ℤ) ≠ -1 := by
      dsimp [ε]
      split_ifs <;> constructor <;> omega
    have hb_ne : (m : ℤ) ≠ 1 ∧ (m : ℤ) ≠ -1 := by constructor <;> omega
    exact hensel_split g (ε * (p ^ k : ℤ)) (m : ℤ) hmul0 ha_ne hb_ne hbez hg
  subst hm_eq1
  rw [mul_one] at hkm
  by_cases hpos : 0 ≤ PowerSeries.coeff 0 g
  · refine ⟨p, Nat.prime_iff.mp hp, k, hk_pos, 1, Or.inl rfl, ?_⟩
    have : (n : ℤ) = PowerSeries.coeff 0 g := Int.natAbs_of_nonneg hpos
    rw [← this, hkm]
    push_cast
    ring
  · refine ⟨p, Nat.prime_iff.mp hp, k, hk_pos, -1, Or.inr rfl, ?_⟩
    have hneg : PowerSeries.coeff 0 g < 0 := lt_of_not_ge hpos
    have : (n : ℤ) = -PowerSeries.coeff 0 g := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    rw [hkm] at this
    push_cast at this
    linarith

private lemma irred_of_prime_pow_not_dvd (g : PowerSeries ℤ) (p k : ℕ) (hp : p.Prime)
    (hk : 0 < k) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h0 : PowerSeries.coeff 0 g = ε * (p : ℤ) ^ k)
    (h1 : ¬ ((p : ℤ) ∣ PowerSeries.coeff 1 g)) :
    Irreducible g := by
  have hpk_ge2 : 2 ≤ p ^ k := by
    have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have := hp.two_le
    omega
  have hpk_ge2_z : (2 : ℤ) ≤ (p : ℤ) ^ k := by exact_mod_cast hpk_ge2
  refine ⟨?_, ?_⟩
  · rw [ps_isUnit_iff, h0]
    rcases hε with rfl | rfl <;> omega
  · intro A B hAB
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hAnu, hBnu⟩
    rw [ps_isUnit_iff] at hAnu hBnu
    have hmul0 : PowerSeries.coeff 0 A * PowerSeries.coeff 0 B = ε * (p : ℤ) ^ k := by
      rw [← ps_coeff_mul_zero, ← hAB, h0]
    have hnat : (PowerSeries.coeff 0 A).natAbs * (PowerSeries.coeff 0 B).natAbs = p ^ k := by
      have h1' : (PowerSeries.coeff 0 A * PowerSeries.coeff 0 B).natAbs =
          (ε * (p : ℤ) ^ k).natAbs := congrArg Int.natAbs hmul0
      rw [Int.natAbs_mul, Int.natAbs_mul] at h1'
      have hε1 : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
      rw [hε1, one_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1'
      exact h1'
    have hA_ne1 : (PowerSeries.coeff 0 A).natAbs ≠ 1 := by omega
    have hB_ne1 : (PowerSeries.coeff 0 B).natAbs ≠ 1 := by omega
    have hA_dvd : (PowerSeries.coeff 0 A).natAbs ∣ p ^ k := ⟨_, hnat.symm⟩
    have hB_dvd : (PowerSeries.coeff 0 B).natAbs ∣ p ^ k :=
      ⟨(PowerSeries.coeff 0 A).natAbs, by rw [mul_comm]; exact hnat.symm⟩
    rw [Nat.dvd_prime_pow hp] at hA_dvd hB_dvd
    obtain ⟨a, _, ha_eq⟩ := hA_dvd
    obtain ⟨b, _, hb_eq⟩ := hB_dvd
    have ha_pos : 0 < a := by
      by_contra ha0
      have : a = 0 := by omega
      subst this
      rw [pow_zero] at ha_eq
      exact hA_ne1 ha_eq
    have hb_pos : 0 < b := by
      by_contra hb0
      have : b = 0 := by omega
      subst this
      rw [pow_zero] at hb_eq
      exact hB_ne1 hb_eq
    have hp_dvd_A : (p : ℤ) ∣ PowerSeries.coeff 0 A := by
      have : p ∣ (PowerSeries.coeff 0 A).natAbs := by
        rw [ha_eq]
        exact dvd_pow_self p (by omega)
      exact Int.ofNat_dvd_left.mpr this
    have hp_dvd_B : (p : ℤ) ∣ PowerSeries.coeff 0 B := by
      have : p ∣ (PowerSeries.coeff 0 B).natAbs := by
        rw [hb_eq]
        exact dvd_pow_self p (by omega)
      exact Int.ofNat_dvd_left.mpr this
    have hcoeff1 : PowerSeries.coeff 1 g =
        PowerSeries.coeff 0 A * PowerSeries.coeff 1 B +
        PowerSeries.coeff 1 A * PowerSeries.coeff 0 B := by
      rw [hAB, ps_coeff_mul_one]
    apply h1
    rw [hcoeff1]
    exact dvd_add (dvd_mul_of_dvd_left hp_dvd_A _) (dvd_mul_of_dvd_right hp_dvd_B _)

private lemma irred_of_prime_const (g : PowerSeries ℤ) (p : ℕ) (hp : p.Prime)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h0 : PowerSeries.coeff 0 g = ε * (p : ℤ)) :
    Irreducible g := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_⟩
  · rw [ps_isUnit_iff, h0]
    rcases hε with rfl | rfl <;> omega
  · intro A B hAB
    have hmul0 : PowerSeries.coeff 0 A * PowerSeries.coeff 0 B = ε * (p : ℤ) := by
      rw [← ps_coeff_mul_zero, ← hAB, h0]
    have hnat : (PowerSeries.coeff 0 A).natAbs * (PowerSeries.coeff 0 B).natAbs = p := by
      have h1' := congrArg Int.natAbs hmul0
      rw [Int.natAbs_mul, Int.natAbs_mul] at h1'
      have hε1 : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
      rw [hε1, one_mul, Int.natAbs_natCast] at h1'
      exact h1'
    rcases (Nat.dvd_prime hp).mp ⟨_, hnat.symm⟩ with hA1 | hAp
    · left
      rw [ps_isUnit_iff]
      omega
    · right
      rw [ps_isUnit_iff]
      have hB1 : (PowerSeries.coeff 0 B).natAbs = 1 := by
        rw [hAp] at hnat
        have := hp.pos
        nlinarith
      omega

private lemma irred_of_zero_pm_one (g : PowerSeries ℤ)
    (h0 : PowerSeries.coeff 0 g = 0)
    (h1 : PowerSeries.coeff 1 g = 1 ∨ PowerSeries.coeff 1 g = -1) :
    Irreducible g := by
  refine ⟨?_, ?_⟩
  · rw [ps_isUnit_iff, h0]; omega
  · intro A B hAB
    have hmul0 : PowerSeries.coeff 0 A * PowerSeries.coeff 0 B = 0 := by
      rw [← ps_coeff_mul_zero, ← hAB, h0]
    have hmul1 : PowerSeries.coeff 0 A * PowerSeries.coeff 1 B +
        PowerSeries.coeff 1 A * PowerSeries.coeff 0 B = PowerSeries.coeff 1 g := by
      rw [← ps_coeff_mul_one, ← hAB]
    rcases mul_eq_zero.mp hmul0 with hA0 | hB0
    · right
      rw [hA0, zero_mul, zero_add] at hmul1
      rw [ps_isUnit_iff]
      have hnat : (PowerSeries.coeff 1 A).natAbs * (PowerSeries.coeff 0 B).natAbs = 1 := by
        have := congrArg Int.natAbs hmul1
        rw [Int.natAbs_mul] at this
        rcases h1 with h1' | h1' <;> (rw [h1'] at this; exact this)
      have hB1 : (PowerSeries.coeff 0 B).natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hnat
      omega
    · left
      rw [hB0, mul_zero, add_zero] at hmul1
      rw [ps_isUnit_iff]
      have hnat : (PowerSeries.coeff 0 A).natAbs * (PowerSeries.coeff 1 B).natAbs = 1 := by
        have := congrArg Int.natAbs hmul1
        rw [Int.natAbs_mul] at this
        rcases h1 with h1' | h1' <;> (rw [h1'] at this; exact this)
      have hA1 : (PowerSeries.coeff 0 A).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hnat
      omega

private lemma irred_two_pow_pos_special (g : PowerSeries ℤ) (k : ℕ) (hk : 2 ≤ k)
    (h0 : PowerSeries.coeff 0 g = (2 : ℤ) ^ k)
    (h1 : PowerSeries.coeff 1 g = 0)
    (h2 : PowerSeries.coeff 2 g = 1)
    (h3 : PowerSeries.coeff 3 g = 0) :
    Irreducible g := by
  have h2k_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [ps_isUnit_iff, h0]; omega
  · intro A B hAB
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hAnu, hBnu⟩
    rw [ps_isUnit_iff] at hAnu hBnu
    have hmul0 : PowerSeries.coeff 0 A * PowerSeries.coeff 0 B = (2 : ℤ) ^ k := by
      rw [← ps_coeff_mul_zero, ← hAB, h0]
    have hmul1 : PowerSeries.coeff 0 A * PowerSeries.coeff 1 B +
        PowerSeries.coeff 1 A * PowerSeries.coeff 0 B = 0 := by
      rw [← ps_coeff_mul_one, ← hAB, h1]
    have hmul2 : PowerSeries.coeff 0 A * PowerSeries.coeff 2 B +
        PowerSeries.coeff 1 A * PowerSeries.coeff 1 B +
        PowerSeries.coeff 2 A * PowerSeries.coeff 0 B = 1 := by
      rw [← ps_coeff_mul_two, ← hAB, h2]
    have hmul3 : PowerSeries.coeff 0 A * PowerSeries.coeff 3 B +
        PowerSeries.coeff 1 A * PowerSeries.coeff 2 B +
        PowerSeries.coeff 2 A * PowerSeries.coeff 1 B +
        PowerSeries.coeff 3 A * PowerSeries.coeff 0 B = 0 := by
      rw [← ps_coeff_mul_three, ← hAB, h3]
    have hnat : (PowerSeries.coeff 0 A).natAbs * (PowerSeries.coeff 0 B).natAbs = 2 ^ k := by
      have h' := congrArg Int.natAbs hmul0
      rw [Int.natAbs_mul, Int.natAbs_pow] at h'
      simpa using h'
    have hA_dvd : (PowerSeries.coeff 0 A).natAbs ∣ 2 ^ k := ⟨_, hnat.symm⟩
    have hB_dvd : (PowerSeries.coeff 0 B).natAbs ∣ 2 ^ k :=
      ⟨(PowerSeries.coeff 0 A).natAbs, by rw [mul_comm]; exact hnat.symm⟩
    rw [Nat.dvd_prime_pow Nat.prime_two] at hA_dvd hB_dvd
    obtain ⟨a, _, ha_eq⟩ := hA_dvd
    obtain ⟨b, _, hb_eq⟩ := hB_dvd
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := by omega
      subst this; rw [pow_zero] at ha_eq; omega
    have hb_pos : 1 ≤ b := by
      by_contra hb0
      have : b = 0 := by omega
      subst this; rw [pow_zero] at hb_eq; omega
    have h2A : (2 : ℤ) ∣ PowerSeries.coeff 0 A :=
      Int.ofNat_dvd_left.mpr (ha_eq ▸ dvd_pow_self 2 (by omega))
    have h2B : (2 : ℤ) ∣ PowerSeries.coeff 0 B :=
      Int.ofNat_dvd_left.mpr (hb_eq ▸ dvd_pow_self 2 (by omega))
    have hsame_sign : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        PowerSeries.coeff 0 A = s * (2 : ℤ) ^ a ∧ PowerSeries.coeff 0 B = s * (2 : ℤ) ^ b := by
      by_cases hApos : 0 ≤ PowerSeries.coeff 0 A
      · have hA_val : PowerSeries.coeff 0 A = (2 : ℤ) ^ a := by
          have := Int.natAbs_of_nonneg hApos
          rw [ha_eq] at this; exact_mod_cast this.symm
        have hBpos : 0 ≤ PowerSeries.coeff 0 B := by
          have h2a_pos : (0 : ℤ) < (2 : ℤ) ^ a := by positivity
          have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
          nlinarith
        have hB_val : PowerSeries.coeff 0 B = (2 : ℤ) ^ b := by
          have := Int.natAbs_of_nonneg hBpos
          rw [hb_eq] at this; exact_mod_cast this.symm
        exact ⟨1, Or.inl rfl, by simpa using hA_val, by simpa using hB_val⟩
      · have hAneg : PowerSeries.coeff 0 A < 0 := lt_of_not_ge hApos
        have hA_val : PowerSeries.coeff 0 A = -((2 : ℤ) ^ a) := by
          have := Int.ofNat_natAbs_of_nonpos (le_of_lt hAneg)
          rw [ha_eq] at this
          have hcast : ((2 ^ a : ℕ) : ℤ) = (2 : ℤ) ^ a := by push_cast; rfl
          linarith
        have hBneg : PowerSeries.coeff 0 B ≤ 0 := by
          have h2a_pos : (0 : ℤ) < (2 : ℤ) ^ a := by positivity
          have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
          nlinarith
        have hB_val : PowerSeries.coeff 0 B = -((2 : ℤ) ^ b) := by
          have := Int.ofNat_natAbs_of_nonpos hBneg
          rw [hb_eq] at this
          have hcast : ((2 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ b := by push_cast; rfl
          linarith
        exact ⟨-1, Or.inr rfl, by simp [hA_val], by simp [hB_val]⟩
    obtain ⟨s, hs, hA_val, hB_val⟩ := hsame_sign
    rcases lt_trichotomy a b with hab | hab | hba
    · have h2B1 : (2 : ℤ) ∣ PowerSeries.coeff 1 B := by
        have hpow : (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hab)]
        rw [hA_val, hB_val, hpow] at hmul1
        have hfac : s * (2 : ℤ) ^ a * (PowerSeries.coeff 1 B +
            PowerSeries.coeff 1 A * (2 : ℤ) ^ (b - a)) = 0 := by linarith
        have hs2a_ne : s * (2 : ℤ) ^ a ≠ 0 := by
          rcases hs with rfl | rfl <;> positivity
        have hsum0 : PowerSeries.coeff 1 B + PowerSeries.coeff 1 A * (2 : ℤ) ^ (b - a) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left hs2a_ne
        have h2d : (2 : ℤ) ∣ (2 : ℤ) ^ (b - a) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2d
        refine ⟨-(PowerSeries.coeff 1 A * t), ?_⟩
        rw [ht] at hsum0; linarith
      obtain ⟨tA, htA⟩ := h2A
      obtain ⟨tB, htB⟩ := h2B
      obtain ⟨tB1, htB1⟩ := h2B1
      rw [htA, htB, htB1] at hmul2
      have h2eq : 2 * (tA * PowerSeries.coeff 2 B + PowerSeries.coeff 1 A * tB1 +
          PowerSeries.coeff 2 A * tB) = 1 := by linarith
      omega
    · subst hab
      rw [hA_val, hB_val] at hmul1
      have hfac : s * (2 : ℤ) ^ a * (PowerSeries.coeff 1 B + PowerSeries.coeff 1 A) = 0 := by
        linarith
      have hs2a_ne : s * (2 : ℤ) ^ a ≠ 0 := by
        rcases hs with rfl | rfl <;> positivity
      have hB1_eq : PowerSeries.coeff 1 B = -PowerSeries.coeff 1 A := by
        have := (mul_eq_zero.mp hfac).resolve_left hs2a_ne
        linarith
      by_cases ha2 : 2 ≤ a
      · have h4A : (4 : ℤ) ∣ PowerSeries.coeff 0 A := by
          rw [hA_val]
          have hpow : (2 : ℤ) ^ a = (2 : ℤ) ^ 2 * (2 : ℤ) ^ (a - 2) := by
            rw [← pow_add, Nat.add_sub_cancel' ha2]
          refine ⟨s * (2 : ℤ) ^ (a - 2), ?_⟩
          rw [hpow]; ring
        have h4B : (4 : ℤ) ∣ PowerSeries.coeff 0 B := by
          rw [hB_val, ← hA_val]; exact h4A
        obtain ⟨tA, htA⟩ := h4A
        obtain ⟨tB, htB⟩ := h4B
        rw [htA, htB, hB1_eq] at hmul2
        have hsq_mod : (PowerSeries.coeff 1 A * PowerSeries.coeff 1 A) % 4 = 0 ∨
            (PowerSeries.coeff 1 A * PowerSeries.coeff 1 A) % 4 = 1 := by
          have hmod4 : PowerSeries.coeff 1 A % 4 = 0 ∨ PowerSeries.coeff 1 A % 4 = 1 ∨
              PowerSeries.coeff 1 A % 4 = 2 ∨ PowerSeries.coeff 1 A % 4 = 3 := by omega
          rcases hmod4 with h | h | h | h
          · left; rw [Int.mul_emod, h]; norm_num
          · right; rw [Int.mul_emod, h]; norm_num
          · left; rw [Int.mul_emod, h]; norm_num
          · right; rw [Int.mul_emod, h]; norm_num
        have h4eq : 4 * (tA * PowerSeries.coeff 2 B + PowerSeries.coeff 2 A * tB) -
            PowerSeries.coeff 1 A * PowerSeries.coeff 1 A = 1 := by linarith
        omega
      · have ha1 : a = 1 := by omega
        subst ha1
        rw [hA_val, hB_val, hB1_eq] at hmul2 hmul3
        simp only [pow_one] at hmul2 hmul3
        have hA1_odd : PowerSeries.coeff 1 A % 2 = 1 := by
          by_contra hev
          have h0' : PowerSeries.coeff 1 A % 2 = 0 := by omega
          have h2d : (2 : ℤ) ∣ PowerSeries.coeff 1 A := Int.dvd_of_emod_eq_zero h0'
          obtain ⟨t, ht⟩ := h2d
          rw [ht] at hmul2
          have h2eq : 2 * (s * PowerSeries.coeff 2 B - 2 * t * t + PowerSeries.coeff 2 A * s) = 1 := by
            linarith
          omega
        have hA1_sq : (PowerSeries.coeff 1 A * PowerSeries.coeff 1 A) % 4 = 1 := by
          have hmod4 : PowerSeries.coeff 1 A % 4 = 1 ∨ PowerSeries.coeff 1 A % 4 = 3 := by omega
          rcases hmod4 with h | h
          · rw [Int.mul_emod, h]; norm_num
          · rw [Int.mul_emod, h]; norm_num
        have h2sum : s * 2 * (PowerSeries.coeff 2 B + PowerSeries.coeff 2 A) -
            PowerSeries.coeff 1 A * PowerSeries.coeff 1 A = 1 := by linarith
        have hsum2_odd : (PowerSeries.coeff 2 B + PowerSeries.coeff 2 A) % 2 = 1 := by
          rcases hs with rfl | rfl <;> omega
        have hdiff2_odd : (PowerSeries.coeff 2 B - PowerSeries.coeff 2 A) % 2 = 1 := by omega
        have hprod_odd : (PowerSeries.coeff 1 A * (PowerSeries.coeff 2 B - PowerSeries.coeff 2 A)) % 2 = 1 := by
          rw [Int.mul_emod, hA1_odd, hdiff2_odd]; norm_num
        have hmul3' : s * 2 * (PowerSeries.coeff 3 B + PowerSeries.coeff 3 A) +
            PowerSeries.coeff 1 A * (PowerSeries.coeff 2 B - PowerSeries.coeff 2 A) = 0 := by
          linarith
        rcases hs with rfl | rfl <;> omega
    · have h2A1 : (2 : ℤ) ∣ PowerSeries.coeff 1 A := by
        have hpow : (2 : ℤ) ^ a = (2 : ℤ) ^ b * (2 : ℤ) ^ (a - b) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hba)]
        rw [hA_val, hB_val, hpow] at hmul1
        have hfac : s * (2 : ℤ) ^ b * (PowerSeries.coeff 1 B * (2 : ℤ) ^ (a - b) +
            PowerSeries.coeff 1 A) = 0 := by linarith
        have hs2b_ne : s * (2 : ℤ) ^ b ≠ 0 := by
          rcases hs with rfl | rfl <;> positivity
        have hsum0 : PowerSeries.coeff 1 B * (2 : ℤ) ^ (a - b) + PowerSeries.coeff 1 A = 0 :=
          (mul_eq_zero.mp hfac).resolve_left hs2b_ne
        have h2d : (2 : ℤ) ∣ (2 : ℤ) ^ (a - b) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2d
        refine ⟨-(PowerSeries.coeff 1 B * t), ?_⟩
        rw [ht] at hsum0; linarith
      obtain ⟨tA, htA⟩ := h2A
      obtain ⟨tB, htB⟩ := h2B
      obtain ⟨tA1, htA1⟩ := h2A1
      rw [htA, htB, htA1] at hmul2
      have h2eq : 2 * (tA * PowerSeries.coeff 2 B + tA1 * PowerSeries.coeff 1 B +
          PowerSeries.coeff 2 A * tB) = 1 := by linarith
      omega

private lemma irred_two_pow_special (g : PowerSeries ℤ) (k : ℕ) (hk : 2 ≤ k)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h0 : PowerSeries.coeff 0 g = ε * (2 : ℤ) ^ k)
    (h1 : PowerSeries.coeff 1 g = 0)
    (h2 : PowerSeries.coeff 2 g = ε)
    (h3 : PowerSeries.coeff 3 g = 0) :
    Irreducible g := by
  rcases hε with rfl | rfl
  · exact irred_two_pow_pos_special g k hk (by simpa using h0) h1 h2 h3
  · have hneg : Irreducible (-g) := by
      apply irred_two_pow_pos_special (-g) k hk
      · rw [map_neg, h0]; ring
      · rw [map_neg, h1]; ring
      · rw [map_neg, h2]; ring
      · rw [map_neg, h3]; ring
    refine ⟨?_, ?_⟩
    · intro hu
      apply hneg.not_isUnit
      rw [ps_isUnit_iff, map_neg]
      rw [ps_isUnit_iff] at hu
      omega
    · intro A B hAB
      have hAB' : -g = (-A) * B := by rw [hAB]; ring
      rcases hneg.isUnit_or_isUnit hAB' with hAu | hBu
      · left
        rw [ps_isUnit_iff]
        rw [ps_isUnit_iff, map_neg] at hAu
        omega
      · exact Or.inr hBu

private lemma exists_split_from_sum_prime_pows (f : PowerSeries ℤ)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (ε δ : ℤ) (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hf0 : PowerSeries.coeff 0 f = ε * (p : ℤ) ^ k + δ * (q : ℤ) ^ l) :
    ∃ g h : PowerSeries ℤ, Irreducible g ∧ Irreducible h ∧ f = g + h := by
  by_cases hboth2 : p = 2 ∧ q = 2 ∧ PowerSeries.coeff 1 f % 2 = 1
  · rcases hboth2 with ⟨rfl, rfl, hf1_odd⟩
    let g : PowerSeries ℤ := PowerSeries.mk (fun n =>
      if n = 0 then ε * (2 : ℤ) ^ k
      else if n = 2 then ε
      else 0)
    let h : PowerSeries ℤ := f - g
    refine ⟨g, h, ?_, ?_, by ring⟩
    · by_cases hk1 : k = 1
      · subst hk1
        apply irred_of_prime_const g 2 Nat.prime_two ε hε
        simp [g]
      · apply irred_two_pow_special g k (by omega) ε hε
        · simp [g]
        · simp [g]
        · simp [g]
        · simp [g]
    · apply irred_of_prime_pow_not_dvd h 2 l Nat.prime_two hl δ hδ
      · rw [show h = f - g from rfl, map_sub, hf0, PowerSeries.coeff_mk]
        simp
      · simp only [h, g, map_sub, PowerSeries.coeff_mk]
        norm_num
        omega
  · have hchoose_g1 : ∃ g1 : ℤ, ¬ ((p : ℤ) ∣ g1) ∧ ¬ ((q : ℤ) ∣ (PowerSeries.coeff 1 f - g1)) := by
      by_cases hp2 : p = 2
      · subst hp2
        by_cases hq2 : q = 2
        · subst hq2
          have hf1_ev : PowerSeries.coeff 1 f % 2 = 0 := by
            by_contra hne
            exact hboth2 ⟨rfl, rfl, by omega⟩
          refine ⟨1, by omega, by omega⟩
        · have hq3 : 3 ≤ q := by have := hq.two_le; omega
          by_cases hq_dvd : (q : ℤ) ∣ (PowerSeries.coeff 1 f - 1)
          · refine ⟨-1, by omega, ?_⟩
            intro hq_dvd2
            have h2 : (q : ℤ) ∣ 2 := by
              have : (2 : ℤ) = (PowerSeries.coeff 1 f - (-1)) - (PowerSeries.coeff 1 f - 1) := by ring
              rw [this]
              exact dvd_sub hq_dvd2 hq_dvd
            have := Int.le_of_dvd (by norm_num) h2
            omega
          · exact ⟨1, by omega, hq_dvd⟩
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        by_cases hp_dvd : (p : ℤ) ∣ (PowerSeries.coeff 1 f - 1)
        · refine ⟨PowerSeries.coeff 1 f + 1, ?_, ?_⟩
          · intro hp_dvd2
            have h2 : (p : ℤ) ∣ 2 := by
              have : (2 : ℤ) = (PowerSeries.coeff 1 f + 1) - (PowerSeries.coeff 1 f - 1) := by ring
              rw [this]
              exact dvd_sub hp_dvd2 hp_dvd
            have := Int.le_of_dvd (by norm_num) h2
            omega
          · have : PowerSeries.coeff 1 f - (PowerSeries.coeff 1 f + 1) = -1 := by ring
            rw [this]
            intro hd
            have := Int.le_of_dvd (by norm_num) (dvd_neg.mp hd)
            have := hq.two_le
            omega
        · refine ⟨PowerSeries.coeff 1 f - 1, hp_dvd, ?_⟩
          have : PowerSeries.coeff 1 f - (PowerSeries.coeff 1 f - 1) = 1 := by ring
          rw [this]
          intro hd
          have := Int.le_of_dvd (by norm_num) hd
          have := hq.two_le
          omega
    obtain ⟨g1, hpg1, hqh1⟩ := hchoose_g1
    let g : PowerSeries ℤ := PowerSeries.mk (fun n =>
      if n = 0 then ε * (p : ℤ) ^ k
      else if n = 1 then g1
      else 0)
    let h : PowerSeries ℤ := f - g
    refine ⟨g, h, ?_, ?_, by ring⟩
    · apply irred_of_prime_pow_not_dvd g p k hp hk ε hε
      · simp [g]
      · simpa [g] using hpg1
    · apply irred_of_prime_pow_not_dvd h q l hq hl δ hδ
      · rw [show h = f - g from rfl, map_sub, hf0, PowerSeries.coeff_mk]
        simp
      · simpa [h, g] using hqh1

theorem Conjectures.Goldbach.PowerSeriesTwoIrreduciblesIff : (by
    classical
    exact ∀ f : PowerSeries ℤ,
      (∃ g h : PowerSeries ℤ, Irreducible g ∧ Irreducible h ∧ f = g + h) ↔
      ((∃ p q : ℕ, Prime p ∧ Prime q ∧ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧
          ∃ ε δ : ℤ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
            PowerSeries.coeff 0 f = ε * (p : ℤ) ^ k + δ * (q : ℤ) ^ l) ∨
        (∃ p : ℕ, Prime p ∧ ∃ k : ℕ, 0 < k ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          PowerSeries.coeff 0 f = ε * (p : ℤ) ^ k))) := by
  intro f
  constructor
  · rintro ⟨g, h, hg, hh, rfl⟩
    rw [map_add]
    by_cases hg0 : PowerSeries.coeff 0 g = 0
    · by_cases hh0 : PowerSeries.coeff 0 h = 0
      · left
        refine ⟨2, 2, Nat.prime_iff.mp Nat.prime_two, Nat.prime_iff.mp Nat.prime_two,
          1, 1, one_pos, one_pos, 1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
        rw [hg0, hh0]; norm_num
      · right
        obtain ⟨q, hq, l, hl, δ, hδ, hq0⟩ := irred_const_prime_pow h hh hh0
        refine ⟨q, hq, l, hl, δ, hδ, ?_⟩
        rw [hg0, zero_add, hq0]
    · by_cases hh0 : PowerSeries.coeff 0 h = 0
      · right
        obtain ⟨p, hp, k, hk, ε, hε, hp0⟩ := irred_const_prime_pow g hg hg0
        refine ⟨p, hp, k, hk, ε, hε, ?_⟩
        rw [hh0, add_zero, hp0]
      · left
        obtain ⟨p, hp, k, hk, ε, hε, hp0⟩ := irred_const_prime_pow g hg hg0
        obtain ⟨q, hq, l, hl, δ, hδ, hq0⟩ := irred_const_prime_pow h hh hh0
        exact ⟨p, q, hp, hq, k, l, hk, hl, ε, δ, hε, hδ, by rw [hp0, hq0]⟩
  · rintro (⟨p, q, hp, hq, k, l, hk, hl, ε, δ, hε, hδ, hf0⟩ | ⟨p, hp, k, hk, ε, hε, hf0⟩)
    · exact exists_split_from_sum_prime_pows f p q (Nat.prime_iff.mpr hp) (Nat.prime_iff.mpr hq)
        k l hk hl ε δ hε hδ hf0
    · have hp_nat : p.Prime := Nat.prime_iff.mpr hp
      by_cases hk1 : k = 1
      · subst hk1
        let h : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 1 then 1 else 0)
        let g : PowerSeries ℤ := f - h
        refine ⟨g, h, ?_, ?_, by ring⟩
        · apply irred_of_prime_const g p hp_nat ε hε
          rw [show g = f - h from rfl, map_sub, hf0, PowerSeries.coeff_mk]
          simp
        · apply irred_of_zero_pm_one h
          · simp [h]
          · left; simp [h]
      · by_cases hp2 : p = 2
        · subst hp2
          have hf0' : PowerSeries.coeff 0 f = ε * (2 : ℤ) ^ (k - 1) + ε * (2 : ℤ) ^ (k - 1) := by
            rw [hf0]
            have hpow : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1) * 2 := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            push_cast
            rw [hpow]
            ring
          exact exists_split_from_sum_prime_pows f 2 2 Nat.prime_two Nat.prime_two
            (k - 1) (k - 1) (by omega) (by omega) ε ε hε hε hf0'
        · have hp3 : 3 ≤ p := by have := hp_nat.two_le; omega
          have hchoose : ∃ h1 : ℤ, (h1 = 1 ∨ h1 = -1) ∧ ¬ ((p : ℤ) ∣ (PowerSeries.coeff 1 f - h1)) := by
            by_cases hd : (p : ℤ) ∣ (PowerSeries.coeff 1 f - 1)
            · refine ⟨-1, Or.inr rfl, ?_⟩
              intro hd2
              have h2 : (p : ℤ) ∣ 2 := by
                have : (2 : ℤ) = (PowerSeries.coeff 1 f - (-1)) - (PowerSeries.coeff 1 f - 1) := by ring
                rw [this]
                exact dvd_sub hd2 hd
              have := Int.le_of_dvd (by norm_num) h2
              omega
            · exact ⟨1, Or.inl rfl, hd⟩
          obtain ⟨h1, hh1, hndvd⟩ := hchoose
          let h : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 1 then h1 else 0)
          let g : PowerSeries ℤ := f - h
          refine ⟨g, h, ?_, ?_, by ring⟩
          · apply irred_of_prime_pow_not_dvd g p k hp_nat hk ε hε
            · rw [show g = f - h from rfl, map_sub, hf0, PowerSeries.coeff_mk]
              simp
            · simpa [g, h] using hndvd
          · apply irred_of_zero_pm_one h
            · simp [h]
            · simpa [h] using hh1
