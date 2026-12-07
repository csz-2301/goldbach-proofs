import Mathlib

private lemma exists_prime_not_mem {S : Set ℤ} (h1 : (1 : ℤ) ∈ S)
    (hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) :
    ∀ n : ℕ, 2 ≤ n → (n : ℤ) ∉ S → ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∉ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2 hnS
    by_cases hp : n.Prime
    · exact ⟨n, hp, hnS⟩
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      by_cases hqS : (q : ℤ) ∈ S
      · set m := n / q
        have hqm : q * m = n := Nat.mul_div_cancel' hqn
        have hq_lt : q < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqn) (fun h => hp (h ▸ hq))
        have hm_ge2 : 2 ≤ m := by
          by_contra hm_lt
          have hle : m ≤ 1 := by omega
          have h1 : q * m ≤ q * 1 := Nat.mul_le_mul_left q hle
          omega
        have hm_lt : m < n := Nat.div_lt_self (by omega) hq.one_lt
        have hm_notS : (m : ℤ) ∉ S := by
          intro hmS
          have : (n : ℤ) = (q : ℤ) * (m : ℤ) := by exact_mod_cast hqm.symm
          exact hnS (this ▸ hmul _ hqS _ hmS)
        exact ih m hm_lt hm_ge2 hm_notS
      · exact ⟨q, hq, hqS⟩

private lemma exists_zpow_bracket {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    ∃ e : ℤ, b ^ e < x ∧ x ≤ b ^ (e + 1) := by
  have hb_pos : 0 < b := by linarith
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * (b - 1) ≤ b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : 0 < b - 1 := by linarith
      have h1 : 1 + ((k + 1 : ℕ) : ℝ) * (b - 1) ≤ (1 + (k : ℝ) * (b - 1)) * b := by
        push_cast
        have hkn : (0 : ℝ) ≤ (k : ℝ) * (b - 1) ^ 2 := by positivity
        nlinarith
      calc 1 + ((k + 1 : ℕ) : ℝ) * (b - 1)
          ≤ (1 + (k : ℝ) * (b - 1)) * b := h1
        _ ≤ b ^ k * b := mul_le_mul_of_nonneg_right ih (le_of_lt hb_pos)
        _ = b ^ (k + 1) := by rw [pow_succ]
  have hgt : ∀ y : ℝ, ∃ k : ℕ, y < b ^ k := by
    intro y
    obtain ⟨k, hk⟩ := exists_nat_gt ((y - 1) / (b - 1))
    refine ⟨k, ?_⟩
    have hd : 0 < b - 1 := by linarith
    have h1 : y - 1 < (k : ℝ) * (b - 1) := (div_lt_iff₀ hd).mp hk
    linarith [hbern k]
  obtain ⟨K, hK⟩ := hgt x
  obtain ⟨M, hM⟩ := hgt x⁻¹
  have hM_lt : b ^ (-(M : ℤ)) < x := by
    rw [zpow_neg, zpow_natCast]
    have hbM_pos : 0 < b ^ M := pow_pos hb_pos M
    exact (inv_lt_comm₀ hbM_pos hx).mpr hM
  classical
  let P : ℕ → Prop := fun n => x ≤ b ^ ((n : ℤ) - (M : ℤ))
  have hPKM : P (K + M) := by
    show x ≤ b ^ (((K + M : ℕ) : ℤ) - (M : ℤ))
    have heq : ((K + M : ℕ) : ℤ) - (M : ℤ) = (K : ℤ) := by push_cast; ring
    rw [heq, zpow_natCast]
    exact le_of_lt hK
  let n0 : ℕ := Nat.find ⟨K + M, hPKM⟩
  have hn0 : P n0 := Nat.find_spec ⟨K + M, hPKM⟩
  have hn0_ne0 : n0 ≠ 0 := by
    intro h0
    have hP0 : x ≤ b ^ (-(M : ℤ)) := by
      have : P 0 := h0 ▸ hn0
      simpa [P] using this
    linarith
  have hpred : ¬ P (n0 - 1) := Nat.find_min ⟨K + M, hPKM⟩ (Nat.sub_lt (Nat.pos_of_ne_zero hn0_ne0) one_pos)
  refine ⟨((n0 - 1 : ℕ) : ℤ) - (M : ℤ), ?_, ?_⟩
  · exact lt_of_not_ge hpred
  · have heq : ((n0 - 1 : ℕ) : ℤ) - (M : ℤ) + 1 = (n0 : ℤ) - (M : ℤ) := by
      have : (n0 - 1 : ℕ) + 1 = n0 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0_ne0)
      omega
    rw [heq]
    exact hn0

theorem Conjectures.Goldbach.LocalizationSeries : (by
    classical
    exact ∀ (S : Set ℤ), 1 ∈ S → -1 ∈ S → 0 ∉ S →
      (∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) →
      (∃ s ∈ S, 1 < s) →
      (∃ n : ℕ, 2 ≤ n ∧ (n : ℤ) ∉ S) →
      ∀ v : ℝ, ∃ (s' s : ℕ → ℤ) (p : ℕ → ℕ),
        (∀ i, s' i ∈ S ∧ s i ∈ S ∧ Prime (p i) ∧ (p i : ℤ) ∉ S) ∧
        (∑' i, ((s' i : ℝ) * (p i : ℝ)) / (s i : ℝ)) = v) := by
  classical
  intro S h1S hneg1S _ hmulS ⟨s0, hs0S, hs0_gt1⟩ ⟨n, hn2, hnNotS⟩ v
  obtain ⟨p, hp, hpNotS⟩ := exists_prime_not_mem h1S hmulS n hn2 hnNotS
  have hp_prime : Prime p := Nat.prime_iff.mp hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hs0_ge2 : (2 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ s0 by omega)
  have hs0_gt1_r : (1 : ℝ) < (s0 : ℝ) := by linarith
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := by linarith
  have hpowS : ∀ k : ℕ, s0 ^ k ∈ S := by
    intro k
    induction k with
    | zero => simpa using h1S
    | succ k ih =>
      rw [pow_succ]
      exact hmulS _ ih _ hs0S
  have hnegS : ∀ u ∈ S, -u ∈ S := by
    intro u hu
    have : -u = (-1) * u := by ring
    exact this ▸ hmulS _ hneg1S _ hu
  let q : ℝ := 1 - 1 / (s0 : ℝ)
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    have : 1 / (s0 : ℝ) ≤ 1 := (div_le_one hs0_pos).mpr (le_of_lt hs0_gt1_r)
    linarith
  have hq_lt1 : q < 1 := by
    dsimp [q]
    have : 0 < 1 / (s0 : ℝ) := by positivity
    linarith
  have hstep_ex : ∀ r : ℝ, r ≠ 0 →
      ∃ ab : ℤ × ℤ, ab.1 ∈ S ∧ ab.2 ∈ S ∧
        let t : ℝ := ((ab.1 : ℝ) * (p : ℝ)) / (ab.2 : ℝ)
        r - t ≠ 0 ∧ |r - t| ≤ q * |r| ∧ |t| ≤ |r| := by
    intro r hr
    have hrx : 0 < |r| / (p : ℝ) := div_pos (abs_pos.mpr hr) hp_pos
    obtain ⟨e, he_lt, he_le⟩ := exists_zpow_bracket hs0_gt1_r hrx
    set u : ℝ := (p : ℝ) * (s0 : ℝ) ^ e
    have hu_pos : 0 < u := mul_pos hp_pos (zpow_pos hs0_pos e)
    have hu_lt : u < |r| := by
      have := (lt_div_iff₀ hp_pos).mp he_lt
      linarith
    have hu_ge : |r| / (s0 : ℝ) ≤ u := by
      have h1 : |r| ≤ (s0 : ℝ) ^ (e + 1) * (p : ℝ) := (div_le_iff₀ hp_pos).mp he_le
      rw [zpow_add_one₀ (ne_of_gt hs0_pos)] at h1
      rw [div_le_iff₀ hs0_pos]
      linarith
    let sgn : ℤ := if 0 < r then 1 else -1
    have hsgnS : sgn ∈ S := by
      dsimp [sgn]
      split_ifs <;> assumption
    have hex_ab : ∃ ab : ℤ × ℤ, ab.1 ∈ S ∧ ab.2 ∈ S ∧
        ((ab.1 : ℝ) * (p : ℝ)) / (ab.2 : ℝ) = (sgn : ℝ) * u := by
      by_cases he0 : 0 ≤ e
      · refine ⟨(sgn * s0 ^ e.toNat, 1), hmulS _ hsgnS _ (hpowS e.toNat), h1S, ?_⟩
        have he_eq : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he0
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_one, div_one, u]
        rw [← zpow_natCast (s0 : ℝ) e.toNat, he_eq]
        ring
      · refine ⟨(sgn, s0 ^ (-e).toNat), hsgnS, hpowS (-e).toNat, ?_⟩
        have he_eq : ((-e).toNat : ℤ) = -e := Int.toNat_of_nonneg (by omega)
        simp only [Int.cast_pow, u]
        rw [← zpow_natCast (s0 : ℝ) (-e).toNat, he_eq, zpow_neg, div_eq_mul_inv, inv_inv]
        ring
    obtain ⟨ab, hab1, hab2, hab_eq⟩ := hex_ab
    refine ⟨ab, hab1, hab2, ?_⟩
    dsimp only
    rw [hab_eq]
    by_cases hr_pos : 0 < r
    · have hsgn1 : (sgn : ℝ) = 1 := by simp [sgn, hr_pos]
      rw [hsgn1, one_mul]
      rw [abs_of_pos hr_pos] at hu_lt hu_ge ⊢
      have hsub_pos : 0 < r - u := by linarith
      refine ⟨ne_of_gt hsub_pos, ?_, ?_⟩
      · rw [abs_of_pos hsub_pos]
        dsimp [q]
        have : r / (s0 : ℝ) = 1 / (s0 : ℝ) * r := by ring
        linarith
      · rw [abs_of_pos hu_pos]
        linarith
    · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr_pos) hr
      have hsgnm1 : (sgn : ℝ) = -1 := by simp [sgn, hr_pos]
      rw [hsgnm1, neg_one_mul]
      rw [abs_of_neg hr_neg] at hu_lt hu_ge ⊢
      have hsub_neg : r - -u < 0 := by linarith
      refine ⟨ne_of_lt hsub_neg, ?_, ?_⟩
      · rw [abs_of_neg hsub_neg]
        dsimp [q]
        have : -r / (s0 : ℝ) = 1 / (s0 : ℝ) * (-r) := by ring
        linarith
      · rw [abs_neg, abs_of_pos hu_pos]
        linarith
  let stepAB : { r : ℝ // r ≠ 0 } → ℤ × ℤ := fun r => Classical.choose (hstep_ex r.1 r.2)
  have hstep_spec : ∀ r : { r : ℝ // r ≠ 0 },
      (stepAB r).1 ∈ S ∧ (stepAB r).2 ∈ S ∧
        let t : ℝ := (((stepAB r).1 : ℝ) * (p : ℝ)) / ((stepAB r).2 : ℝ)
        r.1 - t ≠ 0 ∧ |r.1 - t| ≤ q * |r.1| ∧ |t| ≤ |r.1| :=
    fun r => Classical.choose_spec (hstep_ex r.1 r.2)
  let a0 : ℤ := if 0 < v then -1 else 1
  let b0 : ℤ := 1
  have ha0S : a0 ∈ S := by dsimp [a0]; split_ifs <;> assumption
  let t0 : ℝ := ((a0 : ℝ) * (p : ℝ)) / (b0 : ℝ)
  have hr1_ne : v - t0 ≠ 0 := by
    dsimp [t0, a0, b0]
    split_ifs with hv
    · simp only [Int.cast_neg, Int.cast_one, div_one]; linarith
    · simp only [Int.cast_one, one_mul, div_one]; linarith
  let state : ℕ → { r : ℝ // r ≠ 0 } :=
    Nat.rec ⟨v - t0, hr1_ne⟩ (fun _ r =>
      ⟨r.1 - (((stepAB r).1 : ℝ) * (p : ℝ)) / ((stepAB r).2 : ℝ), (hstep_spec r).2.2.1⟩)
  let s' : ℕ → ℤ := fun i =>
    match i with
    | 0 => a0
    | k + 1 => (stepAB (state k)).1
  let s : ℕ → ℤ := fun i =>
    match i with
    | 0 => b0
    | k + 1 => (stepAB (state k)).2
  let f : ℕ → ℝ := fun i => ((s' i : ℝ) * (p : ℝ)) / (s i : ℝ)
  refine ⟨s', s, fun _ => p, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact ⟨ha0S, h1S, hp_prime, hpNotS⟩
    | succ k => exact ⟨(hstep_spec (state k)).1, (hstep_spec (state k)).2.1, hp_prime, hpNotS⟩
  · have hpartial : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), f i = v - (state k).1 := by
      intro k
      induction k with
      | zero =>
        simp [f, s', s, state, t0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change (v - (state k).1) + f (k + 1) = v - ((state k).1 - f (k + 1))
        ring
    have hres_bnd : ∀ k : ℕ, |(state k).1| ≤ q ^ k * |v - t0| := by
      intro k
      induction k with
      | zero => simp [state]
      | succ k ih =>
        have hstep := (hstep_spec (state k)).2.2.2.1
        calc |(state (k + 1)).1|
            ≤ q * |(state k).1| := hstep
          _ ≤ q * (q ^ k * |v - t0|) := mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = q ^ (k + 1) * |v - t0| := by rw [pow_succ]; ring
    have htail_summable : Summable (fun k => f (k + 1)) := by
      refine Summable.of_norm_bounded (g := fun k => q ^ k * |v - t0|) ?_ ?_
      · exact (summable_geometric_of_lt_one hq_nonneg hq_lt1).mul_right |v - t0|
      · intro k
        rw [Real.norm_eq_abs]
        exact le_trans (hstep_spec (state k)).2.2.2.2 (hres_bnd k)
    have hf_summable : Summable f := (summable_nat_add_iff 1).mp htail_summable
    have hlim_tsum : Filter.Tendsto (fun k => ∑ i ∈ Finset.range (k + 1), f i)
        Filter.atTop (nhds (∑' i, f i)) :=
      hf_summable.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hres_zero : Filter.Tendsto (fun k => (state k).1) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun k => q ^ k * |v - t0|) ?_ ?_
      · intro k
        rw [Real.norm_eq_abs]
        exact hres_bnd k
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).mul_const |v - t0|
    have hlim_v : Filter.Tendsto (fun k => ∑ i ∈ Finset.range (k + 1), f i)
        Filter.atTop (nhds v) := by
      have heq : (fun k => ∑ i ∈ Finset.range (k + 1), f i) = fun k => v - (state k).1 :=
        funext hpartial
      rw [heq]
      simpa using tendsto_const_nhds.sub hres_zero
    exact tendsto_nhds_unique hlim_tsum hlim_v
