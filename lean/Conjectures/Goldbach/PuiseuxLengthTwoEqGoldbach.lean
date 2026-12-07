import Mathlib

theorem Conjectures.Goldbach.PuiseuxLengthTwoEqGoldbach : (by
    classical
    exact ∀ n : ℕ,
      (∃ (m : ℕ) (a p : ℕ → ℕ),
        (∀ i < m, Prime (p i) ∧ 0 < a i) ∧
        (∀ i j, i < m → j < m → i ≠ j → p i ≠ p j) ∧
        (∑ i ∈ Finset.range m, (a i : ℚ) / (p i : ℚ)) = 2 ∧
        n = ∑ i ∈ Finset.range m, a i) ↔
      (∃ q r : ℕ, Prime q ∧ Prime r ∧ n = q + r)) := by
  intro n
  constructor
  · rintro ⟨m, a, p, hpa, hdist, hsumQ, rfl⟩
    let P : ℕ := ∏ j ∈ Finset.range m, p j
    let Q : ℕ → ℕ := fun i => ∏ j ∈ (Finset.range m).erase i, p j
    have hPQ : ∀ i ∈ Finset.range m, P = p i * Q i := by
      intro i hi
      exact (Finset.mul_prod_erase (Finset.range m) p hi).symm
    have hEqQ : (2 * P : ℕ) = ∑ i ∈ Finset.range m, (a i * Q i : ℕ) := by
      have hmulQ : ((2 * P : ℕ) : ℚ) =
          (∑ i ∈ Finset.range m, (a i : ℚ) / (p i : ℚ)) * (P : ℚ) := by
        rw [hsumQ]
        push_cast
        ring
      rw [Finset.sum_mul] at hmulQ
      have hterm : ∑ i ∈ Finset.range m, ((a i : ℚ) / (p i : ℚ)) * (P : ℚ) =
          ∑ i ∈ Finset.range m, ((a i * Q i : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpi0 : (p i : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.prime_iff.mpr (hpa i (Finset.mem_range.mp hi)).1).ne_zero
        have hPeq : (P : ℚ) = (p i : ℚ) * (Q i : ℚ) := by
          exact_mod_cast hPQ i hi
        rw [hPeq]
        push_cast
        field_simp [hpi0]
      rw [hterm] at hmulQ
      norm_cast at hmulQ
    have hdvd : ∀ i < m, p i ∣ a i := by
      intro i hi_lt
      have hi : i ∈ Finset.range m := Finset.mem_range.mpr hi_lt
      have hdvd_lhs : p i ∣ 2 * P := by
        rw [hPQ i hi]
        exact ⟨2 * Q i, by ring⟩
      have hsplit : ∑ k ∈ Finset.range m, a k * Q k =
          a i * Q i + ∑ k ∈ (Finset.range m).erase i, a k * Q k :=
        (Finset.add_sum_erase (Finset.range m) (fun k => a k * Q k) hi).symm
      have hdvd_rest : p i ∣ ∑ k ∈ (Finset.range m).erase i, a k * Q k := by
        refine Finset.dvd_sum fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hik : i ∈ (Finset.range m).erase k := Finset.mem_erase.mpr ⟨hki.symm, hi⟩
        have hpi_Qk : p i ∣ Q k := Finset.dvd_prod_of_mem p hik
        exact dvd_mul_of_dvd_right hpi_Qk (a k)
      have hdvd_aiQ : p i ∣ a i * Q i := by
        have hsum_dvd : p i ∣ a i * Q i + ∑ k ∈ (Finset.range m).erase i, a k * Q k := by
          rw [← hsplit, ← hEqQ]
          exact hdvd_lhs
        exact (Nat.dvd_add_left hdvd_rest).mp hsum_dvd
      have hcop : Nat.Coprime (p i) (Q i) := by
        refine Nat.Coprime.prod_right fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        have hpi : Nat.Prime (p i) := Nat.prime_iff.mpr (hpa i hi_lt).1
        have hpj : Nat.Prime (p j) := Nat.prime_iff.mpr (hpa j hj_lt).1
        have hne : p i ≠ p j := hdist i j hi_lt hj_lt hji.symm
        exact (Nat.coprime_primes hpi hpj).mpr hne
      exact hcop.dvd_of_dvd_mul_right hdvd_aiQ
    let b : ℕ → ℕ := fun i => a i / p i
    have ha_eq : ∀ i < m, a i = p i * b i := fun i hi =>
      (Nat.mul_div_cancel' (hdvd i hi)).symm
    have hb_pos : ∀ i < m, 1 ≤ b i := by
      intro i hi
      by_contra h0
      have hb0 : b i = 0 := by omega
      have ha0 := ha_eq i hi
      rw [hb0, mul_zero] at ha0
      have hpos := (hpa i hi).2
      omega
    have hsum_bQ : ((∑ i ∈ Finset.range m, b i : ℕ) : ℚ) = 2 := by
      push_cast
      rw [← hsumQ]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hpi0 : (p i : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.prime_iff.mpr (hpa i hi_lt).1).ne_zero
      rw [ha_eq i hi_lt]
      push_cast
      field_simp [hpi0]
    have hsum_b : ∑ i ∈ Finset.range m, b i = 2 := by
      norm_cast at hsum_bQ
    have hm_le : m ≤ 2 := by
      calc
        m = ∑ _i ∈ Finset.range m, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range m, b i := Finset.sum_le_sum fun i hi =>
            hb_pos i (Finset.mem_range.mp hi)
        _ = 2 := hsum_b
    rcases m with _ | _ | _ | m
    · simp at hsum_b
    · simp at hsum_b
      have hp0 : Prime (p 0) := (hpa 0 (by decide)).1
      have ha0 : a 0 = p 0 * 2 := by
        have := ha_eq 0 (by decide)
        rwa [hsum_b] at this
      refine ⟨p 0, p 0, hp0, hp0, ?_⟩
      simp [ha0]
      ring
    · rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum_b
      have hb0_ge : 1 ≤ b 0 := hb_pos 0 (by decide)
      have hb1_ge : 1 ≤ b 1 := hb_pos 1 (by decide)
      have hb0 : b 0 = 1 := by omega
      have hb1 : b 1 = 1 := by omega
      have ha0 : a 0 = p 0 := by simpa [hb0] using ha_eq 0 (by decide)
      have ha1 : a 1 = p 1 := by simpa [hb1] using ha_eq 1 (by decide)
      refine ⟨p 0, p 1, (hpa 0 (by decide)).1, (hpa 1 (by decide)).1, ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_one, ha0, ha1]
    · omega
  · rintro ⟨q, r, hq, hr, rfl⟩
    have hqnat : Nat.Prime q := Nat.prime_iff.mpr hq
    have hrnat : Nat.Prime r := Nat.prime_iff.mpr hr
    by_cases hqr : q = r
    · refine ⟨1, fun _ => 2 * q, fun _ => q, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact ⟨hq, Nat.mul_pos (by decide) hqnat.pos⟩
      · intro i j hi hj hij
        omega
      · simp
        have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqnat.ne_zero
        field_simp [hq0]
      · simp [hqr]
        ring
    · refine ⟨2, fun i => if i = 0 then q else r, fun i => if i = 0 then q else r,
        ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff.mp hi with hi1
        rcases i with _ | i
        · exact ⟨hq, hqnat.pos⟩
        · have : i = 0 := by omega
          subst this
          exact ⟨hr, hrnat.pos⟩
      · intro i j hi hj hij
        rcases i with _ | i <;> rcases j with _ | j
        · exact absurd rfl hij
        · have : j = 0 := by omega
          subst this
          simpa using hqr
        · have : i = 0 := by omega
          subst this
          simpa using Ne.symm hqr
        · omega
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
        have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqnat.ne_zero
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hrnat.ne_zero
        rw [div_self hq0, div_self hr0]
        norm_num
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
