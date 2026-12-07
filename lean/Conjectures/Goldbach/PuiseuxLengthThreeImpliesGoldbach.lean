import Mathlib

private lemma puiseux_prime_dvd_coeff (m k : ℕ) (a p : ℕ → ℕ)
    (hp : ∀ i < m, (p i).Prime)
    (hdist : ∀ i j, i < m → j < m → i ≠ j → p i ≠ p j)
    (hsum : (∑ i ∈ Finset.range m, (a i : ℚ) / (p i : ℚ)) = (k : ℚ)) :
    ∀ i < m, p i ∣ a i := by
  set P : ℕ := ∏ l ∈ Finset.range m, p l
  have hmul_q : (∑ j ∈ Finset.range m, (a j : ℚ) / (p j : ℚ)) * (P : ℚ) = (k : ℚ) * (P : ℚ) := by
    rw [hsum]
  rw [Finset.sum_mul] at hmul_q
  have hterm : ∀ j ∈ Finset.range m,
      (a j : ℚ) / (p j : ℚ) * (P : ℚ) =
      ((a j * ∏ l ∈ (Finset.range m).erase j, p l : ℕ) : ℚ) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hpj_ne : (p j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp j hj_lt).ne_zero
    have hP_eq : P = p j * ∏ l ∈ (Finset.range m).erase j, p l :=
      (Finset.mul_prod_erase (Finset.range m) p hj).symm
    rw [hP_eq]
    push_cast
    field_simp [hpj_ne]
  rw [Finset.sum_congr rfl hterm] at hmul_q
  have hnat_eq :
      ∑ j ∈ Finset.range m, a j * ∏ l ∈ (Finset.range m).erase j, p l = k * P := by
    exact_mod_cast hmul_q
  intro i hi
  have hi_mem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  set S := (Finset.range m).erase i
  set Q := ∏ l ∈ S, p l
  have hsplit : a i * Q + ∑ j ∈ S, a j * ∏ l ∈ (Finset.range m).erase j, p l = k * P := by
    rw [← hnat_eq]
    exact Finset.add_sum_erase (Finset.range m)
      (fun j => a j * ∏ l ∈ (Finset.range m).erase j, p l) hi_mem
  have hpi_dvd_P : p i ∣ P := Finset.dvd_prod_of_mem p hi_mem
  have hpi_dvd_rhs : p i ∣ k * P := dvd_mul_of_dvd_right hpi_dvd_P k
  have hpi_dvd_rest : p i ∣ ∑ j ∈ S, a j * ∏ l ∈ (Finset.range m).erase j, p l := by
    apply Finset.dvd_sum
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hi_in : i ∈ (Finset.range m).erase j := Finset.mem_erase.mpr ⟨hji.symm, hi_mem⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p hi_in) (a j)
  have hpi_dvd_prod : p i ∣ a i * Q := by
    have hadd : p i ∣ a i * Q + ∑ j ∈ S, a j * ∏ l ∈ (Finset.range m).erase j, p l := by
      rw [hsplit]
      exact hpi_dvd_rhs
    exact (Nat.dvd_add_left hpi_dvd_rest).mp hadd
  rcases (hp i hi).dvd_mul.mp hpi_dvd_prod with hda | hdQ
  · exact hda
  · exfalso
    have hprod_dvd : ∀ (T : Finset ℕ), p i ∣ ∏ j ∈ T, p j → ∃ j ∈ T, p i ∣ p j := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro h1
        exact absurd (Nat.dvd_one.mp h1) (hp i hi).ne_one
      | @insert x T hx ih =>
        intro hd
        rw [Finset.prod_insert hx] at hd
        rcases (hp i hi).dvd_mul.mp hd with hdx | hdT
        · exact ⟨x, Finset.mem_insert_self x T, hdx⟩
        · obtain ⟨j, hj, hdj⟩ := ih hdT
          exact ⟨j, Finset.mem_insert_of_mem hj, hdj⟩
    obtain ⟨j, hjS, hpipj⟩ := hprod_dvd S hdQ
    have hji : j ≠ i := (Finset.mem_erase.mp hjS).1
    have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_erase.mp hjS).2
    have heq : p i = p j := (Nat.prime_dvd_prime_iff_eq (hp i hi) (hp j hj_lt)).mp hpipj
    exact hdist i j hi hj_lt hji.symm heq

theorem Conjectures.Goldbach.PuiseuxLengthThreeImpliesGoldbach : (by
    classical
    exact (∀ n : ℕ, 6 ≤ n → ∃ (m : ℕ) (a p : ℕ → ℕ),
        (∀ i < m, Prime (p i) ∧ 0 < a i) ∧
        (∀ i j, i < m → j < m → i ≠ j → p i ≠ p j) ∧
        (∑ i ∈ Finset.range m, (a i : ℚ) / (p i : ℚ)) = 3 ∧
        n = ∑ i ∈ Finset.range m, a i) →
      (∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, Prime p ∧ Prime q ∧ m = p + q)) := by
  intro hL3 n hn4 hneven
  obtain ⟨m, a, p, hap, hdist, hsum, hn2⟩ := hL3 (n + 2) (by omega)
  have hp : ∀ i < m, (p i).Prime := fun i hi => Nat.prime_iff.mpr (hap i hi).1
  have hdvd : ∀ i < m, p i ∣ a i :=
    puiseux_prime_dvd_coeff m 3 a p hp hdist (by simpa using hsum)
  let b : ℕ → ℕ := fun i => a i / p i
  have hab : ∀ i < m, a i = p i * b i := fun i hi =>
    (Nat.mul_div_cancel' (hdvd i hi)).symm
  have hb_pos : ∀ i < m, 1 ≤ b i := by
    intro i hi
    by_contra h0
    have hb0 : b i = 0 := by omega
    have ha0 : a i = 0 := by rw [hab i hi, hb0, mul_zero]
    exact absurd ha0 (Nat.ne_of_gt (hap i hi).2)
  have hterm_q : ∀ i ∈ Finset.range m, (a i : ℚ) / (p i : ℚ) = (b i : ℚ) := by
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hpi_ne : (p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i hi_lt).ne_zero
    rw [hab i hi_lt]
    push_cast
    field_simp [hpi_ne]
  rw [Finset.sum_congr rfl hterm_q] at hsum
  have hsum_b : ∑ i ∈ Finset.range m, b i = 3 := by
    exact_mod_cast hsum
  have hm_le : m ≤ 3 := by
    have hle : ∑ _i ∈ Finset.range m, 1 ≤ ∑ i ∈ Finset.range m, b i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hb_pos i (Finset.mem_range.mp hi)
    simpa [hsum_b] using hle
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    subst hm0
    simp at hsum_b
  have hthree : ∃ p1 p2 p3 : ℕ, Prime p1 ∧ Prime p2 ∧ Prime p3 ∧ n + 2 = p1 + p2 + p3 := by
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · simp only [Finset.sum_range_one] at hsum_b hn2
      refine ⟨p 0, p 0, p 0, (hap 0 (by omega)).1, (hap 0 (by omega)).1, (hap 0 (by omega)).1, ?_⟩
      have ha0 : a 0 = p 0 * 3 := by rw [hab 0 (by omega), hsum_b]
      omega
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum_b hn2
      have hb0_ge : 1 ≤ b 0 := hb_pos 0 (by omega)
      have hb1_ge : 1 ≤ b 1 := hb_pos 1 (by omega)
      have hb_cases : (b 0 = 1 ∧ b 1 = 2) ∨ (b 0 = 2 ∧ b 1 = 1) := by omega
      rcases hb_cases with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
      · refine ⟨p 0, p 1, p 1, (hap 0 (by omega)).1, (hap 1 (by omega)).1, (hap 1 (by omega)).1, ?_⟩
        have ha0 : a 0 = p 0 := by rw [hab 0 (by omega), hb0, mul_one]
        have ha1 : a 1 = p 1 * 2 := by rw [hab 1 (by omega), hb1]
        omega
      · refine ⟨p 0, p 0, p 1, (hap 0 (by omega)).1, (hap 0 (by omega)).1, (hap 1 (by omega)).1, ?_⟩
        have ha0 : a 0 = p 0 * 2 := by rw [hab 0 (by omega), hb0]
        have ha1 : a 1 = p 1 := by rw [hab 1 (by omega), hb1, mul_one]
        omega
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum_b hn2
      have hb0_ge : 1 ≤ b 0 := hb_pos 0 (by omega)
      have hb1_ge : 1 ≤ b 1 := hb_pos 1 (by omega)
      have hb2_ge : 1 ≤ b 2 := hb_pos 2 (by omega)
      have hb0 : b 0 = 1 := by omega
      have hb1 : b 1 = 1 := by omega
      have hb2 : b 2 = 1 := by omega
      refine ⟨p 0, p 1, p 2, (hap 0 (by omega)).1, (hap 1 (by omega)).1, (hap 2 (by omega)).1, ?_⟩
      have ha0 : a 0 = p 0 := by rw [hab 0 (by omega), hb0, mul_one]
      have ha1 : a 1 = p 1 := by rw [hab 1 (by omega), hb1, mul_one]
      have ha2 : a 2 = p 2 := by rw [hab 2 (by omega), hb2, mul_one]
      omega
  obtain ⟨p1, p2, p3, hp1, hp2, hp3, hsum3⟩ := hthree
  rcases hneven with ⟨k, hk⟩
  rcases (Nat.prime_iff.mpr hp1).eq_two_or_odd with rfl | h1
  · exact ⟨p2, p3, hp2, hp3, by omega⟩
  · rcases (Nat.prime_iff.mpr hp2).eq_two_or_odd with rfl | h2
    · exact ⟨p1, p3, hp1, hp3, by omega⟩
    · rcases (Nat.prime_iff.mpr hp3).eq_two_or_odd with rfl | h3
      · exact ⟨p1, p2, hp1, hp2, by omega⟩
      · omega
