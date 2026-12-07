import Mathlib

theorem Conjectures.Goldbach.BlueChenDivisorCoeffBound : (by classical exact ∀ d z₀ z₁ K : ℕ, 0 < d → 2 ≤ z₀ → z₀ ≤ z₁ → d < z₀^(K+1) → ∀ a : ℕ → ℝ, ∀ b : ℕ → ℕ → ℝ, (∀ e, |a e| ≤ 1) → (∀ q e, |b q e| ≤ 1) → |a d-(1/2:ℝ)*∑ q ∈ d.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁), b q (d/q)| ≤ 1+(K:ℝ)/2) := by
  classical
  intro d z₀ z₁ K hd hz0 hz01 hdK a b ha hb
  set band : Finset ℕ := d.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁) with hband
  set S : ℝ := ∑ q ∈ band, b q (d/q) with hSdef
  have hmem : ∀ q : ℕ, q ∈ band ↔ q.Prime ∧ q ∣ d ∧ z₀ ≤ q ∧ q < z₁ := by
    intro q
    rw [hband, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hqd, hne⟩, hzq, hqz⟩
      exact ⟨hp, hqd, hzq, hqz⟩
    · rintro ⟨hp, hqd, hzq, hqz⟩
      exact ⟨⟨hp, hqd, hd.ne'⟩, hzq, hqz⟩
  have hsubset : band ⊆ d.primeFactors := by
    intro q hq
    rw [hband] at hq
    exact (Finset.mem_filter.mp hq).1
  have hprodvd : (∏ q ∈ band, q) ∣ d :=
    dvd_trans (Finset.prod_dvd_prod_of_subset band d.primeFactors (fun q => q) hsubset)
      (Nat.prod_primeFactors_dvd d)
  have hdle : (∏ q ∈ band, q) ≤ d := Nat.le_of_dvd hd hprodvd
  have hgpow : z₀ ^ band.card ≤ ∏ q ∈ band, q :=
    Finset.pow_card_le_prod band (fun q => q) z₀ (fun q hq => ((hmem q).mp hq).2.2.1)
  have hcard : band.card ≤ K := by
    by_contra h
    have hlt : K < band.card := Nat.lt_of_not_le h
    have hK : K + 1 ≤ band.card := Nat.succ_le_of_lt hlt
    have hmono : z₀ ^ (K+1) ≤ z₀ ^ band.card := Nat.pow_le_pow_right (by omega) hK
    have hchain : z₀ ^ (K+1) ≤ d := le_trans hmono (le_trans hgpow hdle)
    exact absurd hchain (not_le.mpr hdK)
  have hS : |S| ≤ (band.card : ℝ) := by
    have h1 : |S| ≤ ∑ q ∈ band, |b q (d/q)| := by
      rw [hSdef]
      exact Finset.abs_sum_le_sum_abs (fun q => b q (d/q)) band
    have h2 : ∑ q ∈ band, |b q (d/q)| ≤ (band.card : ℝ) := by
      calc ∑ q ∈ band, |b q (d/q)| ≤ ∑ q ∈ band, (1:ℝ) := by
              apply Finset.sum_le_sum
              intro q hq
              exact hb q (d/q)
        _ = (band.card : ℝ) := by simp
    linarith
  have hmul : (1/2:ℝ) * (K:ℝ) = (K:ℝ)/2 := by ring
  have htri : |a d - (1/2:ℝ) * S| ≤ |a d| + |(1/2:ℝ) * S| := by
    have h := abs_add_le (a d) (-((1/2:ℝ) * S))
    rw [abs_neg] at h
    rwa [sub_eq_add_neg]
  have habs : |(1/2:ℝ) * S| = (1/2) * |S| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  calc |a d - (1/2:ℝ) * S| ≤ |a d| + |(1/2:ℝ) * S| := htri
    _ = |a d| + (1/2) * |S| := by rw [habs]
    _ ≤ 1 + (1/2) * (band.card : ℝ) := by
        have h2 : (1/2:ℝ) * |S| ≤ (1/2) * (band.card:ℝ) :=
          mul_le_mul_of_nonneg_left hS (by norm_num)
        linarith [ha d]
    _ ≤ 1 + (1/2) * (K:ℝ) := by
        have hc : (band.card:ℝ) ≤ (K:ℝ) := Nat.cast_le.mpr hcard
        linarith
    _ = 1 + (K:ℝ)/2 := by rw [hmul]
