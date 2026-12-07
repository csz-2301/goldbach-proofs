import Mathlib

theorem Conjectures.Goldbach.BlueChenDivisorExpansion :
    (by
  classical
  exact
    ∀ m z₀ z₁ : ℕ, 0 < m → 2 ≤ z₀ → z₀ ≤ z₁ →
    ∀ a : ℕ → ℝ, ∀ b : ℕ → ℕ → ℝ,
    let band := (Finset.Ico z₀ z₁).filter Nat.Prime
    let W := (∑ d ∈ m.divisors, a d)-(1/2:ℝ)*∑ q ∈ band.filter (fun q => q ∣ m), ∑ d ∈ (m/q).divisors, b q d
    W = ∑ d ∈ m.divisors, (a d-(1/2:ℝ)*∑ q ∈ band.filter (fun q => q ∣ d), b q (d/q))) := by
  intro m z₀ z₁ hm hz₀ _hz a b
  dsimp only
  set band := (Finset.Ico z₀ z₁).filter Nat.Prime
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  have hinner : ∀ q ∈ band.filter (fun q => q ∣ m),
      ∑ e ∈ (m / q).divisors, b q e =
      ∑ d ∈ m.divisors.filter (fun d => q ∣ d), b q (d / q) := by
    intro q hq
    have hq_mem : q ∈ band := (Finset.mem_filter.mp hq).1
    have hqm : q ∣ m := (Finset.mem_filter.mp hq).2
    have hqp : q.Prime := (Finset.mem_filter.mp hq_mem).2
    have hq0 : 0 < q := hqp.pos
    refine Finset.sum_nbij (fun e => q * e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Nat.mem_divisors] at he
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, hm.ne'⟩, dvd_mul_right q e⟩
      have hmul : q * e ∣ q * (m / q) := mul_dvd_mul_left q he.1
      rwa [Nat.mul_div_cancel' hqm] at hmul
    · intro e₁ _ e₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hq0 h
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      refine ⟨d / q, ?_, Nat.mul_div_cancel' hd.2⟩
      simp only [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk⟩ := hd.1.1
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hq0
        rw [Nat.mul_div_cancel' hqm, ← mul_assoc, Nat.mul_div_cancel' hd.2, hk]
      · intro h0
        have hlt : m < q := (Nat.div_eq_zero_iff_lt hq0).mp h0
        exact absurd (Nat.le_of_dvd hm hqm) (not_le.mpr hlt)
    · intro e _
      rw [Nat.mul_div_cancel_left e hq0]
  rw [Finset.sum_congr rfl hinner]
  calc
    ∑ q ∈ band.filter (fun q => q ∣ m), ∑ d ∈ m.divisors.filter (fun d => q ∣ d), b q (d / q)
      = ∑ q ∈ band, ∑ d ∈ m.divisors, if q ∣ m ∧ q ∣ d then b q (d / q) else 0 := by
          rw [Finset.sum_filter (s := band)]
          refine Finset.sum_congr rfl ?_
          intro q _
          by_cases hqm : q ∣ m
          · simp [hqm, Finset.sum_filter]
          · simp [hqm]
    _ = ∑ d ∈ m.divisors, ∑ q ∈ band, if q ∣ m ∧ q ∣ d then b q (d / q) else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ m.divisors, ∑ q ∈ band.filter (fun q => q ∣ d), b q (d / q) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
          rw [Finset.sum_filter (s := band)]
          refine Finset.sum_congr rfl ?_
          intro q _
          by_cases hqd : q ∣ d
          · have hqm : q ∣ m := dvd_trans hqd hdm
            simp [hqd, hqm]
          · simp [hqd]
