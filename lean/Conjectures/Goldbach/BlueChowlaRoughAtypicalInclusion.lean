import Mathlib

theorem Conjectures.Goldbach.BlueChowlaRoughAtypicalInclusion : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let L := Real.log (N:ℝ)
    let B := ⌊(1/2-ε/4)*Real.log L/Real.log 2⌋₊
    let hit := fun j n : ℕ => ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧ Real.exp ((2:ℝ)^j*L^(ε/8)) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (2*((2:ℝ)^j*L^(ε/8))) ∧ p ∣ n
    let typ := fun n : ℕ => 3*k ≤ ((Finset.range B).filter (fun j => hit j n)).card
    ∀ p ∈ C, ¬ typ p ∧ ¬ typ (N-p)) := by
  classical
  intro ε hε hε₁ k hk
  refine ⟨⌈Real.exp 36⌉₊ + 4, by omega, ?_⟩
  intro N hN _ C L B hit typ p hp
  have hN₀ : ⌈Real.exp 36⌉₊ ≤ N := by omega
  have hExp : Real.exp 36 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN₀)
  have hNpos : 0 < (N : ℝ) := (Real.exp_pos _).trans_le hExp
  have hL : (36 : ℝ) ≤ L := (Real.le_log_iff_exp_le hNpos).mpr hExp
  have hLpos : 0 < L := by linarith only [hL]
  have hLogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL])
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFloor : 0 ≤ (1/2 - ε/4) * Real.log L / Real.log 2 :=
    div_nonneg (mul_nonneg (by linarith only [hε₁]) hLogL) hLog2.le
  have hSqrt : Real.sqrt L < L / 5 := by
    have hSix : (6 : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by
      norm_num
      exact hL)
    have hp := mul_nonneg (Real.sqrt_nonneg L) (sub_nonneg.mpr hSix)
    nlinarith only [hp, hSix, Real.sq_sqrt hLpos.le]
  -- An admissible dyadic window ends strictly below the fifth-root threshold.
  have hsmall (j : ℕ) (hj : j < B) (q : ℕ)
      (hq : (q : ℝ) ≤ Real.exp (2 * ((2 : ℝ)^j * L^(ε/8)))) : q^5 < N := by
    have hjB : (j : ℝ) + 1 ≤ (B : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hj
    have hjLog := (le_div_iff₀ hLog2).mp (hjB.trans (Nat.floor_le hFloor))
    let t := 2 * ((2 : ℝ)^j * L^(ε/8))
    have htPos : 0 < t := by dsimp [t]; positivity
    have htSqrt : t ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      apply (Real.log_le_log_iff htPos (Real.rpow_pos_of_pos hLpos _)).mp
      dsimp only [t]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hLpos, Real.log_rpow hLpos]
      nlinarith only [hjLog, mul_nonneg hε.le hLogL]
    have hpow : (q : ℝ)^5 < (N : ℝ) := calc
      (q : ℝ)^5 ≤ Real.exp t ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq 5
      _ = Real.exp (5 * t) := (Real.exp_nat_mul t 5).symm
      _ < Real.exp L := Real.exp_lt_exp.mpr (by linarith only [htSqrt, hSqrt])
      _ = (N : ℝ) := Real.exp_log hNpos
    exact_mod_cast hpow
  have hAtypical (n : ℕ) (hn : ∀ q : ℕ, q.Prime → q ∣ n → N < q^5) : ¬ typ n := by
    have hEmpty : (Finset.range B).filter (fun j => hit j n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hjRange, q, hqPrime, _, _, hqUpper, hqDvd⟩ := Finset.mem_filter.mp hj
      exact (not_lt_of_ge (hn q hqPrime hqDvd).le)
        (hsmall j (Finset.mem_range.mp hjRange) q hqUpper)
    intro h
    have hnzero : 3*k ≤ 0 := by simpa only [typ, hEmpty, Finset.card_empty] using h
    omega
  obtain ⟨_, hpPrime, hpLower, _, _, hpRough⟩ := Finset.mem_filter.mp hp
  constructor
  · apply hAtypical
    intro q hqPrime hqDvd
    have hqp : q = p := (Nat.dvd_prime_two_le hpPrime hqPrime.two_le).mp hqDvd
    have h4 : 3 ≤ p^4 := (by decide : 3 ≤ (2 : ℕ)^4).trans (Nat.pow_le_pow_left hpPrime.two_le 4)
    have h5 : 3*p ≤ p^5 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right p h4
    rw [hqp]
    exact hpLower.trans_le h5
  · apply hAtypical
    intro q hqPrime hqDvd
    exact hpRough.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hqPrime.two_le hqDvd) 5)
