import Conjectures.TwinPrimes.RedALocalPatternDiscrepancy


/- Scratch file: finite-grid tail bound for an observation set whose higher
   patterns may have cardinality 2 as well as cardinality >= 3.

   This adapts `stage_tail_le_weight` from
   `Conjectures/TwinPrimes/RedAHigherGapShadow.lean` by replacing `validSizes`
   (which starts at 3) with `validSizesPair R = Icc 2 R`.  The definition is
   unfiltered (no log-log admissibility test), so `k = 2` is always present.
   The per-k estimate `384 / R ^ (A + 20)` and `higherObsAt_card_le` do not
   depend on the size restriction; only the count of admissible sizes changes,
   and it is bounded by `R` because `validSizesPair R ⊆ Icc 2 R`. -/

open Finset
open scoped BigOperators

namespace PairTailScratch

open Conjectures.TwinPrimes.HigherGapShadowAux
open GoldbachOffline.TwinShadowGrid (tGrid thetaGrid tGrid_card observationsWithCoordinate
  observationsWithCoordinate_card_le)
open GoldbachLocal.TwinNumerical (weight)

noncomputable section

/-- Admissible pattern sizes including size 2.  Unfiltered: every `k ∈ Icc 2 R`
is allowed, so in particular `k = 2` is always present. -/
def validSizesPair (R : ℕ) : Finset ℕ :=
  Finset.Icc 2 R

/-- Higher-order observations over patterns of size 2 or more. -/
def higherObsPair (R A : ℕ) : Finset (HigherObs R) :=
  (validSizesPair R).biUnion (higherObsAt R A)

/-- All observations: grid observations plus higher-order pair/pattern observations. -/
def allObsPair (R A : ℕ) : Finset (AllObs R) :=
  (observationsWithCoordinate R A).disjSum (higherObsPair R A)

theorem higherObsPair_mem_props {R A : ℕ} {y : HigherObs R} (hy : y ∈ higherObsPair R A) :
    2 ≤ (hPattern y).card ∧ (hPattern y).card ≤ R ∧
      0 ∈ hPattern y ∧ ∀ h ∈ hPattern y, ∀ h' ∈ hPattern y, h + 2 ≠ h' := by
  obtain ⟨k, hk, hyk⟩ := mem_biUnion.mp hy
  have hkIcc : 2 ≤ k ∧ k ≤ R := mem_Icc.mp hk
  have hTmem := (mem_product.mp (mem_product.mp hyk).2).1
  have hTcard := (mem_powersetCard.mp (mem_filter.mp hTmem).1).2
  have hTprop := (mem_filter.mp hTmem).2
  change 2 ≤ y.2.1.card ∧ y.2.1.card ≤ R ∧ 0 ∈ y.2.1 ∧ ∀ h ∈ y.2.1, ∀ h' ∈ y.2.1, h + 2 ≠ h'
  rw [hTcard]
  exact ⟨hkIcc.1, hkIcc.2, hTprop.1, hTprop.2⟩

theorem stage_tail_le_weight_pair {A j : ℕ} (hj : 1 ≤ j) :
    (∑ z ∈ allObsPair (2 ^ j) A, 2 * Real.exp (-(allCutoff A (2 ^ j) z) ^ 2)) ≤ weight A j := by
  let R : ℕ := 2 ^ j
  have hR2 : 2 ≤ R := by
    dsimp only [R]
    exact (show 2 = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hL0 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
  have hRcast : (R : ℝ) = (2 : ℝ) ^ j := by dsimp only [R]; push_cast; rfl
  unfold allObsPair
  rw [Finset.sum_disjSum]
  have hold : (∑ z ∈ observationsWithCoordinate R A,
      2 * Real.exp (-(allCutoff A R (Sum.inl z)) ^ 2)) ≤ weight A j / 2 := by
    have hterm : ∀ z ∈ observationsWithCoordinate R A,
        2 * Real.exp (-(allCutoff A R (Sum.inl z)) ^ 2) = 2 / (R : ℝ) ^ (2 * A + 31) := by
      intro z _
      dsimp only [allCutoff]
      rw [Real.sq_sqrt (by positivity), Real.exp_neg,
        show (2 * (A : ℝ) + 31) * Real.log (R : ℝ) = Real.log (R : ℝ) * ((2 * A + 31 : ℕ) : ℝ) by push_cast; ring,
        Real.exp_mul, Real.exp_log hRpos, Real.rpow_natCast, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((observationsWithCoordinate R A).card : ℝ) ≤ 384 * (R : ℝ) ^ (A + 11) := by
      exact_mod_cast observationsWithCoordinate_card_le R A hR1
    have hpow : (R : ℝ) ^ (2 * A + 31) = (R : ℝ) ^ (A + 11) * (R : ℝ) ^ (A + 20) := by
      rw [← pow_add]; congr 1; omega
    have hexp : A + j + 19 ≤ j * (A + 20) := by
      have : 1 * (A + 19) ≤ j * (A + 19) := Nat.mul_le_mul_right _ hj
      nlinarith
    have h2pow : (2 : ℝ) ^ (A + j + 19) ≤ (R : ℝ) ^ (A + 20) := by
      rw [hRcast, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    calc
      ((observationsWithCoordinate R A).card : ℝ) * (2 / (R : ℝ) ^ (2 * A + 31))
        ≤ (384 * (R : ℝ) ^ (A + 11)) * (2 / (R : ℝ) ^ (2 * A + 31)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 768 / (R : ℝ) ^ (A + 20) := by rw [hpow]; field_simp; ring
      _ ≤ 768 / (2 : ℝ) ^ (A + j + 19) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2pow
      _ ≤ weight A j / 2 := by
          unfold weight
          rw [one_div, inv_pow, show A + j + 19 = (A + j + 2) + 17 by omega, pow_add,
            inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (A + j + 2) := by positivity
          nlinarith
  have hnew : (∑ y ∈ higherObsPair R A,
      2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2)) ≤ weight A j / 2 := by
    have hdisj : Set.PairwiseDisjoint (validSizesPair R : Set ℕ) (higherObsAt R A) := by
      intro k₁ _ k₂ _ hne
      change Disjoint (higherObsAt R A k₁) (higherObsAt R A k₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 : (hPattern y).card = k₁ :=
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_product.mp hy₁).2).1).1).2
      have h2 : (hPattern y).card = k₂ :=
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_product.mp hy₂).2).1).1).2
      exact hne (h1.symm.trans h2)
    have hbi : (∑ y ∈ higherObsPair R A, 2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2)) =
        ∑ k ∈ validSizesPair R, ∑ y ∈ higherObsAt R A k,
          2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2) :=
      Finset.sum_biUnion hdisj
    have hperK : ∀ k ∈ validSizesPair R,
        (∑ y ∈ higherObsAt R A k, 2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2)) ≤
          384 / (R : ℝ) ^ (A + 20) := by
      intro k _
      have hterm : ∀ y ∈ higherObsAt R A k,
          2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2) = 2 / (R : ℝ) ^ (2 * A + 2 * k + 30) := by
        intro y hy
        have hTmem := (mem_product.mp (mem_product.mp hy).2).1
        have hTk : (hPattern y).card = k := (mem_powersetCard.mp (mem_filter.mp hTmem).1).2
        dsimp only [allCutoff]
        rw [hTk, Real.sq_sqrt (by positivity), Real.exp_neg,
          show (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log (R : ℝ) =
            Real.log (R : ℝ) * ((2 * A + 2 * k + 30 : ℕ) : ℝ) by push_cast; ring,
          Real.exp_mul, Real.exp_log hRpos, Real.rpow_natCast, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((higherObsAt R A k).card : ℝ) ≤ 192 * (R : ℝ) ^ (A + 2 * k + 10) := by
        exact_mod_cast higherObsAt_card_le (A := A) (k := k) hR2
      have hpow : (R : ℝ) ^ (2 * A + 2 * k + 30) = (R : ℝ) ^ (A + 2 * k + 10) * (R : ℝ) ^ (A + 20) := by
        rw [← pow_add]; congr 1; omega
      calc
        ((higherObsAt R A k).card : ℝ) * (2 / (R : ℝ) ^ (2 * A + 2 * k + 30))
          ≤ (192 * (R : ℝ) ^ (A + 2 * k + 10)) * (2 / (R : ℝ) ^ (2 * A + 2 * k + 30)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 384 / (R : ℝ) ^ (A + 20) := by rw [hpow]; field_simp; ring
    have hsize : ((validSizesPair R).card : ℝ) ≤ (R : ℝ) := by
      have hsub : validSizesPair R ⊆ Finset.Icc 2 R := fun _ hx => hx
      have hle : (validSizesPair R).card ≤ (Finset.Icc 2 R).card := card_le_card hsub
      rw [Nat.card_Icc] at hle
      exact_mod_cast (show (validSizesPair R).card ≤ R by omega)
    have hpowR : (R : ℝ) ^ (A + 20) = (R : ℝ) * (R : ℝ) ^ (A + 19) := by
      rw [← pow_succ', show A + 19 + 1 = A + 20 by omega]
    have hexp : A + j + 18 ≤ j * (A + 19) := by
      have : 1 * (A + 18) ≤ j * (A + 18) := Nat.mul_le_mul_right _ hj
      nlinarith
    have h2pow : (2 : ℝ) ^ (A + j + 18) ≤ (R : ℝ) ^ (A + 19) := by
      rw [hRcast, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    calc
      _ = ∑ k ∈ validSizesPair R, ∑ y ∈ higherObsAt R A k,
            2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2) := hbi
      _ ≤ ∑ k ∈ validSizesPair R, 384 / (R : ℝ) ^ (A + 20) := Finset.sum_le_sum hperK
      _ = ((validSizesPair R).card : ℝ) * (384 / (R : ℝ) ^ (A + 20)) := by simp
      _ ≤ (R : ℝ) * (384 / (R : ℝ) ^ (A + 20)) := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = 384 / (R : ℝ) ^ (A + 19) := by rw [hpowR]; field_simp
      _ ≤ 384 / (2 : ℝ) ^ (A + j + 18) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2pow
      _ ≤ weight A j / 2 := by
          unfold weight
          rw [one_div, inv_pow, show A + j + 18 = (A + j + 2) + 16 by omega, pow_add,
            inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (A + j + 2) := by positivity
          nlinarith
  linarith

end

end PairTailScratch

/-! ## Pair observation extension grid

Port of `finite_local_ext_grid` and `global_local_ext_grid` to the pair
observation set.  The four lemmas `localHBudget_pos_pair`,
`localHTest_var_pair`, `threshold_higher_pair`, `threshold_higher_local_pair`
are copied from the compiled `pair_threshold*.lean` lanes (their statements
match exactly); `hTest_mean_pair` is proved here.  No unfinished step remains. -/

namespace Conjectures.TwinPrimes.LocalPatternDiscrepancyAux

namespace PairGridScratch

open LinnikShiftShadow
open GoldbachOffline.TwinShadowGrid
open GoldbachOffline.TwinCubeUnion
open GoldbachLocal.TwinMask
open GoldbachLocal.TwinNumerical
open GoldbachOffline.TwinPairShadow
open Conjectures.TwinPrimes.HigherGapShadowAux
open PairTailScratch

noncomputable section

/-- `LocalExtGridGood` for the pair observation set (size-2 patterns included). -/
structure LocalExtGridGoodPair (s : Bits) (A : ℕ) (C : ℝ) (R : ℕ) : Prop where
  oldGood : GridGood s A C R
  higherGood : ∀ y ∈ higherObsPair R A,
    |hTest R y s| ≤ C * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
      min (Real.sqrt (R : ℝ)) (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))) *
      (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card

/-- Rows of the finite extension grid using pair observations. -/
def extStageRowsPair (S : Finset HigherGapShadowAux.Stage) : Finset ExtStageObs :=
  S.sigma (fun p => allObsPair (2 ^ p.2) p.1)

/-- Mean zero for every pair higher observation. -/
theorem hTest_mean_pair {R A : ℕ} {y : HigherObs R} (hy : y ∈ higherObsPair R A) :
    av (R + 1) (hTest R y) = 0 := by
  have hprop := higherObsPair_mem_props hy
  have hcut : ∀ n ∈ hCutSet R y, ∀ h ∈ hPattern y, n + h < R + 1 := by
    intro n hn h hh
    exact Nat.lt_succ_of_le ((mem_filter.mp hn).2 h hh)
  change av (R + 1) (fun s => hTest R y s) = 0
  simp_rw [hTest_eq, sub_eq_add_neg, av_add, av_const]
  rw [mean_higherSum hcut hprop.2.2.2, add_neg_cancel]

/-! The four lemmas below are the pair versions produced by the
`pair_threshold*.lean` lanes; their statements are copied exactly and their
proofs are copied from those (compiled) lane files. -/

/-- Positivity of the local higher budget for patterns of size at least two.
Matches `PairThresholdScratch.localHBudget_pos_pair` in `pair_threshold.lean`. -/
theorem localHBudget_pos_pair {R : ℕ} (hR : 2 ≤ R) {y : HigherObs R}
    (hy : 2 ≤ (hPattern y).card) : 0 < localHBudget R y := by
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hk0 : (0 : ℝ) < (hPattern y).card := by
    exact_mod_cast (show 0 < (hPattern y).card by omega)
  unfold localHBudget
  apply Real.sqrt_pos.mpr
  exact lt_min (by positivity) (by positivity)

/-- Variance bound for the local higher test, for patterns of size at least
two.  Matches `PairThresholdScratch.localHTest_var_pair` in `pair_threshold.lean`. -/
theorem localHTest_var_pair {R : ℕ} (hR : 3 ≤ R) {y : HigherObs R}
    (hy : 2 ≤ (hPattern y).card)
    (hCount : (Nat.primeCounting R : ℝ) ≤ 2 * (R : ℝ) / Real.log (R : ℝ)) :
    varBudget (R + 1) (localHCost R y) ≤ (localHBudget R y) ^ 2 := by
  have hR1 : 1 ≤ R := by omega
  unfold localHCost localHBudget
  rw [Real.sq_sqrt (le_min (by positivity) (by positivity))]
  refine le_min ?_ (local_k_var_bound_window hR1 (hCutSet R y) (hPattern y))
  exact (local_k_var_le_global R (hCutSet R y) (hPattern y) hR1).trans
    (k_var_bound hR (by omega) hCount)

/-- Global `sqrt R` higher threshold for patterns of size at least two.
Matches `PairThresholdGlobalScratch.threshold_higher_pair` in
`pair_threshold_global.lean`. -/
theorem threshold_higher_pair (A k : ℕ) (hk : 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    2 * Real.sqrt ((2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log R) *
        Real.sqrt (8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * R * (Real.log R) ^ (2 * k - 1)) ≤
      extStageC A * (2 * (k : ℝ)) ^ k * Real.sqrt R * (Real.log (R + 2)) ^ k := by
  have hL0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hLR : Real.log R ≤ Real.log (R + 2) := Real.log_le_log (by linarith) (by linarith)
  have hL2 : 0 ≤ Real.log (R + 2) := hL0.trans hLR
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hA : 2 * (A : ℝ) + 2 * (k : ℝ) + 30 ≤ (2 * (A : ℝ) + 31) * (k : ℝ) := by
    have hA0 : (0 : ℝ) ≤ A := by positivity
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hprod0 : (0 : ℝ) ≤ 2 * (A : ℝ) * ((k : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hA0) (by linarith)
    linarith [hprod0]
  have hk3sq : (k : ℝ) ^ 3 ≤ ((k : ℝ) ^ k) ^ 2 := by
    have h3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ hk1 (by omega : 3 ≤ 2 * k)
    rwa [mul_comm 2 k, pow_mul] at h3
  have hpowL : Real.log R * (Real.log R) ^ (2 * k - 1) = ((Real.log R) ^ k) ^ 2 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm 2 k]
  have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hprod :
      ((2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log R) *
        (8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * R * (Real.log R) ^ (2 * k - 1)) ≤
      (32 * Real.sqrt (2 * (A : ℝ) + 31) * (2 * (k : ℝ)) ^ k * Real.sqrt R *
        (Real.log (R + 2)) ^ k) ^ 2 := by
    have hmul :
        ((2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log R) *
          (8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * R * (Real.log R) ^ (2 * k - 1)) =
        (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * 8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * R *
          (Real.log R * (Real.log R) ^ (2 * k - 1)) := by ring
    rw [hmul, hpowL, h4k]
    have hstep1 : (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * 8 * (k : ℝ) ^ 2 ≤
        1024 * (2 * (A : ℝ) + 31) * ((k : ℝ) ^ k) ^ 2 := by
      have h1 : (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * 8 * (k : ℝ) ^ 2 ≤
          ((2 * (A : ℝ) + 31) * (k : ℝ)) * 8 * (k : ℝ) ^ 2 := by gcongr
      have h2 : ((2 * (A : ℝ) + 31) * (k : ℝ)) * 8 * (k : ℝ) ^ 2 =
          8 * (2 * (A : ℝ) + 31) * (k : ℝ) ^ 3 := by ring
      have h3 : 8 * (2 * (A : ℝ) + 31) * (k : ℝ) ^ 3 ≤
          1024 * (2 * (A : ℝ) + 31) * ((k : ℝ) ^ k) ^ 2 := by
        have hpos : 0 ≤ 2 * (A : ℝ) + 31 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk3sq hpos]
      linarith
    have hLpow : ((Real.log R) ^ k) ^ 2 ≤ ((Real.log (R + 2)) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hL0 hLR k) 2
    have hRsq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt (by linarith)
    have hAsq : (Real.sqrt (2 * (A : ℝ) + 31)) ^ 2 = 2 * (A : ℝ) + 31 :=
      Real.sq_sqrt (by positivity)
    calc
      (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * 8 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2 * R *
          ((Real.log R) ^ k) ^ 2
        ≤ (1024 * (2 * (A : ℝ) + 31) * ((k : ℝ) ^ k) ^ 2) * ((2 : ℝ) ^ k) ^ 2 * R *
            ((Real.log (R + 2)) ^ k) ^ 2 := by gcongr
      _ = (32 * Real.sqrt (2 * (A : ℝ) + 31) * (2 * (k : ℝ)) ^ k * Real.sqrt R *
            (Real.log (R + 2)) ^ k) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hAsq, hRsq]
          ring
  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hsqrt := Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
  unfold extStageC
  linarith

/-- Local (window) higher threshold for patterns of size at least two.
Matches `PairThresholdScratch.threshold_higher_local_pair` in `pair_threshold.lean`. -/
theorem threshold_higher_local_pair {A R : ℕ} (hR : 3 ≤ R) {y : HigherObs R}
    (hk : 2 ≤ (hPattern y).card) :
    2 * allCutoff A R (Sum.inr y) * localHBudget R y ≤
      extStageC A * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
        Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
        (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card := by
  let k : ℕ := (hPattern y).card
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hL0 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1.le
  have hLR : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hL20 : 0 ≤ Real.log ((R : ℝ) + 2) := le_trans hL0 hLR
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk2le : 2 ≤ k := by omega
  have hkk : k ≤ k ^ k := Nat.le_self_pow (by omega) k
  have hkk2 : k ^ 2 ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk2le
  have hk4sq : (k : ℝ) ^ 4 ≤ ((k : ℝ) ^ k) ^ 2 := by
    have hnat : k ^ 4 ≤ (k ^ k) ^ 2 := by
      calc
        k ^ 4 = (k ^ 2) ^ 2 := by ring
        _ ≤ (k ^ k) ^ 2 := Nat.pow_le_pow_left hkk2 2
    exact_mod_cast hnat
  have hk_le_sum : 2 * (A : ℝ) + 2 * (k : ℝ) + 30 ≤ (2 * (A : ℝ) + 31) * (k : ℝ) := by
    have hA0 : (0 : ℝ) ≤ A := by positivity
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2le
    have hprod0 : (0 : ℝ) ≤ 2 * (A : ℝ) * ((k : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hA0) (by linarith)
    linarith [hprod0]
  have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hbud_le : localHBudget R y ≤
      Real.sqrt (8 * (k : ℝ) ^ 3 * (4 : ℝ) ^ k * (((hCutSet R y).card : ℝ) + 1) *
        (Real.log (R : ℝ)) ^ (2 * k)) := by
    unfold localHBudget
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hcut_pos : 0 ≤ (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log (R : ℝ) :=
    mul_nonneg (by positivity) hL0
  have hprod :
      ((2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log (R : ℝ)) *
        (8 * (k : ℝ) ^ 3 * (4 : ℝ) ^ k * (((hCutSet R y).card : ℝ) + 1) *
          (Real.log (R : ℝ)) ^ (2 * k)) ≤
      (32 * Real.sqrt (2 * (A : ℝ) + 31) * (2 * (k : ℝ)) ^ k *
        Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
        (Real.log ((R : ℝ) + 2)) ^ k) ^ 2 := by
    have hLpow : ((Real.log (R : ℝ)) ^ k) ^ 2 ≤ ((Real.log ((R : ℝ) + 2)) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hL0 hLR k) 2
    have hpow_split : Real.log (R : ℝ) * (Real.log (R : ℝ)) ^ (2 * k) =
        Real.log (R : ℝ) * ((Real.log (R : ℝ)) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2]
    have hstep1 : (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * 8 * (k : ℝ) ^ 3 ≤
        1024 * (2 * (A : ℝ) + 31) * ((k : ℝ) ^ k) ^ 2 := by
      have h1 : (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * 8 * (k : ℝ) ^ 3 ≤
          ((2 * (A : ℝ) + 31) * (k : ℝ)) * 8 * (k : ℝ) ^ 3 := by gcongr
      have h2 : ((2 * (A : ℝ) + 31) * (k : ℝ)) * 8 * (k : ℝ) ^ 3 =
          8 * (2 * (A : ℝ) + 31) * (k : ℝ) ^ 4 := by ring
      have h3 : 8 * (2 * (A : ℝ) + 31) * (k : ℝ) ^ 4 ≤
          1024 * (2 * (A : ℝ) + 31) * ((k : ℝ) ^ k) ^ 2 := by
        have hpos : 0 ≤ 2 * (A : ℝ) + 31 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk4sq hpos]
      linarith
    have hAsq : (Real.sqrt (2 * (A : ℝ) + 31)) ^ 2 = 2 * (A : ℝ) + 31 :=
      Real.sq_sqrt (by positivity)
    have hWsq : (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))) ^ 2 =
        (((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2) :=
      Real.sq_sqrt (by positivity)
    calc
      ((2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log (R : ℝ)) *
          (8 * (k : ℝ) ^ 3 * (4 : ℝ) ^ k * (((hCutSet R y).card : ℝ) + 1) *
            (Real.log (R : ℝ)) ^ (2 * k))
        = (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * 8 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k) ^ 2 *
            ((((hCutSet R y).card : ℝ) + 1) * Real.log (R : ℝ)) *
            ((Real.log (R : ℝ)) ^ k) ^ 2 := by
          rw [h4k, ← pow_mul, show k * 2 = 2 * k by ring]
          ring
      _ ≤ (1024 * (2 * (A : ℝ) + 31) * ((k : ℝ) ^ k) ^ 2) * ((2 : ℝ) ^ k) ^ 2 *
            ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
            ((Real.log ((R : ℝ) + 2)) ^ k) ^ 2 := by
          gcongr
      _ = (32 * Real.sqrt (2 * (A : ℝ) + 31) * (2 * (k : ℝ)) ^ k *
            Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
            (Real.log ((R : ℝ) + 2)) ^ k) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hAsq, hWsq]
          ring
  have hmul :
      allCutoff A R (Sum.inr y) * localHBudget R y ≤
        Real.sqrt ((2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log (R : ℝ)) *
          Real.sqrt (8 * (k : ℝ) ^ 3 * (4 : ℝ) ^ k * (((hCutSet R y).card : ℝ) + 1) *
            (Real.log (R : ℝ)) ^ (2 * k)) := by
    exact mul_le_mul_of_nonneg_left hbud_le (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul hcut_pos] at hmul
  have hsqrt := Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
  have h2sqrt :
      2 * (allCutoff A R (Sum.inr y) * localHBudget R y) ≤
        2 * (32 * Real.sqrt (2 * (A : ℝ) + 31) * (2 * (k : ℝ)) ^ k *
          Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
          (Real.log ((R : ℝ) + 2)) ^ k) := by
    exact mul_le_mul_of_nonneg_left (hmul.trans hsqrt) (by norm_num)
  have hcext : 2 * (32 * Real.sqrt (2 * (A : ℝ) + 31)) = extStageC A := by
    unfold extStageC
    ring
  calc
    2 * allCutoff A R (Sum.inr y) * localHBudget R y
      = 2 * (allCutoff A R (Sum.inr y) * localHBudget R y) := by ring
    _ ≤ 2 * (32 * Real.sqrt (2 * (A : ℝ) + 31) * (2 * (k : ℝ)) ^ k *
          Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
          (Real.log ((R : ℝ) + 2)) ^ k) := h2sqrt
    _ = extStageC A * (2 * (k : ℝ)) ^ k *
          Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
          (Real.log ((R : ℝ) + 2)) ^ k := by
        rw [← hcext]
        ring

/-- Finite simultaneous extension grid for the pair observation set. -/
theorem finite_local_ext_grid_pair {N : ℕ} (hN : 3 ≤ N)
    (hCount : ∀ R ≥ N, (Nat.primeCounting R : ℝ) ≤ 2 * (R : ℝ) / Real.log (R : ℝ))
    (hvar : ∀ R ≥ N, varBudget (R + 1) (linOsc R) ≤ 32 * (R : ℝ) * Real.log (R : ℝ) ∧
      varBudget (R + 1) (pairOsc R) ≤ 512 * (R : ℝ) * (Real.log (R : ℝ)) ^ 3)
    (S : Finset HigherGapShadowAux.Stage) (hS : ∀ p ∈ S, 1 ≤ p.2 ∧ N ≤ 2 ^ p.2) :
    ∃ s : Bits, ∀ p ∈ S, LocalExtGridGoodPair s p.1 (extStageC p.1) (2 ^ p.2) := by
  classical
  let d := S.sup (fun p : HigherGapShadowAux.Stage => 2 ^ p.2 + 1)
  let m (z : ExtStageObs) := 2 ^ z.1.2 + 1
  let F (z : ExtStageObs) := allTest (2 ^ z.1.2) z.2
  let c (z : ExtStageObs) := localAllCost (2 ^ z.1.2) z.2
  let B (z : ExtStageObs) := localAllBudget (2 ^ z.1.2) z.2
  let u (z : ExtStageObs) := allCutoff z.1.1 (2 ^ z.1.2) z.2
  have stage_mem (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) : z.1 ∈ S := (mem_sigma.mp hz).1
  have hrad (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) : 3 ≤ 2 ^ z.1.2 :=
    hN.trans (hS z.1 (stage_mem z hz)).2
  have hd (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) : m z ≤ d :=
    Finset.le_sup (f := fun p : HigherGapShadowAux.Stage => 2 ^ p.2 + 1) (stage_mem z hz)
  have hF (z : ExtStageObs) (_hz : z ∈ extStageRowsPair S) :
      GoldbachOffline.TwinCubeUnion.PrefixSupported (m z) (F z) := by
    intro s t heq
    exact allTest_agree z.2 heq
  have hu (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) : 0 < u z := by
    have hR1 : (1 : ℝ) < (2 ^ z.1.2 : ℕ) := by
      exact_mod_cast (show 1 < 2 ^ z.1.2 by have := hrad z hz; omega)
    have hL : 0 < Real.log ((2 ^ z.1.2 : ℕ) : ℝ) := Real.log_pos hR1
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 =>
        dsimp only [u, allCutoff]
        positivity
    | inr y0 =>
        dsimp only [u, allCutoff]
        positivity
  have hmean (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) : av (m z) (F z) = 0 := by
    have hz2 := (mem_sigma.mp hz).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 => exact GoldbachOffline.TwinPairShadow.grid_mean (2 ^ p.2) z0
    | inr y0 =>
        have hy0 : y0 ∈ higherObsPair (2 ^ p.2) p.1 := by simpa [allObsPair] using hz2
        exact hTest_mean_pair hy0
  have hosc (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) : Osc (m z) (c z) (F z) := by
    have hR1 : 1 ≤ 2 ^ z.1.2 := by have := hrad z hz; omega
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 => exact GoldbachOffline.TwinPairShadow.grid_osc (2 ^ p.2) hR1 z0
    | inr y0 => exact localHTest_osc hR1 y0
  have hB (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) : 0 < B z := by
    have hR3 := hrad z hz
    have hz2 := (mem_sigma.mp hz).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 => exact grid_budget_positive hR3 z0
    | inr y0 =>
        have hy0 : y0 ∈ higherObsPair (2 ^ p.2) p.1 := by simpa [allObsPair] using hz2
        exact localHBudget_pos_pair (by omega) (higherObsPair_mem_props hy0).1
  have hvarz (z : ExtStageObs) (hz : z ∈ extStageRowsPair S) :
      varBudget (m z) (c z) ≤ (B z) ^ 2 := by
    have hR3 := hrad z hz
    have hz2 := (mem_sigma.mp hz).2
    have hRN := (hS z.1 (stage_mem z hz)).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 =>
        have hvp := hvar (2 ^ p.2) hRN
        exact grid_variance hR3 z0 hvp.1 hvp.2
    | inr y0 =>
        have hy0 : y0 ∈ higherObsPair (2 ^ p.2) p.1 := by simpa [allObsPair] using hz2
        exact localHTest_var_pair hR3 (higherObsPair_mem_props hy0).1 (hCount (2 ^ p.2) hRN)
  have htail : (∑ z ∈ extStageRowsPair S, 2 * Real.exp (-(u z) ^ 2)) ≤ 1 := by
    calc
      (∑ z ∈ extStageRowsPair S, 2 * Real.exp (-(u z) ^ 2))
        = ∑ p ∈ S, ∑ z ∈ allObsPair (2 ^ p.2) p.1,
            2 * Real.exp (-(allCutoff p.1 (2 ^ p.2) z) ^ 2) := by
          unfold extStageRowsPair
          rw [Finset.sum_sigma]
      _ ≤ ∑ p ∈ S, weight p.1 p.2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact stage_tail_le_weight_pair (hS p hp).1
      _ ≤ 1 := weight_sum_le_one S
  obtain ⟨s, hs⟩ := simultaneously_at_own_dimensions (extStageRowsPair S) d m hd F c B u
    hF hu htail hB hosc hvarz
  refine ⟨s, fun p hp => ?_⟩
  let R : ℕ := 2 ^ p.2
  have hR3 : 3 ≤ R := hN.trans (hS p hp).2
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Nat.one_le_pow _ _ (by decide) : 1 ≤ R)
  refine ⟨?_, ?_⟩
  · intro z hz
    have hbound := hs ⟨p, Sum.inl z⟩ (mem_sigma.mpr ⟨hp, by simp [allObsPair, hz]⟩)
    change |gridTest R z s - av (R + 1) (gridTest R z)| ≤
      2 * Real.sqrt ((2 * (p.1 : ℝ) + 31) * Real.log (R : ℝ)) *
        gridBudget R z at hbound
    rw [GoldbachOffline.TwinPairShadow.grid_mean, sub_zero] at hbound
    refine hbound.trans ?_
    by_cases hh : gridGap z = 0
    · simpa only [gridBudget, gridTolerance, if_pos hh] using threshold_old_one p.1 hR1
    · simpa only [gridBudget, gridTolerance, if_neg hh] using threshold_old_two p.1 hR1
  · intro y hy
    have hmem : (⟨p, Sum.inr y⟩ : ExtStageObs) ∈ extStageRowsPair S :=
      mem_sigma.mpr ⟨hp, by simp [allObsPair, hy]⟩
    have hbound := hs ⟨p, Sum.inr y⟩ hmem
    change |hTest R y s - av (R + 1) (hTest R y)| ≤
      2 * allCutoff p.1 R (Sum.inr y) * localHBudget R y at hbound
    rw [hTest_mean_pair hy, sub_zero] at hbound
    have h1 : 2 * allCutoff p.1 R (Sum.inr y) * localHBudget R y ≤
        extStageC p.1 * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
          Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card := by
      have hmul : localHBudget R y ≤ hBudget R y :=
        localHBudget_le_hBudget R y
      have hle : 2 * allCutoff p.1 R (Sum.inr y) * localHBudget R y ≤
          2 * Real.sqrt ((2 * (p.1 : ℝ) + 2 * ((hPattern y).card : ℝ) + 30) *
            Real.log (R : ℝ)) * hBudget R y := by
        have hcut0 : 0 ≤ 2 * allCutoff p.1 R (Sum.inr y) := by
          dsimp only [allCutoff]; positivity
        exact mul_le_mul_of_nonneg_left hmul hcut0
      exact hle.trans
        (threshold_higher_pair p.1 (hPattern y).card (higherObsPair_mem_props hy).1 hR1)
    have h2 : 2 * allCutoff p.1 R (Sum.inr y) * localHBudget R y ≤
        extStageC p.1 * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
          Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
          (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card :=
      threshold_higher_local_pair hR3 (higherObsPair_mem_props hy).1
    have hmin_eq :
        extStageC p.1 * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
          min (Real.sqrt (R : ℝ))
            (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))) *
          (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card =
        min
          (extStageC p.1 * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
            Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card)
          (extStageC p.1 * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
            Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
            (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card) := by
      have hfac1 : 0 ≤ extStageC p.1 * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card := by
        unfold extStageC; positivity
      have hfac2 : 0 ≤ (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card := by
        have : (1 : ℝ) ≤ (R : ℝ) + 2 := by linarith [(show (0 : ℝ) ≤ R by positivity)]
        exact pow_nonneg (Real.log_nonneg this) _
      rw [mul_min_of_nonneg _ _ hfac1, min_mul_of_nonneg _ _ hfac2]
    rw [hmin_eq]
    exact hbound.trans (le_min h1 h2)

/-- Global pair extension grid (port of `global_local_ext_grid`). -/
theorem global_local_ext_grid_pair :
    ∃ s : Bits, ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ J : ℕ, ∀ j ≥ J,
      LocalExtGridGoodPair s A C (2 ^ j) := by
  classical
  obtain ⟨N₁, hN₁, hCount⟩ := prime_counting_eventually
  obtain ⟨N₂, hN₂, hvar⟩ := variance_eventually
  let N := max 16 (max N₁ N₂)
  have hN3 : 3 ≤ N := by omega
  let J := max 4 (Nat.log 2 N + 1)
  let Good (p : HigherGapShadowAux.Stage) (s : Bits) : Prop :=
    J ≤ p.2 → LocalExtGridGoodPair s p.1 (extStageC p.1) (2 ^ p.2)
  have hh (j : ℕ) (hj : J ≤ j) : 1 ≤ j ∧ N ≤ 2 ^ j := by
    have h1 : 1 ≤ j := le_trans (by decide : 1 ≤ 4) ((le_max_left _ _).trans hj)
    have hlog : Nat.log 2 N + 1 ≤ j := (le_max_right _ _).trans hj
    exact ⟨h1, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hlog)⟩
  obtain ⟨s, hs⟩ := common_mask_of_finite_stages (fun p : HigherGapShadowAux.Stage => 2 ^ p.2 + 1) Good
    (fun p s t heq => by
      constructor <;> intro H hp
      · exact ⟨fun z hz => by
            rw [← GoldbachOffline.TwinPairShadow.grid_prefix z heq]
            exact (H hp).oldGood z hz,
          fun y hy => by
            rw [← hTest_agree y heq]
            exact (H hp).higherGood y hy⟩
      · exact ⟨fun z hz => by
            rw [GoldbachOffline.TwinPairShadow.grid_prefix z heq]
            exact (H hp).oldGood z hz,
          fun y hy => by
            rw [hTest_agree y heq]
            exact (H hp).higherGood y hy⟩)
    (fun S => by
      let U := S.filter (fun p : HigherGapShadowAux.Stage => J ≤ p.2)
      obtain ⟨s, hs⟩ := finite_local_ext_grid_pair hN3
        (fun R hR => hCount R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR))
        (fun R hR => hvar R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR))
        U (fun p hp => hh p.2 (mem_filter.mp hp).2)
      exact ⟨s, fun p hp hJ => hs p (mem_filter.mpr ⟨hp, hJ⟩)⟩)
  exact ⟨s, fun A => ⟨extStageC A, extStageC_pos A, J, fun j hj => hs (A, j) hj⟩⟩


/-- Every higher observation of size at least three is also a size-at-least-two
higher observation. -/
theorem higherObs_subset_higherObsPair (R A : ℕ) : higherObs R A ⊆ higherObsPair R A := by
  intro y hy
  obtain ⟨k, hk, hyk⟩ := mem_biUnion.mp hy
  have hk' := mem_Icc.mp (mem_filter.mp hk).1
  exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, hk'.2⟩, hyk⟩

/-- Pair grid goodness implies one-point-pattern grid goodness: discard the
size-two observations and relax the local minimum to the global radius. -/
theorem LocalExtGridGoodPair.toLocalExtGridGood {s : Bits} {A : ℕ} {C : ℝ} {R : ℕ}
    (hG : LocalExtGridGoodPair s A C R) : LocalExtGridGood s A C R :=
  ⟨hG.oldGood, fun y hy => hG.higherGood y (higherObs_subset_higherObsPair R A hy)⟩

/-- Pair grid goodness implies global extension grid goodness. -/
theorem LocalExtGridGoodPair.toExtGridGood {s : Bits} {A : ℕ} {C : ℝ} {R : ℕ}
    (hC : 0 ≤ C) (hG : LocalExtGridGoodPair s A C R) : ExtGridGood s A C R :=
  hG.toLocalExtGridGood.toExtGridGood hC

end

end PairGridScratch

end Conjectures.TwinPrimes.LocalPatternDiscrepancyAux


/-!
# Scratch: local higher-order radius bound for gap-two patterns of size ≥ 2

Port of `local_higher_radius_of_grid` from
`Conjectures/TwinPrimes/RedALocalPatternDiscrepancy.lean` to patterns of
cardinality at least 2, with the log-log size condition `hsz` replaced by plain
membership in `Icc 2 R` (i.e. `2 ≤ T.card ≤ R`).

The only structural differences from the original proof:

* the admissible higher-observation set uses `validSizesPair R = Icc 2 R`
  instead of `validSizes R = (Icc 3 R).filter (fun k => k^2 ≤ log log (R+16))`;
  consequently `higherObsPair_mem_props` only yields `2 ≤ card`;
* the cardinality bound `T.card ≤ R` is no longer derived from `hsz`, but from
  `0 ∈ T`, the gap-two condition (which gives `2 ∉ T`) and `T ⊆ Icc 1 R`:
  `T ⊆ insert 0 ((Icc 1 R).erase 2)`, so `card T ≤ 1 + (R - 1) = R`
  (this needs `R ≥ 2`; for `R ≤ 1` the filtered window is empty and the
  estimate is trivial — handled as a separate case so the statement needs no
  extra `2 ≤ R` hypothesis).
-/

noncomputable section

namespace PairRadiusScratch

open Finset
open scoped BigOperators

open LinnikShiftShadow
open GoldbachOffline.TwinShadowGrid
open GoldbachOffline.TwinPairShadow
open Conjectures.TwinPrimes.HigherGapShadowAux

/-- Admissible pattern sizes for the two-point (and higher) window discrepancy:
all sizes from 2 to `R`, with no log-log restriction. -/
def validSizesPair (R : ℕ) : Finset ℕ := Finset.Icc 2 R

/-- Higher-order observations over patterns of size at least 2. -/
def higherObsPair (R A : ℕ) : Finset (HigherObs R) :=
  (validSizesPair R).biUnion (higherObsAt R A)

theorem higherObsPair_mem_props {R A : ℕ} {y : HigherObs R} (hy : y ∈ higherObsPair R A) :
    2 ≤ (hPattern y).card ∧ (hPattern y).card ≤ R ∧
      0 ∈ hPattern y ∧ ∀ h ∈ hPattern y, ∀ h' ∈ hPattern y, h + 2 ≠ h' := by
  obtain ⟨k, hk, hyk⟩ := mem_biUnion.mp hy
  have hkIcc := mem_Icc.mp hk
  have hTmem := (mem_product.mp (mem_product.mp hyk).2).1
  have hTcard := (mem_powersetCard.mp (mem_filter.mp hTmem).1).2
  have hTprop := (mem_filter.mp hTmem).2
  change 2 ≤ y.2.1.card ∧ y.2.1.card ≤ R ∧ 0 ∈ y.2.1 ∧ ∀ h ∈ y.2.1, ∀ h' ∈ y.2.1, h + 2 ≠ h'
  rw [hTcard]
  exact ⟨hkIcc.1, hkIcc.2, hTprop.1, hTprop.2⟩

theorem hTest_mean_pair {R A : ℕ} {y : HigherObs R} (hy : y ∈ higherObsPair R A) :
    av (R + 1) (hTest R y) = 0 := by
  have hprop := higherObsPair_mem_props hy
  have hcut : ∀ n ∈ hCutSet R y, ∀ h ∈ hPattern y, n + h < R + 1 := by
    intro n hn h hh
    exact Nat.lt_succ_of_le ((mem_filter.mp hn).2 h hh)
  change av (R + 1) (fun s => hTest R y s) = 0
  simp_rw [hTest_eq, sub_eq_add_neg, av_add, av_const]
  rw [mean_higherSum hcut hprop.2.2.2, add_neg_cancel]

theorem local_higher_radius_of_grid_pair {R A : ℕ}
    {s : Bits} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ y ∈ higherObsPair R A,
      |hTest R y s| ≤ C * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
        min (Real.sqrt (R : ℝ))
          (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))) *
        (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card)
    {l u q a : ℕ} (hl : l ≤ R) (hu : u ≤ R) (_hq : 0 < q) (hqR : q ≤ R) (ha : a < q)
    {t θ : ℝ} (ht : |t| ≤ (R : ℝ) ^ A) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {T : Finset ℕ} (h0 : 0 ∈ T) (h2 : 2 ≤ T.card)
    (hgap : ∀ h ∈ T, ∀ h' ∈ T, h + 2 ≠ h')
    (hTR : ∀ h ∈ T, h ≤ R) :
    ‖higherError s ((GoldbachOffline.TwinShadowGrid.window l u q a).filter
        (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
      (2 * C + 36) * (2 * (T.card : ℝ)) ^ T.card *
        Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) *
          Real.log ((R : ℝ) + 2)) *
        (Real.log ((R : ℝ) + 2)) ^ T.card := by
  by_cases hR2 : 2 ≤ R
  · have hR1 : 1 ≤ R := by omega
    have hcardR : T.card ≤ R := by
      have h2not : 2 ∉ T := by
        intro hmem
        exact hgap 0 h0 2 hmem (by norm_num)
      have hTsub : T ⊆ insert 0 ((Finset.Icc 1 R).erase 2) := by
        intro h hh
        rcases eq_or_ne h 0 with hzero | hne
        · rw [hzero]
          exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          rw [mem_erase]
          refine ⟨?_, mem_Icc.mpr ⟨?_, hTR h hh⟩⟩
          · rintro rfl
            exact h2not hh
          · omega
      calc
        T.card ≤ (insert 0 ((Finset.Icc 1 R).erase 2)).card := card_le_card hTsub
        _ ≤ ((Finset.Icc 1 R).erase 2).card + 1 := card_insert_le _ _
        _ = ((Finset.Icc 1 R).card - 1) + 1 := by
            rw [card_erase_of_mem (mem_Icc.mpr ⟨by norm_num, hR2⟩)]
        _ = R := by
            rw [Nat.card_Icc]
            omega
    have hTmem : T ∈ validPatterns R T.card := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, rfl⟩, h0, hgap⟩
      intro h hh
      exact mem_range.mpr (by have := hTR h hh; omega)
    have hKmem : T.card ∈ validSizesPair R := mem_Icc.mpr ⟨h2, hcardR⟩
    let S := (GoldbachOffline.TwinShadowGrid.window l u q a).filter
      (fun n => ∀ h ∈ T, n + h ≤ R)
    let c : ℕ → ℂ := fun n =>
      ((((∏ h ∈ T, mask s (n + h)) -
        (∏ h ∈ T, GoldbachOffline.TwinPairShadow.w (n + h))) : ℝ) : ℂ)
    let L := Real.log ((R : ℝ) + 2)
    have hL : 0 ≤ L := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ R := by positivity
      linarith
    have hL1 : 1 ≤ L := by
      have hR4 : Real.exp 1 ≤ (R : ℝ) + 2 := by
        have hR2' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
        linarith [Real.exp_one_lt_d9]
      have hlog := Real.log_le_log (Real.exp_pos 1) hR4
      simpa [Real.log_exp] using hlog
    have hS_le_W : (S.card : ℝ) ≤
        ((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hs : S ⊆ Finset.Icc 1 R :=
      (Finset.filter_subset _ _).trans (window_subset hu)
    have hgrid : ∀ j ∈ tGrid R A, ∀ k ∈ thetaGrid R,
        ‖phaseSum S c ((j : ℝ) / (R : ℝ) ^ 3) ((k : ℝ) / (R : ℝ) ^ 3)‖ ≤
          2 * (C * (2 * (T.card : ℝ)) ^ T.card *
            Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
            L ^ T.card) := by
      intro j hj k hk
      have hc (b : Bool) :
          |GoldbachOffline.TwinPairShadow.coord b
              (higherError s S T ((j : ℝ) / (R : ℝ) ^ 3) ((k : ℝ) / (R : ℝ) ^ 3))| ≤
            C * (2 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
              L ^ T.card := by
        let y : HigherObs R :=
          (hSlots R l u q a hl hu hqR (ha.le.trans hqR), T, j, k, b)
        have hy : y ∈ higherObsPair R A :=
          mem_biUnion.mpr ⟨T.card, hKmem, mem_product.mpr ⟨mem_univ _,
            mem_product.mpr ⟨hTmem, mem_product.mpr ⟨hj, mem_product.mpr ⟨hk, mem_univ _⟩⟩⟩⟩⟩
        have hgood := hG y hy
        have hcut_eq : hCutSet R y = S := by
          unfold hCutSet hWindow
          change (GoldbachOffline.TwinShadowGrid.window (y.1 0).val (y.1 1).val
            (y.1 2).val (y.1 3).val).filter
            (fun n => ∀ h ∈ T, n + h ≤ R) = S
          have hy0 : (y.1 0).val = l := rfl
          have hy1 : (y.1 1).val = u := rfl
          have hy2 : (y.1 2).val = q := rfl
          have hy3 : (y.1 3).val = a := rfl
          rw [hy0, hy1, hy2, hy3]
        have hmin : min (Real.sqrt (R : ℝ))
            (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * L)) ≤
              Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) := by
          refine (min_le_right _ _).trans (Real.sqrt_le_sqrt ?_)
          rw [hcut_eq]
          gcongr
        calc
          |GoldbachOffline.TwinPairShadow.coord b
              (higherError s S T ((j : ℝ) / (R : ℝ) ^ 3) ((k : ℝ) / (R : ℝ) ^ 3))|
            ≤ C * (2 * (T.card : ℝ)) ^ T.card *
                min (Real.sqrt (R : ℝ))
                  (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * L)) *
                L ^ T.card := hgood
          _ ≤ C * (2 * (T.card : ℝ)) ^ T.card *
                Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
                L ^ T.card := by
              gcongr
      exact norm_le_of_coords (hc true) (hc false)
    have hp := norm_le_of_grid_bounds R A hR1 S hs c ((2 * L) ^ T.card)
      (2 * (C * (2 * (T.card : ℝ)) ^ T.card *
        Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
        L ^ T.card))
      (by positivity) (fun n hn => higher_coeff_bound hR1 s T (mem_filter.mp hn).2)
      ht hθ0 hθ1 hgrid
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hsqrt1 : 1 ≤ Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) :=
      Real.le_sqrt_of_sq_le (by
        have hw0 : (0 : ℝ) ≤ (GoldbachOffline.TwinShadowGrid.window l u q a).card :=
          Nat.cast_nonneg _
        nlinarith)
    have hmesh : 9 * (2 * L) ^ T.card / (R : ℝ) ≤
        36 * (2 * (T.card : ℝ)) ^ T.card *
          Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
          L ^ T.card := by
      have hk1 : (1 : ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
      have h2k : (2 : ℝ) ^ T.card ≤ (2 * (T.card : ℝ)) ^ T.card :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      have hdiv : 9 * (2 * L) ^ T.card / (R : ℝ) ≤ 9 * (2 * L) ^ T.card :=
        div_le_self (by positivity) hR'
      rw [mul_pow] at hdiv
      have hle1 : 9 * ((2 : ℝ) ^ T.card * L ^ T.card) ≤
          9 * (2 * (T.card : ℝ)) ^ T.card *
            Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
            L ^ T.card := by
        have : (2 : ℝ) ^ T.card * L ^ T.card ≤
            (2 * (T.card : ℝ)) ^ T.card *
              (Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
                L ^ T.card) := by
          calc
            (2 : ℝ) ^ T.card * L ^ T.card = (2 : ℝ) ^ T.card * (1 * L ^ T.card) := by ring
            _ ≤ (2 * (T.card : ℝ)) ^ T.card *
                  (Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
                    L ^ T.card) := by gcongr
        linarith
      have hnn : 0 ≤ (2 * (T.card : ℝ)) ^ T.card *
          Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
          L ^ T.card := by positivity
      rw [mul_pow]
      linarith
    change ‖phaseSum S c t θ‖ ≤
      (2 * C + 36) * (2 * (T.card : ℝ)) ^ T.card *
        Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) *
        L ^ T.card
    linarith
  · -- Degenerate case `R ≤ 1`: the filtered window is empty.
    have hRle : R ≤ 1 := by omega
    have hex : ∃ h' ∈ T, 1 ≤ h' := by
      have h2' : 1 < T.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2'
      rcases eq_or_ne a 0 with ha0 | ha0
      · exact ⟨b, hb, by omega⟩
      · exact ⟨a, ha, by omega⟩
    obtain ⟨h', hh', hh'1⟩ := hex
    have hSempty : (GoldbachOffline.TwinShadowGrid.window l u q a).filter
        (fun n => ∀ h ∈ T, n + h ≤ R) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hnW : n ∈ GoldbachOffline.TwinShadowGrid.window l u q a := (mem_filter.mp hn).1
      have hnR : n + h' ≤ R := (mem_filter.mp hn).2 h' hh'
      have hn1 : 1 ≤ n := (mem_Icc.mp (window_subset hu hnW)).1
      omega
    rw [hSempty]
    have hzero : higherError s ∅ T t θ = 0 := by simp [higherError]
    rw [hzero, norm_zero]
    have hlog : 0 ≤ Real.log ((R : ℝ) + 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ R := by positivity
      linarith
    have h1 : 0 ≤ 2 * C + 36 := by linarith
    have h2sq : 0 ≤ (2 * (T.card : ℝ)) ^ T.card := by positivity
    have h3 : 0 ≤ Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) *
        Real.log ((R : ℝ) + 2)) := Real.sqrt_nonneg _
    have h4 : 0 ≤ (Real.log ((R : ℝ) + 2)) ^ T.card := pow_nonneg hlog _
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2sq) h3) h4

end PairRadiusScratch

end

/-! ## The frozen two-point window discrepancy theorem

`RedATwoPointWindowDiscrepancyAux` is the frozen statement proved from the pair
extension grid `global_local_ext_grid_pair` plus the local radius bound for
patterns of size two.  The root-level theorem at the end re-exports it under the
frozen name `Conjectures.TwinPrimes.RedATwoPointWindowDiscrepancy`. -/

namespace Conjectures.TwinPrimes.LocalPatternDiscrepancyAux

open Finset
open scoped BigOperators
open LinnikShiftShadow
open GoldbachOffline.TwinPairShadow
open Conjectures.TwinPrimes.HigherGapShadowAux
open PairGridScratch
open PairTailScratch

noncomputable section

/-- Window rewrite used in the higher block of the dependency proof. -/
private theorem higher_subwindow_pair {l u q a X R : ℕ} {T : Finset ℕ}
    (h0 : 0 ∈ T) (hTX : ∀ h ∈ T, h ≤ X) (hXR : X ≤ R) :
    (window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X) =
      (window l (min u (X - T.sup id)) q a).filter (fun n => ∀ h ∈ T, n + h ≤ R) := by
  have hsup : T.sup id ≤ X := Finset.sup_le fun h hh => hTX h hh
  ext n
  simp only [window, mem_filter, mem_Ioc, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hl, hu⟩, hmod⟩, hall⟩
    have hle : ∀ h ∈ T, h ≤ X - n := fun h hh => by have := hall h hh; omega
    have hsup' : T.sup id ≤ X - n := Finset.sup_le hle
    have hnX : n ≤ X := by have := hall 0 h0; omega
    refine ⟨⟨⟨hl, hu, by omega⟩, hmod⟩, fun h hh => ?_⟩
    have := hall h hh
    omega
  · rintro ⟨⟨⟨hl, hu, hcut⟩, hmod⟩, _⟩
    refine ⟨⟨⟨hl, hu⟩, hmod⟩, fun h hh => ?_⟩
    have hle : h ≤ T.sup id := Finset.le_sup (f := id) hh
    omega

/-- Dyadic rounding. -/
private theorem next_dyadic_pair {X : ℕ} (hX : 0 < X) :
    X < 2 ^ (Nat.log 2 X + 1) ∧ 2 ^ (Nat.log 2 X + 1) ≤ 2 * X := by
  constructor
  · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  · rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hX.ne')

/-- Scale comparison between the dyadic radius and the target scale. -/
private theorem sqrt_log_scales_pair {X R : ℕ} (hX : 4 ≤ X) (hXR : X ≤ R) (hR : R ≤ 2 * X) :
    Real.sqrt (R : ℝ) ≤ 2 * Real.sqrt (X : ℝ) ∧
      0 ≤ Real.log ((R : ℝ) + 2) ∧ 0 ≤ Real.log ((X : ℝ) + 2) ∧
      Real.log ((R : ℝ) + 2) ≤ 2 * Real.log ((X : ℝ) + 2) := by
  have hXr : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hXRr : (X : ℝ) ≤ R := by exact_mod_cast hXR
  have hRr : (R : ℝ) ≤ 2 * X := by exact_mod_cast hR
  have hX0 : (0 : ℝ) ≤ X := by positivity
  refine ⟨?_, Real.log_nonneg (by linarith), Real.log_nonneg (by linarith), ?_⟩
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hX0]⟩
  · have h : (R : ℝ) + 2 ≤ ((X : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg (X : ℝ)]
    have hh := Real.log_le_log (show 0 < (R : ℝ) + 2 by positivity) h
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh

/-- The two filters used for the pattern `{0, h}` agree. -/
private theorem pair_pattern_filter {l u q a X R h : ℕ} :
    (window l (min u (X - h)) q a).filter (fun n => ∀ k ∈ ({0, h} : Finset ℕ), n + k ≤ R) =
      (window l (min u (X - h)) q a).filter (fun n => n + h ≤ R) := by
  apply Finset.filter_congr
  intro n _
  constructor
  · intro H
    exact H h (by simp)
  · intro H k hk
    rcases (by simpa using hk : k = 0 ∨ k = h) with rfl | rfl
    · exact le_trans (Nat.le_add_right n h) H
    · exact H

/-- The two window definitions used in the development coincide. -/
private theorem windowEq (l u q a : ℕ) :
    GoldbachOffline.TwinShadowGrid.window l u q a
      = GoldbachOffline.TwinPairShadow.window l u q a := rfl

/-- A two-point higher error is the corresponding second-order error. -/
private theorem higherError_pair_eq (s : Bits) (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (t θ : ℝ) :
    higherError s S ({0, h} : Finset ℕ) t θ = secondError s S h t θ := by
  simp [higherError, secondError, Finset.prod_insert, hh.ne]

set_option maxHeartbeats 1000000 in
theorem RedATwoPointWindowDiscrepancyAux : (by
  classical
  exact
    let w := fun n : ℕ => if 3<n ∧ Nat.Prime n then Real.log (n : ℝ) else 0
    let E := fun (t θ : ℝ) (n : ℕ) => Complex.exp
      (((t*Real.log (n : ℝ) + 2*Real.pi*θ*n : ℝ) : ℂ)*Complex.I)
    ∃ b : ℕ → ℝ,
      (∀ n, 0≤b n ∧ b n≤2*w n ∧ b n*b (n+2)=0) ∧
      ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X≥X₀,
        ∀ l u q a : ℕ, l≤u → u≤X → 0<q → q≤X → a<q →
        ∀ t θ : ℝ, |t|≤(X : ℝ)^A → 0≤θ → θ≤1 →
          let W := (Finset.Ioc l u).filter (fun n => Nat.mod n q = a)
          ‖∑ n ∈ W, ((b n-w n : ℝ) : ℂ)*E t θ n‖ ≤
            C*Real.sqrt (X : ℝ)*Real.log ((X : ℝ)+2) ∧
          (∀ T : Finset ℕ, 0 ∈ T → 3 ≤ T.card →
            (T.card : ℝ)^2 ≤ Real.log (Real.log ((X : ℝ)+16)) →
            (∀ h ∈ T, ∀ k ∈ T, h+2 ≠ k) →
            ‖∑ n ∈ W.filter (fun n => ∀ h ∈ T, n+h ≤ X),
              (((∏ h ∈ T, b (n+h)) - (∏ h ∈ T, w (n+h)) : ℝ) : ℂ) * E t θ n‖ ≤
              C*(8*(T.card : ℝ))^T.card*
                min (Real.sqrt (X : ℝ)) (Real.sqrt (((W.card : ℝ)+1)*Real.log ((X : ℝ)+2)))*(Real.log ((X : ℝ)+2))^T.card) ∧
          ∀ h : ℕ, 0<h → h≠2 →
            ‖∑ n ∈ W.filter (fun n => n+h≤X),
              ((b n*b (n+h)-w n*w (n+h) : ℝ) : ℂ)*E t θ n‖ ≤
                C*min (Real.sqrt (X : ℝ)) (Real.sqrt (((W.card : ℝ)+1)*Real.log ((X : ℝ)+2)))*(Real.log ((X : ℝ)+2))^2) := by
  classical
  obtain ⟨s, hs⟩ := global_local_ext_grid_pair
  refine ⟨mask s, fun n => ⟨(mask_bounds s n).1, (mask_bounds s n).2, kills_twin s n⟩, ?_⟩
  intro A
  obtain ⟨C, hC, J, hJ⟩ := hs A
  let C' : ℝ := 2 * C + 36
  have hC' : 0 < C' := by dsimp only [C']; positivity
  let C_final : ℝ := 8 * C' * 256
  have hCfinal : 0 < C_final := by dsimp only [C_final]; positivity
  have hle_final : 8 * C' ≤ C_final := by dsimp only [C_final]; nlinarith [hC'.le]
  refine ⟨C_final, hCfinal, max 16 (2 ^ J), le_trans (by decide : 4 ≤ 16) (le_max_left _ _), ?_⟩
  intro X hX l u q a hlu hu hq hqX ha t θ ht hθ0 hθ1
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX4 : 4 ≤ X := by omega
  have hXJ : 2 ^ J ≤ X := (le_max_right _ _).trans hX
  let j := Nat.log 2 X + 1
  let R := 2 ^ j
  have hnext := next_dyadic_pair (show 0 < X by omega)
  have hXR : X < R := hnext.1
  have hXRle : X ≤ R := hXR.le
  have hR2X : R ≤ 2 * X := hnext.2
  have hR16 : 16 ≤ R := hX16.trans hXRle
  have hjJ : J ≤ j := by
    by_contra hlt
    have hlt' : j < J := Nat.lt_of_not_ge hlt
    have hpow : 2 ^ j < 2 ^ J := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt'
    omega
  have hG : LocalExtGridGoodPair s A C R := hJ j hjJ
  have hEG : ExtGridGood s A C R := hG.toExtGridGood hC.le
  have hRG := radius_of_grid (by omega : 1 ≤ R) hEG.oldGood
  have hsc := sqrt_log_scales_pair hX4 hXRle hR2X
  have hSqrt := hsc.1
  have hL0 := hsc.2.1
  have hLX0 := hsc.2.2.1
  have hL := hsc.2.2.2
  have htR : |t| ≤ (R : ℝ) ^ A := by
    have hXRr : (X : ℝ) ≤ R := by exact_mod_cast hXRle
    exact ht.trans (pow_le_pow_left₀ (by positivity) hXRr A)
  have hlR : l ≤ R := hlu.trans (hu.trans hXRle)
  have huR : u ≤ R := hu.trans hXRle
  have hqR : q ≤ R := hqX.trans hXRle
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hRG.linearGood l u q a hlR huR hq hqR ha t θ htR hθ0 hθ1
    refine h1.trans ?_
    calc
      C' * Real.sqrt (R : ℝ) * Real.log ((R : ℝ) + 2)
        ≤ C' * (2 * Real.sqrt (X : ℝ)) * (2 * Real.log ((X : ℝ) + 2)) := by gcongr
      _ = 4 * C' * Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) := by ring
      _ ≤ C_final * Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) := by
          have hnn : 0 ≤ Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) :=
            mul_nonneg (Real.sqrt_nonneg _) hLX0
          have h4 : 4 * C' ≤ C_final := by dsimp only [C_final]; nlinarith [hC'.le]
          nlinarith [mul_le_mul_of_nonneg_right h4 hnn]
  · intro T h0 h3 hsz hgap
    by_cases hTX : ∀ h ∈ T, h ≤ X
    · have hszR : (T.card : ℝ) ^ 2 ≤ Real.log (Real.log ((R : ℝ) + 16)) := by
        refine hsz.trans (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < X + 16 by omega))) ?_)
        exact Real.log_le_log (by positivity) (by exact_mod_cast (show X + 16 ≤ R + 16 by omega))
      have hsub := higher_subwindow_pair (l := l) (u := u) (q := q) (a := a) h0 hTX hXRle
      change ‖higherError s ((window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X)) T t θ‖ ≤ _
      rw [hsub]
      have hLpow : (Real.log ((R : ℝ) + 2)) ^ T.card ≤ (2 * Real.log ((X : ℝ) + 2)) ^ T.card :=
        pow_le_pow_left₀ hL0 hL T.card
      have h2k : (2 * (T.card : ℝ)) ^ T.card * (2 : ℝ) ^ T.card = (4 * (T.card : ℝ)) ^ T.card := by
        rw [← mul_pow]; congr 1; ring
      have h48 : (4 * (T.card : ℝ)) ^ T.card ≤ (8 * (T.card : ℝ)) ^ T.card :=
        pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) T.card]) _
      have hb_global :
          ‖higherError s ((window l (min u (X - T.sup id)) q a).filter
              (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
            C_final * (8 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
              (Real.log ((X : ℝ) + 2)) ^ T.card := by
        have hb := higher_radius_of_grid (u := min u (X - T.sup id)) hR16 hC.le hEG
          ((hlu.trans hu).trans hXRle) ((min_le_left u (X - T.sup id)).trans huR)
          hq hqR ha htR hθ0 hθ1 h0 h3 hszR hgap (fun h hh => (hTX h hh).trans hXRle)
        refine hb.trans ?_
        calc
          C' * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ T.card
            ≤ C' * (2 * (T.card : ℝ)) ^ T.card * (2 * Real.sqrt (X : ℝ)) *
                (2 * Real.log ((X : ℝ) + 2)) ^ T.card := by gcongr
          _ = (2 * C') * ((2 * (T.card : ℝ)) ^ T.card * (2 : ℝ) ^ T.card) *
                Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ T.card := by
              rw [mul_pow]; ring
          _ = (2 * C') * (4 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by rw [h2k]
          _ ≤ (8 * C') * (8 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by
              gcongr
              linarith
          _ ≤ C_final * (8 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by
              have hnn : 0 ≤ (8 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
                  (Real.log ((X : ℝ) + 2)) ^ T.card :=
                mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (pow_nonneg hLX0 _)
              nlinarith [mul_le_mul_of_nonneg_right hle_final hnn]
      have hb_local :
          ‖higherError s ((window l (min u (X - T.sup id)) q a).filter
              (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
            C_final * (8 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
              (Real.log ((X : ℝ) + 2)) ^ T.card := by
        have hb := local_higher_radius_of_grid (u := min u (X - T.sup id)) hR16 hC.le
          hG.toLocalExtGridGood
          ((hlu.trans hu).trans hXRle) ((min_le_left u (X - T.sup id)).trans huR)
          hq hqR ha htR hθ0 hθ1 h0 h3 hszR hgap (fun h hh => (hTX h hh).trans hXRle)
        have hWsub : (window l (min u (X - T.sup id)) q a).card ≤
            (window l u q a).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [window, mem_filter, mem_Ioc, le_min_iff] at hn ⊢
          exact ⟨⟨hn.1.1, hn.1.2.1⟩, hn.2⟩
        have hWsubR : ((window l (min u (X - T.sup id)) q a).card : ℝ) ≤
            (window l u q a).card := by
          exact_mod_cast hWsub
        have hsqrtW :
            Real.sqrt ((((window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) ≤
              2 * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
          have h1 : (((window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2) ≤
              4 * ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
            have hw0 : (0 : ℝ) ≤ (window l u q a).card := Nat.cast_nonneg _
            nlinarith
          calc
            Real.sqrt ((((window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))
              ≤ Real.sqrt (4 * ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) :=
                Real.sqrt_le_sqrt h1
            _ = 2 * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        refine hb.trans ?_
        calc
          C' * (2 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
              (Real.log ((R : ℝ) + 2)) ^ T.card
            ≤ C' * (2 * (T.card : ℝ)) ^ T.card *
                (2 * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
                (2 * Real.log ((X : ℝ) + 2)) ^ T.card := by gcongr
          _ = (2 * C') * ((2 * (T.card : ℝ)) ^ T.card * (2 : ℝ) ^ T.card) *
                Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by
              rw [mul_pow]; ring
          _ = (2 * C') * (4 * (T.card : ℝ)) ^ T.card *
                Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by rw [h2k]
          _ ≤ (8 * C') * (8 * (T.card : ℝ)) ^ T.card *
                Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by
              gcongr
              linarith
          _ ≤ C_final * (8 * (T.card : ℝ)) ^ T.card *
                Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by
              have hnn : 0 ≤ (8 * (T.card : ℝ)) ^ T.card *
                  Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                  (Real.log ((X : ℝ) + 2)) ^ T.card :=
                mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (pow_nonneg hLX0 _)
              nlinarith [mul_le_mul_of_nonneg_right hle_final hnn]
      have hmin_eq :
          C_final * (8 * (T.card : ℝ)) ^ T.card *
            min (Real.sqrt (X : ℝ))
              (Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
            (Real.log ((X : ℝ) + 2)) ^ T.card =
          min
            (C_final * (8 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
              (Real.log ((X : ℝ) + 2)) ^ T.card)
            (C_final * (8 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
              (Real.log ((X : ℝ) + 2)) ^ T.card) := by
        have hfac1 : 0 ≤ C_final * (8 * (T.card : ℝ)) ^ T.card := by positivity
        have hfac2 : 0 ≤ (Real.log ((X : ℝ) + 2)) ^ T.card := pow_nonneg hLX0 _
        rw [mul_min_of_nonneg _ _ hfac1, min_mul_of_nonneg _ _ hfac2]
      change ‖higherError s ((window l (min u (X - T.sup id)) q a).filter
          (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
        C_final * (8 * (T.card : ℝ)) ^ T.card *
          min (Real.sqrt (X : ℝ))
            (Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
          (Real.log ((X : ℝ) + 2)) ^ T.card
      rw [hmin_eq]
      exact le_min hb_global hb_local
    · push Not at hTX
      obtain ⟨hbad, hhbad, hgt⟩ := hTX
      have hz : (window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have := (mem_filter.mp hn).2 hbad hhbad
        omega
      change ‖higherError s ((window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X)) T t θ‖ ≤ _
      rw [hz, higherError, Finset.sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCfinal.le (by positivity))
        (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (pow_nonneg hLX0 _)
  · intro h hh h2
    by_cases hXh : h ≤ X
    · have hsub : (window l u q a).filter (fun n => n + h ≤ X) =
          (window l (min u (X - h)) q a).filter (fun n => n + h ≤ R) := by
        ext n
        simp only [window, mem_filter, mem_Ioc, le_min_iff]
        omega
      change ‖secondError s ((window l u q a).filter (fun n => n + h ≤ X)) h t θ‖ ≤ _
      rw [hsub]
      have hglobal : ‖secondError s ((window l (min u (X - h)) q a).filter
          (fun n => n + h ≤ R)) h t θ‖ ≤
          C_final * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 2 := by
        refine (hRG.pairGood l (min u (X - h)) q a h ((hlu.trans hu).trans hXRle)
          ((min_le_left _ _).trans huR) hq hqR ha hh h2 (hXh.trans hXRle) t θ htR hθ0 hθ1).trans ?_
        calc
          C' * Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ 2
            ≤ C' * (2 * Real.sqrt (X : ℝ)) * (2 * Real.log ((X : ℝ) + 2)) ^ 2 := by gcongr
          _ = 8 * C' * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 2 := by ring
          _ ≤ C_final * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 2 := by
              have hnn : 0 ≤ Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 2 :=
                mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hLX0 _)
              nlinarith [mul_le_mul_of_nonneg_right hle_final hnn]
      have hTcard : ({0, h} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hh.ne]), Finset.card_singleton]
      have h0T : (0 : ℕ) ∈ ({0, h} : Finset ℕ) := by simp
      have h2T : 2 ≤ ({0, h} : Finset ℕ).card := by rw [hTcard]
      have hgapT : ∀ k ∈ ({0, h} : Finset ℕ), ∀ k' ∈ ({0, h} : Finset ℕ), k + 2 ≠ k' := by
        intro k hk k' hk'
        simp only [mem_insert, mem_singleton] at hk hk'
        rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> omega
      have hTRT : ∀ k ∈ ({0, h} : Finset ℕ), k ≤ R := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · omega
        · exact hXh.trans hXRle
      have hloc := PairRadiusScratch.local_higher_radius_of_grid_pair (R := R) (A := A) (s := s)
        (l := l) (u := min u (X - h)) (q := q) (a := a)
        hC.le
        (fun y hy => hG.higherGood y
          (by simpa [PairRadiusScratch.higherObsPair, PairRadiusScratch.validSizesPair,
            PairTailScratch.higherObsPair, PairTailScratch.validSizesPair] using hy))
        ((hlu.trans hu).trans hXRle) ((min_le_left _ _).trans huR) hq hqR ha
        htR hθ0 hθ1 (T := ({0, h} : Finset ℕ)) h0T h2T hgapT hTRT
      rw [windowEq] at hloc
      rw [pair_pattern_filter] at hloc
      rw [higherError_pair_eq s _ hh] at hloc
      rw [hTcard] at hloc
      have hloc' : ‖secondError s ((window l (min u (X - h)) q a).filter
          (fun n => n + h ≤ R)) h t θ‖ ≤
          (2 * C + 36) * (2 * (2 : ℝ)) ^ 2 *
            Real.sqrt ((((window l (min u (X - h)) q a).card : ℝ) + 1) *
              Real.log ((R : ℝ) + 2)) *
            (Real.log ((R : ℝ) + 2)) ^ 2 := by
        simpa using hloc
      have hWsub : (window l (min u (X - h)) q a).card ≤ (window l u q a).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [window, mem_filter, mem_Ioc, le_min_iff] at hn ⊢
        exact ⟨⟨hn.1.1, hn.1.2.1⟩, hn.2⟩
      have hWsubR : ((window l (min u (X - h)) q a).card : ℝ) ≤ (window l u q a).card := by
        exact_mod_cast hWsub
      have hsqrtW :
          Real.sqrt ((((window l (min u (X - h)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) ≤
            2 * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
        have h1 : (((window l (min u (X - h)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2) ≤
            4 * ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
          have hw0 : (0 : ℝ) ≤ (window l u q a).card := Nat.cast_nonneg _
          nlinarith
        calc
          Real.sqrt ((((window l (min u (X - h)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))
            ≤ Real.sqrt (4 * ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) :=
              Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlocal : ‖secondError s ((window l (min u (X - h)) q a).filter
          (fun n => n + h ≤ R)) h t θ‖ ≤
          C_final * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
            (Real.log ((X : ℝ) + 2)) ^ 2 := by
        refine hloc'.trans ?_
        calc
          (2 * C + 36) * (2 * (2 : ℝ)) ^ 2 *
              Real.sqrt ((((window l (min u (X - h)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
              (Real.log ((R : ℝ) + 2)) ^ 2
            ≤ (2 * C + 36) * (2 * (2 : ℝ)) ^ 2 *
                (2 * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
                (2 * Real.log ((X : ℝ) + 2)) ^ 2 := by gcongr
          _ = C' * 128 * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ 2 := by
              have hnum : (2 * (2 : ℝ)) ^ 2 = 16 := by norm_num
              rw [show 2 * C + 36 = C' from rfl, hnum]
              ring
          _ ≤ C_final * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ 2 := by
              have hnn : 0 ≤ Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                  (Real.log ((X : ℝ) + 2)) ^ 2 :=
                mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hLX0 _)
              have h128 : C' * 128 ≤ C_final := by dsimp only [C_final]; nlinarith [hC'.le]
              nlinarith [mul_le_mul_of_nonneg_right h128 hnn]
      have hmin_eq :
          C_final * min (Real.sqrt (X : ℝ))
              (Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
            (Real.log ((X : ℝ) + 2)) ^ 2 =
          min
            (C_final * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 2)
            (C_final * Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
              (Real.log ((X : ℝ) + 2)) ^ 2) := by
        have hfac1 : 0 ≤ C_final := hCfinal.le
        have hfac2 : 0 ≤ (Real.log ((X : ℝ) + 2)) ^ 2 := pow_nonneg hLX0 _
        rw [mul_min_of_nonneg _ _ hfac1, min_mul_of_nonneg _ _ hfac2]
      change ‖secondError s ((window l (min u (X - h)) q a).filter (fun n => n + h ≤ R)) h t θ‖ ≤
        C_final * min (Real.sqrt (X : ℝ))
          (Real.sqrt ((((window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
          (Real.log ((X : ℝ) + 2)) ^ 2
      rw [hmin_eq]
      exact le_min hglobal hlocal
    · have hz : (window l u q a).filter (fun n => n + h ≤ X) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have := (mem_filter.mp hn).2
        omega
      change ‖secondError s ((window l u q a).filter (fun n => n + h ≤ X)) h t θ‖ ≤ _
      rw [hz, secondError, Finset.sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg hCfinal.le
        (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (pow_nonneg hLX0 _)

end

end Conjectures.TwinPrimes.LocalPatternDiscrepancyAux

theorem Conjectures.TwinPrimes.RedATwoPointWindowDiscrepancy : (by
  classical
  exact
    let w := fun n : ℕ => if 3<n ∧ Nat.Prime n then Real.log (n : ℝ) else 0
    let E := fun (t θ : ℝ) (n : ℕ) => Complex.exp
      (((t*Real.log (n : ℝ) + 2*Real.pi*θ*n : ℝ) : ℂ)*Complex.I)
    ∃ b : ℕ → ℝ,
      (∀ n, 0≤b n ∧ b n≤2*w n ∧ b n*b (n+2)=0) ∧
      ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X≥X₀,
        ∀ l u q a : ℕ, l≤u → u≤X → 0<q → q≤X → a<q →
        ∀ t θ : ℝ, |t|≤(X : ℝ)^A → 0≤θ → θ≤1 →
          let W := (Finset.Ioc l u).filter (fun n => Nat.mod n q = a)
          ‖∑ n ∈ W, ((b n-w n : ℝ) : ℂ)*E t θ n‖ ≤
            C*Real.sqrt (X : ℝ)*Real.log ((X : ℝ)+2) ∧
          (∀ T : Finset ℕ, 0 ∈ T → 3 ≤ T.card →
            (T.card : ℝ)^2 ≤ Real.log (Real.log ((X : ℝ)+16)) →
            (∀ h ∈ T, ∀ k ∈ T, h+2 ≠ k) →
            ‖∑ n ∈ W.filter (fun n => ∀ h ∈ T, n+h ≤ X),
              (((∏ h ∈ T, b (n+h)) - (∏ h ∈ T, w (n+h)) : ℝ) : ℂ) * E t θ n‖ ≤
              C*(8*(T.card : ℝ))^T.card*
                min (Real.sqrt (X : ℝ)) (Real.sqrt (((W.card : ℝ)+1)*Real.log ((X : ℝ)+2)))*(Real.log ((X : ℝ)+2))^T.card) ∧
          ∀ h : ℕ, 0<h → h≠2 →
            ‖∑ n ∈ W.filter (fun n => n+h≤X),
              ((b n*b (n+h)-w n*w (n+h) : ℝ) : ℂ)*E t θ n‖ ≤
                C*min (Real.sqrt (X : ℝ)) (Real.sqrt (((W.card : ℝ)+1)*Real.log ((X : ℝ)+2)))*(Real.log ((X : ℝ)+2))^2) :=
  Conjectures.TwinPrimes.LocalPatternDiscrepancyAux.RedATwoPointWindowDiscrepancyAux
