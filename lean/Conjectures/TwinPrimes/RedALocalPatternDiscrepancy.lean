import Mathlib
import Conjectures.TwinPrimes.RedAHigherGapShadow

/-!
# Local higher-order pattern discrepancy in arithmetic progressions

Reuses and adapts the global higher-order shadow mask infrastructure from
`Conjectures.TwinPrimes.RedAHigherGapShadow` (and `Conjectures.TwinPrimes.RedAGapTwoPairShadow`)
by restricting the higher-order coin oscillation vector `localKOsc` to coins touching
`hCutSet R y + hPattern y`, yielding both the `sqrt X` bound and the local
`sqrt ((W.card + 1) * log (X + 2))` bound.
-/

noncomputable section

namespace Conjectures.TwinPrimes.LocalPatternDiscrepancyAux

open scoped BigOperators
open Finset
open LinnikShiftShadow
open GoldbachOffline.TwinShadowGrid
open GoldbachOffline.TwinCubeUnion
open GoldbachLocal.TwinMask
open GoldbachLocal.TwinNumerical
open GoldbachOffline.TwinPairShadow
open Conjectures.TwinPrimes.HigherGapShadowAux

def localCoinSet (S T : Finset ℕ) : Finset ℕ :=
  (S ×ˢ T).image (fun p => p.1 + p.2) ∪ (S ×ˢ T).image (fun p => p.1 + p.2 - 2)

theorem localCoinSet_card_le (S T : Finset ℕ) :
    (localCoinSet S T).card ≤ 2 * S.card * T.card := by
  unfold localCoinSet
  calc
    ((S ×ˢ T).image (fun p => p.1 + p.2) ∪ (S ×ˢ T).image (fun p => p.1 + p.2 - 2)).card
      ≤ ((S ×ˢ T).image (fun p => p.1 + p.2)).card +
          ((S ×ˢ T).image (fun p => p.1 + p.2 - 2)).card := Finset.card_union_le _ _
    _ ≤ (S ×ˢ T).card + (S ×ˢ T).card := by
        exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (S.card * T.card) := by
        rw [Finset.card_product]
        ring
    _ = 2 * S.card * T.card := by ring

def localKOsc (X : ℕ) (S T : Finset ℕ) (i : ℕ) : ℝ :=
  if twinStart i ∧ i ∈ localCoinSet S T then
    2 * (T.card : ℝ) * (2 * Real.log (X : ℝ)) ^ T.card
  else 0

theorem osc_higherSum_local {X : ℕ} (hX : 1 ≤ X) {S T : Finset ℕ}
    (hS : ∀ n ∈ S, ∀ h ∈ T, n + h ≤ X) (a : ℕ → ℝ) (ha : ∀ n ∈ S, |a n| ≤ 1) :
    Osc (X + 1) (localKOsc X S T) (higherSum S T a) := by
  classical
  intro i _hi s t heq
  unfold localKOsc higherSum
  rw [← Finset.sum_sub_distrib]
  by_cases htw : twinStart i ∧ i ∈ localCoinSet S T
  · rw [if_pos htw]
    let hit := T.image (fun h => i - h) ∪ T.image (fun h => i + 2 - h)
    have hzero : ∀ n ∈ S, n ∉ hit →
        (∏ h ∈ T, mask s (n + h)) * a n - (∏ h ∈ T, mask t (n + h)) * a n = 0 := by
      intro n _ hnh
      have hprod : (∏ h ∈ T, mask s (n + h)) = ∏ h ∈ T, mask t (n + h) := by
        apply prod_congr rfl
        intro h hh
        apply mask_inactive heq
        rintro ⟨_, hloc⟩
        apply hnh
        rw [mem_union]
        rcases hloc with h1 | h1
        · left; exact mem_image.mpr ⟨h, hh, by omega⟩
        · right; exact mem_image.mpr ⟨h, hh, by omega⟩
      rw [hprod, sub_self]
    have hsplit : (∑ n ∈ S, ((∏ h ∈ T, mask s (n + h)) * a n - (∏ h ∈ T, mask t (n + h)) * a n)) =
        ∑ n ∈ S.filter (fun n => n ∈ hit),
          ((∏ h ∈ T, mask s (n + h)) * a n - (∏ h ∈ T, mask t (n + h)) * a n) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : n ∈ hit
      · simp [h]
      · simp [h, hzero n hn h]
    rw [hsplit]
    have hcard : ((S.filter (fun n => n ∈ hit)).card : ℝ) ≤ 2 * (T.card : ℝ) := by
      have h1 : (S.filter (fun n => n ∈ hit)).card ≤ hit.card :=
        Finset.card_le_card (fun n hn => (mem_filter.mp hn).2)
      have h2 : hit.card ≤ (T.image (fun h => i - h)).card + (T.image (fun h => i + 2 - h)).card :=
        Finset.card_union_le _ _
      have h3 : (T.image (fun h => i - h)).card ≤ T.card := Finset.card_image_le
      have h4 : (T.image (fun h => i + 2 - h)).card ≤ T.card := Finset.card_image_le
      exact_mod_cast (show (S.filter (fun n => n ∈ hit)).card ≤ 2 * T.card by omega)
    have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    calc
      |∑ n ∈ S.filter (fun n => n ∈ hit),
          ((∏ h ∈ T, mask s (n + h)) * a n - (∏ h ∈ T, mask t (n + h)) * a n)|
        ≤ ∑ n ∈ S.filter (fun n => n ∈ hit),
            |(∏ h ∈ T, mask s (n + h)) * a n - (∏ h ∈ T, mask t (n + h)) * a n| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S.filter (fun n => n ∈ hit), (2 * Real.log (X : ℝ)) ^ T.card := by
          apply Finset.sum_le_sum
          intro n hn
          have hnS : n ∈ S := (mem_filter.mp hn).1
          rw [← sub_mul, abs_mul]
          have hbs := prod_mask_bounds hX s T (hS n hnS)
          have hbt := prod_mask_bounds hX t T (hS n hnS)
          have hdiff : |(∏ h ∈ T, mask s (n + h)) - (∏ h ∈ T, mask t (n + h))| ≤
              (2 * Real.log (X : ℝ)) ^ T.card :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact (mul_le_of_le_one_right (abs_nonneg _) (ha n hnS)).trans hdiff
      _ = ((S.filter (fun n => n ∈ hit)).card : ℝ) * (2 * Real.log (X : ℝ)) ^ T.card := by
          simp
      _ ≤ (2 * (T.card : ℝ)) * (2 * Real.log (X : ℝ)) ^ T.card :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  · rw [if_neg htw]
    have hz : ∀ n ∈ S, (∏ h ∈ T, mask s (n + h)) * a n - (∏ h ∈ T, mask t (n + h)) * a n = 0 := by
      intro n hn
      have hprod : (∏ h ∈ T, mask s (n + h)) = ∏ h ∈ T, mask t (n + h) := by
        apply prod_congr rfl
        intro h hh
        apply mask_inactive heq
        rintro ⟨htw_i, hloc⟩
        apply htw
        refine ⟨htw_i, ?_⟩
        unfold localCoinSet
        rw [mem_union]
        rcases hloc with h1 | h1
        · left
          exact mem_image.mpr ⟨(n, h), mem_product.mpr ⟨hn, hh⟩, by omega⟩
        · right
          exact mem_image.mpr ⟨(n, h), mem_product.mpr ⟨hn, hh⟩, by omega⟩
      rw [hprod, sub_self]
    rw [Finset.sum_eq_zero hz, abs_zero]

theorem local_k_var_le_global (X : ℕ) (S T : Finset ℕ) (hX : 1 ≤ X) :
    varBudget (X + 1) (localKOsc X S T) ≤ varBudget (X + 1) (kOsc X T.card) := by
  unfold varBudget localKOsc kOsc
  apply Finset.sum_le_sum
  intro i _
  have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  by_cases htw : twinStart i
  · by_cases hmem : i ∈ localCoinSet S T
    · rw [if_pos ⟨htw, hmem⟩, if_pos htw]
    · rw [if_neg (fun h => hmem h.2), if_pos htw]
      simp only [zero_pow (by decide : 2 ≠ 0)]
      positivity
  · rw [if_neg (fun h => htw h.1), if_neg htw]

theorem local_k_var_bound_window {X : ℕ} (hX : 1 ≤ X) (S T : Finset ℕ) :
    varBudget (X + 1) (localKOsc X S T) ≤
      8 * (T.card : ℝ) ^ 3 * (4 : ℝ) ^ T.card * ((S.card : ℝ) + 1) *
        (Real.log (X : ℝ)) ^ (2 * T.card) := by
  unfold varBudget localKOsc
  have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  let c : ℝ := 2 * (T.card : ℝ) * (2 * Real.log (X : ℝ)) ^ T.card
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hsum :
      (∑ i ∈ Finset.range (X + 1),
        (if twinStart i ∧ i ∈ localCoinSet S T then c else 0) ^ 2) ≤
      ∑ i ∈ localCoinSet S T, c ^ 2 := by
    calc
      (∑ i ∈ Finset.range (X + 1),
          (if twinStart i ∧ i ∈ localCoinSet S T then c else 0) ^ 2)
        ≤ ∑ i ∈ Finset.range (X + 1), (if i ∈ localCoinSet S T then c ^ 2 else 0) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hmem : i ∈ localCoinSet S T
          · by_cases htw : twinStart i
            · rw [if_pos ⟨htw, hmem⟩, if_pos hmem]
            · rw [if_neg (fun h => htw h.1), if_pos hmem]
              norm_num
              exact sq_nonneg c
          · rw [if_neg (fun h => hmem h.2), if_neg hmem]
            simp
      _ = ∑ i ∈ (Finset.range (X + 1)).filter (fun i => i ∈ localCoinSet S T), c ^ 2 := by
          rw [Finset.sum_filter]
      _ ≤ ∑ i ∈ localCoinSet S T, c ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact (Finset.mem_filter.mp hi).2
          · intro _ _ _; exact sq_nonneg c
  have hcard : ((localCoinSet S T).card : ℝ) ≤ 2 * (S.card : ℝ) * (T.card : ℝ) := by
    exact_mod_cast localCoinSet_card_le S T
  have hS1 : (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by linarith
  have h4k : ((2 : ℝ) ^ T.card) ^ 2 = (4 : ℝ) ^ T.card := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hc2 : c ^ 2 = 4 * (T.card : ℝ) ^ 2 * (4 : ℝ) ^ T.card * (Real.log (X : ℝ)) ^ (2 * T.card) := by
    dsimp only [c]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [show T.card * 2 = 2 * T.card by ring]
    rw [show (2 : ℝ) ^ (2 * T.card) = (4 : ℝ) ^ T.card by rw [pow_mul]; norm_num]
    ring
  calc
    (∑ i ∈ Finset.range (X + 1),
        (if twinStart i ∧ i ∈ localCoinSet S T then c else 0) ^ 2)
      ≤ ∑ _i ∈ localCoinSet S T, c ^ 2 := hsum
    _ = ((localCoinSet S T).card : ℝ) * c ^ 2 := by simp
    _ ≤ (2 * (S.card : ℝ) * (T.card : ℝ)) * c ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg c)
    _ ≤ (2 * ((S.card : ℝ) + 1) * (T.card : ℝ)) * c ^ 2 := by
        have : 0 ≤ (T.card : ℝ) * c ^ 2 := by positivity
        nlinarith
    _ = 8 * (T.card : ℝ) ^ 3 * (4 : ℝ) ^ T.card * ((S.card : ℝ) + 1) *
          (Real.log (X : ℝ)) ^ (2 * T.card) := by
        rw [hc2]
        ring

def localHCost (R : ℕ) (y : HigherObs R) : ℕ → ℝ :=
  localKOsc R (hCutSet R y) (hPattern y)

def localHBudget (R : ℕ) (y : HigherObs R) : ℝ :=
  Real.sqrt (min
    (8 * ((hPattern y).card : ℝ) ^ 2 * (4 : ℝ) ^ (hPattern y).card *
      (R : ℝ) * (Real.log (R : ℝ)) ^ (2 * (hPattern y).card - 1))
    (8 * ((hPattern y).card : ℝ) ^ 3 * (4 : ℝ) ^ (hPattern y).card *
      (((hCutSet R y).card : ℝ) + 1) * (Real.log (R : ℝ)) ^ (2 * (hPattern y).card)))

def localAllCost (R : ℕ) : AllObs R → ℕ → ℝ
  | Sum.inl z => gridCost R z
  | Sum.inr y => localHCost R y

def localAllBudget (R : ℕ) : AllObs R → ℝ
  | Sum.inl z => gridBudget R z
  | Sum.inr y => localHBudget R y

theorem localHTest_osc {R : ℕ} (hR : 1 ≤ R) (y : HigherObs R) :
    Osc (R + 1) (localHCost R y) (hTest R y) := by
  intro i hi s t heq
  simp only [hTest_eq, sub_sub_sub_cancel_right]
  exact osc_higherSum_local hR (fun n hn => (mem_filter.mp hn).2) (hWeight y)
    (fun n _ => hWeight_bound y n) i hi s t heq

theorem localHBudget_pos {R A : ℕ} (hR : 3 ≤ R) {y : HigherObs R} (hy : y ∈ higherObs R A) :
    0 < localHBudget R y := by
  have hk := (higherObs_mem_props hy).1
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hk0 : (0 : ℝ) < (hPattern y).card := by exact_mod_cast (show 0 < (hPattern y).card by omega)
  unfold localHBudget
  apply Real.sqrt_pos.mpr
  exact lt_min (by positivity) (by positivity)

theorem localHTest_var {R A : ℕ} (hR : 3 ≤ R) {y : HigherObs R} (hy : y ∈ higherObs R A)
    (hCount : (Nat.primeCounting R : ℝ) ≤ 2 * (R : ℝ) / Real.log (R : ℝ)) :
    varBudget (R + 1) (localHCost R y) ≤ (localHBudget R y) ^ 2 := by
  have hk := (higherObs_mem_props hy).1
  have hR1 : 1 ≤ R := by omega
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  unfold localHCost localHBudget
  rw [Real.sq_sqrt (le_min (by positivity) (by positivity))]
  refine le_min ?_ (local_k_var_bound_window hR1 (hCutSet R y) (hPattern y))
  exact (local_k_var_le_global R (hCutSet R y) (hPattern y) hR1).trans
    (k_var_bound hR (by omega) hCount)

theorem localHBudget_le_hBudget (R : ℕ) (y : HigherObs R) :
    localHBudget R y ≤ hBudget R y := by
  unfold localHBudget hBudget
  exact Real.sqrt_le_sqrt (min_le_left _ _)

theorem threshold_higher_local {A R : ℕ} (hR : 3 ≤ R) {y : HigherObs R} (hy : y ∈ higherObs R A) :
    2 * allCutoff A R (Sum.inr y) * localHBudget R y ≤
      extStageC A * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
        Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
        (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card := by
  have hk3 : 3 ≤ (hPattern y).card := (higherObs_mem_props hy).1
  let k : ℕ := (hPattern y).card
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hL0 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1.le
  have hLR : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hL20 : 0 ≤ Real.log ((R : ℝ) + 2) := le_trans hL0 hLR
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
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
    nlinarith [show (0 : ℝ) ≤ A by positivity]
  have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hbud_le : localHBudget R y ≤
      Real.sqrt (8 * (k : ℝ) ^ 3 * (4 : ℝ) ^ k * (((hCutSet R y).card : ℝ) + 1) *
        (Real.log (R : ℝ)) ^ (2 * k)) := by
    unfold localHBudget
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hcut_pos : 0 ≤ (2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log (R : ℝ) := by positivity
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

structure LocalExtGridGood (s : Bits) (A : ℕ) (C : ℝ) (R : ℕ) : Prop where
  oldGood : GridGood s A C R
  higherGood : ∀ y ∈ higherObs R A,
    |hTest R y s| ≤ C * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
      min (Real.sqrt (R : ℝ)) (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))) *
      (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card

theorem LocalExtGridGood.toExtGridGood {s : Bits} {A : ℕ} {C : ℝ} {R : ℕ}
    (hC : 0 ≤ C) (hG : LocalExtGridGood s A C R) : ExtGridGood s A C R := by
  refine ⟨hG.oldGood, fun y hy => ?_⟩
  have h := hG.higherGood y hy
  have hmin : min (Real.sqrt (R : ℝ))
      (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))) ≤ Real.sqrt (R : ℝ) :=
    min_le_left _ _
  have hL : 0 ≤ Real.log ((R : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(show (0 : ℝ) ≤ R by positivity)])
  calc
    |hTest R y s|
      ≤ C * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
          min (Real.sqrt (R : ℝ)) (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))) *
          (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card := h
    _ ≤ C * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
          Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card := by
        gcongr

theorem finite_local_ext_grid {N : ℕ} (hN : 3 ≤ N)
    (hCount : ∀ R ≥ N, (Nat.primeCounting R : ℝ) ≤ 2 * (R : ℝ) / Real.log (R : ℝ))
    (hvar : ∀ R ≥ N, varBudget (R + 1) (linOsc R) ≤ 32 * (R : ℝ) * Real.log (R : ℝ) ∧
      varBudget (R + 1) (pairOsc R) ≤ 512 * (R : ℝ) * (Real.log (R : ℝ)) ^ 3)
    (S : Finset HigherGapShadowAux.Stage) (hS : ∀ p ∈ S, 1 ≤ p.2 ∧ N ≤ 2 ^ p.2) :
    ∃ s : Bits, ∀ p ∈ S, LocalExtGridGood s p.1 (extStageC p.1) (2 ^ p.2) := by
  classical
  let d := S.sup (fun p : HigherGapShadowAux.Stage => 2 ^ p.2 + 1)
  let m (z : ExtStageObs) := 2 ^ z.1.2 + 1
  let F (z : ExtStageObs) := allTest (2 ^ z.1.2) z.2
  let c (z : ExtStageObs) := localAllCost (2 ^ z.1.2) z.2
  let B (z : ExtStageObs) := localAllBudget (2 ^ z.1.2) z.2
  let u (z : ExtStageObs) := allCutoff z.1.1 (2 ^ z.1.2) z.2
  have stage_mem (z : ExtStageObs) (hz : z ∈ extStageRows S) : z.1 ∈ S := (mem_sigma.mp hz).1
  have hrad (z : ExtStageObs) (hz : z ∈ extStageRows S) : 3 ≤ 2 ^ z.1.2 :=
    hN.trans (hS z.1 (stage_mem z hz)).2
  have hd (z : ExtStageObs) (hz : z ∈ extStageRows S) : m z ≤ d :=
    Finset.le_sup (f := fun p : HigherGapShadowAux.Stage => 2 ^ p.2 + 1) (stage_mem z hz)
  have hF (z : ExtStageObs) (_hz : z ∈ extStageRows S) :
      GoldbachOffline.TwinCubeUnion.PrefixSupported (m z) (F z) := by
    intro s t heq
    exact allTest_agree z.2 heq
  have hu (z : ExtStageObs) (hz : z ∈ extStageRows S) : 0 < u z := by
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
  have hmean (z : ExtStageObs) (hz : z ∈ extStageRows S) : av (m z) (F z) = 0 := by
    have hz2 := (mem_sigma.mp hz).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 => exact GoldbachOffline.TwinPairShadow.grid_mean (2 ^ p.2) z0
    | inr y0 =>
        have hy0 : y0 ∈ higherObs (2 ^ p.2) p.1 := by simpa [allObs] using hz2
        exact hTest_mean hy0
  have hosc (z : ExtStageObs) (hz : z ∈ extStageRows S) : Osc (m z) (c z) (F z) := by
    have hR1 : 1 ≤ 2 ^ z.1.2 := by have := hrad z hz; omega
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 => exact GoldbachOffline.TwinPairShadow.grid_osc (2 ^ p.2) hR1 z0
    | inr y0 => exact localHTest_osc hR1 y0
  have hB (z : ExtStageObs) (hz : z ∈ extStageRows S) : 0 < B z := by
    have hR3 := hrad z hz
    have hz2 := (mem_sigma.mp hz).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 => exact grid_budget_positive hR3 z0
    | inr y0 =>
        have hy0 : y0 ∈ higherObs (2 ^ p.2) p.1 := by simpa [allObs] using hz2
        exact localHBudget_pos hR3 hy0
  have hvarz (z : ExtStageObs) (hz : z ∈ extStageRows S) : varBudget (m z) (c z) ≤ (B z) ^ 2 := by
    have hR3 := hrad z hz
    have hz2 := (mem_sigma.mp hz).2
    have hRN := (hS z.1 (stage_mem z hz)).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z0 =>
        have hvp := hvar (2 ^ p.2) hRN
        exact grid_variance hR3 z0 hvp.1 hvp.2
    | inr y0 =>
        have hy0 : y0 ∈ higherObs (2 ^ p.2) p.1 := by simpa [allObs] using hz2
        exact localHTest_var hR3 hy0 (hCount (2 ^ p.2) hRN)
  have htail : (∑ z ∈ extStageRows S, 2 * Real.exp (-(u z) ^ 2)) ≤ 1 := by
    calc
      (∑ z ∈ extStageRows S, 2 * Real.exp (-(u z) ^ 2))
        = ∑ p ∈ S, ∑ z ∈ allObs (2 ^ p.2) p.1,
            2 * Real.exp (-(allCutoff p.1 (2 ^ p.2) z) ^ 2) := by
          unfold extStageRows
          rw [Finset.sum_sigma]
      _ ≤ ∑ p ∈ S, weight p.1 p.2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact stage_tail_le_weight (hS p hp).1
      _ ≤ 1 := weight_sum_le_one S
  obtain ⟨s, hs⟩ := simultaneously_at_own_dimensions (extStageRows S) d m hd F c B u
    hF hu htail hB hosc hvarz
  refine ⟨s, fun p hp => ?_⟩
  let R : ℕ := 2 ^ p.2
  have hR3 : 3 ≤ R := hN.trans (hS p hp).2
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Nat.one_le_pow _ _ (by decide) : 1 ≤ R)
  refine ⟨?_, ?_⟩
  · intro z hz
    have hbound := hs ⟨p, Sum.inl z⟩ (mem_sigma.mpr ⟨hp, by simp [allObs, hz]⟩)
    change |gridTest R z s - av (R + 1) (gridTest R z)| ≤
      2 * Real.sqrt ((2 * (p.1 : ℝ) + 31) * Real.log (R : ℝ)) *
        gridBudget R z at hbound
    rw [GoldbachOffline.TwinPairShadow.grid_mean, sub_zero] at hbound
    refine hbound.trans ?_
    by_cases hh : gridGap z = 0
    · simpa only [gridBudget, gridTolerance, if_pos hh] using threshold_old_one p.1 hR1
    · simpa only [gridBudget, gridTolerance, if_neg hh] using threshold_old_two p.1 hR1
  · intro y hy
    have hmem : (⟨p, Sum.inr y⟩ : ExtStageObs) ∈ extStageRows S :=
      mem_sigma.mpr ⟨hp, by simp [allObs, hy]⟩
    have hbound := hs ⟨p, Sum.inr y⟩ hmem
    change |hTest R y s - av (R + 1) (hTest R y)| ≤
      2 * allCutoff p.1 R (Sum.inr y) * localHBudget R y at hbound
    rw [hTest_mean hy, sub_zero] at hbound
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
      exact hle.trans (threshold_higher p.1 (hPattern y).card (higherObs_mem_props hy).1 hR1)
    have h2 : 2 * allCutoff p.1 R (Sum.inr y) * localHBudget R y ≤
        extStageC p.1 * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
          Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
          (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card :=
      threshold_higher_local hR3 hy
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

theorem global_local_ext_grid :
    ∃ s : Bits, ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ J : ℕ, ∀ j ≥ J,
      LocalExtGridGood s A C (2 ^ j) := by
  classical
  obtain ⟨N₁, hN₁, hCount⟩ := prime_counting_eventually
  obtain ⟨N₂, hN₂, hvar⟩ := variance_eventually
  let N := max 16 (max N₁ N₂)
  have hN3 : 3 ≤ N := by omega
  let J := max 4 (Nat.log 2 N + 1)
  let Good (p : HigherGapShadowAux.Stage) (s : Bits) : Prop :=
    J ≤ p.2 → LocalExtGridGood s p.1 (extStageC p.1) (2 ^ p.2)
  have hh (j : ℕ) (hj : J ≤ j) : 1 ≤ j ∧ N ≤ 2 ^ j := by
    have h1 : 1 ≤ j := le_trans (by decide : 1 ≤ 4) ((le_max_left _ _).trans hj)
    have hlog : Nat.log 2 N + 1 ≤ j := (le_max_right _ _).trans hj
    exact ⟨h1, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hlog)⟩
  obtain ⟨s, hs⟩ := common_mask_of_finite_stages (fun p : HigherGapShadowAux.Stage => 2 ^ p.2 + 1) Good
    (fun p s t heq => by
      constructor <;> intro H hp
      · exact ⟨fun z hz => by rw [← GoldbachOffline.TwinPairShadow.grid_prefix z heq]; exact (H hp).oldGood z hz,
          fun y hy => by rw [← hTest_agree y heq]; exact (H hp).higherGood y hy⟩
      · exact ⟨fun z hz => by rw [GoldbachOffline.TwinPairShadow.grid_prefix z heq]; exact (H hp).oldGood z hz,
          fun y hy => by rw [hTest_agree y heq]; exact (H hp).higherGood y hy⟩)
    (fun S => by
      let U := S.filter (fun p : HigherGapShadowAux.Stage => J ≤ p.2)
      obtain ⟨s, hs⟩ := finite_local_ext_grid hN3
        (fun R hR => hCount R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR))
        (fun R hR => hvar R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR))
        U (fun p hp => hh p.2 (mem_filter.mp hp).2)
      exact ⟨s, fun p hp hJ => hs p (mem_filter.mpr ⟨hp, hJ⟩)⟩)
  exact ⟨s, fun A => ⟨extStageC A, extStageC_pos A, J, fun j hj => hs (A, j) hj⟩⟩

theorem local_higher_radius_of_grid {R A : ℕ} (hR : 16 ≤ R) {s : Bits} {C : ℝ} (hC : 0 ≤ C)
    (hG : LocalExtGridGood s A C R)
    {l u q a : ℕ} (hl : l ≤ R) (hu : u ≤ R) (hq : 0 < q) (hqR : q ≤ R) (ha : a < q)
    {t θ : ℝ} (ht : |t| ≤ (R : ℝ) ^ A) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {T : Finset ℕ} (h0 : 0 ∈ T) (h3 : 3 ≤ T.card)
    (hsz : (T.card : ℝ) ^ 2 ≤ Real.log (Real.log ((R : ℝ) + 16)))
    (hgap : ∀ h ∈ T, ∀ h' ∈ T, h + 2 ≠ h')
    (hTR : ∀ h ∈ T, h ≤ R) :
    ‖higherError s ((GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
      (2 * C + 36) * (2 * (T.card : ℝ)) ^ T.card *
        Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
        (Real.log ((R : ℝ) + 2)) ^ T.card := by
  have hR1 : 1 ≤ R := by omega
  have hcardR : T.card ≤ R := by
    have hR16 : (16 : ℝ) ≤ R := by exact_mod_cast hR
    have hlog1 : Real.log ((R : ℝ) + 16) ≤ (R : ℝ) + 16 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < (R : ℝ) + 16 by positivity)]
    have hlogpos : 0 < Real.log ((R : ℝ) + 16) := Real.log_pos (by linarith)
    have hlog2 : Real.log (Real.log ((R : ℝ) + 16)) ≤ Real.log ((R : ℝ) + 16) := by
      linarith [Real.log_le_sub_one_of_pos hlogpos]
    have hsq : (T.card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith
    have hle : (T.card : ℝ) ≤ (R : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
    exact_mod_cast hle
  have hTmem : T ∈ validPatterns R T.card := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, rfl⟩, h0, hgap⟩
    intro h hh
    exact mem_range.mpr (by have := hTR h hh; omega)
  have hKmem : T.card ∈ validSizes R :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨h3, hcardR⟩, hsz⟩
  let S := (GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ R)
  let c : ℕ → ℂ := fun n =>
    ((((∏ h ∈ T, mask s (n + h)) - (∏ h ∈ T, GoldbachOffline.TwinPairShadow.w (n + h))) : ℝ) : ℂ)
  let L := Real.log ((R : ℝ) + 2)
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ R := by positivity
    linarith
  have hL1 : 1 ≤ L := by
    have hR18 : Real.exp 1 ≤ (R : ℝ) + 2 := by
      have : (16 : ℝ) ≤ R := by exact_mod_cast hR
      linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (Real.exp_pos 1) hR18
    simpa [Real.log_exp] using hlog
  have hS_le_W : (S.card : ℝ) ≤ ((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hs : S ⊆ Finset.Icc 1 R :=
    (Finset.filter_subset _ _).trans (window_subset hu)
  have hgrid : ∀ j ∈ tGrid R A, ∀ k ∈ thetaGrid R,
      ‖phaseSum S c ((j : ℝ) / (R : ℝ) ^ 3) ((k : ℝ) / (R : ℝ) ^ 3)‖ ≤
        2 * (C * (2 * (T.card : ℝ)) ^ T.card *
          Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card) := by
    intro j hj k hk
    have hc (b : Bool) :
        |GoldbachOffline.TwinPairShadow.coord b
            (higherError s S T ((j : ℝ) / (R : ℝ) ^ 3) ((k : ℝ) / (R : ℝ) ^ 3))| ≤
          C * (2 * (T.card : ℝ)) ^ T.card *
            Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card := by
      let y : HigherObs R := (hSlots R l u q a hl hu hqR (ha.le.trans hqR), T, j, k, b)
      have hy : y ∈ higherObs R A :=
        mem_biUnion.mpr ⟨T.card, hKmem, mem_product.mpr ⟨mem_univ _,
          mem_product.mpr ⟨hTmem, mem_product.mpr ⟨hj, mem_product.mpr ⟨hk, mem_univ _⟩⟩⟩⟩⟩
      have hgood := hG.higherGood y hy
      have hcut_eq : hCutSet R y = S := by
        unfold hCutSet hWindow
        change (GoldbachOffline.TwinShadowGrid.window (y.1 0).val (y.1 1).val (y.1 2).val (y.1 3).val).filter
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
              min (Real.sqrt (R : ℝ)) (Real.sqrt ((((hCutSet R y).card : ℝ) + 1) * L)) *
              L ^ T.card := hgood
        _ ≤ C * (2 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card := by
            gcongr
    exact norm_le_of_coords (hc true) (hc false)
  have hp := norm_le_of_grid_bounds R A hR1 S hs c ((2 * L) ^ T.card)
    (2 * (C * (2 * (T.card : ℝ)) ^ T.card *
      Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card))
    (by positivity) (fun n hn => higher_coeff_bound hR1 s T (mem_filter.mp hn).2)
    ht hθ0 hθ1 hgrid
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hsqrt1 : 1 ≤ Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) :=
    Real.le_sqrt_of_sq_le (by
      have hw0 : (0 : ℝ) ≤ (GoldbachOffline.TwinShadowGrid.window l u q a).card := Nat.cast_nonneg _
      nlinarith)
  have hmesh : 9 * (2 * L) ^ T.card / (R : ℝ) ≤
      36 * (2 * (T.card : ℝ)) ^ T.card *
        Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card := by
    have hk1 : (1 : ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
    have h2k : (2 : ℝ) ^ T.card ≤ (2 * (T.card : ℝ)) ^ T.card :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hdiv : 9 * (2 * L) ^ T.card / (R : ℝ) ≤ 9 * (2 * L) ^ T.card :=
      div_le_self (by positivity) hR'
    rw [mul_pow] at hdiv
    have hle1 : 9 * ((2 : ℝ) ^ T.card * L ^ T.card) ≤
        9 * (2 * (T.card : ℝ)) ^ T.card *
          Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card := by
      have : (2 : ℝ) ^ T.card * L ^ T.card ≤
          (2 * (T.card : ℝ)) ^ T.card *
            (Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card) := by
        calc
          (2 : ℝ) ^ T.card * L ^ T.card = (2 : ℝ) ^ T.card * (1 * L ^ T.card) := by ring
          _ ≤ (2 * (T.card : ℝ)) ^ T.card *
                (Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card) := by gcongr
      linarith
    have hnn : 0 ≤ (2 * (T.card : ℝ)) ^ T.card *
        Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card := by positivity
    rw [mul_pow]
    linarith
  change ‖phaseSum S c t θ‖ ≤
    (2 * C + 36) * (2 * (T.card : ℝ)) ^ T.card *
      Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * L) * L ^ T.card
  linarith

private theorem higher_subwindow {X R l u q a : ℕ} {T : Finset ℕ}
    (h0 : 0 ∈ T) (hT : ∀ h ∈ T, h ≤ X) (hXR : X ≤ R) :
    (GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X) =
      (GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).filter (fun n => ∀ h ∈ T, n + h ≤ R) := by
  ext n
  simp only [GoldbachOffline.TwinShadowGrid.window, mem_filter, mem_Ioc, le_min_iff]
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

private theorem next_dyadic {X : ℕ} (hX : 0 < X) :
    X < 2 ^ (Nat.log 2 X + 1) ∧ 2 ^ (Nat.log 2 X + 1) ≤ 2 * X := by
  constructor
  · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  · rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hX.ne')

private theorem sqrt_log_scales {X R : ℕ} (hX : 4 ≤ X) (hXR : X ≤ R) (hR : R ≤ 2 * X) :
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

theorem main_proof : (by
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
          let W := (Finset.Ioc l u).filter (fun n => n % q = a)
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
                C*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^2) := by
  classical
  obtain ⟨s, hs⟩ := global_local_ext_grid
  refine ⟨mask s, fun n => ⟨(mask_bounds s n).1, (mask_bounds s n).2, kills_twin s n⟩, ?_⟩
  intro A
  obtain ⟨C, hC, J, hJ⟩ := hs A
  let C' : ℝ := 2 * C + 36
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨8 * C', by positivity, max 16 (2 ^ J), le_trans (by decide : 4 ≤ 16) (le_max_left _ _), ?_⟩
  intro X hX l u q a hlu hu hq hqX ha t θ ht hθ0 hθ1
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX4 : 4 ≤ X := by omega
  have hXJ : 2 ^ J ≤ X := (le_max_right _ _).trans hX
  let j := Nat.log 2 X + 1
  let R := 2 ^ j
  have hnext := next_dyadic (show 0 < X by omega)
  have hXR : X < R := hnext.1
  have hXRle : X ≤ R := hXR.le
  have hR2X : R ≤ 2 * X := hnext.2
  have hR16 : 16 ≤ R := hX16.trans hXRle
  have hjJ : J ≤ j := by
    by_contra hlt
    have hlt' : j < J := Nat.lt_of_not_ge hlt
    have hpow : 2 ^ j < 2 ^ J := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt'
    omega
  have hG : LocalExtGridGood s A C R := hJ j hjJ
  have hEG : ExtGridGood s A C R := hG.toExtGridGood hC.le
  have hRG := radius_of_grid (by omega : 1 ≤ R) hEG.oldGood
  have hsc := sqrt_log_scales hX4 hXRle hR2X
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
  · have h1 := hRG.linearGood l u q a ((hlu.trans hu).trans hXRle) (hu.trans hXRle) hq
      hqR ha t θ htR hθ0 hθ1
    refine h1.trans ?_
    calc
      C' * Real.sqrt (R : ℝ) * Real.log ((R : ℝ) + 2)
        ≤ C' * (2 * Real.sqrt (X : ℝ)) * (2 * Real.log ((X : ℝ) + 2)) := by gcongr
      _ = 4 * C' * Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) := by ring
      _ ≤ 8 * C' * Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) := by
          have hnn : 0 ≤ Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) :=
            mul_nonneg (Real.sqrt_nonneg _) hLX0
          nlinarith
  · intro T h0 h3 hsz hgap
    by_cases hTX : ∀ h ∈ T, h ≤ X
    · have hszR : (T.card : ℝ) ^ 2 ≤ Real.log (Real.log ((R : ℝ) + 16)) := by
        refine hsz.trans (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < X + 16 by omega))) ?_)
        exact Real.log_le_log (by positivity) (by exact_mod_cast (show X + 16 ≤ R + 16 by omega))
      have hsub := higher_subwindow (l := l) (u := u) (q := q) (a := a) h0 hTX hXRle
      change ‖higherError s ((GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X)) T t θ‖ ≤ _
      rw [hsub]
      have hLpow : (Real.log ((R : ℝ) + 2)) ^ T.card ≤ (2 * Real.log ((X : ℝ) + 2)) ^ T.card :=
        pow_le_pow_left₀ hL0 hL T.card
      have h2k : (2 * (T.card : ℝ)) ^ T.card * (2 : ℝ) ^ T.card = (4 * (T.card : ℝ)) ^ T.card := by
        rw [← mul_pow]; congr 1; ring
      have h48 : (4 * (T.card : ℝ)) ^ T.card ≤ (8 * (T.card : ℝ)) ^ T.card :=
        pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) T.card]) _
      have hb_global :
          ‖higherError s ((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).filter
              (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
            8 * C' * (8 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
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
      have hb_local :
          ‖higherError s ((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).filter
              (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
            8 * C' * (8 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
              (Real.log ((X : ℝ) + 2)) ^ T.card := by
        have hb := local_higher_radius_of_grid (u := min u (X - T.sup id)) hR16 hC.le hG
          ((hlu.trans hu).trans hXRle) ((min_le_left u (X - T.sup id)).trans huR)
          hq hqR ha htR hθ0 hθ1 h0 h3 hszR hgap (fun h hh => (hTX h hh).trans hXRle)
        have hWsub : (GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).card ≤
            (GoldbachOffline.TwinShadowGrid.window l u q a).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [GoldbachOffline.TwinShadowGrid.window, mem_filter, mem_Ioc, le_min_iff] at hn ⊢
          exact ⟨⟨hn.1.1, hn.1.2.1⟩, hn.2⟩
        have hWsubR : ((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).card : ℝ) ≤
            (GoldbachOffline.TwinShadowGrid.window l u q a).card := by
          exact_mod_cast hWsub
        have hsqrtW :
            Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) ≤
              2 * Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
          have h1 : (((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2) ≤
              4 * ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
            have hw0 : (0 : ℝ) ≤ (GoldbachOffline.TwinShadowGrid.window l u q a).card := Nat.cast_nonneg _
            nlinarith
          calc
            Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2))
              ≤ Real.sqrt (4 * ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) :=
                Real.sqrt_le_sqrt h1
            _ = 2 * Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        refine hb.trans ?_
        calc
          C' * (2 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).card : ℝ) + 1) * Real.log ((R : ℝ) + 2)) *
              (Real.log ((R : ℝ) + 2)) ^ T.card
            ≤ C' * (2 * (T.card : ℝ)) ^ T.card *
                (2 * Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
                (2 * Real.log ((X : ℝ) + 2)) ^ T.card := by gcongr
          _ = (2 * C') * ((2 * (T.card : ℝ)) ^ T.card * (2 : ℝ) ^ T.card) *
                Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by
              rw [mul_pow]; ring
          _ = (2 * C') * (4 * (T.card : ℝ)) ^ T.card *
                Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by rw [h2k]
          _ ≤ (8 * C') * (8 * (T.card : ℝ)) ^ T.card *
                Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
                (Real.log ((X : ℝ) + 2)) ^ T.card := by
              gcongr
              linarith
      have hmin_eq :
          8 * C' * (8 * (T.card : ℝ)) ^ T.card *
            min (Real.sqrt (X : ℝ))
              (Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
            (Real.log ((X : ℝ) + 2)) ^ T.card =
          min
            (8 * C' * (8 * (T.card : ℝ)) ^ T.card * Real.sqrt (X : ℝ) *
              (Real.log ((X : ℝ) + 2)) ^ T.card)
            (8 * C' * (8 * (T.card : ℝ)) ^ T.card *
              Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2)) *
              (Real.log ((X : ℝ) + 2)) ^ T.card) := by
        have hfac1 : 0 ≤ 8 * C' * (8 * (T.card : ℝ)) ^ T.card := by positivity
        have hfac2 : 0 ≤ (Real.log ((X : ℝ) + 2)) ^ T.card := pow_nonneg hLX0 _
        rw [mul_min_of_nonneg _ _ hfac1, min_mul_of_nonneg _ _ hfac2]
      change ‖higherError s ((GoldbachOffline.TwinShadowGrid.window l (min u (X - T.sup id)) q a).filter
          (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
        8 * C' * (8 * (T.card : ℝ)) ^ T.card *
          min (Real.sqrt (X : ℝ))
            (Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) *
          (Real.log ((X : ℝ) + 2)) ^ T.card
      rw [hmin_eq]
      exact le_min hb_global hb_local
    · push_neg at hTX
      obtain ⟨hbad, hhbad, hgt⟩ := hTX
      have hz : (GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have := (mem_filter.mp hn).2 hbad hhbad
        omega
      change ‖higherError s ((GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X)) T t θ‖ ≤ _
      rw [hz, higherError, Finset.sum_empty, norm_zero]
      have hmin0 : 0 ≤ min (Real.sqrt (X : ℝ))
          (Real.sqrt ((((GoldbachOffline.TwinShadowGrid.window l u q a).card : ℝ) + 1) * Real.log ((X : ℝ) + 2))) :=
        le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      positivity
  · intro h hh h2
    by_cases hXh : h ≤ X
    · have hsub : (GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => n + h ≤ X) =
          (GoldbachOffline.TwinShadowGrid.window l (min u (X - h)) q a).filter (fun n => n + h ≤ R) := by
        ext n
        simp only [GoldbachOffline.TwinShadowGrid.window, mem_filter, mem_Ioc, le_min_iff]
        omega
      change ‖secondError s ((GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => n + h ≤ X)) h t θ‖ ≤ _
      rw [hsub]
      refine (hRG.pairGood l (min u (X - h)) q a h ((hlu.trans hu).trans hXRle)
        ((min_le_left _ _).trans huR) hq hqR ha hh h2
        (hXh.trans hXRle) t θ htR hθ0 hθ1).trans ?_
      calc
        C' * Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ 2
          ≤ C' * (2 * Real.sqrt (X : ℝ)) * (2 * Real.log ((X : ℝ) + 2)) ^ 2 := by gcongr
        _ = 8 * C' * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 2 := by ring
    · have hz : (GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => n + h ≤ X) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have := (mem_filter.mp hn).2
        omega
      change ‖secondError s ((GoldbachOffline.TwinShadowGrid.window l u q a).filter (fun n => n + h ≤ X)) h t θ‖ ≤ _
      rw [hz, secondError, Finset.sum_empty, norm_zero]
      positivity

end Conjectures.TwinPrimes.LocalPatternDiscrepancyAux

theorem Conjectures.TwinPrimes.RedALocalPatternDiscrepancy : by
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
          let W := (Finset.Ioc l u).filter (fun n => n % q = a)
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
                C*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^2 :=
  Conjectures.TwinPrimes.LocalPatternDiscrepancyAux.main_proof
