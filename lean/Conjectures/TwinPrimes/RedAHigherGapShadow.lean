import Mathlib
import Conjectures.TwinPrimes.RedAGapTwoPairShadow

/- Extend the twin-prime sign shadow from one- and two-point correlations
   to k-point gap-two-avoiding patterns with k^2 <= log log (X + 16),
   reusing the bounded-differences and dyadic grid machinery of RedAGapTwoPairShadow. -/

open Finset
open scoped BigOperators

namespace Conjectures.TwinPrimes.HigherGapShadowAux

open LinnikShiftShadow (Bits prepend av av_const av_add av_mul av_sum Osc varBudget factor factor_mean)
open GoldbachOffline.TwinShadowGrid (Obs tGrid thetaGrid tGrid_card observationsWithCoordinate
  observationsWithCoordinate_card_le window_subset norm_le_of_grid_bounds phaseSum)
open GoldbachOffline.TwinCubeUnion (simultaneously_at_own_dimensions)
open GoldbachLocal.TwinMask (common_mask_of_finite_stages)
open GoldbachLocal.TwinNumerical (radius weight weight_sum_le_one)
open GoldbachOffline.TwinPairShadow (twinStart w mark keep mask mark_location mark_distinct
  w_nonneg w_le mask_bounds kills_twin mask_inactive activeCoins activeCoins_le
  prime_counting_eventually variance_eventually phase window firstError secondError
  phase_coords norm_le_of_coords coord GridObs gridSet gridGap gridT gridTheta cutGridSet
  gridTest gridCost gridBudget gridTolerance grid_mean grid_osc grid_budget_positive
  grid_variance GridGood radius_of_grid RadiusGood linOsc pairOsc)

noncomputable section

/-- Averaging a product of a single bit function with a function independent of that bit. -/
theorem av_mul_bit_indep (d i : ℕ) (hi : i < d) (g : Bool → ℝ) (f : Bits → ℝ)
    (hf : ∀ s t : Bits, (∀ j, j ≠ i → s j = t j) → f s = f t) :
    av d (fun s => g (s i) * f s) = ((g false + g true) / 2) * av d f := by
  induction d generalizing i f with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      have hsame : ∀ s : Bits, f (prepend true s) = f (prepend false s) := by
        intro s
        apply hf
        intro j hj
        cases j with
        | zero => exact absurd rfl hj
        | succ k => rfl
      simp only [av, prepend, hsame, av_mul]
      ring
    | succ k =>
      have hk : k < d := Nat.lt_of_succ_lt_succ hi
      have hind (b : Bool) : ∀ s t : Bits, (∀ j, j ≠ k → s j = t j) →
          f (prepend b s) = f (prepend b t) := by
        intro s t heq
        apply hf
        intro j hj
        cases j with
        | zero => rfl
        | succ m => exact heq m (fun h => hj (congrArg Nat.succ h))
      simp only [av, prepend]
      rw [ih k hk (fun s => f (prepend false s)) (hind false),
        ih k hk (fun s => f (prepend true s)) (hind true)]
      ring

/-- Gap-two-avoiding shifts yield pairwise distinct twin-pair coin indices. -/
theorem mean_mask_prod {d n : ℕ} (T : Finset ℕ)
    (hTd : ∀ h ∈ T, n + h < d)
    (hgap : ∀ h ∈ T, ∀ h' ∈ T, h + 2 ≠ h') :
    av d (fun s => ∏ h ∈ T, mask s (n + h)) = ∏ h ∈ T, w (n + h) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert h T hnot ih =>
    have hhd : n + h < d := hTd h (mem_insert_self h T)
    have hTd' : ∀ h' ∈ T, n + h' < d := fun h' hh' => hTd h' (mem_insert_of_mem hh')
    have hgap' : ∀ a ∈ T, ∀ b ∈ T, a + 2 ≠ b :=
      fun a ha b hb => hgap a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    have ih' := ih hTd' hgap'
    have hsplit (s : Bits) : (∏ x ∈ insert h T, mask s (n + x)) =
        mask s (n + h) * ∏ x ∈ T, mask s (n + x) := prod_insert hnot
    simp_rw [hsplit]
    rw [prod_insert hnot]
    cases hm : mark (n + h) with
    | none =>
      have heq (s : Bits) : mask s (n + h) = w (n + h) := by simp [mask, keep, hm]
      simp_rw [heq]
      rw [av_mul, ih']
    | some ib =>
      rcases ib with ⟨i, b⟩
      have hi : i < d := by
        have := (mark_location hm).2
        omega
      have hind : ∀ s t : Bits, (∀ j, j ≠ i → s j = t j) →
          (∏ x ∈ T, mask s (n + x)) = ∏ x ∈ T, mask t (n + x) := by
        intro s t heq
        apply prod_congr rfl
        intro x hx
        apply mask_inactive heq
        rintro ⟨htw, hloc⟩
        have hxh : x ≠ h := fun e => hnot (e ▸ hx)
        have hloc_h := (mark_location hm).2
        rcases hloc_h with h1 | h1 <;> rcases hloc with h2 | h2
        · exact hxh (by omega)
        · exact hgap h (mem_insert_self h T) x (mem_insert_of_mem hx) (by omega)
        · exact hgap x (mem_insert_of_mem hx) h (mem_insert_self h T) (by omega)
        · exact hxh (by omega)
      have hrew (s : Bits) : mask s (n + h) * (∏ x ∈ T, mask s (n + x)) =
          w (n + h) * (factor (s i) b * ∏ x ∈ T, mask s (n + x)) := by
        simp only [mask, keep, hm]
        ring
      simp_rw [hrew]
      rw [av_mul, av_mul_bit_indep d i hi (fun x => factor x b) _ hind, factor_mean, one_mul, ih']

def higherSum (S T : Finset ℕ) (a : ℕ → ℝ) (s : Bits) : ℝ :=
  ∑ n ∈ S, (∏ h ∈ T, mask s (n + h)) * a n

def higherError (s : Bits) (S T : Finset ℕ) (t θ : ℝ) : ℂ :=
  ∑ n ∈ S, ((((∏ h ∈ T, mask s (n + h)) - (∏ h ∈ T, w (n + h))) : ℝ) : ℂ) * phase t θ n

theorem higher_coords (s : Bits) (S T : Finset ℕ) (t θ : ℝ) :
    let a := fun n : ℕ => (phase t θ n).re
    let b := fun n : ℕ => (phase t θ n).im
    (higherError s S T t θ).re = higherSum S T a s - (∑ n ∈ S, (∏ h ∈ T, w (n + h)) * a n) ∧
      (higherError s S T t θ).im = higherSum S T b s - (∑ n ∈ S, (∏ h ∈ T, w (n + h)) * b n) := by
  dsimp only [higherError, higherSum]
  constructor
  · rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Complex.im_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

theorem mean_higherSum {d : ℕ} {S T : Finset ℕ}
    (hS : ∀ n ∈ S, ∀ h ∈ T, n + h < d)
    (hgap : ∀ h ∈ T, ∀ h' ∈ T, h + 2 ≠ h') (a : ℕ → ℝ) :
    av d (higherSum S T a) = ∑ n ∈ S, (∏ h ∈ T, w (n + h)) * a n := by
  unfold higherSum
  rw [av_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hr (s : Bits) : (∏ h ∈ T, mask s (n + h)) * a n = a n * ∏ h ∈ T, mask s (n + h) := mul_comm _ _
  simp_rw [hr]
  rw [av_mul, mean_mask_prod T (hS n hn) hgap, mul_comm]

theorem prod_mask_bounds {X n : ℕ} (hX : 1 ≤ X) (s : Bits) (T : Finset ℕ)
    (hT : ∀ h ∈ T, n + h ≤ X) :
    0 ≤ (∏ h ∈ T, mask s (n + h)) ∧ (∏ h ∈ T, mask s (n + h)) ≤ (2 * Real.log (X : ℝ)) ^ T.card := by
  have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  constructor
  · exact prod_nonneg fun h _ => (mask_bounds s (n + h)).1
  · calc
      ∏ h ∈ T, mask s (n + h) ≤ ∏ _h ∈ T, (2 * Real.log (X : ℝ)) := by
        apply prod_le_prod₀
        · intro h _; exact (mask_bounds s (n + h)).1
        · intro h hh
          exact (mask_bounds s (n + h)).2.trans
            (mul_le_mul_of_nonneg_left (w_le hX (hT h hh)) (by norm_num))
      _ = (2 * Real.log (X : ℝ)) ^ T.card := by simp

theorem prod_w_bounds {X n : ℕ} (hX : 1 ≤ X) (T : Finset ℕ)
    (hT : ∀ h ∈ T, n + h ≤ X) :
    0 ≤ (∏ h ∈ T, w (n + h)) ∧ (∏ h ∈ T, w (n + h)) ≤ (Real.log (X : ℝ)) ^ T.card := by
  constructor
  · exact prod_nonneg fun h _ => w_nonneg (n + h)
  · calc
      ∏ h ∈ T, w (n + h) ≤ ∏ _h ∈ T, Real.log (X : ℝ) := by
        apply prod_le_prod₀
        · intro h _; exact w_nonneg (n + h)
        · intro h hh; exact w_le hX (hT h hh)
      _ = (Real.log (X : ℝ)) ^ T.card := by simp

def kOsc (X k i : ℕ) : ℝ :=
  if twinStart i then 2 * (k : ℝ) * (2 * Real.log (X : ℝ)) ^ k else 0

theorem osc_higherSum {X : ℕ} (hX : 1 ≤ X) {S T : Finset ℕ}
    (hS : ∀ n ∈ S, ∀ h ∈ T, n + h ≤ X) (a : ℕ → ℝ) (ha : ∀ n ∈ S, |a n| ≤ 1) :
    Osc (X + 1) (kOsc X T.card) (higherSum S T a) := by
  classical
  intro i _hi s t heq
  unfold kOsc higherSum
  rw [← Finset.sum_sub_distrib]
  by_cases htw : twinStart i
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
      intro n _
      have hprod : (∏ h ∈ T, mask s (n + h)) = ∏ h ∈ T, mask t (n + h) := by
        apply prod_congr rfl
        intro h _
        exact mask_inactive heq (fun hc => htw hc.1)
      rw [hprod, sub_self]
    rw [Finset.sum_eq_zero hz, abs_zero]

theorem k_var_count (X k : ℕ) :
    varBudget (X + 1) (kOsc X k) ≤
      (Nat.primeCounting X : ℝ) * (2 * (k : ℝ) * (2 * Real.log (X : ℝ)) ^ k) ^ 2 := by
  unfold varBudget kOsc
  have hh : (∑ i ∈ Finset.range (X + 1),
      (if twinStart i then 2 * (k : ℝ) * (2 * Real.log (X : ℝ)) ^ k else 0) ^ 2) =
      ∑ i ∈ Finset.range (X + 1),
        if twinStart i then (2 * (k : ℝ) * (2 * Real.log (X : ℝ)) ^ k) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : twinStart i <;> simp [h]
  rw [hh, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast activeCoins_le X) (sq_nonneg _)

theorem k_var_bound {X k : ℕ} (hX : 3 ≤ X) (hk : 1 ≤ k)
    (hCount : (Nat.primeCounting X : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ)) :
    varBudget (X + 1) (kOsc X k) ≤
      8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * (X : ℝ) * (Real.log (X : ℝ)) ^ (2 * k - 1) := by
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hpow : (Real.log (X : ℝ)) ^ (2 * k) = (Real.log (X : ℝ)) ^ (2 * k - 1) * Real.log (X : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    varBudget (X + 1) (kOsc X k)
      ≤ (Nat.primeCounting X : ℝ) * (2 * (k : ℝ) * (2 * Real.log (X : ℝ)) ^ k) ^ 2 :=
        k_var_count X k
    _ ≤ (2 * (X : ℝ) / Real.log (X : ℝ)) * (2 * (k : ℝ) * (2 * Real.log (X : ℝ)) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
    _ = 8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * (X : ℝ) * ((Real.log (X : ℝ)) ^ (2 * k) / Real.log (X : ℝ)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (2 : ℝ) ^ (k * 2) = (4 : ℝ) ^ k by
          rw [mul_comm, pow_mul]; norm_num]
        rw [show k * 2 = 2 * k by ring]
        ring
    _ = 8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * (X : ℝ) * (Real.log (X : ℝ)) ^ (2 * k - 1) := by
        rw [hpow, mul_div_cancel_right₀ _ hL.ne']

/- Higher-order grid observations and combined finite stage existence. -/

def validSizes (R : ℕ) : Finset ℕ :=
  (Finset.Icc 3 R).filter (fun k => (k : ℝ) ^ 2 ≤ Real.log (Real.log ((R : ℝ) + 16)))

def validPatterns (R k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (R + 1)).powersetCard k).filter (fun T => 0 ∈ T ∧ ∀ h ∈ T, ∀ h' ∈ T, h + 2 ≠ h')

abbrev HigherObs (R : ℕ) := (Fin 4 → Fin (R + 1)) × Finset ℕ × ℤ × ℕ × Bool

def higherObsAt (R A k : ℕ) : Finset (HigherObs R) :=
  (univ : Finset (Fin 4 → Fin (R + 1))) ×ˢ
    (validPatterns R k ×ˢ (tGrid R A ×ˢ (thetaGrid R ×ˢ (univ : Finset Bool))))

def higherObs (R A : ℕ) : Finset (HigherObs R) :=
  (validSizes R).biUnion (higherObsAt R A)

abbrev AllObs (R : ℕ) := GridObs R ⊕ HigherObs R

def allObs (R A : ℕ) : Finset (AllObs R) :=
  (observationsWithCoordinate R A).disjSum (higherObs R A)

def hWindow {R : ℕ} (y : HigherObs R) : Finset ℕ :=
  window (y.1 0).val (y.1 1).val (y.1 2).val (y.1 3).val

def hPattern {R : ℕ} (y : HigherObs R) : Finset ℕ := y.2.1

def hT {R : ℕ} (y : HigherObs R) : ℝ := (y.2.2.1 : ℝ) / (R : ℝ) ^ 3

def hTheta {R : ℕ} (y : HigherObs R) : ℝ := (y.2.2.2.1 : ℝ) / (R : ℝ) ^ 3

def hCoord {R : ℕ} (y : HigherObs R) : Bool := y.2.2.2.2

def hCutSet (R : ℕ) (y : HigherObs R) : Finset ℕ :=
  (hWindow y).filter (fun n => ∀ h ∈ hPattern y, n + h ≤ R)

def hWeight {R : ℕ} (y : HigherObs R) (n : ℕ) : ℝ :=
  coord (hCoord y) (phase (hT y) (hTheta y) n)

def hTest (R : ℕ) (y : HigherObs R) (s : Bits) : ℝ :=
  coord (hCoord y) (higherError s (hCutSet R y) (hPattern y) (hT y) (hTheta y))

def hCost (R : ℕ) (y : HigherObs R) : ℕ → ℝ :=
  kOsc R (hPattern y).card

def hBudget (R : ℕ) (y : HigherObs R) : ℝ :=
  Real.sqrt (8 * ((hPattern y).card : ℝ) ^ 2 * (4 : ℝ) ^ (hPattern y).card *
    (R : ℝ) * (Real.log (R : ℝ)) ^ (2 * (hPattern y).card - 1))

def allTest (R : ℕ) : AllObs R → Bits → ℝ
  | Sum.inl z => gridTest R z
  | Sum.inr y => hTest R y

def allCost (R : ℕ) : AllObs R → ℕ → ℝ
  | Sum.inl z => gridCost R z
  | Sum.inr y => hCost R y

def allBudget (R : ℕ) : AllObs R → ℝ
  | Sum.inl z => gridBudget R z
  | Sum.inr y => hBudget R y

def allCutoff (A R : ℕ) : AllObs R → ℝ
  | Sum.inl _ => Real.sqrt ((2 * (A : ℝ) + 31) * Real.log (R : ℝ))
  | Sum.inr y => Real.sqrt ((2 * (A : ℝ) + 2 * ((hPattern y).card : ℝ) + 30) * Real.log (R : ℝ))

theorem hWeight_bound {R : ℕ} (y : HigherObs R) (n : ℕ) : |hWeight y n| ≤ 1 := by
  unfold hWeight coord
  split
  · exact (phase_coords _ _ _).1
  · exact (phase_coords _ _ _).2

theorem hTest_eq {R : ℕ} (y : HigherObs R) (s : Bits) :
    hTest R y s = higherSum (hCutSet R y) (hPattern y) (hWeight y) s -
      ∑ n ∈ hCutSet R y, (∏ h ∈ hPattern y, w (n + h)) * hWeight y n := by
  unfold hTest hWeight coord
  have hh := higher_coords s (hCutSet R y) (hPattern y) (hT y) (hTheta y)
  split
  · exact hh.1
  · exact hh.2

theorem higherObs_mem_props {R A : ℕ} {y : HigherObs R} (hy : y ∈ higherObs R A) :
    3 ≤ (hPattern y).card ∧ (hPattern y).card ≤ R ∧
      0 ∈ hPattern y ∧ ∀ h ∈ hPattern y, ∀ h' ∈ hPattern y, h + 2 ≠ h' := by
  obtain ⟨k, hk, hyk⟩ := mem_biUnion.mp hy
  have hkIcc := (mem_filter.mp hk).1
  have hTmem := (mem_product.mp (mem_product.mp hyk).2).1
  have hTcard := (mem_powersetCard.mp (mem_filter.mp hTmem).1).2
  have hTprop := (mem_filter.mp hTmem).2
  change 3 ≤ y.2.1.card ∧ y.2.1.card ≤ R ∧ 0 ∈ y.2.1 ∧ ∀ h ∈ y.2.1, ∀ h' ∈ y.2.1, h + 2 ≠ h'
  rw [hTcard]
  exact ⟨(mem_Icc.mp hkIcc).1, (mem_Icc.mp hkIcc).2, hTprop.1, hTprop.2⟩

theorem hTest_mean {R A : ℕ} {y : HigherObs R} (hy : y ∈ higherObs R A) :
    av (R + 1) (hTest R y) = 0 := by
  have hprop := higherObs_mem_props hy
  have hcut : ∀ n ∈ hCutSet R y, ∀ h ∈ hPattern y, n + h < R + 1 := by
    intro n hn h hh
    exact Nat.lt_succ_of_le ((mem_filter.mp hn).2 h hh)
  change av (R + 1) (fun s => hTest R y s) = 0
  simp_rw [hTest_eq, sub_eq_add_neg, av_add, av_const]
  rw [mean_higherSum hcut hprop.2.2.2, add_neg_cancel]

theorem hTest_osc {R : ℕ} (hR : 1 ≤ R) (y : HigherObs R) :
    Osc (R + 1) (hCost R y) (hTest R y) := by
  intro i hi s t heq
  simp only [hTest_eq, sub_sub_sub_cancel_right]
  exact osc_higherSum hR (fun n hn => (mem_filter.mp hn).2) (hWeight y)
    (fun n _ => hWeight_bound y n) i hi s t heq

theorem hBudget_pos {R A : ℕ} (hR : 3 ≤ R) {y : HigherObs R} (hy : y ∈ higherObs R A) :
    0 < hBudget R y := by
  have hk := (higherObs_mem_props hy).1
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  unfold hBudget
  apply Real.sqrt_pos.mpr
  have hk0 : (0 : ℝ) < (hPattern y).card := by exact_mod_cast (show 0 < (hPattern y).card by omega)
  positivity

theorem hTest_var {R A : ℕ} (hR : 3 ≤ R) {y : HigherObs R} (hy : y ∈ higherObs R A)
    (hCount : (Nat.primeCounting R : ℝ) ≤ 2 * (R : ℝ) / Real.log (R : ℝ)) :
    varBudget (R + 1) (hCost R y) ≤ (hBudget R y) ^ 2 := by
  have hk := (higherObs_mem_props hy).1
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  unfold hCost hBudget
  rw [Real.sq_sqrt (by positivity)]
  exact k_var_bound hR (by omega) hCount

private theorem mask_agree_below {R n : ℕ} {s t : Bits} (hn : n ≤ R)
    (heq : ∀ i < R + 1, s i = t i) : mask s n = mask t n := by
  unfold mask keep
  split
  · rfl
  · rename_i i b hm
    have hi : i < R + 1 := by have := (mark_location hm).2; omega
    rw [heq i hi]

theorem hTest_agree {R : ℕ} (y : HigherObs R) {s t : Bits}
    (heq : ∀ i < R + 1, s i = t i) : hTest R y s = hTest R y t := by
  rw [hTest_eq, hTest_eq]
  unfold higherSum
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply Finset.prod_congr rfl
  intro h hh
  exact mask_agree_below ((mem_filter.mp hn).2 h hh) heq

theorem allTest_agree {R : ℕ} (z : AllObs R) {s t : Bits}
    (heq : ∀ i < R + 1, s i = t i) : allTest R z s = allTest R z t := by
  cases z with
  | inl z => exact GoldbachOffline.TwinPairShadow.grid_prefix z heq
  | inr y => exact hTest_agree y heq

theorem choose_le_pow_nat (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  calc
    Nat.choose n k ≤ Nat.descFactorial n k := Nat.choose_le_descFactorial n k
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

theorem higherObsAt_card_le {R A k : ℕ} (hR : 2 ≤ R) :
    (higherObsAt R A k).card ≤ 192 * R ^ (A + 2 * k + 10) := by
  unfold higherObsAt
  simp only [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    tGrid_card, thetaGrid, card_range]
  have hpat : (validPatterns R k).card ≤ R ^ (2 * k) := by
    have h1 : (validPatterns R k).card ≤ ((Finset.range (R + 1)).powersetCard k).card :=
      card_le_card (filter_subset _ _)
    rw [card_powersetCard, card_range] at h1
    have h2 : Nat.choose (R + 1) k ≤ (R + 1) ^ k := choose_le_pow_nat (R + 1) k
    have h3 : (R + 1) ^ k ≤ (R * R) ^ k := Nat.pow_le_pow_left (by nlinarith) k
    rw [← sq, ← pow_mul] at h3
    exact h1.trans (h2.trans h3)
  have h1 : 1 ≤ R ^ (A + 3) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ R ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc
    (R + 1) ^ 4 * ((validPatterns R k).card * ((2 * R ^ (A + 3) + 1) * ((R ^ 3 + 1) * 2)))
      ≤ (2 * R) ^ 4 * (R ^ (2 * k) * ((3 * R ^ (A + 3)) * ((2 * R ^ 3) * 2))) := by
        gcongr <;> omega
    _ = 192 * (R ^ 4 * (R ^ (2 * k) * (R ^ (A + 3) * R ^ 3))) := by
        rw [mul_pow]; ring
    _ = 192 * R ^ (A + 2 * k + 10) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 2; omega

theorem stage_tail_le_weight {A j : ℕ} (hj : 1 ≤ j) :
    (∑ z ∈ allObs (2 ^ j) A, 2 * Real.exp (-(allCutoff A (2 ^ j) z) ^ 2)) ≤ weight A j := by
  let R : ℕ := 2 ^ j
  have hR2 : 2 ≤ R := by
    dsimp only [R]
    exact (show 2 = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hL0 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
  have hRcast : (R : ℝ) = (2 : ℝ) ^ j := by dsimp only [R]; push_cast; rfl
  unfold allObs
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
  have hnew : (∑ y ∈ higherObs R A,
      2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2)) ≤ weight A j / 2 := by
    have hdisj : Set.PairwiseDisjoint (validSizes R : Set ℕ) (higherObsAt R A) := by
      intro k₁ _ k₂ _ hne
      change Disjoint (higherObsAt R A k₁) (higherObsAt R A k₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 : (hPattern y).card = k₁ :=
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_product.mp hy₁).2).1).1).2
      have h2 : (hPattern y).card = k₂ :=
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_product.mp hy₂).2).1).1).2
      exact hne (h1.symm.trans h2)
    have hbi : (∑ y ∈ higherObs R A, 2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2)) =
        ∑ k ∈ validSizes R, ∑ y ∈ higherObsAt R A k,
          2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2) :=
      Finset.sum_biUnion hdisj
    have hperK : ∀ k ∈ validSizes R,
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
    have hsize : ((validSizes R).card : ℝ) ≤ (R : ℝ) := by
      have hsub : validSizes R ⊆ Finset.Icc 3 R := filter_subset _ _
      have hle : (validSizes R).card ≤ (Finset.Icc 3 R).card := card_le_card hsub
      rw [Nat.card_Icc] at hle
      exact_mod_cast (show (validSizes R).card ≤ R by omega)
    have hpowR : (R : ℝ) ^ (A + 20) = (R : ℝ) * (R : ℝ) ^ (A + 19) := by
      rw [← pow_succ', show A + 19 + 1 = A + 20 by omega]
    have hexp : A + j + 18 ≤ j * (A + 19) := by
      have : 1 * (A + 18) ≤ j * (A + 18) := Nat.mul_le_mul_right _ hj
      nlinarith
    have h2pow : (2 : ℝ) ^ (A + j + 18) ≤ (R : ℝ) ^ (A + 19) := by
      rw [hRcast, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    calc
      _ = ∑ k ∈ validSizes R, ∑ y ∈ higherObsAt R A k,
            2 * Real.exp (-(allCutoff A R (Sum.inr y)) ^ 2) := hbi
      _ ≤ ∑ k ∈ validSizes R, 384 / (R : ℝ) ^ (A + 20) := Finset.sum_le_sum hperK
      _ = ((validSizes R).card : ℝ) * (384 / (R : ℝ) ^ (A + 20)) := by simp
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

def extStageC (A : ℕ) : ℝ := 64 * Real.sqrt (2 * (A : ℝ) + 31)

theorem extStageC_pos (A : ℕ) : 0 < extStageC A := by unfold extStageC; positivity

theorem threshold_old_one (A : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    2 * Real.sqrt ((2 * (A : ℝ) + 31) * Real.log R) * Real.sqrt (32 * R * Real.log R) ≤
      extStageC A * Real.sqrt R * Real.log (R + 2) := by
  have hL0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hLR : Real.log R ≤ Real.log (R + 2) := Real.log_le_log (by linarith) (by linarith)
  have hA0 : 0 ≤ 2 * (A : ℝ) + 31 := by positivity
  rw [Real.sqrt_mul hA0, Real.sqrt_mul (by positivity : 0 ≤ 32 * R), Real.sqrt_mul (by norm_num)]
  have hsq : Real.sqrt (Real.log R) * Real.sqrt (Real.log R) = Real.log R := Real.mul_self_sqrt hL0
  have h32 : Real.sqrt 32 ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold extStageC
  calc
    2 * (Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt (Real.log R)) *
        (Real.sqrt 32 * Real.sqrt R * Real.sqrt (Real.log R))
      = (2 * Real.sqrt 32) * Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt R *
          (Real.sqrt (Real.log R) * Real.sqrt (Real.log R)) := by ring
    _ = (2 * Real.sqrt 32) * Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt R * Real.log R := by rw [hsq]
    _ ≤ 64 * Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt R * Real.log (R + 2) := by
        gcongr
        linarith

theorem threshold_old_two (A : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    2 * Real.sqrt ((2 * (A : ℝ) + 31) * Real.log R) * Real.sqrt (512 * R * (Real.log R) ^ 3) ≤
      extStageC A * Real.sqrt R * (Real.log (R + 2)) ^ 2 := by
  have hL0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hLR : Real.log R ≤ Real.log (R + 2) := Real.log_le_log (by linarith) (by linarith)
  have hA0 : 0 ≤ 2 * (A : ℝ) + 31 := by positivity
  have h512 : Real.sqrt 512 ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hL3 : (Real.log R) ^ 3 = (Real.log R) ^ 2 * Real.log R := by ring
  rw [hL3, Real.sqrt_mul hA0, Real.sqrt_mul (by positivity : 0 ≤ 512 * R),
    Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL0]
  have hsq : Real.sqrt (Real.log R) * Real.sqrt (Real.log R) = Real.log R := Real.mul_self_sqrt hL0
  unfold extStageC
  calc
    2 * (Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt (Real.log R)) *
        (Real.sqrt 512 * Real.sqrt R * (Real.log R * Real.sqrt (Real.log R)))
      = (2 * Real.sqrt 512) * Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt R *
          (Real.log R * (Real.sqrt (Real.log R) * Real.sqrt (Real.log R))) := by ring
    _ = (2 * Real.sqrt 512) * Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt R * (Real.log R) ^ 2 := by
        rw [hsq]; ring
    _ ≤ 64 * Real.sqrt (2 * (A : ℝ) + 31) * Real.sqrt R * (Real.log (R + 2)) ^ 2 := by
        gcongr
        linarith

theorem threshold_higher (A k : ℕ) (hk : 3 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    2 * Real.sqrt ((2 * (A : ℝ) + 2 * (k : ℝ) + 30) * Real.log R) *
        Real.sqrt (8 * (k : ℝ) ^ 2 * (4 : ℝ) ^ k * R * (Real.log R) ^ (2 * k - 1)) ≤
      extStageC A * (2 * (k : ℝ)) ^ k * Real.sqrt R * (Real.log (R + 2)) ^ k := by
  have hL0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hLR : Real.log R ≤ Real.log (R + 2) := Real.log_le_log (by linarith) (by linarith)
  have hL2 : 0 ≤ Real.log (R + 2) := hL0.trans hLR
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hA : 2 * (A : ℝ) + 2 * (k : ℝ) + 30 ≤ (2 * (A : ℝ) + 31) * (k : ℝ) := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hk3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_right (show 0 < k by omega) hk
  have hk3sq : (k : ℝ) ^ 3 ≤ ((k : ℝ) ^ k) ^ 2 := by
    have hkk : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hk1
    nlinarith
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

structure ExtGridGood (s : Bits) (A : ℕ) (C : ℝ) (R : ℕ) : Prop where
  oldGood : GridGood s A C R
  higherGood : ∀ y ∈ higherObs R A,
    |hTest R y s| ≤ C * (2 * ((hPattern y).card : ℝ)) ^ (hPattern y).card *
      Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ (hPattern y).card

abbrev Stage := ℕ × ℕ
abbrev ExtStageObs := Σ p : Stage, AllObs (2 ^ p.2)

def extStageRows (S : Finset Stage) : Finset ExtStageObs :=
  S.sigma (fun p => allObs (2 ^ p.2) p.1)

theorem finite_ext_grid {N : ℕ} (hN : 3 ≤ N)
    (hCount : ∀ R ≥ N, (Nat.primeCounting R : ℝ) ≤ 2 * (R : ℝ) / Real.log (R : ℝ))
    (hvar : ∀ R ≥ N, varBudget (R + 1) (linOsc R) ≤ 32 * (R : ℝ) * Real.log (R : ℝ) ∧
      varBudget (R + 1) (pairOsc R) ≤ 512 * (R : ℝ) * (Real.log (R : ℝ)) ^ 3)
    (S : Finset Stage) (hS : ∀ p ∈ S, 1 ≤ p.2 ∧ N ≤ 2 ^ p.2) :
    ∃ s : Bits, ∀ p ∈ S, ExtGridGood s p.1 (extStageC p.1) (2 ^ p.2) := by
  classical
  let d := S.sup (fun p : Stage => 2 ^ p.2 + 1)
  let m (z : ExtStageObs) := 2 ^ z.1.2 + 1
  let F (z : ExtStageObs) := allTest (2 ^ z.1.2) z.2
  let c (z : ExtStageObs) := allCost (2 ^ z.1.2) z.2
  let B (z : ExtStageObs) := allBudget (2 ^ z.1.2) z.2
  let u (z : ExtStageObs) := allCutoff z.1.1 (2 ^ z.1.2) z.2
  have stage_mem (z : ExtStageObs) (hz : z ∈ extStageRows S) : z.1 ∈ S := (mem_sigma.mp hz).1
  have hrad (z : ExtStageObs) (hz : z ∈ extStageRows S) : 3 ≤ 2 ^ z.1.2 :=
    hN.trans (hS z.1 (stage_mem z hz)).2
  have hd (z : ExtStageObs) (hz : z ∈ extStageRows S) : m z ≤ d :=
    Finset.le_sup (f := fun p : Stage => 2 ^ p.2 + 1) (stage_mem z hz)
  have hF (z : ExtStageObs) (_hz : z ∈ extStageRows S) :
      GoldbachOffline.TwinCubeUnion.PrefixSupported (m z) (F z) := by
    intro s t heq
    exact allTest_agree z.2 heq
  have hu (z : ExtStageObs) (hz : z ∈ extStageRows S) : 0 < u z := by
    have hR1 : (1 : ℝ) < (2 ^ z.1.2 : ℕ) := by exact_mod_cast (show 1 < 2 ^ z.1.2 by have := hrad z hz; omega)
    have hL : 0 < Real.log ((2 ^ z.1.2 : ℕ) : ℝ) := Real.log_pos hR1
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl _ => exact Real.sqrt_pos.mpr (mul_pos (by positivity) hL)
    | inr _ => exact Real.sqrt_pos.mpr (mul_pos (by positivity) hL)
  have hTailBudget : (∑ z ∈ extStageRows S, 2 * Real.exp (-(u z) ^ 2)) ≤ 1 := by
    unfold extStageRows
    rw [Finset.sum_sigma]
    calc
      _ ≤ ∑ p ∈ S, weight p.1 p.2 :=
        Finset.sum_le_sum fun p hp => stage_tail_le_weight (hS p hp).1
      _ ≤ 1 := weight_sum_le_one S
  have hBpos (z : ExtStageObs) (hz : z ∈ extStageRows S) : 0 < B z := by
    have hz2 := (mem_sigma.mp hz).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z' => exact grid_budget_positive (hrad ⟨p, Sum.inl z'⟩ hz) z'
    | inr y =>
      have hy : y ∈ higherObs (2 ^ p.2) p.1 := by simpa [allObs] using hz2
      exact hBudget_pos (hrad ⟨p, Sum.inr y⟩ hz) hy
  have hOsc (z : ExtStageObs) (hz : z ∈ extStageRows S) : Osc (m z) (c z) (F z) := by
    have hR1 : 1 ≤ 2 ^ z.1.2 := by have := hrad z hz; omega
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z' => exact grid_osc (2 ^ p.2) hR1 z'
    | inr y => exact hTest_osc hR1 y
  have hVar (z : ExtStageObs) (hz : z ∈ extStageRows S) : varBudget (m z) (c z) ≤ (B z) ^ 2 := by
    have hz2 := (mem_sigma.mp hz).2
    have hRN := (hS z.1 (stage_mem z hz)).2
    rcases z with ⟨p, z'⟩
    cases z' with
    | inl z' => exact grid_variance (hrad ⟨p, Sum.inl z'⟩ hz) z' (hvar _ hRN).1 (hvar _ hRN).2
    | inr y =>
      have hy : y ∈ higherObs (2 ^ p.2) p.1 := by simpa [allObs] using hz2
      exact hTest_var (hrad ⟨p, Sum.inr y⟩ hz) hy (hCount _ hRN)
  obtain ⟨s, hs⟩ := simultaneously_at_own_dimensions (extStageRows S) d m hd F c B u
    hF hu hTailBudget hBpos hOsc hVar
  refine ⟨s, fun p hp => ?_⟩
  let R : ℕ := 2 ^ p.2
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (Nat.one_le_pow _ _ (by decide) : 1 ≤ R)
  constructor
  · intro z hz
    have h := hs ⟨p, Sum.inl z⟩ (mem_sigma.mpr ⟨hp, by simp [allObs, hz]⟩)
    change |gridTest R z s - av (R + 1) (gridTest R z)| ≤
      2 * Real.sqrt ((2 * (p.1 : ℝ) + 31) * Real.log (R : ℝ)) * gridBudget R z at h
    rw [grid_mean, sub_zero] at h
    refine h.trans ?_
    by_cases hh : gridGap z = 0
    · simpa only [gridBudget, gridTolerance, if_pos hh] using threshold_old_one p.1 hR1
    · simpa only [gridBudget, gridTolerance, if_neg hh] using threshold_old_two p.1 hR1
  · intro y hy
    have h := hs ⟨p, Sum.inr y⟩ (mem_sigma.mpr ⟨hp, by simp [allObs, hy]⟩)
    change |hTest R y s - av (R + 1) (hTest R y)| ≤
      2 * Real.sqrt ((2 * (p.1 : ℝ) + 2 * ((hPattern y).card : ℝ) + 30) * Real.log (R : ℝ)) *
        hBudget R y at h
    rw [hTest_mean hy, sub_zero] at h
    exact h.trans (threshold_higher p.1 (hPattern y).card (higherObs_mem_props hy).1 hR1)

theorem global_ext_grid : ∃ s : Bits, ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ J : ℕ,
    ∀ j ≥ J, ExtGridGood s A C (2 ^ j) := by
  classical
  obtain ⟨N₁, hN₁, hCount⟩ := prime_counting_eventually
  obtain ⟨N₂, hN₂, hvar⟩ := variance_eventually
  let N := max 16 (max N₁ N₂)
  have hN3 : 3 ≤ N := by omega
  let J := max 4 (Nat.log 2 N + 1)
  let Good (p : Stage) (s : Bits) : Prop := J ≤ p.2 → ExtGridGood s p.1 (extStageC p.1) (2 ^ p.2)
  have hh (j : ℕ) (hj : J ≤ j) : 1 ≤ j ∧ N ≤ 2 ^ j := by
    have h1 : 1 ≤ j := le_trans (by decide : 1 ≤ 4) ((le_max_left _ _).trans hj)
    have hlog : Nat.log 2 N + 1 ≤ j := (le_max_right _ _).trans hj
    exact ⟨h1, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hlog)⟩
  obtain ⟨s, hs⟩ := common_mask_of_finite_stages (fun p : Stage => 2 ^ p.2 + 1) Good
    (fun p s t heq => by
      constructor <;> intro H hp
      · exact ⟨fun z hz => by rw [← GoldbachOffline.TwinPairShadow.grid_prefix z heq]; exact (H hp).oldGood z hz,
          fun y hy => by rw [← hTest_agree y heq]; exact (H hp).higherGood y hy⟩
      · exact ⟨fun z hz => by rw [GoldbachOffline.TwinPairShadow.grid_prefix z heq]; exact (H hp).oldGood z hz,
          fun y hy => by rw [hTest_agree y heq]; exact (H hp).higherGood y hy⟩)
    (fun S => by
      let U := S.filter (fun p : Stage => J ≤ p.2)
      obtain ⟨s, hs⟩ := finite_ext_grid hN3
        (fun R hR => hCount R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR))
        (fun R hR => hvar R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR))
        U (fun p hp => hh p.2 (mem_filter.mp hp).2)
      exact ⟨s, fun p hp hJ => hs p (mem_filter.mpr ⟨hp, hJ⟩)⟩)
  exact ⟨s, fun A => ⟨extStageC A, extStageC_pos A, J, fun j hj => hs (A, j) hj⟩⟩

/- Transfer from dyadic grid bounds to all continuous (t, θ) and all radii X >= X₀. -/

def hSlots (R l u q a : ℕ) (hl : l ≤ R) (hu : u ≤ R) (hq : q ≤ R) (ha : a ≤ R) :
    Fin 4 → Fin (R + 1) :=
  ![⟨l, by omega⟩, ⟨u, by omega⟩, ⟨q, by omega⟩, ⟨a, by omega⟩]

theorem higher_coeff_bound {R n : ℕ} (hR : 1 ≤ R) (s : Bits) (T : Finset ℕ)
    (hT : ∀ h ∈ T, n + h ≤ R) :
    ‖((((∏ h ∈ T, mask s (n + h)) - (∏ h ∈ T, w (n + h))) : ℝ) : ℂ)‖ ≤
      (2 * Real.log ((R : ℝ) + 2)) ^ T.card := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hL0 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  have hLR : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by linarith)
  have hm := prod_mask_bounds hR s T hT
  have hw := prod_w_bounds hR T hT
  have hm2 : (∏ h ∈ T, mask s (n + h)) ≤ (2 * Real.log ((R : ℝ) + 2)) ^ T.card :=
    hm.2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hw2 : (∏ h ∈ T, w (n + h)) ≤ (2 * Real.log ((R : ℝ) + 2)) ^ T.card :=
    hw.2.trans (pow_le_pow_left₀ hL0 (by linarith) _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem higher_radius_of_grid {R A : ℕ} (hR : 16 ≤ R) {s : Bits} {C : ℝ} (hC : 0 ≤ C)
    (hG : ExtGridGood s A C R)
    {l u q a : ℕ} (hl : l ≤ R) (hu : u ≤ R) (hq : 0 < q) (hqR : q ≤ R) (ha : a < q)
    {t θ : ℝ} (ht : |t| ≤ (R : ℝ) ^ A) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {T : Finset ℕ} (h0 : 0 ∈ T) (h3 : 3 ≤ T.card)
    (hsz : (T.card : ℝ) ^ 2 ≤ Real.log (Real.log ((R : ℝ) + 16)))
    (hgap : ∀ h ∈ T, ∀ h' ∈ T, h + 2 ≠ h')
    (hTR : ∀ h ∈ T, h ≤ R) :
    ‖higherError s ((window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ R)) T t θ‖ ≤
      (2 * C + 36) * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) *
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
  let S := (window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ R)
  let c : ℕ → ℂ := fun n => ((((∏ h ∈ T, mask s (n + h)) - (∏ h ∈ T, w (n + h))) : ℝ) : ℂ)
  let L := Real.log ((R : ℝ) + 2)
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ R := by positivity
    linarith
  have hs : S ⊆ Finset.Icc 1 R :=
    (Finset.filter_subset _ _).trans (window_subset hu)
  have hgrid : ∀ j ∈ tGrid R A, ∀ k ∈ thetaGrid R,
      ‖phaseSum S c ((j : ℝ) / (R : ℝ) ^ 3) ((k : ℝ) / (R : ℝ) ^ 3)‖ ≤
        2 * (C * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * L ^ T.card) := by
    intro j hj k hk
    have hc (b : Bool) :
        |coord b (higherError s S T ((j : ℝ) / (R : ℝ) ^ 3) ((k : ℝ) / (R : ℝ) ^ 3))| ≤
          C * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * L ^ T.card := by
      let y : HigherObs R := (hSlots R l u q a hl hu hqR (ha.le.trans hqR), T, j, k, b)
      have hy : y ∈ higherObs R A :=
        mem_biUnion.mpr ⟨T.card, hKmem, mem_product.mpr ⟨mem_univ _,
          mem_product.mpr ⟨hTmem, mem_product.mpr ⟨hj, mem_product.mpr ⟨hk, mem_univ _⟩⟩⟩⟩⟩
      exact hG.higherGood y hy
    exact norm_le_of_coords (hc true) (hc false)
  have hp := norm_le_of_grid_bounds R A hR1 S hs c ((2 * L) ^ T.card)
    (2 * (C * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * L ^ T.card))
    (by positivity) (fun n hn => higher_coeff_bound hR1 s T (mem_filter.mp hn).2)
    ht hθ0 hθ1 hgrid
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hsqrt1 : 1 ≤ Real.sqrt (R : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hmesh : 9 * (2 * L) ^ T.card / (R : ℝ) ≤
      36 * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * L ^ T.card := by
    have hk1 : (1 : ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
    have h2k : (2 : ℝ) ^ T.card ≤ (2 * (T.card : ℝ)) ^ T.card :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hdiv : 9 * (2 * L) ^ T.card / (R : ℝ) ≤ 9 * (2 * L) ^ T.card :=
      div_le_self (by positivity) hR'
    rw [mul_pow] at hdiv
    have hle1 : 9 * ((2 : ℝ) ^ T.card * L ^ T.card) ≤
        9 * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * L ^ T.card := by
      have : (2 : ℝ) ^ T.card * L ^ T.card ≤ (2 * (T.card : ℝ)) ^ T.card * (Real.sqrt (R : ℝ) * L ^ T.card) := by
        calc
          (2 : ℝ) ^ T.card * L ^ T.card = (2 : ℝ) ^ T.card * (1 * L ^ T.card) := by ring
          _ ≤ (2 * (T.card : ℝ)) ^ T.card * (Real.sqrt (R : ℝ) * L ^ T.card) := by gcongr
      linarith
    have hnn : 0 ≤ (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * L ^ T.card := by positivity
    rw [mul_pow]
    linarith
  change ‖phaseSum S c t θ‖ ≤ (2 * C + 36) * (2 * (T.card : ℝ)) ^ T.card * Real.sqrt (R : ℝ) * L ^ T.card
  linarith

private theorem higher_subwindow {l u q a X R : ℕ} {T : Finset ℕ}
    (h0 : 0 ∈ T) (hTX : ∀ h ∈ T, h ≤ X) (hXR : X ≤ R) :
    (window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X) =
      (window l (min u (X - T.sup id)) q a).filter (fun n => ∀ h ∈ T, n + h ≤ R) := by
  have hsup : T.sup id ≤ X := Finset.sup_le fun h hh => hTX h hh
  ext n
  simp only [window, mem_filter, mem_Ioc, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hl, hu⟩, hmod⟩, hall⟩
    refine ⟨⟨⟨hl, hu, ?_⟩, hmod⟩, fun h hh => (hall h hh).trans hXR⟩
    have hle : ∀ h ∈ T, h ≤ X - n := fun h hh => by have := hall h hh; omega
    have hsup' : T.sup id ≤ X - n := Finset.sup_le hle
    have hnX : n ≤ X := by have := hall 0 h0; omega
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
              C*(8*(T.card : ℝ))^T.card*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^T.card) ∧
          ∀ h : ℕ, 0<h → h≠2 →
            ‖∑ n ∈ W.filter (fun n => n+h≤X),
              ((b n*b (n+h)-w n*w (n+h) : ℝ) : ℂ)*E t θ n‖ ≤
                C*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^2) := by
  classical
  obtain ⟨s, hs⟩ := global_ext_grid
  refine ⟨mask s, fun n => ⟨(mask_bounds s n).1, (mask_bounds s n).2, kills_twin s n⟩, ?_⟩
  intro A
  obtain ⟨C, hC, J, hJ⟩ := hs A
  let C' : ℝ := 2 * C + 36
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨8 * C', by positivity, max 16 (2 ^ J), le_trans (by decide : 4 ≤ 16) (le_max_left _ _), ?_⟩
  intro X hX l u q a hlu hu hq hqX ha t θ ht hθ0 hθ1
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX4 : 4 ≤ X := by omega
  let j := Nat.log 2 X + 1
  let R := 2 ^ j
  have hXR : X < R := (next_dyadic (by omega : 0 < X)).1
  have hR2 : R ≤ 2 * X := (next_dyadic (by omega : 0 < X)).2
  have hR16 : 16 ≤ R := by omega
  have hXJ : 2 ^ J ≤ X := (le_max_right _ _).trans hX
  have hj : J ≤ j := by
    by_contra! hh
    have hr : R ≤ 2 ^ J := Nat.pow_le_pow_right (by decide : 0 < 2) hh.le
    omega
  have hEG : ExtGridGood s A C R := hJ j hj
  have hRG : RadiusGood s A C' R := radius_of_grid (by omega) hEG.oldGood
  obtain ⟨hS, hL0, hXL0, hL⟩ := sqrt_log_scales hX4 hXR.le hR2
  have htR : |t| ≤ (R : ℝ) ^ A :=
    ht.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hXR.le) _)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hRG.linearGood l u q a ((hlu.trans hu).trans hXR.le) (hu.trans hXR.le) hq
      (hqX.trans hXR.le) ha t θ htR hθ0 hθ1
    refine h1.trans ?_
    calc
      C' * Real.sqrt (R : ℝ) * Real.log ((R : ℝ) + 2)
        ≤ C' * (2 * Real.sqrt (X : ℝ)) * (2 * Real.log ((X : ℝ) + 2)) := by gcongr
      _ ≤ 8 * C' * Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) := by
          nlinarith [show 0 ≤ C' * Real.sqrt (X : ℝ) * Real.log ((X : ℝ) + 2) by positivity]
  · intro T h0 h3 hsz hgap
    by_cases hTX : ∀ h ∈ T, h ≤ X
    · have hszR : (T.card : ℝ) ^ 2 ≤ Real.log (Real.log ((R : ℝ) + 16)) := by
        refine hsz.trans (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < X + 16 by omega))) ?_)
        exact Real.log_le_log (by positivity) (by exact_mod_cast (show X + 16 ≤ R + 16 by omega))
      have hsub := higher_subwindow (l := l) (u := u) (q := q) (a := a) h0 hTX hXR.le
      change ‖higherError s ((window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X)) T t θ‖ ≤ _
      rw [hsub]
      have hb := higher_radius_of_grid (u := min u (X - T.sup id)) hR16 hC.le hEG
        ((hlu.trans hu).trans hXR.le) ((min_le_left u (X - T.sup id)).trans (hu.trans hXR.le))
        hq (hqX.trans hXR.le) ha htR hθ0 hθ1 h0 h3 hszR hgap (fun h hh => (hTX h hh).trans hXR.le)
      refine hb.trans ?_
      have hLpow : (Real.log ((R : ℝ) + 2)) ^ T.card ≤ (2 * Real.log ((X : ℝ) + 2)) ^ T.card :=
        pow_le_pow_left₀ hL0 hL T.card
      have h2k : (2 * (T.card : ℝ)) ^ T.card * (2 : ℝ) ^ T.card = (4 * (T.card : ℝ)) ^ T.card := by
        rw [← mul_pow]; congr 1; ring
      have h48 : (4 * (T.card : ℝ)) ^ T.card ≤ (8 * (T.card : ℝ)) ^ T.card :=
        pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) T.card]) _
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
    · push_neg at hTX
      obtain ⟨hbad, hhbad, hgt⟩ := hTX
      have hz : (window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have := (mem_filter.mp hn).2 hbad hhbad
        omega
      change ‖higherError s ((window l u q a).filter (fun n => ∀ h ∈ T, n + h ≤ X)) T t θ‖ ≤ _
      rw [hz, higherError, Finset.sum_empty, norm_zero]
      positivity
  · intro h hh h2
    by_cases hXh : h ≤ X
    · have hsub : (window l u q a).filter (fun n => n + h ≤ X) =
          (window l (min u (X - h)) q a).filter (fun n => n + h ≤ R) := by
        ext n
        simp only [window, mem_filter, mem_Ioc, le_min_iff]
        omega
      change ‖secondError s ((window l u q a).filter (fun n => n + h ≤ X)) h t θ‖ ≤ _
      rw [hsub]
      refine (hRG.pairGood l (min u (X - h)) q a h ((hlu.trans hu).trans hXR.le)
        ((min_le_left _ _).trans (hu.trans hXR.le)) hq (hqX.trans hXR.le) ha hh h2
        (hXh.trans hXR.le) t θ htR hθ0 hθ1).trans ?_
      calc
        C' * Real.sqrt (R : ℝ) * (Real.log ((R : ℝ) + 2)) ^ 2
          ≤ C' * (2 * Real.sqrt (X : ℝ)) * (2 * Real.log ((X : ℝ) + 2)) ^ 2 := by gcongr
        _ = 8 * C' * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 2 := by ring
    · have hz : (window l u q a).filter (fun n => n + h ≤ X) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have := (mem_filter.mp hn).2
        omega
      change ‖secondError s ((window l u q a).filter (fun n => n + h ≤ X)) h t θ‖ ≤ _
      rw [hz, secondError, Finset.sum_empty, norm_zero]
      positivity

end
end Conjectures.TwinPrimes.HigherGapShadowAux

theorem Conjectures.TwinPrimes.RedAHigherGapShadow : by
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
              C*(8*(T.card : ℝ))^T.card*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^T.card) ∧
          ∀ h : ℕ, 0<h → h≠2 →
            ‖∑ n ∈ W.filter (fun n => n+h≤X),
              ((b n*b (n+h)-w n*w (n+h) : ℝ) : ℂ)*E t θ n‖ ≤
                C*Real.sqrt (X : ℝ)*(Real.log ((X : ℝ)+2))^2 :=
  Conjectures.TwinPrimes.HigherGapShadowAux.main_proof
