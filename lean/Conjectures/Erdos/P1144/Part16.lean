import Conjectures.Erdos.P1144.Part14
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Conjectures.Erdos.P1144.Part15
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Conjectures.Erdos.P1144.Part09
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Integral
import Conjectures.Erdos.P1144.Part08
import Conjectures.Erdos.P1144.Part05
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part12

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSmoothing.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144



theorem candidate_iteratedDeriv_prod_bound {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (q : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ q (f i))
    (hb : ∀ i ∈ s, ∀ k ≤ q, ∀ t, |iteratedDeriv k (f i) t| ≤ r i ^ k)
    (k : ℕ) (hk : k ≤ q) (t : ℝ) :
    |iteratedDeriv k (fun x => ∏ i ∈ s, f i x) t| ≤ (∑ i ∈ s, r i) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [iteratedDeriv_const]
  | @insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self _ _)
      have hfs : ∀ j ∈ s, ContDiff ℝ q (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hbs : ∀ j ∈ s, ∀ l ≤ q, ∀ x, |iteratedDeriv l (f j) x| ≤ r j ^ l :=
        fun j hj => hb j (Finset.mem_insert_of_mem hj)
      have hfp : ContDiff ℝ q (fun x => ∏ j ∈ s, f j x) := contDiff_prod hfs
      have he : (fun x => ∏ j ∈ insert i s, f j x) =
          (fun x => f i x * ∏ j ∈ s, f j x) := by
        funext x
        exact Finset.prod_insert hi
      rw [he, iteratedDeriv_fun_mul
        (hfi.of_le (by exact_mod_cast hk)).contDiffAt
        (hfp.of_le (by exact_mod_cast hk)).contDiffAt,
        Finset.sum_insert hi, add_pow]
      calc
        _ ≤ ∑ j ∈ Finset.range (k + 1),
            |(k.choose j : ℝ) * iteratedDeriv j (f i) t *
              iteratedDeriv (k - j) (fun x => ∏ l ∈ s, f l x) t| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (k + 1), r i ^ j * (∑ l ∈ s, r l) ^ (k - j) *
            (k.choose j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hleft := hb i (Finset.mem_insert_self _ _) j (hjk.trans hk) t
          have hright := ih hfs hbs (k - j) ((Nat.sub_le _ _).trans hk)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc
            _ ≤ (k.choose j : ℝ) * r i ^ j * (∑ l ∈ s, r l) ^ (k - j) := by
              gcongr
              exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr i) _)
            _ = _ := by ring

private theorem candidate_compactSupport_iteratedDeriv
    {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv



theorem candidate_bump_derivative_power_bound (b : ContDiffBump (0 : ℝ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k ≤ 3, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k := by
  have hex : ∀ k : Fin 4, ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv (k : ℕ) b t| ≤ C := by
    intro k
    have hc : Continuous (iteratedDeriv (k : ℕ) b) :=
      (b.contDiff : ContDiff ℝ (k : ℕ) b).continuous_iteratedDeriv' _
    simpa only [Real.norm_eq_abs] using
      (candidate_compactSupport_iteratedDeriv b.hasCompactSupport (k : ℕ)).exists_bound_of_continuous hc
  choose C hC using hex
  let B : ℝ := 1 + ∑ k : Fin 4, max 0 (C k)
  have hB : 1 ≤ B := by
    have hs : 0 ≤ ∑ k : Fin 4, max 0 (C k) := Finset.sum_nonneg fun _ _ => le_max_left _ _
    dsimp [B]
    linarith
  refine ⟨B, hB, ?_⟩
  intro k hk t
  by_cases hk0 : k = 0
  · subst k
    simpa only [iteratedDeriv_zero, pow_zero, abs_of_nonneg b.nonneg] using b.le_one (x := t)
  · let j : Fin 4 := ⟨k, by omega⟩
    have hj : C j ≤ B := by
      have hsum := Finset.single_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) =>
        le_max_left 0 (C l)) (Finset.mem_univ j)
      dsimp only [B]
      exact (le_max_right 0 (C j)).trans (hsum.trans (by linarith))
    exact (hC j t).trans (hj.trans (le_self_pow₀ hB hk0))



noncomputable def candidateAbsoluteMaxSmooth {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ) : ℝ :=
  1 - ∏ i ∈ J, b (x i)

theorem candidateAbsoluteMaxSmooth_mem_Icc {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ) :
    candidateAbsoluteMaxSmooth b J x ∈ Icc 0 1 := by
  have h0 : 0 ≤ ∏ i ∈ J, b (x i) := Finset.prod_nonneg fun _ _ => b.nonneg
  have h1 : (∏ i ∈ J, b (x i)) ≤ 1 := Finset.prod_le_one₀
    (fun _ _ => b.nonneg) (fun _ _ => b.le_one)
  constructor <;> dsimp [candidateAbsoluteMaxSmooth] <;> linarith

theorem candidateAbsoluteMaxSmooth_eq_zero {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ J, |x i| ≤ b.rIn) : candidateAbsoluteMaxSmooth b J x = 0 := by
  have hb : ∀ i ∈ J, b (x i) = 1 := by
    intro i hi
    apply b.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx i hi
  simp [candidateAbsoluteMaxSmooth, Finset.prod_eq_one hb]

theorem candidateAbsoluteMaxSmooth_eq_one {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ)
    (hx : ∃ i ∈ J, b.rOut ≤ |x i|) : candidateAbsoluteMaxSmooth b J x = 1 := by
  obtain ⟨i, hi, hx⟩ := hx
  have hb : b (x i) = 0 := b.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using hx)
  simp [candidateAbsoluteMaxSmooth, Finset.prod_eq_zero (f := fun i => b (x i)) hi hb]



theorem candidateAbsoluteMaxSmooth_affine_third_bound {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ k ≤ 3, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k)
    (J : Finset ι) (z a : ι → ℝ) (t : ℝ) :
    |iteratedDeriv 3 (fun s => candidateAbsoluteMaxSmooth b J (fun i => z i + a i * s)) t| ≤
      B ^ 3 * (∑ i ∈ J, |a i|) ^ 3 := by
  have hf (i : ι) : ContDiff ℝ 3 (fun s => b (z i + a i * s)) :=
    b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hd (i : ι) (k : ℕ) (hk : k ≤ 3) (s : ℝ) :
      |iteratedDeriv k (fun t => b (z i + a i * t)) s| ≤ (B * |a i|) ^ k := by
    have hc : ContDiff ℝ k (fun t => b (z i + t)) :=
      b.contDiff.comp (contDiff_const.add contDiff_id)
    rw [iteratedDeriv_comp_const_mul hc (a i), iteratedDeriv_comp_const_add,
      abs_mul, abs_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hb k hk _) (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  have h := candidate_iteratedDeriv_prod_bound J
    (fun i s => b (z i + a i * s)) (fun i => B * |a i|)
    (fun i => mul_nonneg (by linarith) (abs_nonneg _)) 3
    (fun i _ => hf i) (fun i _ => hd i) 3 le_rfl t
  change |iteratedDeriv 3 (fun s => 1 - ∏ i ∈ J, b (z i + a i * s)) t| ≤ _
  rw [iteratedDeriv_const_sub (by norm_num), iteratedDeriv_neg, abs_neg]
  simpa only [← Finset.mul_sum, mul_pow] using h

private theorem candidate_linearForm_update {n : ℕ}
    (a v : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    (∑ p, a p * Function.update v j t p) =
      (∑ p ∈ Finset.univ.erase j, a p * v p) + a j * t := by
  classical
  have he : (fun p => a p * Function.update v j t p) =
      Function.update (fun p => a p * v p) j (a j * t) := by
    funext p
    by_cases hp : p = j
    · subst p
      simp
    · simp [hp]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

private theorem candidate_selected_linear_smooth_replacement
    {n : ℕ} {ι : Type*} (b : ContDiffBump (0 : ℝ)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ k ≤ 3, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k)
    (J : Finset ι) (a : Fin n → ι → ℝ) :
    let F : (Fin n → ℝ) → ℝ := fun v =>
      candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
    |(∫ v, F v ∂Measure.pi (fun _ : Fin n => candidateRademacherLaw)) -
      ∫ v, F v ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)| ≤
      (B ^ 3 / 6) * (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) *
        ∑ p, (∑ i ∈ J, |a p i|) ^ 3 := by
  classical
  dsimp only
  let F : (Fin n → ℝ) → ℝ := fun v =>
    candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
  have hF : Measurable F := by
    unfold F candidateAbsoluteMaxSmooth
    apply measurable_const.sub
    apply Finset.measurable_prod
    intro i _
    exact (b.contDiff : ContDiff ℝ 3 b).continuous.measurable.comp
      (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p))
  have hD : ∀ v, |F v| ≤ 1 := by
    intro v
    have h := candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p, a p i * v p)
    exact (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  have hsection (j : Fin n) (v : Fin n → ℝ) :
      (fun t => F (Function.update v j t)) =
        (fun t => candidateAbsoluteMaxSmooth b J
          (fun i => (∑ p ∈ Finset.univ.erase j, a p i * v p) + a j i * t)) := by
    funext t
    unfold F
    congr 1
    funext i
    exact candidate_linearForm_update (fun p => a p i) v j t
  have hC3 (j : Fin n) (v : Fin n → ℝ) :
      ContDiff ℝ 3 (fun t => F (Function.update v j t)) := by
    rw [hsection]
    unfold candidateAbsoluteMaxSmooth
    apply contDiff_const.sub
    apply contDiff_prod
    intro i _
    exact b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hC (j : Fin n) (v : Fin n → ℝ) (t : ℝ) :
      |iteratedDeriv 3 (fun s => F (Function.update v j s)) t| ≤
        B ^ 3 * (∑ i ∈ J, |a j i|) ^ 3 := by
    rw [hsection]
    exact candidateAbsoluteMaxSmooth_affine_third_bound b hB hb J _ _ t
  have h := candidate_pi_rademacher_gaussian_smooth_replacement F hF
    (fun j => B ^ 3 * (∑ i ∈ J, |a j i|) ^ 3) hD hC3 hC
  rw [← Finset.mul_sum] at h
  exact h.trans_eq (by ring)

private theorem candidate_selected_linear_max_comparison_of_bump
    {n : ℕ} {ι : Type*} (b : ContDiffBump (0 : ℝ)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ k ≤ 3, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k)
    (J : Finset ι) (a : Fin n → ι → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {v | ∃ i ∈ J, b.rOut ≤ |∑ p, a p i * v p|} ≤
      (Measure.pi (fun _ : Fin n => candidateRademacherLaw)).real
        {v | ∃ i ∈ J, b.rIn < |∑ p, a p i * v p|} +
      (B ^ 3 / 6) * (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) *
        ∑ p, (∑ i ∈ J, |a p i|) ^ 3 := by
  classical
  let R : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => candidateRademacherLaw
  let G : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let F : (Fin n → ℝ) → ℝ := fun v =>
    candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
  let ER : Set (Fin n → ℝ) := {v | ∃ i ∈ J, b.rIn < |∑ p, a p i * v p|}
  let EG : Set (Fin n → ℝ) := {v | ∃ i ∈ J, b.rOut ≤ |∑ p, a p i * v p|}
  have hlin (i : ι) : Measurable fun v : Fin n → ℝ => ∑ p, a p i * v p :=
    Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p)
  have hER : MeasurableSet ER := by
    convert J.measurableSet_biUnion (fun i _ => measurableSet_lt
      (measurable_const : Measurable (fun _ : Fin n → ℝ => b.rIn)) (hlin i).abs) using 1
    ext v
    simp [ER]
  have hEG : MeasurableSet EG := by
    convert J.measurableSet_biUnion (fun i _ => measurableSet_le
      (measurable_const : Measurable (fun _ : Fin n → ℝ => b.rOut)) (hlin i).abs) using 1
    ext v
    simp [EG]
  have hF : Measurable F := measurable_const.sub
    (Finset.measurable_prod _ fun i _ =>
      (b.contDiff : ContDiff ℝ 3 b).continuous.measurable.comp (hlin i))
  have hFi (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P] : Integrable F P := by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    filter_upwards [] with v
    have h := candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p, a p i * v p)
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hFR : (∫ v, F v ∂R) ≤ R.real ER := by
    rw [← integral_indicator_one hER]
    apply integral_mono (hFi R) ((integrable_const _).indicator hER)
    intro v
    by_cases hv : v ∈ ER
    · rw [indicator_of_mem hv]
      exact (candidateAbsoluteMaxSmooth_mem_Icc b J _).2
    · rw [indicator_of_notMem hv]
      apply le_of_eq
      apply candidateAbsoluteMaxSmooth_eq_zero
      intro i hi
      exact le_of_not_gt fun h => hv ⟨i, hi, h⟩
  have hFG : G.real EG ≤ ∫ v, F v ∂G := by
    rw [← integral_indicator_one hEG]
    apply integral_mono ((integrable_const _).indicator hEG) (hFi G)
    intro v
    by_cases hv : v ∈ EG
    · rw [indicator_of_mem hv]
      exact le_of_eq (candidateAbsoluteMaxSmooth_eq_one b J _ hv).symm
    · rw [indicator_of_notMem hv]
      exact (candidateAbsoluteMaxSmooth_mem_Icc b J _).1
  have hrep := candidate_selected_linear_smooth_replacement b hB hb J a
  change |(∫ v, F v ∂R) - ∫ v, F v ∂G| ≤ _ at hrep
  rw [abs_sub_comm] at hrep
  have hdiff := (le_abs_self ((∫ v, F v ∂G) - ∫ v, F v ∂R)).trans hrep
  change G.real EG ≤ R.real ER + _
  linarith





theorem candidate_selected_linear_max_rademacher_comparison
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (J : Finset (Fin m)) (a : Fin n → Fin m → ℝ),
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
          {v | ∃ i ∈ J, K + δ ≤ |∑ p, a p i * v p|} ≤
        (Measure.pi (fun _ : Fin n => candidateRademacherLaw)).real
          {v | ∃ i ∈ J, K < |∑ p, a p i * v p|} +
        C * ∑ p, (∑ i ∈ J, |a p i|) ^ 3 := by
  let b : ContDiffBump (0 : ℝ) := ⟨K, K + δ, hK, by linarith⟩
  obtain ⟨B, hB, hb⟩ := candidate_bump_derivative_power_bound b
  let C := (B ^ 3 / 6) * (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1)
  have hC : 0 < C := by
    have hthird : 0 ≤ ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1 :=
      integral_nonneg fun t => pow_nonneg (abs_nonneg t) 3
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro n m J a
  exact candidate_selected_linear_max_comparison_of_bump b hB hb J a

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperThresholdSelector.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144


noncomputable def largePrimeExceedanceSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Finset ℕ :=
  by
    classical
    exact
      (testSet j).filter fun N =>
        M j + buffer j ≤ largePrimeProcess omega (cut j) (N + 1)


noncomputable def smoothBadSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Finset ℕ :=
  by
    classical
    exact
      (testSet j).filter fun N =>
        smoothProcess omega (cut j) (N + 1) < -buffer j




noncomputable def thresholdSmoothOverlapSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Finset ℕ :=
  by
    classical
    exact
      (testSet j).filter fun N =>
        M j + buffer j ≤ largePrimeProcess omega (cut j) (N + 1) ∧
          smoothProcess omega (cut j) (N + 1) < -buffer j

theorem mem_largePrimeExceedanceSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j N : ℕ) :
    N ∈ largePrimeExceedanceSet testSet cut M buffer omega j ↔
      N ∈ testSet j ∧
        M j + buffer j ≤ largePrimeProcess omega (cut j) (N + 1) := by
  classical
  unfold largePrimeExceedanceSet
  simp


theorem mem_thresholdSmoothOverlapSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j N : ℕ) :
    N ∈ thresholdSmoothOverlapSet testSet cut M buffer omega j ↔
      N ∈ testSet j ∧
        M j + buffer j ≤ largePrimeProcess omega (cut j) (N + 1) ∧
          smoothProcess omega (cut j) (N + 1) < -buffer j := by
  classical
  unfold thresholdSmoothOverlapSet
  simp



def thresholdFewExceedances
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (r : ℕ → ℕ) (j : ℕ) : Set Omega :=
  {omega |
    (largePrimeExceedanceSet testSet cut M buffer omega j).card < r j}



def thresholdSmoothOverlapMany
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (r : ℕ → ℕ) (j : ℕ) : Set Omega :=
  {omega |
    r j ≤ (thresholdSmoothOverlapSet testSet cut M buffer omega j).card}



theorem largePrimeExceedanceSet_subset_thresholdSmoothOverlapSet_of_blockFailure
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (testSet : ℕ → Finset ℕ) (omega : Omega) (j : ℕ)
    (testSet_in_block :
      ∀ N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j))
    (testSet_in_range :
      ∀ N, N ∈ testSet j → N + 1 < (cut j) ^ 2)
    (hfail : omega ∈ blockFailure lo hi M j) :
    largePrimeExceedanceSet testSet cut M buffer omega j ⊆
      thresholdSmoothOverlapSet testSet cut M buffer omega j := by
  intro N hN
  rw [mem_largePrimeExceedanceSet] at hN
  rcases hN with ⟨hNtest, hlarge⟩
  rw [mem_thresholdSmoothOverlapSet]
  refine ⟨hNtest, hlarge, ?_⟩
  by_contra hsmooth_not_bad
  have hsmooth :
      -buffer j ≤ smoothProcess omega (cut j) (N + 1) :=
    not_lt.mp hsmooth_not_bad
  have hsucc : blockSuccess lo hi M omega j :=
    blockSuccess_of_largePrimeProcess_ge_of_smoothProcess_ge
      lo hi cut M buffer omega j N
      (testSet_in_block N hNtest)
      (testSet_in_range N hNtest)
      hlarge
      hsmooth
  exact hfail hsucc






theorem blockFailure_subset_good_compl_union_few_union_overlapMany
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (testSet : ℕ → Finset ℕ) (good : ℕ → Set Omega) (r : ℕ → ℕ)
    (j : ℕ)
    (testSet_in_block :
      ∀ N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j))
    (testSet_in_range :
      ∀ N, N ∈ testSet j → N + 1 < (cut j) ^ 2) :
    blockFailure lo hi M j ⊆
      (good j)ᶜ ∪
        ((good j ∩ thresholdFewExceedances testSet cut M buffer r j) ∪
          thresholdSmoothOverlapMany testSet cut M buffer r j) := by
  intro omega hfail
  by_cases hgood : omega ∈ good j
  · by_cases hfew :
      omega ∈ thresholdFewExceedances testSet cut M buffer r j
    · exact Or.inr (Or.inl ⟨hgood, hfew⟩)
    · right
      right
      have hnotfew :
          r j ≤
            (largePrimeExceedanceSet testSet cut M buffer omega j).card :=
        not_lt.mp hfew
      have hcard :
          (largePrimeExceedanceSet testSet cut M buffer omega j).card ≤
            (thresholdSmoothOverlapSet testSet cut M buffer omega j).card :=
        Finset.card_le_card
          (largePrimeExceedanceSet_subset_thresholdSmoothOverlapSet_of_blockFailure
            lo hi cut M buffer testSet omega j
            testSet_in_block testSet_in_range hfail)
      exact le_trans hnotfew hcard
  · exact Or.inl hgood






structure HarperThresholdSelectorBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failFew : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  r_pos : ∀ j, 0 < r j
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j, (failGood j + failFew j + failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_few_exceedances :
    ∀ j,
      mu (good j ∩ thresholdFewExceedances testSet cut M buffer r j) ≤
        failFew j
  prob_overlap_many :
    ∀ j,
      mu (thresholdSmoothOverlapMany testSet cut M buffer r j) ≤
        failOverlap j



noncomputable def positiveBlockOmega_of_harperThresholdSelectorBlockCertificate
    (h : HarperThresholdSelectorBlockCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := fun j => h.failGood j + h.failFew j + h.failOverlap j
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    let few :=
      thresholdFewExceedances h.testSet h.cut h.M h.buffer h.r j
    let overlap :=
      thresholdSmoothOverlapMany h.testSet h.cut h.M h.buffer h.r j
    calc
      mu (blockFailure h.lo h.hi h.M j)
          ≤ mu ((h.good j)ᶜ ∪ ((h.good j ∩ few) ∪ overlap)) := by
            exact
              measure_mono
                (blockFailure_subset_good_compl_union_few_union_overlapMany
                  h.lo h.hi h.cut h.M h.buffer h.testSet h.good h.r j
                  (h.testSet_in_block j)
                  (h.testSet_in_range j))
      _ ≤ mu (h.good j)ᶜ + mu ((h.good j ∩ few) ∪ overlap) :=
            measure_union_le _ _
      _ ≤ mu (h.good j)ᶜ + (mu (h.good j ∩ few) + mu overlap) :=
            (add_le_add) (le_refl _) (measure_union_le _ _)
      _ ≤ h.failGood j + (h.failFew j + h.failOverlap j) :=
            (add_le_add)
              (h.prob_good_compl j)
              (add_le_add
                (h.prob_few_exceedances j)
                (h.prob_overlap_many j))
      _ = h.failGood j + h.failFew j + h.failOverlap j := by
            rw [add_assoc]


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperBlockSchedule.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos
namespace Problem520
















def harperBlockEndpoint (j : ℕ) : ℕ := 2 ^ (16 * 2 ^ j)

theorem harperBlockEndpoint_pos (j : ℕ) :
    0 < harperBlockEndpoint j := by
  exact pow_pos (by norm_num) _

theorem harperBlockEndpoint_ge_sixteen (j : ℕ) :
    16 ≤ harperBlockEndpoint j := by
  have hexp : 4 ≤ 16 * 2 ^ j := by
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hmono := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
  norm_num at hmono ⊢
  exact hmono

theorem harperBlockEndpoint_succ (j : ℕ) :
    harperBlockEndpoint (j + 1) = harperBlockEndpoint j ^ 2 := by
  unfold harperBlockEndpoint
  rw [show 16 * 2 ^ (j + 1) = (16 * 2 ^ j) * 2 by
    rw [pow_succ]
    ring, pow_mul]

theorem strictMono_harperBlockEndpoint :
    StrictMono harperBlockEndpoint := by
  intro j k hjk
  unfold harperBlockEndpoint
  apply Nat.pow_lt_pow_right (by norm_num)
  have hpow : 2 ^ j < 2 ^ k :=
    Nat.pow_lt_pow_right (by norm_num) hjk
  exact Nat.mul_lt_mul_of_pos_left hpow (by norm_num)

theorem monotone_harperBlockEndpoint :
    Monotone harperBlockEndpoint :=
  strictMono_harperBlockEndpoint.monotone


def harperScheduledPrimeBlock (y j : ℕ) :
    Finset (HarperPrimeIndex y) :=
  harperPrimeInterval y (harperBlockEndpoint j)
    (harperBlockEndpoint (j + 1))

@[simp] theorem mem_harperScheduledPrimeBlock
    {y j : ℕ} (p : HarperPrimeIndex y) :
    p ∈ harperScheduledPrimeBlock y j ↔
      harperBlockEndpoint j < p.1 ∧
        p.1 ≤ harperBlockEndpoint (j + 1) := by
  simp [harperScheduledPrimeBlock]


theorem four_le_prime_of_mem_harperScheduledPrimeBlock
    {y j : ℕ} {p : HarperPrimeIndex y}
    (hp : p ∈ harperScheduledPrimeBlock y j) :
    4 ≤ p.1 := by
  have hlo := harperBlockEndpoint_ge_sixteen j
  have hp' := (mem_harperScheduledPrimeBlock p).mp hp
  omega



theorem sixteen_le_prime_of_mem_harperScheduledPrimeBlock
    {y j : ℕ} {p : HarperPrimeIndex y}
    (hp : p ∈ harperScheduledPrimeBlock y j) :
    16 ≤ p.1 := by
  have hlo := harperBlockEndpoint_ge_sixteen j
  have hp' := (mem_harperScheduledPrimeBlock p).mp hp
  omega


theorem disjoint_harperScheduledPrimeBlock
    (y : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (harperScheduledPrimeBlock y j)
      (harperScheduledPrimeBlock y k) := by
  wlog hlt : j < k generalizing j k
  · have hkj : k < j := by omega
    exact (this hkj.ne hkj).symm
  rw [Finset.disjoint_left]
  intro p hpj hpk
  have hj := (mem_harperScheduledPrimeBlock p).mp hpj
  have hk := (mem_harperScheduledPrimeBlock p).mp hpk
  have hjk' : j + 1 ≤ k := by omega
  have hscale : harperBlockEndpoint (j + 1) ≤
      harperBlockEndpoint k := monotone_harperBlockEndpoint hjk'
  omega







theorem exists_harperBlock_bracket_iff (n m : ℕ) :
    (∃ j < n, harperBlockEndpoint j < m ∧
        m ≤ harperBlockEndpoint (j + 1)) ↔
      harperBlockEndpoint 0 < m ∧ m ≤ harperBlockEndpoint n := by
  induction n with
  | zero => simp
  | succ n ih =>
      constructor
      · rintro ⟨j, hj, hjlo, hjhi⟩
        have hzeroj : harperBlockEndpoint 0 ≤ harperBlockEndpoint j :=
          monotone_harperBlockEndpoint (Nat.zero_le j)
        have hjn : j + 1 ≤ n + 1 := by omega
        have hscale : harperBlockEndpoint (j + 1) ≤
            harperBlockEndpoint (n + 1) :=
          monotone_harperBlockEndpoint hjn
        exact ⟨lt_of_le_of_lt hzeroj hjlo, hjhi.trans hscale⟩
      · rintro ⟨hzero, htop⟩
        by_cases hm : m ≤ harperBlockEndpoint n
        · obtain ⟨j, hjn, hjlo, hjhi⟩ := ih.mpr ⟨hzero, hm⟩
          exact ⟨j, by omega, hjlo, hjhi⟩
        · exact ⟨n, by omega, Nat.lt_of_not_ge hm, by simpa using htop⟩


def harperScheduledPrimeRange (y n : ℕ) :
    Finset (HarperPrimeIndex y) :=
  (Finset.range n).biUnion (harperScheduledPrimeBlock y)

@[simp] theorem mem_harperScheduledPrimeRange
    {y n : ℕ} (p : HarperPrimeIndex y) :
    p ∈ harperScheduledPrimeRange y n ↔
      harperBlockEndpoint 0 < p.1 ∧
        p.1 ≤ harperBlockEndpoint n := by
  rw [harperScheduledPrimeRange]
  simp only [Finset.mem_biUnion, Finset.mem_range,
    mem_harperScheduledPrimeBlock]
  exact exists_harperBlock_bracket_iff n p.1


end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperCharacteristic.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem520











noncomputable def harperCenteredLinearPrimeIncrement
    (p : ℕ) (t u : ℝ) (b : Bool) : ℝ :=
  harperLinearPrimeIncrement p u b -
    harperTiltBias p t *
      (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))



noncomputable def harperCenteredLinearPrimeVariance
    (p : ℕ) (t u : ℝ) : ℝ :=
  (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2 *
    (1 - harperTiltBias p t ^ 2)


theorem integral_harperCenteredLinearPrimeIncrement
    (p : ℕ) (t u : ℝ) :
    (∫ b, harperCenteredLinearPrimeIncrement p t u b
        ∂harperTiltedCoin p t) = 0 := by
  rw [integral_harperTiltedCoin]
  have hlin := integral_harperLinearPrimeIncrement p t u
  rw [integral_harperTiltedCoin] at hlin
  have hsum := harperTiltedCoinWeight_false_add_true p t
  unfold harperCenteredLinearPrimeIncrement
  calc
    harperTiltedCoinWeight p t false *
          (harperLinearPrimeIncrement p u false -
            harperTiltBias p t *
              (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))) +
        harperTiltedCoinWeight p t true *
          (harperLinearPrimeIncrement p u true -
            harperTiltBias p t *
              (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))) =
        (harperTiltedCoinWeight p t false *
            harperLinearPrimeIncrement p u false +
          harperTiltedCoinWeight p t true *
            harperLinearPrimeIncrement p u true) -
          (harperTiltedCoinWeight p t false +
            harperTiltedCoinWeight p t true) *
            (harperTiltBias p t *
              (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))) := by ring
    _ = 0 := by rw [hlin, hsum, one_mul, sub_self]


theorem integral_harperCenteredLinearPrimeIncrement_sq
    (p : ℕ) (t u : ℝ) :
    (∫ b, harperCenteredLinearPrimeIncrement p t u b ^ 2
        ∂harperTiltedCoin p t) =
      harperCenteredLinearPrimeVariance p t u := by
  simpa only [harperCenteredLinearPrimeIncrement,
    harperCenteredLinearPrimeVariance] using
      integral_harperLinearPrimeIncrement_sub_mean_sq p t u


theorem integral_abs_harperCenteredLinearPrimeIncrement_pow_three_le
    {p : ℕ} (hp : 4 ≤ p) (t u : ℝ) :
    (∫ b, |harperCenteredLinearPrimeIncrement p t u b| ^ 3
        ∂harperTiltedCoin p t) ≤
      8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  simpa only [harperCenteredLinearPrimeIncrement] using
    integral_abs_harperLinearPrimeIncrement_sub_mean_pow_three_le hp t u



noncomputable def harperCharacteristicExponent
    (p : ℕ) (t u v : ℝ) (b : Bool) : ℂ :=
  ((v * harperCenteredLinearPrimeIncrement p t u b : ℝ) : ℂ) * Complex.I


theorem norm_harperCharacteristicExponent
    (p : ℕ) (t u v : ℝ) (b : Bool) :
    ‖harperCharacteristicExponent p t u v b‖ =
      |v| * |harperCenteredLinearPrimeIncrement p t u b| := by
  rw [harperCharacteristicExponent, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul]



theorem norm_harperCharacteristicExponent_le_one
    {p : ℕ} (hp : 4 ≤ p) (t u v : ℝ)
    (hsmall : |v| * (2 * (Real.sqrt (p : ℝ))⁻¹) ≤ 1)
    (b : Bool) :
    ‖harperCharacteristicExponent p t u v b‖ ≤ 1 := by
  rw [norm_harperCharacteristicExponent]
  exact (mul_le_mul_of_nonneg_left
      (abs_harperLinearPrimeIncrement_sub_mean_le hp t u b)
      (abs_nonneg v)).trans hsmall


noncomputable def harperCharacteristicQuadratic
    (p : ℕ) (t u v : ℝ) (b : Bool) : ℂ :=
  1 + harperCharacteristicExponent p t u v b +
    harperCharacteristicExponent p t u v b ^ 2 / 2




theorem norm_exp_harperCharacteristicExponent_sub_quadratic_le
    {p : ℕ} (hp : 4 ≤ p) (t u v : ℝ)
    (hsmall : |v| * (2 * (Real.sqrt (p : ℝ))⁻¹) ≤ 1)
    (b : Bool) :
    ‖Complex.exp (harperCharacteristicExponent p t u v b) -
        harperCharacteristicQuadratic p t u v b‖ ≤
      |v| ^ 3 * |harperCenteredLinearPrimeIncrement p t u b| ^ 3 := by
  let z := harperCharacteristicExponent p t u v b
  have hz : ‖z‖ ≤ 1 :=
    norm_harperCharacteristicExponent_le_one hp t u v hsmall b
  have hExp := Complex.exp_bound hz (n := 3) (by decide)
  have hpoly :
      (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) =
        harperCharacteristicQuadratic p t u v b := by
    dsimp [harperCharacteristicQuadratic, z]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hpoly] at hExp
  calc
    ‖Complex.exp z - harperCharacteristicQuadratic p t u v b‖ ≤
        ‖z‖ ^ 3 *
          ((Nat.succ 3 : ℝ) * ((Nat.factorial 3) * (3 : ℕ) : ℝ)⁻¹) := hExp
    _ ≤ ‖z‖ ^ 3 := by
      have hzpow : 0 ≤ ‖z‖ ^ 3 := by positivity
      norm_num [Nat.factorial]
      linarith
    _ = |v| ^ 3 *
        |harperCenteredLinearPrimeIncrement p t u b| ^ 3 := by
      rw [norm_harperCharacteristicExponent]
      ring


noncomputable def harperTiltedLinearPrimeCharacteristic
    (p : ℕ) (t u v : ℝ) : ℂ :=
  ∫ b, Complex.exp (harperCharacteristicExponent p t u v b)
    ∂harperTiltedCoin p t


theorem integral_harperCharacteristicExponent
    (p : ℕ) (t u v : ℝ) :
    (∫ b, harperCharacteristicExponent p t u v b
        ∂harperTiltedCoin p t) = 0 := by
  unfold harperCharacteristicExponent
  calc
    (∫ b,
        ((v * harperCenteredLinearPrimeIncrement p t u b : ℝ) : ℂ) *
          Complex.I ∂harperTiltedCoin p t) =
        (∫ b,
          ((v * harperCenteredLinearPrimeIncrement p t u b : ℝ) : ℂ)
          ∂harperTiltedCoin p t) * Complex.I :=
      integral_mul_const Complex.I _
    _ =
        ((∫ b, v * harperCenteredLinearPrimeIncrement p t u b
            ∂harperTiltedCoin p t : ℝ) : ℂ) * Complex.I := by
      have hcast :
          (∫ b,
              ((v * harperCenteredLinearPrimeIncrement p t u b : ℝ) : ℂ)
              ∂harperTiltedCoin p t) =
            ((∫ b, v * harperCenteredLinearPrimeIncrement p t u b
                ∂harperTiltedCoin p t : ℝ) : ℂ) :=
        integral_ofReal
      exact congrArg (fun z : ℂ ↦ z * Complex.I) hcast
    _ = 0 := by
      rw [integral_const_mul,
        integral_harperCenteredLinearPrimeIncrement]
      simp



theorem integral_harperCharacteristicExponent_sq
    (p : ℕ) (t u v : ℝ) :
    (∫ b, harperCharacteristicExponent p t u v b ^ 2
        ∂harperTiltedCoin p t) =
      -((v ^ 2 * harperCenteredLinearPrimeVariance p t u : ℝ) : ℂ) := by
  have hpoint (b : Bool) :
      harperCharacteristicExponent p t u v b ^ 2 =
        -((v ^ 2 * harperCenteredLinearPrimeIncrement p t u b ^ 2 : ℝ) : ℂ) := by
    unfold harperCharacteristicExponent
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  simp_rw [hpoint]
  rw [integral_neg]
  have hcast :
      (∫ b,
          ((v ^ 2 * harperCenteredLinearPrimeIncrement p t u b ^ 2 : ℝ) : ℂ)
          ∂harperTiltedCoin p t) =
        ((∫ b, v ^ 2 * harperCenteredLinearPrimeIncrement p t u b ^ 2
            ∂harperTiltedCoin p t : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast]
  rw [integral_const_mul,
    integral_harperCenteredLinearPrimeIncrement_sq]



theorem integral_harperCharacteristicQuadratic
    (p : ℕ) (t u v : ℝ) :
    (∫ b, harperCharacteristicQuadratic p t u v b
        ∂harperTiltedCoin p t) =
      1 - ((v ^ 2 * harperCenteredLinearPrimeVariance p t u / 2 : ℝ) : ℂ) := by
  have hone :
      (∫ _b : Bool, (1 : ℂ) ∂harperTiltedCoin p t) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hdiv :
      (∫ b, harperCharacteristicExponent p t u v b ^ 2 / 2
          ∂harperTiltedCoin p t) =
        -((v ^ 2 * harperCenteredLinearPrimeVariance p t u : ℝ) : ℂ) / 2 := by
    calc
      (∫ b, harperCharacteristicExponent p t u v b ^ 2 / 2
          ∂harperTiltedCoin p t) =
          (∫ b, harperCharacteristicExponent p t u v b ^ 2
            ∂harperTiltedCoin p t) / 2 :=
        integral_div 2 _
      _ = -((v ^ 2 * harperCenteredLinearPrimeVariance p t u : ℝ) : ℂ) / 2 := by
        rw [integral_harperCharacteristicExponent_sq]
  unfold harperCharacteristicQuadratic
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    hone, integral_harperCharacteristicExponent, hdiv]
  push_cast
  ring




theorem norm_harperTiltedLinearPrimeCharacteristic_sub_quadratic_le
    {p : ℕ} (hp : 4 ≤ p) (t u v : ℝ)
    (hsmall : |v| * (2 * (Real.sqrt (p : ℝ))⁻¹) ≤ 1) :
    ‖harperTiltedLinearPrimeCharacteristic p t u v -
        (1 - ((v ^ 2 * harperCenteredLinearPrimeVariance p t u / 2 : ℝ) : ℂ))‖ ≤
      8 * |v| ^ 3 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  let R : Bool → ℂ := fun b ↦
    Complex.exp (harperCharacteristicExponent p t u v b) -
      harperCharacteristicQuadratic p t u v b
  have hidentity :
      harperTiltedLinearPrimeCharacteristic p t u v -
          (1 - ((v ^ 2 * harperCenteredLinearPrimeVariance p t u / 2 : ℝ) : ℂ)) =
        ∫ b, R b ∂harperTiltedCoin p t := by
    rw [← integral_harperCharacteristicQuadratic p t u v]
    exact (integral_sub Integrable.of_finite Integrable.of_finite).symm
  rw [hidentity]
  calc
    ‖∫ b, R b ∂harperTiltedCoin p t‖ ≤
        ∫ b, ‖R b‖ ∂harperTiltedCoin p t :=
      norm_integral_le_integral_norm R
    _ ≤ ∫ b,
        |v| ^ 3 * |harperCenteredLinearPrimeIncrement p t u b| ^ 3
        ∂harperTiltedCoin p t := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      exact fun b ↦
        norm_exp_harperCharacteristicExponent_sub_quadratic_le
          hp t u v hsmall b
    _ = |v| ^ 3 *
        ∫ b, |harperCenteredLinearPrimeIncrement p t u b| ^ 3
          ∂harperTiltedCoin p t := by
      rw [integral_const_mul]
    _ ≤ |v| ^ 3 * (8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
      exact mul_le_mul_of_nonneg_left
        (integral_abs_harperCenteredLinearPrimeIncrement_pow_three_le hp t u)
        (by positivity)
    _ = 8 * |v| ^ 3 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by ring





noncomputable def harperCenteredLinearPrimeBlockSum
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∑ p ∈ S, harperCenteredLinearPrimeIncrement p.1 t u (eta p)


noncomputable def harperCharacteristicBlockExponent
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u v : ℝ) (eta : HarperPrimeCube y) : ℂ :=
  ((v * harperCenteredLinearPrimeBlockSum y S t u eta : ℝ) : ℂ) * Complex.I


theorem harperCharacteristicBlockExponent_eq_sum
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u v : ℝ) (eta : HarperPrimeCube y) :
    harperCharacteristicBlockExponent y S t u v eta =
      ∑ p ∈ S, harperCharacteristicExponent p.1 t u v (eta p) := by
  unfold harperCharacteristicBlockExponent harperCenteredLinearPrimeBlockSum
    harperCharacteristicExponent
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]



theorem exp_harperCharacteristicBlockExponent_eq_prod
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u v : ℝ) (eta : HarperPrimeCube y) :
    Complex.exp (harperCharacteristicBlockExponent y S t u v eta) =
      ∏ p ∈ S,
        Complex.exp (harperCharacteristicExponent p.1 t u v (eta p)) := by
  rw [harperCharacteristicBlockExponent_eq_sum, Complex.exp_sum]



noncomputable def harperTiltedLinearPrimeBlockCharacteristic
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u v : ℝ) : ℂ :=
  ∫ eta, Complex.exp (harperCharacteristicBlockExponent y S t u v eta)
    ∂harperTiltedCubeLaw y t



theorem integral_harperTiltedCube_eval_complex
    (y : ℕ) (t : ℝ) (p : HarperPrimeIndex y) (g : Bool → ℂ) :
    (∫ eta, g (eta p) ∂harperTiltedCubeLaw y t) =
      ∫ b, g b ∂harperTiltedCoin p.1 t := by
  have hmp := measurePreserving_harperTiltedCube_eval y t p
  calc
    (∫ eta, g (eta p) ∂harperTiltedCubeLaw y t) =
        ∫ b, g b ∂Measure.map
          (fun eta : HarperPrimeCube y ↦ eta p)
          (harperTiltedCubeLaw y t) := by
      symm
      exact integral_map hmp.measurable.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ b, g b ∂harperTiltedCoin p.1 t := by
      rw [hmp.map_eq]



theorem harperTiltedLinearPrimeBlockCharacteristic_eq_prod
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u v : ℝ) :
    harperTiltedLinearPrimeBlockCharacteristic y S t u v =
      ∏ p ∈ S, harperTiltedLinearPrimeCharacteristic p.1 t u v := by
  let coord : S → HarperPrimeCube y → Bool :=
    fun p eta ↦ eta p.1
  let g : (p : S) → Bool → ℂ :=
    fun p b ↦ Complex.exp (harperCharacteristicExponent p.1.1 t u v b)
  have hcoord : iIndepFun coord (harperTiltedCubeLaw y t) := by
    exact iIndepFun.precomp Subtype.val_injective
      (iIndepFun_harperTiltedCube_coordinates y t)
  have hfunctions : iIndepFun
      (fun p : S ↦ g p ∘ coord p) (harperTiltedCubeLaw y t) :=
    hcoord.comp g (fun _ ↦ measurable_of_finite _)
  have hprod := hfunctions.integral_fun_prod_eq_prod_integral
    (fun p ↦ (measurable_of_finite (g p ∘ coord p)).aestronglyMeasurable)
  calc
    harperTiltedLinearPrimeBlockCharacteristic y S t u v =
        ∫ eta, ∏ p ∈ S,
          Complex.exp (harperCharacteristicExponent p.1 t u v (eta p))
          ∂harperTiltedCubeLaw y t := by
      apply integral_congr_ae
      exact ae_of_all _ fun eta ↦
        exp_harperCharacteristicBlockExponent_eq_prod y S t u v eta
    _ = ∫ eta, ∏ p : S,
          Complex.exp
            (harperCharacteristicExponent p.1.1 t u v (eta p.1))
          ∂harperTiltedCubeLaw y t := by
      congr 1
      funext eta
      exact (Finset.prod_coe_sort S
        (fun p ↦ Complex.exp
          (harperCharacteristicExponent p.1 t u v (eta p)))).symm
    _ = ∏ p : S,
        ∫ eta,
          Complex.exp
            (harperCharacteristicExponent p.1.1 t u v (eta p.1))
          ∂harperTiltedCubeLaw y t := by
      simpa only [g, coord, Function.comp_apply] using hprod
    _ = ∏ p : S,
        harperTiltedLinearPrimeCharacteristic p.1.1 t u v := by
      apply Finset.prod_congr rfl
      intro p hp
      exact integral_harperTiltedCube_eval_complex y t p.1
        (fun b ↦ Complex.exp
          (harperCharacteristicExponent p.1.1 t u v b))
    _ = ∏ p ∈ S,
        harperTiltedLinearPrimeCharacteristic p.1 t u v :=
      Finset.prod_coe_sort S
        (fun p ↦ harperTiltedLinearPrimeCharacteristic p.1 t u v)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperWeightedAssembly.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem520

















noncomputable def harperTwoThird : ℝ := (2 : ℝ) / 3

def harperShellScale (n : ℕ) : ℝ := (n + 1 : ℕ)

noncomputable def harperKernelShellCoefficient (n : ℕ) : ℝ :=
  4 / harperShellScale n ^ 2

noncomputable def harperLocalMomentLoss (n : ℕ) : ℝ :=
  harperShellScale n ^ ((1 : ℝ) / 6)

noncomputable def harperGlobalMomentSeriesTerm (n : ℕ) : ℝ :=
  harperShellScale n ^ (-(7 : ℝ) / 6)

lemma harperShellScale_pos (n : ℕ) : 0 < harperShellScale n := by
  change 0 < ((n + 1 : ℕ) : ℝ)
  exact_mod_cast Nat.zero_lt_succ n

lemma harperKernelShellCoefficient_nonneg (n : ℕ) :
    0 ≤ harperKernelShellCoefficient n := by
  exact div_nonneg (by norm_num) (sq_nonneg _)

lemma harper_kernel_le_shell {n : ℕ} {t : ℝ}
    (ht : (n : ℝ) ≤ |t|) :
    1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) ≤ harperKernelShellCoefficient n := by
  have hden : 0 < (1 / 2 : ℝ) ^ 2 + t ^ 2 := by positivity
  have hscale : 0 < harperShellScale n ^ 2 := by
    exact sq_pos_of_pos (harperShellScale_pos n)
  rw [harperKernelShellCoefficient, div_le_div_iff₀ hden hscale]
  have hsq : (n : ℝ) ^ 2 ≤ |t| ^ 2 := (sq_le_sq₀ (Nat.cast_nonneg n) (abs_nonneg t)).2 ht
  rw [sq_abs] at hsq
  by_cases hn : n = 0
  · subst n
    norm_num [harperShellScale]
    nlinarith [sq_nonneg t]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    dsimp [harperShellScale]
    norm_num at hsq ⊢
    nlinarith [sq_nonneg ((n : ℝ) - 1)]

lemma harper_scaled_moment_factor (n : ℕ) :
    harperKernelShellCoefficient n ^ harperTwoThird *
        harperLocalMomentLoss n =
      4 ^ harperTwoThird * harperGlobalMomentSeriesTerm n := by
  have hs : 0 < harperShellScale n := harperShellScale_pos n
  rw [harperKernelShellCoefficient, harperTwoThird, harperLocalMomentLoss,
    harperGlobalMomentSeriesTerm]
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _) ((2 : ℝ) / 3)]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hs.le]
  rw [div_eq_mul_inv, ← Real.rpow_neg hs.le, mul_assoc]
  rw [← Real.rpow_add hs]
  congr 1
  ring_nf

lemma summable_harperGlobalMomentSeriesTerm :
    Summable harperGlobalMomentSeriesTerm := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(7 : ℝ) / 6)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦
    (n : ℝ) ^ (-(7 : ℝ) / 6)) 1).2 hbase
  change Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(7 : ℝ) / 6))
  simpa only [Nat.cast_add, Nat.cast_one] using hshift


lemma finset_sum_rpow_twoThird_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ harperTwoThird ≤
      ∑ i ∈ s, a i ^ harperTwoThird := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [harperTwoThird]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      apply (Real.rpow_add_le_add_rpow (ha i (by simp))
        (Finset.sum_nonneg fun j hj ↦ ha j (by simp [hj]))
        (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird])).trans
      exact add_le_add_right (ih fun j hj ↦ ha j (by simp [hj])) _


noncomputable def truncatedHarperWeightedAssembly
    {α ι : Type*} (s : Finset ι) (shell : ι → ℕ)
    (localEnergy : ι → α → ℝ) (omega : α) : ℝ :=
  ∑ i ∈ s, harperKernelShellCoefficient (shell i) * localEnergy i omega




theorem integral_truncatedHarperWeightedAssembly_twoThird_le
    {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    {A : ℝ} (s : Finset ι) (shell : ι → ℕ)
    (localEnergy : ι → α → ℝ)
    (hlocal : ∀ i ∈ s, ∀ omega, 0 ≤ localEnergy i omega)
    (hintegrable : ∀ i ∈ s,
      Integrable (fun omega ↦ localEnergy i omega ^ harperTwoThird) ν)
    (hmoment : ∀ i ∈ s,
      (∫ omega, localEnergy i omega ^ harperTwoThird ∂ν) ≤
        A * harperLocalMomentLoss (shell i)) :
    (∫ omega,
        truncatedHarperWeightedAssembly s shell localEnergy omega ^
          harperTwoThird ∂ν) ≤
      A * 4 ^ harperTwoThird *
        ∑ i ∈ s, harperGlobalMomentSeriesTerm (shell i) := by
  classical
  let term : ι → α → ℝ := fun i omega ↦
    (harperKernelShellCoefficient (shell i) * localEnergy i omega) ^
      harperTwoThird
  have hterm_eq (i : ι) (hi : i ∈ s) (omega : α) :
      term i omega =
        harperKernelShellCoefficient (shell i) ^ harperTwoThird *
          localEnergy i omega ^ harperTwoThird := by
    exact Real.mul_rpow (harperKernelShellCoefficient_nonneg _)
      (hlocal i hi omega)
  have hterm_integrable (i : ι) (hi : i ∈ s) :
      Integrable (term i) ν := by
    have h := (hintegrable i hi).const_mul
      (harperKernelShellCoefficient (shell i) ^ harperTwoThird)
    apply h.congr
    exact ae_of_all ν fun omega ↦ (hterm_eq i hi omega).symm
  have hsum_integrable :
      Integrable (fun omega ↦ ∑ i ∈ s, term i omega) ν :=
    integrable_finsetSum s hterm_integrable
  calc
    (∫ omega,
        truncatedHarperWeightedAssembly s shell localEnergy omega ^
          harperTwoThird ∂ν) ≤
        ∫ omega, ∑ i ∈ s, term i omega ∂ν := by
      apply integral_mono_of_nonneg
      · exact ae_of_all ν fun omega ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg
            (harperKernelShellCoefficient_nonneg _) (hlocal i hi omega)) _
      · exact hsum_integrable
      · exact ae_of_all ν fun omega ↦
          finset_sum_rpow_twoThird_le s
            (fun i ↦ harperKernelShellCoefficient (shell i) * localEnergy i omega)
            (fun i hi ↦ mul_nonneg (harperKernelShellCoefficient_nonneg _)
              (hlocal i hi omega))
    _ = ∑ i ∈ s, ∫ omega, term i omega ∂ν :=
      integral_finsetSum s hterm_integrable
    _ ≤ ∑ i ∈ s,
        A * 4 ^ harperTwoThird * harperGlobalMomentSeriesTerm (shell i) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        (∫ omega, term i omega ∂ν) =
            harperKernelShellCoefficient (shell i) ^ harperTwoThird *
              ∫ omega, localEnergy i omega ^ harperTwoThird ∂ν := by
          simp_rw [hterm_eq i hi]
          exact integral_const_mul _ _
        _ ≤ harperKernelShellCoefficient (shell i) ^ harperTwoThird *
              (A * harperLocalMomentLoss (shell i)) :=
          mul_le_mul_of_nonneg_left (hmoment i hi)
            (Real.rpow_nonneg (harperKernelShellCoefficient_nonneg _) _)
        _ = A *
              (harperKernelShellCoefficient (shell i) ^ harperTwoThird *
                harperLocalMomentLoss (shell i)) := by ring
        _ = A * 4 ^ harperTwoThird *
              harperGlobalMomentSeriesTerm (shell i) := by
          rw [harper_scaled_moment_factor]
          ring
    _ = A * 4 ^ harperTwoThird *
        ∑ i ∈ s, harperGlobalMomentSeriesTerm (shell i) := by
      rw [Finset.mul_sum]




theorem setIntegral_div_cauchyKernel_le_shell
    {n : ℕ} {s : Set ℝ} {g : ℝ → ℝ}
    (hs : MeasurableSet s) (hg : IntegrableOn g s)
    (hg_nonneg : ∀ t ∈ s, 0 ≤ g t)
    (hshell : ∀ t ∈ s, (n : ℝ) ≤ |t|) :
    (∫ t in s, g t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ≤
      harperKernelShellCoefficient n * ∫ t in s, g t := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
  · filter_upwards [ae_restrict_mem hs] with t ht
    exact div_nonneg (hg_nonneg t ht) (by positivity)
  · exact hg.const_mul (harperKernelShellCoefficient n)
  · filter_upwards [ae_restrict_mem hs] with t ht
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa [one_div] using harper_kernel_le_shell (hshell t ht))
      (hg_nonneg t ht)



theorem setIntegral_Ico_div_cauchyKernel_le_shell
    {n : ℕ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ico (n : ℝ) (n + 1 : ℕ)))
    (hg_nonneg : ∀ t ∈ Ico (n : ℝ) (n + 1 : ℕ), 0 ≤ g t) :
    (∫ t in Ico (n : ℝ) (n + 1 : ℕ),
        g t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ≤
      harperKernelShellCoefficient n *
        ∫ t in Ico (n : ℝ) (n + 1 : ℕ), g t := by
  apply setIntegral_div_cauchyKernel_le_shell measurableSet_Ico hg hg_nonneg
  intro t ht
  exact ht.1.trans (le_abs_self t)


theorem setIntegral_Ioc_neg_div_cauchyKernel_le_shell
    {n : ℕ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ))))
    (hg_nonneg : ∀ t ∈ Ioc (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)), 0 ≤ g t) :
    (∫ t in Ioc (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)),
        g t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ≤
      harperKernelShellCoefficient n *
        ∫ t in Ioc (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)), g t := by
  apply setIntegral_div_cauchyKernel_le_shell measurableSet_Ioc hg hg_nonneg
  intro t ht
  have hneg : (n : ℝ) ≤ -t := by linarith [ht.2]
  exact hneg.trans (neg_le_abs t)



noncomputable def truncatedHarperTwoSidedAssembly
    {α : Type*} (M : ℕ) (localEnergy : Bool → ℕ → α → ℝ)
    (omega : α) : ℝ :=
  truncatedHarperWeightedAssembly
    ((Finset.range M).product Finset.univ) Prod.fst
    (fun i omega ↦ localEnergy i.2 i.1 omega) omega



theorem integral_truncatedHarperTwoSidedAssembly_twoThird_le
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A : ℝ} (M : ℕ) (localEnergy : Bool → ℕ → α → ℝ)
    (hlocal : ∀ d n, n < M → ∀ omega, 0 ≤ localEnergy d n omega)
    (hintegrable : ∀ d n, n < M →
      Integrable (fun omega ↦ localEnergy d n omega ^ harperTwoThird) ν)
    (hmoment : ∀ d n, n < M →
      (∫ omega, localEnergy d n omega ^ harperTwoThird ∂ν) ≤
        A * harperLocalMomentLoss n) :
    (∫ omega,
        truncatedHarperTwoSidedAssembly M localEnergy omega ^
          harperTwoThird ∂ν) ≤
      2 * A * 4 ^ harperTwoThird *
        ∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n := by
  have h := integral_truncatedHarperWeightedAssembly_twoThird_le
    ((Finset.range M).product Finset.univ) Prod.fst
    (fun i omega ↦ localEnergy i.2 i.1 omega)
    (fun i hi omega ↦ hlocal i.2 i.1 (Finset.mem_range.mp
      (Finset.mem_product.mp hi).1) omega)
    (fun i hi ↦ hintegrable i.2 i.1 (Finset.mem_range.mp
      (Finset.mem_product.mp hi).1))
    (fun i hi ↦ hmoment i.2 i.1 (Finset.mem_range.mp
      (Finset.mem_product.mp hi).1))
  change (∫ omega,
        truncatedHarperTwoSidedAssembly M localEnergy omega ^
          harperTwoThird ∂ν) ≤ _ at h
  calc
    (∫ omega,
        truncatedHarperTwoSidedAssembly M localEnergy omega ^
          harperTwoThird ∂ν) ≤
        A * 4 ^ harperTwoThird *
          ∑ i ∈ (Finset.range M).product Finset.univ,
            harperGlobalMomentSeriesTerm i.1 := h
    _ = 2 * A * 4 ^ harperTwoThird *
        ∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n := by
      have hp := Finset.sum_product (Finset.range M) (Finset.univ : Finset Bool)
        (fun i : ℕ × Bool ↦ harperGlobalMomentSeriesTerm i.1)
      rw [Finset.product_eq_sprod, hp]
      simp only [Fintype.univ_bool, Finset.sum_const, Finset.mem_singleton,
        Bool.true_eq_false, not_false_eq_true, Finset.card_insert_of_notMem,
        Finset.card_singleton, Nat.reduceAdd, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← Finset.mul_sum]
      ring





theorem integrable_truncatedHarperWeightedAssembly_twoThird
    {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) (shell : ι → ℕ) (localEnergy : ι → α → ℝ)
    (hlocal : ∀ i ∈ s, ∀ omega, 0 ≤ localEnergy i omega)
    (hmeasurable : ∀ i ∈ s, AEStronglyMeasurable (localEnergy i) ν)
    (hintegrable : ∀ i ∈ s,
      Integrable (fun omega ↦ localEnergy i omega ^ harperTwoThird) ν) :
    Integrable (fun omega ↦
      truncatedHarperWeightedAssembly s shell localEnergy omega ^
        harperTwoThird) ν := by
  classical
  let term : ι → α → ℝ := fun i omega ↦
    (harperKernelShellCoefficient (shell i) * localEnergy i omega) ^
      harperTwoThird
  have hterm_eq (i : ι) (hi : i ∈ s) (omega : α) :
      term i omega =
        harperKernelShellCoefficient (shell i) ^ harperTwoThird *
          localEnergy i omega ^ harperTwoThird := by
    exact Real.mul_rpow (harperKernelShellCoefficient_nonneg _)
      (hlocal i hi omega)
  have hterm_integrable (i : ι) (hi : i ∈ s) :
      Integrable (term i) ν := by
    have h := (hintegrable i hi).const_mul
      (harperKernelShellCoefficient (shell i) ^ harperTwoThird)
    apply h.congr
    exact ae_of_all ν fun omega ↦ (hterm_eq i hi omega).symm
  have hsum_integrable :
      Integrable (fun omega ↦ ∑ i ∈ s, term i omega) ν :=
    integrable_finsetSum s hterm_integrable
  have hassembly_measurable : AEStronglyMeasurable
      (fun omega ↦ truncatedHarperWeightedAssembly s shell localEnergy omega) ν := by
    unfold truncatedHarperWeightedAssembly
    have hm := Finset.aestronglyMeasurable_sum s fun i hi ↦
      (hmeasurable i hi).const_mul
        (harperKernelShellCoefficient (shell i))
    apply hm.congr
    exact ae_of_all ν fun omega ↦
      Finset.sum_apply omega s (fun i omega ↦
        harperKernelShellCoefficient (shell i) * localEnergy i omega)
  have hpow_measurable : AEStronglyMeasurable
      (fun omega ↦ truncatedHarperWeightedAssembly s shell localEnergy omega ^
        harperTwoThird) ν :=
    (Real.continuous_rpow_const (by norm_num [harperTwoThird])).comp_aestronglyMeasurable
      hassembly_measurable
  apply hsum_integrable.mono' hpow_measurable
  exact ae_of_all ν fun omega ↦ by
    change |(∑ i ∈ s, harperKernelShellCoefficient (shell i) *
      localEnergy i omega) ^ harperTwoThird| ≤
        ∑ i ∈ s, (harperKernelShellCoefficient (shell i) *
          localEnergy i omega) ^ harperTwoThird
    rw [abs_of_nonneg (Real.rpow_nonneg
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg
        (harperKernelShellCoefficient_nonneg _) (hlocal i hi omega)) _)]
    exact finset_sum_rpow_twoThird_le s
      (fun i ↦ harperKernelShellCoefficient (shell i) * localEnergy i omega)
      (fun i hi ↦ mul_nonneg (harperKernelShellCoefficient_nonneg _)
        (hlocal i hi omega))




theorem integrable_truncatedHarperTwoSidedAssembly_twoThird
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (M : ℕ) (localEnergy : Bool → ℕ → α → ℝ)
    (hlocal : ∀ d n, n < M → ∀ omega, 0 ≤ localEnergy d n omega)
    (hmeasurable : ∀ d n, n < M →
      AEStronglyMeasurable (localEnergy d n) ν)
    (hintegrable : ∀ d n, n < M →
      Integrable (fun omega ↦ localEnergy d n omega ^ harperTwoThird) ν) :
    Integrable (fun omega ↦
      truncatedHarperTwoSidedAssembly M localEnergy omega ^
        harperTwoThird) ν := by
  apply integrable_truncatedHarperWeightedAssembly_twoThird
    ((Finset.range M).product Finset.univ) Prod.fst
    (fun i omega ↦ localEnergy i.2 i.1 omega)
  · intro i hi omega
    exact hlocal i.2 i.1 (Finset.mem_range.mp (Finset.mem_product.mp hi).1) omega
  · intro i hi
    exact hmeasurable i.2 i.1 (Finset.mem_range.mp (Finset.mem_product.mp hi).1)
  · intro i hi
    exact hintegrable i.2 i.1 (Finset.mem_range.mp (Finset.mem_product.mp hi).1)





theorem integral_twoThird_le_twoSidedAssembly_add_remainder
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A R : ℝ} (M : ℕ) (W : α → ℝ)
    (localEnergy : Bool → ℕ → α → ℝ) (remainder : α → ℝ)
    (hW_nonneg : ∀ omega, 0 ≤ W omega)
    (hW_integrable : Integrable (fun omega ↦ W omega ^ harperTwoThird) ν)
    (hlocal : ∀ d n, n < M → ∀ omega, 0 ≤ localEnergy d n omega)
    (hmeasurable : ∀ d n, n < M →
      AEStronglyMeasurable (localEnergy d n) ν)
    (hintegrable : ∀ d n, n < M →
      Integrable (fun omega ↦ localEnergy d n omega ^ harperTwoThird) ν)
    (hmoment : ∀ d n, n < M →
      (∫ omega, localEnergy d n omega ^ harperTwoThird ∂ν) ≤
        A * harperLocalMomentLoss n)
    (hremainder_nonneg : ∀ omega, 0 ≤ remainder omega)
    (hremainder_integrable :
      Integrable (fun omega ↦ remainder omega ^ harperTwoThird) ν)
    (hremainder_moment :
      (∫ omega, remainder omega ^ harperTwoThird ∂ν) ≤ R)
    (hdecomp : ∀ omega,
      W omega ≤ truncatedHarperTwoSidedAssembly M localEnergy omega +
        remainder omega) :
    (∫ omega, W omega ^ harperTwoThird ∂ν) ≤
      2 * A * 4 ^ harperTwoThird *
          ∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n + R := by
  have hassembly_integrable :=
    integrable_truncatedHarperTwoSidedAssembly_twoThird
      M localEnergy hlocal hmeasurable hintegrable
  have hsum_integrable := hassembly_integrable.add hremainder_integrable
  calc
    (∫ omega, W omega ^ harperTwoThird ∂ν) ≤
        ∫ omega,
          truncatedHarperTwoSidedAssembly M localEnergy omega ^
              harperTwoThird +
            remainder omega ^ harperTwoThird ∂ν := by
      apply integral_mono hW_integrable hsum_integrable
      intro omega
      exact (Real.rpow_le_rpow (z := harperTwoThird)
        (hW_nonneg omega) (hdecomp omega)
          (by norm_num [harperTwoThird])).trans
        (Real.rpow_add_le_add_rpow (p := harperTwoThird)
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg
            (harperKernelShellCoefficient_nonneg _)
            (hlocal i.2 i.1 (Finset.mem_range.mp
              (Finset.mem_product.mp hi).1) omega))
          (hremainder_nonneg omega)
          (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird]))
    _ = (∫ omega,
          truncatedHarperTwoSidedAssembly M localEnergy omega ^
            harperTwoThird ∂ν) +
        ∫ omega, remainder omega ^ harperTwoThird ∂ν := by
      exact integral_add hassembly_integrable hremainder_integrable
    _ ≤ 2 * A * 4 ^ harperTwoThird *
          ∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n + R :=
      (add_le_add)
        (integral_truncatedHarperTwoSidedAssembly_twoThird_le
          M localEnergy hlocal hintegrable hmoment)
        hremainder_moment


theorem integrable_harperInitialNormalizedEnergy (y : ℕ) :
    Integrable (harperInitialNormalizedEnergy y) μ := by
  unfold harperInitialNormalizedEnergy
  simpa only [mul_div_assoc] using
    ((integrable_smoothEnergy y).div_const (Real.log (y : ℝ))).const_mul
      (2 * Real.pi)


theorem integrable_harperInitialNormalizedEnergy_twoThird
    {y : ℕ} (hy : 1 < y) :
    Integrable (fun omega ↦
      harperInitialNormalizedEnergy y omega ^ harperTwoThird) μ := by
  apply integrable_rpow_of_integrable_nonneg
    (integrable_harperInitialNormalizedEnergy y)
  · intro omega
    rw [← caichNormalizedEnergy_initial_eq_harper 1 1 y hy omega]
    exact caichNormalizedEnergy_nonneg hy omega
  · norm_num [harperTwoThird]
  · norm_num [harperTwoThird]



theorem integral_harperInitialNormalizedEnergy_twoThird_le_of_localIntervals
    {A R : ℝ} {y M : ℕ} (hy : 1 < y)
    (localEnergy : Bool → ℕ → Omega → ℝ) (remainder : Omega → ℝ)
    (hlocal : ∀ d n, n < M → ∀ omega, 0 ≤ localEnergy d n omega)
    (hmeasurable : ∀ d n, n < M →
      AEStronglyMeasurable (localEnergy d n) μ)
    (hintegrable : ∀ d n, n < M →
      Integrable (fun omega ↦ localEnergy d n omega ^ harperTwoThird) μ)
    (hmoment : ∀ d n, n < M →
      (∫ omega, localEnergy d n omega ^ harperTwoThird ∂μ) ≤
        A * harperLocalMomentLoss n)
    (hremainder_nonneg : ∀ omega, 0 ≤ remainder omega)
    (hremainder_integrable :
      Integrable (fun omega ↦ remainder omega ^ harperTwoThird) μ)
    (hremainder_moment :
      (∫ omega, remainder omega ^ harperTwoThird ∂μ) ≤ R)
    (hdecomp : ∀ omega,
      harperInitialNormalizedEnergy y omega ≤
        truncatedHarperTwoSidedAssembly M localEnergy omega +
          remainder omega) :
    (∫ omega,
        harperInitialNormalizedEnergy y omega ^ harperTwoThird ∂μ) ≤
      2 * A * 4 ^ harperTwoThird *
          ∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n + R := by
  apply integral_twoThird_le_twoSidedAssembly_add_remainder
    M (harperInitialNormalizedEnergy y) localEnergy remainder
  · intro omega
    rw [← caichNormalizedEnergy_initial_eq_harper 1 1 y hy omega]
    exact caichNormalizedEnergy_nonneg hy omega
  · exact integrable_harperInitialNormalizedEnergy_twoThird hy
  · exact hlocal
  · exact hmeasurable
  · exact hintegrable
  · exact hmoment
  · exact hremainder_nonneg
  · exact hremainder_integrable
  · exact hremainder_moment
  · exact hdecomp

end Erdos.Problem520

end

-- Adapted from Erdos/Problem1144/HarperCandidateCylinderScreen.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Erdos.Problem1144


theorem candidateCylinder_freshSignFlip_preimage
    (s t : Finset ℕ) (η : s → Bool) (hst : Disjoint s t) :
    freshSignFlip t ⁻¹' candidateCylinder s η = candidateCylinder s η := by
  have hrestrict (ω : Omega) : s.restrict (freshSignFlip t ω) = s.restrict ω := by
    funext p
    have hp : (p : ℕ) ∉ t := fun ht => Finset.disjoint_left.mp hst p.property ht
    simp only [Finset.restrict_def, freshSignFlip, if_neg hp]
  ext ω
  change s.restrict (freshSignFlip t ω) ∈ ({η} : Set (s → Bool)) ↔
    s.restrict ω ∈ ({η} : Set (s → Bool))
  rw [hrestrict]


theorem candidateCylinderLaw_freshSignFlip
    (s t : Finset ℕ) (η : s → Bool) (hst : Disjoint s t) :
    MeasurePreserving (freshSignFlip t) (candidateCylinderLaw s η)
      (candidateCylinderLaw s η) := by
  have h := candidate_measurePreserving_restrict_of_invariant
    (measurePreserving_freshSignFlip t) (measurableSet_candidateCylinder s η)
    (candidateCylinder_freshSignFlip_preimage s t η hst)
  refine ⟨measurable_freshSignFlip t, ?_⟩
  unfold candidateCylinderLaw ProbabilityTheory.cond
  rw [Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]



theorem candidateCylinderLaw_gridFreshFlip
    {ι : Type*} [Fintype ι] (s : Finset ℕ) (η : s → Bool)
    (X : ℕ) (N : ι → ℕ) (hs : ∀ p ∈ s, p ≤ X) :
    MeasurePreserving (freshSignFlip (candidateGridFreshPrimes X N))
      (candidateCylinderLaw s η) (candidateCylinderLaw s η) := by
  apply candidateCylinderLaw_freshSignFlip
  apply Finset.disjoint_left.mpr
  intro p hp ht
  exact (not_lt_of_ge (hs p hp)) (candidateGridFreshPrimes_above X N p ht)




theorem candidate_envelope_gap_of_approximate_screens
    {q ρ : ℝ} (hρ : ρ < 1)
    (h : ∀ ε : ℝ, 0 < ε →
      q ≤ 1 - (1 - ε) / 2 + (2 * (1 - q) + ε) / (1 - ρ)) :
    q ≤ 1 - (1 - ρ) / (2 * (3 - ρ)) := by
  have hd : 0 < 1 - ρ := by linarith
  have he : 0 < 3 - ρ := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs := h (2 * ε) (by positivity)
  have hs' : (q - 1 + (1 - 2 * ε) / 2) * (1 - ρ) ≤
      2 * (1 - q) + 2 * ε := by
    apply (le_div_iff₀ hd).mp
    linarith
  have ht : (1 - (1 - ρ) / (2 * (3 - ρ)) + ε) * (3 - ρ) =
      (5 - ρ) / 2 + ε * (3 - ρ) := by
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ he).mp
  rw [ht]
  nlinarith






def CandidateFiniteCylinderScreenStatement (ρ : ℝ) : Prop :=
  ∀ (M : ℕ) (s : Finset ℕ) (η : s → Bool) (ε : ℝ), 0 < ε →
    ∃ (X m : ℕ) (N : Fin m → ℕ) (b : ℝ),
      0 < m ∧ (∀ p ∈ s, p ≤ X) ∧
      (∀ i, 0 < N i ∧ N i < X ^ 2) ∧
      (∑ i, (candidateCylinderLaw s η).real
          {ω | smoothProcess ω X (N i) < -b}) ≤
        (2 * (1 - (candidateCylinderLaw s η).real (candidateUpperEnvelope M)) + ε) * m ∧
      1 - ε ≤ (candidateCylinderLaw s η).real
        {ω | ∃ i ∈ candidateRetainedIndices
            (fun ω i => smoothProcess ω X (N i)) b ρ ω,
          (M : ℝ) + b < |largePrimeProcess ω X (N i)|}



end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslation.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Erdos.Problem1144











theorem candidate_integral_S_mul_S (M N : ℕ) :
    (∫ ω, S ω M * S ω N ∂mu) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, squareIndicator (m * n) := by
  unfold S
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      exact integral_f_mul_f_eq_squareIndicator
        (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1
    · intro n _
      exact integrable_f_mul_f m n
  · intro m _
    exact integrable_finsetSum _ fun n _ ↦ integrable_f_mul_f m n


theorem candidate_integral_S_sq_le_cross {M N : ℕ} (hMN : M ≤ N) :
    (∫ ω, S ω M ^ 2 ∂mu) ≤ ∫ ω, S ω N * S ω M ∂mu := by
  simp_rw [pow_two]
  rw [candidate_integral_S_mul_S, candidate_integral_S_mul_S]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN)
  intro n _ _
  exact Finset.sum_nonneg fun m _ ↦ squareIndicator_nonneg _



theorem candidate_logProcess_eq_S_div_exp (ω : Omega) (t : ℝ) :
    harperCandidateLogProcess ω t = S ω ⌊Real.exp t⌋₊ / Real.exp (t / 2) := by
  by_cases ht : 0 ≤ t
  · simp [harperCandidateLogProcess, ht]
  · have hfloor : ⌊Real.exp t⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (lt_of_not_ge ht))
    simp [harperCandidateLogProcess, ht, hfloor, S]

noncomputable def candidateLogSecondMoment (t : ℝ) : ℝ :=
  ∫ ω, harperCandidateLogProcess ω t ^ 2 ∂mu

noncomputable def candidateLogTranslationSecondMoment (h t : ℝ) : ℝ :=
  ∫ ω, (harperCandidateLogProcess ω (t + h) - harperCandidateLogProcess ω t) ^ 2 ∂mu

theorem candidateLogSecondMoment_nonneg (t : ℝ) : 0 ≤ candidateLogSecondMoment t :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem candidateLogSecondMoment_eq_zero_of_neg {t : ℝ} (ht : t < 0) :
    candidateLogSecondMoment t = 0 := by
  simp [candidateLogSecondMoment, harperCandidateLogProcess, not_le.mpr ht]

theorem candidateLogSecondMoment_le_of_le {t L : ℝ} (hL : 0 ≤ L) (htL : t ≤ L) :
    candidateLogSecondMoment t ≤ 1 + L := by
  by_cases ht : 0 ≤ t
  · exact (candidate_integral_logProcess_sq_le ht).trans (by linarith)
  · rw [candidateLogSecondMoment_eq_zero_of_neg (lt_of_not_ge ht)]
    linarith


theorem candidate_integrable_logProcess_translation_sq (h t : ℝ) :
    Integrable (fun ω ↦ (harperCandidateLogProcess ω (t + h) -
      harperCandidateLogProcess ω t) ^ 2) mu := by
  have hu := (memLp_two_iff_integrable_sq
    (candidate_integrable_logProcess (t + h)).aestronglyMeasurable).mpr
      (candidate_integrable_logProcess_sq (t + h))
  have hv := (memLp_two_iff_integrable_sq
    (candidate_integrable_logProcess t).aestronglyMeasurable).mpr
      (candidate_integrable_logProcess_sq t)
  exact (hu.sub hv).integrable_sq








end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianFresh.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144



theorem candidate_selected_fresh_max_rademacher_comparison
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (omega : Omega) (u : Fin m → ℝ)
      (q : Fin n → ℕ) (hq : Function.Injective q) (J : Finset (Fin m))
      (T β : ℝ), Real.log 2 ≤ T →
      (∀ p, ⌊Real.exp T⌋₊ < q p) → (∀ i, u i ≤ β * T) →
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
          {v | ∃ i ∈ J, K + δ ≤ |∑ p,
            (S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)) * v p|} ≤
        (Measure.pi (fun _ : Fin n => candidateRademacherLaw)).real
          {v | ∃ i ∈ J, K < |∑ p,
            (S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)) * v p|} +
        C * (m : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T) := by
  classical
  obtain ⟨C, hC, hcomp⟩ := candidate_selected_linear_max_rademacher_comparison hK hδ
  refine ⟨4 * C, by positivity, ?_⟩
  intro n m omega u q hq J T β hT hqT hu
  let P := Finset.univ.image q
  have hP : P ⊆ Finset.Icc (⌊Real.exp T⌋₊ + 1) (Finset.univ.sup q) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_Icc.mpr ⟨hqT j, Finset.le_sup (f := q) (Finset.mem_univ j)⟩
  let a : Fin n → Fin m → ℝ := fun p i =>
    S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)
  have hbudget : (∑ p, (∑ i ∈ J, |a p i|) ^ 3) ≤
      4 * (m : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T) := by
    calc
      _ ≤ ∑ p, (∑ i, |a p i|) ^ 3 := by
        apply Finset.sum_le_sum
        intro p _
        apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          (fun _ _ _ => abs_nonneg _)
      _ = ∑ p ∈ P, (∑ i, |S omega (⌊Real.exp (u i)⌋₊ / p) /
          Real.exp (u i / 2)|) ^ 3 := by
        symm
        apply Finset.sum_image
        exact fun _ _ _ _ h => hq h
      _ ≤ _ := by
        simpa only [Fintype.card_fin] using
          candidate_log_fresh_cubic_coefficient_budget_exp omega u hT P hP hu
  have h := hcomp n m J a
  have he : C * ∑ p, (∑ i ∈ J, |a p i|) ^ 3 ≤
      (4 * C) * (m : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T) := by
    calc
      _ ≤ C * (4 * (m : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T)) :=
        mul_le_mul_of_nonneg_left hbudget hC.le
      _ = _ := by ring
  exact h.trans (add_le_add_right he _)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperAbundance.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144


noncomputable def thresholdExceedanceCountReal
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (j : ℕ) (omega : Omega) : ℝ :=
  ((largePrimeExceedanceSet testSet cut M buffer omega j).card : ℝ)






theorem measure_lt_half_mean_le_centered_second
    (R : Omega → ℝ) (m V : ℝ)
    (hm : 0 < m)
    (hsecond_int :
      Integrable (fun omega => (R omega - ∫ omega, R omega ∂mu) ^ 2) mu)
    (hmean : m ≤ ∫ omega, R omega ∂mu)
    (hsecond :
      (∫ omega, (R omega - ∫ omega, R omega ∂mu) ^ 2 ∂mu) ≤ V) :
    mu {omega | R omega < m / 2} ≤ ENNReal.ofReal (4 * V / m ^ 2) := by
  let E : Set Omega := {omega | R omega < m / 2}
  let T : Set Omega :=
    {omega | (m / 2) ^ 2 ≤ (R omega - ∫ omega, R omega ∂mu) ^ 2}
  have hhalf_pos : 0 < m / 2 := by linarith
  have hsubset : E ⊆ T := by
    intro omega hR
    change R omega < m / 2 at hR
    have hmean_minus : m / 2 ≤ (∫ omega, R omega ∂mu) - R omega := by
      linarith
    have hleabs : m / 2 ≤ |R omega - ∫ omega, R omega ∂mu| := by
      calc
        m / 2 ≤ (∫ omega, R omega ∂mu) - R omega := hmean_minus
        _ ≤ |(∫ omega, R omega ∂mu) - R omega| := le_abs_self _
        _ = |R omega - ∫ omega, R omega ∂mu| := by rw [abs_sub_comm]
    have hpowabs :
        (m / 2) ^ 2 ≤ |R omega - ∫ omega, R omega ∂mu| ^ 2 :=
      pow_le_pow_left₀ hhalf_pos.le hleabs 2
    rw [← abs_pow] at hpowabs
    simpa [T,
      abs_of_nonneg
        (by positivity :
          0 ≤ (R omega - ∫ omega, R omega ∂mu) ^ 2)] using hpowabs
  have hnonneg :
      0 ≤ᵐ[mu] fun omega => (R omega - ∫ omega, R omega ∂mu) ^ 2 :=
    ae_of_all _ fun omega => by positivity
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (μ := mu)
      (f := fun omega => (R omega - ∫ omega, R omega ∂mu) ^ 2)
      hnonneg hsecond_int ((m / 2) ^ 2)
  have hTreal : mu.real T ≤ 4 * V / m ^ 2 := by
    have hmul : (m / 2) ^ 2 * mu.real T ≤ V :=
      le_trans hmarkov hsecond
    have hdiv : mu.real T ≤ V / ((m / 2) ^ 2) := by
      rw [le_div_iff₀ (pow_pos hhalf_pos 2)]
      exact by simpa [mul_comm] using hmul
    have heq : V / ((m / 2) ^ 2) = 4 * V / m ^ 2 := by
      field_simp [hm.ne']
      ring
    simpa [heq] using hdiv
  have hEreal : mu.real E ≤ 4 * V / m ^ 2 :=
    (measureReal_mono hsubset).trans hTreal
  rw [← ofReal_measureReal (μ := mu) (s := E)]
  exact ENNReal.ofReal_le_ofReal hEreal







structure HarperThresholdAbundanceCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (thresholdExceedanceCountReal testSet cut M buffer j omega -
            ∫ omega',
              thresholdExceedanceCountReal testSet cut M buffer j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega, thresholdExceedanceCountReal testSet cut M buffer j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (thresholdExceedanceCountReal testSet cut M buffer j omega -
            ∫ omega',
              thresholdExceedanceCountReal testSet cut M buffer j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu (thresholdSmoothOverlapMany testSet cut M buffer r j) ≤
        failOverlap j



noncomputable def harperThresholdSelectorBlockCertificate_of_abundance
    (h : HarperThresholdAbundanceCertificate) :
    HarperThresholdSelectorBlockCertificate where
  lo := h.lo
  hi := h.hi
  cut := h.cut
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  good := h.good
  r := h.r
  failGood := h.failGood
  failFew := fun j =>
    ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2)
  failOverlap := h.failOverlap
  r_pos := h.r_pos
  testSet_in_block := h.testSet_in_block
  testSet_in_range := h.testSet_in_range
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_few_exceedances := by
    intro j
    let R : Omega → ℝ :=
      thresholdExceedanceCountReal h.testSet h.cut h.M h.buffer j
    let few : Set Omega :=
      thresholdFewExceedances h.testSet h.cut h.M h.buffer h.r j
    have hfew_subset :
        h.good j ∩ few ⊆ {omega | R omega < h.countMean j / 2} := by
      intro omega homega
      rcases homega with ⟨_, hfew⟩
      have hcard_lt :
          ((largePrimeExceedanceSet h.testSet h.cut h.M h.buffer omega j).card : ℝ)
            < (h.r j : ℝ) :=
        Nat.cast_lt.mpr hfew
      have hRdef :
          R omega =
            ((largePrimeExceedanceSet h.testSet h.cut h.M h.buffer omega j).card : ℝ) :=
        rfl
      change R omega < h.countMean j / 2
      rw [hRdef]
      exact lt_of_lt_of_le hcard_lt (h.r_le_half_countMean j)
    calc
      mu (h.good j ∩ few)
          ≤ mu {omega | R omega < h.countMean j / 2} :=
            measure_mono hfew_subset
      _ ≤ ENNReal.ofReal
            (4 * h.countSecond j / h.countMean j ^ 2) := by
            exact measure_lt_half_mean_le_centered_second
              (R := R) (m := h.countMean j) (V := h.countSecond j)
              (h.countMean_pos j)
              (by simpa [R] using h.count_centered_second_integrable j)
              (by simpa [R] using h.count_mean_lower j)
              (by simpa [R] using h.count_centered_second_upper j)
  prob_overlap_many := h.prob_overlap_many



noncomputable def positiveBlockOmega_of_harperThresholdAbundanceCertificate
    (h : HarperThresholdAbundanceCertificate) :
    PositiveBlockOmega :=
  positiveBlockOmega_of_harperThresholdSelectorBlockCertificate
    (harperThresholdSelectorBlockCertificate_of_abundance h)


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPrimeBlockArithmetic.lean.
section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators Interval

noncomputable section

namespace Erdos
namespace Problem520













noncomputable def weightedPrimeReciprocalBlock (A B : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
    Real.log (p : ℝ) / p

theorem freshPrimes_eq_Ioc_filter_prime (A B : ℕ) :
    freshPrimes A B = (Finset.Ioc A B).filter Nat.Prime := by
  ext p
  simp only [mem_freshPrimes, Finset.mem_filter, Finset.mem_Ioc]
  tauto

theorem log_mul_freshReciprocalSum_le_weightedPrimeReciprocalBlock
    {A B : ℕ} (hA : 1 ≤ A) :
    Real.log (A : ℝ) * freshReciprocalSum A B ≤
      weightedPrimeReciprocalBlock A B := by
  rw [freshReciprocalSum, freshPrimes_eq_Ioc_filter_prime]
  unfold weightedPrimeReciprocalBlock
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpIoc := Finset.mem_Ioc.mp hp'.1
  have hApos : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
  have hlog : Real.log (A : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hApos (by exact_mod_cast hpIoc.1.le)
  calc
    Real.log (A : ℝ) * (p : ℝ)⁻¹ ≤
        Real.log (p : ℝ) * (p : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hpPos.le)
    _ = Real.log (p : ℝ) / p := by ring

theorem weightedPrimeReciprocalBlock_le_log_mul_freshReciprocalSum
    {A B : ℕ} :
    weightedPrimeReciprocalBlock A B ≤
      Real.log (B : ℝ) * freshReciprocalSum A B := by
  rw [freshReciprocalSum, freshPrimes_eq_Ioc_filter_prime]
  unfold weightedPrimeReciprocalBlock
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpIoc := Finset.mem_Ioc.mp hp'.1
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
  have hlog : Real.log (p : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log hpPos (by exact_mod_cast hpIoc.2)
  calc
    Real.log (p : ℝ) / p = Real.log (p : ℝ) * (p : ℝ)⁻¹ := by ring
    _ ≤ Real.log (B : ℝ) * (p : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hpPos.le)


theorem weightedPrimeReciprocalBlock_eq_abel
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    weightedPrimeReciprocalBlock A B =
      Real.log ((B : ℝ) / A) +
        (B : ℝ)⁻¹ * thetaError B -
        (A : ℝ)⁻¹ * thetaError A +
        ∫ x in (A : ℝ)..B, thetaError x / x ^ 2 := by
  have h := weightedPrimeOscillation_abel_identity hA hAB 0
  have hsum : weightedPrimeReciprocalBlock A B =
      ∑ n ∈ Finset.Ioc A B, oscKernel 0 n * primeLogCoeff n := by
    unfold weightedPrimeReciprocalBlock
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, oscKernel, primeLogCoeff, div_eq_mul_inv, mul_comm]
    · simp [hp, primeLogCoeff]
  rw [hsum, h]
  have hApos : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hBpos : (0 : ℝ) < B := hApos.trans_le (by exact_mod_cast hAB)
  simp only [oscKernel, oscKernelDeriv, zero_mul, Real.cos_zero,
    Real.sin_zero, zero_add, one_div]
  rw [integral_inv_of_pos hApos hBpos]
  have hfun : (fun x : ℝ => -1 / x ^ 2 * thetaError x) =
      fun x : ℝ => -(thetaError x / x ^ 2) := by
    funext x
    ring
  rw [hfun, intervalIntegral.integral_neg]
  ring



theorem abs_weightedPrimeReciprocalBlock_sub_log_le_of_thetaError
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {delta : ℝ}
    (herror : ∀ x ∈ Set.Icc (A : ℝ) B,
      |thetaError x| ≤ delta * x) :
    |weightedPrimeReciprocalBlock A B - Real.log ((B : ℝ) / A)| ≤
      2 * delta + delta * Real.log ((B : ℝ) / A) := by
  have hApos : (0 : ℝ) < A := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hBpos : (0 : ℝ) < B :=
    hApos.trans_le (by exact_mod_cast hAB)
  have hABreal : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hA_mem : (A : ℝ) ∈ Set.Icc (A : ℝ) B := ⟨le_rfl, hABreal⟩
  have hB_mem : (B : ℝ) ∈ Set.Icc (A : ℝ) B := ⟨hABreal, le_rfl⟩
  have hboundA : |(A : ℝ)⁻¹ * thetaError A| ≤ delta := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hApos)]
    calc
      (A : ℝ)⁻¹ * |thetaError A| ≤ (A : ℝ)⁻¹ * (delta * A) := by
        exact mul_le_mul_of_nonneg_left (herror A hA_mem)
          (inv_nonneg.mpr hApos.le)
      _ = delta := by field_simp
  have hboundB : |(B : ℝ)⁻¹ * thetaError B| ≤ delta := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
    calc
      (B : ℝ)⁻¹ * |thetaError B| ≤ (B : ℝ)⁻¹ * (delta * B) := by
        exact mul_le_mul_of_nonneg_left (herror B hB_mem)
          (inv_nonneg.mpr hBpos.le)
      _ = delta := by field_simp
  have hgInt : IntervalIntegrable
      (fun x : ℝ => delta / x) volume (A : ℝ) B := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx0 : x ≠ 0 := ne_of_gt
      (lt_of_lt_of_le (lt_min hApos hBpos) hx.1)
    exact continuousAt_const.div continuousAt_id hx0
  have hpoint : ∀ x ∈ Set.Ioc (A : ℝ) B,
      |thetaError x / x ^ 2| ≤ delta / x := by
    intro x hx
    have hxpos : 0 < x := hApos.trans hx.1
    have hxIcc : x ∈ Set.Icc (A : ℝ) B := ⟨hx.1.le, hx.2⟩
    rw [abs_div, abs_pow, abs_of_pos hxpos]
    calc
      |thetaError x| / x ^ 2 ≤ (delta * x) / x ^ 2 :=
        div_le_div_of_nonneg_right (herror x hxIcc) (sq_nonneg x)
      _ = delta / x := by field_simp
  have hinterr :
      |∫ x in (A : ℝ)..B, thetaError x / x ^ 2| ≤
        delta * Real.log ((B : ℝ) / A) := by
    have hnorm :
        ‖∫ x in (A : ℝ)..B, thetaError x / x ^ 2‖ ≤
          ∫ x in (A : ℝ)..B, delta / x :=
      intervalIntegral.norm_integral_le_of_norm_le
        (μ := volume) hABreal
        (Filter.Eventually.of_forall fun x => by
          intro hx
          simpa only [Real.norm_eq_abs] using hpoint x hx)
        hgInt
    simp only [div_eq_mul_inv] at hnorm
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos hApos hBpos] at hnorm
    simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc] using hnorm
  rw [weightedPrimeReciprocalBlock_eq_abel hA hAB]
  have htri :
      |(Real.log ((B : ℝ) / A) + (B : ℝ)⁻¹ * thetaError B -
          (A : ℝ)⁻¹ * thetaError A +
          ∫ x in (A : ℝ)..B, thetaError x / x ^ 2) -
          Real.log ((B : ℝ) / A)| ≤
        |(B : ℝ)⁻¹ * thetaError B| + |(A : ℝ)⁻¹ * thetaError A| +
          |∫ x in (A : ℝ)..B, thetaError x / x ^ 2| := by
    calc
      |(Real.log ((B : ℝ) / A) + (B : ℝ)⁻¹ * thetaError B -
          (A : ℝ)⁻¹ * thetaError A +
          ∫ x in (A : ℝ)..B, thetaError x / x ^ 2) -
          Real.log ((B : ℝ) / A)| =
        |(B : ℝ)⁻¹ * thetaError B - (A : ℝ)⁻¹ * thetaError A +
          ∫ x in (A : ℝ)..B, thetaError x / x ^ 2| := by ring_nf
      _ ≤ |(B : ℝ)⁻¹ * thetaError B - (A : ℝ)⁻¹ * thetaError A| +
          |∫ x in (A : ℝ)..B, thetaError x / x ^ 2| := abs_add_le _ _
      _ ≤ (|(B : ℝ)⁻¹ * thetaError B| + |(A : ℝ)⁻¹ * thetaError A|) +
          |∫ x in (A : ℝ)..B, thetaError x / x ^ 2| := by
        gcongr
        exact abs_sub _ _
      _ = _ := by ring
  exact htri.trans (by linarith)

theorem tendsto_mediumThetaSquareDelta_zero
    {c C : ℝ} (hc : 0 < c) :
    Tendsto
      (fun x : ℝ =>
        C * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) +
          4 * Real.log x / Real.sqrt x)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => Real.log x ^ ((1 : ℝ) / 10))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      Real.tendsto_log_atTop
  have hneg : Tendsto
      (fun x : ℝ => -c * Real.log x ^ ((1 : ℝ) / 10))
      atTop atBot := by
    have hpos := Tendsto.const_mul_atTop hc hpow
    have heq : (fun x : ℝ => -c * Real.log x ^ ((1 : ℝ) / 10)) =
        fun x : ℝ => -(c * Real.log x ^ ((1 : ℝ) / 10)) := by
      funext x
      ring
    rw [heq, tendsto_neg_atBot_iff]
    exact hpos
  have hexp : Tendsto
      (fun x : ℝ => C * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp hneg))
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hsqrt : Tendsto (fun x : ℝ => 4 * Real.log x / Real.sqrt x)
      atTop (𝓝 0) := by
    have heq : ∀ᶠ x : ℝ in atTop,
        4 * Real.log x / Real.sqrt x =
          4 * (Real.log x / x ^ ((1 : ℝ) / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
      ring
    have hmul : Tendsto
        (fun x : ℝ => (4 : ℝ) * (Real.log x / x ^ ((1 : ℝ) / 2)))
        atTop (𝓝 ((4 : ℝ) * 0)) := tendsto_const_nhds.mul hlog
    simpa using hmul.congr' (Filter.EventuallyEq.symm heq)
  simpa using hexp.add hsqrt

theorem mediumThetaBlockDelta_square_eq
    (c C : ℝ) (A : ℕ) :
    mediumThetaBlockDelta c C A (A ^ 2) =
      C * Real.exp (-c * Real.log (A : ℝ) ^ ((1 : ℝ) / 10)) +
        4 * Real.log (A : ℝ) / Real.sqrt A := by
  unfold mediumThetaBlockDelta
  push_cast
  rw [Real.log_pow]
  ring

theorem exists_mediumThetaBlockDelta_square_le_quarter
    {c C : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ A : ℕ, N ≤ A →
      mediumThetaBlockDelta c C A (A ^ 2) ≤ 1 / 4 := by
  have htReal := tendsto_mediumThetaSquareDelta_zero (C := C) hc
  have htNat : Tendsto
      (fun A : ℕ =>
        C * Real.exp (-c * Real.log (A : ℝ) ^ ((1 : ℝ) / 10)) +
          4 * Real.log (A : ℝ) / Real.sqrt (A : ℝ))
      atTop (𝓝 0) := htReal.comp tendsto_natCast_atTop_atTop
  have hquarter : ∀ᶠ A : ℕ in atTop,
      C * Real.exp (-c * Real.log (A : ℝ) ^ ((1 : ℝ) / 10)) +
          4 * Real.log (A : ℝ) / Real.sqrt (A : ℝ) < 1 / 4 :=
    (tendsto_order.mp htNat).2 (1 / 4) (by norm_num)
  have hpos : ∀ᶠ A : ℕ in atTop, 0 < A := eventually_gt_atTop 0
  have hfinal : ∀ᶠ A : ℕ in atTop,
      mediumThetaBlockDelta c C A (A ^ 2) ≤ 1 / 4 := by
    filter_upwards [hquarter, hpos] with A hA hApos
    rw [mediumThetaBlockDelta_square_eq c C A]
    exact hA.le
  exact Filter.eventually_atTop.1 hfinal



theorem exists_mediumPNT_square_primeReciprocalBlock_bounds :
    ∃ N : ℕ, ∀ A : ℕ, N ≤ A →
      (1 / 4 : ℝ) ≤ freshReciprocalSum A (A ^ 2) ∧
        freshReciprocalSum A (A ^ 2) ≤ 3 / 2 := by
  obtain ⟨c, hc, C, hC, X₀, hX₀two, htheta⟩ := exists_mediumThetaError
  obtain ⟨Ndelta, hNdelta⟩ :=
    exists_mediumThetaBlockDelta_square_le_quarter (C := C) hc
  obtain ⟨NX, hNX⟩ := exists_nat_ge X₀
  obtain ⟨Nexp, hNexp⟩ := exists_nat_ge (Real.exp 2)
  let N := max 2 (max Ndelta (max NX Nexp))
  refine ⟨N, ?_⟩
  intro A hNA
  have hA2 : 2 ≤ A := (le_max_left 2 _).trans hNA
  have hAdelta : Ndelta ≤ A := by
    exact (le_max_left Ndelta (max NX Nexp)).trans
      ((le_max_right 2 _).trans hNA)
  have hANX : NX ≤ A := by
    exact (le_max_left NX Nexp).trans
      ((le_max_right Ndelta _).trans ((le_max_right 2 _).trans hNA))
  have hANexp : Nexp ≤ A := by
    exact (le_max_right NX Nexp).trans
      ((le_max_right Ndelta _).trans ((le_max_right 2 _).trans hNA))
  have hAposNat : 0 < A := by omega
  have hApos : (0 : ℝ) < A := by exact_mod_cast hAposNat
  have hAone : (1 : ℝ) < A := by exact_mod_cast hA2
  have hlogApos : 0 < Real.log (A : ℝ) := Real.log_pos hAone
  have hAB : A ≤ A ^ 2 := by nlinarith
  have hX₀A : X₀ ≤ (A : ℝ) := hNX.trans (by exact_mod_cast hANX)
  have hexpA : Real.exp 2 ≤ (A : ℝ) := hNexp.trans (by exact_mod_cast hANexp)
  have hlogAgeTwo : 2 ≤ Real.log (A : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hexpA
    simpa using h
  let delta := mediumThetaBlockDelta c C A (A ^ 2)
  have hdeltaQuarter : delta ≤ 1 / 4 := hNdelta A hAdelta
  have herror : ∀ x ∈ Set.Icc (A : ℝ) (A ^ 2 : ℕ),
      |thetaError x| ≤ delta * x := by
    intro x hx
    exact thetaError_le_mediumThetaBlockDelta hc hC.le htheta
      hA2 hAB hX₀A hx
  have habs :=
    abs_weightedPrimeReciprocalBlock_sub_log_le_of_thetaError
      (show 1 ≤ A by omega) hAB herror
  have hratio : (((A ^ 2 : ℕ) : ℝ) / (A : ℝ)) = (A : ℝ) := by
    push_cast
    field_simp
  have hlogRatio : Real.log (((A ^ 2 : ℕ) : ℝ) / (A : ℝ)) =
      Real.log (A : ℝ) := congrArg Real.log hratio
  rw [hlogRatio] at habs
  have herrorHalf :
      2 * delta + delta * Real.log (A : ℝ) ≤ Real.log (A : ℝ) / 2 := by
    have htwo : 2 * delta ≤ 1 / 2 := by linarith
    have hmul : delta * Real.log (A : ℝ) ≤
        (1 / 4 : ℝ) * Real.log (A : ℝ) :=
      mul_le_mul_of_nonneg_right hdeltaQuarter hlogApos.le
    nlinarith
  have hWlower : Real.log (A : ℝ) / 2 ≤
      weightedPrimeReciprocalBlock A (A ^ 2) := by
    have := neg_le_of_abs_le habs
    linarith
  have hWupper : weightedPrimeReciprocalBlock A (A ^ 2) ≤
      (3 / 2 : ℝ) * Real.log (A : ℝ) := by
    have := le_of_abs_le habs
    linarith
  have hlogB : Real.log (((A ^ 2 : ℕ) : ℝ)) =
      2 * Real.log (A : ℝ) := by
    push_cast
    rw [Real.log_pow]
    norm_num
  have hSnonneg : 0 ≤ freshReciprocalSum A (A ^ 2) := by
    unfold freshReciprocalSum
    positivity
  have hweightedUpper :=
    weightedPrimeReciprocalBlock_le_log_mul_freshReciprocalSum
      (A := A) (B := A ^ 2)
  rw [hlogB] at hweightedUpper
  have hweightedLower :=
    log_mul_freshReciprocalSum_le_weightedPrimeReciprocalBlock
      (B := A ^ 2) (show 1 ≤ A by omega)
  constructor
  · have hcancel : (1 / 2 : ℝ) ≤
        2 * freshReciprocalSum A (A ^ 2) := by
      apply (mul_le_mul_iff_of_pos_left hlogApos).mp
      calc
        Real.log (A : ℝ) * (1 / 2 : ℝ) =
            Real.log (A : ℝ) / 2 := by ring
        _ ≤ weightedPrimeReciprocalBlock A (A ^ 2) := hWlower
        _ ≤ 2 * Real.log (A : ℝ) * freshReciprocalSum A (A ^ 2) :=
          hweightedUpper
        _ = Real.log (A : ℝ) *
            (2 * freshReciprocalSum A (A ^ 2)) := by ring
    linarith
  · apply (mul_le_mul_iff_of_pos_left hlogApos).mp
    calc
      Real.log (A : ℝ) * freshReciprocalSum A (A ^ 2) ≤
          weightedPrimeReciprocalBlock A (A ^ 2) := hweightedLower
      _ ≤ (3 / 2 : ℝ) * Real.log (A : ℝ) := hWupper
      _ = Real.log (A : ℝ) * (3 / 2 : ℝ) := by ring

theorem map_harperScheduledPrimeBlock_eq_freshPrimes
    {y j : ℕ}
    (hy : harperBlockEndpoint (j + 1) ≤ y) :
    (harperScheduledPrimeBlock y j).map (Function.Embedding.subtype _) =
      freshPrimes (harperBlockEndpoint j) (harperBlockEndpoint (j + 1)) := by
  ext n
  simp only [Finset.mem_map, mem_freshPrimes]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpInterval := (mem_harperScheduledPrimeBlock p).mp hp
    have hpPrime := Nat.prime_of_mem_primesBelow p.property
    exact ⟨hpPrime, hpInterval⟩
  · rintro ⟨hnPrime, hnlo, hnhi⟩
    let p : HarperPrimeIndex y :=
      ⟨n, Nat.mem_primesBelow.mpr ⟨by omega, hnPrime⟩⟩
    refine ⟨p, ?_, rfl⟩
    exact (mem_harperScheduledPrimeBlock p).mpr ⟨hnlo, hnhi⟩

theorem sum_harperScheduledPrimeBlock_inv_eq_freshReciprocalSum
    {y j : ℕ}
    (hy : harperBlockEndpoint (j + 1) ≤ y) :
    (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) =
      freshReciprocalSum (harperBlockEndpoint j)
        (harperBlockEndpoint (j + 1)) := by
  let e : HarperPrimeIndex y ↪ ℕ := Function.Embedding.subtype _
  calc
    (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) =
        ∑ n ∈ (harperScheduledPrimeBlock y j).map e, (n : ℝ)⁻¹ := by
      rw [Finset.sum_map]
      rfl
    _ = ∑ n ∈ freshPrimes (harperBlockEndpoint j)
          (harperBlockEndpoint (j + 1)), (n : ℝ)⁻¹ := by
      rw [map_harperScheduledPrimeBlock_eq_freshPrimes hy]
    _ = _ := rfl

theorem sum_harperScheduledPrimeBlock_cos_div_eq
    {y j : ℕ}
    (hy : harperBlockEndpoint (j + 1) ≤ y) (tau : ℝ) :
    (∑ p ∈ harperScheduledPrimeBlock y j,
        Real.cos (tau * Real.log (p.1 : ℝ)) / p.1) =
      ∑ p ∈ (Finset.Ioc (harperBlockEndpoint j)
          (harperBlockEndpoint (j + 1))).filter Nat.Prime,
        Real.cos (tau * Real.log (p : ℝ)) / p := by
  let e : HarperPrimeIndex y ↪ ℕ := Function.Embedding.subtype _
  calc
    (∑ p ∈ harperScheduledPrimeBlock y j,
        Real.cos (tau * Real.log (p.1 : ℝ)) / p.1) =
        ∑ n ∈ (harperScheduledPrimeBlock y j).map e,
          Real.cos (tau * Real.log (n : ℝ)) / n := by
      rw [Finset.sum_map]
      rfl
    _ = ∑ n ∈ freshPrimes (harperBlockEndpoint j)
          (harperBlockEndpoint (j + 1)),
          Real.cos (tau * Real.log (n : ℝ)) / n := by
      rw [map_harperScheduledPrimeBlock_eq_freshPrimes hy]
    _ = _ := by
      rw [freshPrimes_eq_Ioc_filter_prime]



theorem exists_eventually_harperScheduledPrimeBlock_inv_bounds :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ y : ℕ,
      harperBlockEndpoint (j + 1) ≤ y →
        (1 / 4 : ℝ) ≤
            ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ ∧
          (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) ≤ 3 / 2 := by
  obtain ⟨N, hN⟩ := exists_mediumPNT_square_primeReciprocalBlock_bounds
  have hend : Tendsto harperBlockEndpoint atTop atTop :=
    strictMono_harperBlockEndpoint.tendsto_atTop
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hend.eventually_ge_atTop N)
  refine ⟨J, ?_⟩
  intro j hJj y hy
  have hNj : N ≤ harperBlockEndpoint j := hJ j hJj
  have hbounds := hN (harperBlockEndpoint j) hNj
  rw [sum_harperScheduledPrimeBlock_inv_eq_freshReciprocalSum hy]
  rw [harperBlockEndpoint_succ]
  exact hbounds



theorem exists_mediumPNT_harperScheduledPrimeOscillation_bound :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ j : ℕ, J ≤ j → ∀ y : ℕ,
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ tau : ℝ, tau ≠ 0 →
            |∑ p ∈ harperScheduledPrimeBlock y j,
                Real.cos (tau * Real.log (p.1 : ℝ)) / p.1| ≤
              (2 / |tau| +
                  2 * mediumThetaBlockDelta c C
                    (harperBlockEndpoint j) (harperBlockEndpoint (j + 1)) +
                  mediumThetaBlockDelta c C
                    (harperBlockEndpoint j) (harperBlockEndpoint (j + 1)) *
                    (1 + |tau|) *
                    Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
                      harperBlockEndpoint j)) *
                invLog (harperBlockEndpoint j) := by
  obtain ⟨c, hc, C, hC, X₀, hX₀two, hosc⟩ :=
    exists_mediumPNT_primeOscillation_bound
  obtain ⟨NX, hNX⟩ := exists_nat_ge X₀
  have hend : Tendsto harperBlockEndpoint atTop atTop :=
    strictMono_harperBlockEndpoint.tendsto_atTop
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hend.eventually_ge_atTop NX)
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro j hJj y hy tau htau
  have hNXj : NX ≤ harperBlockEndpoint j := hJ j hJj
  have hXj : X₀ ≤ (harperBlockEndpoint j : ℝ) :=
    hNX.trans (by exact_mod_cast hNXj)
  have hA2 : 2 ≤ harperBlockEndpoint j :=
    (by have := harperBlockEndpoint_ge_sixteen j; omega)
  have hAB : harperBlockEndpoint j ≤ harperBlockEndpoint (j + 1) :=
    monotone_harperBlockEndpoint (by omega)
  rw [sum_harperScheduledPrimeBlock_cos_div_eq hy tau]
  exact hosc _ _ hXj hA2 hAB tau htau

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperCubicTail.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520











theorem harperCubicScale_eq_rpow (n : ℕ) :
    (Real.sqrt (n : ℝ))⁻¹ ^ 3 = (n : ℝ) ^ (-(3 : ℝ) / 2) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (Real.sqrt_nonneg (n : ℝ)), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num


theorem sum_Ioc_harperCubicScale_le
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ n ∈ Finset.Ioc A B, (Real.sqrt (n : ℝ))⁻¹ ^ 3) ≤
      2 * (A : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast (Nat.zero_lt_of_lt hA)
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(3 : ℝ) / 2))
      (Set.Icc (A : ℝ) (B : ℝ)) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
      (by norm_num : (-(3 : ℝ) / 2) ≤ 0)).mono
    intro x hx
    exact hApos.trans_le hx.1
  have hsum := hanti.sum_le_integral_Ico hAB
  have hshift :
      (∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ (-(3 : ℝ) / 2)) =
        ∑ n ∈ Finset.Ico A B,
          ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc]
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
      (Finset.sum_Ico_add
        (fun n : ℕ ↦ (n : ℝ) ^ (-(3 : ℝ) / 2)) A B 1).symm
  have hzero : (0 : ℝ) ∉ Set.uIcc (A : ℝ) (B : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hAB)]
    intro h
    have hle := (Set.mem_Icc.mp h).1
    linarith
  have hint :
      (∫ x in (A : ℝ)..(B : ℝ), x ^ (-(3 : ℝ) / 2)) =
        (((B : ℝ) ^ (-(1 : ℝ) / 2) -
            (A : ℝ) ^ (-(1 : ℝ) / 2)) /
          (-(1 : ℝ) / 2)) := by
    have hexp : -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 := by norm_num
    simpa only [hexp] using
      (integral_rpow
        (a := (A : ℝ)) (b := (B : ℝ))
        (r := (-(3 : ℝ) / 2)) (Or.inr ⟨by norm_num, hzero⟩))
  calc
    (∑ n ∈ Finset.Ioc A B, (Real.sqrt (n : ℝ))⁻¹ ^ 3) =
        ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact harperCubicScale_eq_rpow n
    _ = ∑ n ∈ Finset.Ico A B,
          ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := hshift
    _ ≤ ∫ x in (A : ℝ)..(B : ℝ), x ^ (-(3 : ℝ) / 2) := hsum
    _ = 2 * ((A : ℝ) ^ (-(1 : ℝ) / 2) -
          (B : ℝ) ^ (-(1 : ℝ) / 2)) := by rw [hint]; ring
    _ ≤ 2 * (A : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hBnonneg : 0 ≤ (B : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_nonneg (Nat.cast_nonneg B) _
      linarith


theorem sum_Ioc_harperCubicScale_le_inv_sqrt
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ n ∈ Finset.Ioc A B, (Real.sqrt (n : ℝ))⁻¹ ^ 3) ≤
      2 * (Real.sqrt (A : ℝ))⁻¹ := by
  calc
    (∑ n ∈ Finset.Ioc A B, (Real.sqrt (n : ℝ))⁻¹ ^ 3) ≤
        2 * (A : ℝ) ^ (-(1 : ℝ) / 2) :=
      sum_Ioc_harperCubicScale_le hA hAB
    _ = 2 * (Real.sqrt (A : ℝ))⁻¹ := by
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg A)]
      congr 1
      ring



theorem harperBlockCubicRemainder_scheduled_le (y j : ℕ) :
    harperBlockCubicRemainder y (harperScheduledPrimeBlock y j) ≤
      (4 / 3 : ℝ) * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ := by
  let S := harperScheduledPrimeBlock y j
  let e : HarperPrimeIndex y ↪ ℕ := Function.Embedding.subtype _
  let A := harperBlockEndpoint j
  let B := harperBlockEndpoint (j + 1)
  have hsubset : S.map e ⊆ Finset.Ioc A B := by
    intro n hn
    rw [Finset.mem_map] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    exact Finset.mem_Ioc.mpr ((mem_harperScheduledPrimeBlock p).mp hp)
  have hsum :
      (∑ n ∈ S.map e, (Real.sqrt (n : ℝ))⁻¹ ^ 3) ≤
        ∑ n ∈ Finset.Ioc A B, (Real.sqrt (n : ℝ))⁻¹ ^ 3 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro n hnB hnS
    positivity
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr
    (harperBlockEndpoint_pos j).ne'
  have hAB : A ≤ B := monotone_harperBlockEndpoint (by omega)
  have htail := sum_Ioc_harperCubicScale_le_inv_sqrt hA hAB
  unfold harperBlockCubicRemainder
  calc
    (∑ p ∈ S, (2 / 3 : ℝ) *
        (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) =
        ∑ n ∈ S.map e, (2 / 3 : ℝ) *
          (Real.sqrt (n : ℝ))⁻¹ ^ 3 := by
      rw [Finset.sum_map]
      rfl
    _ = (2 / 3 : ℝ) *
        ∑ n ∈ S.map e, (Real.sqrt (n : ℝ))⁻¹ ^ 3 := by
      rw [Finset.mul_sum]
    _ ≤ (2 / 3 : ℝ) *
        ∑ n ∈ Finset.Ioc A B, (Real.sqrt (n : ℝ))⁻¹ ^ 3 := by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ (2 / 3 : ℝ) *
        (2 * (Real.sqrt (A : ℝ))⁻¹) := by
      exact mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = (4 / 3 : ℝ) *
        (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ := by
      dsimp [A]
      ring

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperBlockAvailability.lean.
section

namespace Erdos
namespace Problem520



















def harperAvailableLogScale (y : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 y)


def harperAvailableBaseStart (y : ℕ) : ℕ :=
  harperAvailableLogScale y / 4



def harperAvailableShiftedStart (y h : ℕ) : ℕ :=
  harperAvailableBaseStart y + h


def harperHeightLogShift (height : ℕ) : ℕ :=
  Nat.log 2 (height + 1)




def harperAvailablePathLength (y : ℕ) : ℕ :=
  harperAvailableLogScale y / 2 - 4



def harperEconomicalStart (J h : ℕ) : ℕ :=
  J + h



def harperEconomicalPathLength (y J h : ℕ) : ℕ :=
  harperAvailableLogScale y - (harperEconomicalStart J h + 4)





theorem harperBlockEndpoint_le_of_add_four_le_available
    {y j : ℕ} (hy : y ≠ 0)
    (hfit : j + 4 ≤ harperAvailableLogScale y) :
    harperBlockEndpoint j ≤ y := by
  let l : ℕ := Nat.log 2 y
  let a : ℕ := harperAvailableLogScale y
  have ha4 : 4 ≤ a := by omega
  have hlne : l ≠ 0 := by
    intro hl
    have ha0 : a = 0 := by simp [a, harperAvailableLogScale, l, hl]
    omega
  have hpowIndex : 2 ^ (j + 4) ≤ l := by
    have hmono : 2 ^ (j + 4) ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by norm_num) hfit
    exact hmono.trans (Nat.pow_log_le_self 2 hlne)
  have houter : 2 ^ l ≤ y := Nat.pow_log_le_self 2 hy
  have hexponent : 16 * 2 ^ j = 2 ^ (j + 4) := by
    rw [pow_add]
    norm_num [Nat.mul_comm]
  unfold harperBlockEndpoint
  rw [hexponent]
  exact (Nat.pow_le_pow_right (by norm_num) hpowIndex).trans houter



theorem add_four_le_harperAvailableLogScale_of_blockEndpoint_le
    {y j : ℕ} (hendpoint : harperBlockEndpoint j ≤ y) :
    j + 4 ≤ harperAvailableLogScale y := by
  have hfirst : Nat.log 2 (harperBlockEndpoint j) ≤ Nat.log 2 y :=
    Nat.log_mono_right hendpoint
  have hsecond :
      Nat.log 2 (Nat.log 2 (harperBlockEndpoint j)) ≤
        Nat.log 2 (Nat.log 2 y) :=
    Nat.log_mono_right hfirst
  have hexponent : 16 * 2 ^ j = 2 ^ (j + 4) := by
    rw [pow_add]
    norm_num [Nat.mul_comm]
  unfold harperBlockEndpoint at hsecond
  rw [Nat.log_pow (by norm_num : 1 < 2), hexponent,
    Nat.log_pow (by norm_num : 1 < 2)] at hsecond
  exact hsecond




theorem harperBlockEndpoint_add_le_of_shift_path_fits
    {y start path : ℕ} (hy : y ≠ 0)
    (hfit : start + path + 4 ≤ harperAvailableLogScale y)
    {m : ℕ} (hm : m ≤ path) :
    harperBlockEndpoint (start + m) ≤ y := by
  apply harperBlockEndpoint_le_of_add_four_le_available hy
  omega






theorem harperEconomicalStart_add_path_add_four_eq
    {y J h : ℕ}
    (hfit : harperEconomicalStart J h + 4 ≤
      harperAvailableLogScale y) :
    harperEconomicalStart J h + harperEconomicalPathLength y J h + 4 =
      harperAvailableLogScale y := by
  unfold harperEconomicalPathLength
  omega



theorem harperBlockEndpoint_economicalStart_add_le
    {y J h : ℕ} (hy : y ≠ 0)
    (hfit : harperEconomicalStart J h + 4 ≤
      harperAvailableLogScale y)
    {m : ℕ} (hm : m ≤ harperEconomicalPathLength y J h) :
    harperBlockEndpoint (harperEconomicalStart J h + m) ≤ y := by
  apply harperBlockEndpoint_add_le_of_shift_path_fits hy
    (le_of_eq (harperEconomicalStart_add_path_add_four_eq hfit))
  exact hm




theorem harperEconomicalPathLength_pos
    {y J h : ℕ}
    (hroom : J + h + 5 ≤ harperAvailableLogScale y) :
    0 < harperEconomicalPathLength y J h := by
  unfold harperEconomicalPathLength harperEconomicalStart
  omega




theorem harperAvailableLogScale_le_two_mul_economicalPathLength_add_eight
    {y J h : ℕ}
    (hhalf : J + h ≤ harperAvailableLogScale y / 2) :
    harperAvailableLogScale y ≤
      2 * harperEconomicalPathLength y J h + 8 := by
  unfold harperEconomicalPathLength harperEconomicalStart
  omega














theorem logLogNat_le_harperAvailableLogScale_add_one
    {y : ℕ} (havail : 1 ≤ harperAvailableLogScale y) :
    logLogNat y ≤ (harperAvailableLogScale y : ℝ) + 1 := by
  let l : ℕ := Nat.log 2 y
  let a : ℕ := harperAvailableLogScale y
  have hlne : l ≠ 0 := by
    intro hl
    have ha0 : a = 0 := by simp [a, harperAvailableLogScale, l, hl]
    omega
  have hyne : y ≠ 0 := by
    intro hy
    have hl0 : l = 0 := by simp [l, hy]
    exact hlne hl0
  have hlogY := (Nat.log_eq_iff
    (b := 2) (m := l) (n := y)
    (Or.inr ⟨by norm_num, hyne⟩)).mp rfl
  have hlogL := (Nat.log_eq_iff
    (b := 2) (m := a) (n := l)
    (Or.inr ⟨by norm_num, hlne⟩)).mp (by
      rfl)
  have hyone : 1 < y := by
    have hlpos : 0 < l := Nat.pos_of_ne_zero hlne
    exact (Nat.log_pos_iff.mp hlpos).1
  have hlogyPos : 0 < Real.log (y : ℝ) := by
    exact Real.log_pos (by exact_mod_cast hyone)
  have hlonePos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  have haPowPos : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
  have hyCast : (y : ℝ) < (2 : ℝ) ^ (l + 1) := by
    exact_mod_cast hlogY.2
  have hlogy : Real.log (y : ℝ) < (l + 1 : ℕ) := by
    have hlogPow :
        Real.log (y : ℝ) < Real.log ((2 : ℝ) ^ (l + 1)) :=
      Real.strictMonoOn_log
        (show (y : ℝ) ∈ Set.Ioi 0 by
          rw [Set.mem_Ioi]
          positivity)
        (show (2 : ℝ) ^ (l + 1) ∈ Set.Ioi 0 by
          rw [Set.mem_Ioi]
          positivity)
        hyCast
    rw [Real.log_pow] at hlogPow
    have hfactor : ((l + 1 : ℕ) : ℝ) * Real.log 2 < (l + 1 : ℕ) := by
      have hlogTwo : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hlpos : (0 : ℝ) < (l + 1 : ℕ) := by positivity
      nlinarith
    exact hlogPow.trans hfactor
  have hsecond :
      Real.log (Real.log (y : ℝ)) < Real.log ((l + 1 : ℕ) : ℝ) :=
    Real.strictMonoOn_log
      (show Real.log (y : ℝ) ∈ Set.Ioi 0 by
        exact hlogyPos)
      (show ((l + 1 : ℕ) : ℝ) ∈ Set.Ioi 0 by
        exact hlonePos)
      hlogy
  have hlSucc : l + 1 ≤ 2 ^ (a + 1) := by omega
  have hlSuccCast : ((l + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a + 1) := by
    exact_mod_cast hlSucc
  have hlogThird :
      Real.log ((l + 1 : ℕ) : ℝ) ≤
        Real.log ((2 : ℝ) ^ (a + 1)) :=
    Real.strictMonoOn_log.monotoneOn
      (show ((l + 1 : ℕ) : ℝ) ∈ Set.Ioi 0 by exact hlonePos)
      (show (2 : ℝ) ^ (a + 1) ∈ Set.Ioi 0 by exact haPowPos)
      hlSuccCast
  rw [Real.log_pow] at hlogThird
  have hlast : ((a + 1 : ℕ) : ℝ) * Real.log 2 ≤ (a : ℝ) + 1 := by
    have hlogTwo : Real.log 2 ≤ 1 :=
      (Real.log_two_lt_d9.trans (by norm_num)).le
    have hnonneg : (0 : ℝ) ≤ (a + 1 : ℕ) := by positivity
    norm_num at hnonneg ⊢
    nlinarith
  unfold logLogNat
  change Real.log (Real.log (y : ℝ)) ≤ (a : ℝ) + 1
  exact hsecond.le.trans (hlogThird.trans hlast)





theorem one_add_logLogNat_le_two_mul_economicalPathLength_add_ten
    {y J h : ℕ} (havail : 1 ≤ harperAvailableLogScale y)
    (hhalf : J + h ≤ harperAvailableLogScale y / 2) :
    1 + logLogNat y ≤
      2 * (harperEconomicalPathLength y J h : ℝ) + 10 := by
  have hlog := logLogNat_le_harperAvailableLogScale_add_one havail
  have hscale :=
    harperAvailableLogScale_le_two_mul_economicalPathLength_add_eight hhalf
  have hscaleR : (harperAvailableLogScale y : ℝ) ≤
      2 * (harperEconomicalPathLength y J h : ℝ) + 8 := by
    exact_mod_cast hscale
  linarith



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperParsevalAssembly.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520













def harperEulerUnitInterval (positive : Bool) (n : ℕ) : Set ℝ :=
  if positive then Ico (n : ℝ) ((n + 1 : ℕ) : ℝ)
  else Ioc (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ))

theorem measurableSet_harperEulerUnitInterval (positive : Bool) (n : ℕ) :
    MeasurableSet (harperEulerUnitInterval positive n) := by
  cases positive <;> simp [harperEulerUnitInterval]



noncomputable def harperEulerLocalEnergy
    (y : ℕ) (positive : Bool) (n : ℕ) (omega : Omega) : ℝ :=
  (∫ t in harperEulerUnitInterval positive n,
      harperEulerDensity y omega t) / Real.log (y : ℝ)


def harperEulerTailSet (M : ℕ) : Set ℝ :=
  Iic (-((M : ℕ) : ℝ)) ∪ Ici (M : ℝ)

theorem measurableSet_harperEulerTailSet (M : ℕ) :
    MeasurableSet (harperEulerTailSet M) := by
  exact measurableSet_Iic.union measurableSet_Ici

noncomputable def harperEulerTailRemainder
    (y M : ℕ) (omega : Omega) : ℝ :=
  (∫ t in harperEulerTailSet M,
      harperEulerDensity y omega t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) /
    Real.log (y : ℝ)

theorem integrableOn_harperEulerDensity_unitInterval
    (y : ℕ) (positive : Bool) (n : ℕ) (omega : Omega) :
    IntegrableOn (fun t : ℝ ↦ harperEulerDensity y omega t)
      (harperEulerUnitInterval positive n) := by
  have hcont := continuous_harperEulerDensity_vertical y omega
  cases positive
  · exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  · exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ico_subset_Icc_self

theorem harperEulerLocalEnergy_nonneg
    {y : ℕ} (hy : 1 < y) (positive : Bool) (n : ℕ) (omega : Omega) :
    0 ≤ harperEulerLocalEnergy y positive n omega := by
  unfold harperEulerLocalEnergy
  apply div_nonneg
  · exact setIntegral_nonneg
      (measurableSet_harperEulerUnitInterval positive n)
      fun t ht ↦ harperEulerDensity_nonneg y omega t
  · exact (Real.log_pos (by exact_mod_cast hy)).le

theorem harperEulerTailRemainder_nonneg
    {y : ℕ} (hy : 1 < y) (M : ℕ) (omega : Omega) :
    0 ≤ harperEulerTailRemainder y M omega := by
  unfold harperEulerTailRemainder
  apply div_nonneg
  · exact setIntegral_nonneg (measurableSet_harperEulerTailSet M)
      fun t ht ↦ div_nonneg (harperEulerDensity_nonneg y omega t) (by positivity)
  · exact (Real.log_pos (by exact_mod_cast hy)).le



theorem harperInitialNormalizedEnergy_eq_verticalIntegral
    (y : ℕ) (omega : Omega) :
    harperInitialNormalizedEnergy y omega =
      (∫ t : ℝ, harperEulerDensity y omega t /
        ((1 / 2 : ℝ) ^ 2 + t ^ 2)) / Real.log (y : ℝ) := by
  unfold harperInitialNormalizedEnergy
  norm_num [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  rw [integral_harperEulerDensity_div_cauchyKernel]

private theorem integral_Ico_zero_nat_eq_sum
    (f : ℝ → ℝ) (hf : Integrable f) (M : ℕ) :
    (∫ t in Ico (0 : ℝ) (M : ℝ), f t) =
      ∑ n ∈ Finset.range M,
        ∫ t in Ico (n : ℝ) ((n + 1 : ℕ) : ℝ), f t := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hUnion :
          Ico (0 : ℝ) (M : ℝ) ∪
              Ico (M : ℝ) ((M + 1 : ℕ) : ℝ) =
            Ico (0 : ℝ) ((M + 1 : ℕ) : ℝ) :=
        Set.Ico_union_Ico_eq_Ico
          (by exact_mod_cast Nat.zero_le M)
          (by exact_mod_cast Nat.le_succ M)
      have hdisj : Disjoint (Ico (0 : ℝ) (M : ℝ))
          (Ico (M : ℝ) ((M + 1 : ℕ) : ℝ)) := by
        rw [Set.disjoint_left]
        intro x hx hy
        exact (not_lt_of_ge hy.1) hx.2
      rw [← hUnion, setIntegral_union hdisj measurableSet_Ico
        hf.integrableOn hf.integrableOn, ih, Finset.sum_range_succ]

private theorem integral_Ioc_neg_nat_zero_eq_sum
    (f : ℝ → ℝ) (hf : Integrable f) (M : ℕ) :
    (∫ t in Ioc (-(M : ℝ)) (0 : ℝ), f t) =
      ∑ n ∈ Finset.range M,
        ∫ t in Ioc (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)), f t := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hUnion :
          Ioc (-((M + 1 : ℕ) : ℝ)) (-(M : ℝ)) ∪
              Ioc (-(M : ℝ)) (0 : ℝ) =
            Ioc (-((M + 1 : ℕ) : ℝ)) (0 : ℝ) :=
        Set.Ioc_union_Ioc_eq_Ioc (by norm_num)
          (neg_nonpos.mpr (Nat.cast_nonneg M))
      have hdisj :
          Disjoint
            (Ioc (-((M + 1 : ℕ) : ℝ)) (-(M : ℝ)))
            (Ioc (-(M : ℝ)) (0 : ℝ)) := by
        rw [Set.disjoint_left]
        intro x hx hy
        exact (not_lt_of_ge hx.2) hy.1
      rw [← hUnion, setIntegral_union hdisj measurableSet_Ioc
        hf.integrableOn hf.integrableOn, ih, Finset.sum_range_succ]
      ring



theorem truncatedHarperTwoSidedAssembly_harperEulerLocalEnergy_eq
    (y M : ℕ) (omega : Omega) :
    truncatedHarperTwoSidedAssembly M (harperEulerLocalEnergy y) omega =
      ∑ n ∈ Finset.range M,
        harperKernelShellCoefficient n *
          (harperEulerLocalEnergy y true n omega +
            harperEulerLocalEnergy y false n omega) := by
  classical
  unfold truncatedHarperTwoSidedAssembly truncatedHarperWeightedAssembly
  rw [Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n hn
  simp
  ring



theorem integral_harperEulerDensity_eq_sum_unitIntervals_add_tail
    (y M : ℕ) (omega : Omega) :
    (∫ t : ℝ,
        harperEulerDensity y omega t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) =
      (∑ n ∈ Finset.range M,
        ((∫ t in harperEulerUnitInterval true n,
            harperEulerDensity y omega t /
              ((1 / 2 : ℝ) ^ 2 + t ^ 2)) +
          (∫ t in harperEulerUnitInterval false n,
            harperEulerDensity y omega t /
              ((1 / 2 : ℝ) ^ 2 + t ^ 2)))) +
        ∫ t in harperEulerTailSet M,
          harperEulerDensity y omega t / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  let w : ℝ → ℝ := fun t ↦
    harperEulerDensity y omega t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)
  have hw : Integrable w := by
    simpa only [w, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
      integrable_harperEulerDensity_div_cauchyKernel y omega
  change (∫ t : ℝ, w t) =
    (∑ n ∈ Finset.range M,
      ((∫ t in harperEulerUnitInterval true n, w t) +
        ∫ t in harperEulerUnitInterval false n, w t)) +
      ∫ t in harperEulerTailSet M, w t
  have hcentral :
      (∫ t in Ioo (-(M : ℝ)) (M : ℝ), w t) =
        (∫ t in Ioc (-(M : ℝ)) (0 : ℝ), w t) +
          ∫ t in Ico (0 : ℝ) (M : ℝ), w t := by
    have hneg : (-(M : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg M)
    have hpos : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hdisj :
        Disjoint (Ioc (-(M : ℝ)) (0 : ℝ))
          (Ioc (0 : ℝ) (M : ℝ)) := by
      rw [Set.disjoint_left]
      intro t ht hs
      exact (not_lt_of_ge ht.2) hs.1
    calc
      (∫ t in Ioo (-(M : ℝ)) (M : ℝ), w t) =
          ∫ t in Ioc (-(M : ℝ)) (M : ℝ), w t :=
        integral_Ioc_eq_integral_Ioo.symm
      _ = ∫ t in
          Ioc (-(M : ℝ)) (0 : ℝ) ∪ Ioc (0 : ℝ) (M : ℝ), w t := by
        rw [Set.Ioc_union_Ioc_eq_Ioc hneg hpos]
      _ = (∫ t in Ioc (-(M : ℝ)) (0 : ℝ), w t) +
          ∫ t in Ioc (0 : ℝ) (M : ℝ), w t :=
        setIntegral_union hdisj measurableSet_Ioc hw.integrableOn hw.integrableOn
      _ = (∫ t in Ioc (-(M : ℝ)) (0 : ℝ), w t) +
          ∫ t in Ico (0 : ℝ) (M : ℝ), w t := by
        rw [integral_Ico_eq_integral_Ioc]
  have hcover :
      Ioo (-(M : ℝ)) (M : ℝ) ∪ harperEulerTailSet M = Set.univ := by
    ext t
    simp only [harperEulerTailSet, Set.mem_union, Set.mem_Ioo, Set.mem_Iic,
      Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases hleft : t ≤ -(M : ℝ)
    · exact Or.inr (Or.inl hleft)
    by_cases hright : (M : ℝ) ≤ t
    · exact Or.inr (Or.inr hright)
    · exact Or.inl ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
  have hdisjTail :
      Disjoint (Ioo (-(M : ℝ)) (M : ℝ)) (harperEulerTailSet M) := by
    rw [Set.disjoint_left]
    intro t ht htail
    rcases htail with htail | htail
    · exact (not_lt_of_ge htail) ht.1
    · exact (not_le_of_gt ht.2) htail
  have hsplit :
      (∫ t : ℝ, w t) =
        (∫ t in Ioo (-(M : ℝ)) (M : ℝ), w t) +
          ∫ t in harperEulerTailSet M, w t := by
    calc
      (∫ t : ℝ, w t) = ∫ t in Set.univ, w t := by simp
      _ = ∫ t in
          Ioo (-(M : ℝ)) (M : ℝ) ∪ harperEulerTailSet M, w t := by
        rw [hcover]
      _ = _ := setIntegral_union hdisjTail
        (measurableSet_harperEulerTailSet M) hw.integrableOn hw.integrableOn
  rw [hsplit, hcentral, integral_Ioc_neg_nat_zero_eq_sum w hw M,
    integral_Ico_zero_nat_eq_sum w hw M, ← Finset.sum_add_distrib]
  simp only [harperEulerUnitInterval]
  simp
  apply Finset.sum_congr rfl
  intro n hn
  ring



theorem weighted_harperEulerUnitInterval_div_log_le
    {y : ℕ} (hy : 1 < y) (positive : Bool) (n : ℕ) (omega : Omega) :
    (∫ t in harperEulerUnitInterval positive n,
        harperEulerDensity y omega t /
          ((1 / 2 : ℝ) ^ 2 + t ^ 2)) / Real.log (y : ℝ) ≤
      harperKernelShellCoefficient n *
        harperEulerLocalEnergy y positive n omega := by
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast hy)
  cases positive with
  | false =>
      have hshell := setIntegral_Ioc_neg_div_cauchyKernel_le_shell
        (integrableOn_harperEulerDensity_unitInterval y false n omega)
        (fun t ht ↦ harperEulerDensity_nonneg y omega t)
      have hdiv := (div_le_div_iff_of_pos_right hlog).2 hshell
      simpa only [harperEulerUnitInterval, Bool.false_eq_true, if_false,
        harperEulerLocalEnergy] using
        hdiv.trans_eq (by ring)
  | true =>
      have hshell := setIntegral_Ico_div_cauchyKernel_le_shell
        (integrableOn_harperEulerDensity_unitInterval y true n omega)
        (fun t ht ↦ harperEulerDensity_nonneg y omega t)
      have hdiv := (div_le_div_iff_of_pos_right hlog).2 hshell
      simpa only [harperEulerUnitInterval, if_true,
        harperEulerLocalEnergy] using
        hdiv.trans_eq (by ring)





theorem harperInitialNormalizedEnergy_le_eulerAssembly_add_tail
    {y : ℕ} (hy : 1 < y) (M : ℕ) (omega : Omega) :
    harperInitialNormalizedEnergy y omega ≤
      truncatedHarperTwoSidedAssembly M (harperEulerLocalEnergy y) omega +
        harperEulerTailRemainder y M omega := by
  rw [harperInitialNormalizedEnergy_eq_verticalIntegral y omega,
    integral_harperEulerDensity_eq_sum_unitIntervals_add_tail y M omega]
  unfold harperEulerTailRemainder
  rw [add_div]
  apply add_le_add
  · rw [Finset.sum_div,
      truncatedHarperTwoSidedAssembly_harperEulerLocalEnergy_eq]
    apply Finset.sum_le_sum
    intro n hn
    rw [add_div]
    have hp := weighted_harperEulerUnitInterval_div_log_le hy true n omega
    have hn' := weighted_harperEulerUnitInterval_div_log_le hy false n omega
    calc
      (∫ t in harperEulerUnitInterval true n,
            harperEulerDensity y omega t /
              ((1 / 2 : ℝ) ^ 2 + t ^ 2)) / Real.log (y : ℝ) +
          (∫ t in harperEulerUnitInterval false n,
            harperEulerDensity y omega t /
              ((1 / 2 : ℝ) ^ 2 + t ^ 2)) / Real.log (y : ℝ) ≤
          harperKernelShellCoefficient n *
              harperEulerLocalEnergy y true n omega +
            harperKernelShellCoefficient n *
              harperEulerLocalEnergy y false n omega := add_le_add hp hn'
      _ = harperKernelShellCoefficient n *
          (harperEulerLocalEnergy y true n omega +
            harperEulerLocalEnergy y false n omega) := by ring
  · rfl

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFixedFractionalMoment.lean.
section

open MeasureTheory Set

namespace Erdos
namespace Problem520











theorem integral_rpow_twoThird_le_rpow_integral
    {alpha : Type*} [MeasurableSpace alpha] {nu : Measure alpha}
    [IsProbabilityMeasure nu] {Z : alpha -> Real}
    (hZ : Integrable Z nu) (hZnonneg : forall omega, 0 <= Z omega) :
    (integral nu (fun omega => Z omega ^ harperTwoThird)) <=
      (integral nu Z) ^ harperTwoThird := by
  let g : Real -> Real := fun x => x ^ harperTwoThird
  have hZq : Integrable (g ∘ Z) nu := by
    exact integrable_rpow_of_integrable_nonneg hZ hZnonneg (q := harperTwoThird)
        (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird])
  have hJ :=
    (Real.concaveOn_rpow
      (by norm_num [harperTwoThird])
      (by norm_num [harperTwoThird])).le_map_integral
      (Real.continuous_rpow_const
        (by norm_num [harperTwoThird])).continuousOn
      isClosed_Ici (ae_of_all nu hZnonneg) hZ hZq
  simpa only [g, Function.comp_apply] using hJ




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateLogScreen.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144










noncomputable def harperCandidateLogOld (ω : Omega) (X : ℕ) (t : ℝ) : ℝ :=
  smoothProcess ω X ⌊Real.exp t⌋₊ * harperCandidateLogNormalization t


noncomputable def harperCandidateLogFresh (ω : Omega) (X : ℕ) (t : ℝ) : ℝ :=
  largePrimeProcess ω X ⌊Real.exp t⌋₊ * harperCandidateLogNormalization t


theorem harperCandidateLogProcess_eq_logOld_add_logFresh
    (ω : Omega) {X : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hcut : ⌊Real.exp t⌋₊ < X ^ 2) :
    harperCandidateLogProcess ω t =
      harperCandidateLogOld ω X t + harperCandidateLogFresh ω X t := by
  rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht,
    cutoffNormSum_eq_smoothProcess_add_largePrimeProcess ω hcut, add_mul]
  rfl

theorem measurable_harperCandidateLogOld (X : ℕ) (t : ℝ) :
    Measurable fun ω => harperCandidateLogOld ω X t :=
  (measurable_smoothProcess X ⌊Real.exp t⌋₊).mul_const _




theorem measurable_harperCandidateLogOld_joint (X : ℕ) :
    Measurable fun z : Omega × ℝ => harperCandidateLogOld z.1 X z.2 := by
  have hA : Measurable fun z : Omega × ℕ => smoothProcess z.1 X z.2 :=
    measurable_from_prod_countable_left (measurable_smoothProcess X)
  exact (hA.comp (measurable_fst.prodMk
    (Real.measurable_exp.comp measurable_snd).nat_floor)).mul
    (measurable_harperCandidateLogNormalization.comp measurable_snd)



theorem measurable_harperCandidateLogFresh_joint (X : ℕ) :
    Measurable fun z : Omega × ℝ => harperCandidateLogFresh z.1 X z.2 := by
  have hZ : Measurable fun z : Omega × ℕ => largePrimeProcess z.1 X z.2 :=
    measurable_from_prod_countable_left (measurable_largePrimeProcess X)
  exact (hZ.comp (measurable_fst.prodMk
    (Real.measurable_exp.comp measurable_snd).nat_floor)).mul
    (measurable_harperCandidateLogNormalization.comp measurable_snd)



theorem harperCandidateLogOld_gridFreshFlip
    {ι : Type*} [Fintype ι] (X : ℕ) (t : ι → ℝ) (ω : Omega) (i : ι) :
    harperCandidateLogOld
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊)) ω) X (t i) =
      harperCandidateLogOld ω X (t i) := by
  unfold harperCandidateLogOld
  rw [smoothProcess_freshSignFlip_eq_of_above _ ω X _
    (candidateGridFreshPrimes_above X (fun i => ⌊Real.exp (t i)⌋₊))]


theorem harperCandidateLogFresh_gridFreshFlip
    {ι : Type*} [Fintype ι] (X : ℕ) (t : ι → ℝ)
    (hcut : ∀ i, ⌊Real.exp (t i)⌋₊ < X ^ 2) (ω : Omega) (i : ι) :
    harperCandidateLogFresh
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊)) ω) X (t i) =
      -harperCandidateLogFresh ω X (t i) := by
  unfold harperCandidateLogFresh
  rw [largePrimeProcess_candidateGridFreshFlip_eq_neg X _ hcut ω i, neg_mul]




theorem candidate_measureReal_log_envelope_le_of_absolute_crossing
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure Omega} [IsProbabilityMeasure ν]
    (X : ℕ) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hcut : ∀ i, ⌊Real.exp (t i)⌋₊ < X ^ 2)
    (hν : MeasurePreserving
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊))) ν ν)
    (M : ℕ) (b ρ p B : ℝ) (hρ : ρ < 1)
    (hbudget : (∑ i, ν.real {ω | harperCandidateLogOld ω X (t i) < -b}) ≤
      B * Fintype.card ι)
    (hcross : p ≤ ν.real {ω | ∃ i ∈ candidateRetainedIndices
      (fun ω i => harperCandidateLogOld ω X (t i)) b ρ ω,
      (M : ℝ) + b < |harperCandidateLogFresh ω X (t i)|}) :
    ν.real (candidateUpperEnvelope M) ≤ 1 - p / 2 + B / (1 - ρ) := by
  apply candidate_measureReal_envelope_le_of_absolute_crossing
    (fun ω i => harperCandidateLogOld ω X (t i))
    (fun ω i => harperCandidateLogFresh ω X (t i))
    (fun i => measurable_harperCandidateLogOld X (t i))
    _ hν (harperCandidateLogOld_gridFreshFlip X t)
    (harperCandidateLogFresh_gridFreshFlip X t hcut)
    M b ρ p B hρ hbudget hcross (measurableSet_candidateUpperEnvelope M)
  intro ω hω i
  rw [← harperCandidateLogProcess_eq_logOld_add_logFresh ω (ht i) (hcut i)]
  exact harperCandidateLogProcess_le_of_normSum_le ω (Nat.cast_nonneg M) hω (t i)




def CandidateLogCylinderScreenStatement (ρ : ℝ) : Prop :=
  ∀ (M : ℕ) (s : Finset ℕ) (η : s → Bool) (ε : ℝ), 0 < ε →
    ∃ (X m : ℕ) (t : Fin m → ℝ) (b : ℝ),
      0 < m ∧ (∀ p ∈ s, p ≤ X) ∧
      (∀ i, 0 ≤ t i ∧ ⌊Real.exp (t i)⌋₊ < X ^ 2) ∧
      (∑ i, (candidateCylinderLaw s η).real
          {ω | harperCandidateLogOld ω X (t i) < -b}) ≤
        (2 * (1 - (candidateCylinderLaw s η).real (candidateUpperEnvelope M)) + ε) * m ∧
      1 - ε ≤ (candidateCylinderLaw s η).real
        {ω | ∃ i ∈ candidateRetainedIndices
            (fun ω i => harperCandidateLogOld ω X (t i)) b ρ ω,
          (M : ℝ) + b < |harperCandidateLogFresh ω X (t i)|}



theorem candidate_conditionalEnvelope_gap_of_logScreens
    {ρ : ℝ} (hρ : ρ < 1) (h : CandidateLogCylinderScreenStatement ρ)
    (M : ℕ) (s : Finset ℕ) (η : s → Bool) :
    (candidateCylinderLaw s η).real (candidateUpperEnvelope M) ≤
      1 - (1 - ρ) / (2 * (3 - ρ)) := by
  apply candidate_envelope_gap_of_approximate_screens hρ
  intro ε hε
  obtain ⟨X, m, t, b, hm, hs, ht, hbudget, hcross⟩ := h M s η ε hε
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact candidate_measureReal_log_envelope_le_of_absolute_crossing
    X t (fun i => (ht i).1) (fun i => (ht i).2)
    (candidateCylinderLaw_gridFreshFlip s η X (fun i => ⌊Real.exp (t i)⌋₊) hs)
    M b ρ (1 - ε)
    (2 * (1 - (candidateCylinderLaw s η).real (candidateUpperEnvelope M)) + ε)
    hρ (by simpa only [Fintype.card_fin] using hbudget) hcross




theorem erdos1144_of_candidateLogCylinderScreenStatement
    {ρ : ℝ} (hρ : ρ < 1) (h : CandidateLogCylinderScreenStatement ρ) :
    Erdos1144 := by
  apply erdos1144_of_candidateConditionalEnvelopeGap
  intro M
  have hd : 0 < 1 - ρ := by linarith
  have he : 0 < 3 - ρ := by linarith
  refine ⟨(1 - ρ) / (2 * (3 - ρ)), by positivity, ?_, ?_⟩
  · apply (div_lt_one (by positivity : 0 < 2 * (3 - ρ))).mpr
    linarith
  · intro s η
    exact candidate_conditionalEnvelope_gap_of_logScreens hρ h M s η

end Erdos.Problem1144

end
