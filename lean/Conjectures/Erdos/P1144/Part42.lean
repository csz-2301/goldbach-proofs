import Conjectures.Erdos.P1144.Part41
import Conjectures.Erdos.P1144.Part38
import Mathlib.Logic.Equiv.Fin.Basic
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part21
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part16

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperGaussianSuffixBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section














theorem abs_coordinate_le_of_relaxed_suffix_partialSum_guard
    {d n : Nat} (omega : Fin n → Real)
    (hlower : ∀ k : Fin n,
      -64 * ((d + k.val + 1 : Nat) : Real) - 3 ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 64 * (d : Real) + 2)
    (i : Fin n) :
    |omega i| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 := by
  have habsSum (k : Fin n) :
      |Problem520.harperPathPartialSum omega k| ≤
        64 * ((d + k.val + 1 : Nat) : Real) + 3 := by
    rw [abs_le]
    constructor
    · linarith [hlower k]
    · have hdleNat : d ≤ d + k.val + 1 := by omega
      have hdle : (d : Real) ≤ ((d + k.val + 1 : Nat) : Real) := by
        exact_mod_cast hdleNat
      linarith [hupper k]
  by_cases hi : i.val = 0
  · have hset : Finset.Iic i = {i} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro hji
        apply Fin.eq_of_val_eq
        have hj0 : j.val = 0 := by omega
        exact hj0.trans hi.symm
      · rintro rfl
        exact le_rfl
    have hiBound := habsSum i
    unfold Problem520.harperPathPartialSum at hiBound
    rw [hset, Finset.sum_singleton] at hiBound
    nlinarith
  · let p : Fin n := ⟨i.val - 1, by omega⟩
    have hset : Finset.Iic i = insert i (Finset.Iic p) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          change j.val ≤ p.val
          dsimp only [p]
          have hne : j.val ≠ i.val := by
            intro heq
            exact hji (Fin.eq_of_val_eq heq)
          omega
      · rintro (rfl | hj)
        · exact le_rfl
        · exact hj.trans (by
            change p.val ≤ i.val
            dsimp only [p]
            omega)
    have hinot : i ∉ Finset.Iic p := by
      simp only [Finset.mem_Iic]
      change ¬ i.val ≤ p.val
      dsimp only [p]
      omega
    have hsplit :
        Problem520.harperPathPartialSum omega i =
          omega i + Problem520.harperPathPartialSum omega p := by
      unfold Problem520.harperPathPartialSum
      rw [hset, Finset.sum_insert hinot]
    have hcoord : omega i =
        Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p := by
      linarith
    rw [hcoord]
    calc
      |Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p| ≤
          |Problem520.harperPathPartialSum omega i| +
            |Problem520.harperPathPartialSum omega p| := abs_sub _ _
      _ ≤ (64 * ((d + i.val + 1 : Nat) : Real) + 3) +
          (64 * ((d + p.val + 1 : Nat) : Real) + 3) := by
        exact add_le_add (habsSum i) (habsSum p)
      _ ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 := by
        have hp : d + p.val + 1 ≤ d + i.val + 1 := by
          dsimp only [p]
          omega
        exact_mod_cast (show
          (64 * (d + i.val + 1) + 3) +
              (64 * (d + p.val + 1) + 3) ≤
            128 * (d + i.val + 1) + 6 by omega)



theorem abs_partialSum_mul_le_of_relaxed_suffix_guard
    {d n : Nat} (lambda omega : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val)
    (hlower : ∀ k : Fin n,
      -64 * ((d + k.val + 1 : Nat) : Real) - 3 ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 64 * (d : Real) + 2)
    (k : Fin n) :
    |Problem520.harperPathPartialSum (fun i ↦ lambda i * omega i) k| ≤
      536 * L * ((d + 1 : Nat) : Real) := by
  unfold Problem520.harperPathPartialSum
  calc
    |∑ i ∈ Finset.Iic k, lambda i * omega i| ≤
        ∑ i ∈ Finset.Iic k, |lambda i * omega i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Iic k,
        (134 * L * ((d + 1 : Nat) : Real)) *
          ((((i.val + 1 : Nat) : Real)) *
            (1 / 2 : Real) ^ i.val) := by
      gcongr with i hi
      rw [abs_mul]
      have homega := abs_coordinate_le_of_relaxed_suffix_partialSum_guard
        omega hlower hupper i
      have hpow : 0 ≤ (1 / 2 : Real) ^ i.val := by positivity
      have hdOne : (1 : Real) ≤ ((d + 1 : Nat) : Real) := by
        exact_mod_cast (show 1 ≤ d + 1 by omega)
      have hiOne : (1 : Real) ≤ ((i.val + 1 : Nat) : Real) := by
        exact_mod_cast (show 1 ≤ i.val + 1 by omega)
      have helapsed :
          ((d + i.val + 1 : Nat) : Real) ≤
            ((d + 1 : Nat) : Real) * ((i.val + 1 : Nat) : Real) := by
        exact_mod_cast (show d + i.val + 1 ≤ (d + 1) * (i.val + 1) by
          nlinarith)
      have hcoord :
          128 * ((d + i.val + 1 : Nat) : Real) + 6 ≤
            134 * ((d + 1 : Nat) : Real) *
              ((i.val + 1 : Nat) : Real) := by
        nlinarith
      calc
        |lambda i| * |omega i| ≤
            (L * (1 / 2 : Real) ^ i.val) *
              (128 * ((d + i.val + 1 : Nat) : Real) + 6) := by
          exact mul_le_mul (hlambda i) homega (abs_nonneg _)
            (mul_nonneg hL hpow)
        _ ≤ (L * (1 / 2 : Real) ^ i.val) *
              (134 * ((d + 1 : Nat) : Real) *
                ((i.val + 1 : Nat) : Real)) := by
          exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg hL hpow)
        _ = (134 * L * ((d + 1 : Nat) : Real)) *
            (((i.val + 1 : Nat) : Real) *
              (1 / 2 : Real) ^ i.val) := by ring
    _ = (134 * L * ((d + 1 : Nat) : Real)) *
        (∑ i ∈ Finset.range (k.val + 1),
          (((i + 1 : Nat) : Real) * (1 / 2 : Real) ^ i)) := by
      rw [Finset.mul_sum]
      change Problem520.harperPathPartialSum
          (fun i : Fin n ↦
            (134 * L * ((d + 1 : Nat) : Real)) *
              ((((i.val + 1 : Nat) : Real)) *
                (1 / 2 : Real) ^ i.val)) k = _
      rw [Problem520.harperPathPartialSum_eq_sum_prefix]
      change (∑ i : Fin (k.val + 1),
        (134 * L * ((d + 1 : Nat) : Real)) *
          ((((i.val + 1 : Nat) : Real)) *
            (1 / 2 : Real) ^ i.val)) = _
      exact Fin.sum_univ_eq_sum_range
        (fun i : Nat ↦
          (134 * L * ((d + 1 : Nat) : Real)) *
            ((((i + 1 : Nat) : Real)) * (1 / 2 : Real) ^ i))
        (k.val + 1)
    _ ≤ (134 * L * ((d + 1 : Nat) : Real)) * 4 := by
      exact mul_le_mul_of_nonneg_left
        (sum_range_succ_mul_half_pow_le_four (k.val + 1))
        (mul_nonneg (mul_nonneg (by positivity) hL) (by positivity))
    _ = 536 * L * ((d + 1 : Nat) : Real) := by ring


def harperRelaxedSuffixGuardPathEvent
    (d n : Nat) : Set (Fin n → Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k ↦ -64 * ((d + k.val + 1 : Nat) : Real) - 3)
    (fun _ ↦ 64 * (d : Real) + 2)

theorem measurableSet_harperRelaxedSuffixGuardPathEvent (d n : Nat) :
    MeasurableSet (harperRelaxedSuffixGuardPathEvent d n) := by
  exact Problem520.measurableSet_harperPartialSumBarrierSet _ _



theorem preimage_regression_relaxedSuffixGuard_subset_survival_product
    {d n : Nat} (lambda : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val) :
    harperGaussianRegressionMap lambda ⁻¹'
        (harperRelaxedSuffixGuardPathEvent d n ×ˢ
          harperRelaxedSuffixGuardPathEvent d n) ⊆
      Problem520.gaussianWalkSurvivalSet n (64 * (d : Real) + 2) ×ˢ
        Problem520.gaussianWalkSurvivalSet n
          (64 * (d : Real) + 2 + 536 * L * ((d + 1 : Nat) : Real)) := by
  intro z hz
  have hx : z.1 ∈ harperRelaxedSuffixGuardPathEvent d n := hz.1
  have hy : (fun i ↦ lambda i * z.1 i + z.2 i) ∈
      harperRelaxedSuffixGuardPathEvent d n := hz.2
  constructor
  · change Problem520.gaussianWalkSurvives n (64 * (d : Real) + 2) z.1
    rw [gaussianWalkSurvives_iff_harperPathPartialSum_le]
    intro k
    exact (Problem520.mem_harperPartialSumBarrierSet.mp hx k).2
  · change Problem520.gaussianWalkSurvives n
      (64 * (d : Real) + 2 + 536 * L * ((d + 1 : Nat) : Real)) z.2
    rw [gaussianWalkSurvives_iff_harperPathPartialSum_le]
    intro k
    have hxlower : ∀ j : Fin n,
        -64 * ((d + j.val + 1 : Nat) : Real) - 3 ≤
          Problem520.harperPathPartialSum z.1 j := fun j ↦
      (Problem520.mem_harperPartialSumBarrierSet.mp hx j).1
    have hxupper : ∀ j : Fin n,
        Problem520.harperPathPartialSum z.1 j ≤ 64 * (d : Real) + 2 :=
      fun j ↦ (Problem520.mem_harperPartialSumBarrierSet.mp hx j).2
    have hyupper :=
      (Problem520.mem_harperPartialSumBarrierSet.mp hy k).2
    have hdrift := abs_partialSum_mul_le_of_relaxed_suffix_guard
      lambda z.1 L hL hlambda hxlower hxupper k
    have hsplit :
        Problem520.harperPathPartialSum
            (fun i ↦ lambda i * z.1 i + z.2 i) k =
          Problem520.harperPathPartialSum
              (fun i ↦ lambda i * z.1 i) k +
            Problem520.harperPathPartialSum z.2 k := by
      unfold Problem520.harperPathPartialSum
      rw [Finset.sum_add_distrib]
    rw [hsplit] at hyupper
    have hdriftLower :
        -(536 * L * ((d + 1 : Nat) : Real)) ≤
          Problem520.harperPathPartialSum
            (fun i ↦ lambda i * z.1 i) k := by
      rw [abs_le] at hdrift
      exact hdrift.1
    linarith



theorem harperRegressedGaussianTwoWalk_relaxedSuffixGuard_probability_le
    {d n : Nat} (hn : 0 < n)
    (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val)
    (hvarianceLower : ∀ i, (1 / 4 : NNReal) ≤ variance i)
    (hvarianceUpper : ∀ i, variance i ≤ (1 / 2 : NNReal))
    (hresidualLower : ∀ i, (1 / 4 : NNReal) ≤ residualVariance i)
    (hresidualUpper : ∀ i, residualVariance i ≤ (1 / 2 : NNReal)) :
    (harperRegressedGaussianTwoWalkMeasure
        variance residualVariance lambda).real
      (harperRelaxedSuffixGuardPathEvent d n ×ˢ
        harperRelaxedSuffixGuardPathEvent d n) ≤
      (4096 * 68 * (536 * L + 68)) *
        (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (n : Real)⁻¹ := by
  let P := Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))
  let Q := Measure.pi
    (fun i : Fin n ↦ gaussianReal 0 (residualVariance i))
  let G := harperRelaxedSuffixGuardPathEvent d n
  let H₁ := Problem520.gaussianWalkSurvivalSet n (64 * (d : Real) + 2)
  let H₂ := Problem520.gaussianWalkSurvivalSet n
    (64 * (d : Real) + 2 + 536 * L * ((d + 1 : Nat) : Real))
  have hGmeas : MeasurableSet G :=
    measurableSet_harperRelaxedSuffixGuardPathEvent d n
  have hpairMeas : MeasurableSet (G ×ˢ G) := hGmeas.prod hGmeas
  have hmap :
      (harperRegressedGaussianTwoWalkMeasure
          variance residualVariance lambda).real (G ×ˢ G) =
        (P.prod Q).real
          (harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G)) := by
    unfold harperRegressedGaussianTwoWalkMeasure
      harperGaussianRegressionSource
    exact map_measureReal_apply
      (measurable_harperGaussianRegressionMap lambda) hpairMeas
  have hsubset :
      harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G) ⊆ H₁ ×ˢ H₂ := by
    simpa only [G, H₁, H₂] using
      preimage_regression_relaxedSuffixGuard_subset_survival_product
        (d := d) lambda L hL hlambda
  have hx₁ : 0 ≤ 64 * (d : Real) + 2 := by positivity
  have hx₂ :
      0 ≤ 64 * (d : Real) + 2 +
        536 * L * ((d + 1 : Nat) : Real) := by positivity
  have hfirst : P.real H₁ ≤
      (64 * 68 * ((d + 1 : Nat) : Real)) / Real.sqrt (n : Real) := by
    have hbase :=
      Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
        n hn variance hx₁ hvarianceLower hvarianceUpper
    have hd0 : 0 ≤ (d : Real) := by positivity
    dsimp only [P, H₁]
    calc
      (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
          (Problem520.gaussianWalkSurvivalSet n (64 * (d : Real) + 2)) ≤
        64 * (64 * (d : Real) + 2 + 2) /
          Real.sqrt (n : Real) := hbase
      _ ≤ (64 * 68 * ((d + 1 : Nat) : Real)) /
          Real.sqrt (n : Real) := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        norm_num only [Nat.cast_add, Nat.cast_one]
        nlinarith
  have hsecond : Q.real H₂ ≤
      (64 * (536 * L + 68) * ((d + 1 : Nat) : Real)) /
        Real.sqrt (n : Real) := by
    have hbase :=
      Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
        n hn residualVariance hx₂ hresidualLower hresidualUpper
    have hd0 : 0 ≤ (d : Real) := by positivity
    dsimp only [Q, H₂]
    calc
      (Measure.pi
          (fun i : Fin n ↦ gaussianReal 0 (residualVariance i))).real
          (Problem520.gaussianWalkSurvivalSet n
            (64 * (d : Real) + 2 +
              536 * L * ((d + 1 : Nat) : Real))) ≤
        64 *
            (64 * (d : Real) + 2 +
              536 * L * ((d + 1 : Nat) : Real) + 2) /
          Real.sqrt (n : Real) := hbase
      _ ≤ (64 * (536 * L + 68) * ((d + 1 : Nat) : Real)) /
          Real.sqrt (n : Real) := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        norm_num only [Nat.cast_add, Nat.cast_one]
        nlinarith
  have hproduct : (P.prod Q).real (H₁ ×ˢ H₂) =
      P.real H₁ * Q.real H₂ := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  change (harperRegressedGaussianTwoWalkMeasure
      variance residualVariance lambda).real (G ×ˢ G) ≤ _
  rw [hmap]
  calc
    (P.prod Q).real
        (harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G)) ≤
      (P.prod Q).real (H₁ ×ˢ H₂) := measureReal_mono hsubset
    _ = P.real H₁ * Q.real H₂ := hproduct
    _ ≤
        ((64 * 68 * ((d + 1 : Nat) : Real)) / Real.sqrt (n : Real)) *
          ((64 * (536 * L + 68) * ((d + 1 : Nat) : Real)) /
            Real.sqrt (n : Real)) :=
      mul_le_mul hfirst hsecond measureReal_nonneg (by positivity)
    _ = (4096 * 68 * (536 * L + 68)) *
        (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (n : Real)⁻¹ := by
      rw [div_mul_div_comm, ← pow_two (Real.sqrt (n : Real)),
        Real.sq_sqrt hnR.le]
      field_simp
      ring


def harperPairedRelaxedSuffixGuardPathEvent
    (d n : Nat) : Set (Fin n → Real × Real) :=
  harperPairPathUnzipCLM n ⁻¹'
    (harperRelaxedSuffixGuardPathEvent d n ×ˢ
      harperRelaxedSuffixGuardPathEvent d n)

theorem measurableSet_harperPairedRelaxedSuffixGuardPathEvent (d n : Nat) :
    MeasurableSet (harperPairedRelaxedSuffixGuardPathEvent d n) := by
  exact ((measurableSet_harperRelaxedSuffixGuardPathEvent d n).prod
    (measurableSet_harperRelaxedSuffixGuardPathEvent d n)).preimage
      (harperPairPathUnzipCLM n).measurable



theorem pi_harperTwoHeightGaussianLaw_relaxedSuffixGuard_probability_le
    {d n y : Nat} (hn : 0 < n)
    (S : Fin n → Finset (Problem520.HarperPrimeIndex y))
    (t s : Real)
    (ha : ∀ i,
      0 < harperTwoHeightBlockCoordinateCovariance y (S i) t s t t)
    (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |harperTwoHeightRegressionCoefficient y (S i) t s| ≤
        L * (1 / 2 : Real) ^ i.val)
    (hvarianceLower : ∀ i,
      (1 / 4 : NNReal) ≤
        harperTwoHeightCoordinateVarianceNNReal y (S i) t s t)
    (hvarianceUpper : ∀ i,
      harperTwoHeightCoordinateVarianceNNReal y (S i) t s t ≤
        (1 / 2 : NNReal))
    (hresidualLower : ∀ i,
      (1 / 4 : NNReal) ≤
        harperTwoHeightRegressionResidualVarianceNNReal
          y (S i) t s (ha i))
    (hresidualUpper : ∀ i,
      harperTwoHeightRegressionResidualVarianceNNReal
          y (S i) t s (ha i) ≤ (1 / 2 : NNReal)) :
    (Measure.pi (fun i ↦ harperTwoHeightGaussianLaw y (S i) t s)).real
        (harperPairedRelaxedSuffixGuardPathEvent d n) ≤
      (4096 * 68 * (536 * L + 68)) *
        (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (n : Real)⁻¹ := by
  rw [pi_harperTwoHeightGaussianLaw_eq_map_regressed S t s ha]
  rw [map_measureReal_apply (harperPairPathZipCLM n).measurable
    (measurableSet_harperPairedRelaxedSuffixGuardPathEvent d n)]
  have hpre :
      harperPairPathZipCLM n ⁻¹'
          harperPairedRelaxedSuffixGuardPathEvent d n =
        harperRelaxedSuffixGuardPathEvent d n ×ˢ
          harperRelaxedSuffixGuardPathEvent d n := by
    ext z
    simp [harperPairedRelaxedSuffixGuardPathEvent]
  rw [hpre]
  exact harperRegressedGaussianTwoWalk_relaxedSuffixGuard_probability_le
    hn
    (fun i ↦ harperTwoHeightCoordinateVarianceNNReal y (S i) t s t)
    (fun i ↦ harperTwoHeightRegressionResidualVarianceNNReal
      y (S i) t s (ha i))
    (fun i ↦ harperTwoHeightRegressionCoefficient y (S i) t s)
    L hL hlambda hvarianceLower hvarianceUpper
      hresidualLower hresidualUpper



theorem harperPairedRelaxedPartialSumBarrierSet_subset_suffixGuard
    {d n : Nat} (lower upper : Fin n → Real)
    (hlower : ∀ k,
      -64 * ((d + k.val + 1 : Nat) : Real) - 2 ≤ lower k)
    (hupper : ∀ k, upper k ≤ 64 * (d : Real) + 1) :
    harperPairedRelaxedPartialSumBarrierSet lower upper ⊆
      harperPairedRelaxedSuffixGuardPathEvent d n := by
  intro x hx
  have hxPair :
      (fun k ↦ (x k).1) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) ∧
        (fun k ↦ (x k).2) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) := hx
  change
    (fun k ↦ (x k).1) ∈ harperRelaxedSuffixGuardPathEvent d n ∧
      (fun k ↦ (x k).2) ∈ harperRelaxedSuffixGuardPathEvent d n
  constructor
  · unfold harperRelaxedSuffixGuardPathEvent
    rw [Problem520.mem_harperPartialSumBarrierSet]
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k
    exact ⟨by linarith [hlower k], by linarith [hupper k]⟩
  · unfold harperRelaxedSuffixGuardPathEvent
    rw [Problem520.mem_harperPartialSumBarrierSet]
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k
    exact ⟨by linarith [hlower k], by linarith [hupper k]⟩





theorem exists_harperScheduledCorrelatedGaussian_relaxedSuffixGuard_le :
    ∃ L > 0, ∃ J : Nat,
      ∀ shell start d m y : Nat, 0 < m →
        J + (shell + 1) ≤ start →
        Problem520.harperBlockEndpoint (start + m) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (shell + 1) < |t - s| →
                (Measure.pi (fun i : Fin m ↦
                  harperTwoHeightGaussianLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) t s)).real
                    (harperPairedRelaxedSuffixGuardPathEvent d m) ≤
                  (4096 * 68 * (536 * L + 68)) *
                    (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                      (m : Real)⁻¹ := by
  obtain ⟨c, hc, C, hC, Jcov, hcov⟩ :=
    exists_harperTwoHeightScheduledCovariance_postCoherence_geometric
  obtain ⟨Jsmall, hsmall⟩ :=
    exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
      (by norm_num : (0 : Real) < 1 / 8)
  obtain ⟨Jvar, hvar⟩ :=
    exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths
  obtain ⟨c', hc', C', hC', Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1
    (eventually_harperScheduledThetaEnvelope_le_geometric hc hC.le)
  let J := max Jsmall (max Jcov (max Jvar (max Jerr Jtheta)))
  let K : Real := 395 + 7 * C
  let L : Real := 3 * K
  have hK : 0 < K := by
    dsimp only [K]
    nlinarith
  have hL : 0 < L := by
    dsimp only [L]
    positivity
  refine ⟨L, hL, J, ?_⟩
  intro shell start d m y hm hstart hy t ht s hs hsep
  let S : Fin m → Finset (Problem520.HarperPrimeIndex y) :=
    fun i ↦ Problem520.harperScheduledPrimeBlock y (start + i.val)
  have hblock (i : Fin m) :
      let j := start + i.val
      let a := harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s t t
      let b := harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s s s
      let q := harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s t s
      (1 / 3 : Real) < a ∧ a < 3 / 8 ∧
        (1 / 3 : Real) < b ∧ b < 3 / 8 ∧
          |q| ≤ K * (1 / 2 : Real) ^ i.val ∧
            |q| ≤ (1 / 8 : Real) := by
    dsimp only
    let j := start + i.val
    have hjEnd : j + 1 ≤ start + m := by
      dsimp only [j]
      omega
    have hyj : Problem520.harperBlockEndpoint (j + 1) ≤ y :=
      (Problem520.monotone_harperBlockEndpoint hjEnd).trans hy
    have hJcov : Jcov + (shell + 1) ≤ j := by
      dsimp only [j, J] at hstart ⊢
      have : Jcov ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        (le_max_left Jcov _).trans (le_max_right Jsmall _)
      omega
    have hJsmall : Jsmall + (shell + 1) ≤ j := by
      dsimp only [j, J] at hstart ⊢
      have : Jsmall ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        le_max_left _ _
      omega
    have hJvar : Jvar ≤ j := by
      dsimp only [j, J] at hstart ⊢
      have : Jvar ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        ((le_max_left Jvar _).trans (le_max_right Jcov _)).trans
          (le_max_right Jsmall _)
      omega
    have hJerr : Jerr ≤ j := by
      dsimp only [j, J] at hstart ⊢
      have : Jerr ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        (((le_max_left Jerr Jtheta).trans (le_max_right Jvar _)).trans
          (le_max_right Jcov _)).trans (le_max_right Jsmall _)
      omega
    have hJtheta : Jtheta ≤ j := by
      dsimp only [j, J] at hstart ⊢
      have : Jtheta ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        (((le_max_right Jerr Jtheta).trans (le_max_right Jvar _)).trans
          (le_max_right Jcov _)).trans (le_max_right Jsmall _)
      omega
    have hvarj := hvar j hJvar y hyj t ht s hs
    have htt := hvarj t ht
    have hss := hvarj s hs
    have hcovj := hcov shell j y hJcov hyj t ht s hs hsep
    have hsmallj := (hsmall shell j y hJsmall hyj t ht s hs hsep).le
    have hthetaJ := htheta j hJtheta
    have hsquareMass : Problem520.harperScheduledSquareMass y j ≤
        Problem520.harperScheduledSquareEnvelope j :=
      (herr j hJerr y hyj).2.2
    have hpDiff :
        (1 / 2 : Real) ^ (j - (shell + 1)) ≤
          (1 / 2 : Real) ^ i.val := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp only [j]
      omega
    have hpSum :
        (1 / 2 : Real) ^ (j - 1) ≤
          (1 / 2 : Real) ^ i.val := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp only [j]
      omega
    have hpJ :
        (1 / 2 : Real) ^ j ≤ (1 / 2 : Real) ^ i.val := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp only [j]
      omega
    have hthetaI : Problem520.harperScheduledThetaEnvelope c C j ≤
        (C + 1) * (1 / 2 : Real) ^ i.val := by
      exact hthetaJ.trans (mul_le_mul_of_nonneg_left hpJ (by linarith))
    have hsquareI : Problem520.harperScheduledSquareMass y j ≤
        (3 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
      calc
        Problem520.harperScheduledSquareMass y j ≤
            Problem520.harperScheduledSquareEnvelope j := hsquareMass
        _ ≤ (3 / 2 : Real) * (1 / 2 : Real) ^ j :=
          harperScheduledSquareEnvelope_le_threeHalves_geometric j
        _ ≤ (3 / 2 : Real) * (1 / 2 : Real) ^ i.val :=
          mul_le_mul_of_nonneg_left hpJ (by norm_num)
    have hq :
        |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
          K * (1 / 2 : Real) ^ i.val := by
      calc
        |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
          2 * (1 / 2 : Real) ^ (j - (shell + 1)) +
            2 * (1 / 2 : Real) ^ (j - 1) +
            7 * Problem520.harperScheduledThetaEnvelope c C j +
            256 * Problem520.harperScheduledSquareMass y j := hcovj
        _ ≤ 2 * (1 / 2 : Real) ^ i.val +
            2 * (1 / 2 : Real) ^ i.val +
            7 * ((C + 1) * (1 / 2 : Real) ^ i.val) +
            256 * ((3 / 2 : Real) * (1 / 2 : Real) ^ i.val) :=
          (add_le_add) (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hpDiff (by norm_num))
            (mul_le_mul_of_nonneg_left hpSum (by norm_num)))
            (mul_le_mul_of_nonneg_left hthetaI (by norm_num)))
            (mul_le_mul_of_nonneg_left hsquareI (by norm_num))
        _ = K * (1 / 2 : Real) ^ i.val := by
          dsimp only [K]
          ring
    exact ⟨htt.1, htt.2, hss.1, hss.2, hq, hsmallj⟩
  have ha : ∀ i,
      0 < harperTwoHeightBlockCoordinateCovariance y (S i) t s t t := by
    intro i
    exact lt_trans (by norm_num) (hblock i).1
  apply pi_harperTwoHeightGaussianLaw_relaxedSuffixGuard_probability_le
    (d := d) hm S t s ha L hL.le
  · intro i
    have hb := hblock i
    unfold harperTwoHeightRegressionCoefficient
    have hraw := abs_regressionCoefficient_le_three_mul
      hb.1.le (mul_nonneg hK.le (by positivity)) hb.2.2.2.2.1
    dsimp only [S] at hraw ⊢
    calc
      |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y
              (start + i.val)) t s t s /
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y
              (start + i.val)) t s t t| ≤
        3 * (K * (1 / 2 : Real) ^ i.val) := hraw
      _ = L * (1 / 2 : Real) ^ i.val := by
        dsimp only [L]
        ring
  · intro i
    exact_mod_cast (show (1 / 4 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y (S i) t s t t by
        linarith [(hblock i).1])
  · intro i
    exact_mod_cast (show
      harperTwoHeightBlockCoordinateCovariance y (S i) t s t t ≤
        (1 / 2 : Real) by linarith [(hblock i).2.1])
  · intro i
    have hb := hblock i
    have hres := regressionResidualVariance_quarter_half
      hb.1.le hb.2.1.le hb.2.2.1.le hb.2.2.2.1.le
      hb.2.2.2.2.2
    exact_mod_cast hres.1
  · intro i
    have hb := hblock i
    have hres := regressionResidualVariance_quarter_half
      hb.1.le hb.2.1.le hb.2.2.1.le hb.2.2.2.1.le
      hb.2.2.2.2.2
    exact_mod_cast hres.2





theorem exists_harperScheduledRelativeDrift_geometric_half :
    ∃ J : Nat, ∀ shell baseStart d m y : Nat,
      J ≤ baseStart → shell + 1 ≤ d →
      Problem520.harperBlockEndpoint (baseStart + d + m) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ i : Fin m,
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (baseStart + d + i.val)) t s t t| ≤
                    (1 / 2 : Real) * (1 / 2 : Real) ^ i.val ∧
                  |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (baseStart + d + i.val)) t s s s| ≤
                    (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
  obtain ⟨c, hc, C, hC, Jcov, hcov⟩ :=
    exists_harperTwoHeightScheduledCovariance_postCoherence_geometric
  obtain ⟨c', hc', C', hC', Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1
    (eventually_harperScheduledThetaEnvelope_le_geometric hc hC.le)
  let K : Real := 395 + 7 * C
  let A : Real := 864 + 2 * K
  have hK : 0 < K := by
    dsimp only [K]
    nlinarith
  have hA : 0 < A := by
    dsimp only [A]
    positivity
  have hhalfTendsto : Tendsto (fun j : Nat ↦ (1 / 2 : Real) ^ j)
      atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hscaleTendsto : Tendsto
      (fun j : Nat ↦ A * (1 / 2 : Real) ^ j) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hhalfTendsto
  have hscaleEventually : ∀ᶠ j : Nat in atTop,
      A * (1 / 2 : Real) ^ j ≤ (1 / 2 : Real) := by
    filter_upwards
      [(tendsto_order.mp hscaleTendsto).2 (1 / 2 : Real) (by norm_num)]
      with j hj
    exact hj.le
  obtain ⟨Jscale, hscale⟩ := Filter.eventually_atTop.1 hscaleEventually
  let J := max Jcov (max Jerr (max Jtheta Jscale))
  refine ⟨J, ?_⟩
  intro shell baseStart d m y hstart hd hy t ht s hs hsep i
  let j := baseStart + d + i.val
  have hjEnd : j + 1 ≤ baseStart + d + m := by
    dsimp only [j]
    omega
  have hyj : Problem520.harperBlockEndpoint (j + 1) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint hjEnd).trans hy
  have hJcov : Jcov + (shell + 1) ≤ j := by
    dsimp only [j, J] at hstart ⊢
    have : Jcov ≤ max Jcov (max Jerr (max Jtheta Jscale)) :=
      le_max_left _ _
    omega
  have hJerr : Jerr ≤ j := by
    dsimp only [j, J] at hstart ⊢
    have : Jerr ≤ max Jcov (max Jerr (max Jtheta Jscale)) :=
      (le_max_left Jerr _).trans (le_max_right Jcov _)
    omega
  have hJtheta : Jtheta ≤ j := by
    dsimp only [j, J] at hstart ⊢
    have : Jtheta ≤ max Jcov (max Jerr (max Jtheta Jscale)) :=
      ((le_max_left Jtheta Jscale).trans (le_max_right Jerr _)).trans
        (le_max_right Jcov _)
    omega
  have hJscale : Jscale ≤ baseStart := by
    dsimp only [J] at hstart
    have : Jscale ≤ max Jcov (max Jerr (max Jtheta Jscale)) :=
      ((le_max_right Jtheta Jscale).trans (le_max_right Jerr _)).trans
        (le_max_right Jcov _)
    exact this.trans hstart
  have hscaleBase := hscale baseStart hJscale
  have hthetaJ := htheta j hJtheta
  have hsquareMass : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j :=
    (herr j hJerr y hyj).2.2
  have hpDiff :
      (1 / 2 : Real) ^ (j - (shell + 1)) ≤
        (1 / 2 : Real) ^ (baseStart + i.val) := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    dsimp only [j]
    omega
  have hpSum :
      (1 / 2 : Real) ^ (j - 1) ≤
        (1 / 2 : Real) ^ (baseStart + i.val) := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    dsimp only [j]
    omega
  have hpJ :
      (1 / 2 : Real) ^ j ≤
        (1 / 2 : Real) ^ (baseStart + i.val) := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    dsimp only [j]
    omega
  have hthetaI : Problem520.harperScheduledThetaEnvelope c C j ≤
      (C + 1) * (1 / 2 : Real) ^ (baseStart + i.val) := by
    exact hthetaJ.trans (mul_le_mul_of_nonneg_left hpJ (by linarith))
  have hsquareI : Problem520.harperScheduledSquareMass y j ≤
      (3 / 2 : Real) * (1 / 2 : Real) ^ (baseStart + i.val) := by
    calc
      Problem520.harperScheduledSquareMass y j ≤
          Problem520.harperScheduledSquareEnvelope j := hsquareMass
      _ ≤ (3 / 2 : Real) * (1 / 2 : Real) ^ j :=
        harperScheduledSquareEnvelope_le_threeHalves_geometric j
      _ ≤ (3 / 2 : Real) *
          (1 / 2 : Real) ^ (baseStart + i.val) :=
        mul_le_mul_of_nonneg_left hpJ (by norm_num)
  have hone (a b : Real) (haBand : a ∈ harperLowerVerticalBand)
      (hbBand : b ∈ harperLowerVerticalBand)
      (hsepAB : (1 / 2 : Real) ^ (shell + 1) < |a - b|) :
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y j) a b a a| ≤
        (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
    have hcovj := hcov shell j y hJcov hyj a haBand b hbBand hsepAB
    have hq :
        |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) a b a b| ≤
          K * (1 / 2 : Real) ^ (baseStart + i.val) := by
      calc
        |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) a b a b| ≤
          2 * (1 / 2 : Real) ^ (j - (shell + 1)) +
            2 * (1 / 2 : Real) ^ (j - 1) +
            7 * Problem520.harperScheduledThetaEnvelope c C j +
            256 * Problem520.harperScheduledSquareMass y j := hcovj
        _ ≤ 2 * (1 / 2 : Real) ^ (baseStart + i.val) +
            2 * (1 / 2 : Real) ^ (baseStart + i.val) +
            7 * ((C + 1) *
              (1 / 2 : Real) ^ (baseStart + i.val)) +
            256 * ((3 / 2 : Real) *
              (1 / 2 : Real) ^ (baseStart + i.val)) :=
          (add_le_add) (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hpDiff (by norm_num))
            (mul_le_mul_of_nonneg_left hpSum (by norm_num)))
            (mul_le_mul_of_nonneg_left hthetaI (by norm_num)))
            (mul_le_mul_of_nonneg_left hsquareI (by norm_num))
        _ = K * (1 / 2 : Real) ^ (baseStart + i.val) := by
          dsimp only [K]
          ring
    have hcompare :=
      abs_harperTwoHeightScheduledCenteredBlockDrift_sub_two_covariance_le
        y j a b
    have htri :
        |harperTwoHeightCenteredBlockDrift y
            (Problem520.harperScheduledPrimeBlock y j) a b a| ≤
          576 * Problem520.harperScheduledSquareMass y j +
            2 * |harperTwoHeightBlockCoordinateCovariance y
              (Problem520.harperScheduledPrimeBlock y j) a b a b| := by
      calc
        |harperTwoHeightCenteredBlockDrift y
            (Problem520.harperScheduledPrimeBlock y j) a b a| =
          |(harperTwoHeightCenteredBlockDrift y
              (Problem520.harperScheduledPrimeBlock y j) a b a -
                2 * harperTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) a b a b) +
              2 * harperTwoHeightBlockCoordinateCovariance y
                (Problem520.harperScheduledPrimeBlock y j) a b a b| := by
            congr 1
            ring
        _ ≤
          |harperTwoHeightCenteredBlockDrift y
              (Problem520.harperScheduledPrimeBlock y j) a b a -
                2 * harperTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) a b a b| +
            |2 * harperTwoHeightBlockCoordinateCovariance y
              (Problem520.harperScheduledPrimeBlock y j) a b a b| :=
          abs_add_le _ _
        _ ≤ 576 * Problem520.harperScheduledSquareMass y j +
            2 * |harperTwoHeightBlockCoordinateCovariance y
              (Problem520.harperScheduledPrimeBlock y j) a b a b| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)]
          exact add_le_add hcompare le_rfl
    rw [harperTwoHeightRelativeBlockDrift_first]
    calc
      |harperTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y j) a b a| ≤
        576 * Problem520.harperScheduledSquareMass y j +
          2 * |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) a b a b| := htri
      _ ≤ A * (1 / 2 : Real) ^ (baseStart + i.val) := by
        calc
          576 * Problem520.harperScheduledSquareMass y j +
              2 * |harperTwoHeightBlockCoordinateCovariance y
                (Problem520.harperScheduledPrimeBlock y j) a b a b| ≤
            576 * ((3 / 2 : Real) *
                (1 / 2 : Real) ^ (baseStart + i.val)) +
              2 * (K *
                (1 / 2 : Real) ^ (baseStart + i.val)) :=
              (add_le_add) (mul_le_mul_of_nonneg_left hsquareI (by norm_num))
                (mul_le_mul_of_nonneg_left hq (by norm_num))
          _ = A * (1 / 2 : Real) ^ (baseStart + i.val) := by
            dsimp only [A]
            ring
      _ = (A * (1 / 2 : Real) ^ baseStart) *
          (1 / 2 : Real) ^ i.val := by rw [pow_add]; ring
      _ ≤ (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
        exact mul_le_mul_of_nonneg_right hscaleBase (by positivity)
  constructor
  · exact hone t s ht hs hsep
  · have hsepSwap :
        (1 / 2 : Real) ^ (shell + 1) < |s - t| := by
      simpa only [abs_sub_comm] using hsep
    have hraw := hone s t hs ht hsepSwap
    rw [harperTwoHeightRelativeBlockDrift_first] at hraw
    rw [harperTwoHeightRelativeBlockDrift_second]
    exact hraw



theorem cumulative_harperScheduledRelativeDrift_le_one
    {baseStart d m y : Nat} {t s : Real}
    (hpoint : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s t t| ≤
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val ∧
        |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s s s| ≤
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val) :
    ∀ k : Fin m,
      |∑ i ∈ Finset.Iic k,
        (harperTwoHeightBallotBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s).1| ≤ 1 ∧
      |∑ i ∈ Finset.Iic k,
        (harperTwoHeightBallotBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s).2| ≤ 1 := by
  intro k
  have hsum :
      (∑ i ∈ Finset.Iic k,
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val) ≤ 1 := by
    calc
      (∑ i ∈ Finset.Iic k,
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val) ≤
        ∑ i : Fin m, (1 / 2 : Real) * (1 / 2 : Real) ^ i.val :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (by intro i hi hnot; positivity)
      _ = (1 / 2 : Real) *
          ∑ i : Fin m, (1 / 2 : Real) ^ (0 + i.val) := by
        simp only [zero_add]
        rw [Finset.mul_sum]
      _ ≤ (1 / 2 : Real) * (2 * (1 / 2 : Real) ^ 0) := by
        exact mul_le_mul_of_nonneg_left
          (sum_fin_half_pow_shift_le 0 m) (by norm_num)
      _ = 1 := by norm_num
  constructor
  · calc
      |∑ i ∈ Finset.Iic k,
          (harperTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s).1| ≤
        ∑ i ∈ Finset.Iic k,
          |(harperTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s).1| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
        gcongr with i hi
        exact (hpoint i).1
      _ ≤ 1 := hsum
  · calc
      |∑ i ∈ Finset.Iic k,
          (harperTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s).2| ≤
        ∑ i ∈ Finset.Iic k,
          |(harperTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s).2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
        gcongr with i hi
        exact (hpoint i).2
      _ ≤ 1 := hsum




theorem abs_coordinates_le_of_mem_harperPairedRelaxedSuffix_logBallot
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (x : Fin m → Real × Real)
    (hx : x ∈ harperPairedRelaxedPartialSumBarrierSet
      (harperPairedSuffixLower
        (harper1144LogBallotLowerBarrier start (d + m)) u)
      (harperPairedSuffixUpper
        (harper1144LogBallotUpperBarrier (d + m)) u))
    (i : Fin m) :
    |(x i).1| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 ∧
      |(x i).2| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 := by
  let lower := harperPairedSuffixLower
    (harper1144LogBallotLowerBarrier start (d + m)) u
  let upper := harperPairedSuffixUpper
    (harper1144LogBallotUpperBarrier (d + m)) u
  have hxPair :
      (fun k ↦ (x k).1) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) ∧
        (fun k ↦ (x k).2) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) := hx
  have hlower (k : Fin m) :
      -64 * ((d + k.val + 1 : Nat) : Real) - 3 ≤ lower k - 1 := by
    linarith
      [neg_sixtyFour_mul_suffixElapsed_sub_one_le_harperPairedSuffixLower_logBallot
        hd u v hfull k]
  have hupper (k : Fin m) :
      upper k + 1 ≤ 64 * (d : Real) + 2 := by
    linarith [harperPairedSuffixUpper_logBallot_le hd u v hfull k]
  constructor
  · apply abs_coordinate_le_of_relaxed_suffix_partialSum_guard
      (fun k ↦ (x k).1)
    · intro k
      exact (hlower k).trans
        (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k).1
    · intro k
      exact (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k).2.trans
        (hupper k)
  · apply abs_coordinate_le_of_relaxed_suffix_partialSum_guard
      (fun k ↦ (x k).2)
    · intro k
      exact (hlower k).trans
        (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k).1
    · intro k
      exact (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k).2.trans
        (hupper k)

private theorem scheduled_moderate_relaxed_suffix_nat_bound (i : Nat) :
    (4096 * (i + 1) + 272) ^ 2 ≤ 2 ^ (31 + i) := by
  by_cases hi : i < 2
  · interval_cases i <;> norm_num
  · have hi2 : 2 ≤ i := by omega
    induction i, hi2 using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
        have hgrowth :
            (4096 * (i + 1 + 1) + 272) ^ 2 ≤
              2 * (4096 * (i + 1) + 272) ^ 2 := by
          nlinarith
        calc
          (4096 * (i + 1 + 1) + 272) ^ 2 ≤
              2 * (4096 * (i + 1) + 272) ^ 2 := hgrowth
          _ ≤ 2 * 2 ^ (31 + i) := Nat.mul_le_mul_left 2 (ih (by omega))
          _ = 2 ^ (31 + (i + 1)) := by
            rw [show 31 + (i + 1) = (31 + i) + 1 by omega, pow_succ]
            omega

theorem harperScheduled_relaxedSuffixEnvelope_le_moderateWindow
    {baseStart : Nat} (hstart : 31 ≤ baseStart) (i : Nat) :
    256 * (((i + 1 : Nat) : Real)) + 17 ≤
      (1 / 16 : Real) *
        Real.sqrt (((2 ^ (baseStart + i) : Nat) : Real)) := by
  have hnatBase := scheduled_moderate_relaxed_suffix_nat_bound i
  have hexponent : 31 + i ≤ baseStart + i := by omega
  have hnatPow : 2 ^ (31 + i) ≤ 2 ^ (baseStart + i) :=
    Nat.pow_le_pow_right (by norm_num) hexponent
  have hnat : (4096 * (i + 1) + 272) ^ 2 ≤ 2 ^ (baseStart + i) :=
    hnatBase.trans hnatPow
  have hreal :
      ((4096 * (i + 1) + 272 : Nat) : Real) ^ 2 ≤
        ((2 ^ (baseStart + i) : Nat) : Real) := by exact_mod_cast hnat
  have hsqrt :
      (16 : Real) * (256 * (((i + 1 : Nat) : Real)) + 17) ≤
        Real.sqrt (((2 ^ (baseStart + i) : Nat) : Real)) := by
    apply Real.le_sqrt_of_sq_le
    convert hreal using 1 <;> push_cast <;> ring
  nlinarith




theorem exists_harperScheduledTwoHeightCenteredLogBallotSuffix_probability_le :
    ∃ L > 0, ∃ J : Nat,
      ∀ shell baseStart d m y : Nat, 0 < m →
        J ≤ baseStart → shell + 1 ≤ d →
        Problem520.harperBlockEndpoint (baseStart + d + m) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (shell + 1) < |t - s| →
                ∀ u : Fin d → Real × Real,
                  ∀ v : Fin m → Real × Real,
                    Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
                      (harper1144LogBallotLowerBarrier baseStart (d + m))
                      (harper1144LogBallotUpperBarrier (d + m)) →
                    let lower := harperPairedSuffixLower
                      (harper1144LogBallotLowerBarrier baseStart (d + m)) u
                    let upper := harperPairedSuffixUpper
                      (harper1144LogBallotUpperBarrier (d + m)) u
                    (Measure.pi (fun i : Fin m ↦
                      harperTwoHeightPrimeBlockVectorLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (baseStart + d + i.val)) t s)).real
                        (harperPairedPartialSumBarrierSet lower upper) ≤
                      4 * Real.exp 4 *
                        ((4096 * 68 * (536 * L + 68)) *
                          (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                            (m : Real)⁻¹) := by
  obtain ⟨Jshift, hshift⟩ :=
    exists_harperScheduledTwoHeightCenteredLogBallotSuffix_le_gaussianRelaxed
  obtain ⟨L, hL, Jgauss, hgauss⟩ :=
    exists_harperScheduledCorrelatedGaussian_relaxedSuffixGuard_le
  let J := max Jshift Jgauss
  refine ⟨L, hL, J, ?_⟩
  intro shell baseStart d m y hm hstart hd hy t ht s hs hsep u v hfull
  dsimp only
  have hdPos : 0 < d := by omega
  have hshiftStart : Jshift ≤ baseStart :=
    (le_max_left Jshift Jgauss).trans hstart
  have hgaussStart : Jgauss + (shell + 1) ≤ baseStart + d := by
    have : Jgauss ≤ baseStart :=
      (le_max_right Jshift Jgauss).trans hstart
    omega
  let lower := harperPairedSuffixLower
    (harper1144LogBallotLowerBarrier baseStart (d + m)) u
  let upper := harperPairedSuffixUpper
    (harper1144LogBallotUpperBarrier (d + m)) u
  let G : Measure (Fin m → Real × Real) :=
    Measure.pi (fun i : Fin m ↦
      harperTwoHeightGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y
          (baseStart + d + i.val)) t s)
  have hcompare := hshift shell baseStart d m y hshiftStart hd hy
    t ht s hs hsep u v hfull
  have hlower (k : Fin m) :
      -64 * ((d + k.val + 1 : Nat) : Real) - 2 ≤ lower k := by
    linarith
      [neg_sixtyFour_mul_suffixElapsed_sub_one_le_harperPairedSuffixLower_logBallot
        hdPos u v hfull k]
  have hupper (k : Fin m) : upper k ≤ 64 * (d : Real) + 1 := by
    linarith [harperPairedSuffixUpper_logBallot_le hdPos u v hfull k]
  have hsubset :
      harperPairedRelaxedPartialSumBarrierSet lower upper ⊆
        harperPairedRelaxedSuffixGuardPathEvent d m :=
    harperPairedRelaxedPartialSumBarrierSet_subset_suffixGuard
      lower upper hlower hupper
  have hmono :
      G.real (harperPairedRelaxedPartialSumBarrierSet lower upper) ≤
        G.real (harperPairedRelaxedSuffixGuardPathEvent d m) :=
    measureReal_mono hsubset
  have hgaussBound := hgauss shell (baseStart + d) d m y hm
    hgaussStart (by simpa only [add_assoc] using hy)
    t ht s hs hsep
  dsimp only [lower, upper, G] at hcompare hmono ⊢
  calc
    (Measure.pi (fun i : Fin m ↦
        harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet
          (harperPairedSuffixLower
            (harper1144LogBallotLowerBarrier baseStart (d + m)) u)
          (harperPairedSuffixUpper
            (harper1144LogBallotUpperBarrier (d + m)) u)) ≤
      4 * Real.exp 4 *
        (Measure.pi (fun i : Fin m ↦
          harperTwoHeightGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s)).real
          (harperPairedRelaxedPartialSumBarrierSet
            (harperPairedSuffixLower
              (harper1144LogBallotLowerBarrier baseStart (d + m)) u)
            (harperPairedSuffixUpper
              (harper1144LogBallotUpperBarrier (d + m)) u)) := hcompare
    _ ≤ 4 * Real.exp 4 *
        (Measure.pi (fun i : Fin m ↦
          harperTwoHeightGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s)).real
          (harperPairedRelaxedSuffixGuardPathEvent d m) := by
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ 4 * Real.exp 4 *
        ((4096 * 68 * (536 * L + 68)) *
          (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
      exact mul_le_mul_of_nonneg_left hgaussBound (by positivity)





theorem exists_harperScheduledTwoHeightLogBallotSuffix_natural_le :
    ∃ L > 0, ∃ J : Nat,
      ∀ shell baseStart d m y : Nat, 0 < m →
        J ≤ baseStart → shell + 1 ≤ d →
        Problem520.harperBlockEndpoint (baseStart + d + m) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (shell + 1) < |t - s| →
                ∀ u : Fin d → Real × Real,
                  ∀ v : Fin m → Real × Real,
                    Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
                      (harper1144LogBallotLowerBarrier baseStart (d + m))
                      (harper1144LogBallotUpperBarrier (d + m)) →
                    let lower := harperPairedSuffixLower
                      (harper1144LogBallotLowerBarrier baseStart (d + m)) u
                    let upper := harperPairedSuffixUpper
                      (harper1144LogBallotUpperBarrier (d + m)) u
                    (Measure.pi (fun i : Fin m ↦
                      harperTwoHeightBallotBlockLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (baseStart + d + i.val)) t s)).real
                        (harperPairedPartialSumBarrierSet lower upper) ≤
                      4 * Real.exp 4 *
                        ((4096 * 68 * (536 * L + 68)) *
                          (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                            (m : Real)⁻¹) := by
  obtain ⟨Jpath, hpath⟩ :=
    exists_harperScheduledTwoHeightPairedBarrier_le_gaussianRelaxed
  obtain ⟨L, hL, Jgauss, hgauss⟩ :=
    exists_harperScheduledCorrelatedGaussian_relaxedSuffixGuard_le
  obtain ⟨Jdrift, hdrift⟩ :=
    exists_harperScheduledRelativeDrift_geometric_half
  let J := max 31 (max Jpath (max Jgauss Jdrift))
  refine ⟨L, hL, J, ?_⟩
  intro shell baseStart d m y hm hstart hd hy t ht s hs hsep u v hfull
  dsimp only
  have hdPos : 0 < d := by omega
  have hbaseThirtyOne : 31 ≤ baseStart :=
    (le_max_left 31 (max Jpath (max Jgauss Jdrift))).trans hstart
  have hJpath : Jpath + (shell + 1) ≤ baseStart + d := by
    have : Jpath ≤ baseStart := by
      have hle : Jpath ≤ max 31 (max Jpath (max Jgauss Jdrift)) :=
        (le_max_left Jpath (max Jgauss Jdrift)).trans
          (le_max_right 31 _)
      exact hle.trans hstart
    omega
  have hJgauss : Jgauss + (shell + 1) ≤ baseStart + d := by
    have : Jgauss ≤ baseStart := by
      have hle : Jgauss ≤ max 31 (max Jpath (max Jgauss Jdrift)) :=
        ((le_max_left Jgauss Jdrift).trans (le_max_right Jpath _)).trans
          (le_max_right 31 _)
      exact hle.trans hstart
    omega
  have hJdrift : Jdrift ≤ baseStart := by
    have hle : Jdrift ≤ max 31 (max Jpath (max Jgauss Jdrift)) :=
      ((le_max_right Jgauss Jdrift).trans (le_max_right Jpath _)).trans
        (le_max_right 31 _)
    exact hle.trans hstart
  let lower := harperPairedSuffixLower
    (harper1144LogBallotLowerBarrier baseStart (d + m)) u
  let upper := harperPairedSuffixUpper
    (harper1144LogBallotUpperBarrier (d + m)) u
  let lower₁ : Fin m → Real := fun k ↦ lower k - 1
  let upper₁ : Fin m → Real := fun k ↦ upper k + 1
  let R : Fin m → Real := fun i ↦
    128 * ((d + i.val + 1 : Nat) : Real) + 6
  let G : Fin m → Measure (Real × Real) := fun i ↦
    harperTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y
        (baseStart + d + i.val)) t s
  let drift : Fin m → Real × Real := fun i ↦
    harperTwoHeightBallotBlockDrift y
      (Problem520.harperScheduledPrimeBlock y
        (baseStart + d + i.val)) t s
  let Ggauss : Measure (Fin m → Real × Real) :=
    Measure.pi (fun i : Fin m ↦
      harperTwoHeightGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y
          (baseStart + d + i.val)) t s)
  have hdriftPoint := hdrift shell baseStart d m y hJdrift hd hy
    t ht s hs hsep
  have hdriftPrefix := cumulative_harperScheduledRelativeDrift_le_one
    hdriftPoint
  have hremoveRaw := pi_translated_pairedBarrier_real_le_relaxed
    G drift lower upper 1
    (fun k ↦ (hdriftPrefix k).1) (fun k ↦ (hdriftPrefix k).2)
  have hlaw :
      (fun i : Fin m ↦
        harperTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s) =
      fun i : Fin m ↦
        Measure.map (harperPairTranslate (drift i)) (G i) := by
    funext i
    dsimp only [drift, G]
    exact harperTwoHeightBallotBlockLaw_eq_translate y
      (Problem520.harperScheduledPrimeBlock y
        (baseStart + d + i.val)) t s
  have hremove :
      (Measure.pi (fun i : Fin m ↦
        harperTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s)).real
          (harperPairedPartialSumBarrierSet lower upper) ≤
        (Measure.pi G).real
          (harperPairedPartialSumBarrierSet lower₁ upper₁) := by
    rw [hlaw]
    simpa only [lower₁, upper₁] using hremoveRaw
  have hcoordinate :
      ∀ x ∈ harperPairedPartialSumBarrierSet lower₁ upper₁,
        ∀ i, |(x i).1| ≤ R i ∧ |(x i).2| ≤ R i := by
    intro x hx i
    have hxRelaxed : x ∈
        harperPairedRelaxedPartialSumBarrierSet lower upper := by
      simpa only [harperPairedRelaxedPartialSumBarrierSet, lower₁, upper₁]
        using hx
    simpa only [lower, upper, R] using
      abs_coordinates_le_of_mem_harperPairedRelaxedSuffix_logBallot
        hdPos u v hfull x hxRelaxed i
  have hmoderate : ∀ i, 2 * R i + 5 ≤
      (1 / 16 : Real) *
        Real.sqrt (((2 ^ (baseStart + d + i.val) : Nat) : Real)) := by
    intro i
    have hmod := harperScheduled_relaxedSuffixEnvelope_le_moderateWindow
      hbaseThirtyOne (d + i.val)
    dsimp only [R]
    rw [show
      2 * (128 * ((d + i.val + 1 : Nat) : Real) + 6) + 5 =
        256 * ((d + i.val + 1 : Nat) : Real) + 17 by ring]
    simpa only [add_assoc] using hmod
  have hcenterCompare := hpath shell (baseStart + d) m y hJpath
    (by simpa only [add_assoc] using hy) t ht s hs hsep
    lower₁ upper₁ R hcoordinate hmoderate
  have hlower₁ (k : Fin m) :
      -64 * ((d + k.val + 1 : Nat) : Real) - 2 ≤ lower₁ k := by
    dsimp only [lower₁, lower]
    linarith
      [neg_sixtyFour_mul_suffixElapsed_sub_one_le_harperPairedSuffixLower_logBallot
        hdPos u v hfull k]
  have hupper₁ (k : Fin m) : upper₁ k ≤ 64 * (d : Real) + 1 := by
    dsimp only [upper₁, upper]
    linarith [harperPairedSuffixUpper_logBallot_le hdPos u v hfull k]
  have hsubset :
      harperPairedRelaxedPartialSumBarrierSet lower₁ upper₁ ⊆
        harperPairedRelaxedSuffixGuardPathEvent d m :=
    harperPairedRelaxedPartialSumBarrierSet_subset_suffixGuard
      lower₁ upper₁ hlower₁ hupper₁
  have hmono :
      Ggauss.real
          (harperPairedRelaxedPartialSumBarrierSet lower₁ upper₁) ≤
        Ggauss.real (harperPairedRelaxedSuffixGuardPathEvent d m) :=
    measureReal_mono hsubset
  have hgaussBound := hgauss shell (baseStart + d) d m y hm hJgauss
    (by simpa only [add_assoc] using hy) t ht s hs hsep
  dsimp only [G, Ggauss] at hremove hcenterCompare hmono ⊢
  calc
    (Measure.pi (fun i : Fin m ↦
        harperTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi (fun i : Fin m ↦
        harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower₁ upper₁) := hremove
    _ ≤ 4 * Real.exp 4 *
        (Measure.pi (fun i : Fin m ↦
          harperTwoHeightGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s)).real
          (harperPairedRelaxedPartialSumBarrierSet lower₁ upper₁) :=
      hcenterCompare
    _ ≤ 4 * Real.exp 4 *
        (Measure.pi (fun i : Fin m ↦
          harperTwoHeightGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) t s)).real
          (harperPairedRelaxedSuffixGuardPathEvent d m) := by
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ 4 * Real.exp 4 *
        ((4096 * 68 * (536 * L + 68)) *
          (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
      exact mul_le_mul_of_nonneg_left hgaussBound (by positivity)



theorem exists_harperScheduledTwoHeightLogBallotProduct_natural_le_prefix_mul :
    ∃ L > 0, ∃ J : Nat,
      ∀ shell start d m y : Nat, 0 < m →
        J ≤ start → shell + 1 ≤ d →
        Problem520.harperBlockEndpoint (start + d + m) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (shell + 1) < |t - s| →
                (Measure.pi (fun i : Fin (d + m) ↦
                  harperTwoHeightBallotBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) t s)).real
                    (harperPairedPartialSumBarrierSet
                      (harper1144LogBallotLowerBarrier start (d + m))
                      (harper1144LogBallotUpperBarrier (d + m))) ≤
                  (Measure.pi (fun i : Fin d ↦
                    harperTwoHeightBallotBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + i.val)) t s)).real
                      (harperPairedLogBallotPrefixSet start d m) *
                    (4 * Real.exp 4 *
                      ((4096 * 68 * (536 * L + 68)) *
                        (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                          (m : Real)⁻¹)) := by
  obtain ⟨L, hL, J, hsuffix⟩ :=
    exists_harperScheduledTwoHeightLogBallotSuffix_natural_le
  refine ⟨L, hL, J, ?_⟩
  intro shell start d m y hm hstart hd hy t ht s hs hsep
  let M : Fin (d + m) → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let C : Real := 4 * Real.exp 4 *
    ((4096 * 68 * (536 * L + 68)) *
      (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)
  apply pi_real_le_prefixEvent_mul_of_suffix_fiberwise M
    (harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (measurableSet_harperPairedPartialSumBarrierSet _ _)
    (harperPairedLogBallotPrefixSet start d m)
    (measurableSet_harperPairedLogBallotPrefixSet start d m) C
  · intro u v huv
    exact mem_harperPairedLogBallotPrefixSet_of_addCases_mem u v huv
  · intro u _hu
    by_cases hcont : ∃ v : Fin m → Real × Real,
        Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start (d + m))
          (harper1144LogBallotUpperBarrier (d + m))
    · obtain ⟨v, hv⟩ := hcont
      have hsubset :
          {w : Fin m → Real × Real | Fin.addCases u w ∈
            harperPairedPartialSumBarrierSet
              (harper1144LogBallotLowerBarrier start (d + m))
              (harper1144LogBallotUpperBarrier (d + m))} ⊆
            harperPairedPartialSumBarrierSet
              (harperPairedSuffixLower
                (harper1144LogBallotLowerBarrier start (d + m)) u)
              (harperPairedSuffixUpper
                (harper1144LogBallotUpperBarrier (d + m)) u) := by
        intro w hw
        exact mem_harperPairedSuffixBarrier_of_addCases_mem _ _ u w hw
      have hsuffixBound := hsuffix shell start d m y hm hstart hd hy
        t ht s hs hsep u v hv
      exact (measureReal_mono hsubset (measure_ne_top _ _)).trans (by
        simpa only [M, C, Fin.val_natAdd, add_assoc] using hsuffixBound)
    · have hempty :
          {w : Fin m → Real × Real | Fin.addCases u w ∈
            harperPairedPartialSumBarrierSet
              (harper1144LogBallotLowerBarrier start (d + m))
              (harper1144LogBallotUpperBarrier (d + m))} = ∅ := by
        ext w
        constructor
        · intro hw
          exact False.elim (hcont ⟨w, hw⟩)
        · intro hw
          exact False.elim hw
      rw [hempty, measureReal_empty]
      dsimp only [C]
      positivity




theorem exists_harper1144LogBallot_rooted_naturalSuffix_le :
    ∃ B > 0, ∃ L > 0, ∃ J : Nat,
      ∀ start q d m y : Nat, J ≤ start → q + 1 ≤ d → 0 < m →
        Problem520.harperBlockEndpoint (start + d + m) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
                let P := Problem520.harperScheduledPrimeRangeFrom y start (q + 1)
                harperTwoHeightCorrelation y t s *
                    (harperTwoHeightCubeLaw y t s).real
                      (harper1144LogBallotCubeEvent y start (d + m) t ∩
                        harper1144LogBallotCubeEvent y start (d + m) s) ≤
                  ((B * (2 : Real) ^ (q + 1) /
                      (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
                    harperSubsetCorrelation y Pᶜ t s) *
                    (4 * Real.exp 4 *
                      ((4096 * 68 * (536 * L + 68)) *
                        (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                          (m : Real)⁻¹)) := by
  obtain ⟨B, hB, Jroot, hroot⟩ :=
    exists_harper1144LogBallot_correlation_probability_le_powTwo_div_fourth_compl
  obtain ⟨L, hL, Jsuffix, hsuffix⟩ :=
    exists_harperScheduledTwoHeightLogBallotProduct_natural_le_prefix_mul
  let J := max (Jroot + 1) Jsuffix
  refine ⟨B, hB, L, hL, J, ?_⟩
  intro start q d m y hstart hqd hm hy t ht s hs hsep
  dsimp only
  let C : Real := 4 * Real.exp 4 *
    ((4096 * 68 * (536 * L + 68)) *
      (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)
  let M : Real := B * (2 : Real) ^ (q + 1) /
    (((q + 1 : Nat) : Real) ^ (4 : Nat))
  have hstartRoot : Jroot + 1 ≤ start :=
    (le_max_left (Jroot + 1) Jsuffix).trans hstart
  have hstartSuffix : Jsuffix ≤ start :=
    (le_max_right (Jroot + 1) Jsuffix).trans hstart
  have hdPos : 0 < d := by omega
  have hprefixY : Problem520.harperBlockEndpoint (start + d) ≤ y := by
    apply (Problem520.strictMono_harperBlockEndpoint.monotone ?_).trans hy
    omega
  let commonLast : Fin d := ⟨q, by omega⟩
  have hcommonLastVal : commonLast.val + 1 = q + 1 := by
    rfl
  have hprefixRoot := hroot start d y hstartRoot hprefixY
    t ht s hs commonLast
  dsimp only at hprefixRoot
  rw [hcommonLastVal] at hprefixRoot
  have hprefixProduct := hsuffix q start d m y hm hstartSuffix hqd hy
    t ht s hs hsep
  have hfullEq :=
    harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start (d + m) t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
  rw [preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hfullEq
  have hprefixEq :=
    harperTwoHeightCubeLaw_logBallotPrefixInter_eq_pi
      y start d m t s
  have hprob :
      (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start (d + m) t ∩
            harper1144LogBallotCubeEvent y start (d + m) s) ≤
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s) * C := by
    rw [hfullEq, hprefixEq]
    simpa only [C] using hprefixProduct
  have hcorrNonneg : 0 ≤ harperTwoHeightCorrelation y t s :=
    (harperTwoHeightCorrelation_pos y t s).le
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  calc
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start (d + m) t ∩
            harper1144LogBallotCubeEvent y start (d + m) s) ≤
      harperTwoHeightCorrelation y t s *
        ((harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s) * C) :=
        mul_le_mul_of_nonneg_left hprob hcorrNonneg
    _ = (harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s)) * C := by ring
    _ ≤ (M * harperSubsetCorrelation y
        (Problem520.harperScheduledPrimeRangeFrom y start (q + 1))ᶜ t s) * C :=
      mul_le_mul_of_nonneg_right (by simpa only [M] using hprefixRoot)
        hCnonneg
    _ = _ := by rfl

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapMoment.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144

noncomputable section



def candidateCovarianceGapMomentFactor (C D : ℝ) (start m : ℕ) : ℝ :=
  (max 1 D) ^ m * Real.exp ((4 * Real.log 4 + 8 / 3) * m +
    32 * m * Real.log ((m : ℝ) + 1) +
    2 * C * (m : ℝ) ^ 2 * Problem520.invLog (Problem520.harperBlockEndpoint start) ^ 2)

theorem candidate_gapMomentFactor_nonneg (C D : ℝ) (start m : ℕ) :
    0 ≤ candidateCovarianceGapMomentFactor C D start m := by
  unfold candidateCovarianceGapMomentFactor
  exact mul_nonneg (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) _)
    (Real.exp_pos _).le

theorem candidate_gapMomentFactor_mono (C D : ℝ) (hC : 0 ≤ C) (start : ℕ) :
    Monotone (candidateCovarianceGapMomentFactor C D start) := by
  intro n m hnm
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    linarith [Nat.cast_nonneg n (α := ℝ)])
  have hlog : Real.log ((n : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hmlog := mul_le_mul hnmR hlog hlog0 (Nat.cast_nonneg m)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hnmR 2
  unfold candidateCovarianceGapMomentFactor
  apply mul_le_mul (pow_le_pow_right₀ (le_max_left 1 D) hnm)
  · apply Real.exp_le_exp.mpr
    have hc0 : 0 ≤ 4 * Real.log 4 + 8 / 3 := by positivity
    have hlin := mul_le_mul_of_nonneg_left hnmR hc0
    have herr := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * C))
      (sq_nonneg (Problem520.invLog (Problem520.harperBlockEndpoint start)))
    linarith
  · exact (Real.exp_pos _).le
  · exact pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) _

private def rootIndex (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) :=
  (finSuccEquiv' (Fin.last n)).symm

private theorem rootIndex_none (n : ℕ) : rootIndex n none = Fin.last n := rfl

private theorem rootIndex_some (n : ℕ) (i : Fin n) : rootIndex n (some i) = i.castSucc :=
  finSuccEquiv'_symm_some_below (by exact i.isLt)




theorem candidate_exists_ordered_gap_product_moment_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ n start stop : ℕ, J ≤ start → start ≤ stop →
    ∀ t : Fin (n + 1) → ℝ, Monotone t →
      (∀ i, 0 ≤ t i ∧ t i ≤ candidateCovarianceHeightWindow start / 2) →
    ∀ alpha : Fin n → ℝ,
    let y := Problem520.harperBlockEndpoint stop
    let g := fun i : Fin n => t i.succ - t i.castSucc
    let j := fun i => candidateCovarianceGapCutoff start stop (g i)
    (∫ ω, {ω | ∀ i : Fin n, Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (j i)) ω (t i.castSucc) ≤
        (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * alpha i) ^ 2}.indicator
      (fun ω => ∏ i : Fin (n + 1), Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      candidateCovarianceGapMomentFactor C D start (n + 1) *
        (Real.log (y : ℝ) / Real.log 3) *
        ∏ i : Fin n, Real.log (y : ℝ) * candidateCovarianceGapEnvelope start stop (g i) *
          alpha i ^ 2 := by
  classical
  obtain ⟨C, D, hC, hD, J, hbound⟩ := candidate_exists_fullPrefix_survivor_mixedEuler_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro n start stop hstart hss t hmono ht alpha
  dsimp only
  let y := Problem520.harperBlockEndpoint stop
  let g : Fin n → ℝ := fun i => t i.succ - t i.castSucc
  let j : Fin n → ℕ := fun i => candidateCovarianceGapCutoff start stop (g i)
  let s := Finset.univ.filter (fun i => j i < stop)
  let tr : Option (Fin n) → ℝ := fun i => t (rootIndex n i)
  let ts : Option s → ℝ := fun i => tr (i.map Subtype.val)
  let js : s → ℕ := fun i => j i
  let m := Fintype.card (Option s)
  let A : Fin n → ℝ := fun i => (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * alpha i) ^ 2
  have hj (i : Fin n) := candidate_covarianceGapCutoff_spec start stop hss (g i)
  have hraw := hbound start stop hstart j (fun i => (hj i).1) (fun i => (hj i).2.1)
    tr A (fun i => sq_nonneg _)
  dsimp only at hraw
  have hsurv_strict (a b : Option s)
      (hab : rootIndex n (a.map Subtype.val) < rootIndex n (b.map Subtype.val)) : ts a < ts b := by
    cases a with
    | none =>
      simp only [Option.map_none, rootIndex_none] at hab
      exact (not_lt_of_ge (Fin.le_last _) hab).elim
    | some a =>
      have has : j a < stop := (Finset.mem_filter.mp a.property).2
      have hfit := (hj a).2.2.1 has
      have hgpos : 0 < g a :=
        (Problem520.invLog_harperBlockEndpoint_pos (j a)).trans_le hfit
      have hnext : t a.val.succ ≤ ts b := by
        apply hmono
        simp only [Option.map_some, rootIndex_some] at hab
        change a.val.val + 1 ≤ (rootIndex n (b.map Subtype.val)).val
        exact hab
      have hta : ts (some a) = t a.val.castSucc := by simp [ts, tr, rootIndex_some]
      rw [hta]
      dsimp only [g] at hgpos
      linarith
  have htsinj : Function.Injective ts := by
    intro a b he
    apply (Option.map_injective Subtype.val_injective)
    apply (rootIndex n).injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact (ne_of_lt (hsurv_strict a b hab)) he
    · exact (ne_of_gt (hsurv_strict b a hba)) he
  have htsrange (i : Option s) : 0 ≤ ts i ∧ ts i ≤ candidateCovarianceHeightWindow start / 2 :=
    ht _
  have htsgap (a b : Option s) (hab : ts a < ts b) :
      candidateMixedRootedScale js a ≤ ts b - ts a := by
    cases a with
    | none =>
      have hb : ts b ≤ ts none := by
        apply hmono
        simp only [Option.map_none, rootIndex_none]
        exact Fin.le_last _
      exact (not_lt_of_ge hb hab).elim
    | some a =>
      have has : j a < stop := (Finset.mem_filter.mp a.property).2
      have hfit := (hj a).2.2.1 has
      have hnext : t a.val.succ ≤ ts b := by
        apply hmono
        have hindex : rootIndex n (some a.val) < rootIndex n (b.map Subtype.val) :=
          lt_of_not_ge (fun hle => (not_lt_of_ge (hmono hle)) hab)
        rw [rootIndex_some] at hindex
        change a.val.val + 1 ≤ (rootIndex n (b.map Subtype.val)).val
        exact hindex
      change Problem520.invLog (Problem520.harperBlockEndpoint (j a)) ≤ _
      have hta : ts (some a) = t a.val.castSucc := by simp [ts, tr, rootIndex_some]
      rw [hta]
      dsimp only [g] at hfit
      linarith
  have hraw' := hraw htsinj htsrange htsgap
  have hleft :
      (∫ ω, {ω | ∀ i : Fin n, Problem520.harperEulerDensity
        (Problem520.harperBlockEndpoint (j i)) ω (tr (some i)) ≤ A i}.indicator
        (fun ω => ∏ i : Option (Fin n), Problem520.harperEulerDensity y ω (tr i)) ω ∂Problem520.μ) =
      ∫ ω, {ω | ∀ i : Fin n, Problem520.harperEulerDensity
        (Problem520.harperBlockEndpoint (j i)) ω (t i.castSucc) ≤ A i}.indicator
        (fun ω => ∏ i : Fin (n + 1), Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ := by
    apply integral_congr_ae
    filter_upwards [] with ω
    have hp := (rootIndex n).prod_comp (fun i => Problem520.harperEulerDensity y ω (t i))
    simp only [tr, rootIndex_some]
    simp only [Set.indicator_apply]
    split_ifs
    · exact hp
    · rfl
  rw [hleft] at hraw'
  have hm : m ≤ n + 1 := by
    dsimp only [m]
    rw [Fintype.card_option, Fintype.card_coe]
    have hs := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => j i < stop)
    simpa [s] using Nat.add_le_add_right hs 1
  have hfactor : D ^ m * Real.exp ((4 * Real.log 4 + 8 / 3) * m +
      32 * m * Real.log ((m : ℝ) + 1) + 2 * C * (m : ℝ) ^ 2 *
        Problem520.invLog (Problem520.harperBlockEndpoint start) ^ 2) ≤
      candidateCovarianceGapMomentFactor C D start (n + 1) := by
    apply le_trans _ (candidate_gapMomentFactor_mono C D hC.le start hm)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hD.le (le_max_right 1 D) m) (Real.exp_pos _).le
  have hweights := candidate_gap_caps_mul_ratios_le_product_envelope start stop hss g alpha
  dsimp only at hweights
  have hL : 0 ≤ Real.log (y : ℝ) / Real.log 3 := by
    apply div_nonneg
    · exact (Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num)
    · positivity
  have hprod0 : 0 ≤ (∏ i, A i) * (∏ i : s, Real.log (y : ℝ) /
      Real.log (Problem520.harperBlockEndpoint (j i) : ℝ)) := by
    apply mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg
      ((Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num))
      ((Problem520.one_le_log_harperBlockEndpoint (j i)).trans' (by norm_num))
  apply hraw'.trans
  calc
    _ = (D ^ m * Real.exp ((4 * Real.log 4 + 8 / 3) * m +
        32 * m * Real.log ((m : ℝ) + 1) + 2 * C * (m : ℝ) ^ 2 *
          Problem520.invLog (Problem520.harperBlockEndpoint start) ^ 2)) *
        (Real.log (y : ℝ) / Real.log 3) *
        ((∏ i, A i) * (∏ i : s, Real.log (y : ℝ) /
          Real.log (Problem520.harperBlockEndpoint (j i) : ℝ))) := by
            dsimp only [m, s, y]
            ring
    _ ≤ candidateCovarianceGapMomentFactor C D start (n + 1) *
        (Real.log (y : ℝ) / Real.log 3) *
        ((∏ i, A i) * (∏ i : s, Real.log (y : ℝ) /
          Real.log (Problem520.harperBlockEndpoint (j i) : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hL) hprod0
    _ ≤ _ := mul_le_mul_of_nonneg_left hweights
      (mul_nonneg (candidate_gapMomentFactor_nonneg C D start (n + 1)) hL)



theorem candidate_exists_ordered_strong_gap_product_moment_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ n start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W →
    ∀ t : Fin (n + 1) → ℝ, Monotone t →
      (∀ i, 0 ≤ t i ∧ t i ≤ candidateCovarianceHeightWindow start / 2) →
    let y := Problem520.harperBlockEndpoint stop
    let g := fun i : Fin n => t i.succ - t i.castSucc
    let j := fun i => candidateCovarianceGapCutoff start stop (g i)
    (∫ ω, {ω | ∀ i : Fin n, Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (j i)) ω (t i.castSucc) ≤
        (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) *
          candidateCovariancePrefixSaving a W (j i)) ^ 2}.indicator
      (fun ω => ∏ i : Fin (n + 1), Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      candidateCovarianceGapMomentFactor C D start (n + 1) *
        (Real.log (y : ℝ) / Real.log 3) *
        ∏ i : Fin n, Real.log (y : ℝ) * candidateCovarianceGapEnvelope start stop (g i) *
          candidateCovarianceGapSaving a W (g i) ^ 2 := by
  classical
  obtain ⟨C, D, hC, hD, J, hbound⟩ := candidate_exists_ordered_gap_product_moment_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro n start stop a hstart hsa has W hW t hmono ht
  dsimp only
  have h := hbound n start stop hstart (by omega) t hmono ht
    (fun i => candidateCovariancePrefixSaving a W
      (candidateCovarianceGapCutoff start stop (t i.succ - t i.castSucc)))
  dsimp only at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (mul_nonneg
        ((Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num))
        (candidate_gapEnvelope_nonneg start stop _)) (sq_nonneg _)
    · intro i _
      apply mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (candidate_prefixSaving_nonneg a _ W)
          (candidate_prefixSaving_gapCutoff_le_gapSaving start stop a hsa has W hW _) 2)
      exact mul_nonneg
        ((Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num))
        (candidate_gapEnvelope_nonneg start stop _)
  · exact mul_nonneg (candidate_gapMomentFactor_nonneg C D start (n + 1))
      (div_nonneg ((Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num))
        (by positivity))



theorem candidate_gap_screen_subset_prefixEvent
    (n start stop a : ℕ) (hsa : start < a) (has : a ≤ stop) (W : ℝ)
    (t : Fin (n + 1) → ℝ) :
    {ω | ∀ i : Fin n, ω ∈ candidateCovarianceDStarEvent start (stop - start) (t i.castSucc) W ∩
      candidateCovarianceStrongScreenEvent start (t i.castSucc) W (Finset.Icc (a - start) (stop - start))} ⊆
    {ω | ∀ i : Fin n,
      let j := candidateCovarianceGapCutoff start stop (t i.succ - t i.castSucc)
      Problem520.harperEulerDensity (Problem520.harperBlockEndpoint j) ω (t i.castSucc) ≤
        (Real.log (Problem520.harperBlockEndpoint j : ℝ) * candidateCovariancePrefixSaving a W j) ^ 2} := by
  classical
  intro ω hω
  let j := fun i : Fin n => candidateCovarianceGapCutoff start stop (t i.succ - t i.castSucc)
  have hspec (i : Fin n) := candidate_covarianceGapCutoff_spec start stop (by omega)
    (t i.succ - t i.castSucc)
  have hj (i : Fin n) : j i - start ≤ stop - start := by
    have hstop : j i ≤ stop := (hspec i).2.1
    omega
  have hcap := candidate_DStar_strongScreen_mixed_prefix_caps start (stop - start) W
    (Finset.Icc (a - start) (stop - start)) (fun i : Fin n => j i - start) hj
    (fun i => t i.castSucc) ω hω
  intro i
  have hstart : start ≤ j i := (hspec i).1
  have hstop : j i ≤ stop := (hspec i).2.1
  have hadd : start + (j i - start) = j i := Nat.add_sub_of_le hstart
  have hmem : j i - start ∈ Finset.Icc (a - start) (stop - start) ↔ a ≤ j i := by
    simp only [Finset.mem_Icc]
    omega
  have h := hcap i
  simp only [hadd, hmem] at h
  change Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (j i)) ω (t i.castSucc) ≤
    (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * candidateCovariancePrefixSaving a W (j i)) ^ 2
  unfold candidateCovariancePrefixSaving
  split_ifs with hi <;> simpa only [hi, if_true, if_false, div_eq_mul_inv] using h

private theorem integrable_mixed_density {ι : Type*} [Fintype ι]
    (y : ℕ) (t : ι → ℝ) :
    Integrable (fun ω => ∏ i, Problem520.harperEulerDensity y ω (t i)) Problem520.μ := by
  have hm := Finset.measurable_prod univ (fun i _ =>
    (Problem520.stronglyMeasurable_harperEulerDensity y (t i)).measurable)
  apply Integrable.of_bound hm.aestronglyMeasurable
    (Problem520.harperEulerDensityUniformBound y ^ Fintype.card ι)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ =>
    Problem520.harperEulerDensity_nonneg y ω (t i))]
  simpa using Finset.prod_le_prod₀ (s := univ)
    (g := fun _ : ι => Problem520.harperEulerDensityUniformBound y)
    (fun i _ => Problem520.harperEulerDensity_nonneg y ω (t i))
    (fun i _ => Problem520.harperEulerDensity_le_uniformBound y ω (t i))




theorem candidate_exists_screened_gap_product_moment_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ n start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W →
    ∀ t : Fin (n + 1) → ℝ, Monotone t →
      (∀ i, 0 ≤ t i ∧ t i ≤ candidateCovarianceHeightWindow start / 2) →
    let y := Problem520.harperBlockEndpoint stop
    let g := fun i : Fin n => t i.succ - t i.castSucc
    (∫ ω, {ω | ∀ i : Fin n, ω ∈
      candidateCovarianceDStarEvent start (stop - start) (t i.castSucc) W ∩
      candidateCovarianceStrongScreenEvent start (t i.castSucc) W
        (Finset.Icc (a - start) (stop - start))}.indicator
      (fun ω => ∏ i : Fin (n + 1), Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      candidateCovarianceGapMomentFactor C D start (n + 1) *
        (Real.log (y : ℝ) / Real.log 3) *
        ∏ i : Fin n, Real.log (y : ℝ) * candidateCovarianceGapEnvelope start stop (g i) *
          candidateCovarianceGapSaving a W (g i) ^ 2 := by
  classical
  obtain ⟨C, D, hC, hD, J, hbound⟩ := candidate_exists_ordered_strong_gap_product_moment_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro n start stop a hstart hsa has W hW t hmono ht
  dsimp only
  let y := Problem520.harperBlockEndpoint stop
  let j := fun i : Fin n => candidateCovarianceGapCutoff start stop (t i.succ - t i.castSucc)
  let E := {ω | ∀ i : Fin n, Problem520.harperEulerDensity
    (Problem520.harperBlockEndpoint (j i)) ω (t i.castSucc) ≤
      (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * candidateCovariancePrefixSaving a W (j i)) ^ 2}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ i : Fin n, {ω | Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (j i)) ω (t i.castSucc) ≤
        (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * candidateCovariancePrefixSaving a W (j i)) ^ 2} by
      ext ω; simp [E]]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (Problem520.stronglyMeasurable_harperEulerDensity _ _).measurable measurable_const
  apply le_trans _ (hbound n start stop a hstart hsa has W hW t hmono ht)
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg
      (fun ω _ => Finset.prod_nonneg fun i _ => Problem520.harperEulerDensity_nonneg y ω (t i)) ω)
    ((integrable_mixed_density y t).indicator hE)
  filter_upwards [] with ω
  exact Set.indicator_le_indicator_of_subset
    (candidate_gap_screen_subset_prefixEvent n start stop a hsa has W t)
    (fun ω => Finset.prod_nonneg fun i _ => Problem520.harperEulerDensity_nonneg y ω (t i)) ω

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceGapIntegralCore.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

private theorem squared_saving_factor {W : ℝ} (hW : 1 ≤ W) (δ x : ℝ) :
    (if x < δ then (W ^ 1000)⁻¹ else W ^ 6) ^ 2 =
      W ^ 12 * (if x < δ then (W ^ 2012)⁻¹ else 1) := by
  have hW0 : W ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hW)
  split_ifs
  · rw [show 2012 = 12 + 1000 * 2 by norm_num, pow_add, pow_mul, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hW0), one_mul, inv_pow]
  · ring



theorem candidate_prod_squared_gapSaving_eq {ι : Type*} [Fintype ι]
    (W : ℝ) (hW : 1 ≤ W) (δ : ℝ) (g : ι → ℝ) :
    (∏ i, (if g i < δ then (W ^ 1000)⁻¹ else W ^ 6) ^ 2) =
      W ^ (12 * Fintype.card ι) /
        W ^ (2012 * (Finset.univ.filter (fun i => g i < δ)).card) := by
  classical
  simp_rw [squared_saving_factor hW δ, Finset.prod_mul_distrib]
  rw [← Finset.prod_filter]
  simp only [Finset.prod_const, Finset.card_univ, ← pow_mul, inv_pow, div_eq_mul_inv]


theorem candidate_prod_squared_gapSaving_le {ι : Type*} [Fintype ι]
    (W : ℝ) (hW : 1 ≤ W) (δ : ℝ) (g : ι → ℝ) (k : ℕ)
    (hk : k ≤ (Finset.univ.filter (fun i => g i < δ)).card) :
    (∏ i, (if g i < δ then (W ^ 1000)⁻¹ else W ^ 6) ^ 2) ≤
      W ^ (12 * Fintype.card ι) / W ^ (2012 * k) := by
  rw [candidate_prod_squared_gapSaving_eq W hW δ g]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hW (Nat.mul_le_mul_left _ hk))

private theorem box_product {n : ℕ} (G : ℝ → ℝ) (x : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1), if i = Fin.last n then (1 : ℝ) else G (x i)) =
      ∏ i : Fin n, G (x i.castSucc) := by
  rw [Fin.prod_univ_castSucc]
  simp

private theorem other_product {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1))
    (hj : j ≠ Fin.last n) (I M : ℝ) :
    (∏ i : Fin n, if j.succAbove i = Fin.last n then M else I) = M * I ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succAbove_ne_last_last hj, if_pos, Nat.add_sub_cancel]
    have he (i : Fin n) : j.succAbove i.castSucc ≠ Fin.last (n + 1) :=
      Fin.succAbove_ne_last j (Fin.castSucc_ne_last i)
    simp only [he, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring




theorem candidate_integral_gapBox_large_resonance_le {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → ℤ) (j : Fin n) (hc : c j.castSucc ≠ 0)
    {M ε K δ U : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (m : ℤ) (G : ℝ → ℝ) (hG : Measurable G)
    (hGi : IntegrableOn G (Icc 0 M))
    (hGn : ∀ x ∈ Icc (0 : ℝ) M, 0 ≤ G x)
    (hGK : ∀ x ∈ Icc (0 : ℝ) M, δ ≤ x → G x ≤ K)
    (hGU : (∫ x in Icc (0 : ℝ) M, G x) ≤ U) :
    (∫ x, {x : Fin (n + 1) → ℝ |
      |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε ∧ δ ≤ x j.castSucc}.indicator
        (fun x => ∏ i : Fin n, G (x i.castSucc)) x
      ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Icc (0 : ℝ) M))) ≤
        (2 * ε * K) * M * U ^ (n - 1) := by
  classical
  let w : Fin (n + 1) → ℝ → ℝ := fun i x =>
    if i = j.castSucc then (Ici δ).indicator G x
    else if i = Fin.last n then 1 else G x
  have hwj : w j.castSucc = (Ici δ).indicator G := by funext x; simp [w]
  have hwother (i : Fin n) : w (j.castSucc.succAbove i) =
      fun x => if j.castSucc.succAbove i = Fin.last n then 1 else G x := by
    funext x
    simp only [w, Fin.succAbove_ne, if_false]
  have hwi (i : Fin (n + 1)) : IntegrableOn (w i) (Icc 0 M) := by
    by_cases hi : i = j.castSucc
    · subst i; rw [hwj]; exact hGi.indicator measurableSet_Ici
    · by_cases hl : i = Fin.last n
      · simp only [w, if_neg hi, if_pos hl]; exact integrable_const 1
      · simpa only [w, if_neg hi, if_neg hl] using hGi
  have hwn (i : Fin (n + 1)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) M) : 0 ≤ w i x := by
    dsimp only [w]
    split_ifs
    · by_cases hd : x ∈ Ici δ
      · rw [Set.indicator_of_mem hd]; exact hGn x hx
      · rw [Set.indicator_of_notMem hd]
    · positivity
    · exact hGn x hx
  have hwb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) M) : w j.castSucc x ≤ K := by
    rw [hwj]
    by_cases hd : x ∈ Ici δ
    · rw [Set.indicator_of_mem hd]; exact hGK x hx hd
    · rw [Set.indicator_of_notMem hd]; exact hK
  have hs := candidate_integral_integerLinear_resonanceSlice_le c j.castSucc hc hε hK m
    (fun _ => 0) (fun _ => M) w (by rw [hwj]; exact hG.indicator measurableSet_Ici)
    hwi hwn hwb
  have heq (x : Fin (n + 1) → ℝ) :
      {x : Fin (n + 1) → ℝ | |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε}.indicator
          (fun x => ∏ i, w i (x i)) x =
        {x : Fin (n + 1) → ℝ |
          |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε ∧ δ ≤ x j.castSucc}.indicator
          (fun x => ∏ i : Fin n, G (x i.castSucc)) x := by
    have hp : (∏ i, w i (x i)) =
        {x : Fin (n + 1) → ℝ | δ ≤ x j.castSucc}.indicator
          (fun x => ∏ i : Fin n, G (x i.castSucc)) x := by
      by_cases hd : δ ≤ x j.castSucc
      · have hprod : (∏ i, w i (x i)) =
            ∏ i : Fin (n + 1), if i = Fin.last n then 1 else G (x i) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i = j.castSucc
          · subst i; simp [w, Set.indicator_apply, hd]
          · simp only [w, if_neg hi]
        rw [hprod, box_product]
        simp [Set.indicator_apply, hd]
      · have hz : w j.castSucc (x j.castSucc) = 0 := by
          rw [hwj]; simp [Set.indicator_apply, hd]
        rw [Finset.prod_eq_zero (Finset.mem_univ j.castSucc) hz]
        simp [Set.indicator_apply, hd]
    by_cases hr : |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, hr, if_true, true_and]
      simpa only [Set.indicator_apply, Set.mem_setOf_eq] using hp
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, hr, if_false, false_and]
  simp_rw [heq] at hs
  have hI : 0 ≤ ∫ x in Icc (0 : ℝ) M, G x :=
    setIntegral_nonneg measurableSet_Icc hGn
  have hprod : (∏ i : Fin n, ∫ x in Icc (0 : ℝ) M, w (j.castSucc.succAbove i) x) =
      M * (∫ x in Icc (0 : ℝ) M, G x) ^ (n - 1) := by
    simp_rw [hwother]
    have hi (i : Fin n) :
        (∫ x in Icc (0 : ℝ) M, if j.castSucc.succAbove i = Fin.last n then (1 : ℝ) else G x) =
          if j.castSucc.succAbove i = Fin.last n then M else ∫ x in Icc (0 : ℝ) M, G x := by
      split_ifs <;> simp [setIntegral_const, Real.volume_real_Icc_of_le hM]
    simp_rw [hi]
    exact other_product hn j.castSucc (Fin.castSucc_ne_last j) _ M
  rw [hprod] at hs
  have hc1 : (1 : ℝ) ≤ |(c j.castSucc : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  calc
    _ ≤ ((2 * ε / |(c j.castSucc : ℝ)|) * K) *
        (M * (∫ x in Icc (0 : ℝ) M, G x) ^ (n - 1)) := hs
    _ ≤ (2 * ε * K) * (M * U ^ (n - 1)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hc1) hK
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI hGU _) hM
      · positivity
      · positivity
    _ = _ := by ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapRootMass.lean.
section

open MeasureTheory Set
open scoped Interval

namespace Erdos.Problem1144
noncomputable section

private theorem integral_abs_eq_twice {f : ℝ → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Icc (-R) R, f |x|) = 2 * ∫ x in Icc (0 : ℝ) R, f x := by
  let g := fun x : ℝ => f |x|
  have hg : Continuous g := hf.comp continuous_abs
  have he : (∫ x in (-R)..(0 : ℝ), g x) = ∫ x in (0 : ℝ)..R, g x := by
    simpa only [g, abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := R)).symm
  have hp : (∫ x in (0 : ℝ)..R, g x) = ∫ x in (0 : ℝ)..R, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le hR ▸ hx).1
    simp only [g, abs_of_nonneg hx0]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  change (∫ x in (-R)..R, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (-R) 0) (hg.intervalIntegrable 0 R), he, hp,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
  ring




theorem candidate_integral_sqrt_gapEnvelope_abs_le (start stop : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
    let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
    let U := A * R + 3 * Real.log (1 + L * R)
    (∫ x in Icc (-R) R, Real.sqrt (candidateCovarianceGapEnvelope start stop |x|)) ≤
      2 * (Real.sqrt R * Real.sqrt U) := by
  let G := candidateCovarianceGapEnvelope start stop
  have hc := candidate_continuous_gapEnvelope start stop
  have hcs := Problem520.integral_sqrt_le_sqrt_measure_mul_integral
    (volume.restrict (Icc (0 : ℝ) R)) hc.measurable
    (ae_of_all _ fun x => candidate_gapEnvelope_nonneg start stop x) hc.integrableOn_Icc
  have hcs' : (∫ x in Icc (0 : ℝ) R, Real.sqrt (G x)) ≤
      Real.sqrt R * Real.sqrt (∫ x in Icc (0 : ℝ) R, G x) := by
    simpa only [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hR] using hcs
  dsimp only
  rw [integral_abs_eq_twice hc.sqrt hR]
  exact mul_le_mul_of_nonneg_left
    (hcs'.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (candidate_integral_gapEnvelope_le start stop hR))
      (Real.sqrt_nonneg R))) (by norm_num)

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceHalfDensityEnvelope.lean.
section

open Finset MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



theorem candidate_halfDensityPair_exponent_eq_cosinePrefixes (y : ℕ) (t v : ℝ) :
    (∑ p ∈ (y + 1).primesBelow, candidateHalfDensityPairPrimeExponent p t v) =
      candidatePrimeCosinePrefix y 0 / 2 - candidatePrimeCosinePrefix y (2 * t) / 4 -
        candidatePrimeCosinePrefix y (2 * v) / 4 +
        candidatePrimeCosinePrefix y (t - v) / 2 +
        candidatePrimeCosinePrefix y (t + v) / 2 := by
  unfold candidateHalfDensityPairPrimeExponent candidatePrimeCosinePrefix
  simp only [zero_mul, Real.cos_zero, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring




theorem candidate_exists_halfDensityPair_exponent_gapEnvelope_bound :
    ∃ C > 0, ∃ J : ℕ, ∀ start stop : ℕ, J ≤ start → start ≤ stop →
      ∀ h M t v : ℝ, 0 < h → h ≤ |t| → h ≤ |v| → |t| ≤ M → |v| ≤ M →
        2 * M ≤ candidateCovarianceHeightWindow start →
        (∑ p ∈ (Problem520.harperBlockEndpoint stop + 1).primesBelow,
          candidateHalfDensityPairPrimeExponent p t v) ≤
          2 * C + Real.log (Real.log (Problem520.harperBlockEndpoint stop : ℝ)) / 2 +
            Real.log (max (Real.log (Problem520.harperBlockEndpoint start : ℝ)) (1 / h)) / 2 +
            Real.log (candidateCovarianceGapEnvelope start stop |t - v|) / 2 +
            Real.log (candidateCovarianceGapEnvelope start stop |t + v|) / 2 := by
  obtain ⟨C, hC, J, hcos⟩ := candidate_exists_primeCosinePrefix_gapEnvelope_bound
  refine ⟨C, hC, J, ?_⟩
  intro start stop hstart hss h M t v hh hht hhv htM hvM hwin
  have hL : 0 < Real.log (Problem520.harperBlockEndpoint stop : ℝ) :=
    zero_lt_one.trans_le (Problem520.one_le_log_harperBlockEndpoint stop)
  have hwindow : 0 ≤ candidateCovarianceHeightWindow start := by
    unfold candidateCovarianceHeightWindow
    positivity
  have h0 := hcos start stop hstart hss 0 (by simpa using hwindow)
  have ht := hcos start stop hstart hss (2 * t) (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  have hv := hcos start stop hstart hss (2 * v) (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  have hd := hcos start stop hstart hss (t - v)
    ((abs_sub t v).trans (by linarith))
  have hs := hcos start stop hstart hss (t + v)
    ((abs_add_le t v).trans (by linarith))
  have hg0 : Real.log (candidateCovarianceGapEnvelope start stop |(0 : ℝ)|) ≤
      Real.log (Real.log (Problem520.harperBlockEndpoint stop : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans_le (candidate_one_le_gapEnvelope _ _ _))
      (candidate_gapEnvelope_le_top _ _ _)
  have hgt : Real.log (candidateCovarianceGapEnvelope start stop |2 * t|) ≤
      Real.log (max (Real.log (Problem520.harperBlockEndpoint start : ℝ)) (1 / h)) :=
    Real.log_le_log (zero_lt_one.trans_le (candidate_one_le_gapEnvelope _ _ _))
      (candidate_gapEnvelope_two_height_le start stop h t hh hht)
  have hgv : Real.log (candidateCovarianceGapEnvelope start stop |2 * v|) ≤
      Real.log (max (Real.log (Problem520.harperBlockEndpoint start : ℝ)) (1 / h)) :=
    Real.log_le_log (zero_lt_one.trans_le (candidate_one_le_gapEnvelope _ _ _))
      (candidate_gapEnvelope_two_height_le start stop h v hh hhv)
  rw [candidate_halfDensityPair_exponent_eq_cosinePrefixes]
  have htlo := (abs_le.mp ht).1
  have hvlo := (abs_le.mp hv).1
  have h0hi := (abs_le.mp h0).2
  have hdhi := (abs_le.mp hd).2
  have hshi := (abs_le.mp hs).2
  linarith

private theorem exp_half_log_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring




theorem candidate_exists_halfDensityPair_gapEnvelope_moment_bound :
    ∃ C > 0, ∃ J : ℕ, ∀ start stop : ℕ, J ≤ start → start ≤ stop →
      ∀ h M t v : ℝ, 0 < h → h ≤ |t| → h ≤ |v| → |t| ≤ M → |v| ≤ M →
        2 * M ≤ candidateCovarianceHeightWindow start →
        (∫ ω, Real.sqrt (Problem520.harperEulerDensity
          (Problem520.harperBlockEndpoint stop) ω t) *
          Real.sqrt (Problem520.harperEulerDensity
            (Problem520.harperBlockEndpoint stop) ω v) ∂Problem520.μ) ≤
          C * Real.sqrt (Real.log (Problem520.harperBlockEndpoint stop : ℝ)) *
            Real.sqrt (max (Real.log (Problem520.harperBlockEndpoint start : ℝ)) (1 / h)) *
            Real.sqrt (candidateCovarianceGapEnvelope start stop |t - v|) *
            Real.sqrt (candidateCovarianceGapEnvelope start stop |t + v|) := by
  obtain ⟨D, hD, hm⟩ := candidate_exists_halfDensity_pair_moment_le
  obtain ⟨C, hC, J, he⟩ := candidate_exists_halfDensityPair_exponent_gapEnvelope_bound
  refine ⟨D * Real.exp (2 * C), by positivity, J, ?_⟩
  intro start stop hstart hss h M t v hh hht hhv htM hvM hwin
  have hE := Real.exp_le_exp.mpr (he start stop hstart hss h M t v hh hht hhv htM hvM hwin)
  have hL : 0 < Real.log (Problem520.harperBlockEndpoint stop : ℝ) :=
    zero_lt_one.trans_le (Problem520.one_le_log_harperBlockEndpoint stop)
  have hA : 0 < max (Real.log (Problem520.harperBlockEndpoint start : ℝ)) (1 / h) :=
    (zero_lt_one.trans_le (Problem520.one_le_log_harperBlockEndpoint start)).trans_le
      (le_max_left _ _)
  have hG (x : ℝ) : 0 < candidateCovarianceGapEnvelope start stop x :=
    zero_lt_one.trans_le (candidate_one_le_gapEnvelope _ _ _)
  simp only [Real.exp_add, exp_half_log_eq_sqrt hL, exp_half_log_eq_sqrt hA,
    exp_half_log_eq_sqrt (hG |t - v|), exp_half_log_eq_sqrt (hG |t + v|)] at hE
  exact (hm (Problem520.harperBlockEndpoint stop) t v).trans
    ((mul_le_mul_of_nonneg_left hE hD.le).trans_eq (by ring))

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateWeightedEulerFractional.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable section










private theorem radius_lt_one {p : ℕ} (hp : p.Prime)
    {a : ℝ} (ha : 0 ≤ a) : harperRankinEulerRadius p a < 1 := by
  refine (harperRankinEulerRadius_le_inv_sqrt hp.one_le ha).trans_lt ?_
  apply inv_lt_one_of_one_lt₀
  apply (Real.lt_sqrt (by norm_num)).mpr
  norm_num
  exact_mod_cast hp.one_lt


theorem candidate_fair_sqrt_euler_factor_le_exp {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (Real.sqrt (1 - r) + Real.sqrt (1 + r)) / 2 ≤
      Real.exp (-r ^ 2 / 8) := by
  have hm : 0 ≤ 1 - r := by linarith
  have hp : 0 ≤ 1 + r := by positivity
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hs : 0 ≤ 1 - r ^ 2 := by linarith
  have hcross : Real.sqrt (1 - r) * Real.sqrt (1 + r) =
      Real.sqrt (1 - r ^ 2) := by
    rw [← Real.sqrt_mul hm]
    congr 1
    ring
  have hsqrt : Real.sqrt (1 - r ^ 2) ≤ 1 - r ^ 2 / 2 := by
    have hs1 := Real.sq_sqrt hs
    have hs0 := Real.sqrt_nonneg (1 - r ^ 2)
    nlinarith [sq_nonneg (r ^ 2)]
  have hsq : ((Real.sqrt (1 - r) + Real.sqrt (1 + r)) / 2) ^ 2 ≤
      1 - r ^ 2 / 4 := by
    nlinarith [Real.sq_sqrt hm, Real.sq_sqrt hp]
  have hexp : 1 - r ^ 2 / 4 ≤ Real.exp (-r ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (-r ^ 2 / 4)]
  have hexpsq : Real.exp (-r ^ 2 / 4) = Real.exp (-r ^ 2 / 8) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [hexpsq] at hexp
  nlinarith [Real.exp_pos (-r ^ 2 / 8)]

private theorem coordinate_real_quarter {p : ℕ} (hp : p.Prime)
    {a : ℝ} (ha : 0 ≤ a) (b : Bool) :
    harperRankinCoordinateFactor p a 0 b ^ (1 / 4 : ℝ) =
      Real.sqrt (1 + (if b then 1 else -1) * harperRankinEulerRadius p a) := by
  have hr0 := harperRankinEulerRadius_nonneg p a
  have hr1 := (radius_lt_one hp ha).le
  have hb : 0 ≤ 1 + (if b then 1 else -1) * harperRankinEulerRadius p a := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
  have heq : harperRankinCoordinateFactor p a 0 b =
      (1 + (if b then 1 else -1) * harperRankinEulerRadius p a) ^ 2 := by
    simp [harperRankinCoordinateFactor, harperRankinEulerFactor, Problem520.ε]
  rw [heq, ← Real.rpow_natCast_mul hb, Real.sqrt_eq_rpow]
  norm_num


theorem candidate_integral_shifted_euler_quarter_prime {p : ℕ}
    (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) :
    (∫ b, harperRankinCoordinateFactor p a 0 b ^ (1 / 4 : ℝ)
        ∂Problem520.coin) =
      (Real.sqrt (1 - harperRankinEulerRadius p a) +
        Real.sqrt (1 + harperRankinEulerRadius p a)) / 2 := by
  rw [Problem520.integral_coin_bool]
  simp only [coordinate_real_quarter hp ha, Bool.false_eq_true, if_false,
    if_true, neg_one_mul, one_mul, ← sub_eq_add_neg]


theorem candidate_integral_shifted_euler_quarter_le_exp (y : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ ω, harperRankinEulerDensity y a ω 0 ^ (1 / 4 : ℝ) ∂Problem520.μ) ≤
      Real.exp (-(∑ p ∈ (y + 1).primesBelow,
        harperRankinEulerRadius p a ^ 2) / 8) := by
  let g : Problem520.HarperPrimeCube y → ℝ := fun η ↦
    ∏ p : Problem520.HarperPrimeIndex y,
      harperRankinCoordinateFactor p.1 a 0 (η p) ^ (1 / 4 : ℝ)
  have hg (ω : Problem520.Omega) :
      g (Problem520.harperPrimeRestriction y ω) =
        harperRankinEulerDensity y a ω 0 ^ (1 / 4 : ℝ) := by
    dsimp [g]
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦
      harperRankinEulerFactor_nonneg (fun _ ↦ ω p.1) p.1 a 0)]
    change harperRankinCubeDensity y a 0 (Problem520.harperPrimeRestriction y ω) ^
      (1 / 4 : ℝ) = _
    rw [harperRankinCubeDensity_harperPrimeRestriction]
  rw [show (fun ω ↦ harperRankinEulerDensity y a ω 0 ^ (1 / 4 : ℝ)) =
      (fun ω ↦ g (Problem520.harperPrimeRestriction y ω)) from
        funext fun ω ↦ (hg ω).symm,
    Problem520.integral_comp_harperPrimeRestriction_mu]
  change (∫ η, g η ∂Problem520.harperFairCubeLaw y) ≤ _
  dsimp only [g]
  rw [Problem520.integral_prod_harperFairCubeLaw y
    (fun p b ↦ harperRankinCoordinateFactor p.1 a 0 b ^ (1 / 4 : ℝ))]
  calc
    _ ≤ ∏ p : Problem520.HarperPrimeIndex y,
        Real.exp (-harperRankinEulerRadius p.1 a ^ 2 / 8) := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact integral_nonneg fun b ↦ Real.rpow_nonneg
          (harperRankinEulerFactor_nonneg (fun _ ↦ b) p.1 a 0) _
      · intro p _
        have hp := (Nat.mem_primesBelow.mp p.2).2
        rw [candidate_integral_shifted_euler_quarter_prime hp ha]
        exact candidate_fair_sqrt_euler_factor_le_exp
          (harperRankinEulerRadius_nonneg p.1 a) (radius_lt_one hp ha).le
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_coe_sort ((y + 1).primesBelow)
        (fun p ↦ harperRankinEulerRadius p a ^ 2)]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMeshRatio.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

private theorem scalar_weighted_ratio {a b c : ℝ}
    (hm : a - c ≠ 0) (hp : a + c ≠ 0) :
    ((a - b) ^ 2 / (a - c) + (a + b) ^ 2 / (a + c)) / 2 =
      a * (1 + (b - c) ^ 2 / (a ^ 2 - c ^ 2)) := by
  have hd : a ^ 2 - c ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hp hm
  field_simp
  ring



theorem candidate_integral_weighted_eulerRatio_prime_le {p : ℕ}
    (hp : p.Prime) (t u : ℝ) :
    (∫ b, Problem520.harperCoordinateFactor p t b ^ 2 /
      Problem520.harperCoordinateFactor p u b ∂Problem520.coin) ≤
      (1 + (p : ℝ)⁻¹) * Real.exp
        (16 * (t - u) ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) := by
  let a : ℝ := 1 + (p : ℝ)⁻¹
  let b : ℝ := 2 * Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)
  let c : ℝ := 2 * Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
  have hs2 := Real.sq_sqrt hpR.le
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
  have hc : c ^ 2 ≤ 4 * (p : ℝ)⁻¹ := by
    have hcos : Real.cos (u * Real.log (p : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (u * Real.log (p : ℝ)),
        sq_nonneg (Real.sin (u * Real.log (p : ℝ)))]
    dsimp only [c]
    rw [div_pow, mul_pow, hs2]
    norm_num only [show (2 : ℝ)^2 = 4 by norm_num]
    exact (div_le_iff₀ hpR).mpr (by nlinarith [mul_inv_cancel₀ hpR.ne'])
  have hd : 1 / 4 ≤ a ^ 2 - c ^ 2 := by
    dsimp only [a]
    nlinarith [sq_nonneg ((p : ℝ)⁻¹ - 1 / 2), inv_nonneg.mpr hpR.le]
  have hden : 0 < a ^ 2 - c ^ 2 := by linarith
  have habs := Real.abs_cos_sub_cos_le
    (t * Real.log (p : ℝ)) (u * Real.log (p : ℝ))
  have hdiff : (b - c) ^ 2 ≤ 4 * (t - u) ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simp only [sq_abs] at hh
    have hbc : b - c = 2 * (Real.cos (t * Real.log (p : ℝ)) -
        Real.cos (u * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) := by dsimp only [b, c]; ring
    rw [hbc, div_pow, mul_pow, hs2]
    apply div_le_div_of_nonneg_right _ hpR.le
    nlinarith
  have hratio : (b - c) ^ 2 / (a ^ 2 - c ^ 2) ≤
      16 * (t - u) ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ) := by
    calc
      _ ≤ (4 * (t - u) ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) / (1 / 4 : ℝ) :=
        div_le_div₀ (by positivity) hdiff (by norm_num) hd
      _ = _ := by ring
  have hm : a - c ≠ 0 := by
    intro h
    have hEq : a = c := sub_eq_zero.mp h
    rw [hEq] at hden
    linarith
  have hp' : a + c ≠ 0 := by
    intro h
    have hEq : a = -c := by linarith
    rw [hEq] at hden
    nlinarith
  have heq : (∫ b, Problem520.harperCoordinateFactor p t b ^ 2 /
      Problem520.harperCoordinateFactor p u b ∂Problem520.coin) =
      a * (1 + (b - c) ^ 2 / (a ^ 2 - c ^ 2)) := by
    rw [Problem520.integral_coin_bool]
    simp only [Problem520.harperCoordinateFactor, Problem520.harperEulerFactor_eq _ hp.pos,
      Problem520.ε, Bool.false_eq_true, if_false, if_true]
    convert scalar_weighted_ratio hm hp' using 1 <;> dsimp only [a, b, c] <;> ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by dsimp only [a]; positivity)
  exact (add_le_add (le_refl 1) hratio).trans (by simpa only [add_comm] using Real.add_one_le_exp (16 * (t - u) ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ)))



theorem candidate_integrable_finiteCoinProduct (S : Finset ℕ) (g : ℕ → Bool → ℝ) :
    Integrable (fun ω : Problem520.Omega => ∏ p ∈ S, g p (ω p)) Problem520.μ := by
  let F : (S → Bool) → ℝ := fun η => ∏ p : S, g p.val (η p)
  have hm := (measurable_of_finite F).stronglyMeasurable.comp_measurable
    (Problem520.measurable_restrict_piFinset S)
  have hi := Problem520.integrable_of_stronglyMeasurable_piFinset hm
  convert hi using 1
  funext ω
  exact (Finset.prod_coe_sort S (fun p => g p (ω p))).symm


theorem candidate_integral_finiteCoinProduct (S : Finset ℕ) (g : ℕ → Bool → ℝ) :
    (∫ ω : Problem520.Omega, ∏ p ∈ S, g p (ω p) ∂Problem520.μ) =
      ∏ p ∈ S, ∫ b, g p b ∂Problem520.coin := by
  let X : S → Problem520.Omega → ℝ := fun p ω => g p.val (ω p.val)
  have hi : iIndepFun X Problem520.μ := by
    exact (Problem520.iIndepFun_coordinates.precomp Subtype.val_injective).comp
      (fun p : S => g p.val) (fun _ => measurable_of_finite _)
  have hp := hi.integral_fun_prod_eq_prod_integral
    (fun p => ((measurable_of_finite (g p.val)).comp (measurable_pi_apply p.val)).aestronglyMeasurable)
  have hm (p : S) : (∫ ω, X p ω ∂Problem520.μ) = ∫ b, g p.val b ∂Problem520.coin := by
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => Problem520.coin) p.val,
      integral_map (measurable_pi_apply p.val).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    rfl
  have hh := hp.trans (Finset.prod_congr rfl fun p _ => hm p)
  calc
    _ = ∫ ω, ∏ p : S, g p.val (ω p.val) ∂Problem520.μ := by
      congr 1
      funext ω
      exact (Finset.prod_coe_sort S (fun p => g p (ω p))).symm
    _ = ∏ p : S, ∫ b, g p.val b ∂Problem520.coin := hh
    _ = _ := Finset.prod_coe_sort S (fun p => ∫ b, g p b ∂Problem520.coin)

private theorem prefix_subset {B y : ℕ} (hBy : B ≤ y) :
    (B + 1).primesBelow ⊆ (y + 1).primesBelow := by
  intro p hp
  rw [Nat.mem_primesBelow] at hp ⊢
  exact ⟨by omega, hp.2⟩

private theorem weighted_ratio_eq_product {B y : ℕ} (hBy : B ≤ y)
    (t u : ℝ) (ω : Problem520.Omega) :
    Problem520.harperEulerDensity y ω t *
      (Problem520.harperEulerDensity B ω t / Problem520.harperEulerDensity B ω u) =
      ∏ p ∈ (y + 1).primesBelow,
        Problem520.harperCoordinateFactor p t (ω p) *
          if p ∈ (B + 1).primesBelow then
            Problem520.harperCoordinateFactor p t (ω p) /
              Problem520.harperCoordinateFactor p u (ω p) else 1 := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.inter_eq_right.mpr (prefix_subset hBy), Finset.prod_div_distrib]
  have heq (p : ℕ) (v : ℝ) : Problem520.harperCoordinateFactor p v (ω p) =
      Problem520.harperEulerFactor ω p v := rfl
  simp only [heq, Problem520.harperEulerDensity]


theorem candidate_integrable_weighted_eulerRatio {B y : ℕ} (hBy : B ≤ y) (t u : ℝ) :
    Integrable (fun ω => Problem520.harperEulerDensity y ω t *
      (Problem520.harperEulerDensity B ω t / Problem520.harperEulerDensity B ω u)) Problem520.μ := by
  have heq := funext (weighted_ratio_eq_product hBy t u)
  rw [heq]
  exact candidate_integrable_finiteCoinProduct _ (fun p b => Problem520.harperCoordinateFactor p t b * if p ∈ (B + 1).primesBelow then Problem520.harperCoordinateFactor p t b / Problem520.harperCoordinateFactor p u b else 1)



theorem candidate_integral_weighted_eulerRatio_le_exp {B y : ℕ} (hBy : B ≤ y) (t u : ℝ) :
    (∫ ω, Problem520.harperEulerDensity y ω t *
      (Problem520.harperEulerDensity B ω t / Problem520.harperEulerDensity B ω u) ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y * Real.exp (16 * (t - u) ^ 2 *
        ∑ p ∈ (B + 1).primesBelow, Real.log (p : ℝ) ^ 2 / (p : ℝ)) := by
  rw [funext (weighted_ratio_eq_product hBy t u), candidate_integral_finiteCoinProduct _ (fun p b => Problem520.harperCoordinateFactor p t b * if p ∈ (B + 1).primesBelow then Problem520.harperCoordinateFactor p t b / Problem520.harperCoordinateFactor p u b else 1)]
  let L : ℕ → ℝ := fun p => if p ∈ (B + 1).primesBelow then
    16 * (t - u) ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ) else 0
  calc
    _ ≤ ∏ p ∈ (y + 1).primesBelow, (1 + (p : ℝ)⁻¹) * Real.exp (L p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact integral_nonneg fun b => mul_nonneg
          (Problem520.harperCoordinateFactor_nonneg _ _ _) (by
            split_ifs
            · exact div_nonneg (Problem520.harperCoordinateFactor_nonneg _ _ _)
                (Problem520.harperCoordinateFactor_nonneg _ _ _)
            · norm_num)
      · intro p hp
        by_cases hpB : p ∈ (B + 1).primesBelow
        · simp only [hpB, if_true, L]
          have heq : (fun b => Problem520.harperCoordinateFactor p t b *
              (Problem520.harperCoordinateFactor p t b / Problem520.harperCoordinateFactor p u b)) =
              fun b => Problem520.harperCoordinateFactor p t b ^ 2 / Problem520.harperCoordinateFactor p u b := by
            funext b
            ring
          rw [heq]
          exact candidate_integral_weighted_eulerRatio_prime_le (Nat.prime_of_mem_primesBelow hp) t u
        · simp only [hpB, if_false, L, Real.exp_zero, mul_one]
          exact (Problem520.integral_coin_harperCoordinateFactor p t).le
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 1
      congr 1
      dsimp only [L]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (prefix_subset hBy), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring



theorem candidate_integral_weighted_eulerRatio_local_le {B y : ℕ}
    (hB : 2 ≤ B) (hBy : B ≤ y) {t u : ℝ} (htu : |t - u| ≤ (Real.log (B : ℝ))⁻¹) :
    (∫ ω, Problem520.harperEulerDensity y ω t *
      (Problem520.harperEulerDensity B ω t / Problem520.harperEulerDensity B ω u) ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        Real.exp (16 * (1 + (Real.log 4 + 4) / Real.log 2)) := by
  have hly : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have h2y : Real.log 2 ≤ Real.log (B : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have ht2 : (t - u) ^ 2 ≤ (Real.log (B : ℝ))⁻¹ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htu 2
  have hlocal : (t - u) ^ 2 * Real.log (B : ℝ) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (Real.log (B : ℝ)))
    simpa [← mul_pow, hly.ne'] using h
  apply (candidate_integral_weighted_eulerRatio_le_exp hBy t u).trans
  apply mul_le_mul_of_nonneg_left _ (Problem520.primeEnergyNormalizer_pos y).le
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 16 * (t - u) ^ 2 * (Real.log (B : ℝ) *
        (Real.log (B : ℝ) + (Real.log 4 + 4))) :=
      mul_le_mul_of_nonneg_left (candidate_sum_prime_log_sq_div_le (by omega)) (by positivity)
    _ = 16 * ((t - u) ^ 2 * Real.log (B : ℝ) ^ 2) *
        (1 + (Real.log 4 + 4) / Real.log (B : ℝ)) := by field_simp
    _ ≤ 16 * 1 * (1 + (Real.log 4 + 4) / Real.log 2) := by
      gcongr
    _ = _ := by ring

private theorem density_div_prefix_eq_product {B y : ℕ} (hBy : B ≤ y)
    (t : ℝ) (ω : Problem520.Omega) :
    Problem520.harperEulerDensity y ω t / Problem520.harperEulerDensity B ω t =
      ∏ p ∈ (y + 1).primesBelow,
        if p ∈ (B + 1).primesBelow then 1 else Problem520.harperCoordinateFactor p t (ω p) := by
  have hid : (∏ p ∈ (y + 1).primesBelow,
      Problem520.harperCoordinateFactor p t (ω p) /
        (if p ∈ (B + 1).primesBelow then Problem520.harperCoordinateFactor p t (ω p) else 1)) =
      Problem520.harperEulerDensity y ω t / Problem520.harperEulerDensity B ω t := by
    rw [Finset.prod_div_distrib, Finset.prod_ite_mem,
      Finset.inter_eq_right.mpr (prefix_subset hBy)]
    rfl
  rw [← hid]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : p ∈ (B + 1).primesBelow
  · simp [h, (Problem520.harperCoordinateFactor_pos (Nat.prime_of_mem_primesBelow hp) t (ω p)).ne']
  · simp [h]


theorem candidate_integrable_eulerDensity_div_prefix {B y : ℕ} (hBy : B ≤ y) (t : ℝ) :
    Integrable (fun ω => Problem520.harperEulerDensity y ω t /
      Problem520.harperEulerDensity B ω t) Problem520.μ := by
  rw [funext (density_div_prefix_eq_product hBy t)]
  exact candidate_integrable_finiteCoinProduct _
    (fun p b => if p ∈ (B + 1).primesBelow then 1 else Problem520.harperCoordinateFactor p t b)



theorem candidate_integral_eulerDensity_div_prefix_le {B y : ℕ} (hBy : B ≤ y) (t : ℝ) :
    (∫ ω, Problem520.harperEulerDensity y ω t / Problem520.harperEulerDensity B ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y := by
  rw [funext (density_div_prefix_eq_product hBy t), candidate_integral_finiteCoinProduct _
    (fun p b => if p ∈ (B + 1).primesBelow then 1 else Problem520.harperCoordinateFactor p t b)]
  unfold Problem520.primeEnergyNormalizer
  apply Finset.prod_le_prod₀
  · intro p hp
    exact integral_nonneg fun b => by
      split_ifs
      · norm_num
      · exact Problem520.harperCoordinateFactor_nonneg _ _ _
  · intro p hp
    by_cases h : p ∈ (B + 1).primesBelow
    · simp only [h, if_true, integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (p : ℝ) by positivity)]
    · simp only [h, if_false]
      exact (Problem520.integral_coin_harperCoordinateFactor _ _).le

end Erdos.Problem1144

end
