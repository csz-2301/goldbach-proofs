import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part27
import Conjectures.Erdos.P1144.Part29
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Erdos.P1144.Part26
import Conjectures.Erdos.P1144.Part18
import Mathlib.Analysis.SpecificLimits.Normed

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperTiltedModerateTail.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520














theorem harperCenteredLinearPrimeBlockSum_eq_sub_mean
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u : ℝ) (eta : HarperPrimeCube y) :
    harperCenteredLinearPrimeBlockSum y S t u eta =
      harperLinearBlockSum y S u eta -
        harperLinearBlockMean y S t u := by
  unfold harperCenteredLinearPrimeBlockSum
    harperCenteredLinearPrimeIncrement harperLinearBlockSum
    harperLinearBlockMean harperLinearPrimeMean
  rw [Finset.sum_sub_distrib]



theorem integral_harperCenteredLinearPrimeBlockSum_sq
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    (∫ eta, harperCenteredLinearPrimeBlockSum y S t u eta ^ 2
        ∂harperTiltedCubeLaw y t) =
      harperLinearBlockVariance y S t u := by
  simpa only [harperCenteredLinearPrimeBlockSum_eq_sub_mean] using
    integral_harperLinearBlockSum_sub_mean_sq y S t u


theorem harperTiltedCubeLaw_real_abs_centeredBlockSum_gt_le
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u R : ℝ)
    (hR : 0 < R) :
    (harperTiltedCubeLaw y t).real
        {eta | R < |harperCenteredLinearPrimeBlockSum y S t u eta|} ≤
      harperLinearBlockVariance y S t u / R ^ 2 := by
  let X : HarperPrimeCube y → ℝ :=
    harperCenteredLinearPrimeBlockSum y S t u
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := harperTiltedCubeLaw y t)
    (ae_of_all _ fun eta ↦ sq_nonneg (X eta))
    (Integrable.of_finite : Integrable (fun eta ↦ X eta ^ 2)
      (harperTiltedCubeLaw y t)) (R ^ 2)
  have hsubset : {eta | R < |X eta|} ⊆ {eta | R ^ 2 ≤ X eta ^ 2} := by
    intro eta heta
    change R ^ 2 ≤ X eta ^ 2
    rw [← sq_abs (X eta)]
    exact le_of_lt ((sq_lt_sq₀ hR.le (abs_nonneg (X eta))).2 heta)
  have hmul :
      R ^ 2 * (harperTiltedCubeLaw y t).real {eta | R < |X eta|} ≤
        harperLinearBlockVariance y S t u := by
    calc
      R ^ 2 * (harperTiltedCubeLaw y t).real {eta | R < |X eta|} ≤
          R ^ 2 * (harperTiltedCubeLaw y t).real
            {eta | R ^ 2 ≤ X eta ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg R)
      _ ≤ ∫ eta, X eta ^ 2 ∂harperTiltedCubeLaw y t := hmarkov
      _ = harperLinearBlockVariance y S t u := by
        exact integral_harperCenteredLinearPrimeBlockSum_sq y S t u
  exact (le_div_iff₀ (sq_pos_of_pos hR)).2 (by
    simpa only [mul_comm] using hmul)





theorem one_eighth_sqrt_two_pow_le_harperScheduledModerateRadius
    {start n : ℕ} (i : Fin n) (hj : 8 ≤ start + (i : ℕ)) :
    (1 / 8 : ℝ) *
        Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) ≤
      harperScheduledModerateRadius start n i := by
  let j := start + (i : ℕ)
  have hpowNat : 2 ^ 8 ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hj
  have hpowReal : (256 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast hpowNat
  have hsqrt : (16 : ℝ) ≤ Real.sqrt (((2 ^ j : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt hpowReal
    norm_num at this ⊢
    exact this
  unfold harperScheduledModerateRadius harperScheduledModerateThreshold
  dsimp [j] at hsqrt ⊢
  linarith

theorem harperScheduledModerateRadius_pos_of_eight_le
    {start n : ℕ} (i : Fin n) (hj : 8 ≤ start + (i : ℕ)) :
    0 < harperScheduledModerateRadius start n i := by
  have hlower :=
    one_eighth_sqrt_two_pow_le_harperScheduledModerateRadius i hj
  have hsqrtPos :
      0 < Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) := by
    positivity
  have hbasePos :
      0 < (1 / 8 : ℝ) *
        Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) := by
    exact mul_pos (by norm_num) hsqrtPos
  exact hbasePos.trans_le hlower


theorem one_sixtyFourth_two_pow_le_harperScheduledModerateRadius_sq
    {start n : ℕ} (i : Fin n) (hj : 8 ≤ start + (i : ℕ)) :
    (1 / 64 : ℝ) * (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) ≤
      harperScheduledModerateRadius start n i ^ 2 := by
  have hlower :=
    one_eighth_sqrt_two_pow_le_harperScheduledModerateRadius i hj
  have hnonneg :
      0 ≤ (1 / 8 : ℝ) *
        Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) := by
    positivity
  have hsquare := pow_le_pow_left₀ hnonneg hlower 2
  have hsqrtSq :
      Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) ^ 2 =
        (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) := by
    exact Real.sq_sqrt (by positivity)
  nlinarith





theorem harperTiltedCubeLaw_real_abs_scheduledCenteredBlockSum_gt_radius_le
    {y start n : ℕ} (t : ℝ) (u : Fin n → ℝ) (i : Fin n)
    (hj : 8 ≤ start + (i : ℕ))
    (hvar :
      harperLinearBlockVariance y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) ≤
        (1 / 2 : ℝ)) :
    (harperTiltedCubeLaw y t).real
        {eta |
          harperScheduledModerateRadius start n i <
            |harperScheduledCenteredBlockVectorVarying
              y start n t u eta i|} ≤
      32 * (1 / 2 : ℝ) ^ (start + (i : ℕ)) := by
  let j := start + (i : ℕ)
  let R := harperScheduledModerateRadius start n i
  have hR : 0 < R :=
    harperScheduledModerateRadius_pos_of_eight_le i hj
  have hR2 : (1 / 64 : ℝ) * (((2 ^ j : ℕ) : ℝ)) ≤ R ^ 2 := by
    simpa only [j, R] using
      one_sixtyFourth_two_pow_le_harperScheduledModerateRadius_sq i hj
  have htwoPowPos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have htail := harperTiltedCubeLaw_real_abs_centeredBlockSum_gt_le
    y (harperScheduledPrimeBlock y j) t (u i) R hR
  have hratio :
      harperLinearBlockVariance y
          (harperScheduledPrimeBlock y j) t (u i) / R ^ 2 ≤
        32 / (((2 ^ j : ℕ) : ℝ)) := by
    have hbasePos :
        0 < (1 / 64 : ℝ) * (((2 ^ j : ℕ) : ℝ)) := by positivity
    calc
      harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t (u i) / R ^ 2 ≤
          (1 / 2 : ℝ) / R ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg R)
      _ ≤ (1 / 2 : ℝ) /
          ((1 / 64 : ℝ) * (((2 ^ j : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) hbasePos hR2
      _ = 32 / (((2 ^ j : ℕ) : ℝ)) := by
        field_simp [ne_of_gt htwoPowPos] <;> norm_num
  calc
    (harperTiltedCubeLaw y t).real
        {eta |
          harperScheduledModerateRadius start n i <
            |harperScheduledCenteredBlockVectorVarying
              y start n t u eta i|} ≤
        harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t (u i) / R ^ 2 := by
      simpa only [harperScheduledCenteredBlockVectorVarying, j, R] using htail
    _ ≤ 32 / (((2 ^ j : ℕ) : ℝ)) := hratio
    _ = 32 * (1 / 2 : ℝ) ^ j := by
      rw [div_eq_mul_inv]
      norm_num [Nat.cast_pow]
      rw [← inv_pow]
      norm_num
    _ = 32 * (1 / 2 : ℝ) ^ (start + (i : ℕ)) := rfl



theorem harperTiltedCubeLaw_real_preimage_moderateBox_compl_le
    {y start n : ℕ} (t : ℝ) (u : Fin n → ℝ)
    (hstart : 8 ≤ start)
    (hvar : ∀ i : Fin n,
      harperLinearBlockVariance y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) ≤
        (1 / 2 : ℝ)) :
    (harperTiltedCubeLaw y t).real
        ((harperScheduledCenteredBlockVectorVarying y start n t u) ⁻¹'
          (harperCoordinateBox
            (harperScheduledModerateRadius start n))ᶜ) ≤
      64 * (1 / 2 : ℝ) ^ start := by
  classical
  let bad : Fin n → Set (HarperPrimeCube y) := fun i ↦
    {eta |
      harperScheduledModerateRadius start n i <
        |harperScheduledCenteredBlockVectorVarying y start n t u eta i|}
  have hevent :
      (harperScheduledCenteredBlockVectorVarying y start n t u) ⁻¹'
          (harperCoordinateBox
            (harperScheduledModerateRadius start n))ᶜ =
        ⋃ i : Fin n, bad i := by
    ext eta
    simp only [Set.mem_preimage, Set.mem_compl_iff,
      mem_harperCoordinateBox, Set.mem_iUnion, bad, Set.mem_setOf_eq,
      not_forall, not_le]
  rw [hevent]
  calc
    (harperTiltedCubeLaw y t).real (⋃ i : Fin n, bad i) ≤
        ∑ i : Fin n, (harperTiltedCubeLaw y t).real (bad i) :=
      measureReal_iUnion_fintype_le bad
    _ ≤ ∑ i : Fin n,
        32 * (1 / 2 : ℝ) ^ (start + (i : ℕ)) := by
      exact Finset.sum_le_sum fun i _hi ↦
        harperTiltedCubeLaw_real_abs_scheduledCenteredBlockSum_gt_radius_le
          t u i (hstart.trans (Nat.le_add_right start i)) (hvar i)
    _ = 32 * (1 / 2 : ℝ) ^ start *
        ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ 32 * (1 / 2 : ℝ) ^ (start + k)) n]
      calc
        (∑ k ∈ Finset.range n,
            32 * (1 / 2 : ℝ) ^ (start + k)) =
            ∑ k ∈ Finset.range n,
              (32 * (1 / 2 : ℝ) ^ start) * (1 / 2 : ℝ) ^ k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [pow_add]
          ring
        _ = (32 * (1 / 2 : ℝ) ^ start) *
            ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
    _ ≤ 32 * (1 / 2 : ℝ) ^ start * 2 := by
      gcongr
      exact sum_geometric_two_le n
    _ = 64 * (1 / 2 : ℝ) ^ start := by ring





noncomputable def harperTiltedVaryingReverseLogBarrierEvent
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ)
    (x c : ℝ) (lower : Fin n → ℝ) : Set (HarperPrimeCube y) :=
  (harperScheduledCenteredBlockVectorVarying y start n t u) ⁻¹'
    harperPartialSumBarrierSet lower
      (harperNormalizedReverseLogBarrier n x c)



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperGoodEventBarrierBridge.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem520




















theorem harperPathPartialSum_eq_sum_prefix
    {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    harperPathPartialSum v k =
      ∑ i : Fin (k.val + 1),
        harperPathPrefix (show k.val + 1 ≤ n by omega) v i := by
  let toPrefix : {i : Fin n // i ∈ Finset.Iic k} → Fin (k.val + 1) := fun i ↦
    ⟨i.1.val, by
      have hi : i.1 ≤ k := Finset.mem_Iic.mp i.2
      omega⟩
  let fromPrefix : Fin (k.val + 1) → {i : Fin n // i ∈ Finset.Iic k} := fun j ↦
    ⟨⟨j.val, by omega⟩, by
      rw [Finset.mem_Iic]
      exact Fin.mk_le_mk.mpr (by omega)⟩
  let e : {i : Fin n // i ∈ Finset.Iic k} ≃ Fin (k.val + 1) :=
    ⟨toPrefix, fromPrefix, by
      intro i
      apply Subtype.ext
      apply Fin.ext
      rfl, by
      intro j
      apply Fin.ext
      rfl⟩
  unfold harperPathPartialSum
  calc
    (∑ i ∈ Finset.Iic k, v i) =
        ∑ i : {i : Fin n // i ∈ Finset.Iic k}, v i :=
      (Finset.sum_coe_sort (Finset.Iic k) v).symm
    _ = ∑ i : Fin (k.val + 1),
        harperPathPrefix (show k.val + 1 ≤ n by omega) v i := by
      apply Fintype.sum_equiv e
      intro i
      rfl



theorem log_harperPrefixScheduledVaryingEulerEnergy_eq_two_mul_partialSum
    (y start n : ℕ) (u : Fin n → ℝ) (eta : HarperPrimeCube y)
    (k : Fin n) :
    Real.log
        (harperPrefixScheduledVaryingEulerEnergy y start (k.val + 1)
          (harperPathPrefix (show k.val + 1 ≤ n by omega) u) eta) =
      2 * harperPathPartialSum
        (harperScheduledLogBlockVectorVarying y start n u eta) k := by
  rw [harperPrefixScheduledVaryingEulerEnergy,
    log_harperScheduledVaryingEulerEnergy_eq_two_mul_sum_logBlockVector]
  congr 1
  rw [harperPathPartialSum_eq_sum_prefix]
  apply Finset.sum_congr rfl
  intro i hi
  rfl




noncomputable def harperScheduledVerticalPrefixAt
    (start n : ℕ) (t : ℝ) (k : Fin n) : Fin (k.val + 1) → ℝ :=
  harperScheduledVerticalPrefixPath start n (k.val + 1) t

theorem harperScheduledVerticalPrefixAt_eq_pathPrefix
    (start n : ℕ) (t : ℝ) (k : Fin n) :
    harperScheduledVerticalPrefixAt start n t k =
      harperPathPrefix (show k.val + 1 ≤ n by omega)
        (harperScheduledVerticalCheckpoint start n t) := by
  symm
  exact harperPathPrefix_scheduledVerticalCheckpoint
    start n (k.val + 1) (by omega) t

theorem harperScheduledVerticalPrefixAt_mem_family
    (start n M : ℕ) {t : ℝ} (ht : |t| ≤ M) (k : Fin n) :
    harperScheduledVerticalPrefixAt start n t k ∈
      harperScheduledVerticalPrefixFamily start n (k.val + 1) M := by
  exact harperScheduledVerticalPrefixPath_mem_family
    start n (k.val + 1) M (by omega) ht





noncomputable def harperScheduledVerticalCumulativeDrift
    (y start n : ℕ) (t : ℝ) (k : Fin n) : ℝ :=
  ∑ i ∈ Finset.Iic k,
    harperScheduledMainMeanVectorVarying y start n t
      (harperScheduledVerticalCheckpoint start n t) i


noncomputable def harperScheduledLogTaylorAllowance (start : ℕ) : ℝ :=
  (4 / 3 : ℝ) *
    (Real.sqrt (harperBlockEndpoint start : ℝ))⁻¹



noncomputable def harperPrefixEnergyRelaxedLowerBarrier
    (y start n : ℕ) (t : ℝ)
    (lower : (m : ℕ) → (Fin m → ℝ) → ℝ) (k : Fin n) : ℝ :=
  Real.log
      (lower (k.val + 1)
        (harperScheduledVerticalPrefixAt start n t k)) / 2 -
    harperScheduledVerticalCumulativeDrift y start n t k -
    harperScheduledLogTaylorAllowance start



noncomputable def harperPrefixEnergyRelaxedUpperBarrier
    (y start n : ℕ) (t : ℝ)
    (upper : (m : ℕ) → (Fin m → ℝ) → ℝ) (k : Fin n) : ℝ :=
  Real.log
      (upper (k.val + 1)
        (harperScheduledVerticalPrefixAt start n t k)) / 2 -
    harperScheduledVerticalCumulativeDrift y start n t k +
    harperScheduledLogTaylorAllowance start









theorem harperScheduledCenteredBlockVectorVarying_mem_prefixEnergyBarrier_of_good
    (y start n M : ℕ) (t : ℝ) (eta : HarperPrimeCube y)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (ht : |t| ≤ M)
    (hgood : eta ∈
      harperPrefixEnergyWindowGoodSet y start n M lower upper)
    (hlowerPos : ∀ k : Fin n,
      0 < lower (k.val + 1)
        (harperScheduledVerticalPrefixAt start n t k)) :
    harperScheduledCenteredBlockVectorVarying y start n t
        (harperScheduledVerticalCheckpoint start n t) eta ∈
      harperPartialSumBarrierSet
        (harperPrefixEnergyRelaxedLowerBarrier y start n t lower)
        (harperPrefixEnergyRelaxedUpperBarrier y start n t upper) := by
  rw [mem_harperPartialSumBarrierSet]
  intro k
  have hm : k.val + 1 ∈ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  have hprefix : harperScheduledVerticalPrefixAt start n t k ∈
      harperScheduledVerticalPrefixFamily start n (k.val + 1) M :=
    harperScheduledVerticalPrefixAt_mem_family start n M ht k
  have hwindow :=
    (mem_harperPrefixEnergyWindowGoodSet
      y start n M lower upper eta).mp hgood
      (k.val + 1) hm
      (harperScheduledVerticalPrefixAt start n t k) hprefix
  have henergyPos : 0 <
      harperPrefixScheduledVaryingEulerEnergy y start (k.val + 1)
        (harperScheduledVerticalPrefixAt start n t k) eta :=
    harperPrefixScheduledVaryingEulerEnergy_pos y start (k.val + 1)
      (harperScheduledVerticalPrefixAt start n t k) eta
  have hlogLower :
      Real.log
          (lower (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) ≤
        Real.log
          (harperPrefixScheduledVaryingEulerEnergy y start (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k) eta) :=
    Real.log_le_log (hlowerPos k) hwindow.1
  have hlogUpper :
      Real.log
          (harperPrefixScheduledVaryingEulerEnergy y start (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k) eta) ≤
        Real.log
          (upper (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) :=
    Real.log_le_log henergyPos hwindow.2
  have hlogEnergy :
      Real.log
          (harperPrefixScheduledVaryingEulerEnergy y start (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k) eta) =
        2 * harperPathPartialSum
          (harperScheduledLogBlockVectorVarying y start n
            (harperScheduledVerticalCheckpoint start n t) eta) k := by
    rw [harperScheduledVerticalPrefixAt_eq_pathPrefix]
    exact
      log_harperPrefixScheduledVaryingEulerEnergy_eq_two_mul_partialSum
        y start n (harperScheduledVerticalCheckpoint start n t) eta k
  rw [hlogEnergy] at hlogLower hlogUpper
  have hTaylor :=
    abs_harperScheduledLogPathPartialSum_sub_centered_add_mean_le
      y start n t (harperScheduledVerticalCheckpoint start n t) eta k
  change
    |harperPathPartialSum
        (harperScheduledLogBlockVectorVarying y start n
          (harperScheduledVerticalCheckpoint start n t) eta) k -
      (harperPathPartialSum
          (harperScheduledCenteredBlockVectorVarying y start n t
            (harperScheduledVerticalCheckpoint start n t) eta) k +
        harperScheduledVerticalCumulativeDrift y start n t k)| ≤
      harperScheduledLogTaylorAllowance start at hTaylor
  have hTaylorLower := neg_le_of_abs_le hTaylor
  have hTaylorUpper := le_of_abs_le hTaylor
  constructor
  · unfold harperPrefixEnergyRelaxedLowerBarrier
    linarith
  · unfold harperPrefixEnergyRelaxedUpperBarrier
    linarith



end Erdos.Problem520

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceParameterSchedule.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceScheduleDepth (T : ℝ) : ℕ :=
  candidateEulerTopIndex (Real.log T ^ 2)


def candidateCovarianceScheduleStart (J : ℕ) (T : ℝ) : ℕ :=
  J + candidateCovarianceScheduleDepth T

def candidateCovarianceScheduleLength (J : ℕ) (T : ℝ) : ℕ :=
  candidateEulerTopIndex T - candidateCovarianceScheduleStart J T


def candidateCovarianceScheduleStrong (J : ℕ) (T : ℝ) : ℕ :=
  candidateCovarianceScheduleStart J T + candidateCovarianceScheduleLength J T / 2

def candidateCovarianceScheduleLowerHeight (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (candidateCovarianceScheduleDepth T + 1)


def candidateCovarianceScheduleHeight (T : ℝ) : ℕ := ⌈Real.log T ^ 2⌉₊

def candidateCovarianceScheduleWidth (T : ℝ) : ℝ := T ^ (-(3 : ℝ) / 4)



def candidateCovarianceScheduleOrder (T : ℝ) : ℕ :=
  ⌊Real.log T / (4000 * Real.log (Real.log T))⌋₊

theorem candidate_schedule_log_block_add (a b : ℕ) :
    Real.log (Problem520.harperBlockEndpoint (a + b) : ℝ) =
      (2 : ℝ) ^ a * Real.log (Problem520.harperBlockEndpoint b : ℝ) := by
  rw [Problem520.log_harperBlockEndpoint_eq,
    Problem520.log_harperBlockEndpoint_eq, pow_add]
  ring



theorem candidate_covarianceSchedule_start_log_bounds (J : ℕ) {T : ℝ}
    (hT : Real.log (Problem520.harperBlockEndpoint 0 : ℝ) ≤ Real.log T ^ 2) :
    (2 : ℝ) ^ J * (Real.log T ^ 2 / 2) <
        Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ) ∧
      Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ) ≤
        (2 : ℝ) ^ J * Real.log T ^ 2 := by
  obtain ⟨hlo, hhi⟩ := candidateEulerTopCutoff_log_bounds hT
  rw [candidateCovarianceScheduleStart, candidate_schedule_log_block_add]
  exact ⟨mul_lt_mul_of_pos_left hlo (by positivity),
    mul_le_mul_of_nonneg_left hhi (by positivity)⟩

theorem candidate_covarianceSchedule_height_bounds (T : ℝ) :
    Real.log T ^ 2 ≤ (candidateCovarianceScheduleHeight T : ℝ) ∧
      (candidateCovarianceScheduleHeight T : ℝ) < Real.log T ^ 2 + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (sq_nonneg _)⟩

theorem candidate_covarianceSchedule_lowerHeight_pos (T : ℝ) :
    0 < candidateCovarianceScheduleLowerHeight T := by
  unfold candidateCovarianceScheduleLowerHeight
  positivity



theorem candidate_covarianceSchedule_lowerHeight_inv_le {T : ℝ}
    (hT : Real.log (Problem520.harperBlockEndpoint 0 : ℝ) ≤ Real.log T ^ 2) :
    1 / candidateCovarianceScheduleLowerHeight T ≤ 2 * Real.log T ^ 2 := by
  have hbase := Problem520.one_le_log_harperBlockEndpoint 0
  have hdepth := (candidateEulerTopCutoff_log_bounds hT).2
  have heq : Real.log (candidateEulerTopCutoff (Real.log T ^ 2) : ℝ) =
      (2 : ℝ) ^ candidateCovarianceScheduleDepth T *
        Real.log (Problem520.harperBlockEndpoint 0 : ℝ) := by
    have hh := candidate_schedule_log_block_add (candidateCovarianceScheduleDepth T) 0
    simp only [Nat.add_zero] at hh
    exact hh
  rw [heq] at hdepth
  have hp : (2 : ℝ) ^ candidateCovarianceScheduleDepth T ≤ Real.log T ^ 2 :=
    (le_mul_of_one_le_right (by positivity) hbase).trans hdepth
  unfold candidateCovarianceScheduleLowerHeight
  simp only [one_div, inv_pow, inv_inv, pow_succ]
  simp only [mul_inv_rev, inv_inv]
  linarith



theorem candidate_blockIndex_le_top_of_log_le {j : ℕ} {T : ℝ}
    (hT : Real.log (Problem520.harperBlockEndpoint 0 : ℝ) ≤ T)
    (hj : Real.log (Problem520.harperBlockEndpoint j : ℝ) ≤ T) :
    j ≤ candidateEulerTopIndex T := by
  by_contra h
  have hnext : candidateEulerTopIndex T + 1 ≤ j := by omega
  have hm : Real.log (Problem520.harperBlockEndpoint (candidateEulerTopIndex T + 1) : ℝ) ≤
      Real.log (Problem520.harperBlockEndpoint j : ℝ) := Real.log_le_log
    (by exact_mod_cast Problem520.harperBlockEndpoint_pos (candidateEulerTopIndex T + 1))
    (by exact_mod_cast Problem520.monotone_harperBlockEndpoint hnext)
  have hb := (candidateEulerTopCutoff_log_bounds hT).1
  have he : Real.log (Problem520.harperBlockEndpoint (candidateEulerTopIndex T + 1) : ℝ) =
      2 * Real.log (candidateEulerTopCutoff T : ℝ) := by
    rw [Nat.add_comm]
    have hh := candidate_schedule_log_block_add 1 (candidateEulerTopIndex T)
    simp only [pow_one] at hh
    exact hh
  rw [he] at hm
  linarith



theorem candidate_eventually_covarianceSchedule_room (J r : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      candidateCovarianceScheduleStart J T + r ≤ candidateEulerTopIndex T := by
  have hq : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.const_mul
    ((2 : ℝ) ^ r * (2 : ℝ) ^ J)
  filter_upwards [eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    eventually_gt_atTop (0 : ℝ),
    hq.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    (tendsto_order.mp hsmall).2 1 (by norm_num)] with T hT hT0 hqT hs
  apply candidate_blockIndex_le_top_of_log_le hT
  have hb := (candidate_covarianceSchedule_start_log_bounds J hqT).2
  have he : Real.log (Problem520.harperBlockEndpoint
      (candidateCovarianceScheduleStart J T + r) : ℝ) =
      (2 : ℝ) ^ r * Real.log (Problem520.harperBlockEndpoint
        (candidateCovarianceScheduleStart J T) : ℝ) := by
    rw [Nat.add_comm]
    exact candidate_schedule_log_block_add _ _
  rw [he]
  have hs' : (2 : ℝ) ^ r * (2 : ℝ) ^ J * Real.log T ^ 2 ≤ T := by
    change (2 : ℝ) ^ r * (2 : ℝ) ^ J * (Real.log T ^ 2 / T) < 1 at hs
    have := (div_lt_iff₀ hT0).mp (show
      ((2 : ℝ) ^ r * (2 : ℝ) ^ J * Real.log T ^ 2) / T < 1 by simpa [mul_div_assoc] using hs)
    linarith
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by nlinarith [hs'])

theorem candidate_covarianceSchedule_length_tendsto (J : ℕ) :
    Tendsto (candidateCovarianceScheduleLength J) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [candidate_eventually_covarianceSchedule_room J r] with T hT
  unfold candidateCovarianceScheduleLength
  omega



theorem candidate_covarianceSchedule_strong_log_le_sqrt (J : ℕ) (T : ℝ)
    (hST : candidateCovarianceScheduleStart J T ≤ candidateEulerTopIndex T) :
    Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStrong J T - 1) : ℝ) ≤
      Real.sqrt (Real.log (Problem520.harperBlockEndpoint
        (candidateCovarianceScheduleStart J T) : ℝ) * Real.log (candidateEulerTopCutoff T : ℝ)) := by
  let s := candidateCovarianceScheduleStart J T
  let t := candidateEulerTopIndex T
  let a := candidateCovarianceScheduleStrong J T - 1
  have ha : 2 * a ≤ s + t := by
    dsimp only [a, s, t, candidateCovarianceScheduleStrong, candidateCovarianceScheduleLength]
    omega
  have hp : (2 : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (s + t) :=
    pow_le_pow_right₀ (by norm_num) ha
  have hb : Real.log (Problem520.harperBlockEndpoint a : ℝ) ^ 2 ≤
      Real.log (Problem520.harperBlockEndpoint s : ℝ) *
        Real.log (Problem520.harperBlockEndpoint t : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left hp
      (sq_nonneg (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)))
    rw [Nat.mul_comm 2 a, pow_mul, pow_add] at hc
    have hs := candidate_schedule_log_block_add s 0
    have ht := candidate_schedule_log_block_add t 0
    have haa := candidate_schedule_log_block_add a 0
    simp only [Nat.add_zero] at hs ht haa
    rw [hs, ht, haa]
    convert hc using 1 <;> ring
  have hl : 0 ≤ Real.log (Problem520.harperBlockEndpoint a : ℝ) :=
    zero_le_one.trans (Problem520.one_le_log_harperBlockEndpoint a)
  have hh := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq hl] at hh
  exact hh

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePrimeTail.lean.
section

open Finset Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144




theorem candidate_exists_growingHeight_primeBlockPartial_bound :
    ∃ K > 0, ∃ J : ℕ, ∀ start j y : ℕ, J ≤ start → start ≤ j →
      Problem520.harperBlockEndpoint j ≤ y →
      y ≤ Problem520.harperBlockEndpoint (j + 1) →
      ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ candidateCovarianceHeightWindow start →
        |∑ p ∈ (Ioc (Problem520.harperBlockEndpoint j) y).filter Nat.Prime,
          Real.cos (τ * Real.log (p : ℝ)) / p| ≤
          (2 / |τ|) * Problem520.invLog (Problem520.harperBlockEndpoint j) +
            K * Problem520.invLog (Problem520.harperBlockEndpoint j) ^ 2 := by
  obtain ⟨c, hc, C, hC, X, hX2, htheta⟩ := Problem520.exists_mediumThetaError
  have hBX := ((tendsto_natCast_atTop_atTop.comp
    Problem520.strictMono_harperBlockEndpoint.tendsto_atTop).eventually_ge_atTop X)
  obtain ⟨JX, hJX⟩ := eventually_atTop.mp hBX
  obtain ⟨Jt, hJt⟩ := eventually_atTop.mp
    (candidate_eventually_heightWindow_mul_theta_le hc hC.le)
  refine ⟨4 * (C + 1), by positivity, max JX Jt, ?_⟩
  intro start j y hstart hsj hAy hyB τ hτ hτwin
  let A := Problem520.harperBlockEndpoint j
  let B := Problem520.harperBlockEndpoint (j + 1)
  let δ := Problem520.harperScheduledThetaEnvelope c C j
  let ell := Problem520.invLog A
  have hA2 : 2 ≤ A := by have := Problem520.harperBlockEndpoint_ge_sixteen j; omega
  have hAB : A ≤ B := Problem520.monotone_harperBlockEndpoint (by omega)
  have hAp : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hδ : 0 ≤ δ := Problem520.harperScheduledThetaEnvelope_nonneg hC.le j
  have hell : 0 ≤ ell := (Problem520.invLog_harperBlockEndpoint_pos j).le
  have hell1 : ell ≤ 1 := Problem520.invLog_harperBlockEndpoint_le_one j
  have hθ : ∀ x ∈ Set.Icc (A : ℝ) y, |Problem520.thetaError x| ≤ δ * x := by
    intro x hx
    exact Problem520.thetaError_le_mediumThetaBlockDelta hc hC.le htheta hA2 hAB
      (hJX j (by omega)) ⟨hx.1, hx.2.trans (by exact_mod_cast hyB)⟩
  have hraw := Problem520.abs_primeOscillation_le_of_thetaError hA2 hAy hτ hδ hθ
  have hratio : (B : ℝ) / A = A := by
    dsimp only [B, A]
    rw [Problem520.harperBlockEndpoint_succ]
    push_cast
    field_simp
  have hlogle : Real.log ((y : ℝ) / A) ≤ Real.log (A : ℝ) := by
    calc
      _ ≤ Real.log ((B : ℝ) / A) :=
        Real.log_le_log (div_pos (hAp.trans_le (by exact_mod_cast hAy)) hAp)
          (div_le_div_of_nonneg_right (by exact_mod_cast hyB) hAp.le)
      _ = _ := congrArg Real.log hratio
  have hcancel : Real.log (A : ℝ) * ell = 1 :=
    mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one
      (Problem520.one_le_log_harperBlockEndpoint j)).ne'
  have hwin1 : 1 ≤ candidateCovarianceHeightWindow j := by
    unfold candidateCovarianceHeightWindow
    exact Real.one_le_exp (by positivity)
  have hτj : |τ| ≤ candidateCovarianceHeightWindow j :=
    hτwin.trans (candidateCovarianceHeightWindow_monotone hsj)
  have hcoef : 2 * ell + 1 + |τ| ≤ 4 * candidateCovarianceHeightWindow j := by
    linarith
  have hθj := hJt j (by omega)
  change |∑ p ∈ (Ioc A y).filter Nat.Prime,
    Real.cos (τ * Real.log (p : ℝ)) / p| ≤ _
  calc
    _ ≤ (2 / |τ| + 2 * δ + δ * (1 + |τ|) *
        Real.log ((y : ℝ) / A)) * ell := hraw
    _ ≤ (2 / |τ| + 2 * δ + δ * (1 + |τ|) *
        Real.log (A : ℝ)) * ell := by gcongr
    _ = (2 / |τ|) * ell + 2 * δ * ell +
        δ * (1 + |τ|) * (Real.log (A : ℝ) * ell) := by ring
    _ = (2 / |τ|) * ell + δ * (2 * ell + 1 + |τ|) := by rw [hcancel]; ring
    _ ≤ (2 / |τ|) * ell + 4 * (candidateCovarianceHeightWindow j * δ) := by
      nlinarith [mul_le_mul_of_nonneg_left hcoef hδ]
    _ ≤ _ := by
      dsimp only [δ, ell, A] at *
      nlinarith [hθj]




theorem candidate_exists_growingHeight_primeTail_bound :
    ∃ C > 0, ∃ J : ℕ, ∀ start y : ℕ, J ≤ start →
      Problem520.harperBlockEndpoint start ≤ y →
      ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ candidateCovarianceHeightWindow start →
        |∑ p ∈ (Ioc (Problem520.harperBlockEndpoint start) y).filter Nat.Prime,
          Real.cos (τ * Real.log (p : ℝ)) / p| ≤
          (4 / |τ|) * Problem520.invLog (Problem520.harperBlockEndpoint start) +
            C * Problem520.invLog (Problem520.harperBlockEndpoint start) ^ 2 := by
  obtain ⟨K, hK, J, hblock⟩ := candidate_exists_growingHeight_primeBlockPartial_bound
  refine ⟨2 * K, by positivity, J, ?_⟩
  intro start y hstart hy τ hτ hτwin
  let ell : ℕ → ℝ := fun j => Problem520.invLog (Problem520.harperBlockEndpoint j)
  let P : ℕ → ℝ := fun j => (4 / |τ|) * ell j + 2 * K * ell j ^ 2
  have hP0 (j : ℕ) : 0 ≤ P j := by
    have := (Problem520.invLog_harperBlockEndpoint_pos j).le
    dsimp only [P, ell]
    positivity
  have hell (j : ℕ) : ell (j + 1) = ell j / 2 := by
    dsimp only [ell]
    rw [Problem520.invLog_harperBlockEndpoint_eq,
      Problem520.invLog_harperBlockEndpoint_eq, pow_succ]
    ring
  have hstep (j : ℕ) : (2 / |τ|) * ell j + K * ell j ^ 2 + P (j + 1) ≤ P j := by
    dsimp only [P]
    rw [hell]
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg hK.le (sq_nonneg (ell j))]
  have hpartial (j z : ℕ) (hj : start ≤ j)
      (hz : Problem520.harperBlockEndpoint j ≤ z)
      (hz' : z ≤ Problem520.harperBlockEndpoint (j + 1)) :
      |∑ p ∈ (Ioc (Problem520.harperBlockEndpoint j) z).filter Nat.Prime,
        Real.cos (τ * Real.log (p : ℝ)) / p| ≤ (2 / |τ|) * ell j + K * ell j ^ 2 :=
    hblock start j z hstart hj hz hz' τ hτ hτwin
  have htotal (n : ℕ) : ∀ j : ℕ, start ≤ j → ∀ z : ℕ,
      Problem520.harperBlockEndpoint j ≤ z →
      z ≤ Problem520.harperBlockEndpoint (j + n) →
      |∑ p ∈ (Ioc (Problem520.harperBlockEndpoint j) z).filter Nat.Prime,
        Real.cos (τ * Real.log (p : ℝ)) / p| ≤ P j := by
    induction n with
    | zero =>
        intro j hj z hz hz'
        have he : z = Problem520.harperBlockEndpoint j := by simpa using Nat.le_antisymm hz' hz
        subst z
        simpa using hP0 j
    | succ n ih =>
        intro j hj z hz hz'
        by_cases hshort : z ≤ Problem520.harperBlockEndpoint (j + 1)
        · exact (hpartial j z hj hz hshort).trans
            ((le_add_of_nonneg_right (hP0 (j + 1))).trans (hstep j))
        · have hnext : Problem520.harperBlockEndpoint (j + 1) ≤ z := by omega
          have hAB : Problem520.harperBlockEndpoint j ≤
              Problem520.harperBlockEndpoint (j + 1) :=
            Problem520.monotone_harperBlockEndpoint (by omega)
          have hrest := ih (j + 1) (by omega) z hnext (by
            simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz')
          have hsplit : (∑ p ∈ (Ioc (Problem520.harperBlockEndpoint j) z).filter Nat.Prime,
              Real.cos (τ * Real.log (p : ℝ)) / p) =
              (∑ p ∈ (Ioc (Problem520.harperBlockEndpoint j)
                (Problem520.harperBlockEndpoint (j + 1))).filter Nat.Prime,
                Real.cos (τ * Real.log (p : ℝ)) / p) +
              (∑ p ∈ (Ioc (Problem520.harperBlockEndpoint (j + 1)) z).filter Nat.Prime,
                Real.cos (τ * Real.log (p : ℝ)) / p) := by
            simp only [Finset.sum_filter]
            exact (Finset.sum_Ioc_consecutive _ hAB hnext).symm
          rw [hsplit]
          exact (abs_add_le _ _).trans
            ((add_le_add (hpartial j _ hj hAB le_rfl) hrest).trans (hstep j))
  exact htotal y start le_rfl y hy
    ((Nat.le_add_left y start).trans (Problem520.strictMono_harperBlockEndpoint.id_le (start + y)))

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGrowingHeightMoments.lean.
section

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Erdos.Problem1144

noncomputable section





theorem candidate_exists_growingHeight_variance_quarter_half :
    ∃ J : ℕ, ∀ start j M y : ℕ, J ≤ start → start ≤ j →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ u : ℝ,
      |u - t| * Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) ≤ (1 / 64 : ℝ) →
      (1 / 4 : ℝ) < Problem520.harperLinearBlockVariance y
        (Problem520.harperScheduledPrimeBlock y j) t u ∧
      Problem520.harperLinearBlockVariance y
        (Problem520.harperScheduledPrimeBlock y j) t u < (1 / 2 : ℝ) := by
  obtain ⟨K, hK, Jo, ho⟩ := candidate_exists_growingHeight_oscillation_bound
  have hsmall : ∀ᶠ j : ℕ in atTop,
      (1 / 2 : ℝ) ^ j + K * (1 / 2 : ℝ) ^ (2 * j) < (1 / 1000 : ℝ) := by
    have hq : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hq2 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j)) atTop (𝓝 0) := by
      convert hq.pow 2 using 1
      · funext j
        rw [← pow_mul, Nat.mul_comm]
      · norm_num
    have h := hq.add (hq2.const_mul K)
    simpa only [mul_zero, add_zero] using
      (tendsto_order.mp h).2 (1 / 1000 : ℝ) (by norm_num)
  obtain ⟨Js, hs⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨Jmass, hmass⟩ := Problem520.exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
    (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨Jloss, hloss⟩ := Problem520.exists_eventually_harperScheduledVarianceBiasLoss_lt
    (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨Jinv, hinv⟩ := Problem520.exists_eventually_harperScheduledPrimeBlock_inv_bounds
  refine ⟨max Jo (max Js (max Jmass (max Jloss Jinv))), ?_⟩
  intro start j M y hstart hsj hM hy t htlo hthi u hu
  have hosc := (ho start j M y (by omega) hsj hM hy t htlo hthi).trans_lt (hs j (by omega))
  have hrec := hmass j (by omega) y hy
  have hbias := hloss j (by omega) y hy t
  have hbias0 := Problem520.harperScheduledVarianceBiasLoss_nonneg y j t
  have hdiag : (1 / 3 : ℝ) < Problem520.harperLinearBlockVariance y
      (Problem520.harperScheduledPrimeBlock y j) t t ∧
      Problem520.harperLinearBlockVariance y
        (Problem520.harperScheduledPrimeBlock y j) t t < (3 / 8 : ℝ) := by
    rw [Problem520.harperScheduledDiagonalVariance_eq_cosineMass_sub_biasLoss,
      Problem520.sum_harperScheduledPrimeBlock_cos_sq_div]
    change |Problem520.harperScheduledOscillationMass y j (2 * t)| < _ at hosc
    have hoL := neg_lt_of_abs_lt hosc
    have hoU := lt_of_abs_lt hosc
    have hrL := neg_lt_of_abs_lt hrec
    have hrU := lt_of_abs_lt hrec
    unfold Problem520.harperScheduledOscillationMass at hoL hoU
    constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hperturb := Problem520.abs_harperScheduledLinearBlockVariance_sub_diagonal_le_three_mul
    y j t u (1 / 64 : ℝ) (by norm_num) (hinv j (by omega) y hy).2 hu
  have hlo := neg_le_of_abs_le hperturb
  have hhi := le_of_abs_le hperturb
  constructor <;> nlinarith [hdiag.1, hdiag.2]



theorem candidate_exists_growingHeight_diagonalDrift_close :
    ∃ D ≥ 0, ∃ J : ℕ, ∀ start n M y : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
      |Problem520.harperLogMainBlockMean y
        (Problem520.harperScheduledPrimeRangeFrom y start n) t t - (n : ℝ) * Real.log 2| ≤ D := by
  obtain ⟨K, hK, Jo, ho⟩ := candidate_exists_growingHeight_oscillation_bound
  obtain ⟨c, hc, C, hC, Jb, hb⟩ := Problem520.exists_harperScheduledCumulativeReciprocalSquareBounds
  let R := ∑' j : ℕ, Problem520.harperScheduledReciprocalEnvelope c C j
  let Q := ∑' j : ℕ, Problem520.harperScheduledSquareEnvelope j
  have hR : 0 ≤ R := tsum_nonneg (Problem520.harperScheduledReciprocalEnvelope_nonneg hC.le)
  have hQ : 0 ≤ Q := tsum_nonneg Problem520.harperScheduledSquareEnvelope_nonneg
  refine ⟨R + (1 + K) + 2 * Q, by positivity, max Jo Jb, ?_⟩
  intro start n M y hstart hM hy t htlo hthi
  have hbase := hb start n y (by omega) hy
  have hrec := hbase.1.trans (Problem520.harperScheduledErrorTail_le_tsum
    (Problem520.harperScheduledReciprocalEnvelope_nonneg hC.le)
    (Problem520.summable_harperScheduledReciprocalEnvelope hc hC.le) start)
  have hsq := hbase.2.trans (Problem520.harperScheduledErrorTail_le_tsum
    Problem520.harperScheduledSquareEnvelope_nonneg
    Problem520.summable_harperScheduledSquareEnvelope start)
  have hosc : (∑ i : Fin n,
      |Problem520.harperScheduledOscillationMass y (start + i.val) (2 * t)|) ≤ 2 * (1 + K) := by
    calc
      _ ≤ ∑ i : Fin n, (1 + K) * (1 / 2 : ℝ) ^ i.val := by
        apply Finset.sum_le_sum
        intro i hi
        have h := ho start (start + i.val) M y (by omega) (by omega) hM
          ((Problem520.monotone_harperBlockEndpoint (by omega)).trans hy) t htlo hthi
        have hpow1 : (1 / 2 : ℝ) ^ (start + i.val) ≤ (1 / 2 : ℝ) ^ i.val :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow2 : (1 / 2 : ℝ) ^ (2 * (start + i.val)) ≤ (1 / 2 : ℝ) ^ i.val :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow2 hK])
      _ = (1 + K) * ∑ i : Fin n, (1 / 2 : ℝ) ^ i.val := by rw [Finset.mul_sum]
      _ ≤ (1 + K) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 / 2 : ℝ) ^ i) n]
        exact sum_geometric_two_le n
      _ = _ := by ring
  have hcor : (∑ i : Fin n, Problem520.harperScheduledDiagonalCorrection y (start + i.val) t) ≤
      2 * Q := by
    calc
      _ ≤ ∑ i : Fin n, 2 * Problem520.harperScheduledSquareMass y (start + i.val) :=
        Finset.sum_le_sum fun i hi => Problem520.harperScheduledDiagonalCorrection_le_twice_squareMass y _ t
      _ = 2 * ∑ i : Fin n, Problem520.harperScheduledSquareMass y (start + i.val) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hcor0 : 0 ≤ ∑ i : Fin n, Problem520.harperScheduledDiagonalCorrection y (start + i.val) t :=
    Finset.sum_nonneg fun i hi => Problem520.harperScheduledDiagonalCorrection_nonneg y _ t
  have hid : Problem520.harperLogMainBlockMean y
      (Problem520.harperScheduledPrimeRangeFrom y start n) t t =
      (∑ i : Fin n, Problem520.harperScheduledReciprocalMass y (start + i.val)) +
      (1 / 2 : ℝ) * (∑ i : Fin n, Problem520.harperScheduledOscillationMass y (start + i.val) (2 * t)) -
      ∑ i : Fin n, Problem520.harperScheduledDiagonalCorrection y (start + i.val) t := by
    rw [← Problem520.sum_harperLogMainBlockMean_eq_rangeFrom,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => Problem520.harperLogMainBlockMean y
        (Problem520.harperScheduledPrimeBlock y (start + i)) t t) n]
    simp only [Problem520.harperScheduledDiagonalMainMean_eq,
      Problem520.harperScheduledReciprocalMass, Problem520.harperScheduledOscillationMass,
      Problem520.harperScheduledDiagonalCorrection]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hoscAbs : |∑ i : Fin n, Problem520.harperScheduledOscillationMass y (start + i.val) (2 * t)| ≤
      2 * (1 + K) := (Finset.abs_sum_le_sum_abs _ _).trans hosc
  rw [hid, abs_le]
  rw [abs_le] at hrec hoscAbs
  change -R ≤ _ ∧ _ ≤ R at hrec
  constructor <;> linarith [hrec.1, hrec.2, hoscAbs.1, hoscAbs.2]

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinScheduledCDF.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval

namespace Erdos
namespace Problem1144

noncomputable section













theorem norm_charFun_harperRankinScheduledBlockLaw_sub_gaussian_le_explicit
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t u T v : ℝ)
    (hv : |v| ≤ T)
    (hfrequency : 2 * T ≤
      Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    ‖charFun (harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u) v -
        charFun (harperRankinGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u) v‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * |v| ^ 3 + (1 / 2 : ℝ) * |v| ^ 4) := by
  let S := Problem520.harperScheduledPrimeBlock y j
  have hsmall : ∀ p ∈ S,
      |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1 := by
    intro p hpS
    have hpA := (Problem520.mem_harperScheduledPrimeBlock p).mp hpS |>.1
    have hp0 : 0 < p.1 := by
      have := Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpS
      omega
    have hpR : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp0
    have hsqrtp : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.2 hpR
    have hsqrtMono :
        Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) ≤
          Real.sqrt (p.1 : ℝ) := by
      exact Real.sqrt_le_sqrt (by exact_mod_cast hpA.le)
    have htwo : 2 * |v| ≤ Real.sqrt (p.1 : ℝ) := by
      calc
        2 * |v| ≤ 2 * T := mul_le_mul_of_nonneg_left hv (by norm_num)
        _ ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) := hfrequency
        _ ≤ Real.sqrt (p.1 : ℝ) := hsqrtMono
    rw [show |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) =
        (2 * |v|) / Real.sqrt (p.1 : ℝ) by ring]
    exact (div_le_one hsqrtp).2 htwo
  have hquad : ∀ p ∈ S,
      harperRankinPrimeGaussianQuadratic p.1 a t u v ≤ 1 / 2 := by
    intro p hpS
    have hpA := (Problem520.mem_harperScheduledPrimeBlock p).mp hpS |>.1
    have hp0 : 0 < p.1 := by
      have := Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpS
      omega
    have hpR : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp0
    have hsqrtMono :
        Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) ≤
          Real.sqrt (p.1 : ℝ) := by
      exact Real.sqrt_le_sqrt (by exact_mod_cast hpA.le)
    have hvroot : |v| ≤ Real.sqrt (p.1 : ℝ) := by
      calc
        |v| ≤ T := hv
        _ ≤ 2 * T := by
          have hT : 0 ≤ T := (abs_nonneg v).trans hv
          linarith
        _ ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) := hfrequency
        _ ≤ Real.sqrt (p.1 : ℝ) := hsqrtMono
    have hvSq : v ^ 2 ≤ (p.1 : ℝ) := by
      rw [← Real.sq_sqrt hpR.le, ← sq_abs v]
      exact pow_le_pow_left₀ (abs_nonneg v) hvroot 2
    have hvar := harperRankinCenteredLinearPrimeVariance_le_inv
      (show 1 ≤ p.1 by omega) ha t u
    unfold harperRankinPrimeGaussianQuadratic
    calc
      v ^ 2 * harperRankinCenteredLinearPrimeVariance p.1 a t u / 2 ≤
          v ^ 2 * (p.1 : ℝ)⁻¹ / 2 := by gcongr
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
        rw [mul_inv_le_iff₀ hpR]
        simpa using hvSq
  have hbase :=
    norm_harperRankinScheduledBlockCharacteristic_sub_gaussian_le
      y j ha t u v hsmall hquad
  rw [← charFun_harperRankinCenteredLinearBlockLaw,
    ← charFun_harperRankinGaussianBlockLaw,
    sum_harperRankinPrimeGaussianQuadratic_sq_eq_quartic] at hbase
  have hbudget :=
    harperRankinBlockGaussianQuarticBudget_scheduled_le y j ha t u
  calc
    ‖charFun (harperRankinCenteredLinearBlockLaw y S a t u) v -
        charFun (harperRankinGaussianBlockLaw y S a t u) v‖ ≤
      16 * |v| ^ 3 *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ +
        harperRankinBlockGaussianQuarticBudget y S a t u * |v| ^ 4 :=
      hbase
    _ ≤ 16 * |v| ^ 3 *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ +
        ((1 / 2 : ℝ) *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) *
            |v| ^ 4 := by gcongr
    _ = (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * |v| ^ 3 + (1 / 2 : ℝ) * |v| ^ 4) := by ring


theorem harperRankinScheduledBlockEsseenIntegral_le_explicit
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t u T : ℝ)
    (hT : 0 ≤ T)
    (hfrequency : 2 * T ≤
      Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    Problem520.harperEsseenIntegral
        (charFun (harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u))
        (charFun (harperRankinGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u)) T ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (32 * T ^ 3 + T ^ 4) := by
  have hbase := Problem520.harperEsseenIntegral_le_of_cubic_quartic
    (φ := charFun (harperRankinCenteredLinearBlockLaw y
      (Problem520.harperScheduledPrimeBlock y j) a t u))
    (ψ := charFun (harperRankinGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y j) a t u))
    (A := 16 *
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹)
    (B := (1 / 2 : ℝ) *
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹)
    continuous_charFun continuous_charFun
    (by positivity) (by positivity) hT
    (fun v hv ↦ by
      have h :=
        norm_charFun_harperRankinScheduledBlockLaw_sub_gaussian_le_explicit
          y j ha t u T v hv hfrequency
      calc
        ‖charFun (harperRankinCenteredLinearBlockLaw y
              (Problem520.harperScheduledPrimeBlock y j) a t u) v -
            charFun (harperRankinGaussianBlockLaw y
              (Problem520.harperScheduledPrimeBlock y j) a t u) v‖ ≤
            (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
              (16 * |v| ^ 3 + (1 / 2 : ℝ) * |v| ^ 4) := h
        _ = (16 *
              (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) *
                |v| ^ 3 +
            ((1 / 2 : ℝ) *
              (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) *
                |v| ^ 4 := by ring)
  calc
    Problem520.harperEsseenIntegral
        (charFun (harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u))
        (charFun (harperRankinGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u)) T ≤
      2 * T *
        ((16 * (Real.sqrt
          (Problem520.harperBlockEndpoint j : ℝ))⁻¹) * T ^ 2 +
          ((1 / 2 : ℝ) * (Real.sqrt
            (Problem520.harperBlockEndpoint j : ℝ))⁻¹) * T ^ 3) := hbase
    _ = (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (32 * T ^ 3 + T ^ 4) := by ring

theorem integrableOn_harperRankinScheduledBlockLawEsseenIntegrand
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t u T : ℝ)
    (hT : 0 ≤ T)
    (hfrequency : 2 * T ≤
      Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    IntegrableOn
      (Problem520.harperEsseenIntegrand
        (charFun (harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u))
        (charFun (harperRankinGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u)))
      (Icc (-T) T) := by
  refine Problem520.integrableOn_harperEsseenIntegrand_of_cubic_quartic
    continuous_charFun continuous_charFun
    (A := 16 *
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹)
    (B := (1 / 2 : ℝ) *
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹)
    (by positivity) (by positivity) hT ?_
  intro v hv
  have h :=
    norm_charFun_harperRankinScheduledBlockLaw_sub_gaussian_le_explicit
      y j ha t u T v hv hfrequency
  calc
    ‖charFun (harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u) v -
        charFun (harperRankinGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u) v‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * |v| ^ 3 + (1 / 2 : ℝ) * |v| ^ 4) := h
    _ = (16 *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 3 +
        ((1 / 2 : ℝ) *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 4 := by
      ring


theorem abs_harperRankinScheduledBlockSmooth_sub_gaussian_le
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t u T : ℝ)
    (hT : 0 < T)
    (hfrequency : 2 * T ≤
      Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))
    (x : ℝ) :
    |Problem520.harperSmooth (Problem520.harperFejerMeasureScaled T)
          (cdf (harperRankinCenteredLinearBlockLaw y
            (Problem520.harperScheduledPrimeBlock y j) a t u)) x -
        Problem520.harperSmooth (Problem520.harperFejerMeasureScaled T)
          (cdf (harperRankinGaussianBlockLaw y
            (Problem520.harperScheduledPrimeBlock y j) a t u)) x| ≤
      (2 * Real.pi)⁻¹ *
        (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
          (32 * T ^ 3 + T ^ 4) := by
  let mu := harperRankinCenteredLinearBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) a t u
  let nu := harperRankinGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) a t u
  have hidentity :=
    harperRankinCenteredLinearBlock_fejerSmoothedCDFIdentity y
      (Problem520.harperScheduledPrimeBlock y j) a t u hT
  have hInt := integrableOn_harperRankinScheduledBlockLawEsseenIntegrand
    y j ha t u T hT.le hfrequency
  have hsmooth := Problem520.abs_harperSmooth_fejer_sub_le_of_identity
    mu nu T (by simpa only [mu, nu] using hidentity)
      (by simpa only [mu, nu] using hInt) x
  have hEsseen := harperRankinScheduledBlockEsseenIntegral_le_explicit
    y j ha t u T hT.le hfrequency
  change |Problem520.harperSmooth (Problem520.harperFejerMeasureScaled T)
      (cdf mu) x -
      Problem520.harperSmooth (Problem520.harperFejerMeasureScaled T)
        (cdf nu) x| ≤ _
  exact hsmooth.trans (by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hEsseen
        (by positivity : 0 ≤ (2 * Real.pi)⁻¹))

theorem inv_sqrt_le_two_of_one_fourth_lt
    {v : ℝ} (hv : (1 / 4 : ℝ) < v) :
    (Real.sqrt v)⁻¹ ≤ 2 := by
  have hquarter : (1 / 2 : ℝ) ^ 2 ≤ v := by nlinarith
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt v :=
    (Real.le_sqrt' (by norm_num)).2 hquarter
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsqrt
  norm_num at hinv ⊢
  exact hinv



theorem harperRankinScheduledBlockCDFDistance_le_strong
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t u : ℝ)
    (hvariance : (1 / 4 : ℝ) <
      harperRankinLinearBlockVariance y
        (Problem520.harperScheduledPrimeBlock y j) a t u) :
    Problem520.harperCDFDistance
        (harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u)
        (harperRankinGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a t u) ≤
      130 / Problem520.harperScheduledStrongComparisonFrequency j := by
  let T := Problem520.harperScheduledStrongComparisonFrequency j
  let V := harperRankinLinearBlockVariance y
    (Problem520.harperScheduledPrimeBlock y j) a t u
  let mu := harperRankinCenteredLinearBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) a t u
  let nu := harperRankinGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) a t u
  let M : ℝ := (Real.sqrt V)⁻¹
  let epsilon : ℝ := (2 * Real.pi)⁻¹ *
    (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
      (32 * T ^ 3 + T ^ 4)
  have hT : 0 < T := Problem520.harperScheduledStrongComparisonFrequency_pos j
  have hfrequency : 2 * T ≤
      Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) :=
    Problem520.harperScheduledStrongComparisonFrequency_condition j
  have hvarianceNN :
      harperRankinLinearBlockVarianceNNReal y
        (Problem520.harperScheduledPrimeBlock y j) a t u ≠ 0 := by
    intro hzero
    have hcoezero : V = 0 := by
      simpa only [V, coe_harperRankinLinearBlockVarianceNNReal, NNReal.coe_zero] using
        congrArg ((↑·) : NNReal → ℝ) hzero
    linarith
  have hLip : ∀ x z, |cdf nu x - cdf nu z| ≤ M * |x - z| := by
    intro x z
    dsimp [nu, M, V, harperRankinGaussianBlockLaw]
    exact Problem520.abs_cdf_gaussianReal_sub_le_inv_sqrt
      0 hvarianceNN x z
  have hsmooth : ∀ x,
      |Problem520.harperSmooth (Problem520.harperFejerMeasureScaled T)
          (cdf mu) x -
        Problem520.harperSmooth (Problem520.harperFejerMeasureScaled T)
          (cdf nu) x| ≤ epsilon := by
    intro x
    dsimp [mu, nu, epsilon]
    exact abs_harperRankinScheduledBlockSmooth_sub_gaussian_le
      y j ha t u T hT hfrequency x
  have hbase := Problem520.harperCDFDistance_le_of_smooth_le
    mu nu (Problem520.harperFejerMeasureScaled T)
    (M := M) (δ := 8 / T) (α := (1 / 4 : ℝ)) (ε := epsilon)
    hLip (by dsimp [M, V]; positivity) (by positivity) (by norm_num)
    (Problem520.harperFejerMeasureScaled_tail_le_quarter hT) hsmooth
  have hkernel :=
    Problem520.harperScheduledStrongComparisonFrequency_kernel_budget j
  have hkernel' :
      (2 * Real.pi)⁻¹ *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
            (32 * T ^ 3 + T ^ 4) ≤ 33 / T := by
    calc
      (2 * Real.pi)⁻¹ *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
            (32 * T ^ 3 + T ^ 4) =
        (2 * Real.pi)⁻¹ *
          ((Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
            (32 * T ^ 3 + T ^ 4)) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * (33 / T) := by gcongr
      _ ≤ 1 * (33 / T) := by
        gcongr
        exact Problem520.fejer_coefficient_le_one
      _ = 33 / T := by ring
  have hvarinv : M ≤ 2 := by
    dsimp [M, V]
    exact inv_sqrt_le_two_of_one_fourth_lt hvariance
  have hvarianceTerm : 16 * M / T ≤ 32 / T := by
    rw [div_le_div_iff_of_pos_right hT]
    nlinarith
  change Problem520.harperCDFDistance mu nu ≤ _
  calc
    Problem520.harperCDFDistance mu nu ≤
        (epsilon + 2 * M * (8 / T)) /
          (1 - 2 * (1 / 4 : ℝ)) := hbase
    _ = 2 * (epsilon + 16 * M / T) := by ring
    _ ≤ 2 * (33 / T + 32 / T) := by
      gcongr
    _ = 130 / T := by ring
    _ = 130 / Problem520.harperScheduledStrongComparisonFrequency j := rfl





theorem exists_gap_sum_harperRankinScheduledCentralBandCDFDistance_le
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ gap J : ℕ, ∀ d start n y : ℕ, J + d ≤ start →
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
          (∑ k ∈ Finset.range n,
            2 * Problem520.harperCDFDistance
              (harperRankinCenteredLinearBlockLaw y
                (Problem520.harperScheduledPrimeBlock y (start + k))
                (4 * V / Real.log (y : ℝ)) t t)
              (harperRankinGaussianBlockLaw y
                (Problem520.harperScheduledPrimeBlock y (start + k))
                (4 * V / Real.log (y : ℝ)) t t)) ≤
            520 /
              Problem520.harperScheduledStrongComparisonFrequency start := by
  obtain ⟨gap, J, hwindow⟩ :=
    exists_gap_harperRankinScheduledCentralBandVarianceWindow V hV
  refine ⟨gap, J, ?_⟩
  intro d start n y hstart hy t htLower htUpper
  have hyOne : 1 < y := by
    have hbase := Problem520.harperBlockEndpoint_ge_sixteen
      (start + n + gap)
    omega
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  have hpoint : ∀ k ∈ Finset.range n,
      2 * Problem520.harperCDFDistance
          (harperRankinCenteredLinearBlockLaw y
            (Problem520.harperScheduledPrimeBlock y (start + k))
            (4 * V / Real.log (y : ℝ)) t t)
          (harperRankinGaussianBlockLaw y
            (Problem520.harperScheduledPrimeBlock y (start + k))
            (4 * V / Real.log (y : ℝ)) t t) ≤
        2 * (130 /
          Problem520.harperScheduledStrongComparisonFrequency (start + k)) := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hfar :
        Problem520.harperBlockEndpoint (start + k + gap + 1) ≤ y := by
      exact (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
    have hvar := hwindow d (start + k) y
      (by omega) hfar t htLower htUpper
    gcongr
    exact harperRankinScheduledBlockCDFDistance_le_strong
      y (start + k) ha t t hvar.1
  calc
    (∑ k ∈ Finset.range n,
      2 * Problem520.harperCDFDistance
        (harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + k))
          (4 * V / Real.log (y : ℝ)) t t)
        (harperRankinGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + k))
          (4 * V / Real.log (y : ℝ)) t t)) ≤
      ∑ k ∈ Finset.range n,
        2 * (130 /
          Problem520.harperScheduledStrongComparisonFrequency (start + k)) := by
      exact Finset.sum_le_sum hpoint
    _ = 2 * (∑ k ∈ Finset.range n,
        130 /
          Problem520.harperScheduledStrongComparisonFrequency (start + k)) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (260 /
        Problem520.harperScheduledStrongComparisonFrequency start) := by
      gcongr
      exact Problem520.sum_harperScheduledStrongComparisonBudget_le start n
    _ = 520 /
        Problem520.harperScheduledStrongComparisonFrequency start := by ring

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperEconomicalMomentIteration.lean.
section

namespace Erdos
namespace Problem520















theorem rpow_le_rpow_twoThird_add_self
    {z q : ℝ} (hz : 0 ≤ z)
    (hqLower : harperTwoThird ≤ q) (hqUpper : q ≤ 1) :
    z ^ q ≤ z ^ harperTwoThird + z := by
  rcases hz.eq_or_lt with rfl | hzPos
  · have htwo : 0 < harperTwoThird := by norm_num [harperTwoThird]
    have hq : 0 < q := htwo.trans_le hqLower
    simp [Real.zero_rpow hq.ne', Real.zero_rpow htwo.ne']
  by_cases hzOne : z ≤ 1
  · have hpow : z ^ q ≤ z ^ harperTwoThird :=
      Real.rpow_le_rpow_of_exponent_ge hzPos hzOne hqLower
    exact hpow.trans (le_add_of_nonneg_right hz)
  · have hzGe : 1 ≤ z := le_of_not_ge hzOne
    have hpow : z ^ q ≤ z ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hzGe hqUpper
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hz _))



theorem harperDyadicMomentGap_mul_sqrt_nat_le_two_at_length
    {n : ℕ} (hn : 1 ≤ n) :
    harperDyadicMomentGap n * Real.sqrt (n : ℝ) ≤ 2 := by
  rw [harperDyadic_paper_stop_iff]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith
  have hpowNat : n ≤ 2 ^ n := harper_self_le_two_pow n
  have hpowReal : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hpowNat
  calc
    Real.sqrt (n : ℝ) / 6 ≤ (n : ℝ) := by nlinarith
    _ ≤ (2 : ℝ) ^ n := hpowReal




theorem harperDyadicMomentWeight_sqrt_nat_initial_le_of_scale
    {scale : ℝ} {n : ℕ}
    (hscale : 0 < scale) (hn : 1 ≤ n)
    (hcompare : scale ≤ 4 * (n : ℝ)) :
    harperDyadicMomentWeight (Real.sqrt (n : ℝ)) 0 ≤
      (3 : ℝ) ^ (2 / 3 : ℝ) * 4 ^ ((1 : ℝ) / 3) *
        scale ^ (-(1 : ℝ) / 3) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  rw [harperDyadicMomentWeight_sqrt_initial hnPos]
  have hpath := rpow_neg_one_third_le_of_scale_le_four_mul_path
    hscale hnPos hcompare
  calc
    (3 : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (3 : ℝ) ^ (2 / 3 : ℝ) *
          (4 ^ ((1 : ℝ) / 3) * scale ^ (-(1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hpath (by positivity)
    _ = (3 : ℝ) ^ (2 / 3 : ℝ) * 4 ^ ((1 : ℝ) / 3) *
        scale ^ (-(1 : ℝ) / 3) := by ring




theorem rpow_div_nat_twoThird_le_of_scale_le_four_mul
    {A scale : ℝ} {n : ℕ}
    (hA : 0 ≤ A) (hscale : 0 < scale) (hn : 1 ≤ n)
    (hcompare : scale ≤ 4 * (n : ℝ)) :
    (A / (n : ℝ)) ^ harperTwoThird ≤
      A ^ harperTwoThird * 4 ^ ((1 : ℝ) / 3) *
        scale ^ (-(1 : ℝ) / 3) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpowCompare :
      (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    exact Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)
  have hscalePow := rpow_neg_one_third_le_of_scale_le_four_mul_path
    hscale hnPos hcompare
  have hdenPowPos : 0 < (n : ℝ) ^ harperTwoThird :=
    Real.rpow_pos_of_pos hnPos _
  rw [Real.div_rpow hA (Nat.cast_nonneg n) harperTwoThird]
  calc
    A ^ harperTwoThird / (n : ℝ) ^ harperTwoThird =
        A ^ harperTwoThird * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [harperTwoThird, div_eq_mul_inv,
        ← Real.rpow_neg hnPos.le]
      ring_nf
    _ ≤ A ^ harperTwoThird * (n : ℝ) ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hpowCompare (Real.rpow_nonneg hA _)
    _ ≤ A ^ harperTwoThird *
        (4 ^ ((1 : ℝ) / 3) * scale ^ (-(1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hscalePow (Real.rpow_nonneg hA _)
    _ = A ^ harperTwoThird * 4 ^ ((1 : ℝ) / 3) *
        scale ^ (-(1 : ℝ) / 3) := by ring


theorem rpow_div_nat_twoThird_le_of_scale_le_mul
    {A scale factor : ℝ} {n : ℕ}
    (hA : 0 ≤ A) (hscale : 0 < scale) (hfactor : 0 < factor)
    (hn : 1 ≤ n) (hcompare : scale ≤ factor * (n : ℝ)) :
    (A / (n : ℝ)) ^ harperTwoThird ≤
      A ^ harperTwoThird * factor ^ ((1 : ℝ) / 3) *
        scale ^ (-(1 : ℝ) / 3) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpowCompare :
      (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)
  have hquotient : scale / factor ≤ (n : ℝ) := by
    exact (div_le_iff₀ hfactor).2 (by simpa [mul_comm] using hcompare)
  have hquotientPos : 0 < scale / factor := div_pos hscale hfactor
  have hmono :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
      (show (-(1 : ℝ) / 3) ≤ 0 by norm_num)
  have hscalePow :
      (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        factor ^ ((1 : ℝ) / 3) *
          scale ^ (-(1 : ℝ) / 3) := by
    calc
      (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
          (scale / factor) ^ (-(1 : ℝ) / 3) :=
        hmono hquotientPos hnPos hquotient
      _ = scale ^ (-(1 : ℝ) / 3) /
          factor ^ (-(1 : ℝ) / 3) := by
        rw [Real.div_rpow hscale.le hfactor.le]
      _ = factor ^ ((1 : ℝ) / 3) *
          scale ^ (-(1 : ℝ) / 3) := by
        rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
          Real.rpow_neg hfactor.le, div_eq_mul_inv, inv_inv]
        ring
  rw [Real.div_rpow hA (Nat.cast_nonneg n) harperTwoThird]
  calc
    A ^ harperTwoThird / (n : ℝ) ^ harperTwoThird =
        A ^ harperTwoThird * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [harperTwoThird, div_eq_mul_inv,
        ← Real.rpow_neg hnPos.le]
      ring_nf
    _ ≤ A ^ harperTwoThird * (n : ℝ) ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hpowCompare (Real.rpow_nonneg hA _)
    _ ≤ A ^ harperTwoThird *
        (factor ^ ((1 : ℝ) / 3) *
          scale ^ (-(1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hscalePow (Real.rpow_nonneg hA _)
    _ = A ^ harperTwoThird * factor ^ ((1 : ℝ) / 3) *
        scale ^ (-(1 : ℝ) / 3) := by ring






noncomputable def harperCentralDyadicBudgetTerm
    (a b : ℝ) (d : ℕ) : ℝ :=
  let z := (1 / 2 : ℝ) ^ (d + 2) * (a * ((d : ℝ) + 1) + b)
  z ^ harperTwoThird + z

private theorem summable_geometric_shift_two
    {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun d : ℕ ↦ r ^ (d + 2)) := by
  have h := summable_geometric_of_norm_lt_one hr
  exact (summable_nat_add_iff (f := fun d : ℕ ↦ r ^ d) 2).2 h

private theorem summable_natCast_succ_mul_geometric_shift_two
    {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun d : ℕ ↦ ((d : ℝ) + 1) * r ^ (d + 2)) := by
  have hpow : Summable (fun d : ℕ ↦ (d : ℝ) ^ 1 * r ^ d) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hgeom : Summable (fun d : ℕ ↦ r ^ d) :=
    summable_geometric_of_norm_lt_one hr
  have h := (hpow.add hgeom).mul_left (r ^ 2)
  refine h.congr ?_
  intro d
  simp only [pow_one, pow_add]
  ring


private theorem summable_harperCentralDyadicVolume_twoThird :
    Summable (fun d : ℕ ↦
      ((1 / 2 : ℝ) ^ (d + 2)) ^ harperTwoThird) := by
  have hbase0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have htwo : 0 < harperTwoThird := by norm_num [harperTwoThird]
  have hrPos : 0 < (1 / 2 : ℝ) ^ harperTwoThird :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hrLt : ‖(1 / 2 : ℝ) ^ harperTwoThird‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hrPos]
    exact Real.rpow_lt_one hbase0 (by norm_num) htwo
  have hshift := summable_geometric_shift_two hrLt
  refine hshift.congr ?_
  intro d
  exact Real.rpow_pow_comm hbase0 harperTwoThird (d + 2)



private theorem summable_harperCentralDyadicVolume_twoThird_mul_depth :
    Summable (fun d : ℕ ↦
      ((d : ℝ) + 1) *
        ((1 / 2 : ℝ) ^ (d + 2)) ^ harperTwoThird) := by
  have hbase0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have htwo : 0 < harperTwoThird := by norm_num [harperTwoThird]
  have hrPos : 0 < (1 / 2 : ℝ) ^ harperTwoThird :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hrLt : ‖(1 / 2 : ℝ) ^ harperTwoThird‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hrPos]
    exact Real.rpow_lt_one hbase0 (by norm_num) htwo
  have hshift :=
    summable_natCast_succ_mul_geometric_shift_two hrLt
  refine hshift.congr ?_
  intro d
  rw [Real.rpow_pow_comm hbase0 harperTwoThird (d + 2)]



theorem summable_harperCentralDyadicBudgetTerm
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable (harperCentralDyadicBudgetTerm a b) := by
  let volume : ℕ → ℝ := fun d ↦ (1 / 2 : ℝ) ^ (d + 2)
  let loss : ℕ → ℝ := fun d ↦ a * ((d : ℝ) + 1) + b
  have hvolume0 (d : ℕ) : 0 ≤ volume d := by
    dsimp only [volume]
    positivity
  have hloss0 (d : ℕ) : 0 ≤ loss d := by
    dsimp only [loss]
    positivity
  have hvolumePow := summable_harperCentralDyadicVolume_twoThird
  have hvolumePowDepth :=
    summable_harperCentralDyadicVolume_twoThird_mul_depth
  have hmajorPow : Summable (fun d : ℕ ↦
      volume d ^ harperTwoThird * (1 + loss d)) := by
    have hdepth := hvolumePowDepth.mul_left a
    have hconstant := hvolumePow.mul_left (1 + b)
    refine (hdepth.add hconstant).congr ?_
    intro d
    dsimp only [volume, loss]
    ring
  have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hvolume := summable_geometric_shift_two hhalf
  have hvolumeDepth :=
    summable_natCast_succ_mul_geometric_shift_two hhalf
  have hmajorLinear : Summable (fun d : ℕ ↦
      volume d * loss d) := by
    have hdepth := hvolumeDepth.mul_left a
    have hconstant := hvolume.mul_left b
    refine (hdepth.add hconstant).congr ?_
    intro d
    dsimp only [volume, loss]
    ring
  have hmajor := hmajorPow.add hmajorLinear
  apply Summable.of_nonneg_of_le
    (fun d ↦ add_nonneg
      (Real.rpow_nonneg (mul_nonneg (hvolume0 d) (hloss0 d)) _)
      (mul_nonneg (hvolume0 d) (hloss0 d)))
  · intro d
    have hlossPow : loss d ^ harperTwoThird ≤ 1 + loss d :=
      rpow_le_one_add_self (hloss0 d)
        (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird])
    have hmul :
        (volume d * loss d) ^ harperTwoThird =
          volume d ^ harperTwoThird * loss d ^ harperTwoThird :=
      Real.mul_rpow (hvolume0 d) (hloss0 d)
    change (volume d * loss d) ^ harperTwoThird + volume d * loss d ≤
      volume d ^ harperTwoThird * (1 + loss d) + volume d * loss d
    rw [hmul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hlossPow
        (Real.rpow_nonneg (by positivity) _)) le_rfl
  · exact hmajor



theorem exists_pos_bound_finset_sum_harperCentralDyadicBudgetTerm
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ,
      (∑ d ∈ Finset.range m, harperCentralDyadicBudgetTerm a b d) ≤ K := by
  let K : ℝ := 1 + ∑' d : ℕ, harperCentralDyadicBudgetTerm a b d
  have hterm0 (d : ℕ) : 0 ≤ harperCentralDyadicBudgetTerm a b d := by
    unfold harperCentralDyadicBudgetTerm
    exact add_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hsum := summable_harperCentralDyadicBudgetTerm ha hb
  have htsum0 : 0 ≤ ∑' d : ℕ, harperCentralDyadicBudgetTerm a b d :=
    tsum_nonneg hterm0
  refine ⟨K, by dsimp only [K]; linarith, ?_⟩
  intro m
  have hpartial :
      (∑ d ∈ Finset.range m, harperCentralDyadicBudgetTerm a b d) ≤
        ∑' d : ℕ, harperCentralDyadicBudgetTerm a b d :=
    Summable.sum_le_tsum (Finset.range m)
      (fun d hd ↦ hterm0 d) hsum
  dsimp only [K]
  linarith

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperBallotLowerComparison.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem1144















theorem
    exists_one_sub_width_mul_gaussian_le_harperScheduledCentralBandIntervalProbability :
    ∃ J : Nat, ∀ d j y : Nat, J + d <= j ->
      Problem520.harperBlockEndpoint (j + 1) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
            ∀ a : Real,
              |a| + 1 <= (1 / 4 : Real) *
                Real.sqrt (((2 ^ j : Nat) : Real)) ->
              (1 - Problem520.harperScheduledRelativeIntervalWidth j) *
                  (Problem520.harperGaussianBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y j) t t).real
                      (Ioc a
                        (a + Problem520.harperScheduledRelativeIntervalWidth j)) <=
                (Problem520.harperCenteredLinearBlockLaw y
                  (Problem520.harperScheduledPrimeBlock y j) t t).real
                    (Ioc a
                      (a + Problem520.harperScheduledRelativeIntervalWidth j)) := by
  obtain ⟨Jcdf, hJcdf⟩ :=
    Problem520.exists_harperScheduledCentralBandCDFDistance_le_strong
  obtain ⟨Jvar, hJvar⟩ :=
    Problem520.exists_harperScheduledCentralBandDiagonalVariance_third_threeEighths
  obtain ⟨Jbudget, hJbudget⟩ := eventually_atTop.1
    Problem520.eventually_harperScheduledStrongBudget_le_width_mul_relativeGaussianMass
  refine ⟨max (max Jcdf Jvar) Jbudget, ?_⟩
  intro d j y hj hy t htLower htUpper a ha
  have hjcdf : Jcdf + d <= j := by omega
  have hjvar : Jvar + d <= j := by omega
  have hjbudget : Jbudget <= j := by omega
  let rho := Problem520.harperCenteredLinearBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) t t
  let nu := Problem520.harperGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) t t
  let delta := Problem520.harperScheduledRelativeIntervalWidth j
  have hdist : Problem520.harperCDFDistance rho nu <=
      130 / Problem520.harperScheduledStrongComparisonFrequency j :=
    hJcdf d j y hjcdf hy t htLower htUpper t (by simp)
  have habs : |rho.real (Ioc a (a + delta)) -
      nu.real (Ioc a (a + delta))| <=
        2 * Problem520.harperCDFDistance rho nu :=
    Problem520.abs_measureReal_Ioc_sub_le_two_mul_cdfDistance rho nu
      (by dsimp [delta]; linarith
        [Problem520.harperScheduledRelativeIntervalWidth_pos j])
  have hvar := hJvar d j y hjvar hy t htLower htUpper
  have hgaussian :
      (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) <=
        nu.real (Ioc a (a + delta)) := by
    dsimp only [nu, Problem520.harperGaussianBlockLaw]
    exact Problem520.gaussianReal_real_Ioc_ge_of_variance_mem
      (v := Problem520.harperLinearBlockVarianceNNReal y
        (Problem520.harperScheduledPrimeBlock y j) t t)
      (by simpa only [Problem520.coe_harperLinearBlockVarianceNNReal] using
        hvar.1.le)
      (by simpa only [Problem520.coe_harperLinearBlockVarianceNNReal] using
        hvar.2.le)
      (by simpa only [delta] using
        Problem520.harperScheduledRelativeIntervalWidth_pos j)
      (by simpa only [delta] using
        Problem520.harperScheduledRelativeIntervalWidth_le_one j)
  have hbudget := hJbudget j hjbudget a ha
  have herr : nu.real (Ioc a (a + delta)) -
      rho.real (Ioc a (a + delta)) <=
        delta * nu.real (Ioc a (a + delta)) := by
    calc
      nu.real (Ioc a (a + delta)) - rho.real (Ioc a (a + delta)) <=
          |rho.real (Ioc a (a + delta)) -
            nu.real (Ioc a (a + delta))| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      _ <= 2 * Problem520.harperCDFDistance rho nu := habs
      _ <= 2 * (130 /
          Problem520.harperScheduledStrongComparisonFrequency j) := by gcongr
      _ = 260 /
          Problem520.harperScheduledStrongComparisonFrequency j := by ring
      _ <= delta * ((delta / 2) *
          Real.exp (-2 * (|a| + 1) ^ 2)) := by
        simpa only [delta] using hbudget
      _ <= delta * nu.real (Ioc a (a + delta)) := by
        gcongr
        exact (Problem520.harperScheduledRelativeIntervalWidth_pos j).le
  dsimp only [rho, nu, delta] at herr ⊢
  linarith



theorem harperScheduledRelativeIntervalWidth_le_reciprocalDifference
    {j : Nat} (hj : 0 < j) :
    Problem520.harperScheduledRelativeIntervalWidth j <=
      1 / (j : Real) - 1 / ((j + 1 : Nat) : Real) := by
  unfold Problem520.harperScheduledRelativeIntervalWidth
  have hjpos : (0 : Real) < j := by exact_mod_cast hj
  have hsuccpos : (0 : Real) < j + 1 := by positivity
  push_cast
  calc
    (((j : Real) + 1) ^ 2)⁻¹ <=
        ((j : Real) * ((j : Real) + 1))⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (mul_pos hjpos hsuccpos) (by nlinarith)
    _ = 1 / (j : Real) - 1 / ((j : Real) + 1) := by
      field_simp
      ring


theorem sum_fin_harperScheduledRelativeIntervalWidth_le_inv
    (start n : Nat) (hstart : 0 < start) :
    (∑ i : Fin n,
      Problem520.harperScheduledRelativeIntervalWidth
        (start + (i : Nat))) <= 1 / (start : Real) := by
  have hstrong : ∀ m : Nat,
      (∑ i ∈ Finset.range m,
        Problem520.harperScheduledRelativeIntervalWidth (start + i)) <=
          1 / (start : Real) - 1 / ((start + m : Nat) : Real) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hindex : 0 < start + m := by omega
        have hcell :=
          harperScheduledRelativeIntervalWidth_le_reciprocalDifference hindex
        calc
          (∑ i ∈ Finset.range m,
              Problem520.harperScheduledRelativeIntervalWidth (start + i)) +
                Problem520.harperScheduledRelativeIntervalWidth (start + m) <=
              (1 / (start : Real) -
                1 / ((start + m : Nat) : Real)) +
                (1 / ((start + m : Nat) : Real) -
                  1 / ((start + m + 1 : Nat) : Real)) :=
            (add_le_add) ih hcell
          _ = 1 / (start : Real) -
                1 / ((start + (m + 1) : Nat) : Real) := by ring
  calc
    (∑ i : Fin n,
        Problem520.harperScheduledRelativeIntervalWidth
          (start + (i : Nat))) =
        ∑ i ∈ Finset.range n,
          Problem520.harperScheduledRelativeIntervalWidth (start + i) :=
      Fin.sum_univ_eq_sum_range
        (fun i => Problem520.harperScheduledRelativeIntervalWidth
          (start + i)) n
    _ <= 1 / (start : Real) - 1 / ((start + n : Nat) : Real) :=
      hstrong n
    _ <= 1 / (start : Real) := sub_le_self _ (by positivity)



theorem one_sub_sum_le_prod_one_sub
    {ι : Type*} (s : Finset ι) (a : ι -> Real)
    (ha0 : ∀ i ∈ s, 0 <= a i) (ha1 : ∀ i ∈ s, a i <= 1) :
    1 - ∑ i ∈ s, a i <= ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hai0 : 0 <= a i := ha0 i (Finset.mem_insert_self i s)
      have hai1 : a i <= 1 := ha1 i (Finset.mem_insert_self i s)
      have hsum0 : 0 <= ∑ j ∈ s, a j :=
        Finset.sum_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
      have hih : 1 - ∑ j ∈ s, a j <= ∏ j ∈ s, (1 - a j) :=
        ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
          (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
      calc
        1 - (a i + ∑ j ∈ s, a j) <=
            (1 - a i) * (1 - ∑ j ∈ s, a j) := by
          nlinarith [mul_nonneg hai0 hsum0]
        _ <= (1 - a i) * ∏ j ∈ s, (1 - a j) :=
          mul_le_mul_of_nonneg_left hih (by linarith)



theorem three_fourths_le_prod_one_sub_harperScheduledRelativeIntervalWidth
    (start n : Nat) (hstart : 4 <= start) :
    (3 / 4 : Real) <=
      ∏ i : Fin n, (1 -
        Problem520.harperScheduledRelativeIntervalWidth
          (start + (i : Nat))) := by
  let a : Fin n -> Real := fun i =>
    Problem520.harperScheduledRelativeIntervalWidth (start + (i : Nat))
  have hsum : (∑ i : Fin n, a i) <= 1 / (start : Real) := by
    simpa only [a] using
      sum_fin_harperScheduledRelativeIntervalWidth_le_inv start n (by omega)
  have hstartReal : (4 : Real) <= start := by exact_mod_cast hstart
  have hinv : 1 / (start : Real) <= 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num) hstartReal
  have hprod := one_sub_sum_le_prod_one_sub Finset.univ a
    (fun i _hi =>
      (Problem520.harperScheduledRelativeIntervalWidth_pos _).le)
    (fun i _hi =>
      Problem520.harperScheduledRelativeIntervalWidth_le_one _)
  calc
    (3 / 4 : Real) <= 1 - ∑ i : Fin n, a i := by
      linarith [hsum.trans hinv]
    _ <= ∏ i : Fin n, (1 - a i) := by
      simpa only [Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using hprod
    _ = _ := rfl





theorem
    exists_three_fourths_mul_gaussian_le_harperScheduledCentralBandModerateCoordinateCell :
    ∃ J : Nat, ∀ d start : Nat, J + d <= start -> ∀ n y : Nat,
      Problem520.harperBlockEndpoint (start + n) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
            ∀ z : Fin n -> Int,
              (∀ i : Fin n,
                |(z i : Real) *
                    Problem520.harperScheduledRelativeIntervalWidth
                      (start + (i : Nat))| + 1 <=
                  (1 / 4 : Real) *
                    Real.sqrt (((2 ^ (start + (i : Nat)) : Nat) : Real))) ->
              (3 / 4 : Real) *
                  (Measure.pi (fun i : Fin n =>
                    Problem520.harperGaussianBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + (i : Nat))) t t)).real
                    (Problem520.harperLatticeIocCell
                      (fun i : Fin n =>
                        Problem520.harperScheduledRelativeIntervalWidth
                          (start + (i : Nat))) z) <=
                (Measure.pi (fun i : Fin n =>
                  Problem520.harperCenteredLinearBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : Nat))) t t)).real
                  (Problem520.harperLatticeIocCell
                    (fun i : Fin n =>
                      Problem520.harperScheduledRelativeIntervalWidth
                        (start + (i : Nat))) z) := by
  obtain ⟨Jlocal, hlocal⟩ :=
    exists_one_sub_width_mul_gaussian_le_harperScheduledCentralBandIntervalProbability
  refine ⟨max Jlocal 4, ?_⟩
  intro d start hstart n y hy t htLower htUpper z hz
  have hstartFour : 4 <= start := by omega
  let rho : Fin n -> Measure Real := fun i =>
    Problem520.harperCenteredLinearBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + (i : Nat))) t t
  let nu : Fin n -> Measure Real := fun i =>
    Problem520.harperGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + (i : Nat))) t t
  let delta : Fin n -> Real := fun i =>
    Problem520.harperScheduledRelativeIntervalWidth (start + (i : Nat))
  have hendpoint (i : Fin n) :
      Problem520.harperBlockEndpoint (start + (i : Nat) + 1) <= y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hcoord (i : Fin n) :
      (1 - delta i) *
          (nu i).real (Ioc ((z i : Real) * delta i)
            ((z i : Real) * delta i + delta i)) <=
        (rho i).real (Ioc ((z i : Real) * delta i)
          ((z i : Real) * delta i + delta i)) := by
    exact hlocal d (start + (i : Nat)) y (by omega) (hendpoint i)
      t htLower htUpper ((z i : Real) * delta i)
      (by simpa only [delta] using hz i)
  rw [Problem520.harperLatticeIocCell,
    Problem520.measureReal_pi_harperCoordinateIocCell,
    Problem520.measureReal_pi_harperCoordinateIocCell]
  have hprodCoord :
      (∏ i : Fin n, (1 - delta i) *
        (nu i).real (Ioc ((z i : Real) * delta i)
          ((z i : Real) * delta i + delta i))) <=
        ∏ i : Fin n,
          (rho i).real (Ioc ((z i : Real) * delta i)
            ((z i : Real) * delta i + delta i)) := by
    exact Finset.prod_le_prod₀
      (fun i _hi => mul_nonneg
        (sub_nonneg.mpr
          (Problem520.harperScheduledRelativeIntervalWidth_le_one _))
        measureReal_nonneg)
      (fun i _hi => hcoord i)
  have hfactor : (3 / 4 : Real) <= ∏ i : Fin n, (1 - delta i) := by
    simpa only [delta] using
      three_fourths_le_prod_one_sub_harperScheduledRelativeIntervalWidth
        start n hstartFour
  have hnuNonneg : 0 <= ∏ i : Fin n,
      (nu i).real (Ioc ((z i : Real) * delta i)
        ((z i : Real) * delta i + delta i)) :=
    Finset.prod_nonneg fun i _hi => measureReal_nonneg
  calc
    (3 / 4 : Real) * ∏ i : Fin n,
        (nu i).real (Ioc ((z i : Real) * delta i)
          ((z i : Real) * delta i + delta i)) <=
        (∏ i : Fin n, (1 - delta i)) *
          ∏ i : Fin n, (nu i).real
            (Ioc ((z i : Real) * delta i)
              ((z i : Real) * delta i + delta i)) :=
      mul_le_mul_of_nonneg_right hfactor hnuNonneg
    _ = ∏ i : Fin n, (1 - delta i) *
        (nu i).real (Ioc ((z i : Real) * delta i)
          ((z i : Real) * delta i + delta i)) := by
      rw [Finset.prod_mul_distrib]
    _ <= _ := hprodCoord




theorem const_mul_measureReal_biUnion_finset_le_of_cellwise
    {Omega Iota : Type*} [MeasurableSpace Omega]
    (P Q : Measure Omega) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : Real) (s : Finset Iota) (cell : Iota -> Set Omega)
    (hdisj : Set.PairwiseDisjoint (↑s : Set Iota) cell)
    (hmeas : ∀ i ∈ s, MeasurableSet (cell i))
    (hcell : ∀ i ∈ s, C * Q.real (cell i) <= P.real (cell i)) :
    C * Q.real (⋃ i ∈ s, cell i) <=
      P.real (⋃ i ∈ s, cell i) := by
  calc
    C * Q.real (⋃ i ∈ s, cell i) =
        C * ∑ i ∈ s, Q.real (cell i) := by
      rw [measureReal_biUnion_finset hdisj hmeas]
    _ = ∑ i ∈ s, C * Q.real (cell i) := by rw [Finset.mul_sum]
    _ <= ∑ i ∈ s, P.real (cell i) := Finset.sum_le_sum hcell
    _ = P.real (⋃ i ∈ s, cell i) := by
      rw [measureReal_biUnion_finset hdisj hmeas]




theorem const_mul_measureReal_inter_contractedBarrier_box_le_barrier
    {n : Nat} (P Q : Measure (Fin n -> Real))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : Real) (hC : 0 <= C)
    {delta R lower upper : Fin n -> Real}
    (hdelta : ∀ i, 0 < delta i)
    (hcell : ∀ z ∈ Problem520.harperBarrierBoxLatticeSlice delta R
        (fun k => lower k + Problem520.harperCumulativeCellWidth delta k)
        (fun k => upper k - Problem520.harperCumulativeCellWidth delta k),
      C * Q.real (Problem520.harperLatticeIocCell delta z) <=
        P.real (Problem520.harperLatticeIocCell delta z)) :
    C * Q.real
        (Problem520.harperPartialSumBarrierSet
            (fun k => lower k +
              Problem520.harperCumulativeCellWidth delta k)
            (fun k => upper k -
              Problem520.harperCumulativeCellWidth delta k) ∩
          Problem520.harperCoordinateBox R) <=
      P.real (Problem520.harperPartialSumBarrierSet lower upper) := by
  let lower' : Fin n -> Real := fun k =>
    lower k + Problem520.harperCumulativeCellWidth delta k
  let upper' : Fin n -> Real := fun k =>
    upper k - Problem520.harperCumulativeCellWidth delta k
  let s : Finset (Fin n -> Int) :=
    Problem520.harperBarrierBoxLatticeSlice delta R lower' upper'
  let U : Set (Fin n -> Real) :=
    ⋃ z ∈ s, Problem520.harperLatticeIocCell delta z
  have hdisj : Set.PairwiseDisjoint (↑s : Set (Fin n -> Int))
      (Problem520.harperLatticeIocCell delta) := by
    intro z _hz w _hw hzw
    exact Problem520.pairwiseDisjoint_harperLatticeIocCell hdelta hzw
  have hmeas : ∀ z ∈ s,
      MeasurableSet (Problem520.harperLatticeIocCell delta z) :=
    fun z _hz => Problem520.measurableSet_harperLatticeIocCell delta z
  have hunion := const_mul_measureReal_biUnion_finset_le_of_cellwise
    P Q C s (Problem520.harperLatticeIocCell delta) hdisj hmeas (by
      intro z hz
      exact hcell z (by simpa only [s, lower', upper'] using hz))
  have hcover :
      Problem520.harperPartialSumBarrierSet lower' upper' ∩
          Problem520.harperCoordinateBox R ⊆ U := by
    simpa only [U, s] using
      (Problem520.inter_barrier_box_subset_biUnion_activeLatticeSlice
        (delta := delta) (R := R) (lower := lower') (upper := upper') hdelta)
  have hexpanded :
      Problem520.harperExpandedPartialSumBarrierSet lower' upper' delta =
        Problem520.harperPartialSumBarrierSet lower upper := by
    ext omega
    change
      (∀ k,
        lower' k - Problem520.harperCumulativeCellWidth delta k <=
            Problem520.harperPathPartialSum omega k ∧
          Problem520.harperPathPartialSum omega k <=
            upper' k + Problem520.harperCumulativeCellWidth delta k) ↔
      ∀ k, lower k <= Problem520.harperPathPartialSum omega k ∧
        Problem520.harperPathPartialSum omega k <= upper k
    simp only [lower', upper']
    constructor <;> intro h k
    · have hk := h k
      constructor <;> linarith
    · have hk := h k
      constructor <;> linarith
  have hinside : U ⊆
      Problem520.harperPartialSumBarrierSet lower upper := by
    rw [← hexpanded]
    simpa only [U, s] using
      (Problem520.biUnion_activeLatticeSlice_subset_expandedBarrier
        (delta := delta) (R := R) (lower := lower') (upper := upper'))
  calc
    C * Q.real
        (Problem520.harperPartialSumBarrierSet
            (fun k => lower k +
              Problem520.harperCumulativeCellWidth delta k)
            (fun k => upper k -
              Problem520.harperCumulativeCellWidth delta k) ∩
          Problem520.harperCoordinateBox R) =
        C * Q.real
          (Problem520.harperPartialSumBarrierSet lower' upper' ∩
            Problem520.harperCoordinateBox R) := by rfl
    _ <= C * Q.real U :=
      mul_le_mul_of_nonneg_left
        (measureReal_mono hcover (measure_ne_top Q _)) hC
    _ <= P.real U := by simpa only [U] using hunion
    _ <= P.real (Problem520.harperPartialSumBarrierSet lower upper) :=
      measureReal_mono hinside (measure_ne_top P _)





theorem
    exists_three_fourths_mul_gaussian_contractedBarrier_le_harperScheduledCentralBandBarrier :
    ∃ J : Nat, ∀ d start : Nat, J + d <= start -> ∀ n y : Nat,
      Problem520.harperBlockEndpoint (start + n) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
            ∀ lower upper : Fin n -> Real,
              (3 / 4 : Real) *
                  (Measure.pi (fun i : Fin n =>
                    Problem520.harperGaussianBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + (i : Nat))) t t)).real
                    (Problem520.harperPartialSumBarrierSet
                        (fun k => lower k +
                          Problem520.harperCumulativeCellWidth
                            (Problem520.harperScheduledRelativeCellWidth
                              start n) k)
                        (fun k => upper k -
                          Problem520.harperCumulativeCellWidth
                            (Problem520.harperScheduledRelativeCellWidth
                              start n) k) ∩
                      Problem520.harperCoordinateBox
                        (Problem520.harperScheduledModerateRadius start n)) <=
                (Measure.pi (fun i : Fin n =>
                  Problem520.harperCenteredLinearBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : Nat))) t t)).real
                  (Problem520.harperPartialSumBarrierSet lower upper) := by
  obtain ⟨Jcell, hcell⟩ :=
    exists_three_fourths_mul_gaussian_le_harperScheduledCentralBandModerateCoordinateCell
  refine ⟨Jcell, ?_⟩
  intro d start hstart n y hy t htLower htUpper lower upper
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  let R := Problem520.harperScheduledModerateRadius start n
  let lower' : Fin n -> Real := fun k =>
    lower k + Problem520.harperCumulativeCellWidth delta k
  let upper' : Fin n -> Real := fun k =>
    upper k - Problem520.harperCumulativeCellWidth delta k
  apply const_mul_measureReal_inter_contractedBarrier_box_le_barrier
    (P := Measure.pi (fun i : Fin n =>
      Problem520.harperCenteredLinearBlockLaw y
        (Problem520.harperScheduledPrimeBlock y
          (start + (i : Nat))) t t))
    (Q := Measure.pi (fun i : Fin n =>
      Problem520.harperGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y
          (start + (i : Nat))) t t))
    (C := (3 / 4 : Real)) (delta := delta) (R := R)
    (lower := lower) (upper := upper) (by norm_num)
    (Problem520.harperScheduledRelativeCellWidth_pos start n)
  intro z hz
  apply hcell d start hstart n y hy t htLower htUpper z
  intro i
  have hmoderate :=
    Problem520.abs_scheduledLatticeCell_lowerCorner_add_one_le_of_mem_activeSlice
      (start := start) (n := n) (lower := lower') (upper := upper')
      (by simpa only [delta, R, lower', upper'] using hz) i
  simpa only [Problem520.harperScheduledRelativeCellWidth,
    Problem520.harperScheduledModerateThreshold] using hmoderate

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperCentralPositiveLogCells.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos.Problem520













theorem
    exists_harperScheduledCentralBandGlobalCellProbability_le_gaussianMixture :
    ∃ J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      harperBlockEndpoint (j + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ u : ℝ,
              |u - t| *
                  Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
                    (1 / 64 : ℝ) →
                ∀ a : ℝ,
                  (harperCenteredLinearBlockLaw y
                      (harperScheduledPrimeBlock y j) t u).real
                        (Ioc a
                          (a + harperScheduledRelativeIntervalWidth j)) ≤
                    (1 + harperScheduledRelativeIntervalWidth j) *
                        (harperGaussianBlockLaw y
                          (harperScheduledPrimeBlock y j) t u).real
                            (Ioc a
                              (a +
                                harperScheduledRelativeIntervalWidth j)) +
                      harperScheduledRelativeIntervalWidth j *
                        (gaussianReal 0 (1 : ℝ≥0)).real
                          (Ioc a
                            (a + harperScheduledRelativeIntervalWidth j)) := by
  obtain ⟨Jmoderate, hJmoderate⟩ :=
    exists_harperScheduledCentralBandRelativeIntervalProbability_le_one_add_width_mul_gaussian
  obtain ⟨Jvar, hJvar⟩ :=
    exists_harperScheduledCentralBandOffDiagonalVariance_quarter_half
  obtain ⟨Jbudget, hJbudget⟩ := Filter.eventually_atTop.1
    eventually_scheduledOutsideCell_exponential_budget
  let J : ℕ := max (max Jmoderate Jvar) (max Jbudget 16)
  refine ⟨J, ?_⟩
  intro d j y hj hy t htLower htUpper u hscale a
  have hJj : J ≤ j := by omega
  have hjModerate : Jmoderate + d ≤ j := by
    dsimp [J] at hJj
    omega
  have hjVar : Jvar + d ≤ j := by
    dsimp [J] at hJj
    omega
  have hjBudget : Jbudget ≤ j := by
    dsimp [J] at hJj
    omega
  have hj16 : 16 ≤ j := by
    dsimp [J] at hJj
    omega
  by_cases ha : |a| + 1 ≤ (1 / 4 : ℝ) *
      Real.sqrt (((2 ^ j : ℕ) : ℝ))
  · have hmain := hJmoderate d j y hjModerate hy t
      htLower htUpper u hscale a ha
    exact hmain.trans (le_add_of_nonneg_right
      (mul_nonneg (harperScheduledRelativeIntervalWidth_pos j).le
        measureReal_nonneg))
  · have ha' : (1 / 4 : ℝ) *
        Real.sqrt (((2 ^ j : ℕ) : ℝ)) < |a| + 1 :=
      lt_of_not_ge ha
    have hvar := hJvar d j y hjVar hy t htLower htUpper u hscale
    have houtside :=
      harperScheduledOutsideCellProbability_le_width_mul_gaussianOne_of_variance
        hj16 t u a hvar.1 hvar.2 ha'
          (hJbudget j hjBudget a ha')
    exact houtside.trans (le_add_of_nonneg_left
      (mul_nonneg
        (by linarith [harperScheduledRelativeIntervalWidth_pos j] :
          0 ≤ 1 + harperScheduledRelativeIntervalWidth j)
        measureReal_nonneg))

end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperPrefixGoodRestrictedRecursion.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem520





















noncomputable def harperPrefixGoodTiltedWitnessEvent
    (y start n : ℕ) (t x c : ℝ) (lower : Fin n → ℝ) :
    Set (HarperPrimeCube y) :=
  harperTiltedVaryingModerateReverseLogBarrierEvent y start n t
      (harperScheduledVerticalCheckpoint start n t) x c lower ∪
    (harperScheduledCenteredBlockVectorVarying y start n t
      (harperScheduledVerticalCheckpoint start n t)) ⁻¹'
        (harperCoordinateBox
          (harperScheduledModerateRadius start n))ᶜ







noncomputable def harperPrefixGoodTiltedWitnessProbabilityBound
    (start n : ℕ) (x : ℝ) : ℝ :=
  Real.exp 2 * (64 * (x + 4) / Real.sqrt (n : ℝ)) +
    64 * (1 / 2 : ℝ) ^ start





end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperMovingHeightVerticalCumulative.lean.
section

open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520











theorem sum_range_inv_nat_succ_sq_le_two (m : ℕ) :
    (∑ i ∈ Finset.range m, ((((i + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ≤ 2 := by
  have hset : Finset.Ioo 0 (m + 1) = Finset.Ico 1 (m + 1) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  calc
    (∑ i ∈ Finset.range m, ((((i + 1 : ℕ) : ℝ) ^ 2)⁻¹)) =
        ∑ i ∈ Finset.range m, ((((1 + i : ℕ) : ℝ) ^ 2)⁻¹) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 3
      omega
    _ = ∑ i ∈ Finset.Ico 1 (m + 1), (((i : ℝ) ^ 2)⁻¹) := by
      symm
      simpa using
        (Finset.sum_Ico_eq_sum_range
          (fun i : ℕ ↦ (((i : ℝ) ^ 2)⁻¹)) 1 (m + 1))
    _ = ∑ i ∈ Finset.Ioo 0 (m + 1), (((i : ℝ) ^ 2)⁻¹) := by
      rw [hset]
    _ ≤ 2 / ((0 : ℝ) + 1) := by
      simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1))
    _ = 2 := by norm_num



theorem sum_Iic_eq_sum_fin_prefix {n : ℕ} (f : ℕ → ℝ) (k : Fin n) :
    (∑ i ∈ Finset.Iic k, f i.val) =
      ∑ i : Fin (k.val + 1), f i.val := by
  change harperPathPartialSum (fun i : Fin n ↦ f i.val) k = _
  rw [harperPathPartialSum_eq_sum_prefix]
  rfl



theorem sum_Iic_harperScheduledVerticalScaleBudget_le_one_thirtyTwo
    {n : ℕ} (k : Fin n) :
    (∑ i ∈ Finset.Iic k,
        (1 : ℝ) /
          (64 * ((((i.val + 1 : ℕ) : ℝ) ^ 2)))) ≤
      (1 / 32 : ℝ) := by
  have hnonneg : ∀ i : Fin n,
      0 ≤ (1 : ℝ) /
        (64 * ((((i.val + 1 : ℕ) : ℝ) ^ 2))) := by
    intro i
    positivity
  have hsubset :
      (∑ i ∈ Finset.Iic k,
          (1 : ℝ) /
            (64 * ((((i.val + 1 : ℕ) : ℝ) ^ 2)))) ≤
        ∑ i : Fin n,
          (1 : ℝ) /
            (64 * ((((i.val + 1 : ℕ) : ℝ) ^ 2))) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Iic k).subset_univ
      (fun i _hi _hnot ↦ hnonneg i)
  calc
    (∑ i ∈ Finset.Iic k,
        (1 : ℝ) /
          (64 * ((((i.val + 1 : ℕ) : ℝ) ^ 2)))) ≤
        ∑ i : Fin n,
          (1 : ℝ) /
            (64 * ((((i.val + 1 : ℕ) : ℝ) ^ 2))) := hsubset
    _ = ∑ i ∈ Finset.range n,
          (1 : ℝ) / (64 * ((((i + 1 : ℕ) : ℝ) ^ 2))) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦
            (1 : ℝ) / (64 * ((((i + 1 : ℕ) : ℝ) ^ 2)))) n)
    _ = (1 / 64 : ℝ) *
          (∑ i ∈ Finset.range n,
            ((((i + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi0 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      field_simp
    _ ≤ (1 / 64 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (sum_range_inv_nat_succ_sq_le_two n)
        (by norm_num)
    _ = (1 / 32 : ℝ) := by norm_num





theorem exists_harperScheduledMovingHeightVerticalCumulativeDrift_close :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ M start n y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ start →
          harperBlockEndpoint (start + n) ≤ y →
            ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ k : Fin n,
              |(∑ i ∈ Finset.Iic k,
                  harperScheduledReciprocalMass y
                    (start + (i : ℕ))) -
                  ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
                    harperScheduledErrorTail
                      (harperScheduledReciprocalEnvelope c₀ C₀) start ∧
                |harperScheduledVerticalCumulativeDrift
                    y start n t k -
                    ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
                  harperScheduledErrorTail
                      (harperScheduledReciprocalEnvelope c₀ C₀) start +
                    (1 / 2 : ℝ) *
                      harperScheduledErrorTail
                        (harperScheduledOscillationEnvelope M c C) start +
                    2 * harperScheduledErrorTail
                        harperScheduledSquareEnvelope start +
                    (9 / 64 : ℝ) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, hcum⟩ :=
    exists_harperScheduledMovingHeightCumulativeMainMean_close_of_scale_sum
  refine ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, ?_⟩
  intro M start n y hstart hy t htLower htUpper k
  have h := hcum M start n y hstart hy t
    (harperScheduledVerticalCheckpoint start n t)
    (fun i : Fin n ↦
      (1 : ℝ) / (64 * (((i.val + 1 : ℕ) : ℝ) ^ 2)))
    (1 / 32 : ℝ) htLower htUpper
    (fun i ↦ by positivity)
    (harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
      start n t)
    (sum_Iic_harperScheduledVerticalScaleBudget_le_one_thirtyTwo) k
  rw [show (9 / 2 : ℝ) * (1 / 32 : ℝ) = 9 / 64 by norm_num] at h
  simpa only [harperScheduledVerticalCumulativeDrift] using h




theorem exists_harperScheduledCentralBandVerticalCumulativeDrift_close :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ d start n y : ℕ, J + d ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| →
            |t| ≤ (1 / 2 : ℝ) ^ d → ∀ k : Fin n,
              |(∑ i ∈ Finset.Iic k,
                  harperScheduledReciprocalMass y
                    (start + (i : ℕ))) -
                  ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
                    harperScheduledErrorTail
                      (harperScheduledReciprocalEnvelope c₀ C₀) start ∧
                |harperScheduledVerticalCumulativeDrift
                    y start n t k -
                    ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
                  harperScheduledErrorTail
                      (harperScheduledReciprocalEnvelope c₀ C₀) start +
                    (1 / 2 : ℝ) *
                      harperScheduledErrorTail
                        (harperScheduledDyadicOscillationEnvelope d c C) start +
                    2 * harperScheduledErrorTail
                        harperScheduledSquareEnvelope start +
                    (9 / 64 : ℝ) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, Jcum, hcum⟩ :=
    exists_harperScheduledDyadicCumulativeErrorBounds
  obtain ⟨Jperturb, hperturb⟩ :=
    exists_harperScheduledMovingHeightMainMeanPerturbation
  let J := max Jcum Jperturb
  refine ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, ?_⟩
  intro d start n y hstart hy t htLower htUpper k
  let m : ℕ := k.val + 1
  have hmle : m ≤ n := by
    dsimp [m]
    omega
  have hym : harperBlockEndpoint (start + m) ≤ y :=
    (monotone_harperBlockEndpoint (Nat.add_le_add_left hmle start)).trans hy
  have htUpperOne : |t| ≤ 1 :=
    htUpper.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have herr := hcum d start m y (by omega) hym
    (fun _ : Fin m ↦ t) (fun _ : Fin m ↦ t)
    (fun _ ↦ htLower) (fun _ ↦ htUpperOne) (fun _ ↦ by simp)
  have hreciprocalPrefix :
      |(∑ i ∈ Finset.Iic k,
          harperScheduledReciprocalMass y (start + (i : ℕ))) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
        harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start := by
    rw [sum_Iic_eq_sum_fin_prefix
      (fun q ↦ harperScheduledReciprocalMass y (start + q)) k]
    simpa only [m] using herr.1
  have hmeanPoint : ∀ i : Fin m,
      harperLogMainBlockMean y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t t =
        harperScheduledReciprocalMass y (start + (i : ℕ)) +
          (1 / 2 : ℝ) *
            harperScheduledOscillationMass y
              (start + (i : ℕ)) (2 * t) -
          harperScheduledDiagonalCorrection y
            (start + (i : ℕ)) t := by
    intro i
    simpa only [harperScheduledReciprocalMass,
      harperScheduledOscillationMass,
      harperScheduledDiagonalCorrection] using
        harperScheduledDiagonalMainMean_eq y (start + (i : ℕ)) t
  have hmeanSum :
      (∑ i : Fin m,
          harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) =
        (∑ i : Fin m,
          harperScheduledReciprocalMass y (start + (i : ℕ))) +
          (1 / 2 : ℝ) *
            (∑ i : Fin m,
              harperScheduledOscillationMass y
                (start + (i : ℕ)) (2 * t)) -
          ∑ i : Fin m,
            harperScheduledDiagonalCorrection y
              (start + (i : ℕ)) t := by
    calc
      (∑ i : Fin m,
          harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) =
          ∑ i : Fin m,
            (harperScheduledReciprocalMass y (start + (i : ℕ)) +
              (1 / 2 : ℝ) *
                harperScheduledOscillationMass y
                  (start + (i : ℕ)) (2 * t) -
              harperScheduledDiagonalCorrection y
                (start + (i : ℕ)) t) :=
        Finset.sum_congr rfl (fun i _hi ↦ hmeanPoint i)
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.mul_sum]
  have hoscillationSum :
      |∑ i : Fin m,
          harperScheduledOscillationMass y
            (start + (i : ℕ)) (2 * t)| ≤
        harperScheduledErrorTail
          (harperScheduledDyadicOscillationEnvelope d c C) start := by
    calc
      |∑ i : Fin m,
          harperScheduledOscillationMass y
            (start + (i : ℕ)) (2 * t)| ≤
          ∑ i : Fin m,
            |harperScheduledOscillationMass y
              (start + (i : ℕ)) (2 * t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ harperScheduledErrorTail
          (harperScheduledDyadicOscillationEnvelope d c C) start := herr.2.1
  have hcorrection0 : 0 ≤
      ∑ i : Fin m,
        harperScheduledDiagonalCorrection y
          (start + (i : ℕ)) t :=
    Finset.sum_nonneg fun i _hi ↦
      harperScheduledDiagonalCorrection_nonneg y (start + (i : ℕ)) t
  have hcorrection :
      (∑ i : Fin m,
          harperScheduledDiagonalCorrection y
            (start + (i : ℕ)) t) ≤
        2 * harperScheduledErrorTail
          harperScheduledSquareEnvelope start := by
    calc
      (∑ i : Fin m,
          harperScheduledDiagonalCorrection y
            (start + (i : ℕ)) t) ≤
          ∑ i : Fin m,
            2 * harperScheduledSquareMass y (start + (i : ℕ)) :=
        Finset.sum_le_sum fun i _hi ↦
          harperScheduledDiagonalCorrection_le_twice_squareMass
            y (start + (i : ℕ)) t
      _ = 2 * (∑ i : Fin m,
          harperScheduledSquareMass y (start + (i : ℕ))) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * harperScheduledErrorTail
          harperScheduledSquareEnvelope start :=
        mul_le_mul_of_nonneg_left herr.2.2 (by norm_num)
  have hdiagonalFin :
      |(∑ i : Fin m,
          harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
          (m : ℝ) * Real.log 2| ≤
        harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) *
            harperScheduledErrorTail
              (harperScheduledDyadicOscillationEnvelope d c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start := by
    rw [hmeanSum]
    let R : ℝ := ∑ i : Fin m,
      harperScheduledReciprocalMass y (start + (i : ℕ))
    let O : ℝ := ∑ i : Fin m,
      harperScheduledOscillationMass y (start + (i : ℕ)) (2 * t)
    let Q : ℝ := ∑ i : Fin m,
      harperScheduledDiagonalCorrection y (start + (i : ℕ)) t
    have hR : |R - (m : ℝ) * Real.log 2| ≤
        harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start := by
      simpa only [R] using herr.1
    have hO : |O| ≤ harperScheduledErrorTail
        (harperScheduledDyadicOscillationEnvelope d c C) start := by
      simpa only [O] using hoscillationSum
    have hQ0 : 0 ≤ Q := by
      simpa only [Q] using hcorrection0
    have hQ : Q ≤
        2 * harperScheduledErrorTail harperScheduledSquareEnvelope start := by
      simpa only [Q] using hcorrection
    change |R + (1 / 2 : ℝ) * O - Q - (m : ℝ) * Real.log 2| ≤ _
    calc
      |R + (1 / 2 : ℝ) * O - Q - (m : ℝ) * Real.log 2| =
          |(R - (m : ℝ) * Real.log 2) +
            (1 / 2 : ℝ) * O - Q| := by
        congr 1
        ring
      _ ≤ |R - (m : ℝ) * Real.log 2| +
          (1 / 2 : ℝ) * |O| + Q := by
        calc
          |(R - (m : ℝ) * Real.log 2) +
              (1 / 2 : ℝ) * O - Q| ≤
              |(R - (m : ℝ) * Real.log 2) +
                (1 / 2 : ℝ) * O| + |Q| := abs_sub _ _
          _ ≤ (|R - (m : ℝ) * Real.log 2| +
                |(1 / 2 : ℝ) * O|) + |Q| :=
            (add_le_add) (abs_add_le _ _) le_rfl
          _ = _ := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg hQ0]
      _ ≤ harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) *
            harperScheduledErrorTail
              (harperScheduledDyadicOscillationEnvelope d c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start := by
        exact add_le_add
          (add_le_add hR
            (mul_le_mul_of_nonneg_left hO (by norm_num))) hQ
  have hdiagonalPrefix :
      |(∑ i ∈ Finset.Iic k,
          harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
        harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) *
            harperScheduledErrorTail
              (harperScheduledDyadicOscillationEnvelope d c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start := by
    rw [sum_Iic_eq_sum_fin_prefix
      (fun q ↦ harperLogMainBlockMean y
        (harperScheduledPrimeBlock y (start + q)) t t) k]
    simpa only [m] using hdiagonalFin
  have hyi : ∀ i : Fin n,
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    intro i
    exact (monotone_harperBlockEndpoint (by omega)).trans hy
  have hperturbPoint : ∀ i : Fin n,
      |harperScheduledMainMeanVectorVarying y start n t
            (harperScheduledVerticalCheckpoint start n t) i -
          harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| ≤
        (9 / 2 : ℝ) *
          ((1 : ℝ) / (64 * (((i.val + 1 : ℕ) : ℝ) ^ 2))) := by
    intro i
    simpa only [harperScheduledMainMeanVectorVarying] using
      hperturb 0 (start + (i : ℕ)) y (by norm_num; omega) (hyi i)
        t (harperScheduledVerticalCheckpoint start n t i)
        ((1 : ℝ) / (64 * (((i.val + 1 : ℕ) : ℝ) ^ 2)))
        (by positivity)
        (harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
          start n t i)
  have hperturbPrefix :
      |(∑ i ∈ Finset.Iic k,
          harperScheduledMainMeanVectorVarying y start n t
            (harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| ≤
        (9 / 64 : ℝ) := by
    calc
      |(∑ i ∈ Finset.Iic k,
          harperScheduledMainMeanVectorVarying y start n t
            (harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| =
        |∑ i ∈ Finset.Iic k,
          (harperScheduledMainMeanVectorVarying y start n t
              (harperScheduledVerticalCheckpoint start n t) i -
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t)| := by
        rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ Finset.Iic k,
          |harperScheduledMainMeanVectorVarying y start n t
              (harperScheduledVerticalCheckpoint start n t) i -
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (9 / 2 : ℝ) *
            ((1 : ℝ) / (64 * (((i.val + 1 : ℕ) : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun i _hi ↦ hperturbPoint i
      _ = (9 / 2 : ℝ) *
          (∑ i ∈ Finset.Iic k,
            ((1 : ℝ) / (64 * (((i.val + 1 : ℕ) : ℝ) ^ 2)))) := by
        rw [Finset.mul_sum]
      _ ≤ (9 / 2 : ℝ) * (1 / 32 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_Iic_harperScheduledVerticalScaleBudget_le_one_thirtyTwo k)
          (by norm_num)
      _ = (9 / 64 : ℝ) := by norm_num
  refine ⟨hreciprocalPrefix, ?_⟩
  unfold harperScheduledVerticalCumulativeDrift
  calc
    |(∑ i ∈ Finset.Iic k,
        harperScheduledMainMeanVectorVarying y start n t
          (harperScheduledVerticalCheckpoint start n t) i) -
        ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
      |(∑ i ∈ Finset.Iic k,
          harperScheduledMainMeanVectorVarying y start n t
            (harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| +
        |(∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| := by
      have htriangle := abs_add_le
        ((∑ i ∈ Finset.Iic k,
            harperScheduledMainMeanVectorVarying y start n t
              (harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t)
        ((∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2)
      convert htriangle using 1 <;> ring
    _ ≤ (9 / 64 : ℝ) +
        (harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) *
            harperScheduledErrorTail
              (harperScheduledDyadicOscillationEnvelope d c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start) :=
      (add_le_add) hperturbPrefix hdiagonalPrefix
    _ = harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) *
            harperScheduledErrorTail
              (harperScheduledDyadicOscillationEnvelope d c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start +
          (9 / 64 : ℝ) := by ring




theorem
    exists_harperScheduledCentralBandVerticalCumulativeDrift_constant_bound :
    ∃ K ≥ 0, ∃ J : ℕ,
      ∀ d start n y : ℕ, J + d ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| →
            |t| ≤ (1 / 2 : ℝ) ^ d → ∀ k : Fin n,
              |(∑ i ∈ Finset.Iic k,
                  harperScheduledReciprocalMass y
                    (start + (i : ℕ))) -
                  ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ K ∧
                |harperScheduledVerticalCumulativeDrift
                    y start n t k -
                    ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ K := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, hclose⟩ :=
    exists_harperScheduledCentralBandVerticalCumulativeDrift_close
  let K : ℝ :=
    (∑' j : ℕ, harperScheduledReciprocalEnvelope c₀ C₀ j) +
      (1 / 2 : ℝ) *
        (8 + 7 * (∑' j : ℕ, harperScheduledThetaEnvelope c C j)) +
      2 * (∑' j : ℕ, harperScheduledSquareEnvelope j) +
      (9 / 64 : ℝ)
  have hrecTsum : 0 ≤
      ∑' j : ℕ, harperScheduledReciprocalEnvelope c₀ C₀ j :=
    tsum_nonneg (harperScheduledReciprocalEnvelope_nonneg hC₀.le)
  have hthetaTsum : 0 ≤
      ∑' j : ℕ, harperScheduledThetaEnvelope c C j :=
    tsum_nonneg (harperScheduledThetaEnvelope_nonneg hC.le)
  have hsquareTsum : 0 ≤
      ∑' j : ℕ, harperScheduledSquareEnvelope j :=
    tsum_nonneg harperScheduledSquareEnvelope_nonneg
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨K, hK, J, ?_⟩
  intro d start n y hstart hy t htLower htUpper k
  have h := hclose d start n y hstart hy t htLower htUpper k
  have hrecTail :
      harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start ≤
        ∑' j : ℕ, harperScheduledReciprocalEnvelope c₀ C₀ j :=
    harperScheduledErrorTail_le_tsum
      (harperScheduledReciprocalEnvelope_nonneg hC₀.le)
      (summable_harperScheduledReciprocalEnvelope hc₀ hC₀.le) start
  have hoscTail :
      harperScheduledErrorTail
          (harperScheduledDyadicOscillationEnvelope d c C) start ≤
        8 + 7 * (∑' j : ℕ, harperScheduledThetaEnvelope c C j) :=
    harperScheduledDyadicOscillationTail_le hc hC.le (by omega)
  have hsquareTail :
      harperScheduledErrorTail harperScheduledSquareEnvelope start ≤
        ∑' j : ℕ, harperScheduledSquareEnvelope j :=
    harperScheduledErrorTail_le_tsum
      harperScheduledSquareEnvelope_nonneg
      summable_harperScheduledSquareEnvelope start
  constructor
  · exact h.1.trans (by
      dsimp [K]
      nlinarith)
  · exact h.2.trans (by
      dsimp [K]
      nlinarith)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceParameterGeometry.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section

private theorem log_div_log_tendsto :
    Tendsto (fun T : ℝ => Real.log T / Real.log (Real.log T)) atTop atTop := by
  have hzero := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hpos : ∀ᶠ x : ℝ in atTop, Real.log x / x ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  have hwithin : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero.comp Real.tendsto_log_atTop
  simpa only [Function.comp_def, Pi.inv_apply, inv_div] using hinv

private theorem unrounded_order_tendsto :
    Tendsto (fun T : ℝ => Real.log T / (4000 * Real.log (Real.log T))) atTop atTop := by
  convert log_div_log_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4000) using 1
  ext T
  ring

theorem candidate_covarianceSchedule_order_tendsto :
    Tendsto candidateCovarianceScheduleOrder atTop atTop :=
  tendsto_nat_floor_atTop.comp unrounded_order_tendsto



theorem candidate_covarianceSchedule_order_ratio_tendsto :
    Tendsto (fun T : ℝ => (candidateCovarianceScheduleOrder T : ℝ) /
      (Real.log T / Real.log (Real.log T))) atTop (𝓝 (1 / 4000 : ℝ)) := by
  have h := (tendsto_nat_floor_div_atTop.comp unrounded_order_tendsto).div_const (4000 : ℝ)
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hT
  have hq : Real.log T ≠ 0 := by linarith
  have hqq : Real.log (Real.log T) ≠ 0 := (Real.log_pos hT).ne'
  dsimp only [Function.comp_def, candidateCovarianceScheduleOrder]
  field_simp



theorem candidate_covarianceSchedule_order_log_ratio_tendsto :
    Tendsto (fun T : ℝ => (candidateCovarianceScheduleOrder T : ℝ) *
      Real.log (Real.log T) / Real.log T) atTop (𝓝 (1 / 4000 : ℝ)) := by
  simpa only [div_div_eq_mul_div] using candidate_covarianceSchedule_order_ratio_tendsto

private theorem eventually_window_scalar :
    ∀ᶠ q : ℝ in atTop, 4 * q ^ 2 ≤ Real.exp (q ^ ((1 : ℝ) / 20)) := by
  have h := candidate_tendsto_rpow_mul_exp_rpow_sub (2 : ℝ)
    (ν := (0 : ℝ)) (a := (1 : ℝ) / 20) (c := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [(tendsto_order.mp h).2 (1 / 4) (by norm_num)] with q hq
  norm_num only [Real.rpow_zero, Real.rpow_ofNat, one_mul] at hq
  have hl : q ^ 2 * Real.exp (-(q ^ ((1 : ℝ) / 20))) ≤
      q ^ 2 * Real.exp (1 - q ^ ((1 : ℝ) / 20)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg q)
  rw [Real.exp_neg, ← div_eq_mul_inv] at hl
  have hb := (div_le_iff₀ (Real.exp_pos (q ^ ((1 : ℝ) / 20)))).mp
    (hl.trans hq.le)
  linarith



theorem candidate_eventually_covarianceSchedule_window (J : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      2 * (candidateCovarianceScheduleHeight T : ℝ) ≤
        candidateCovarianceHeightWindow (candidateCovarianceScheduleStart J T) := by
  have hq : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,
    hq.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    Real.tendsto_log_atTop.eventually eventually_window_scalar] with T hlog hqT hwin
  have hb := (candidate_covarianceSchedule_start_log_bounds J hqT).1
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have hA : Real.log T ≤ Real.log (Problem520.harperBlockEndpoint
      (candidateCovarianceScheduleStart J T) : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hpow (show 0 ≤ Real.log T ^ 2 / 2 by positivity)
    nlinarith
  have hM := (candidate_covarianceSchedule_height_bounds T).2
  calc
    2 * (candidateCovarianceScheduleHeight T : ℝ) ≤ 4 * Real.log T ^ 2 := by nlinarith
    _ ≤ Real.exp (Real.log T ^ ((1 : ℝ) / 20)) := hwin
    _ ≤ _ := Real.exp_le_exp.mpr
      (Real.rpow_le_rpow (by linarith : 0 ≤ Real.log T) hA (by norm_num))



theorem candidate_eventually_covarianceSchedule_geometry (J : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      1 < T ∧ 1 ≤ Real.log T ∧
      J + candidateCovarianceScheduleDepth T = candidateCovarianceScheduleStart J T ∧
      6 ≤ candidateCovarianceScheduleLength J T ∧
      candidateCovarianceScheduleStart J T < candidateCovarianceScheduleStrong J T ∧
      candidateCovarianceScheduleStrong J T ≤ candidateEulerTopIndex T ∧
      3 ≤ candidateCovarianceScheduleStrong J T - candidateCovarianceScheduleStart J T ∧
      1 ≤ candidateCovarianceScheduleOrder T ∧
      0 < candidateCovarianceScheduleLowerHeight T ∧
      0 < candidateCovarianceScheduleWidth T ∧
      0 < candidateCovarianceScheduleHeight T ∧
      2 * (candidateCovarianceScheduleHeight T : ℝ) ≤
        candidateCovarianceHeightWindow (candidateCovarianceScheduleStart J T) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    candidate_eventually_covarianceSchedule_room J 6,
    candidate_covarianceSchedule_order_tendsto.eventually_ge_atTop 1,
    candidate_eventually_covarianceSchedule_window J] with T hT hlog hroom hk hwin
  have hlength : 6 ≤ candidateCovarianceScheduleLength J T := by
    unfold candidateCovarianceScheduleLength
    omega
  have hmid : candidateCovarianceScheduleStart J T < candidateCovarianceScheduleStrong J T ∧
      candidateCovarianceScheduleStrong J T ≤ candidateEulerTopIndex T ∧
      3 ≤ candidateCovarianceScheduleStrong J T - candidateCovarianceScheduleStart J T := by
    unfold candidateCovarianceScheduleStrong candidateCovarianceScheduleLength
    omega
  have hM : 0 < candidateCovarianceScheduleHeight T := by
    have hm := (candidate_covarianceSchedule_height_bounds T).1
    have hmr : (0 : ℝ) < candidateCovarianceScheduleHeight T := by nlinarith
    exact_mod_cast hmr
  exact ⟨hT, hlog, rfl, hlength, hmid.1, hmid.2.1, hmid.2.2, hk,
    candidate_covarianceSchedule_lowerHeight_pos T,
    Real.rpow_pos_of_pos (by linarith) _, hM, hwin⟩



theorem candidate_eventually_covarianceSchedule_strong_scale (J : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      1 / Problem520.invLog (Problem520.harperBlockEndpoint
        (candidateCovarianceScheduleStrong J T - 1)) ≤
          Real.sqrt ((2 : ℝ) ^ J) * Real.log T * Real.sqrt T := by
  have hq : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    eventually_gt_atTop (1 : ℝ),
    hq.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    candidate_eventually_covarianceSchedule_room J 0] with T hT hT1 hqT hroom
  have hST : candidateCovarianceScheduleStart J T ≤ candidateEulerTopIndex T := by simpa using hroom
  have hA := (candidate_covarianceSchedule_start_log_bounds J hqT).2
  have hL := (candidateEulerTopCutoff_log_bounds hT).2
  have hLn : 0 ≤ Real.log (candidateEulerTopCutoff T : ℝ) :=
    zero_le_one.trans (Problem520.one_le_log_harperBlockEndpoint _)
  have hlogn : 0 ≤ Real.log T := (Real.log_pos hT1).le
  calc
    _ = Real.log (Problem520.harperBlockEndpoint
        (candidateCovarianceScheduleStrong J T - 1) : ℝ) := by simp [Problem520.invLog]
    _ ≤ Real.sqrt (Real.log (Problem520.harperBlockEndpoint
        (candidateCovarianceScheduleStart J T) : ℝ) * Real.log (candidateEulerTopCutoff T : ℝ)) :=
      candidate_covarianceSchedule_strong_log_le_sqrt J T hST
    _ ≤ Real.sqrt (((2 : ℝ) ^ J * Real.log T ^ 2) * T) :=
      Real.sqrt_le_sqrt (mul_le_mul hA hL hLn (by positivity))
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hlogn]

end
end Erdos.Problem1144

end
