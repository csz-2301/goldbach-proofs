import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part46
import Conjectures.Erdos.P1144.Part19
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part45
import Conjectures.Erdos.P1144.Part18
import Conjectures.Erdos.P1144.Part35
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyBallotUniform.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal

namespace Erdos.Problem1144
noncomputable section


theorem candidate_exists_uniform_start_rankinLogBallot_product_lower
    :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ start : ℕ, J ≤ start → ∀ n : ℕ, 0 < n →
      ∀ y : ℕ,
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            (3 / 16 : ℝ) *
                Real.exp
                  (-2 - harper1144GaussianLogFenceCertificateBudget) /
                  Real.sqrt (n : ℝ) ≤
              (Measure.pi (fun i : Fin n =>
                harperRankinCenteredLinearBlockLaw y
                  (Problem520.harperScheduledPrimeBlock y
                    (start + (i : ℕ)))
                  (4 * V / Real.log (y : ℝ)) t t)).real
                (Problem520.harperPartialSumBarrierSet
                  (harper1144LogBallotLowerBarrier start n)
                  (harper1144LogBallotUpperBarrier n)) := by
  obtain ⟨Jtransfer, htransfer⟩ := candidate_exists_uniform_start_rankinReverseBarrier
  obtain ⟨Jvar, hvar⟩ := candidate_exists_uniform_start_rankinVarianceWindow
  let J : ℕ := max 30 (max (Jtransfer + 1) (Jvar + 1))
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gapTransfer, htransfer⟩ := htransfer V hV
  obtain ⟨gapVar, hvar⟩ := hvar V hV
  let gap := max gapTransfer gapVar
  refine ⟨gap, ?_⟩
  intro start hstart n hn y hy t ht
  have hstart30 : 30 ≤ start :=
    (le_max_left 30 (max (Jtransfer + 1) (Jvar + 1))).trans hstart
  have hstartTransfer : Jtransfer + 1 ≤ start :=
    (le_max_of_le_right
      (le_max_left (Jtransfer + 1) (Jvar + 1))).trans hstart
  have hstartVar : Jvar + 1 ≤ start :=
    (le_max_of_le_right
      (le_max_right (Jtransfer + 1) (Jvar + 1))).trans hstart
  have hyTransfer :
      Problem520.harperBlockEndpoint (start + n + gapTransfer) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by
      dsimp only [gap]
      omega)).trans hy
  have htBounds : (1 / 3 : ℝ) ≤ t ∧ t ≤ (1 / 2 : ℝ) := ht
  have htPositive : 0 < t := by linarith
  have htLower : (1 / 2 : ℝ) ^ (1 + 1) < |t| := by
    rw [abs_of_pos htPositive]
    norm_num
    linarith
  have htUpper : |t| ≤ (1 / 2 : ℝ) ^ (1 : ℕ) := by
    rw [abs_of_pos htPositive]
    norm_num
    exact htBounds.2
  let variance : Fin n → NNReal := fun i =>
    harperRankinLinearBlockVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      (4 * V / Real.log (y : ℝ)) t t
  let Q : Measure (Fin n → ℝ) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  have hvariance (i : Fin n) :
      (1 / 4 : ℝ) < (variance i : ℝ) ∧
        (variance i : ℝ) < 3 / 8 := by
    have hfar :
        Problem520.harperBlockEndpoint
            (start + (i : ℕ) + gapVar + 1) ≤ y := by
      apply (Problem520.monotone_harperBlockEndpoint ?_).trans hy
      dsimp only [gap]
      omega
    simpa only [variance, coe_harperRankinLinearBlockVarianceNNReal] using
      hvar 1 (start + (i : ℕ)) y (by omega) hfar t htLower htUpper
  have hlower : ∀ i, (1 / 4 : NNReal) ≤ variance i := by
    intro i
    exact_mod_cast (hvariance i).1.le
  have hupper : ∀ i, variance i ≤ (1 / 2 : NNReal) := by
    intro i
    exact_mod_cast (hvariance i).2.le.trans
      (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)
  have hcore :
      Real.exp
            (-2 - harper1144GaussianLogFenceCertificateBudget) /
          (4 * Real.sqrt (n : ℝ)) ≤
        Q.real (harper1144GaussianLogBallotCoreEvent n) := by
    simpa only [Q] using
      exp_neg_certificateBudget_div_sqrt_le_gaussianLogBallotCore
        n hn variance hlower hupper
  have hinter :
      Real.exp
            (-2 - harper1144GaussianLogFenceCertificateBudget) /
          (4 * Real.sqrt (n : ℝ)) ≤
        Q.real
          (harper1144ContractedGaussianLogBallotEvent start n ∩
            Problem520.harperCoordinateBox
              (Problem520.harperScheduledModerateRadius start n)) :=
    hcore.trans (measureReal_mono
      (harper1144GaussianLogBallotCoreEvent_subset_contracted_inter_box
        hstart30))
  have hmain := htransfer 1 start hstartTransfer n y hyTransfer t
    htLower htUpper
      (harper1144LogBallotLowerBarrier start n)
      (harper1144LogBallotUpperBarrier n)
  have hmain' :
      (3 / 4 : ℝ) *
          Q.real
            (harper1144ContractedGaussianLogBallotEvent start n ∩
              Problem520.harperCoordinateBox
                (Problem520.harperScheduledModerateRadius start n)) ≤
        (Measure.pi (fun i : Fin n =>
          harperRankinCenteredLinearBlockLaw y
            (Problem520.harperScheduledPrimeBlock y
              (start + (i : ℕ)))
            (4 * V / Real.log (y : ℝ)) t t)).real
          (Problem520.harperPartialSumBarrierSet
            (harper1144LogBallotLowerBarrier start n)
            (harper1144LogBallotUpperBarrier n)) := by
    simpa only [Q, variance, harperRankinGaussianBlockLaw,
      harper1144ContractedGaussianLogBallotEvent] using hmain
  calc
    (3 / 16 : ℝ) *
          Real.exp
            (-2 - harper1144GaussianLogFenceCertificateBudget) /
          Real.sqrt (n : ℝ) =
        (3 / 4 : ℝ) *
          (Real.exp
              (-2 - harper1144GaussianLogFenceCertificateBudget) /
            (4 * Real.sqrt (n : ℝ))) := by ring
    _ ≤ (3 / 4 : ℝ) *
        Q.real
          (harper1144ContractedGaussianLogBallotEvent start n ∩
            Problem520.harperCoordinateBox
              (Problem520.harperScheduledModerateRadius start n)) := by
      exact mul_le_mul_of_nonneg_left hinter (by norm_num)
    _ ≤ _ := hmain'


theorem candidate_exists_uniform_start_rankinLogBallot_cube_lower
    :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ start : ℕ, J ≤ start → ∀ n : ℕ, 0 < n →
      ∀ y : ℕ,
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            (3 / 16 : ℝ) *
                Real.exp
                  (-2 - harper1144GaussianLogFenceCertificateBudget) /
                  Real.sqrt (n : ℝ) ≤
              (harperRankinTiltedCubeLaw y
                (4 * V / Real.log (y : ℝ)) t).real
                (harperRankinLogBallotCubeEvent y start n
                  (4 * V / Real.log (y : ℝ)) t) := by
  obtain ⟨J, hproduct⟩ := candidate_exists_uniform_start_rankinLogBallot_product_lower
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hproduct⟩ := hproduct V hV
  refine ⟨gap, ?_⟩
  intro start hstart n hn y hy t ht
  rw [harperRankinLogBallotCubeEvent,
    harperRankinTiltedCubeLaw_real_preimage_centeredBlockVector_eq_pi
      y start n (4 * V / Real.log (y : ℝ)) t
      (Problem520.harperPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start n)
        (harper1144LogBallotUpperBarrier n))
      (Problem520.measurableSet_harperPartialSumBarrierSet _ _)]
  exact hproduct start hstart n hn y hy t ht


theorem candidate_exists_uniform_start_rankinLogBallot_criticalScale
    :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ,
      ∀ start : ℕ, J ≤ start → ∀ n y : ℕ, 0 < n → 4 ≤ y →
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            candidateRankinBallotConstant * harperInitialCriticalScale y ≤
              (harperRankinTiltedCubeLaw y
                (4 * V / Real.log (y : ℝ)) t).real
                (harperRankinLogBallotCubeEvent y start n
                  (4 * V / Real.log (y : ℝ)) t) := by
  obtain ⟨J, hone⟩ := candidate_exists_uniform_start_rankinLogBallot_cube_lower
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hone⟩ := hone V hV
  let c : ℝ := (3 / 16 : ℝ) *
    Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget)
  refine ⟨gap, ?_⟩
  intro start hstart n y hn hy4 hendpoint t ht
  have hendpointBase :
      Problem520.harperBlockEndpoint (start + n) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hendpoint
  let L : ℝ := 1 + Problem520.logLogNat y
  have hL : 0 < L := by
    dsimp only [L]
    exact Problem520.one_add_logLogNat_pos_of_four_le hy4
  have hindex := half_index_le_logLogNat_of_harperBlockEndpoint_le
    hendpointBase
  have hnL : (n : ℝ) ≤ 4 * L := by
    push_cast at hindex
    have hstartR : 0 ≤ (start : ℝ) := by positivity
    have hnHalf : (n : ℝ) / 2 ≤ Problem520.logLogNat y := by
      nlinarith
    have hnR' : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp only [L]
    nlinarith
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt L := by
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (4 * L) :=
        Real.sqrt_le_sqrt hnL
      _ = 2 * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
  have hinv : (2 * Real.sqrt L)⁻¹ ≤
      (Real.sqrt (n : ℝ))⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hnR) hsqrt
  have hcritical : harperInitialCriticalScale y / 2 ≤
      (Real.sqrt (n : ℝ))⁻¹ := by
    have hrewrite : harperInitialCriticalScale y = (Real.sqrt L)⁻¹ := by
      unfold harperInitialCriticalScale
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le]
      congr 2
      ring
    rw [hrewrite]
    have hsqrtL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    calc
      (Real.sqrt L)⁻¹ / 2 = (2 * Real.sqrt L)⁻¹ := by
        field_simp
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ := hinv
  have hraw := hone start hstart n hn y hendpoint t ht
  calc
    candidateRankinBallotConstant * harperInitialCriticalScale y =
        c * (harperInitialCriticalScale y / 2) := by
      dsimp only [candidateRankinBallotConstant, c]
      ring
    _ ≤ c * (Real.sqrt (n : ℝ))⁻¹ := by
      exact mul_le_mul_of_nonneg_left hcritical (by dsimp only [c]; positivity)
    _ = (3 / 16 : ℝ) *
          Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget) /
            Real.sqrt (n : ℝ) := by
      dsimp only [c]
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := hraw



theorem candidate_exists_uniform_start_rankinLogBallotGraph_firstMoment :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ start n y : ℕ,
      J ≤ start → 0 < n → 4 ≤ y →
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
      (1 + 4 * V) * Real.log 4 ≤ Real.log y →
        (candidateRankinNormalizerConstant * candidateRankinBallotConstant /
          (15 * (1 + 4 * V))) * harperInitialCriticalScale y ≤
          ∫ omega, harperRankinRestrictedGraphEnergy y (4 * V / Real.log y)
            (harperRankinLogBallotGraph y start n (4 * V / Real.log y)) omega ∂Problem520.μ := by
  obtain ⟨J, hone⟩ := candidate_exists_uniform_start_rankinLogBallot_criticalScale
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hone⟩ := hone V hV
  refine ⟨gap, ?_⟩
  intro start n y hstart hn hy hcut hsize
  exact candidate_rankinRestrictedGraph_firstMoment_polynomial_of_probabilities hV hy hsize
    (measurableSet_harperRankinLogBallotGraph y start n _)
    (fun t => harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) t)
    (fun t omega => Iff.rfl) candidateRankinBallotConstant_pos.le
    (harperInitialCriticalScale_pos hy).le
    (fun t ht => hone start hstart n y hn hy hcut t ht)

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section











noncomputable def harperRankinTwoHeightCoinWeight
    (p : ℕ) (a t s : ℝ) (b : Bool) : ℝ :=
  harperRankinCoordinateFactor p a t b *
      harperRankinCoordinateFactor p a s b /
    (2 * harperRankinTwoHeightPrimeNormalizer p a t s)

theorem harperRankinTwoHeightCoinWeight_nonneg
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a)
    (t s : ℝ) (b : Bool) :
    0 ≤ harperRankinTwoHeightCoinWeight p a t s b := by
  unfold harperRankinTwoHeightCoinWeight
  exact div_nonneg
    (mul_nonneg
      (harperRankinCoordinateFactor_pos hp ha t b).le
      (harperRankinCoordinateFactor_pos hp ha s b).le)
    (mul_nonneg (by norm_num)
      (harperRankinTwoHeightPrimeNormalizer_pos hp ha t s).le)

noncomputable def harperRankinTwoHeightCoinWeightNNReal
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s : ℝ) (b : Bool) : NNReal :=
  ⟨harperRankinTwoHeightCoinWeight p a t s b,
    harperRankinTwoHeightCoinWeight_nonneg hp ha t s b⟩

@[simp] theorem coe_harperRankinTwoHeightCoinWeightNNReal
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s : ℝ) (b : Bool) :
    (harperRankinTwoHeightCoinWeightNNReal p hp a ha t s b : ℝ) =
      harperRankinTwoHeightCoinWeight p a t s b := rfl

theorem harperRankinTwoHeightCoinWeight_false_add_true
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    harperRankinTwoHeightCoinWeight p a t s false +
      harperRankinTwoHeightCoinWeight p a t s true = 1 := by
  unfold harperRankinTwoHeightCoinWeight
  rw [← add_div, harperRankinTwoHeightPrimeNormalizer_eq]
  have hsum :
      0 < harperRankinCoordinateFactor p a t false *
            harperRankinCoordinateFactor p a s false +
          harperRankinCoordinateFactor p a t true *
            harperRankinCoordinateFactor p a s true :=
    (add_pos)
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t false)
        (harperRankinCoordinateFactor_pos hp ha s false))
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t true)
        (harperRankinCoordinateFactor_pos hp ha s true))
  field_simp [hsum.ne']

theorem harperRankinTwoHeightCoinWeightNNReal_false_add_true
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    harperRankinTwoHeightCoinWeightNNReal p hp a ha t s false +
      harperRankinTwoHeightCoinWeightNNReal p hp a ha t s true = 1 := by
  ext
  exact harperRankinTwoHeightCoinWeight_false_add_true hp ha t s


noncomputable def harperRankinTwoHeightCoin
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s : ℝ) : Measure Bool :=
  (harperRankinTwoHeightCoinWeightNNReal p hp a ha t s false : ENNReal) •
      Measure.dirac false +
    (harperRankinTwoHeightCoinWeightNNReal p hp a ha t s true : ENNReal) •
      Measure.dirac true

instance harperRankinTwoHeightCoin_isProbabilityMeasure
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    IsProbabilityMeasure (harperRankinTwoHeightCoin p hp a ha t s) where
  measure_univ := by
    simp [harperRankinTwoHeightCoin]
    rw [← ENNReal.coe_add,
      harperRankinTwoHeightCoinWeightNNReal_false_add_true hp ha]
    simp

@[simp] theorem harperRankinTwoHeightCoin_apply_singleton
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s : ℝ) (b : Bool) :
    harperRankinTwoHeightCoin p hp a ha t s {b} =
      (harperRankinTwoHeightCoinWeightNNReal p hp a ha t s b : ENNReal) := by
  cases b <;> simp [harperRankinTwoHeightCoin] <;>
    rw [ENNReal.smul_def, smul_eq_mul, mul_one]

@[simp] theorem harperRankinTwoHeightCoin_real_singleton
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s : ℝ) (b : Bool) :
    (harperRankinTwoHeightCoin p hp a ha t s).real {b} =
      harperRankinTwoHeightCoinWeight p a t s b := by
  rw [Measure.real, harperRankinTwoHeightCoin_apply_singleton]
  simp



theorem integral_harperRankinTwoHeightCoin
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s : ℝ) (g : Bool → ℝ) :
    (∫ b, g b ∂harperRankinTwoHeightCoin p hp a ha t s) =
      harperRankinTwoHeightCoinWeight p a t s false * g false +
        harperRankinTwoHeightCoinWeight p a t s true * g true := by
  rw [integral_fintype (Integrable.of_finite :
    Integrable g (harperRankinTwoHeightCoin p hp a ha t s))]
  simp only [harperRankinTwoHeightCoin_real_singleton, smul_eq_mul]
  rw [Fintype.sum_bool]
  ring


noncomputable def harperRankinTwoHeightTiltBias
    (p : ℕ) (a t s : ℝ) : ℝ :=
  harperRankinTwoHeightCoinWeight p a t s true -
    harperRankinTwoHeightCoinWeight p a t s false

theorem harperRankinTwoHeightTiltBias_eq
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    harperRankinTwoHeightTiltBias p a t s =
      harperRankinEulerNormalizer p a *
          (2 * harperRankinEulerRadius p a *
              Real.cos (t * Real.log (p : ℝ)) +
            2 * harperRankinEulerRadius p a *
              Real.cos (s * Real.log (p : ℝ))) /
        harperRankinTwoHeightPrimeNormalizer p a t s := by
  unfold harperRankinTwoHeightTiltBias harperRankinTwoHeightCoinWeight
  rw [harperRankinCoordinateFactor_true_eq_base_add,
    harperRankinCoordinateFactor_true_eq_base_add,
    harperRankinCoordinateFactor_false_eq_base_sub,
    harperRankinCoordinateFactor_false_eq_base_sub]
  field_simp [(harperRankinTwoHeightPrimeNormalizer_pos hp ha t s).ne']
  ring

theorem integral_cubeSign_harperRankinTwoHeightCoin
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    (∫ b, Problem520.cubeSign b
        ∂harperRankinTwoHeightCoin p hp a ha t s) =
      harperRankinTwoHeightTiltBias p a t s := by
  rw [integral_harperRankinTwoHeightCoin]
  change harperRankinTwoHeightCoinWeight p a t s false * (-1) +
      harperRankinTwoHeightCoinWeight p a t s true * 1 = _
  unfold harperRankinTwoHeightTiltBias
  ring


noncomputable def harperRankinTwoHeightNormalizer
    (y : ℕ) (a t s : ℝ) : ℝ :=
  ∏ p : Problem520.HarperPrimeIndex y,
    harperRankinTwoHeightPrimeNormalizer p.1 a t s




theorem harperRankinTwoHeightNormalizer_eq_energy_sq_mul_correlation
    (y : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightNormalizer y a t s =
      harperRankinPrimeEnergyNormalizer y a ^ (2 : ℕ) *
        harperRankinTwoHeightCorrelation y a t s := by
  unfold harperRankinTwoHeightNormalizer harperRankinTwoHeightCorrelation
    harperRankinPrimeEnergyNormalizer
  calc
    (∏ p : Problem520.HarperPrimeIndex y,
        harperRankinTwoHeightPrimeNormalizer p.1 a t s) =
      ∏ p : Problem520.HarperPrimeIndex y,
        (harperRankinEulerNormalizer p.1 a ^ (2 : ℕ) *
          harperRankinTwoHeightPrimeCorrelation p.1 a t s) := by
      apply Finset.prod_congr rfl
      intro p _hp
      unfold harperRankinTwoHeightPrimeCorrelation
      have hden : harperRankinEulerNormalizer p.1 a ^ (2 : ℕ) ≠ 0 :=
        pow_ne_zero _ (harperRankinEulerNormalizer_pos p.1 a).ne'
      field_simp [hden, (harperRankinEulerNormalizer_pos p.1 a).ne']
      <;> ring
    _ = (∏ p : Problem520.HarperPrimeIndex y,
          harperRankinEulerNormalizer p.1 a ^ (2 : ℕ)) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperRankinTwoHeightPrimeCorrelation p.1 a t s := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ p : Problem520.HarperPrimeIndex y,
          harperRankinEulerNormalizer p.1 a) ^ (2 : ℕ) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperRankinTwoHeightPrimeCorrelation p.1 a t s := by
      rw [Finset.prod_pow]
    _ = (∏ p ∈ (y + 1).primesBelow,
          harperRankinEulerNormalizer p a) ^ (2 : ℕ) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperRankinTwoHeightPrimeCorrelation p.1 a t s := by
      exact congrArg
        (fun z : ℝ ↦ z ^ (2 : ℕ) *
          ∏ p : Problem520.HarperPrimeIndex y,
            harperRankinTwoHeightPrimeCorrelation p.1 a t s)
        (Finset.prod_coe_sort ((y + 1).primesBelow)
          (fun p ↦ harperRankinEulerNormalizer p a))


noncomputable def harperRankinTwoHeightCubeLaw
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    Measure (Problem520.HarperPrimeCube y) :=
  Measure.pi fun p : Problem520.HarperPrimeIndex y ↦
    harperRankinTwoHeightCoin p.1
      (Nat.prime_of_mem_primesBelow p.property) a ha t s

instance harperRankinTwoHeightCubeLaw_isProbabilityMeasure
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    IsProbabilityMeasure (harperRankinTwoHeightCubeLaw y a ha t s) := by
  unfold harperRankinTwoHeightCubeLaw
  infer_instance



theorem iIndepFun_harperRankinTwoHeightCube_coordinates
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    iIndepFun
      (fun p : Problem520.HarperPrimeIndex y ↦
        fun eta : Problem520.HarperPrimeCube y ↦ eta p)
      (harperRankinTwoHeightCubeLaw y a ha t s) := by
  unfold harperRankinTwoHeightCubeLaw
  exact iIndepFun_pi
    (X := fun _ : Problem520.HarperPrimeIndex y ↦ id)
    (fun _ ↦ aemeasurable_id)



theorem measurePreserving_harperRankinTwoHeightCube_eval
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (p : Problem520.HarperPrimeIndex y) :
    MeasurePreserving
      (fun eta : Problem520.HarperPrimeCube y ↦ eta p)
      (harperRankinTwoHeightCubeLaw y a ha t s)
      (harperRankinTwoHeightCoin p.1
        (Nat.prime_of_mem_primesBelow p.property) a ha t s) := by
  unfold harperRankinTwoHeightCubeLaw
  exact measurePreserving_eval
    (fun q : Problem520.HarperPrimeIndex y ↦
      harperRankinTwoHeightCoin q.1
        (Nat.prime_of_mem_primesBelow q.property) a ha t s) p



theorem integral_harperRankinTwoHeightCube_eval
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (p : Problem520.HarperPrimeIndex y) (g : Bool → ℝ) :
    (∫ eta, g (eta p) ∂harperRankinTwoHeightCubeLaw y a ha t s) =
      ∫ b, g b ∂harperRankinTwoHeightCoin p.1
        (Nat.prime_of_mem_primesBelow p.property) a ha t s := by
  have hmp := measurePreserving_harperRankinTwoHeightCube_eval
    y a ha t s p
  calc
    (∫ eta, g (eta p) ∂harperRankinTwoHeightCubeLaw y a ha t s) =
        ∫ b, g b ∂Measure.map
          (fun eta : Problem520.HarperPrimeCube y ↦ eta p)
          (harperRankinTwoHeightCubeLaw y a ha t s) := by
      symm
      exact integral_map hmp.measurable.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = _ := by rw [hmp.map_eq]

@[simp] theorem harperRankinTwoHeightCubeLaw_real_singleton
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (eta : Problem520.HarperPrimeCube y) :
    (harperRankinTwoHeightCubeLaw y a ha t s).real {eta} =
      ∏ p : Problem520.HarperPrimeIndex y,
        harperRankinTwoHeightCoinWeight p.1 a t s (eta p) := by
  rw [Measure.real, harperRankinTwoHeightCubeLaw, Measure.pi_singleton,
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro p _hp
  rw [← Measure.real, harperRankinTwoHeightCoin_real_singleton]

theorem harperRankinTwoHeightPrimeNormalizer_mul_weight
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a)
    (t s : ℝ) (b : Bool) :
    harperRankinTwoHeightPrimeNormalizer p a t s *
        harperRankinTwoHeightCoinWeight p a t s b =
      harperRankinCoordinateFactor p a t b *
        harperRankinCoordinateFactor p a s b * (1 / 2 : ℝ) := by
  unfold harperRankinTwoHeightCoinWeight
  field_simp [(harperRankinTwoHeightPrimeNormalizer_pos hp ha t s).ne']


theorem harperRankinTwoHeightNormalizer_mul_cubeLaw_singleton
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (eta : Problem520.HarperPrimeCube y) :
    harperRankinTwoHeightNormalizer y a t s *
        (harperRankinTwoHeightCubeLaw y a ha t s).real {eta} =
      harperRankinCubeDensity y a t eta *
        harperRankinCubeDensity y a s eta *
        (Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
          Problem520.coin)).real {eta} := by
  rw [harperRankinTwoHeightCubeLaw_real_singleton,
    Problem520.fairHarperCubeLaw_real_singleton]
  unfold harperRankinTwoHeightNormalizer harperRankinCubeDensity
  calc
    (∏ p : Problem520.HarperPrimeIndex y,
        harperRankinTwoHeightPrimeNormalizer p.1 a t s) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperRankinTwoHeightCoinWeight p.1 a t s (eta p) =
      ∏ p : Problem520.HarperPrimeIndex y,
        (harperRankinTwoHeightPrimeNormalizer p.1 a t s *
          harperRankinTwoHeightCoinWeight p.1 a t s (eta p)) := by
      rw [Finset.prod_mul_distrib]
    _ = ∏ p : Problem520.HarperPrimeIndex y,
        (harperRankinCoordinateFactor p.1 a t (eta p) *
          harperRankinCoordinateFactor p.1 a s (eta p) *
          (1 / 2 : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p _hp
      exact harperRankinTwoHeightPrimeNormalizer_mul_weight
        (Nat.prime_of_mem_primesBelow p.property) ha t s (eta p)
    _ = (∏ p : Problem520.HarperPrimeIndex y,
          harperRankinCoordinateFactor p.1 a t (eta p)) *
        (∏ p : Problem520.HarperPrimeIndex y,
          harperRankinCoordinateFactor p.1 a s (eta p)) *
        ∏ _p : Problem520.HarperPrimeIndex y, (1 / 2 : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]


theorem harperRankinTwoHeightNormalizer_mul_integral_cubeLaw_eq
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (g : Problem520.HarperPrimeCube y → ℝ) :
    harperRankinTwoHeightNormalizer y a t s *
        (∫ eta, g eta ∂harperRankinTwoHeightCubeLaw y a ha t s) =
      ∫ eta,
        (harperRankinCubeDensity y a t eta *
          harperRankinCubeDensity y a s eta) * g eta
        ∂Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
          Problem520.coin) := by
  rw [integral_fintype (Integrable.of_finite :
      Integrable g (harperRankinTwoHeightCubeLaw y a ha t s)),
    integral_fintype (Integrable.of_finite :
      Integrable (fun eta ↦
        (harperRankinCubeDensity y a t eta *
          harperRankinCubeDensity y a s eta) * g eta)
        (Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
          Problem520.coin))),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro eta _heta
  calc
    harperRankinTwoHeightNormalizer y a t s *
        ((harperRankinTwoHeightCubeLaw y a ha t s).real {eta} • g eta) =
      (harperRankinTwoHeightNormalizer y a t s *
          (harperRankinTwoHeightCubeLaw y a ha t s).real {eta}) * g eta := by
      simp only [smul_eq_mul]
      ring
    _ = (harperRankinCubeDensity y a t eta *
          harperRankinCubeDensity y a s eta *
          (Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
            Problem520.coin)).real {eta}) * g eta := by
      rw [harperRankinTwoHeightNormalizer_mul_cubeLaw_singleton]
    _ = (Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
          Problem520.coin)).real {eta} •
        ((harperRankinCubeDensity y a t eta *
          harperRankinCubeDensity y a s eta) * g eta) := by
      simp only [smul_eq_mul]
      ring


theorem harperRankinTwoHeightCubeMass_eq_normalizer_mul_probability
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (A : Set (Problem520.HarperPrimeCube y)) :
    harperRankinTwoHeightCubeMass y a t s A =
      harperRankinTwoHeightNormalizer y a t s *
        (harperRankinTwoHeightCubeLaw y a ha t s).real A := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← integral_indicator_one
    (μ := harperRankinTwoHeightCubeLaw y a ha t s) hA,
    harperRankinTwoHeightNormalizer_mul_integral_cubeLaw_eq]
  unfold harperRankinTwoHeightCubeMass
  rw [← integral_indicator hA]
  apply integral_congr_ae
  exact ae_of_all _ fun eta ↦ by
    by_cases heta : eta ∈ A
    · simp [Set.indicator_of_mem heta]
    · simp [Set.indicator_of_notMem heta]


end


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNormalizerCorrelation.lean.
section

open Finset
open scoped BigOperators

namespace Erdos.Problem1144

private theorem candidate_sub_le_two_log_ratio
    {x q : ℝ} (hq : 0 ≤ q) (hqx : q ≤ x) (hx : x ≤ 1) :
    x - q ≤ 2 * (Real.log (1 + x) - Real.log (1 + q)) := by
  have hxp : 0 < 1 + x := by linarith
  have hqp : 0 < 1 + q := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hqp hxp)
  rw [Real.log_div hqp.ne' hxp.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog hxp.le
  simp only [sub_mul, div_mul_cancel₀ _ hxp.ne', one_mul] at hmul
  have hmono := Real.log_le_log hqp (by linarith : 1 + q ≤ 1 + x)
  have hprod := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hmono)
  nlinarith



theorem candidate_rankinRadius_loss_le_log_normalizer_ratio
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ p : Problem520.HarperPrimeIndex y,
      ((p.1 : ℝ)⁻¹ - harperRankinEulerRadius p.1 a ^ 2)) ≤
      2 * Real.log (Problem520.primeEnergyNormalizer y /
        harperRankinPrimeEnergyNormalizer y a) := by
  rw [Real.log_div (Problem520.primeEnergyNormalizer_pos y).ne'
    (harperRankinPrimeEnergyNormalizer_pos y a).ne']
  unfold Problem520.primeEnergyNormalizer harperRankinPrimeEnergyNormalizer
  rw [Real.log_prod (fun p hp => by positivity),
    Real.log_prod (fun p hp => (harperRankinEulerNormalizer_pos p a).ne'),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_coe_sort ((y + 1).primesBelow)
    (fun p => ((p : ℝ)⁻¹ - harperRankinEulerRadius p a ^ 2))]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := Nat.prime_of_mem_primesBelow hp
  have hq : 0 ≤ harperRankinEulerRadius p a ^ 2 := sq_nonneg _
  have hqx : harperRankinEulerRadius p a ^ 2 ≤ (p : ℝ)⁻¹ := by
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hprime.pos a]
    exact mul_le_of_le_one_right (by positivity)
      (rpow_neg_le_one_of_one_le (by exact_mod_cast hprime.one_le) ha)
  have hx : (p : ℝ)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hprime.one_le)
  exact candidate_sub_le_two_log_ratio hq hqx hx




noncomputable def candidateRankinNormalizerRatioConstant : ℝ :=
  2 * Real.exp (1 - Real.log (Real.log 2) +
    2 * (Real.log 4 + 4) / Real.log 2) / candidateRankinNormalizerConstant

theorem candidateRankinNormalizerRatioConstant_pos :
    0 < candidateRankinNormalizerRatioConstant := by
  unfold candidateRankinNormalizerRatioConstant
  exact div_pos (by positivity) candidateRankinNormalizerConstant_pos


theorem candidate_rankinNormalizer_ratio_le_polynomial
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y)
    (hsize : (1 + 4 * V) * Real.log 4 ≤ Real.log y) :
    Problem520.primeEnergyNormalizer y /
      harperRankinPrimeEnergyNormalizer y (4 * V / Real.log y) ≤
        candidateRankinNormalizerRatioConstant * (1 + 4 * V) := by
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hden : 0 < 1 + 4 * V := by positivity
  have hlow := candidate_rankinNormalizer_lower_polynomial hV hy hsize
  have hupp := Problem520.primeEnergyNormalizer_le_mertensConstant_mul_log
    (show 2 ≤ y by omega)
  have hr : 0 < candidateRankinNormalizerRatioConstant * (1 + 4 * V) :=
    mul_pos candidateRankinNormalizerRatioConstant_pos hden
  rw [div_le_iff₀ (harperRankinPrimeEnergyNormalizer_pos y _)]
  refine hupp.trans ?_
  calc
    _ = (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) *
        (candidateRankinNormalizerConstant * Real.log y / (2 * (1 + 4 * V))) := by
      unfold candidateRankinNormalizerRatioConstant
      field_simp [candidateRankinNormalizerConstant_pos.ne', hden.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hr.le


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianAssembly.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144


noncomputable def candidateScheduledFreshPrimes (α κ T : ℝ) (k : ℕ) (shift : ℝ) :
    Finset ℕ :=
  candidateGridFreshPrimes (candidateScheduleX T)
    (fun i : Fin (candidateScheduleM κ T) =>
      ⌊Real.exp (candidateSchedulePoint α κ T k i shift)⌋₊)



noncomputable def candidateScheduledFreshPrime (α κ T : ℝ) (k : ℕ) (shift : ℝ) :
    Fin (candidateScheduledFreshPrimes α κ T k shift).card ↪o ℕ :=
  (candidateScheduledFreshPrimes α κ T k shift).orderEmbOfFin rfl

theorem candidateScheduledFreshPrime_image (α κ T : ℝ) (k : ℕ) (shift : ℝ) :
    Finset.univ.image (candidateScheduledFreshPrime α κ T k shift) =
      candidateScheduledFreshPrimes α κ T k shift :=
  Finset.image_orderEmbOfFin_univ _ rfl


noncomputable def candidateScheduledGaussianFresh
    (omega : Omega) (α κ T : ℝ) (k : ℕ) (shift : ℝ)
    (v : Fin (candidateScheduledFreshPrimes α κ T k shift).card → ℝ)
    (i : Fin (candidateScheduleM κ T)) : ℝ :=
  ∑ p, (S omega (⌊Real.exp (candidateSchedulePoint α κ T k i shift)⌋₊ /
      candidateScheduledFreshPrime α κ T k shift p) /
      Real.exp (candidateSchedulePoint α κ T k i shift / 2)) * v p




def CandidateScheduledGaussianRobustCrossingStatement (α β κ ρ p0 : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (eta : s → Bool) (b K ε : ℝ), 0 < K → 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∀ k < candidateScheduleN α β κ T,
      ∀ shift ∈ Ioc (0 : ℝ) (2 * Real.pi),
      p0 - ε ≤ ∫ omega,
        (Measure.pi (fun _ : Fin (candidateScheduledFreshPrimes α κ T k shift).card =>
          gaussianReal 0 1)).real
          {v | ∃ i ∈ candidateRetainedIndices
            (fun omega (i : Fin (candidateScheduleM κ T)) =>
              harperCandidateLogOld omega (candidateScheduleX T)
                (candidateSchedulePoint α κ T k i shift)) b ρ omega,
            K ≤ |candidateScheduledGaussianFresh omega α κ T k shift v i|}
          ∂candidateCylinderLaw s eta



theorem candidateScheduleM_eventually_le_time {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, (candidateScheduleM κ T : ℝ) ≤ T := by
  filter_upwards [(candidateScheduleW_tendsto hκ).eventually_ge_atTop 1,
    eventually_ge_atTop (0 : ℝ)] with T hW hT
  have hD : 0 ≤ candidateScheduleD κ T := by unfold candidateScheduleD; positivity
  calc
    _ ≤ candidateScheduleD κ T / (2 * Real.pi) :=
      Nat.floor_le (by positivity)
    _ ≤ candidateScheduleD κ T := div_le_self hD (by linarith [Real.pi_gt_three])
    _ ≤ T := div_le_self hT (by nlinarith [sq_nonneg (candidateScheduleW κ T - 1)])



theorem candidateSchedule_gaussian_replacement_error_tendsto_zero
    {κ β : ℝ} (hκ : 0 < κ) (hβ : β < 4 / 3) (C : ℝ) :
    Tendsto (fun T => C * (candidateScheduleM κ T : ℝ) ^ 3 *
      Real.exp ((3 * β / 2 - 2) * T)) atTop (𝓝 0) := by
  have hz : Tendsto (fun T => (candidateScheduleM κ T : ℝ) ^ 3 *
      Real.exp ((3 * β / 2 - 2) * T)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (candidate_polynomial_cubic_budget_tendsto_zero hβ 3)
    · exact Eventually.of_forall fun T => by positivity
    · filter_upwards [candidateScheduleM_eventually_le_time hκ] with T hT
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hT 3) (Real.exp_pos _).le
  simpa only [mul_zero, mul_assoc] using hz.const_mul C




theorem candidateScheduledRobustCrossing_of_gaussian
    {α β κ ρ p0 : ℝ} (hα : 1 < α) (hαβ : α < β) (hβ : β < 4 / 3)
    (hκ : 0 < κ)
    (hGaussian : CandidateScheduledGaussianRobustCrossingStatement α β κ ρ p0) :
    CandidateScheduledRobustCrossingStatement α β κ ρ p0 := by
  intro s eta b K ε hK hε
  obtain ⟨C, _, hcompare⟩ :=
    candidate_conditional_logFresh_max_comparison hK (δ := 1) (by norm_num)
  have herror := (candidateSchedule_gaussian_replacement_error_tendsto_zero hκ hβ C).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  filter_upwards [hGaussian s eta b (K + 1) (ε / 2) (by linarith) (by positivity),
    herror, candidateSchedule_eventually_prefix s,
    candidateSchedule_eventually_cutoff_square (show β < 2 by linarith),
    eventually_ge_atTop (Real.log 2), eventually_ge_atTop (0 : ℝ)]
    with T hG hErr hs hcut hT hT0
  intro k hk shift hshift
  let u : Fin (candidateScheduleM κ T) → ℝ :=
    fun i => candidateSchedulePoint α κ T k i shift
  let q := candidateScheduledFreshPrime α κ T k shift
  have hpoints (i : Fin (candidateScheduleM κ T)) :
      u i ∈ Ioc (α * T) (β * T) := by
    exact candidate_grid_point_mem_window (by positivity)
      (candidateSchedule_cover hαβ.le hT0) hk i.isLt hshift
  have hu (i : Fin (candidateScheduleM κ T)) : u i ≤ β * T := (hpoints i).2
  have hposcut (i : Fin (candidateScheduleM κ T)) :
      0 ≤ u i ∧ ⌊Real.exp (u i)⌋₊ < ⌊Real.exp T⌋₊ ^ 2 :=
    ⟨(mul_nonneg (by linarith : 0 ≤ α) hT0).trans (hpoints i).1.le,
      hcut (u i) (hu i)⟩
  have hc := hcompare (candidateScheduledFreshPrimes α κ T k shift).card
    (candidateScheduleM κ T) s eta u q T β b ρ q.injective hT hs
    (candidateScheduledFreshPrime_image α κ T k shift) hposcut hu
  have hg := hG k hk shift hshift
  have hchain := hg.trans hc
  dsimp only [u, candidateScheduleX] at hchain ⊢
  linarith




theorem erdos1144_of_candidateScheduledGaussianRobustCrossing
    {α β κ ρ p0 : ℝ} (hα : 1 < α) (hαβ : α < β) (hβ : β < 4 / 3)
    (hκ : 0 < κ) (hρ : ρ < 1) (hp0 : 0 < p0)
    (hGaussian : CandidateScheduledGaussianRobustCrossingStatement α β κ ρ p0) :
    Erdos1144 :=
  erdos1144_of_candidateScheduledRobustCrossing hα hαβ hβ hκ hρ hp0
    (candidateScheduledRobustCrossing_of_gaussian hα hαβ hβ hκ hGaussian)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRowFourier.lean.
section

open MeasureTheory Finset
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section

private theorem phase_add (x y : ℝ) :
    candidateCovariancePhase (x + y) =
      candidateCovariancePhase x * candidateCovariancePhase y := by
  simp [candidateCovariancePhase, add_mul, Complex.exp_add]

private theorem phase_conj (x : ℝ) :
    starRingEnd ℂ (candidateCovariancePhase x) = candidateCovariancePhase (-x) := by
  rw [candidateCovariancePhase, ← Complex.exp_conj]
  simp [candidateCovariancePhase]

private theorem phase_norm (x : ℝ) : ‖candidateCovariancePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem phase_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    candidateCovariancePhase (∑ i ∈ s, x i) = ∏ i ∈ s, candidateCovariancePhase (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [candidateCovariancePhase]
  | @insert a s ha ih => simp [ha, phase_add, ih]



def candidateRowPowerMeasure {X : Type*} [MeasurableSpace X] (ν : Measure X) (k : ℕ) :
    Measure ((Fin k → X) × (Fin k → X)) :=
  (Measure.pi fun _ : Fin k => ν).prod (Measure.pi fun _ : Fin k => ν)


def candidateRowPowerFrequency {X : Type*} {k : ℕ} (b : X → ℝ)
    (z : (Fin k → X) × (Fin k → X)) : ℝ :=
  (∑ i, b (z.1 i)) - ∑ i, b (z.2 i)


def candidateRowPowerAmplitude {X : Type*} {k : ℕ} (f : X → ℂ)
    (z : (Fin k → X) × (Fin k → X)) : ℂ :=
  (∏ i, f (z.1 i)) * starRingEnd ℂ (∏ i, f (z.2 i))


def candidateRowFourierSum (n : ℕ) (h x : ℝ) : ℂ :=
  ∑ j ∈ range n, candidateCovariancePhase ((j : ℝ) * h * x)

private theorem amplitude_phase {X : Type*} {k : ℕ} (f : X → ℂ) (b : X → ℝ)
    (u : ℝ) (z : (Fin k → X) × (Fin k → X)) :
    candidateRowPowerAmplitude (fun x => f x * candidateCovariancePhase (u * b x)) z =
      candidateRowPowerAmplitude f z * candidateCovariancePhase (u * candidateRowPowerFrequency b z) := by
  unfold candidateRowPowerAmplitude candidateRowPowerFrequency
  simp only [Finset.prod_mul_distrib, map_mul]
  rw [← phase_sum, ← phase_sum, phase_conj]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hp : candidateCovariancePhase (u * ∑ i, b (z.1 i)) *
      candidateCovariancePhase (-(u * ∑ i, b (z.2 i))) =
      candidateCovariancePhase (u * ((∑ i, b (z.1 i)) - ∑ i, b (z.2 i))) := by
    rw [← phase_add]
    congr 1
    ring
  calc
    _ = ((∏ i, f (z.1 i)) * starRingEnd ℂ (∏ i, f (z.2 i))) *
      (candidateCovariancePhase (u * ∑ i, b (z.1 i)) *
        candidateCovariancePhase (-(u * ∑ i, b (z.2 i)))) := by ring
    _ = _ := by rw [hp]



theorem candidate_fourier_even_power_eq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] (f : X → ℂ) (b : X → ℝ) (u : ℝ) (k : ℕ) :
    ((‖∫ x, f x * candidateCovariancePhase (u * b x) ∂ν‖ ^ (2 * k) : ℝ) : ℂ) =
      ∫ z, candidateRowPowerAmplitude f z *
        candidateCovariancePhase (u * candidateRowPowerFrequency b z)
        ∂candidateRowPowerMeasure ν k := by
  let g := fun x => f x * candidateCovariancePhase (u * b x)
  have hp := integral_fintype_prod_eq_pow (ι := Fin k) (μ := ν) g
  simp only [Fintype.card_fin] at hp
  have he : ((‖∫ x, g x ∂ν‖ ^ (2 * k) : ℝ) : ℂ) =
      (∫ x, g x ∂ν) ^ k * starRingEnd ℂ ((∫ x, g x ∂ν) ^ k) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
    congr 2
    omega
  calc
    _ = (∫ x : Fin k → X, ∏ i, g (x i) ∂Measure.pi (fun _ => ν)) *
        starRingEnd ℂ (∫ x : Fin k → X, ∏ i, g (x i) ∂Measure.pi (fun _ => ν)) := by
      exact he.trans (congrArg₂ (fun a b : ℂ => a * starRingEnd ℂ b) hp.symm hp.symm)
    _ = ∫ z, candidateRowPowerAmplitude g z ∂candidateRowPowerMeasure ν k := by
      unfold candidateRowPowerAmplitude candidateRowPowerMeasure
      calc
        _ = (∫ x : Fin k → X, ∏ i, g (x i) ∂Measure.pi (fun _ => ν)) *
            (∫ x : Fin k → X, starRingEnd ℂ (∏ i, g (x i)) ∂Measure.pi (fun _ => ν)) := by
          congr 1
          exact integral_conj.symm
        _ = _ := (integral_prod_mul _ _).symm
    _ = _ := integral_congr_ae (ae_of_all _ (amplitude_phase f b u))

private theorem amplitude_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SigmaFinite ν] {f : X → ℂ} (hf : Integrable f ν) (k : ℕ) :
    Integrable (candidateRowPowerAmplitude f) (candidateRowPowerMeasure ν k) := by
  have hp : Integrable (fun x : Fin k → X => ∏ i, f (x i)) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod (fun _ => hf)
  have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp hp
  have hh := hp.mul_prod hc
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hh
  exact hh

private theorem amplitude_phase_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SigmaFinite ν] {f : X → ℂ} (hfm : Measurable f)
    (hf : Integrable f ν) {b : X → ℝ} (hb : Measurable b) (k : ℕ) (u : ℝ) :
    Integrable (fun z => candidateRowPowerAmplitude f z *
      candidateCovariancePhase (u * candidateRowPowerFrequency b z)) (candidateRowPowerMeasure ν k) := by
  apply (amplitude_integrable hf k).norm.mono'
  · apply Measurable.aestronglyMeasurable
    unfold candidateRowPowerAmplitude candidateCovariancePhase candidateRowPowerFrequency
    fun_prop
  · exact ae_of_all _ fun z => by rw [norm_mul, phase_norm, mul_one]



theorem candidate_fourier_row_power_sum_eq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : X → ℂ} (hfm : Measurable f)
    (hf : Integrable f ν) {b : X → ℝ} (hb : Measurable b)
    (u h : ℝ) (n k : ℕ) :
    ((∑ j ∈ range n, ‖∫ x, f x * candidateCovariancePhase ((u + j * h) * b x) ∂ν‖ ^ (2 * k) : ℝ) : ℂ) =
      ∫ z, candidateRowPowerAmplitude f z *
        candidateCovariancePhase (u * candidateRowPowerFrequency b z) *
        candidateRowFourierSum n h (candidateRowPowerFrequency b z)
        ∂candidateRowPowerMeasure ν k := by
  simp only [Complex.ofReal_sum]
  simp_rw [candidate_fourier_even_power_eq ν f b _ k]
  rw [← integral_finsetSum _ (fun j _ => amplitude_phase_integrable hfm hf hb k _)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    unfold candidateRowFourierSum
    simp_rw [add_mul, phase_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring



theorem candidate_fourier_row_power_sum_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : X → ℂ} (hfm : Measurable f)
    (hf : Integrable f ν) {b : X → ℝ} (hb : Measurable b)
    (u h : ℝ) (n k : ℕ) :
    (∑ j ∈ range n, ‖∫ x, f x * candidateCovariancePhase ((u + j * h) * b x) ∂ν‖ ^ (2 * k)) ≤
      ∫ z, ‖candidateRowPowerAmplitude f z‖ *
        ‖candidateRowFourierSum n h (candidateRowPowerFrequency b z)‖
        ∂candidateRowPowerMeasure ν k := by
  have he := congrArg norm (candidate_fourier_row_power_sum_eq ν hfm hf hb u h n k)
  have hn : 0 ≤ ∑ j ∈ range n,
      ‖∫ x, f x * candidateCovariancePhase ((u + j * h) * b x) ∂ν‖ ^ (2 * k) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at he
  refine he.le.trans ?_
  convert norm_integral_le_integral_norm _ using 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [norm_mul, phase_norm, mul_one]


theorem candidate_rowFourierSum_norm_le_card (n : ℕ) (h x : ℝ) :
    ‖candidateRowFourierSum n h x‖ ≤ n := by
  calc
    _ ≤ ∑ j ∈ range n, ‖candidateCovariancePhase ((j : ℝ) * h * x)‖ := norm_sum_le _ _
    _ = _ := by simp [phase_norm]


theorem candidate_rowFourierSum_norm_mul_chord_le (n : ℕ) (h x : ℝ) :
    ‖candidateRowFourierSum n h x‖ * ‖candidateCovariancePhase (h * x) - 1‖ ≤ 2 := by
  have he (j : ℕ) : candidateCovariancePhase ((j : ℝ) * h * x) =
      candidateCovariancePhase (h * x) ^ j := by
    rw [candidateCovariancePhase, candidateCovariancePhase, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hg := congrArg norm (geom_sum_mul (candidateCovariancePhase (h * x)) n)
  simp only [← he, norm_mul] at hg
  calc
    _ = ‖candidateCovariancePhase ((n : ℝ) * h * x) - 1‖ := hg
    _ ≤ ‖candidateCovariancePhase ((n : ℝ) * h * x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by norm_num [phase_norm]


theorem candidate_rowFourierSum_norm_le_of_chord_ge (n : ℕ) (h x : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hx : ε ≤ ‖candidateCovariancePhase (h * x) - 1‖) :
    ‖candidateRowFourierSum n h x‖ ≤ min (n : ℝ) (2 / ε) := by
  refine le_min (candidate_rowFourierSum_norm_le_card n h x) ?_
  apply (le_div_iff₀ hε).mpr
  exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
    (candidate_rowFourierSum_norm_mul_chord_le n h x)


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronL2.lean.
section

open MeasureTheory FourierTransform
open scoped ComplexInnerProductSpace Topology

namespace Erdos.Problem1144



theorem candidate_literal_fourierInv_eq_L2_ae {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ hf₂.toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  have hcont : Continuous (𝓕⁻ f) := by
    have hc : Continuous (𝓕 f) := by
      change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ ℝ) f)
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner hf
    simpa only [Function.comp_def, ← Real.fourierInv_eq_fourier_neg] using hc.comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕⁻ hf₂.toLp)).locallyIntegrable (by norm_num))
  intro g hg hc
  let φ : SchwartzMap ℝ ℂ :=
    (hc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
      (show ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) by fun_prop)
  have h := congrArg (fun d : TemperedDistribution ℝ ℂ => d φ)
    (Lp.fourierInv_toTemperedDistribution_eq hf₂.toLp)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at h
  have hp := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -LinearMap.mul ℝ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_mul.neg φ.integrable hf
  change (∫ ξ, (∫ v, Real.fourierChar (-(-(v * ξ))) • φ v) • f ξ) =
    ∫ x, φ x • (∫ v, Real.fourierChar (-(-(x * v))) • f v) at hp
  have hp' : (∫ ξ, (𝓕⁻ φ) ξ • f ξ) = ∫ x, φ x • (𝓕⁻ f) x := by
    simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq,
      neg_mul, mul_neg, neg_neg, mul_comm] using hp
  have he : (∫ ξ, (𝓕⁻ φ) ξ • (hf₂.toLp : ℝ → ℂ) ξ) =
      ∫ ξ, (𝓕⁻ φ) ξ • f ξ := by
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [hx]
  rw [he, hp'] at h
  have hφ (x : ℝ) : φ x = (g x : ℂ) := rfl
  simpa only [hφ, Complex.real_smul, smul_eq_mul] using h


theorem candidate_integral_norm_sq_eq_toLp_norm_sq {f : ℝ → ℂ} (hf : MemLp f 2) :
    (∫ x, ‖f x‖ ^ 2) = ‖hf.toLp‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) hf.toLp
  rw [L2.inner_def] at h
  calc
    _ = ∫ x, ⟪(hf.toLp : ℝ → ℂ) x, (hf.toLp : ℝ → ℂ) x⟫ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp [hx, inner_self_eq_norm_sq_to_K]
    _ = _ := h



theorem candidate_inverse_fourier_error_integral_eq {f g : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hg : Integrable g) (hg₂ : MemLp g 2) :
    (∫ x, ‖(𝓕⁻ g) x - f x‖ ^ 2) = ∫ ξ, ‖g ξ - (𝓕 f) ξ‖ ^ 2 := by
  let U : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ hg₂.toLp - hf₂.toLp
  let V : Lp ℂ 2 (volume : Measure ℝ) := hg₂.toLp - 𝓕 hf₂.toLp
  have hU : (fun x => (𝓕⁻ g) x - f x) =ᵐ[volume] (U : ℝ → ℂ) := by
    filter_upwards [candidate_literal_fourierInv_eq_L2_ae hg hg₂,
      hf₂.coeFn_toLp, Lp.coeFn_sub (𝓕⁻ hg₂.toLp) hf₂.toLp] with x hx hy hz
    exact (congrArg₂ (· - ·) hx hy.symm).trans hz.symm
  have hV : (fun x => g x - (𝓕 f) x) =ᵐ[volume] (V : ℝ → ℂ) := by
    filter_upwards [hg₂.coeFn_toLp, candidate_literal_fourier_eq_L2_ae hf hf₂,
      Lp.coeFn_sub hg₂.toLp (𝓕 hf₂.toLp)] with x hx hy hz
    exact (congrArg₂ (· - ·) hx.symm hy).trans hz.symm
  have hnorm (W : Lp ℂ 2 (volume : Measure ℝ)) :
      (∫ x, ‖W x‖ ^ 2) = ‖W‖ ^ 2 := by
    have h := candidate_integral_norm_sq_eq_toLp_norm_sq (Lp.memLp W)
    simpa only [Lp.toLp_coeFn] using h
  calc
    _ = ∫ x, ‖U x‖ ^ 2 := integral_congr_ae (hU.fun_comp fun z => ‖z‖ ^ 2)
    _ = ‖U‖ ^ 2 := hnorm U
    _ = ‖V‖ ^ 2 := by
      have he : 𝓕 U = V := by
        change (Lp.fourierTransformₗᵢ ℝ ℂ) (𝓕⁻ hg₂.toLp - hf₂.toLp) = V
        rw [map_sub]
        change 𝓕 (𝓕⁻ hg₂.toLp) - 𝓕 hf₂.toLp = V
        rw [fourier_fourierInv_eq]
      rw [← he, Lp.norm_fourier_eq]
    _ = ∫ x, ‖V x‖ ^ 2 := (hnorm V).symm
    _ = _ := integral_congr_ae (hV.symm.fun_comp fun z => ‖z‖ ^ 2)



theorem candidate_hard_fourier_cutoff_error_eq {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (H : ℝ) :
    (∫ x, ‖(𝓕⁻ ((Set.Icc (-H) H).indicator (𝓕 f))) x - f x‖ ^ 2) =
      ∫ ξ in (Set.Icc (-H) H)ᶜ, ‖(𝓕 f) ξ‖ ^ 2 := by
  have hF : Continuous (𝓕 f) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ ℝ) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf
  have hi : Integrable ((Set.Icc (-H) H).indicator (𝓕 f)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
    (hF.continuousOn.integrableOn_compact isCompact_Icc)
  have h₂ : MemLp ((Set.Icc (-H) H).indicator (𝓕 f)) 2 :=
    (candidate_literal_fourier_memLp_two hf hf₂).indicator measurableSet_Icc.nullMeasurableSet
  rw [candidate_inverse_fourier_error_integral_eq hf hf₂ hi h₂,
    ← integral_indicator measurableSet_Icc.compl]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    by_cases hξ : ξ ∈ Set.Icc (-H) H
    · simp [hξ]
    · simp [hξ]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceKernel.lean.
section

open MeasureTheory Set
open scoped Interval BigOperators

namespace Erdos.Problem1144

noncomputable section

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    change Continuous (fun z : ℝ × ℂ => (z.1 : ℂ) * z.2)
    fun_prop





private theorem covKernel_phase_norm (x : ℝ) : ‖candidateCovariancePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem phase_deriv (h r : ℝ) :
    HasDerivAt (fun x : ℝ => candidateCovariancePhase (-h * x))
      (((-h : ℝ) : ℂ) * Complex.I * candidateCovariancePhase (-h * r)) r := by
  have hd := (((hasDerivAt_id r).const_mul (-h)).ofReal_comp.mul_const Complex.I).cexp
  convert hd using 1 <;> simp only [candidateCovariancePhase, id_eq, mul_one] <;> ring

private theorem phase_div_deriv (h r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => candidateCovariancePhase (-h * x) / (x : ℂ))
      (((-h : ℝ) : ℂ) * Complex.I * (candidateCovariancePhase (-h * r) / (r : ℂ)) -
        candidateCovariancePhase (-h * r) / (r : ℂ) ^ 2) r := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  convert (phase_deriv h r).div (hasDerivAt_id r).ofReal_comp hrC using 1 <;>
    simp only [Complex.ofReal_one, id_eq] <;>
    first | (funext x <;> simp only [Pi.div_apply] <;> ring) | (field_simp <;> ring)

private theorem continuousOn_phase_div_pow (T B h : ℝ) (hT : 0 < T) (n : ℕ) :
    ContinuousOn (fun r : ℝ => candidateCovariancePhase (-h * r) / (r : ℂ) ^ n) (Icc T B) := by
  apply ContinuousOn.div
  · unfold candidateCovariancePhase
    fun_prop
  · fun_prop
  · intro r hr
    apply pow_ne_zero
    exact_mod_cast (hT.trans_le hr.1).ne'


theorem candidate_whiteKernel_eq_interval {T B : ℝ} (hTB : T ≤ B) (h : ℝ) :
    candidateCovarianceWhiteKernel T B h =
      ∫ r in T..B, candidateCovariancePhase (-h * r) / (r : ℂ) := by
  rw [candidateCovarianceWhiteKernel, candidateCovarianceMeasureKernel,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hTB]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by push_cast; ring


theorem candidate_whiteKernel_norm_le_log {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (h : ℝ) :
    ‖candidateCovarianceWhiteKernel T B h‖ ≤ Real.log (B / T) := by
  rw [candidate_whiteKernel_eq_interval hTB]
  have hi : IntervalIntegrable (fun r : ℝ => 1 / r) volume T B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTB]
    exact continuousOn_const.div continuousOn_id fun r hr => (hT.trans_le hr.1).ne'
  calc
    _ ≤ ∫ r in T..B, 1 / r := by
      apply intervalIntegral.norm_integral_le_of_norm_le hTB _ hi
      exact Filter.Eventually.of_forall fun r hr => by
        rw [norm_div, covKernel_phase_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hT.trans hr.1)]
    _ = _ := integral_one_div_of_pos hT (hT.trans_le hTB)

private theorem integral_inv_sq (T B : ℝ) (hT : 0 < T) (hTB : T ≤ B) :
    (∫ r in T..B, 1 / r ^ 2) = 1 / T - 1 / B := by
  have hd (r : ℝ) (hr : r ∈ uIcc T B) :
      HasDerivAt (fun x : ℝ => -(1 / x)) (1 / r ^ 2) r := by
    have hr0 : r ≠ 0 := (hT.trans_le (uIcc_of_le hTB ▸ hr).1).ne'
    convert ((hasDerivAt_id r).inv hr0).neg using 1
    · funext x
      simp
    · simp [neg_div]
  have hi : IntervalIntegrable (fun r : ℝ => 1 / r ^ 2) volume T B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTB]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun r hr =>
      pow_ne_zero 2 (hT.trans_le hr.1).ne'
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  linarith



theorem candidate_whiteKernel_integration_by_parts
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (h : ℝ) :
    (((-h : ℝ) : ℂ) * Complex.I) * candidateCovarianceWhiteKernel T B h =
      candidateCovariancePhase (-h * B) / (B : ℂ) -
      candidateCovariancePhase (-h * T) / (T : ℂ) +
      ∫ r in T..B, candidateCovariancePhase (-h * r) / (r : ℂ) ^ 2 := by
  have hi (n : ℕ) : IntervalIntegrable
      (fun r : ℝ => candidateCovariancePhase (-h * r) / (r : ℂ) ^ n) volume T B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTB]
    exact continuousOn_phase_div_pow T B h hT n
  have hi1 : IntervalIntegrable
      (fun r : ℝ => candidateCovariancePhase (-h * r) / (r : ℂ)) volume T B := by
    simpa only [pow_one] using hi 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => phase_div_deriv h r (hT.trans_le (uIcc_of_le hTB ▸ hr).1).ne')
    ((hi1.const_mul (((-h : ℝ) : ℂ) * Complex.I)).sub (hi 2))
  rw [intervalIntegral.integral_sub
    (hi1.const_mul (((-h : ℝ) : ℂ) * Complex.I)) (hi 2),
    ] at hFTC
  have hconst : (∫ r in T..B, (((-h : ℝ) : ℂ) * Complex.I) *
      (candidateCovariancePhase (-h * r) / (r : ℂ))) =
      (((-h : ℝ) : ℂ) * Complex.I) *
      ∫ r in T..B, candidateCovariancePhase (-h * r) / (r : ℂ) := by
    simpa only [smul_eq_mul] using intervalIntegral.integral_smul
      (((-h : ℝ) : ℂ) * Complex.I)
      (fun r : ℝ => candidateCovariancePhase (-h * r) / (r : ℂ))
  rw [hconst, ← candidate_whiteKernel_eq_interval hTB] at hFTC
  exact sub_eq_iff_eq_add.mp hFTC



theorem candidate_whiteKernel_norm_le_inverse_gap
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) {h : ℝ} (hh : h ≠ 0) :
    ‖candidateCovarianceWhiteKernel T B h‖ ≤ 2 / (T * |h|) := by
  have hB : 0 < B := hT.trans_le hTB
  have hrem : ‖∫ r in T..B, candidateCovariancePhase (-h * r) / (r : ℂ) ^ 2‖ ≤ 1 / T - 1 / B := by
    have hi : IntervalIntegrable (fun r : ℝ => 1 / r ^ 2) volume T B := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hTB]
      exact continuousOn_const.div (continuousOn_id.pow 2) fun r hr =>
        pow_ne_zero 2 (hT.trans_le hr.1).ne'
    calc
      _ ≤ ∫ r in T..B, 1 / r ^ 2 := by
        apply intervalIntegral.norm_integral_le_of_norm_le hTB _ hi
        exact Filter.Eventually.of_forall fun r hr => by
          rw [norm_div, covKernel_phase_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hT.trans hr.1)]
      _ = _ := integral_inv_sq T B hT hTB
  have heq := candidate_whiteKernel_integration_by_parts hT hTB h
  have hnorm := congrArg norm heq
  have hcoef : ‖(((-h : ℝ) : ℂ) * Complex.I)‖ = |h| := by simp
  rw [norm_mul, hcoef] at hnorm
  have hbound : |h| * ‖candidateCovarianceWhiteKernel T B h‖ ≤ 2 / T := by
    rw [hnorm]
    calc
      _ ≤ ‖candidateCovariancePhase (-h * B) / (B : ℂ) -
          candidateCovariancePhase (-h * T) / (T : ℂ)‖ +
          ‖∫ r in T..B, candidateCovariancePhase (-h * r) / (r : ℂ) ^ 2‖ := norm_add_le _ _
      _ ≤ (‖candidateCovariancePhase (-h * B) / (B : ℂ)‖ +
          ‖candidateCovariancePhase (-h * T) / (T : ℂ)‖) + (1 / T - 1 / B) :=
        (add_le_add) (norm_sub_le _ _) hrem
      _ = _ := by
        rw [norm_div, norm_div, covKernel_phase_norm, covKernel_phase_norm,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hB, abs_of_pos hT]
        ring
  apply (le_div_iff₀ (mul_pos hT (abs_pos.mpr hh))).mpr
  have := (mul_le_mul_of_nonneg_left hbound hT.le)
  have hcancel : T * (2 / T) = 2 := by field_simp
  rw [hcancel] at this
  nlinarith

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailArithmetic.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144



noncomputable def candidateWeightedLogProcess (ω : Omega) (t : ℝ) : ℝ :=
  if 0 ≤ t then squarefreeCriticalSum ω (⌊Real.exp t⌋₊ - 1) else 0



noncomputable def candidateLogSquareError (ω : Omega) (t : ℝ) : ℝ :=
  if 0 ≤ t then harperCandidateLogNormalization t *
    trackBError ω (⌊Real.exp t⌋₊ - 1) else 0


theorem measurable_candidateLogSquareError :
    Measurable fun z : Omega × ℝ => candidateLogSquareError z.1 z.2 := by
  have hR : Measurable fun z : Omega × ℕ => trackBError z.1 z.2 :=
    measurable_from_prod_countable_left measurable_trackBError
  exact ((measurable_harperCandidateLogNormalization.comp measurable_snd).mul
    (hR.comp (measurable_fst.prodMk
      (((Real.measurable_exp.comp measurable_snd).nat_floor).sub measurable_const)))).ite
        (measurableSet_le measurable_const measurable_snd) measurable_const



theorem candidateLogProcess_eq_weighted_add_error (ω : Omega) (t : ℝ) :
    harperCandidateLogProcess ω t =
      harperCandidateLogNormalization t * candidateWeightedLogProcess ω t +
        candidateLogSquareError ω t := by
  by_cases ht : 0 ≤ t
  · have he : normSum ω (⌊Real.exp t⌋₊ - 1) = cutoffNormSum ω ⌊Real.exp t⌋₊ := by
      simpa only [Nat.sub_add_cancel (harperCandidateLogCutoff_pos ht)] using
        normSum_eq_cutoffNormSum_succ ω (⌊Real.exp t⌋₊ - 1)
    rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht, ← he]
    simp only [candidateWeightedLogProcess, candidateLogSquareError, if_pos ht, trackBError]
    ring
  · simp [harperCandidateLogProcess, candidateWeightedLogProcess, candidateLogSquareError, ht]

theorem candidate_integrable_logSquareError_sq (t : ℝ) :
    Integrable (fun ω => candidateLogSquareError ω t ^ 2) mu := by
  by_cases ht : 0 ≤ t
  · simpa only [candidateLogSquareError, if_pos ht, mul_pow] using
      (integrable_trackBError_sq (⌊Real.exp t⌋₊ - 1)).const_mul
        (harperCandidateLogNormalization t ^ 2)
  · simp only [candidateLogSquareError, if_neg ht, zero_pow (by decide : 2 ≠ 0)]
    exact integrable_const (0 : ℝ)


theorem candidate_integral_logSquareError_sq_le_one (t : ℝ) :
    (∫ ω, candidateLogSquareError ω t ^ 2 ∂mu) ≤ 1 := by
  by_cases ht : 0 ≤ t
  · simp only [candidateLogSquareError, if_pos ht, mul_pow, integral_const_mul]
    have hnorm := harperCandidateLogNormalization_mem_Icc t
    have hnsq : harperCandidateLogNormalization t ^ 2 ≤ 1 := by nlinarith [hnorm.1, hnorm.2]
    exact (mul_le_mul_of_nonneg_left (integral_trackBError_sq_le_one _)
      (sq_nonneg _)).trans (by simpa only [mul_one] using hnsq)
  · simp [candidateLogSquareError, ht]



def CandidateWeightedLogBound (ω : Omega) (K : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → |candidateWeightedLogProcess ω t| ≤ K * Real.log (t + 2)



theorem candidateLogProcess_sq_le_of_weighted_bound
    {ω : Omega} {K : ℝ} (hK : 0 ≤ K) (hR : CandidateWeightedLogBound ω K)
    {t : ℝ} (ht : 0 ≤ t) :
    harperCandidateLogProcess ω t ^ 2 ≤
      2 * K ^ 2 * Real.log (t + 2) ^ 2 + 2 * candidateLogSquareError ω t ^ 2 := by
  have hnorm := harperCandidateLogNormalization_mem_Icc t
  have hl : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have hmain : |harperCandidateLogNormalization t * candidateWeightedLogProcess ω t| ≤
      K * Real.log (t + 2) := by
    rw [abs_mul, abs_of_nonneg hnorm.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hnorm.2).trans (hR t ht)
  have hsq : (harperCandidateLogNormalization t * candidateWeightedLogProcess ω t) ^ 2 ≤
      (K * Real.log (t + 2)) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (mul_nonneg hK hl)] using hmain)
  rw [candidateLogProcess_eq_weighted_add_error]
  nlinarith [sq_nonneg (harperCandidateLogNormalization t *
    candidateWeightedLogProcess ω t - candidateLogSquareError ω t)]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralCovariance.lean.
section

open MeasureTheory Set FourierTransform
open scoped BigOperators ComplexInnerProductSpace

namespace Erdos.Problem1144




noncomputable def candidateSpectralCovariance {ι : Type*}
    (μ : Measure ℝ) (u : ι → ℝ) (w : ℝ → ℝ) : Matrix ι ι ℝ :=
  candidateWeightedGram μ (fun i τ => Real.cos (u i * τ)) w +
    candidateWeightedGram μ (fun i τ => Real.sin (u i * τ)) w

private theorem candidate_integrable_trig_product
    {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w μ)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, ‖f x‖ ≤ 1) (hg₁ : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x => w x * f x * g x) μ := by
  exact (hw.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hf₁)).mul_bdd
    hg.aestronglyMeasurable (ae_of_all _ hg₁)

private theorem candidate_integrable_cos_product
    {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w μ) (u v : ℝ) :
    Integrable (fun τ => w τ * Real.cos (u * τ) * Real.cos (v * τ)) μ :=
  candidate_integrable_trig_product hw _ _ (by fun_prop) (by fun_prop)
    (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _)

private theorem candidate_integrable_sin_product
    {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w μ) (u v : ℝ) :
    Integrable (fun τ => w τ * Real.sin (u * τ) * Real.sin (v * τ)) μ :=
  candidate_integrable_trig_product hw _ _ (by fun_prop) (by fun_prop)
    (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _)


theorem candidateSpectralCovariance_posSemidef {ι : Type*} [Finite ι]
    (μ : Measure ℝ) (u : ι → ℝ) {w : ℝ → ℝ}
    (hw : Integrable w μ) (hn : ∀ᵐ τ ∂μ, 0 ≤ w τ) :
    (candidateSpectralCovariance μ u w).PosSemidef := by
  apply Matrix.PosSemidef.add
  · apply candidateWeightedGram_posSemidef
    · exact fun i j => candidate_integrable_cos_product hw (u i) (u j)
    · exact hn.mono fun _ h => Or.inl h
  · apply candidateWeightedGram_posSemidef
    · exact fun i j => candidate_integrable_sin_product hw (u i) (u j)
    · exact hn.mono fun _ h => Or.inl h


theorem candidateSpectralCovariance_sub_posSemidef {ι : Type*} [Finite ι]
    (μ : Measure ℝ) (u : ι → ℝ) {w₀ w₁ : ℝ → ℝ}
    (h₀ : Integrable w₀ μ) (h₁ : Integrable w₁ μ)
    (hw : ∀ᵐ τ ∂μ, w₀ τ ≤ w₁ τ) :
    (candidateSpectralCovariance μ u w₁ - candidateSpectralCovariance μ u w₀).PosSemidef := by
  have hc := candidateWeightedGram_sub_posSemidef μ
    (fun i τ => Real.cos (u i * τ)) w₀ w₁
    (fun i j => candidate_integrable_cos_product h₀ (u i) (u j))
    (fun i j => candidate_integrable_cos_product h₁ (u i) (u j))
    (hw.mono fun _ h => Or.inl h)
  have hs := candidateWeightedGram_sub_posSemidef μ
    (fun i τ => Real.sin (u i * τ)) w₀ w₁
    (fun i j => candidate_integrable_sin_product h₀ (u i) (u j))
    (fun i j => candidate_integrable_sin_product h₁ (u i) (u j))
    (hw.mono fun _ h => Or.inl h)
  convert hc.add hs using 1
  ext i j
  simp only [candidateSpectralCovariance, Matrix.sub_apply, Matrix.add_apply]
  ring


theorem candidateSpectralCovariance_restrict {ι : Type*}
    (μ : Measure ℝ) (u : ι → ℝ) (w : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    candidateSpectralCovariance (μ.restrict S) u w =
      candidateSpectralCovariance μ u (S.indicator w) := by
  unfold candidateSpectralCovariance
  rw [candidateWeightedGram_restrict _ _ _ hS, candidateWeightedGram_restrict _ _ _ hS]


theorem candidateSpectralCovariance_const_mul {ι : Type*}
    (μ : Measure ℝ) (u : ι → ℝ) (w : ℝ → ℝ) (c : ℝ) :
    candidateSpectralCovariance μ u (fun τ => c * w τ) =
      c • candidateSpectralCovariance μ u w := by
  simp only [candidateSpectralCovariance, candidateWeightedGram_const_mul, smul_add]

private theorem candidate_integrable_inner_memLp {f g : ℝ → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) : Integrable fun x => ⟪f x, g x⟫ := by
  apply (L2.integrable_inner hf.toLp hg.toLp).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem candidate_inner_phases_re (α β : ℝ) (z : ℂ) :
    (⟪Real.fourierChar α • z, Real.fourierChar β • z⟫ : ℂ).re =
      ‖z‖ ^ 2 * (Real.cos (2 * Real.pi * α) * Real.cos (2 * Real.pi * β) +
        Real.sin (2 * Real.pi * α) * Real.sin (2 * Real.pi * β)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Circle.smul_def, Real.fourierChar_apply, Complex.mul_re,
    Complex.mul_im, Complex.exp_re, Complex.exp_im]
  ring



theorem candidate_real_translate_covariance_fourier {f : ℝ → ℝ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (u v : ℝ) :
    (∫ x, f (u - x) * f (v - x)) =
      ∫ ξ, ‖𝓕 (fun t => (f t : ℂ)) ξ‖ ^ 2 *
        (Real.cos (2 * Real.pi * (u * ξ)) * Real.cos (2 * Real.pi * (v * ξ)) +
         Real.sin (2 * Real.pi * (u * ξ)) * Real.sin (2 * Real.pi * (v * ξ))) := by
  let F : ℝ → ℂ := fun t => (f t : ℂ)
  have hu₂ :=
    (hf₂.ofReal (K := ℂ)).comp_measurePreserving (measurePreserving_add_right volume u)
  have hv₂ :=
    (hf₂.ofReal (K := ℂ)).comp_measurePreserving (measurePreserving_add_right volume v)
  simp only [Function.comp_def] at hu₂ hv₂
  have hu₁ := (hf.ofReal (𝕜 := ℂ)).comp_add_right u
  have hv₁ := (hf.ofReal (𝕜 := ℂ)).comp_add_right v
  change Integrable (fun x => F (x + u)) at hu₁
  change Integrable (fun x => F (x + v)) at hv₁
  have hP := candidate_literal_fourier_inner_integral_eq hu₁ hv₁ hu₂ hv₂
  have hi := candidate_integrable_inner_memLp
    (candidate_literal_fourier_memLp_two hu₁ hu₂)
    (candidate_literal_fourier_memLp_two hv₁ hv₂)
  have hshift (a ξ : ℝ) : 𝓕 (fun x => F (x + a)) ξ =
      Real.fourierChar (a * ξ) • 𝓕 F ξ := by
    have h := congrFun
      (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume F a) ξ
    simpa only [Real.fourier_real_eq, Fourier.fourierIntegral_def,
      Function.comp_apply] using h
  have hre : (∫ ξ, ‖𝓕 F ξ‖ ^ 2 *
      (Real.cos (2 * Real.pi * (u * ξ)) * Real.cos (2 * Real.pi * (v * ξ)) +
       Real.sin (2 * Real.pi * (u * ξ)) * Real.sin (2 * Real.pi * (v * ξ)))) =
      ∫ x, f (x + u) * f (x + v) := by
    have hr := congrArg Complex.re hP
    have hir : (∫ ξ, (⟪𝓕 (fun x => F (x + u)) ξ,
        𝓕 (fun x => F (x + v)) ξ⟫ : ℂ).re) =
        (∫ ξ, ⟪𝓕 (fun x => F (x + u)) ξ, 𝓕 (fun x => F (x + v)) ξ⟫).re :=
      integral_re hi
    rw [← hir] at hr
    simp_rw [hshift, candidate_inner_phases_re] at hr
    have hc : (∫ x, ⟪F (x + u), F (x + v)⟫) =
        ((∫ x, f (x + u) * f (x + v) : ℝ) : ℂ) := by
      simp only [F, RCLike.inner_apply', Complex.conj_ofReal,
        ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hc, Complex.ofReal_re] at hr
    exact hr
  rw [hre]
  convert (integral_neg_eq_self (fun x => f (x + u) * f (x + v)) volume) using 1
  congr 1
  funext x
  simp only [sub_eq_add_neg, add_comm]



theorem candidateLogSpectralDensity_integrable {a : ℝ → ℝ} {σ L : ℝ}
    (ha : Integrable (fun t => Real.exp (-σ * t) * a t))
    (ha₂ : MemLp (fun t => Real.exp (-σ * t) * a t) 2) :
    Integrable (candidateLogSpectralDensity a σ L) := by
  have hF := (candidate_literal_fourier_memLp_two ha.ofReal ha₂.ofReal).integrable_norm_pow
    (by decide : 2 ≠ 0)
  have hdiv := (hF.comp_div (by positivity : 2 * Real.pi ≠ 0)).div_const
    (2 * Real.pi * L)
  simp only [Real.fourier_real_eq, Fourier.fourierIntegral_def] at hdiv
  exact hdiv


theorem candidateSpectralCovariance_apply {ι : Type*}
    (μ : Measure ℝ) (u : ι → ℝ) {w : ℝ → ℝ} (hw : Integrable w μ) (i j : ι) :
    candidateSpectralCovariance μ u w i j =
      ∫ τ, w τ * (Real.cos (u i * τ) * Real.cos (u j * τ) +
        Real.sin (u i * τ) * Real.sin (u j * τ)) ∂μ := by
  simp only [candidateSpectralCovariance, candidateWeightedGram, Matrix.add_apply]
  rw [← integral_add (candidate_integrable_cos_product hw (u i) (u j))
    (candidate_integrable_sin_product hw (u i) (u j))]
  apply integral_congr_ae
  filter_upwards [] with τ
  ring

private theorem candidate_angular_integral_normalization (g : ℝ → ℝ) (L : ℝ) :
    (∫ τ, g (τ / (2 * Real.pi)) / (2 * Real.pi * L)) =
      (1 / L) * ∫ ξ, g ξ := by
  rw [integral_div, Measure.integral_comp_div,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [smul_eq_mul]
  by_cases hL : L = 0
  · simp [hL]
  · field_simp



theorem candidateStationaryCovariance_eq_spectral {ι : Type*}
    (a : ℝ → ℝ) (u : ι → ℝ) (σ L : ℝ)
    (ha : Integrable (fun t => Real.exp (-σ * t) * a t))
    (ha₂ : MemLp (fun t => Real.exp (-σ * t) * a t) 2) :
    candidateStationaryCovariance a u σ L =
      candidateSpectralCovariance volume u (candidateLogSpectralDensity a σ L) := by
  ext i j
  rw [candidateSpectralCovariance_apply volume u
    (candidateLogSpectralDensity_integrable ha ha₂)]
  let f : ℝ → ℝ := fun t => Real.exp (-σ * t) * a t
  let g : ℝ → ℝ := fun ξ => ‖𝓕 (fun t => (f t : ℂ)) ξ‖ ^ 2 *
    (Real.cos (2 * Real.pi * (u i * ξ)) * Real.cos (2 * Real.pi * (u j * ξ)) +
     Real.sin (2 * Real.pi * (u i * ξ)) * Real.sin (2 * Real.pi * (u j * ξ)))
  have ht : candidateStationaryCovariance a u σ L i j =
      (1 / L) * ∫ x, f (u i - x) * f (u j - x) := by
    simp only [candidateStationaryCovariance, candidateWeightedGram]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [f]
    ring
  rw [ht, candidate_real_translate_covariance_fourier ha ha₂]
  change (1 / L) * ∫ ξ, g ξ = _
  rw [← candidate_angular_integral_normalization g L]
  apply integral_congr_ae
  filter_upwards [] with τ
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have hi : 2 * Real.pi * (u i * (τ / (2 * Real.pi))) = u i * τ := by field_simp
  have hj : 2 * Real.pi * (u j * (τ / (2 * Real.pi))) = u j * τ := by field_simp
  simp only [g, hi, hj, candidateLogSpectralDensity, Real.fourier_real_eq,
    Fourier.fourierIntegral_def, f]
  ring





theorem exists_candidate_complete_stationaryCovariance_window_domination :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ →
      ∀ᶠ T : ℝ in Filter.atTop, ∀ (s : Finset ℕ) (η : s → Bool),
        ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ (m : ℕ) (u : Fin m → ℝ),
          (candidateStationaryCovariance (harperCandidateLogProcess ω) u
              (κ * Real.log (Real.log T) / T) T -
            (1 / ((κ * Real.log (Real.log T)) *
              (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2)) •
              candidateSpectralCovariance
                (volume.restrict {τ : ℝ | |τ| ≤ Real.log T ^ 2}) u
                (candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω)
                  (κ * Real.log (Real.log T) / T)
                  (T / (κ * Real.log (Real.log T))))).PosSemidef := by
  obtain ⟨C, hC, hdom⟩ := exists_candidate_complete_spectralDensity_window_domination
  refine ⟨C, hC, fun κ hκ => ?_⟩
  filter_upwards [hdom κ hκ, Filter.eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hTdom hT hlog
  have hW : 0 < κ * Real.log (Real.log T) := mul_pos hκ (Real.log_pos hlog)
  have hσ : 0 < κ * Real.log (Real.log T) / T := div_pos hW hT
  intro s η
  filter_upwards [hTdom s η, candidateCylinderLaw_ae_damped_L1_L2 s η hσ]
    with ω hω hLp
  intro m u
  let σ := κ * Real.log (Real.log T) / T
  let V := T / (κ * Real.log (Real.log T))
  let c := 1 / ((κ * Real.log (Real.log T)) *
    (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2)
  let S : Set ℝ := {τ | |τ| ≤ Real.log T ^ 2}
  let wa := candidateLogSpectralDensity (harperCandidateLogProcess ω) σ T
  let wm := candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ V
  have hS : MeasurableSet S := measurableSet_le measurable_id.abs measurable_const
  have hai : Integrable wa := candidateLogSpectralDensity_integrable hLp.1.1 hLp.1.2
  have hmi : Integrable wm := candidateLogSpectralDensity_integrable hLp.2.1 hLp.2.2
  have hwi : Integrable (S.indicator fun τ => c * wm τ) :=
    (integrable_indicator_iff hS).mpr (hmi.const_mul c).integrableOn
  have hw : ∀ᵐ τ ∂volume, (S.indicator fun τ => c * wm τ) τ ≤ wa τ := by
    filter_upwards [] with τ
    by_cases hτ : τ ∈ S
    · rw [indicator_of_mem hτ]
      exact hω τ hτ
    · rw [indicator_of_notMem hτ]
      unfold wa candidateLogSpectralDensity
      positivity
  have hpsd := candidateSpectralCovariance_sub_posSemidef volume u hwi hai hw
  rw [← candidateSpectralCovariance_restrict volume u _ hS,
    candidateSpectralCovariance_const_mul] at hpsd
  rw [candidateStationaryCovariance_eq_spectral _ u _ _ hLp.1.1 hLp.1.2]
  exact hpsd

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateFiniteSpectralEnergy.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateFiniteSpectralEnergy (y : ℕ) (σ : ℝ) (ω : Problem520.Omega) : ℝ :=
  σ * ∫ t : ℝ, candidateCompleteZetaWeight σ t *
    harperRankinEulerDensity y (2 * σ) ω t


theorem candidate_integrable_euler_functional (y : ℕ) (a : ℝ)
    (F : (ℝ → ℝ) → ℝ) :
    Integrable (fun ω => F (harperRankinEulerDensity y a ω)) Problem520.μ := by
  have hmp : MeasurePreserving (Problem520.harperPrimeRestriction y) Problem520.μ
      (Problem520.harperFairCubeLaw y) :=
    ⟨Problem520.measurable_harperPrimeRestriction y, Problem520.map_harperPrimeRestriction_mu y⟩
  have h := hmp.integrable_comp_of_integrable
    (g := fun η : Problem520.HarperPrimeCube y =>
      F (fun t => harperRankinCubeDensity y a t η)) Integrable.of_finite
  simpa only [Function.comp_def, harperRankinCubeDensity_harperPrimeRestriction] using h

theorem candidate_integral_euler_functional (y : ℕ) (a : ℝ)
    (F : (ℝ → ℝ) → ℝ) :
    (∫ ω, F (harperRankinEulerDensity y a ω) ∂Problem520.μ) =
      ∫ η, F (fun t => harperRankinCubeDensity y a t η)
        ∂Problem520.harperFairCubeLaw y := by
  have hh := Problem520.integral_comp_harperPrimeRestriction_mu y
    (fun η => F (fun t => harperRankinCubeDensity y a t η))
  simp only [harperRankinCubeDensity_harperPrimeRestriction] at hh
  exact hh


theorem candidate_integral_shifted_euler_density (y : ℕ) (a t : ℝ) :
    (∫ ω, harperRankinEulerDensity y a ω t ∂Problem520.μ) =
      harperRankinPrimeEnergyNormalizer y a := by
  have h := integral_harperRankinTiltedCubeLaw_eq_omega y a t (fun _ => 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one,
    normalizedHarperRankinEulerDensity, integral_div] at h
  exact (div_eq_one_iff_eq (harperRankinPrimeEnergyNormalizer_pos y a).ne').mp h.symm



theorem candidate_integrable_weight_mul_euler (y : ℕ) (a : ℝ)
    (ω : Problem520.Omega) {w : ℝ → ℝ} (hw : Integrable w) :
    Integrable (fun t => w t * harperRankinEulerDensity y a ω t) := by
  apply (hw.norm.mul_const (harperRankinEulerDensityUniformBound y a)).mono'
    (hw.aestronglyMeasurable.mul
      (candidate_continuous_shifted_euler_density y a ω).aestronglyMeasurable)
  exact ae_of_all _ fun t => by
    change ‖w t * harperRankinEulerDensity y a ω t‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (harperRankinEulerDensity y a ω t),
      abs_of_nonneg (harperRankinEulerDensity_nonneg y a ω t)]
    exact mul_le_mul_of_nonneg_left (harperRankinEulerDensity_le_uniformBound y a ω t)
      (norm_nonneg _)


theorem candidate_integral_weight_mul_euler (y : ℕ) (a : ℝ)
    {w : ℝ → ℝ} (hw : Integrable w) :
    (∫ ω, (∫ t, w t * harperRankinEulerDensity y a ω t) ∂Problem520.μ) =
      (∫ t, w t) * harperRankinPrimeEnergyNormalizer y a := by
  rw [candidate_integral_euler_functional y a (fun f => ∫ t, w t * f t)]
  let P := Problem520.harperFairCubeLaw y
  have hi (η : Problem520.HarperPrimeCube y) :
      Integrable (fun t => w t * harperRankinCubeDensity y a t η) := by
    let ω : Problem520.Omega := fun n =>
      if h : n ∈ (y + 1).primesBelow then η ⟨n, h⟩ else false
    have he : Problem520.harperPrimeRestriction y ω = η := by
      funext p
      simp [Problem520.harperPrimeRestriction, ω, p.2]
    simpa only [← he, harperRankinCubeDensity_harperPrimeRestriction] using
      candidate_integrable_weight_mul_euler y a ω hw
  have hswap : (∫ η, (∫ t, w t * harperRankinCubeDensity y a t η) ∂P) =
      ∫ t, ∫ η, w t * harperRankinCubeDensity y a t η ∂P := by
    simp_rw [integral_fintype (Integrable.of_finite : Integrable _ P), smul_eq_mul]
    rw [integral_finsetSum _ (fun η _ => (hi η).const_mul _)]
    simp_rw [integral_const_mul]
  rw [hswap]
  simp_rw [integral_const_mul]
  have he (t : ℝ) : (∫ η, harperRankinCubeDensity y a t η ∂P) =
      harperRankinPrimeEnergyNormalizer y a := by
    rw [← candidate_integral_euler_functional y a (fun f => f t)]
    exact candidate_integral_shifted_euler_density y a t
  simp_rw [he]
  exact integral_mul_const _ _



theorem candidate_integrable_complete_zeta_weight {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) :
    Integrable (candidateCompleteZetaWeight σ) := by
  obtain ⟨C, hC, hb⟩ := candidate_complete_zeta_weight_high_integral_bounded
    (by norm_num : (0 : ℝ) < 1)
  have hi : IntegrableOn (candidateCompleteZetaWeight σ) (Icc (-1 : ℝ) 1) :=
    (continuous_candidateCompleteZetaWeight hσ.1).integrableOn_Icc
  have hu := hi.union (hb σ hσ).1
  have he : Icc (-1 : ℝ) 1 ∪ {t : ℝ | 1 ≤ |t|} = univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_cases ht : 1 ≤ |t|
    · exact Or.inr ht
    · exact Or.inl (abs_le.mp (le_of_lt (lt_of_not_ge ht)))
  rwa [he, integrableOn_univ] at hu

theorem candidateFiniteSpectralEnergy_nonneg (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (ω : Problem520.Omega) :
    0 ≤ candidateFiniteSpectralEnergy y σ ω :=
  mul_nonneg hσ (integral_nonneg fun t =>
    mul_nonneg (candidateCompleteZetaWeight_nonneg σ t)
      (harperRankinEulerDensity_nonneg y (2 * σ) ω t))


theorem candidate_integrable_finiteSpectralEnergy_rpow (y : ℕ) (σ q : ℝ) :
    Integrable (fun ω => candidateFiniteSpectralEnergy y σ ω ^ q) Problem520.μ :=
  candidate_integrable_euler_functional y (2 * σ)
    (fun f => (σ * ∫ t, candidateCompleteZetaWeight σ t * f t) ^ q)

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeWhiteComparisonCrossing.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable def candidateComparisonPrimeCrossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sf : Bool) (t : ι → ℝ) (T h : ℝ) (n : ℕ) (J : Omega → Finset ι) (K : ℝ)
    (ω : Omega) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (candidateWeightedGram Measure.count (fun i ↦ candidateComparisonPrime sf ω (t i) T h n)
      (fun _ ↦ 1))).real {x | ∃ i ∈ J ω, K < |x i|}

noncomputable def candidateComparisonWhiteCrossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sf : Bool) (t : ι → ℝ) (T : ℝ) (J : Omega → Finset ι) (K : ℝ) (ω : Omega) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (candidateWeightedGram volume (fun i ↦ candidateComparisonWhite sf ω (t i) T)
      (fun _ ↦ 1))).real {x | ∃ i ∈ J ω, K < |x i|}

noncomputable def candidateComparisonTotalError {ι : Type*} [Fintype ι]
    (sf : Bool) (t : ι → ℝ) (T h : ℝ) (n : ℕ) (ω : Omega) : ℝ :=
  ∑ i, (candidateComparisonPrimeEnergy sf ω (t i) T h n +
    candidateComparisonMassError sf ω (t i) T h n +
    candidateComparisonWhiteError sf ω (t i) T h n)




theorem candidate_prime_white_selected_crossing_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (sf : Bool)
    (s : Finset ℕ) (η : s → Bool) (t : ι → ℝ) {T h : ℝ} {n : ℕ}
    (hT : 0 < T) (hh : 0 ≤ h) (hcover : ∀ i, t i ≤ T + (n : ℝ) * h)
    (J : Omega → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, candidateComparisonWhiteCrossing sf t T J (K + 3 * ε) ω
      ∂candidateCylinderLaw s η) ≤
    (∫ ω, candidateComparisonPrimeCrossing sf t T h n J K ω
      ∂candidateCylinderLaw s η) +
    (∫ ω, candidateComparisonTotalError sf t T h n ω ∂mu) /
      (mu.real (candidateCylinder s η) * ε ^ 2) := by
  let Q := candidateCylinderLaw s η
  let P := fun ω ↦ ∑ i, candidateComparisonPrimeEnergy sf ω (t i) T h n
  let M := fun ω ↦ ∑ i, candidateComparisonMassError sf ω (t i) T h n
  let W := fun ω ↦ ∑ i, candidateComparisonWhiteError sf ω (t i) T h n
  have hP : Integrable P mu := integrable_finsetSum _ fun i _ ↦
    candidate_integrable_comparisonPrimeEnergy sf (t i) T h n
  have hM : Integrable M mu := integrable_finsetSum _ fun i _ ↦
    candidate_integrable_comparisonMassError sf (t i) T h n
  have hW : Integrable W mu := integrable_finsetSum _ fun i _ ↦
    candidate_integrable_comparisonWhiteError sf hT hh (hcover i)
  have hcP := candidateCylinderLaw_integral_nonneg_le s η hP
    (fun ω ↦ Finset.sum_nonneg fun i _ ↦ candidate_comparisonPrimeEnergy_nonneg sf ω (t i) T h n)
  have hcM := candidateCylinderLaw_integral_nonneg_le s η hM
    (fun ω ↦ Finset.sum_nonneg fun i _ ↦ candidate_comparisonMassError_nonneg sf ω (t i) T h n)
  have hcW := candidateCylinderLaw_integral_nonneg_le s η hW
    (fun ω ↦ Finset.sum_nonneg fun i _ ↦ candidate_comparisonWhiteError_nonneg sf ω (t i) T h n)
  have h1 := candidate_integral_gaussian_gram_selected_crossing_le Q Measure.count
    (fun i ω ↦ candidateComparisonPrime sf ω (t i) T h n)
    (fun i ω ↦ candidateComparisonPrimeStep sf ω (t i) T h n)
    (fun i ↦ measurable_candidateComparisonPrime sf (t i) T h n)
    (fun i ↦ measurable_candidateComparisonPrimeStep sf (t i) T h n)
    (fun _ _ ↦ candidate_memLp_finite_count _) (fun _ _ ↦ candidate_memLp_finite_count _)
    J hJ (by simpa only [candidate_comparison_prime_error_eq] using hcP.1) K hε
  have h2 := candidate_integral_gaussian_gram_selected_crossing_le Q Measure.count
    (fun i ω ↦ candidateComparisonMassBin sf ω (t i) T h n)
    (fun i ω ↦ candidateComparisonWhiteBin sf ω (t i) T h n)
    (fun i ↦ measurable_candidateComparisonMassBin sf (t i) T h n)
    (fun i ↦ measurable_candidateComparisonWhiteBin sf (t i) T h n)
    (fun _ _ ↦ candidate_memLp_finite_count _) (fun _ _ ↦ candidate_memLp_finite_count _)
    J hJ (by simpa only [candidate_comparison_mass_error_eq] using hcM.1) (K + ε) hε
  have h3 := candidate_integral_gaussian_gram_selected_crossing_le Q volume
    (fun i ω ↦ candidateComparisonWhiteStep sf ω (t i) T h n)
    (fun i ω ↦ candidateComparisonWhite sf ω (t i) T)
    (fun i ↦ measurable_candidateComparisonWhiteStep sf (t i) T h n)
    (fun i ↦ measurable_candidateComparisonWhite sf (t i) T)
    (fun ω i ↦ candidate_memLp_comparisonWhiteStep sf ω (t i) T hh n)
    (fun ω i ↦ candidate_memLp_comparisonWhite sf ω (t i) hT)
    J hJ hcW.1 (K + ε + ε) hε
  simp_rw [candidate_comparison_primeStep_gram_eq, candidate_comparison_prime_error_eq] at h1
  simp_rw [candidate_comparison_whiteBin_gram_eq sf _ t T hh n,
    candidate_comparison_mass_error_eq] at h2
  have hsum : (∫ ω, candidateComparisonTotalError sf t T h n ω ∂mu) =
      (∫ ω, P ω ∂mu) + (∫ ω, M ω ∂mu) + (∫ ω, W ω ∂mu) := by
    simp only [candidateComparisonTotalError, Finset.sum_add_distrib]
    change (∫ ω, (P + M) ω + W ω ∂mu) = _
    rw [integral_add (hP.add hM) hW]
    simp only [Pi.add_apply]
    rw [integral_add hP hM]
  have herr : (∫ ω, P ω ∂Q) / ε ^ 2 + (∫ ω, M ω ∂Q) / ε ^ 2 +
      (∫ ω, W ω ∂Q) / ε ^ 2 ≤
        (∫ ω, candidateComparisonTotalError sf t T h n ω ∂mu) /
          (mu.real (candidateCylinder s η) * ε ^ 2) := by
    rw [hsum]
    have hp := div_le_div_of_nonneg_right hcP.2 (sq_nonneg ε)
    have hm := div_le_div_of_nonneg_right hcM.2 (sq_nonneg ε)
    have hw := div_le_div_of_nonneg_right hcW.2 (sq_nonneg ε)
    simpa only [div_div, ← add_div] using add_le_add (add_le_add hp hm) hw
  have hlevel : K + ε + ε + ε = K + 3 * ε := by ring
  rw [hlevel] at h3
  change (∫ ω, candidateComparisonWhiteCrossing sf t T J (K + 3 * ε) ω ∂Q) ≤ _ at h3
  change _ ≤ (∫ ω, candidateComparisonPrimeCrossing sf t T h n J K ω ∂Q) +
    (∫ ω, P ω ∂Q) / ε ^ 2 at h1
  change _ ≤ _ + (∫ ω, M ω ∂Q) / ε ^ 2 at h2
  change _ ≤ _ + (∫ ω, W ω ∂Q) / ε ^ 2 at h3
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightTilt.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section









theorem neg_one_le_harperRankinTwoHeightTiltBias
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    (-1 : ℝ) ≤ harperRankinTwoHeightTiltBias p a t s := by
  have hsum := harperRankinTwoHeightCoinWeight_false_add_true hp ha t s
  have hfalse := harperRankinTwoHeightCoinWeight_nonneg hp ha t s false
  have htrue := harperRankinTwoHeightCoinWeight_nonneg hp ha t s true
  unfold harperRankinTwoHeightTiltBias
  linarith

theorem harperRankinTwoHeightTiltBias_le_one
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    harperRankinTwoHeightTiltBias p a t s ≤ (1 : ℝ) := by
  have hsum := harperRankinTwoHeightCoinWeight_false_add_true hp ha t s
  have hfalse := harperRankinTwoHeightCoinWeight_nonneg hp ha t s false
  have htrue := harperRankinTwoHeightCoinWeight_nonneg hp ha t s true
  unfold harperRankinTwoHeightTiltBias
  linarith

theorem abs_cubeSign_sub_harperRankinTwoHeightTiltBias_le_two
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a)
    (t s : ℝ) (b : Bool) :
    |Problem520.cubeSign b - harperRankinTwoHeightTiltBias p a t s| ≤ 2 := by
  have hlower := neg_one_le_harperRankinTwoHeightTiltBias hp ha t s
  have hupper := harperRankinTwoHeightTiltBias_le_one hp ha t s
  cases b <;> simp only [Problem520.cubeSign, Bool.false_eq_true,
    if_false, if_true] <;> rw [abs_le] <;> constructor <;> linarith



noncomputable def harperRankinTwoHeightPrimeFluctuation
    (p : ℕ) (a t s u : ℝ) (b : Bool) : ℝ :=
  (Problem520.cubeSign b - harperRankinTwoHeightTiltBias p a t s) *
    (harperRankinEulerRadius p a *
      Real.cos (u * Real.log (p : ℝ)))

theorem abs_harperRankinTwoHeightPrimeFluctuation_le
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a)
    (t s u : ℝ) (b : Bool) :
    |harperRankinTwoHeightPrimeFluctuation p a t s u b| ≤
      2 * (Real.sqrt (p : ℝ))⁻¹ := by
  have hr := harperRankinEulerRadius_le_inv_sqrt hp.one_le ha
  have hr0 := harperRankinEulerRadius_nonneg p a
  unfold harperRankinTwoHeightPrimeFluctuation
  rw [abs_mul, abs_mul, abs_of_nonneg hr0]
  calc
    |Problem520.cubeSign b - harperRankinTwoHeightTiltBias p a t s| *
          (harperRankinEulerRadius p a *
            |Real.cos (u * Real.log (p : ℝ))|) ≤
        2 * ((Real.sqrt (p : ℝ))⁻¹ * 1) := by
      gcongr
      · exact abs_cubeSign_sub_harperRankinTwoHeightTiltBias_le_two
          hp ha t s b
      · exact Real.abs_cos_le_one _
    _ = 2 * (Real.sqrt (p : ℝ))⁻¹ := by ring

theorem integral_harperRankinTwoHeightPrimeFluctuation
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s u : ℝ) :
    (∫ b, harperRankinTwoHeightPrimeFluctuation p a t s u b
        ∂harperRankinTwoHeightCoin p hp a ha t s) = 0 := by
  let c : ℝ := harperRankinEulerRadius p a *
    Real.cos (u * Real.log (p : ℝ))
  unfold harperRankinTwoHeightPrimeFluctuation
  change (∫ b, (Problem520.cubeSign b -
      harperRankinTwoHeightTiltBias p a t s) * c
      ∂harperRankinTwoHeightCoin p hp a ha t s) = 0
  rw [integral_mul_const, integral_sub Integrable.of_finite
    Integrable.of_finite, integral_cubeSign_harperRankinTwoHeightCoin,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, zero_mul]


noncomputable def harperRankinTwoHeightProjectedPrimeIncrement
    (p : ℕ) (a t s v w : ℝ) (b : Bool) : ℝ :=
  v * harperRankinTwoHeightPrimeFluctuation p a t s t b +
    w * harperRankinTwoHeightPrimeFluctuation p a t s s b

theorem integral_harperRankinTwoHeightProjectedPrimeIncrement
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s v w : ℝ) :
    (∫ b, harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b
        ∂harperRankinTwoHeightCoin p hp a ha t s) = 0 := by
  unfold harperRankinTwoHeightProjectedPrimeIncrement
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul,
    integral_harperRankinTwoHeightPrimeFluctuation,
    integral_harperRankinTwoHeightPrimeFluctuation,
    mul_zero, mul_zero, add_zero]

theorem abs_harperRankinTwoHeightProjectedPrimeIncrement_le
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a)
    (t s v w : ℝ) (b : Bool) :
    |harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b| ≤
      2 * (|v| + |w|) * (Real.sqrt (p : ℝ))⁻¹ := by
  unfold harperRankinTwoHeightProjectedPrimeIncrement
  calc
    |v * harperRankinTwoHeightPrimeFluctuation p a t s t b +
        w * harperRankinTwoHeightPrimeFluctuation p a t s s b| ≤
      |v * harperRankinTwoHeightPrimeFluctuation p a t s t b| +
        |w * harperRankinTwoHeightPrimeFluctuation p a t s s b| :=
      abs_add_le _ _
    _ = |v| * |harperRankinTwoHeightPrimeFluctuation p a t s t b| +
        |w| * |harperRankinTwoHeightPrimeFluctuation p a t s s b| := by
      rw [abs_mul, abs_mul]
    _ ≤ |v| * (2 * (Real.sqrt (p : ℝ))⁻¹) +
        |w| * (2 * (Real.sqrt (p : ℝ))⁻¹) := by
      gcongr
      · exact abs_harperRankinTwoHeightPrimeFluctuation_le hp ha t s t b
      · exact abs_harperRankinTwoHeightPrimeFluctuation_le hp ha t s s b
    _ = 2 * (|v| + |w|) * (Real.sqrt (p : ℝ))⁻¹ := by ring


noncomputable def harperRankinTwoHeightProjectedPrimeVariance
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s v w : ℝ) : ℝ :=
  ∫ b, harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b ^ 2
    ∂harperRankinTwoHeightCoin p hp a ha t s

theorem harperRankinTwoHeightProjectedPrimeVariance_nonneg
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s v w : ℝ) :
    0 ≤ harperRankinTwoHeightProjectedPrimeVariance p hp a ha t s v w := by
  unfold harperRankinTwoHeightProjectedPrimeVariance
  exact integral_nonneg fun b ↦ sq_nonneg _

theorem harperRankinTwoHeightProjectedPrimeVariance_le_envelope
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a)
    (t s v w : ℝ) :
    harperRankinTwoHeightProjectedPrimeVariance p hp a ha t s v w ≤
      (2 * (|v| + |w|) * (Real.sqrt (p : ℝ))⁻¹) ^ 2 := by
  let B : ℝ := 2 * (|v| + |w|) * (Real.sqrt (p : ℝ))⁻¹
  unfold harperRankinTwoHeightProjectedPrimeVariance
  calc
    (∫ b, harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b ^ 2
        ∂harperRankinTwoHeightCoin p hp a ha t s) ≤
      ∫ _b : Bool, B ^ 2
        ∂harperRankinTwoHeightCoin p hp a ha t s := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro b
      have habs := abs_harperRankinTwoHeightProjectedPrimeIncrement_le
        hp ha t s v w b
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (by
        simpa only [B] using habs) 2
      simpa only [sq_abs] using hsq
    _ = B ^ 2 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]



noncomputable def harperRankinTwoHeightProjectedCharacteristicExponent
    (p : ℕ) (a t s v w : ℝ) (b : Bool) : ℂ :=
  ((harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b : ℝ) : ℂ) *
    Complex.I


noncomputable def harperRankinTwoHeightProjectedPrimeCharacteristic
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s v w : ℝ) : ℂ :=
  ∫ b, Complex.exp
      (harperRankinTwoHeightProjectedCharacteristicExponent p a t s v w b)
    ∂harperRankinTwoHeightCoin p hp a ha t s

theorem norm_harperRankinTwoHeightProjectedPrimeCharacteristic_le_one
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s v w : ℝ) :
    ‖harperRankinTwoHeightProjectedPrimeCharacteristic
        p hp a ha t s v w‖ ≤ 1 := by
  unfold harperRankinTwoHeightProjectedPrimeCharacteristic
  calc
    ‖∫ b, Complex.exp
          (harperRankinTwoHeightProjectedCharacteristicExponent
            p a t s v w b)
        ∂harperRankinTwoHeightCoin p hp a ha t s‖ ≤
        ∫ b, ‖Complex.exp
          (harperRankinTwoHeightProjectedCharacteristicExponent
            p a t s v w b)‖
          ∂harperRankinTwoHeightCoin p hp a ha t s :=
      norm_integral_le_integral_norm _
    _ = ∫ _b : Bool, (1 : ℝ)
        ∂harperRankinTwoHeightCoin p hp a ha t s := by
      apply integral_congr_ae
      exact ae_of_all _ fun b ↦ by
        exact Complex.norm_exp_ofReal_mul_I _
    _ = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]



theorem norm_harperRankinTwoHeightProjectedPrimeCharacteristic_sub_quadratic_le
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a)
    (t s v w : ℝ)
    (hsmall :
      2 * (|v| + |w|) * (Real.sqrt (p : ℝ))⁻¹ ≤ 1) :
    ‖harperRankinTwoHeightProjectedPrimeCharacteristic
          p hp a ha t s v w -
        (1 - ((harperRankinTwoHeightProjectedPrimeVariance
          p hp a ha t s v w / 2 : ℝ) : ℂ))‖ ≤
      (2 * (|v| + |w|) * (Real.sqrt (p : ℝ))⁻¹) ^ 3 := by
  let X : Bool → ℝ :=
    harperRankinTwoHeightProjectedPrimeIncrement p a t s v w
  let Z : Bool → ℂ := fun b ↦ ((X b : ℝ) : ℂ) * Complex.I
  let Q : Bool → ℂ := fun b ↦ 1 + Z b + Z b ^ 2 / 2
  let B : ℝ := 2 * (|v| + |w|) * (Real.sqrt (p : ℝ))⁻¹
  have hZ (b : Bool) : ‖Z b‖ ≤ 1 := by
    have hX := abs_harperRankinTwoHeightProjectedPrimeIncrement_le
      hp ha t s v w b
    have hnorm : ‖Z b‖ = |X b| := by
      dsimp only [Z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
    rw [hnorm]
    exact hX.trans hsmall
  have hTaylor (b : Bool) :
      ‖Complex.exp (Z b) - Q b‖ ≤ B ^ 3 := by
    have hExp := Complex.exp_bound (hZ b) (n := 3) (by decide)
    have hpoly :
        (∑ m ∈ Finset.range 3, Z b ^ m / (m.factorial : ℂ)) =
          Q b := by
      dsimp only [Q]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hpoly] at hExp
    have hnorm : ‖Z b‖ = |X b| := by
      dsimp only [Z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
    calc
      ‖Complex.exp (Z b) - Q b‖ ≤
          ‖Z b‖ ^ 3 *
            ((Nat.succ 3 : ℝ) *
              ((Nat.factorial 3) * (3 : ℕ) : ℝ)⁻¹) := hExp
      _ ≤ ‖Z b‖ ^ 3 := by
        have hzpow : 0 ≤ ‖Z b‖ ^ 3 := by positivity
        norm_num [Nat.factorial]
        linarith
      _ = |X b| ^ 3 := by rw [hnorm]
      _ ≤ B ^ 3 := by
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          simpa only [X, B] using
            abs_harperRankinTwoHeightProjectedPrimeIncrement_le
              hp ha t s v w b) 3
  have hmeanZ :
      (∫ b, Z b ∂harperRankinTwoHeightCoin p hp a ha t s) = 0 := by
    dsimp only [Z]
    calc
      (∫ b, (((X b : ℝ) : ℂ) * Complex.I)
          ∂harperRankinTwoHeightCoin p hp a ha t s) =
          (∫ b, ((X b : ℝ) : ℂ)
            ∂harperRankinTwoHeightCoin p hp a ha t s) * Complex.I :=
        integral_mul_const Complex.I _
      _ = (((∫ b, X b
          ∂harperRankinTwoHeightCoin p hp a ha t s) : ℝ) : ℂ) *
            Complex.I := by
        have hcast :
            (∫ b, ((X b : ℝ) : ℂ)
                ∂harperRankinTwoHeightCoin p hp a ha t s) =
              (((∫ b, X b
                ∂harperRankinTwoHeightCoin p hp a ha t s) : ℝ) : ℂ) :=
          integral_ofReal
        rw [hcast]
      _ = 0 := by
        rw [show (∫ b, X b
            ∂harperRankinTwoHeightCoin p hp a ha t s) = 0 by
          simpa only [X] using
            integral_harperRankinTwoHeightProjectedPrimeIncrement
              p hp a ha t s v w]
        simp
  have hsecondZ :
      (∫ b, Z b ^ 2
          ∂harperRankinTwoHeightCoin p hp a ha t s) =
        -((harperRankinTwoHeightProjectedPrimeVariance
          p hp a ha t s v w : ℝ) : ℂ) := by
    have hpoint (b : Bool) : Z b ^ 2 =
        -(((X b) ^ 2 : ℝ) : ℂ) := by
      dsimp only [Z]
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    simp_rw [hpoint]
    rw [integral_neg]
    have hcast :
        (∫ b, (((X b) ^ 2 : ℝ) : ℂ)
            ∂harperRankinTwoHeightCoin p hp a ha t s) =
          (((∫ b, X b ^ 2
            ∂harperRankinTwoHeightCoin p hp a ha t s) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcast]
    rfl
  have hquad :
      (∫ b, Q b ∂harperRankinTwoHeightCoin p hp a ha t s) =
        1 - ((harperRankinTwoHeightProjectedPrimeVariance
          p hp a ha t s v w / 2 : ℝ) : ℂ) := by
    have hone : (∫ _b : Bool, (1 : ℂ)
        ∂harperRankinTwoHeightCoin p hp a ha t s) = 1 := by
      rw [integral_const, probReal_univ]
      exact one_smul ℝ (1 : ℂ)
    have hdiv :
        (∫ b, Z b ^ 2 / 2
            ∂harperRankinTwoHeightCoin p hp a ha t s) =
          -((harperRankinTwoHeightProjectedPrimeVariance
            p hp a ha t s v w : ℝ) : ℂ) / 2 := by
      calc
        (∫ b, Z b ^ 2 / 2
            ∂harperRankinTwoHeightCoin p hp a ha t s) =
            (∫ b, Z b ^ 2
              ∂harperRankinTwoHeightCoin p hp a ha t s) / 2 :=
          integral_div 2 _
        _ = _ := by rw [hsecondZ]
    dsimp only [Q]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      hone, hmeanZ, hdiv]
    push_cast
    ring
  let R : Bool → ℂ := fun b ↦ Complex.exp (Z b) - Q b
  have hidentity :
      harperRankinTwoHeightProjectedPrimeCharacteristic
          p hp a ha t s v w -
          (1 - ((harperRankinTwoHeightProjectedPrimeVariance
            p hp a ha t s v w / 2 : ℝ) : ℂ)) =
        ∫ b, R b ∂harperRankinTwoHeightCoin p hp a ha t s := by
    rw [← hquad]
    unfold harperRankinTwoHeightProjectedPrimeCharacteristic
    change (∫ b, Complex.exp (Z b)
        ∂harperRankinTwoHeightCoin p hp a ha t s) -
      ∫ b, Q b ∂harperRankinTwoHeightCoin p hp a ha t s = _
    exact (integral_sub Integrable.of_finite Integrable.of_finite).symm
  rw [hidentity]
  calc
    ‖∫ b, R b ∂harperRankinTwoHeightCoin p hp a ha t s‖ ≤
        ∫ b, ‖R b‖ ∂harperRankinTwoHeightCoin p hp a ha t s :=
      norm_integral_le_integral_norm R
    _ ≤ ∫ _b : Bool, B ^ 3
        ∂harperRankinTwoHeightCoin p hp a ha t s := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro b
      simpa only [R] using hTaylor b
    _ = B ^ 3 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]



noncomputable def harperRankinTwoHeightCenteredPrimeDrift
    (p : ℕ) (a t s u : ℝ) : ℝ :=
  (harperRankinTwoHeightTiltBias p a t s -
      harperRankinTiltBias p a t) *
    harperRankinEulerRadius p a *
      Real.cos (u * Real.log (p : ℝ))

theorem integral_harperRankinCenteredLinearPrimeIncrement_twoHeightCoin
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s u : ℝ) :
    (∫ b, harperRankinCenteredLinearPrimeIncrement p a t u b
        ∂harperRankinTwoHeightCoin p hp a ha t s) =
      harperRankinTwoHeightCenteredPrimeDrift p a t s u := by
  rw [integral_harperRankinTwoHeightCoin]
  unfold harperRankinCenteredLinearPrimeIncrement
    harperRankinLinearPrimeIncrement
    harperRankinTwoHeightCenteredPrimeDrift
  have hsum := harperRankinTwoHeightCoinWeight_false_add_true hp ha t s
  unfold harperRankinTwoHeightTiltBias
  simp only [Problem520.cubeSign, Bool.false_eq_true, if_false, if_true]
  calc
    _ = (harperRankinTwoHeightCoinWeight p a t s true -
          harperRankinTwoHeightCoinWeight p a t s false) *
            harperRankinEulerRadius p a *
              Real.cos (u * Real.log (p : ℝ)) -
        (harperRankinTwoHeightCoinWeight p a t s false +
          harperRankinTwoHeightCoinWeight p a t s true) *
            harperRankinTiltBias p a t *
              harperRankinEulerRadius p a *
                Real.cos (u * Real.log (p : ℝ)) := by ring
    _ = _ := by rw [hsum]; ring


noncomputable def harperRankinTwoHeightCenteredBlockDrift
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s u : ℝ) : ℝ :=
  ∑ p ∈ S, harperRankinTwoHeightCenteredPrimeDrift p.1 a t s u

theorem integral_harperRankinCenteredLinearPrimeBlockSum_twoHeightCube
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u : ℝ) :
    (∫ eta, harperRankinCenteredLinearPrimeBlockSum y S a t u eta
        ∂harperRankinTwoHeightCubeLaw y a ha t s) =
      harperRankinTwoHeightCenteredBlockDrift y S a t s u := by
  unfold harperRankinCenteredLinearPrimeBlockSum
    harperRankinTwoHeightCenteredBlockDrift
  rw [integral_finsetSum S fun _ _ ↦ Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro p hpS
  rw [integral_harperRankinTwoHeightCube_eval,
    integral_harperRankinCenteredLinearPrimeIncrement_twoHeightCoin]

theorem harperRankinTwoHeightTiltBias_comm
    (p : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightTiltBias p a t s =
      harperRankinTwoHeightTiltBias p a s t := by
  have hnormalizer :
      harperRankinTwoHeightPrimeNormalizer p a t s =
        harperRankinTwoHeightPrimeNormalizer p a s t := by
    unfold harperRankinTwoHeightPrimeNormalizer
    apply integral_congr_ae
    exact ae_of_all _ fun b ↦ by ring
  unfold harperRankinTwoHeightTiltBias harperRankinTwoHeightCoinWeight
  rw [hnormalizer]
  ring


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyPrefixTaylor.lean.
section

open Finset MeasureTheory ProbabilityTheory
open Erdos.Problem520
open scoped BigOperators

namespace Erdos.Problem1144

private theorem candidate_log_normSq_quadratic_upper
    {r : ℝ} (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (theta : ℝ) (b : Bool) :
    Real.log ((1 + cubeSign b * r * Real.cos theta) ^ 2 +
      (cubeSign b * r * Real.sin theta) ^ 2) ≤
        2 * cubeSign b * r * Real.cos theta - r ^ 2 * Real.cos (2 * theta) +
          (4 / 3 : ℝ) * r ^ 3 := by
  let z : ℂ := ((cubeSign b * r : ℝ) : ℂ) *
    Complex.exp ((theta : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, show |cubeSign b| = 1 by cases b <;> norm_num [cubeSign],
      one_mul, abs_of_nonneg hr]
  have hre : z.re = cubeSign b * r * Real.cos theta := by
    rw [show z = ((cubeSign b * r : ℝ) : ℂ) * Complex.exp ((theta : ℝ) * Complex.I) by rfl, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
    ring
  have him : z.im = cubeSign b * r * Real.sin theta := by
    rw [show z = ((cubeSign b * r : ℝ) : ℂ) * Complex.exp ((theta : ℝ) * Complex.I) by rfl, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
    ring
  have hlog : Real.log ((1 + cubeSign b * r * Real.cos theta) ^ 2 +
      (cubeSign b * r * Real.sin theta) ^ 2) =
      2 * (Complex.log (1 + z)).re := by
    rw [Complex.log_re, show 2 * Real.log ‖1 + z‖ = Real.log (‖1 + z‖ ^ 2) by rw [Real.log_pow]; norm_num]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hre, him, sq]
  have hpoly : (harperLogQuadratic z).re =
      cubeSign b * r * Real.cos theta - r ^ 2 * Real.cos (2 * theta) / 2 := by
    unfold harperLogQuadratic
    simp only [pow_two, Complex.sub_re, Complex.div_re, Complex.mul_re,
      Complex.mul_im, hre, him]
    norm_num [Complex.normSq]
    rw [Real.cos_two_mul]
    have heps : cubeSign b ^ 2 = 1 := by cases b <;> norm_num [cubeSign]
    have htrig := Real.sin_sq_add_cos_sq theta
    have htrigmul := congrArg (fun x : ℝ => r ^ 2 * x) htrig
    have hepsmul := congrArg (fun x : ℝ => x * r ^ 2 * (Real.cos theta ^ 2 - Real.sin theta ^ 2)) heps
    nlinarith
  have hbound := Complex.norm_log_sub_logTaylor_le 2
    (show ‖z‖ < 1 by rw [hz]; linarith)
  have htaylor : Complex.logTaylor 3 z = harperLogQuadratic z := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero, harperLogQuadratic]
    ring
  rw [htaylor, hz] at hbound
  norm_num at hbound
  have hinv : (1 - r)⁻¹ ≤ (2 : ℝ) := by
    apply (inv_le_comm₀ (by linarith) (by norm_num)).2
    linarith
  have hbound' : ‖Complex.log (1 + z) - harperLogQuadratic z‖ ≤
      (2 / 3 : ℝ) * r ^ 3 := by
    calc
      _ ≤ r ^ 3 * (1 - r)⁻¹ / 3 := hbound
      _ ≤ r ^ 3 * 2 / 3 := by gcongr
      _ = _ := by ring
  have hreal := (Complex.abs_re_le_norm
    (Complex.log (1 + z) - harperLogQuadratic z)).trans hbound'
  rw [Complex.sub_re, hpoly] at hreal
  rw [hlog]
  linarith [le_of_abs_le hreal]



theorem candidate_rankin_log_normalized_factor_le
    {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) {a : ℝ} (ha : 0 ≤ a)
    (t : ℝ) (b : Bool) :
    Real.log (harperRankinCoordinateFactor p a t b / harperRankinEulerNormalizer p a) ≤
      2 * harperRankinCenteredLinearPrimeIncrement p a t t b +
        harperRankinEulerRadius p a ^ 2 +
        harperRankinEulerRadius p a ^ 2 * Real.cos (2 * t * Real.log (p : ℝ)) +
        harperRankinEulerRadius p a ^ 4 +
        (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  let r := harperRankinEulerRadius p a
  let c := Real.cos (t * Real.log (p : ℝ))
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hrle : r ≤ (Real.sqrt (p : ℝ))⁻¹ :=
    harperRankinEulerRadius_le_inv_sqrt hp.one_le ha
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hp4
  have hrhalf : r ≤ 1 / 2 := hrle.trans (by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hsqrt)
  have hlog := candidate_log_normSq_quadratic_upper hr hrhalf
    (t * Real.log (p : ℝ)) b
  have heps : ε (fun _ => b) p = cubeSign b := by
    cases b <;> rfl
  change Real.log (harperRankinCoordinateFactor p a t b) ≤ _ at hlog
  have hnorm : r ^ 2 - (r ^ 2) ^ 2 ≤ Real.log (1 + r ^ 2) := by
    have hrat : r ^ 2 - (r ^ 2) ^ 2 ≤ 2 * r ^ 2 / (r ^ 2 + 2) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_nonneg hr 6]
    exact hrat.trans (Real.le_log_one_add_of_nonneg (sq_nonneg r))
  have hcenter : harperRankinCenteredLinearPrimeIncrement p a t t b =
      cubeSign b * r * c - 2 * r ^ 2 * c ^ 2 / (1 + r ^ 2) := by
    unfold harperRankinCenteredLinearPrimeIncrement harperRankinLinearPrimeIncrement
      harperRankinTiltBias harperRankinEulerNormalizer
    dsimp [r, c]
    ring
  have hden : 0 < 1 + r ^ 2 := by positivity
  have hmean : 2 * r ^ 2 * c ^ 2 / (1 + r ^ 2) ≤ 2 * r ^ 2 * c ^ 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg c),
      mul_nonneg (sq_nonneg (r ^ 2)) (sq_nonneg c)]
  have hc : Real.cos (2 * t * Real.log (p : ℝ)) = 2 * c ^ 2 - 1 := by
    rw [mul_assoc, Real.cos_two_mul]
  have hc' : Real.cos (2 * (t * Real.log (p : ℝ))) = 2 * c ^ 2 - 1 := by
    rw [Real.cos_two_mul]
  have hcubic := pow_le_pow_left₀ hr hrle 3
  rw [Real.log_div (harperRankinCoordinateFactor_pos hp ha t b).ne'
      (harperRankinEulerNormalizer_pos p a).ne', hcenter, hc]
  change Real.log (harperRankinCoordinateFactor p a t b) - Real.log (1 + r ^ 2) ≤ _
  rw [hc'] at hlog
  change Real.log (harperRankinCoordinateFactor p a t b) ≤
    2 * cubeSign b * r * c - r ^ 2 * (2 * c ^ 2 - 1) + 4 / 3 * r ^ 3 at hlog
  change _ ≤ 2 * (cubeSign b * r * c - 2 * r ^ 2 * c ^ 2 / (1 + r ^ 2)) +
    r ^ 2 + r ^ 2 * (2 * c ^ 2 - 1) + r ^ 4 + _
  nlinarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduleThinning.lean.
section

open Filter MeasureTheory
open scoped Topology

namespace Erdos.Problem1144



theorem candidateScheduleW_sq_div_rpow_tendsto (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ => candidateScheduleW κ T ^ 2 / T ^ ε) atTop (nhds 0) := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).tendsto_div_nhds_zero).const_mul
    (κ ^ 2)
  simp only [Real.rpow_ofNat, mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with T hlog hT
    have hll := Real.log_nonneg hlog
    have hle := Real.log_le_self (by linarith : 0 ≤ Real.log T)
    dsimp only [candidateScheduleW]
    rw [mul_pow, ← mul_div_assoc]
    gcongr



theorem candidateScheduleM_div_rpow_tendsto {κ a : ℝ} (hκ : 0 < κ) (ha : a < 1) :
    Tendsto (fun T : ℝ => (candidateScheduleM κ T : ℝ) / T ^ a) atTop atTop := by
  let L : ℝ → ℝ := fun T => candidateScheduleD κ T / (2 * Real.pi)
  have hL : Tendsto L atTop atTop :=
    (candidateScheduleD_tendsto hκ).atTop_div_const (by positivity)
  have hsmall : Tendsto (fun T : ℝ => candidateScheduleW κ T ^ 2 / T ^ (1 - a))
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨candidateScheduleW_sq_div_rpow_tendsto κ (by linarith), ?_⟩
    filter_upwards [(candidateScheduleW_tendsto hκ).eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with T hW hT
    exact div_pos (sq_pos_of_pos hW) (Real.rpow_pos_of_pos hT _)
  have hquot : Tendsto (fun T : ℝ => L T / T ^ a) atTop atTop := by
    have hh := (tendsto_inv_nhdsGT_zero.comp hsmall).atTop_div_const
      (by positivity : 0 < 2 * Real.pi)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [L, candidateScheduleD, Function.comp_def]
    rw [inv_div, Real.rpow_sub hT, Real.rpow_one]
    ring
  have hf := tendsto_nat_floor_div_atTop.comp hL
  have hh := hf.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hquot
  apply hh.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with T hLT
  dsimp only [Function.comp_def]
  change (⌊L T⌋₊ : ℝ) / L T * (L T / T ^ a) = _
  rw [div_mul_div_cancel₀ hLT.ne']
  rfl


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRowResonance.lean.
section

open Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateIntegerDistance (x : ℝ) : ℝ := |x - round x|

theorem candidateIntegerDistance_nonneg (x : ℝ) : 0 ≤ candidateIntegerDistance x :=
  abs_nonneg _

theorem candidateIntegerDistance_le_abs_sub_int (x : ℝ) (m : ℤ) :
    candidateIntegerDistance x ≤ |x - m| := round_le x m



theorem candidateIntegerDistance_le_add (x y : ℝ) :
    candidateIntegerDistance x ≤ candidateIntegerDistance y + |x - y| := by
  calc
    _ ≤ |x - round y| := round_le x (round y)
    _ ≤ |y - round y| + |x - y| := by
      convert abs_add_le (y - (round y : ℝ)) (x - y) using 1 <;> ring
    _ = _ := rfl

theorem candidateIntegerDistance_lipschitz : LipschitzWith 1 candidateIntegerDistance := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  apply abs_le.mpr
  have hxy := candidateIntegerDistance_le_add x y
  have hyx := candidateIntegerDistance_le_add y x
  rw [abs_sub_comm y x] at hyx
  constructor <;> linarith



theorem candidate_fourier_chord_ge_integerDistance (x : ℝ) :
    4 * candidateIntegerDistance x ≤ ‖candidateCovariancePhase (2 * Real.pi * x) - 1‖ := by
  have hsmall : |Real.pi * (x - round x)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [abs_sub_round x, Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hsmall
  have he : |Real.sin (Real.pi * (x - round x))| = |Real.sin (Real.pi * x)| := by
    rw [show Real.pi * (x - round x) = Real.pi * x - (round x : ℝ) * Real.pi by ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [he, abs_mul, abs_of_pos Real.pi_pos] at hs
  have hj : 2 * candidateIntegerDistance x ≤ |Real.sin (Real.pi * x)| := by
    convert hs using 1
    unfold candidateIntegerDistance
    field_simp
  have hc : ‖candidateCovariancePhase (2 * Real.pi * x) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
    unfold candidateCovariancePhase
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring]
    norm_num [Real.norm_eq_abs, abs_mul]
  rw [hc]
  linarith



theorem candidate_rowFourierSum_norm_le_integerDistance (n : ℕ) (x : ℝ)
    (hx : 0 < candidateIntegerDistance x) :
    ‖candidateRowFourierSum n (2 * Real.pi) x‖ ≤
      min (n : ℝ) (1 / (2 * candidateIntegerDistance x)) := by
  have h := candidate_rowFourierSum_norm_le_of_chord_ge n (2 * Real.pi) x
    (show 0 < 4 * candidateIntegerDistance x by positivity)
    (candidate_fourier_chord_ge_integerDistance x)
  convert h using 2 <;> ring



theorem candidate_rowFourierSum_norm_neg_spacing (n : ℕ) (h x : ℝ) :
    ‖candidateRowFourierSum n (-h) x‖ = ‖candidateRowFourierSum n h x‖ := by
  have he : candidateRowFourierSum n (-h) x = starRingEnd ℂ (candidateRowFourierSum n h x) := by
    unfold candidateRowFourierSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [candidateCovariancePhase, candidateCovariancePhase, ← Complex.exp_conj]
    congr 1
    simp
  rw [he, Complex.norm_conj]



theorem candidate_rowFourierSum_norm_le_neg_integerDistance (n : ℕ) (x : ℝ)
    (hx : 0 < candidateIntegerDistance x) :
    ‖candidateRowFourierSum n (-(2 * Real.pi)) x‖ ≤
      min (n : ℝ) (1 / (2 * candidateIntegerDistance x)) := by
  rw [candidate_rowFourierSum_norm_neg_spacing]
  exact candidate_rowFourierSum_norm_le_integerDistance n x hx


theorem candidateIntegerDistance_le_iff (x ε : ℝ) :
    candidateIntegerDistance x ≤ ε ↔ ∃ m : ℤ, |x - m| ≤ ε := by
  constructor
  · exact fun h => ⟨round x, h⟩
  · rintro ⟨m, hm⟩
    exact (candidateIntegerDistance_le_abs_sub_int x m).trans hm



theorem candidate_rowPowerFrequency_sub_le {X : Type*} {k : ℕ}
    (b c : X → ℝ) (z : (Fin k → X) × (Fin k → X)) {d : ℝ}
    (h₁ : ∀ i, |b (z.1 i) - c (z.1 i)| ≤ d)
    (h₂ : ∀ i, |b (z.2 i) - c (z.2 i)| ≤ d) :
    |candidateRowPowerFrequency b z - candidateRowPowerFrequency c z| ≤ 2 * k * d := by
  have hsum (t : Fin k → X) (ht : ∀ i, |b (t i) - c (t i)| ≤ d) :
      |(∑ i, b (t i)) - ∑ i, c (t i)| ≤ k * d := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |b (t i) - c (t i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, d := Finset.sum_le_sum fun i _ => ht i
      _ = _ := by simp
  have h₁' := hsum z.1 h₁
  have h₂' := hsum z.2 h₂
  unfold candidateRowPowerFrequency
  calc
    _ = |((∑ i, b (z.1 i)) - ∑ i, c (z.1 i)) -
        ((∑ i, b (z.2 i)) - ∑ i, c (z.2 i))| := by congr 1; ring
    _ ≤ |(∑ i, b (z.1 i)) - ∑ i, c (z.1 i)| +
        |(∑ i, b (z.2 i)) - ∑ i, c (z.2 i)| := abs_sub _ _
    _ ≤ _ := by linarith



theorem candidate_rowPowerFrequency_resonance_transfer {X : Type*} {k : ℕ}
    (b c : X → ℝ) (z : (Fin k → X) × (Fin k → X)) {d ε : ℝ} (m : ℤ)
    (h₁ : ∀ i, |b (z.1 i) - c (z.1 i)| ≤ d)
    (h₂ : ∀ i, |b (z.2 i) - c (z.2 i)| ≤ d)
    (hm : |candidateRowPowerFrequency c z - m| ≤ ε) :
    |candidateRowPowerFrequency b z - m| ≤ ε + 2 * k * d := by
  have hd := candidate_rowPowerFrequency_sub_le b c z h₁ h₂
  calc
    _ ≤ |candidateRowPowerFrequency c z - m| +
        |candidateRowPowerFrequency b z - candidateRowPowerFrequency c z| := by
      convert abs_add_le (candidateRowPowerFrequency c z - (m : ℝ))
        (candidateRowPowerFrequency b z - candidateRowPowerFrequency c z) using 1 <;> ring
    _ ≤ _ := add_le_add hm hd

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronFinite.lean.
section

open Finset MeasureTheory Set FourierTransform
open scoped BigOperators Topology

namespace Erdos.Problem1144
noncomputable section



def candidateEulerLogProcess (Y : ℕ) (ω : Omega) (t : ℝ) : ℂ :=
  ∑ n ∈ candidateEulerSupport Y,
    candidateComplexLaplaceAtom (1 / 2) n t * (gSquarefree ω n : ℂ)

private theorem atom_memLp_two (n : ℕ) :
    MemLp (candidateComplexLaplaceAtom (1 / 2) n) 2 := by
  have h := candidate_integrable_complexLaplaceAtom (s := 1 / 2) (by norm_num) n
  apply (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
  have hsq : (fun t => ‖candidateComplexLaplaceAtom (1 / 2) n t‖ ^ 2) =
      fun t => ‖candidateComplexLaplaceAtom 1 n t‖ := by
    funext t
    by_cases ht : Real.log (n : ℝ) ≤ t
    · simp only [candidateComplexLaplaceAtom, indicator_of_mem (show t ∈ Ici (Real.log (n : ℝ)) from ht), Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.div_re, Complex.one_re,
        Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    · simp [candidateComplexLaplaceAtom, ht]
  rw [hsq]
  exact (candidate_integrable_complexLaplaceAtom (s := 1) (by norm_num) n).norm

theorem candidate_integrable_eulerLogProcess (Y : ℕ) (ω : Omega) :
    Integrable (candidateEulerLogProcess Y ω) := by
  apply integrable_finsetSum
  intro n hn
  exact (candidate_integrable_complexLaplaceAtom (s := 1 / 2) (by norm_num) n).mul_const _

theorem candidate_memLp_two_eulerLogProcess (Y : ℕ) (ω : Omega) :
    MemLp (candidateEulerLogProcess Y ω) 2 := by
  apply memLp_finsetSum
  intro n hn
  exact (atom_memLp_two n).mul_const _



theorem candidate_eulerLogProcess_eq_squarefree (Y : ℕ) (ω : Omega) {t : ℝ}
    (ht : ⌊Real.exp t⌋₊ ≤ Y) :
    candidateEulerLogProcess Y ω t = (harperCandidateSquarefreeLogProcess ω t : ℂ) := by
  classical
  let F : ℕ → ℂ := fun n => candidateComplexLaplaceAtom (1 / 2) n t * (gSquarefree ω n : ℂ)
  let J := candidateEulerSupport Y ∩ Finset.Icc 1 Y
  have hleft : (∑ n ∈ J, F n) = ∑ n ∈ candidateEulerSupport Y, F n := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn hn'
    have hpos := (candidateEulerSupport_mem hn).1
    have hlog : ¬Real.log (n : ℝ) ≤ t := by
      intro h
      have hnexp := (Nat.le_floor_iff (Real.exp_pos t).le).mpr
        ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos)).mp h)
      exact hn' (Finset.mem_inter.mpr ⟨hn, Finset.mem_Icc.mpr ⟨hpos, hnexp.trans ht⟩⟩)
    simp [F, candidateComplexLaplaceAtom, hlog]
  have hright : (∑ n ∈ J, F n) = ∑ n ∈ Finset.Icc 1 Y, F n := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro n hn hn'
    have hsq : ¬Squarefree n := by
      intro h
      exact hn' (Finset.mem_inter.mpr ⟨candidateEulerSupport_contains
        (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 h, hn⟩)
    simp [F, gSquarefree_of_not_squarefree ω hsq]
  have hsup := hleft.symm.trans hright
  rw [candidateEulerLogProcess, hsup]
  rw [harperCandidateSquarefreeLogProcess_eq_quotient]
  rw [← min_eq_right ht, candidate_GSquarefree_min_eq_log_indicators,
    Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hlog : Real.log (n : ℝ) ≤ t
  · simp only [F, candidateComplexLaplaceAtom, indicator_of_mem (show t ∈ Ici (Real.log (n : ℝ)) from hlog), if_pos hlog]
    have he : Complex.exp (-(1 / 2 : ℂ) * t) = (Real.exp (t / 2) : ℂ)⁻¹ := by
      rw [Complex.ofReal_exp, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [he]
    ring
  · simp [F, candidateComplexLaplaceAtom, hlog]



theorem candidate_eulerLogProcess_fourier_eq (Y : ℕ) (ω : Omega) (τ : ℝ) :
    (𝓕 (candidateEulerLogProcess Y ω)) (τ / (2 * Real.pi)) =
      candidateEulerAngularApprox Y 0 ω τ := by
  let s : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
  have hs : 0 < s.re := by simp [s]
  rw [Real.fourier_real_eq, candidateEulerAngularApprox_eq_sum]
  have heq (t : ℝ) : Real.fourierChar (-(t * (τ / (2 * Real.pi)))) •
      candidateEulerLogProcess Y ω t =
      ∑ n ∈ candidateEulerSupport Y, candidateComplexLaplaceAtom s n t * (gSquarefree ω n : ℂ) := by
    rw [candidateEulerLogProcess, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases ht : Real.log (n : ℝ) ≤ t
    · simp only [candidateComplexLaplaceAtom, indicator_of_mem (show t ∈ Ici (Real.log (n : ℝ)) from ht), Circle.smul_def,
        smul_eq_mul]
      have hp := candidate_angular_phase_exp 0 τ t
      have hz : ((Real.exp (-0 * t) / Real.exp (t / 2) : ℝ) : ℂ) =
          Complex.exp (-(1 / 2 : ℂ) * t) := by
        simp only [neg_zero, zero_mul, Real.exp_zero, one_div, Complex.ofReal_inv,
          Complex.ofReal_exp, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [hz] at hp
      simpa only [zero_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, s, mul_assoc] using congrArg (fun z : ℂ => z * (gSquarefree ω n : ℂ)) hp
    · simp [candidateComplexLaplaceAtom, ht]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun n _ =>
    (candidate_integrable_complexLaplaceAtom hs n).mul_const _)]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _ = (∫ t, candidateComplexLaplaceAtom s n t) * (gSquarefree ω n : ℂ) :=
      integral_mul_const _ _
    _ = _ := by
      rw [candidate_integral_complexLaplaceAtom hs]
      simp [candidateEulerDirichletCoefficient, s]





theorem candidate_finiteEuler_hard_cutoff_error_eq (Y : ℕ) (ω : Omega) (H : ℝ) :
    (∫ x, ‖(𝓕⁻ ((Icc (-H) H).indicator
      (fun ξ => candidateEulerAngularApprox Y 0 ω (2 * Real.pi * ξ)))) x -
        candidateEulerLogProcess Y ω x‖ ^ 2) =
      ∫ ξ in (Icc (-H) H)ᶜ,
        ‖candidateEulerAngularApprox Y 0 ω (2 * Real.pi * ξ)‖ ^ 2 := by
  have he : (𝓕 (candidateEulerLogProcess Y ω)) =
      fun ξ => candidateEulerAngularApprox Y 0 ω (2 * Real.pi * ξ) := by
    funext ξ
    have h := candidate_eulerLogProcess_fourier_eq Y ω (2 * Real.pi * ξ)
    simpa only [mul_div_cancel_left₀ ξ (by positivity : 2 * Real.pi ≠ 0)] using h
  simpa only [he] using candidate_hard_fourier_cutoff_error_eq
    (candidate_integrable_eulerLogProcess Y ω) (candidate_memLp_two_eulerLogProcess Y ω) H

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceKernelRow.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144

noncomputable section






theorem candidate_measurable_whiteKernel (T B : ℝ) :
    Measurable (candidateCovarianceWhiteKernel T B) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      ((1 / z.2 : ℝ) : ℂ) * candidateCovariancePhase (-z.1 * z.2)) := by
    unfold candidateCovariancePhase
    fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Icc T B)) hm.stronglyMeasurable).measurable






end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailIntegral.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144


def candidateStationaryTailConstant (c : ℝ) : ℝ := 2 * (c + 3) ^ 2 + 4

private theorem candidate_log_square_exponential_majorant
    {c T W t : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hj : 1 ≤ Real.log T) (hW : 1 ≤ W) (ht : c * T ≤ t) :
    Real.log (t + 2) ^ 2 ≤ candidateStationaryTailConstant c * Real.log T ^ 2 *
      Real.exp (W * (t / T - c)) := by
  have hTpos : 0 < T := by linarith
  have hWpos : 0 < W := by linarith
  have ht0 : 0 ≤ t := (mul_nonneg hc hTpos.le).trans ht
  let v := W * (t / T - c)
  have hv : 0 ≤ v := mul_nonneg hWpos.le ((le_div_iff₀ hTpos).mpr ht |> sub_nonneg.mpr)
  have hvlarge : t / T - c ≤ v :=
    le_mul_of_one_le_left ((le_div_iff₀ hTpos).mpr ht |> sub_nonneg.mpr) hW
  have hratio : (t + 2) / T ≤ c + v + 2 := by
    have htwo : 2 / T ≤ 2 := (div_le_iff₀ hTpos).mpr (by linarith)
    rw [add_div]
    linarith
  have hlog : Real.log (t + 2) ≤ (c + 3 + v) * Real.log T := by
    have hsplit : Real.log (t + 2) = Real.log T + Real.log ((t + 2) / T) := by
      rw [Real.log_div (by positivity) hTpos.ne']
      ring
    rw [hsplit]
    have hratio0 : 0 ≤ (t + 2) / T := by positivity
    have hsmall := (Real.log_le_self hratio0).trans hratio
    have hfactor := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ c + v + 2)
    nlinarith
  have hlog0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have hpoly : (c + 3 + v) ^ 2 ≤ candidateStationaryTailConstant c * Real.exp v := by
    have hexp := Real.sum_le_exp_of_nonneg hv 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hv2 : v ^ 2 ≤ 2 * Real.exp v := by nlinarith
    have he : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv
    have hc2 := mul_le_mul_of_nonneg_left he (sq_nonneg (c + 3))
    unfold candidateStationaryTailConstant
    nlinarith [sq_nonneg (c + 3 - v)]
  calc
    Real.log (t + 2) ^ 2 ≤ ((c + 3 + v) * Real.log T) ^ 2 :=
      pow_le_pow_left₀ hlog0 hlog 2
    _ = (c + 3 + v) ^ 2 * Real.log T ^ 2 := mul_pow _ _ _
    _ ≤ (candidateStationaryTailConstant c * Real.exp v) * Real.log T ^ 2 :=
      mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
    _ = _ := by dsimp [v]; ring



theorem candidate_stationary_log_square_tail_bound
    {c T W : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hj : 1 ≤ Real.log T) (hW : 1 ≤ W) :
    IntegrableOn (fun t => Real.exp (-2 * W * t / T) * Real.log (t + 2) ^ 2)
      (Ioi (c * T)) ∧
    (1 / T) * (∫ t in Ioi (c * T),
      Real.exp (-2 * W * t / T) * Real.log (t + 2) ^ 2) ≤
      candidateStationaryTailConstant c * Real.log T ^ 2 * Real.exp (-2 * c * W) / W := by
  have hTpos : 0 < T := by linarith
  have hWpos : 0 < W := by linarith
  let B := candidateStationaryTailConstant c * Real.log T ^ 2 * Real.exp (-c * W)
  have hi : IntegrableOn (fun t => B * Real.exp ((-W / T) * t)) (Ioi (c * T)) :=
    (integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos (by linarith) hTpos) _).const_mul B
  have hb : ∀ t ∈ Ioi (c * T),
      Real.exp (-2 * W * t / T) * Real.log (t + 2) ^ 2 ≤
        B * Real.exp ((-W / T) * t) := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left
      (candidate_log_square_exponential_majorant hc hT hj hW ht.le)
      (Real.exp_pos (-2 * W * t / T)).le
    convert h using 1
    dsimp [B]
    have he : Real.exp (-c * W) * Real.exp ((-W / T) * t) =
        Real.exp (-2 * W * t / T) * Real.exp (W * (t / T - c)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination (candidateStationaryTailConstant c * Real.log T ^ 2) * he
  have ha : IntegrableOn (fun t => Real.exp (-2 * W * t / T) *
      Real.log (t + 2) ^ 2) (Ioi (c * T)) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb t ht
  refine ⟨ha, ?_⟩
  have hle := integral_mono_ae ha hi
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hb t ht)
  apply (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / T)).trans_eq
  rw [integral_const_mul, integral_exp_mul_Ioi (div_neg_of_neg_of_pos (by linarith) hTpos)]
  have hphase : (-W / T) * (c * T) = -c * W := by field_simp
  rw [hphase]
  have he : Real.exp (-c * W) * Real.exp (-c * W) = Real.exp (-2 * c * W) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  dsimp [B]
  field_simp

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralCovarianceTail.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144

local instance candidateSpectralCovarianceMatrixMeasurableSpace {ι : Type*} :
    MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → ι → ℝ))



theorem candidateSpectralCovariance_diag {ι : Type*}
    (μ : Measure ℝ) (u : ι → ℝ) {w : ℝ → ℝ} (hw : Integrable w μ) (i : ι) :
    candidateSpectralCovariance μ u w i i = ∫ τ, w τ ∂μ := by
  rw [candidateSpectralCovariance_apply μ u hw]
  apply integral_congr_ae
  filter_upwards [] with τ
  have h := Real.sin_sq_add_cos_sq (u i * τ)
  have h' : Real.cos (u i * τ) * Real.cos (u i * τ) +
      Real.sin (u i * τ) * Real.sin (u i * τ) = 1 := by nlinarith
  rw [h', mul_one]


theorem candidateSpectralCovariance_split {ι : Type*}
    (μ : Measure ℝ) (u : ι → ℝ) {w : ℝ → ℝ} (hw : Integrable w μ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    candidateSpectralCovariance μ u w =
      candidateSpectralCovariance (μ.restrict S) u w +
      candidateSpectralCovariance (μ.restrict Sᶜ) u w := by
  rw [candidateSpectralCovariance_restrict μ u w hS,
    candidateSpectralCovariance_restrict μ u w hS.compl]
  ext i j
  rw [candidateSpectralCovariance_apply μ u hw,
    Matrix.add_apply,
    candidateSpectralCovariance_apply μ u (hw.indicator hS),
    candidateSpectralCovariance_apply μ u (hw.indicator hS.compl)]
  have hF : Integrable (fun τ => w τ *
      (Real.cos (u i * τ) * Real.cos (u j * τ) +
       Real.sin (u i * τ) * Real.sin (u j * τ))) μ := by
    apply hw.mul_bdd (by fun_prop) (c := 2)
    filter_upwards [] with τ
    calc
      _ ≤ ‖Real.cos (u i * τ) * Real.cos (u j * τ)‖ +
        ‖Real.sin (u i * τ) * Real.sin (u j * τ)‖ := norm_add_le _ _
      _ ≤ 1 * 1 + 1 * 1 := by
        simp only [norm_mul, Real.norm_eq_abs]
        exact add_le_add
          (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) (by norm_num))
          (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by norm_num))
      _ = 2 := by norm_num
  have heq := (integral_add_compl hS hF).symm
  rw [← integral_indicator hS, ← integral_indicator hS.compl] at heq
  convert heq using 1
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with τ <;>
    by_cases hτ : τ ∈ S <;> simp [hτ]


noncomputable def candidateSquarefreeLowCovariance {ι : Type*}
    (ω : Omega) (σ H : ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  candidateSpectralCovariance (volume.restrict {τ : ℝ | |τ| ≤ H}) u
    (candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ (1 / σ))


noncomputable def candidateSquarefreeHighCovariance {ι : Type*}
    (ω : Omega) (σ H : ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  candidateSpectralCovariance (volume.restrict {τ : ℝ | H < |τ|}) u
    (candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ (1 / σ))



theorem measurable_candidateSpectralCovariance {Ω ι : Type*}
    [MeasurableSpace Ω] (μ : Measure ℝ) [SFinite μ]
    (u : ι → ℝ) {w : Ω → ℝ → ℝ}
    (hw : Measurable fun z : Ω × ℝ => w z.1 z.2) :
    Measurable (fun ω => candidateSpectralCovariance μ u (w ω)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  have hc : Measurable fun z : Ω × ℝ =>
      w z.1 z.2 * Real.cos (u i * z.2) * Real.cos (u j * z.2) := by
    exact (hw.mul (by fun_prop)).mul (by fun_prop)
  have hs : Measurable fun z : Ω × ℝ =>
      w z.1 z.2 * Real.sin (u i * z.2) * Real.sin (u j * z.2) := by
    exact (hw.mul (by fun_prop)).mul (by fun_prop)
  exact (StronglyMeasurable.integral_prod_right
    (f := fun ω τ => w ω τ * Real.cos (u i * τ) * Real.cos (u j * τ))
    hc.stronglyMeasurable (ν := μ)).measurable.add
      (StronglyMeasurable.integral_prod_right
        (f := fun ω τ => w ω τ * Real.sin (u i * τ) * Real.sin (u j * τ))
        hs.stronglyMeasurable (ν := μ)).measurable



theorem measurable_candidateSquarefreeHighCovariance {ι : Type*}
    (σ H : ℝ) (u : ι → ℝ) :
    Measurable (fun ω => candidateSquarefreeHighCovariance ω σ H u) := by
  apply measurable_candidateSpectralCovariance
    (volume.restrict {τ : ℝ | H < |τ|}) u
  exact ((measurable_candidateSquarefreeAngularFourier σ).norm.pow_const 2).div_const
    (2 * Real.pi * (1 / σ))





theorem candidateCylinderLaw_ae_squarefree_covariance_split
    (s : Finset ℕ) (η : s → Bool) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ (m : ℕ) (u : Fin m → ℝ) (H : ℝ),
      candidateStationaryCovariance (harperCandidateSquarefreeLogProcess ω) u σ (1 / σ) =
        candidateSquarefreeLowCovariance ω σ H u +
        candidateSquarefreeHighCovariance ω σ H u ∧
      (candidateSquarefreeLowCovariance ω σ H u).PosSemidef ∧
      (candidateSquarefreeHighCovariance ω σ H u).PosSemidef ∧
      ∀ i, candidateSquarefreeHighCovariance ω σ H u i i =
        candidateSquarefreeSpectralTailVariance ω σ H := by
  filter_upwards [candidateCylinderLaw_ae_damped_L1_L2 s η hσ] with ω hω
  intro m u H
  let w := candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ (1 / σ)
  have hw : Integrable w := candidateLogSpectralDensity_integrable hω.2.1 hω.2.2
  have hn (τ : ℝ) : 0 ≤ w τ := by unfold w candidateLogSpectralDensity; positivity
  have hLo : MeasurableSet {τ : ℝ | |τ| ≤ H} :=
    measurableSet_le measurable_id.abs measurable_const
  have hHi : MeasurableSet {τ : ℝ | H < |τ|} :=
    measurableSet_lt measurable_const measurable_id.abs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [candidateStationaryCovariance_eq_spectral _ u σ (1 / σ) hω.2.1 hω.2.2,
      candidateSpectralCovariance_split volume u hw hLo]
    simp only [candidateSquarefreeLowCovariance, candidateSquarefreeHighCovariance,
      w, Set.compl_setOf, not_le]
  · exact candidateSpectralCovariance_posSemidef _ u hw.integrableOn (ae_of_all _ hn)
  · exact candidateSpectralCovariance_posSemidef _ u hw.integrableOn (ae_of_all _ hn)
  · intro i
    rw [candidateSquarefreeHighCovariance,
      candidateSpectralCovariance_diag _ u hw.integrableOn,
      candidateSquarefreeSpectralTailVariance_eq_density_integral ω hσ H]

end Erdos.Problem1144

end
