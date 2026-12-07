import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part18
import Mathlib.Probability.Moments.Variance
import Conjectures.Erdos.P1144.Part16
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Conjectures.Erdos.P1144.MathlibCompat
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.Log

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTrackBThresholdSparse.lean.
section

open MeasureTheory Filter
open ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144
















def trackBThresholdExceedanceEvent
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (j N : ℕ) : Set Omega :=
  {omega | M j + buffer j ≤ core omega j N}


def trackBThresholdPairExceedanceEvent
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (j N N' : ℕ) : Set Omega :=
  trackBThresholdExceedanceEvent core M buffer j N ∩
    trackBThresholdExceedanceEvent core M buffer j N'


noncomputable def trackBThresholdExceedanceIndicator
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (j N : ℕ) : Omega → ℝ :=
  (trackBThresholdExceedanceEvent core M buffer j N).indicator
    (fun _ : Omega => (1 : ℝ))

theorem measurableSet_trackBThresholdPairExceedanceEvent
    (core : Omega → ℕ → ℕ → ℝ) (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j N N' : ℕ) :
    MeasurableSet
      (trackBThresholdPairExceedanceEvent core M buffer j N N') := by
  exact (hmeas j N).inter (hmeas j N')


theorem integral_trackBThresholdExceedanceIndicator
    (core : Omega → ℕ → ℕ → ℝ) (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j N : ℕ) :
    (∫ omega,
      trackBThresholdExceedanceIndicator core M buffer j N omega ∂mu)
      =
    mu.real (trackBThresholdExceedanceEvent core M buffer j N) := by
  exact MeasureTheory.integral_indicator_one (hmeas j N)


theorem trackBThresholdExceedanceIndicator_mul
    (core : Omega → ℕ → ℕ → ℝ) (M buffer : ℕ → ℝ)
    (j N N' : ℕ) :
    (fun omega =>
      trackBThresholdExceedanceIndicator core M buffer j N omega *
        trackBThresholdExceedanceIndicator core M buffer j N' omega)
      =
    (trackBThresholdPairExceedanceEvent core M buffer j N N').indicator
      (fun _ : Omega => (1 : ℝ)) := by
  funext omega
  by_cases hN :
      omega ∈ trackBThresholdExceedanceEvent core M buffer j N
  · by_cases hN' :
      omega ∈ trackBThresholdExceedanceEvent core M buffer j N'
    · have hpair :
          omega ∈ trackBThresholdPairExceedanceEvent core M buffer j N N' :=
        ⟨hN, hN'⟩
      simp [trackBThresholdExceedanceIndicator, hN, hN', hpair]
    · have hpair :
          omega ∉ trackBThresholdPairExceedanceEvent core M buffer j N N' := by
        intro h
        exact hN' h.2
      simp [trackBThresholdExceedanceIndicator, hN, hN', hpair]
  · have hpair :
        omega ∉ trackBThresholdPairExceedanceEvent core M buffer j N N' := by
      intro h
      exact hN h.1
    simp [trackBThresholdExceedanceIndicator, hN, hpair]



theorem integral_trackBThresholdExceedanceIndicator_mul
    (core : Omega → ℕ → ℕ → ℝ) (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j N N' : ℕ) :
    (∫ omega,
      trackBThresholdExceedanceIndicator core M buffer j N omega *
        trackBThresholdExceedanceIndicator core M buffer j N' omega ∂mu)
      =
    mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N') := by
  rw [trackBThresholdExceedanceIndicator_mul]
  exact
    MeasureTheory.integral_indicator_one
      (measurableSet_trackBThresholdPairExceedanceEvent
        core M buffer hmeas j N N')


theorem memLp_trackBThresholdExceedanceIndicator
    (core : Omega → ℕ → ℕ → ℝ) (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j N : ℕ) :
    MemLp (trackBThresholdExceedanceIndicator core M buffer j N) 2 mu := by
  exact
    (memLp_const (1 : ℝ)).indicator (hmeas j N).nullMeasurableSet



theorem covariance_trackBThresholdExceedanceIndicator_self_le
    (core : Omega → ℕ → ℕ → ℝ) (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j N : ℕ) (tailUpper : ℝ)
    (htail :
      mu.real (trackBThresholdExceedanceEvent core M buffer j N) ≤
        tailUpper) :
    cov[
        trackBThresholdExceedanceIndicator core M buffer j N,
        trackBThresholdExceedanceIndicator core M buffer j N;
        mu]
      ≤ tailUpper := by
  let I := trackBThresholdExceedanceIndicator core M buffer j N
  let E := trackBThresholdExceedanceEvent core M buffer j N
  have hmem : MemLp I 2 mu :=
    memLp_trackBThresholdExceedanceIndicator core M buffer hmeas j N
  have hcov :
      cov[I, I; mu] =
        mu.real E - mu.real E * mu.real E := by
    rw [ProbabilityTheory.covariance_eq_sub hmem hmem]
    simp only [I, E, Pi.mul_apply]
    change
      (∫ omega,
        trackBThresholdExceedanceIndicator core M buffer j N omega *
          trackBThresholdExceedanceIndicator core M buffer j N omega ∂mu) -
        (∫ omega, trackBThresholdExceedanceIndicator core M buffer j N omega ∂mu) *
          ∫ omega, trackBThresholdExceedanceIndicator core M buffer j N omega ∂mu =
        mu.real (trackBThresholdExceedanceEvent core M buffer j N) -
          mu.real (trackBThresholdExceedanceEvent core M buffer j N) *
            mu.real (trackBThresholdExceedanceEvent core M buffer j N)
    rw [integral_trackBThresholdExceedanceIndicator_mul
      core M buffer hmeas j N N]
    rw [integral_trackBThresholdExceedanceIndicator
      core M buffer hmeas j N]
    simp [trackBThresholdPairExceedanceEvent]
  have hprod_nonneg : 0 ≤ mu.real E * mu.real E :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  calc
    cov[I, I; mu] = mu.real E - mu.real E * mu.real E := hcov
    _ ≤ mu.real E := by linarith
    _ ≤ tailUpper := htail


theorem covariance_trackBThresholdExceedanceIndicator_le_of_pairCov
    (core : Omega → ℕ → ℕ → ℝ) (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j N N' : ℕ) (pairCovUpper : ℝ)
    (hpair :
      mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N') -
          mu.real (trackBThresholdExceedanceEvent core M buffer j N) *
            mu.real (trackBThresholdExceedanceEvent core M buffer j N')
        ≤ pairCovUpper) :
    cov[
        trackBThresholdExceedanceIndicator core M buffer j N,
        trackBThresholdExceedanceIndicator core M buffer j N';
        mu]
      ≤ pairCovUpper := by
  let I := trackBThresholdExceedanceIndicator core M buffer j N
  let I' := trackBThresholdExceedanceIndicator core M buffer j N'
  have hmem : MemLp I 2 mu :=
    memLp_trackBThresholdExceedanceIndicator core M buffer hmeas j N
  have hmem' : MemLp I' 2 mu :=
    memLp_trackBThresholdExceedanceIndicator core M buffer hmeas j N'
  have hcov :
      cov[I, I'; mu] =
        mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N') -
          mu.real (trackBThresholdExceedanceEvent core M buffer j N) *
            mu.real (trackBThresholdExceedanceEvent core M buffer j N') := by
    rw [ProbabilityTheory.covariance_eq_sub hmem hmem']
    simp only [I, I', Pi.mul_apply]
    change
      (∫ omega,
        trackBThresholdExceedanceIndicator core M buffer j N omega *
          trackBThresholdExceedanceIndicator core M buffer j N' omega ∂mu) -
        (∫ omega, trackBThresholdExceedanceIndicator core M buffer j N omega ∂mu) *
          ∫ omega, trackBThresholdExceedanceIndicator core M buffer j N' omega ∂mu =
        mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N') -
          mu.real (trackBThresholdExceedanceEvent core M buffer j N) *
            mu.real (trackBThresholdExceedanceEvent core M buffer j N')
    rw [integral_trackBThresholdExceedanceIndicator_mul
      core M buffer hmeas j N N']
    rw [integral_trackBThresholdExceedanceIndicator
      core M buffer hmeas j N]
    rw [integral_trackBThresholdExceedanceIndicator
      core M buffer hmeas j N']
  rw [hcov]
  exact hpair



theorem trackBThresholdExceedanceCountReal_eq_sum_indicator
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (j : ℕ) (omega : Omega) :
    trackBThresholdExceedanceCountReal testSet core M buffer j omega =
      ∑ N ∈ testSet j,
        (trackBThresholdExceedanceEvent core M buffer j N).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  unfold trackBThresholdExceedanceCountReal trackBThresholdExceedanceSet
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun N hN => ?_
  by_cases h : M j + buffer j ≤ core omega j N
  · simp [trackBThresholdExceedanceEvent, h]
  · simp [trackBThresholdExceedanceEvent, h]



theorem trackBThresholdExceedanceCountReal_sq_eq_sum_pair_indicator
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (j : ℕ) (omega : Omega) :
    (trackBThresholdExceedanceCountReal testSet core M buffer j omega) ^ 2 =
      ∑ N ∈ testSet j, ∑ N' ∈ testSet j,
        (trackBThresholdPairExceedanceEvent core M buffer j N N').indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  rw [trackBThresholdExceedanceCountReal_eq_sum_indicator]
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun N hN => ?_
  refine Finset.sum_congr rfl fun N' hN' => ?_
  by_cases hNω :
      omega ∈ trackBThresholdExceedanceEvent core M buffer j N
  · by_cases hN'ω :
        omega ∈ trackBThresholdExceedanceEvent core M buffer j N'
    · simp [trackBThresholdPairExceedanceEvent, hNω, hN'ω]
    · simp [trackBThresholdPairExceedanceEvent, hNω, hN'ω]
  · simp [trackBThresholdPairExceedanceEvent, hNω]


theorem integrable_trackBThresholdExceedanceCountReal
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j : ℕ) :
    Integrable
      (trackBThresholdExceedanceCountReal testSet core M buffer j)
      mu := by
  classical
  rw [show
      trackBThresholdExceedanceCountReal testSet core M buffer j =
        fun omega =>
          ∑ N ∈ testSet j,
            (trackBThresholdExceedanceEvent core M buffer j N).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact trackBThresholdExceedanceCountReal_eq_sum_indicator
          testSet core M buffer j omega]
  refine integrable_finsetSum (testSet j) ?_
  intro N hN
  exact (integrable_const (1 : ℝ)).indicator (hmeas j N)


theorem integrable_trackBThresholdExceedanceCountReal_sq
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j : ℕ) :
    Integrable
      (fun omega =>
        (trackBThresholdExceedanceCountReal
          testSet core M buffer j omega) ^ 2)
      mu := by
  classical
  rw [show
      (fun omega =>
        (trackBThresholdExceedanceCountReal
          testSet core M buffer j omega) ^ 2) =
        fun omega =>
          ∑ N ∈ testSet j, ∑ N' ∈ testSet j,
            (trackBThresholdPairExceedanceEvent core M buffer j N N').indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact trackBThresholdExceedanceCountReal_sq_eq_sum_pair_indicator
          testSet core M buffer j omega]
  refine integrable_finsetSum (testSet j) ?_
  intro N hN
  refine integrable_finsetSum (testSet j) ?_
  intro N' hN'
  exact
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_trackBThresholdPairExceedanceEvent
        core M buffer hmeas j N N')


theorem integral_trackBThresholdExceedanceCountReal
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j : ℕ) :
    (∫ omega,
      trackBThresholdExceedanceCountReal
        testSet core M buffer j omega ∂mu)
      =
    ∑ N ∈ testSet j,
      mu.real (trackBThresholdExceedanceEvent core M buffer j N) := by
  classical
  rw [show
      (fun omega =>
        trackBThresholdExceedanceCountReal
          testSet core M buffer j omega) =
        fun omega =>
          ∑ N ∈ testSet j,
            (trackBThresholdExceedanceEvent core M buffer j N).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact trackBThresholdExceedanceCountReal_eq_sum_indicator
          testSet core M buffer j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun N hN => ?_
    exact MeasureTheory.integral_indicator_one (hmeas j N)
  · intro N hN
    exact (integrable_const (1 : ℝ)).indicator (hmeas j N)


theorem integral_trackBThresholdExceedanceCountReal_sq
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ)
    (hmeas :
      ∀ j N, MeasurableSet
        (trackBThresholdExceedanceEvent core M buffer j N))
    (j : ℕ) :
    (∫ omega,
      (trackBThresholdExceedanceCountReal
        testSet core M buffer j omega) ^ 2 ∂mu)
      =
    ∑ N ∈ testSet j, ∑ N' ∈ testSet j,
      mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N') := by
  classical
  rw [show
      (fun omega =>
        (trackBThresholdExceedanceCountReal
          testSet core M buffer j omega) ^ 2) =
        fun omega =>
          ∑ N ∈ testSet j, ∑ N' ∈ testSet j,
            (trackBThresholdPairExceedanceEvent core M buffer j N N').indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact trackBThresholdExceedanceCountReal_sq_eq_sum_pair_indicator
          testSet core M buffer j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun N hN => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun N' hN' => ?_
      exact
        MeasureTheory.integral_indicator_one
          (measurableSet_trackBThresholdPairExceedanceEvent
            core M buffer hmeas j N N')
    · intro N' hN'
      exact
        (integrable_const (1 : ℝ)).indicator
          (measurableSet_trackBThresholdPairExceedanceEvent
            core M buffer hmeas j N N')
  · intro N hN
    refine integrable_finsetSum (testSet j) ?_
    intro N' hN'
    exact
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_trackBThresholdPairExceedanceEvent
          core M buffer hmeas j N N')


theorem integrable_centered_square_of_integrable_sq
    (D : Omega → ℝ)
    (hD_int : Integrable D mu)
    (hD2_int : Integrable (fun omega => D omega ^ 2) mu) :
    Integrable
      (fun omega => (D omega - ∫ omega', D omega' ∂mu) ^ 2)
      mu := by
  let m : ℝ := ∫ omega, D omega ∂mu
  have hmajor_int :
      Integrable (fun omega => 2 * (D omega ^ 2 + m ^ 2)) mu := by
    exact (hD2_int.add (integrable_const (m ^ 2))).const_mul 2
  refine Integrable.mono' hmajor_int ?_ ?_
  · exact
      (((hD_int.sub (integrable_const m)).aemeasurable.pow_const 2).aestronglyMeasurable)
  · filter_upwards [] with omega
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (D omega - m) ^ 2)]
    nlinarith [sq_nonneg (D omega - m), sq_nonneg (D omega + m)]



structure TrackBThresholdTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  core : Omega → ℕ → ℕ → ℝ
  remainder : Omega → ℕ → ℕ → ℝ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  tailLower : ℕ → ℕ → ℝ
  pairUpper : ℕ → ℕ → ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  absorb :
    ∀ omega j N, N ∈ testSet j →
      M j + buffer j ≤ core omega j N →
      -buffer j ≤ remainder omega j N →
      M j ≤ normSum omega N
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  exceedance_measurable :
    ∀ j N, MeasurableSet
      (trackBThresholdExceedanceEvent core M buffer j N)
  countMean_le_tailLower_sum :
    ∀ j,
      countMean j ≤
        ∑ N ∈ testSet j, tailLower j N
  pairUpper_sum_le_countRawSecond :
    ∀ j,
      (∑ N ∈ testSet j, ∑ N' ∈ testSet j, pairUpper j N N')
        ≤ countRawSecond j
  tailLower_le_prob :
    ∀ (j N : ℕ), N ∈ testSet j →
      tailLower j N ≤
        mu.real (trackBThresholdExceedanceEvent core M buffer j N)
  pair_prob_le_pairUpper :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j →
      mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N')
        ≤ pairUpper j N N'
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany testSet core remainder M buffer r j) ≤
        failOverlap j



noncomputable def trackBThresholdAbundanceCertificate_of_tailProbability
    (h : TrackBThresholdTailProbabilityCertificate) :
    TrackBThresholdAbundanceCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  core := h.core
  remainder := h.remainder
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  countMean := h.countMean
  countSecond := fun j => 4 * h.countRawSecond j
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  absorb := h.absorb
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  count_centered_second_integrable := by
    intro j
    let D : Omega → ℝ :=
      trackBThresholdExceedanceCountReal h.testSet h.core h.M h.buffer j
    exact
      integrable_centered_square_of_integrable_sq
        (D := D)
        (integrable_trackBThresholdExceedanceCountReal
          h.testSet h.core h.M h.buffer h.exceedance_measurable j)
        (integrable_trackBThresholdExceedanceCountReal_sq
          h.testSet h.core h.M h.buffer h.exceedance_measurable j)
  count_mean_lower := by
    intro j
    calc
      h.countMean j
          ≤ ∑ N ∈ h.testSet j, h.tailLower j N :=
            h.countMean_le_tailLower_sum j
      _ ≤
          ∑ N ∈ h.testSet j,
            mu.real
              (trackBThresholdExceedanceEvent h.core h.M h.buffer j N) := by
            refine Finset.sum_le_sum fun N hN => ?_
            exact h.tailLower_le_prob j N hN
      _ =
          ∫ omega,
            trackBThresholdExceedanceCountReal
              h.testSet h.core h.M h.buffer j omega ∂mu := by
            exact
              (integral_trackBThresholdExceedanceCountReal
                h.testSet h.core h.M h.buffer h.exceedance_measurable j).symm
  count_centered_second_upper := by
    intro j
    let D : Omega → ℝ :=
      trackBThresholdExceedanceCountReal h.testSet h.core h.M h.buffer j
    have hraw :
        (∫ omega, D omega ^ 2 ∂mu) ≤ h.countRawSecond j := by
      calc
        (∫ omega, D omega ^ 2 ∂mu)
            =
            ∑ N ∈ h.testSet j, ∑ N' ∈ h.testSet j,
              mu.real
                (trackBThresholdPairExceedanceEvent
                  h.core h.M h.buffer j N N') :=
              integral_trackBThresholdExceedanceCountReal_sq
                h.testSet h.core h.M h.buffer h.exceedance_measurable j
        _ ≤
            ∑ N ∈ h.testSet j, ∑ N' ∈ h.testSet j,
              h.pairUpper j N N' := by
              refine Finset.sum_le_sum fun N hN => ?_
              refine Finset.sum_le_sum fun N' hN' => ?_
              exact h.pair_prob_le_pairUpper j N N' hN hN'
        _ ≤ h.countRawSecond j :=
              h.pairUpper_sum_le_countRawSecond j
    calc
      (∫ omega,
          (D omega - ∫ omega', D omega' ∂mu) ^ 2 ∂mu)
          ≤ 4 * ∫ omega, D omega ^ 2 ∂mu :=
            centered_second_le_four_raw_second
              (D := D)
              (integrable_trackBThresholdExceedanceCountReal
                h.testSet h.core h.M h.buffer h.exceedance_measurable j)
              (integrable_trackBThresholdExceedanceCountReal_sq
                h.testSet h.core h.M h.buffer h.exceedance_measurable j)
      _ ≤ 4 * h.countRawSecond j := by
            exact mul_le_mul_of_nonneg_left hraw (by norm_num : (0 : ℝ) ≤ 4)
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := h.prob_overlap_many





structure TrackBThresholdUniformTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  core : Omega → ℕ → ℕ → ℝ
  remainder : Omega → ℕ → ℕ → ℝ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  absorb :
    ∀ omega j N, N ∈ testSet j →
      M j + buffer j ≤ core omega j N →
      -buffer j ≤ remainder omega j N →
      M j ≤ normSum omega N
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  exceedance_measurable :
    ∀ j N, MeasurableSet
      (trackBThresholdExceedanceEvent core M buffer j N)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _N ∈ testSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ N ∈ testSet j, ∑ N' ∈ testSet j,
        if N = N' then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ (j N : ℕ), N ∈ testSet j →
      beta j ≤
        mu.real (trackBThresholdExceedanceEvent core M buffer j N)
  tail_prob_le_tailUpper :
    ∀ (j N : ℕ), N ∈ testSet j →
      mu.real (trackBThresholdExceedanceEvent core M buffer j N)
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j → N ≠ N' →
      mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N')
        ≤ pairUpper j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany testSet core remainder M buffer r j) ≤
        failOverlap j


noncomputable def trackBThresholdTailProbabilityCertificate_of_uniform
    (h : TrackBThresholdUniformTailProbabilityCertificate) :
    TrackBThresholdTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  core := h.core
  remainder := h.remainder
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  tailLower := fun j _N => h.beta j
  pairUpper := fun j N N' =>
    if N = N' then h.tailUpper j else h.pairUpper j
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  absorb := h.absorb
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  exceedance_measurable := h.exceedance_measurable
  countMean_le_tailLower_sum := h.countMean_le_beta_sum
  pairUpper_sum_le_countRawSecond := h.pairBudget_le_countRawSecond
  tailLower_le_prob := h.beta_le_tail_prob
  pair_prob_le_pairUpper := by
    intro j N N' hN hN'
    by_cases hEq : N = N'
    · subst N'
      have hsubset :
          trackBThresholdPairExceedanceEvent h.core h.M h.buffer j N N ⊆
            trackBThresholdExceedanceEvent h.core h.M h.buffer j N := by
        intro omega homega
        exact homega.1
      have hdiag :
          mu.real
              (trackBThresholdPairExceedanceEvent h.core h.M h.buffer j N N)
            ≤
          mu.real
              (trackBThresholdExceedanceEvent h.core h.M h.buffer j N) :=
        measureReal_mono hsubset
      simpa using hdiag.trans (h.tail_prob_le_tailUpper j N hN)
    · simpa [hEq] using h.offdiag_pair_prob_le_pairUpper j N N' hN hN' hEq
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := h.prob_overlap_many






structure TrackBThresholdUniformCovarianceTailCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  core : Omega → ℕ → ℕ → ℝ
  remainder : Omega → ℕ → ℕ → ℝ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairCovUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  absorb :
    ∀ omega j N, N ∈ testSet j →
      M j + buffer j ≤ core omega j N →
      -buffer j ≤ remainder omega j N →
      M j ≤ normSum omega N
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  exceedance_measurable :
    ∀ j N, MeasurableSet
      (trackBThresholdExceedanceEvent core M buffer j N)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _N ∈ testSet j, beta j
  covarianceBudget_le_countSecond :
    ∀ j,
      (∑ N ∈ testSet j, ∑ N' ∈ testSet j,
        if N = N' then tailUpper j else pairCovUpper j)
        ≤ countSecond j
  beta_le_tail_prob :
    ∀ (j N : ℕ), N ∈ testSet j →
      beta j ≤
        mu.real (trackBThresholdExceedanceEvent core M buffer j N)
  tail_prob_le_tailUpper :
    ∀ (j N : ℕ), N ∈ testSet j →
      mu.real (trackBThresholdExceedanceEvent core M buffer j N)
        ≤ tailUpper j
  offdiag_pair_cov_le_pairCovUpper :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j → N ≠ N' →
      mu.real (trackBThresholdPairExceedanceEvent core M buffer j N N') -
          mu.real (trackBThresholdExceedanceEvent core M buffer j N) *
            mu.real (trackBThresholdExceedanceEvent core M buffer j N')
        ≤ pairCovUpper j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany testSet core remainder M buffer r j) ≤
        failOverlap j



noncomputable def trackBThresholdAbundanceCertificate_of_covarianceTail
    (h : TrackBThresholdUniformCovarianceTailCertificate) :
    TrackBThresholdAbundanceCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  core := h.core
  remainder := h.remainder
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  countMean := h.countMean
  countSecond := h.countSecond
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  absorb := h.absorb
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  count_centered_second_integrable := by
    intro j
    let D : Omega → ℝ :=
      trackBThresholdExceedanceCountReal h.testSet h.core h.M h.buffer j
    exact
      integrable_centered_square_of_integrable_sq
        (D := D)
        (integrable_trackBThresholdExceedanceCountReal
          h.testSet h.core h.M h.buffer h.exceedance_measurable j)
        (integrable_trackBThresholdExceedanceCountReal_sq
          h.testSet h.core h.M h.buffer h.exceedance_measurable j)
  count_mean_lower := by
    intro j
    calc
      h.countMean j
          ≤ ∑ N ∈ h.testSet j, h.beta j :=
            h.countMean_le_beta_sum j
      _ ≤
          ∑ N ∈ h.testSet j,
            mu.real
              (trackBThresholdExceedanceEvent h.core h.M h.buffer j N) := by
            refine Finset.sum_le_sum fun N hN => ?_
            exact h.beta_le_tail_prob j N hN
      _ =
          ∫ omega,
            trackBThresholdExceedanceCountReal
              h.testSet h.core h.M h.buffer j omega ∂mu := by
            exact
              (integral_trackBThresholdExceedanceCountReal
                h.testSet h.core h.M h.buffer h.exceedance_measurable j).symm
  count_centered_second_upper := by
    intro j
    let D : Omega → ℝ :=
      trackBThresholdExceedanceCountReal h.testSet h.core h.M h.buffer j
    let I : ℕ → Omega → ℝ :=
      fun N => trackBThresholdExceedanceIndicator h.core h.M h.buffer j N
    have hDae : AEMeasurable D mu :=
      (integrable_trackBThresholdExceedanceCountReal
        h.testSet h.core h.M h.buffer h.exceedance_measurable j).aemeasurable
    calc
      (∫ omega, (D omega - ∫ omega', D omega' ∂mu) ^ 2 ∂mu)
          =
          Var[D; mu] := by
            exact (ProbabilityTheory.variance_eq_integral hDae).symm
      _ =
          Var[(fun omega => ∑ N ∈ h.testSet j, I N omega); mu] := by
            congr 1
            funext omega
            exact
              trackBThresholdExceedanceCountReal_eq_sum_indicator
                h.testSet h.core h.M h.buffer j omega
      _ =
          ∑ N ∈ h.testSet j, ∑ N' ∈ h.testSet j,
            cov[I N, I N'; mu] := by
            exact
              ProbabilityTheory.variance_fun_sum'
                (μ := mu) (s := h.testSet j) (X := I)
                (fun N hN =>
                  memLp_trackBThresholdExceedanceIndicator
                    h.core h.M h.buffer h.exceedance_measurable j N)
      _ ≤
          ∑ N ∈ h.testSet j, ∑ N' ∈ h.testSet j,
            if N = N' then h.tailUpper j else h.pairCovUpper j := by
            refine Finset.sum_le_sum fun N hN => ?_
            refine Finset.sum_le_sum fun N' hN' => ?_
            by_cases hEq : N = N'
            · subst N'
              simpa using
                covariance_trackBThresholdExceedanceIndicator_self_le
                  h.core h.M h.buffer h.exceedance_measurable j N
                  (h.tailUpper j) (h.tail_prob_le_tailUpper j N hN)
            · simpa [hEq] using
                covariance_trackBThresholdExceedanceIndicator_le_of_pairCov
                  h.core h.M h.buffer h.exceedance_measurable j N N'
                  (h.pairCovUpper j)
                  (h.offdiag_pair_cov_le_pairCovUpper j N N' hN hN' hEq)
      _ ≤ h.countSecond j := h.covarianceBudget_le_countSecond j
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := h.prob_overlap_many


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperInverseEulerMoment.lean.
section

open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520















noncomputable def harperInverseEulerPrimeMoment (p : ℕ) (u : ℝ) : ℝ :=
  ∫ b, (harperCoordinateFactor p u b)⁻¹ ∂coin

theorem harperCoordinateFactor_pos
    {p : ℕ} (hp : p.Prime) (u : ℝ) (b : Bool) :
    0 < harperCoordinateFactor p u b := by
  unfold harperCoordinateFactor
  exact harperEulerFactor_pos (fun _ ↦ b) hp u


theorem harperInverseEulerPrimeMoment_pos
    {p : ℕ} (hp : p.Prime) (u : ℝ) :
    0 < harperInverseEulerPrimeMoment p u := by
  unfold harperInverseEulerPrimeMoment
  rw [integral_coin_bool]
  exact div_pos
    (add_pos (inv_pos.mpr (harperCoordinateFactor_pos hp u false))
      (inv_pos.mpr (harperCoordinateFactor_pos hp u true)))
    (by norm_num)














noncomputable def harperInverseEulerBlockProduct
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (u : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∏ p ∈ S, (harperCoordinateFactor p.1 u (eta p))⁻¹



noncomputable def harperInverseEulerPrimeExponent (p : ℕ) (u : ℝ) : ℝ :=
  (1 + 2 * Real.cos (2 * (u * Real.log (p : ℝ)))) / (p : ℝ) +
    16 * (p : ℝ)⁻¹ ^ 2







theorem sum_harperScheduledPrimeBlock_inv_sq_le
    (y j : ℕ) :
    (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ ^ 2) ≤
      (harperBlockEndpoint j : ℝ)⁻¹ *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hpBlock
  have hApos : (0 : ℝ) < harperBlockEndpoint j := by
    exact_mod_cast harperBlockEndpoint_pos j
  have hpPos : (0 : ℝ) < p.1 := by
    exact_mod_cast (show 0 < p.1 by
      have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpBlock
      omega)
  have hAp : (harperBlockEndpoint j : ℝ) ≤ p.1 := by
    exact_mod_cast ((mem_harperScheduledPrimeBlock p).mp hpBlock).1.le
  have hinv : (p.1 : ℝ)⁻¹ ≤ (harperBlockEndpoint j : ℝ)⁻¹ :=
    inv_anti₀ hApos hAp
  calc
    (p.1 : ℝ)⁻¹ ^ 2 = (p.1 : ℝ)⁻¹ * (p.1 : ℝ)⁻¹ := by ring
    _ ≤ (harperBlockEndpoint j : ℝ)⁻¹ * (p.1 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hpPos.le)



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPrimeBlockMeanAsymptotic.lean.
section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520












noncomputable def harperScheduledDiagonalCorrection
    (y j : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    (1 + Real.cos (2 * (t * Real.log (p.1 : ℝ)))) /
      ((p.1 : ℝ) * (p.1 + 1))

theorem harperScheduledDiagonalCorrection_nonneg
    (y j : ℕ) (t : ℝ) :
    0 ≤ harperScheduledDiagonalCorrection y j t := by
  unfold harperScheduledDiagonalCorrection
  exact Finset.sum_nonneg fun p hp ↦
    harperDiagonalCorrection_nonneg (by
      have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
      omega) t







noncomputable def harperScheduledTrueLogBlockMean
    (y j : ℕ) (t : ℝ) : ℝ :=
  ∫ eta, harperLogBlockSum y (harperScheduledPrimeBlock y j) t eta
    ∂harperTiltedCubeLaw y t




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperCDFProduct.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520













theorem measureReal_Ioc_eq_cdf_sub
    (rho : Measure ℝ) [IsProbabilityMeasure rho]
    {a b : ℝ} (hab : a ≤ b) :
    rho.real (Ioc a b) = cdf rho b - cdf rho a := by
  rw [← Set.Iic_sdiff_Iic,
    measureReal_diff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic,
    cdf_eq_real, cdf_eq_real]


theorem abs_measureReal_Ioc_sub_le_two_mul_cdfDistance
    (rho nu : Measure ℝ)
    [IsProbabilityMeasure rho] [IsProbabilityMeasure nu]
    {a b : ℝ} (hab : a ≤ b) :
    |rho.real (Ioc a b) - nu.real (Ioc a b)| ≤
      2 * harperCDFDistance rho nu := by
  have hone : ∀ x : ℝ, |cdf rho x - cdf nu x| ≤ (1 : ℝ) := by
    intro x
    rw [abs_le]
    constructor <;>
      linarith [cdf_nonneg rho x, cdf_le_one rho x,
        cdf_nonneg nu x, cdf_le_one nu x]
  have hb := abs_sub_le_harperKolmogorovDistance hone b
  have ha := abs_sub_le_harperKolmogorovDistance hone a
  rw [measureReal_Ioc_eq_cdf_sub rho hab,
    measureReal_Ioc_eq_cdf_sub nu hab]
  have hrearrange :
      (cdf rho b - cdf rho a) - (cdf nu b - cdf nu a) =
        (cdf rho b - cdf nu b) - (cdf rho a - cdf nu a) := by
    ring
  rw [hrearrange]
  calc
    |(cdf rho b - cdf nu b) - (cdf rho a - cdf nu a)| ≤
        |cdf rho b - cdf nu b| + |cdf rho a - cdf nu a| :=
      abs_sub _ _
    _ ≤ harperCDFDistance rho nu + harperCDFDistance rho nu :=
      (add_le_add) hb ha
    _ = 2 * harperCDFDistance rho nu := by ring




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFejer.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform Interval Real

namespace Erdos
namespace Problem520










noncomputable def harperFejerTriangle (t : ℝ) : ℝ :=
  max (1 - |t|) 0


noncomputable def harperFejerFourierProfile (ξ : ℝ) : ℂ :=
  (harperFejerTriangle (2 * Real.pi * ξ) : ℝ)


noncomputable def harperFejerDensity (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.sinc (x / 2) ^ 2

theorem continuous_harperFejerTriangle : Continuous harperFejerTriangle := by
  unfold harperFejerTriangle
  fun_prop

@[simp] theorem harperFejerTriangle_neg (t : ℝ) :
    harperFejerTriangle (-t) = harperFejerTriangle t := by
  simp [harperFejerTriangle]

theorem harperFejerTriangle_nonneg (t : ℝ) :
    0 ≤ harperFejerTriangle t := by
  unfold harperFejerTriangle
  exact le_max_right _ _

theorem harperFejerTriangle_le_one (t : ℝ) :
    harperFejerTriangle t ≤ 1 := by
  unfold harperFejerTriangle
  exact max_le (by linarith [abs_nonneg t]) zero_le_one

theorem continuous_harperFejerFourierProfile :
    Continuous harperFejerFourierProfile := by
  unfold harperFejerFourierProfile
  exact Complex.continuous_ofReal.comp
    (continuous_harperFejerTriangle.comp (by fun_prop))

theorem continuous_harperFejerDensity : Continuous harperFejerDensity := by
  unfold harperFejerDensity
  fun_prop

theorem harperFejerDensity_nonneg (x : ℝ) :
    0 ≤ harperFejerDensity x := by
  unfold harperFejerDensity
  positivity

@[simp] theorem harperFejerDensity_zero :
    harperFejerDensity 0 = (2 * Real.pi)⁻¹ := by
  simp [harperFejerDensity]

theorem harperFejerDensity_eq_one_sub_cos
    {x : ℝ} (hx : x ≠ 0) :
    harperFejerDensity x = (1 - Real.cos x) / (Real.pi * x ^ 2) := by
  rw [harperFejerDensity, Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num))]
  have hcos := Real.cos_two_mul_eq_one_sub (x / 2)
  have htwo : 2 * (x / 2) = x := by ring
  rw [htwo] at hcos
  have hsin : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    linarith
  rw [hsin]
  field_simp

theorem abs_sinc_half_le_two_div_abs
    {x : ℝ} (hx : x ≠ 0) :
    |Real.sinc (x / 2)| ≤ 2 / |x| := by
  rw [Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num)), abs_div,
    abs_div]
  norm_num
  have hsin : |Real.sin (x / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hxabs : 0 < |x| := abs_pos.mpr hx
  calc
    |Real.sin (x / 2)| / (|x| / 2) ≤ 1 / (|x| / 2) := by
      gcongr
    _ = 2 / |x| := by field_simp


theorem harperFejerDensity_le_cauchy (x : ℝ) :
    harperFejerDensity x ≤ 8 * (1 + x ^ 2)⁻¹ := by
  by_cases hx : |x| ≤ 1
  · have hsinc := Real.abs_sinc_le_one (x / 2)
    have hsincSq : Real.sinc (x / 2) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hsinc
    have hcoef : (2 * Real.pi)⁻¹ ≤ 1 := by
      rw [inv_le_one₀]
      · nlinarith [Real.pi_gt_three]
      · positivity
    have hdens : harperFejerDensity x ≤ 1 := by
      unfold harperFejerDensity
      calc
        (2 * Real.pi)⁻¹ * Real.sinc (x / 2) ^ 2 ≤ 1 * 1 := by
          gcongr
        _ = 1 := by ring
    have hxSq : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hx
    have hden : 0 < 1 + x ^ 2 := by positivity
    rw [le_mul_inv_iff₀ hden]
    nlinarith
  · have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp at hx
    have hxabs : 1 < |x| := lt_of_not_ge hx
    have hsinc := abs_sinc_half_le_two_div_abs hx0
    have hsincSq : Real.sinc (x / 2) ^ 2 ≤ (2 / |x|) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _)
        (div_nonneg (by norm_num) (abs_nonneg x))).2 hsinc
    have hcoef : (2 * Real.pi)⁻¹ ≤ 1 := by
      rw [inv_le_one₀]
      · nlinarith [Real.pi_gt_three]
      · positivity
    have hxSq : 1 < x ^ 2 := by nlinarith [sq_abs x]
    have hxSqPos : 0 < x ^ 2 := by positivity
    have hden : 0 < 1 + x ^ 2 := by positivity
    have hdens : harperFejerDensity x ≤ 4 / x ^ 2 := by
      unfold harperFejerDensity
      calc
        (2 * Real.pi)⁻¹ * Real.sinc (x / 2) ^ 2 ≤
            1 * (2 / |x|) ^ 2 := by gcongr
        _ = 4 / x ^ 2 := by
          rw [div_pow, sq_abs]
          norm_num
    rw [le_mul_inv_iff₀ hden]
    calc
      harperFejerDensity x * (1 + x ^ 2) ≤
          (4 / x ^ 2) * (1 + x ^ 2) := by gcongr
      _ ≤ 8 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hxSqPos]
        nlinarith

theorem integrable_harperFejerDensity : Integrable harperFejerDensity := by
  refine (integrable_inv_one_add_sq.const_mul 8).mono'
    continuous_harperFejerDensity.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (harperFejerDensity_nonneg x)]
  exact harperFejerDensity_le_cauchy x

theorem support_harperFejerFourierProfile_subset :
    Function.support harperFejerFourierProfile ⊆
      Icc (-(2 * Real.pi)⁻¹) ((2 * Real.pi)⁻¹) := by
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hpa : (2 * Real.pi) * a = 1 := by
    dsimp [a]
    exact mul_inv_cancel₀ hp.ne'
  intro x hx
  by_contra hmem
  simp only [Set.mem_Icc, not_and_or, not_le] at hmem
  have habsx : a < |x| := by
    rcases hmem with hleft | hright
    · have hxneg : x < 0 := hleft.trans (neg_lt_zero.mpr ha)
      rw [abs_of_neg hxneg]
      linarith
    · have hxpos : 0 < x := ha.trans hright
      rw [abs_of_pos hxpos]
      exact hright
  have hmul : 1 < |2 * Real.pi * x| := by
    have h := mul_lt_mul_of_pos_left habsx hp
    rw [hpa] at h
    simpa [abs_mul, abs_of_pos hp] using h
  unfold harperFejerFourierProfile harperFejerTriangle at hx
  norm_cast at hx
  have : max (1 - |2 * Real.pi * x|) 0 = 0 :=
    max_eq_right (by linarith)
  exact hx (by simpa [this])

theorem integrable_harperFejerFourierProfile :
    Integrable harperFejerFourierProfile := by
  let a : ℝ := (2 * Real.pi)⁻¹
  have hsupp : Function.support harperFejerFourierProfile ⊆
      Icc (-a) a := by
    simpa [a] using support_harperFejerFourierProfile_subset
  have hOn := continuous_harperFejerFourierProfile.continuousOn.integrableOn_compact
    (μ := volume)
    (isCompact_Icc : IsCompact (Icc (-a) a))
  have hInd := hOn.integrable_indicator measurableSet_Icc
  have heq : (Icc (-a) a).indicator harperFejerFourierProfile =
      harperFejerFourierProfile := by
    funext x
    by_cases hx : x ∈ Icc (-a) a
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_contra hne
      exact hx (hsupp (fun h ↦ hne h.symm))
  rw [heq] at hInd
  exact hInd



theorem harperFejerFourierProfile_eq_left
    {x : ℝ} (hx : x ∈ Icc (-(2 * Real.pi)⁻¹) 0) :
    harperFejerFourierProfile x =
      ((1 + (2 * Real.pi) * x : ℝ) : ℂ) := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hpa : (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 :=
    mul_inv_cancel₀ hp.ne'
  have hnonpos : (2 * Real.pi) * x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp.le hx.2
  have hlower : -1 ≤ (2 * Real.pi) * x := by
    have h := mul_le_mul_of_nonneg_left hx.1 hp.le
    rw [mul_neg, hpa] at h
    exact h
  unfold harperFejerFourierProfile harperFejerTriangle
  rw [abs_of_nonpos hnonpos, max_eq_left (by linarith)]
  norm_num

theorem harperFejerFourierProfile_eq_right
    {x : ℝ} (hx : x ∈ Icc 0 ((2 * Real.pi)⁻¹)) :
    harperFejerFourierProfile x =
      ((1 - (2 * Real.pi) * x : ℝ) : ℂ) := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hpa : (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 :=
    mul_inv_cancel₀ hp.ne'
  have hnonneg : 0 ≤ (2 * Real.pi) * x :=
    mul_nonneg hp.le hx.1
  have hupper : (2 * Real.pi) * x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx.2 hp.le
    rw [hpa] at h
    exact h
  unfold harperFejerFourierProfile harperFejerTriangle
  rw [abs_of_nonneg hnonneg, max_eq_left (by linarith)]

private theorem hasDerivAt_cexp_mul_affine_primitive
    (A B C : ℂ) (hC : C ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦
        Complex.exp (C * (y : ℂ)) *
          ((A + B * (y : ℂ)) / C - B / C ^ 2))
      (Complex.exp (C * (x : ℂ)) * (A + B * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ C * (y : ℂ)) C x := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id (x : ℂ)).const_mul C).comp_ofReal)
  have hexp : HasDerivAt
      (fun y : ℝ ↦ Complex.exp (C * (y : ℂ)))
      (Complex.exp (C * (x : ℂ)) * C) x :=
    (Complex.hasDerivAt_exp _).comp x hlin
  have hBy : HasDerivAt (fun y : ℝ ↦ B * (y : ℂ)) B x := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id (x : ℂ)).const_mul B).comp_ofReal)
  have hq : HasDerivAt
      (fun y : ℝ ↦ (A + B * (y : ℂ)) / C - B / C ^ 2)
      (B / C) x := by
    exact ((hBy.const_add A).div_const C).sub_const (B / C ^ 2)
  convert hexp.mul hq using 1
  field_simp
  ring

private theorem intervalIntegral_affine_mul_cexp
    (A B C : ℂ) (hC : C ≠ 0) (l u : ℝ) :
    (∫ x in l..u,
        (A + B * (x : ℂ)) * Complex.exp (C * (x : ℂ))) =
      Complex.exp (C * (u : ℂ)) *
          ((A + B * (u : ℂ)) / C - B / C ^ 2) -
        Complex.exp (C * (l : ℂ)) *
          ((A + B * (l : ℂ)) / C - B / C ^ 2) := by
  let P : ℝ → ℂ := fun y ↦
    Complex.exp (C * (y : ℂ)) *
      ((A + B * (y : ℂ)) / C - B / C ^ 2)
  have hP (x : ℝ) : HasDerivAt P
      (Complex.exp (C * (x : ℂ)) * (A + B * (x : ℂ))) x := by
    exact hasDerivAt_cexp_mul_affine_primitive A B C hC x
  have hderiv : deriv P =
      fun x : ℝ ↦ Complex.exp (C * (x : ℂ)) * (A + B * (x : ℂ)) :=
    funext fun x ↦ (hP x).deriv
  calc
    (∫ x in l..u,
        (A + B * (x : ℂ)) * Complex.exp (C * (x : ℂ))) =
        ∫ x in l..u,
          Complex.exp (C * (x : ℂ)) * (A + B * (x : ℂ)) := by
      congr 1 with x
      ring
    _ = P u - P l := by
      exact intervalIntegral.integral_deriv_eq_sub' P hderiv
        (fun x _ ↦ (hP x).differentiableAt) (by fun_prop)
    _ = _ := rfl

private theorem intervalIntegral_affine
    (A B : ℂ) (l u : ℝ) :
    (∫ x in l..u, A + B * (x : ℂ)) =
      (A * (u : ℂ) + B * (u : ℂ) ^ 2 / 2) -
        (A * (l : ℂ) + B * (l : ℂ) ^ 2 / 2) := by
  let P : ℝ → ℂ := fun y ↦
    A * (y : ℂ) + B * (y : ℂ) ^ 2 / 2
  have hP (x : ℝ) : HasDerivAt P (A + B * (x : ℂ)) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
      (hasDerivAt_id (x : ℂ)).comp_ofReal
    convert (hid.const_mul A).add ((hid.pow 2).const_mul (B / 2)) using 1
    · funext y
      simp [P]
      ring
    · ring
  have hderiv : deriv P = fun x : ℝ ↦ A + B * (x : ℂ) :=
    funext fun x ↦ (hP x).deriv
  calc
    (∫ x in l..u, A + B * (x : ℂ)) = P u - P l := by
      exact intervalIntegral.integral_deriv_eq_sub' P hderiv
        (fun x _ ↦ (hP x).differentiableAt) (by fun_prop)
    _ = _ := rfl

private theorem intervalIntegral_harperFejerFourierProfile_eq_inv_two_pi :
    (∫ ξ in (-(2 * Real.pi)⁻¹)..((2 * Real.pi)⁻¹),
      harperFejerFourierProfile ξ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
  let p : ℝ := 2 * Real.pi
  let a : ℝ := p⁻¹
  have hp : 0 < p := by dsimp [p]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hsplit :
      (∫ ξ in (-a)..0, harperFejerFourierProfile ξ) +
          ∫ ξ in 0..a, harperFejerFourierProfile ξ =
        ∫ ξ in (-a)..a, harperFejerFourierProfile ξ := by
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_harperFejerFourierProfile.intervalIntegrable _ _)
      (continuous_harperFejerFourierProfile.intervalIntegrable _ _)
  rw [← hsplit]
  have hleft :
      (∫ ξ in (-a)..0, harperFejerFourierProfile ξ) =
        ∫ ξ in (-a)..0, ((1 + p * ξ : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξa : ξ ∈ Icc (-a) 0 := by
      simpa [uIcc_of_le (neg_nonpos.mpr ha.le)] using hξ
    simpa [p, a] using harperFejerFourierProfile_eq_left hξa
  have hright :
      (∫ ξ in 0..a, harperFejerFourierProfile ξ) =
        ∫ ξ in 0..a, ((1 - p * ξ : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξa : ξ ∈ Icc 0 a := by
      simpa [uIcc_of_le ha.le] using hξ
    simpa [p, a] using harperFejerFourierProfile_eq_right hξa
  rw [hleft, hright]
  simp_rw [show ∀ ξ : ℝ, ((1 + p * ξ : ℝ) : ℂ) =
      1 + (p : ℂ) * (ξ : ℂ) by intro ξ; norm_cast,
    show ∀ ξ : ℝ, ((1 - p * ξ : ℝ) : ℂ) =
      1 + (-(p : ℂ)) * (ξ : ℂ) by intro ξ; push_cast; ring]
  rw [intervalIntegral_affine, intervalIntegral_affine]
  dsimp [a]
  push_cast
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hp.ne', hp0]
  dsimp [p]
  push_cast
  ring

private theorem harperFejerFourierInv_eq_interval (x : ℝ) :
    FourierTransformInv.fourierInv harperFejerFourierProfile x =
      ∫ ξ in (-(2 * Real.pi)⁻¹)..((2 * Real.pi)⁻¹),
        Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
          harperFejerFourierProfile ξ := by
  rw [Real.fourierInv_eq']
  simp only [smul_eq_mul]
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
      harperFejerFourierProfile ξ
  change (∫ ξ, f ξ) = ∫ ξ in (-a)..a, f ξ
  have hind : (Icc (-a) a).indicator f = f := by
    funext ξ
    by_cases hξ : ξ ∈ Icc (-a) a
    · rw [Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem hξ]
      have hprof : harperFejerFourierProfile ξ = 0 := by
        by_contra hne
        have hs : ξ ∈ Function.support harperFejerFourierProfile := by
          exact hne
        exact hξ (by
          simpa [a] using support_harperFejerFourierProfile_subset hs)
      simp [f, hprof]
  calc
    (∫ ξ, f ξ) = ∫ ξ in Icc (-a) a, f ξ := by
      rw [← integral_indicator measurableSet_Icc, hind]
    _ = ∫ ξ in (-a)..a, f ξ := by
      rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),
        ← integral_Icc_eq_integral_Ioc]

theorem harperFejerFourierInv_eq_density (x : ℝ) :
    FourierTransformInv.fourierInv harperFejerFourierProfile x =
      (harperFejerDensity x : ℂ) := by
  by_cases hx : x = 0
  · subst x
    rw [harperFejerFourierInv_eq_interval]
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
    rw [intervalIntegral_harperFejerFourierProfile_eq_inv_two_pi]
    simp [harperFejerDensity_zero]
  · rw [harperFejerFourierInv_eq_interval]
    let p : ℝ := 2 * Real.pi
    let a : ℝ := p⁻¹
    let C : ℂ := ((p * x : ℝ) : ℂ) * Complex.I
    let f : ℝ → ℂ := fun ξ ↦
      Complex.exp (((p * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
        harperFejerFourierProfile ξ
    have hp : 0 < p := by dsimp [p]; positivity
    have ha : 0 < a := by dsimp [a]; positivity
    have hinner (y : ℝ) : inner ℝ y x = y * x := by
      change x * y = y * x
      ring
    have hC : C ≠ 0 := by
      dsimp [C]
      apply mul_ne_zero
      · exact_mod_cast (mul_ne_zero hp.ne' hx)
      · exact Complex.I_ne_zero
    change (∫ ξ in (-a)..a, f ξ) = (harperFejerDensity x : ℂ)
    have hfcont : Continuous f := by
      unfold f
      apply Continuous.mul
      · simp_rw [hinner]
        fun_prop
      · exact continuous_harperFejerFourierProfile
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable (-a) 0)
      (hfcont.intervalIntegrable 0 a)]
    have hleft :
        (∫ ξ in (-a)..0, f ξ) =
          ∫ ξ in (-a)..0,
            (1 + (p : ℂ) * (ξ : ℂ)) *
              Complex.exp (C * (ξ : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro ξ hξ
      have hξa : ξ ∈ Icc (-a) 0 := by
        simpa [uIcc_of_le (neg_nonpos.mpr ha.le)] using hξ
      have hprof : harperFejerFourierProfile ξ =
          ((1 + p * ξ : ℝ) : ℂ) := by
        simpa [p, a] using harperFejerFourierProfile_eq_left (by
          simpa [p, a] using hξa)
      have harg : (((p * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) =
          C * (ξ : ℂ) := by
        rw [hinner]
        dsimp [C]
        push_cast
        ring
      change Complex.exp (((p * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
        harperFejerFourierProfile ξ = _
      rw [hprof, harg]
      push_cast
      ring
    have hright :
        (∫ ξ in 0..a, f ξ) =
          ∫ ξ in 0..a,
            (1 + (-(p : ℂ)) * (ξ : ℂ)) *
              Complex.exp (C * (ξ : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro ξ hξ
      have hξa : ξ ∈ Icc 0 a := by
        simpa [uIcc_of_le ha.le] using hξ
      have hprof : harperFejerFourierProfile ξ =
          ((1 - p * ξ : ℝ) : ℂ) := by
        simpa [p, a] using harperFejerFourierProfile_eq_right (by
          simpa [p, a] using hξa)
      have harg : (((p * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) =
          C * (ξ : ℂ) := by
        rw [hinner]
        dsimp [C]
        push_cast
        ring
      change Complex.exp (((p * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
        harperFejerFourierProfile ξ = _
      rw [hprof, harg]
      push_cast
      ring
    have hpa : p * a = 1 := by
      dsimp [a]
      exact mul_inv_cancel₀ hp.ne'
    have hpaC : (p : ℂ) * (a : ℂ) = 1 := by
      exact_mod_cast hpa
    have hCa : C * (a : ℂ) = (x : ℂ) * Complex.I := by
      dsimp [C]
      push_cast
      calc
        ((p : ℂ) * (x : ℂ)) * Complex.I * (a : ℂ) =
            ((p : ℂ) * (a : ℂ)) * (x : ℂ) * Complex.I := by ring
        _ = (x : ℂ) * Complex.I := by rw [hpaC]; ring
    have hCnegA' : C * -(a : ℂ) = -((x : ℂ) * Complex.I) := by
      rw [mul_neg, hCa]
    rw [hleft, hright,
      intervalIntegral_affine_mul_cexp 1 (p : ℂ) C hC,
      intervalIntegral_affine_mul_cexp 1 (-(p : ℂ)) C hC,
      harperFejerDensity_eq_one_sub_cos hx]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    push_cast
    rw [hCa, hCnegA']
    simp only [hpaC, neg_mul, mul_neg, add_neg_cancel, zero_div,
      Complex.exp_neg]
    have hsum :
        (Complex.exp ((x : ℂ) * Complex.I))⁻¹ +
            Complex.exp ((x : ℂ) * Complex.I) =
          2 * Complex.cos (x : ℂ) := by
      rw [← Complex.exp_neg]
      have hneg : -((x : ℂ) * Complex.I) = (-(x : ℂ)) * Complex.I := by ring
      rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      ring
    field_simp [hC, hx, Real.pi_ne_zero]
    simp only [zero_mul, add_zero, one_mul]
    dsimp [C, p]
    push_cast
    have hE : Complex.exp ((x : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hsumE :
        1 + Complex.exp ((x : ℂ) * Complex.I) ^ 2 =
          2 * Complex.cos (x : ℂ) *
            Complex.exp ((x : ℂ) * Complex.I) := by
      calc
        1 + Complex.exp ((x : ℂ) * Complex.I) ^ 2 =
            ((Complex.exp ((x : ℂ) * Complex.I))⁻¹ +
              Complex.exp ((x : ℂ) * Complex.I)) *
                Complex.exp ((x : ℂ) * Complex.I) := by
          field_simp [hE]
        _ = _ := by rw [hsum]
    ring_nf
    rw [Complex.I_sq]
    linear_combination
      2 * ((x : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) * hsumE

@[simp] theorem harperFejerDensity_neg (x : ℝ) :
    harperFejerDensity (-x) = harperFejerDensity x := by
  unfold harperFejerDensity
  have h : -x / 2 = -(x / 2) := by ring
  rw [h, Real.sinc_neg]

theorem harperFejerFourierProfile_fourier_eq_density (x : ℝ) :
    FourierTransform.fourier harperFejerFourierProfile x =
      (harperFejerDensity x : ℂ) := by
  have h := Real.fourierInv_eq_fourier_neg harperFejerFourierProfile (-x)
  rw [harperFejerFourierInv_eq_density] at h
  simpa using h.symm

theorem integrable_fourier_harperFejerFourierProfile :
    Integrable (FourierTransform.fourier harperFejerFourierProfile) := by
  have heq : FourierTransform.fourier harperFejerFourierProfile =
      fun x : ℝ ↦ (harperFejerDensity x : ℂ) := by
    funext x
    exact harperFejerFourierProfile_fourier_eq_density x
  rw [heq]
  exact integrable_harperFejerDensity.ofReal


theorem harperFejerDensity_fourier_eq_profile (x : ℝ) :
    FourierTransform.fourier (fun y : ℝ ↦ (harperFejerDensity y : ℂ)) x =
      harperFejerFourierProfile x := by
  have hinv : FourierTransformInv.fourierInv harperFejerFourierProfile =
      fun y : ℝ ↦ (harperFejerDensity y : ℂ) := by
    funext y
    exact harperFejerFourierInv_eq_density y
  have h := continuous_harperFejerFourierProfile.fourier_fourierInv_eq
    integrable_harperFejerFourierProfile
    integrable_fourier_harperFejerFourierProfile
  rw [hinv] at h
  exact congrFun h x

theorem integral_harperFejerDensity_eq_one :
    (∫ x : ℝ, harperFejerDensity x) = 1 := by
  have h := harperFejerDensity_fourier_eq_profile 0
  rw [Real.fourier_eq'] at h
  simp only [neg_mul, inner_zero_right, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, smul_eq_mul, one_mul,
    harperFejerFourierProfile, harperFejerTriangle, abs_zero, sub_zero,
    zero_le_one, sup_of_le_left, Complex.ofReal_one] at h
  exact_mod_cast h

noncomputable def harperFejerDensityNNReal (x : ℝ) : NNReal :=
  Real.toNNReal (harperFejerDensity x)

@[simp] theorem coe_harperFejerDensityNNReal (x : ℝ) :
    (harperFejerDensityNNReal x : ℝ) = harperFejerDensity x := by
  simp [harperFejerDensityNNReal, harperFejerDensity_nonneg]

theorem continuous_harperFejerDensityNNReal :
    Continuous harperFejerDensityNNReal := by
  exact continuous_real_toNNReal.comp continuous_harperFejerDensity


noncomputable def harperFejerMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ (harperFejerDensityNNReal x : ENNReal))

noncomputable instance harperFejerMeasure_isProbabilityMeasure :
    IsProbabilityMeasure harperFejerMeasure := by
  refine ⟨?_⟩
  rw [harperFejerMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [lintegral_coe_eq_integral harperFejerDensityNNReal]
  · simp [integral_harperFejerDensity_eq_one]
  · simpa only [coe_harperFejerDensityNNReal] using
      integrable_harperFejerDensity



theorem charFun_harperFejerMeasure (t : ℝ) :
    charFun harperFejerMeasure t = (harperFejerTriangle t : ℂ) := by
  let p : ℝ := 2 * Real.pi
  have hp : p ≠ 0 := by dsimp [p]; positivity
  have hphase (x : ℝ) :
      -2 * Real.pi * inner ℝ x (-(t / p)) = t * x := by
    have hinner : inner ℝ x (-(t / p)) = -(t / p) * x := by
      change (-(t / p)) * x = -(t / p) * x
      rfl
    rw [hinner]
    dsimp [p] at hp ⊢
    field_simp [hp]
  calc
    charFun harperFejerMeasure t =
        ∫ x, harperFejerDensityNNReal x •
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      rw [charFun_apply_real, harperFejerMeasure,
        integral_withDensity_eq_integral_smul
          continuous_harperFejerDensityNNReal.measurable]
    _ = ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
          (harperFejerDensity x : ℂ) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [NNReal.smul_def, coe_harperFejerDensityNNReal,
        Complex.real_smul]
      ring
    _ = FourierTransform.fourier
          (fun x : ℝ ↦ (harperFejerDensity x : ℂ)) (-(t / p)) := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      filter_upwards with x
      rw [hphase]
      simp only [smul_eq_mul]
      push_cast
      rfl
    _ = harperFejerFourierProfile (-(t / p)) :=
      harperFejerDensity_fourier_eq_profile _
    _ = (harperFejerTriangle t : ℂ) := by
      unfold harperFejerFourierProfile
      have harg : 2 * Real.pi * (-(t / p)) = -t := by
        dsimp [p]
        field_simp
      rw [harg, harperFejerTriangle_neg]

private theorem intervalIntegral_one_sub_harperFejerTriangle
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t in (-s)..s, (1 : ℂ) - (harperFejerTriangle t : ℂ)) =
      ((s ^ 2 : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ (1 : ℂ) - (harperFejerTriangle t : ℂ)
  have hgcont : Continuous g := by
    dsimp [g]
    exact continuous_const.sub
      (Complex.continuous_ofReal.comp continuous_harperFejerTriangle)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hgcont.intervalIntegrable (-s) 0)
    (hgcont.intervalIntegrable 0 s)]
  have hleft :
      (∫ t in (-s)..0, g t) =
        ∫ t in (-s)..0, (0 : ℂ) + (-1 : ℂ) * (t : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc (-s) 0 := by
      simpa [uIcc_of_le (neg_nonpos.mpr hs0)] using ht
    have hnonneg : 0 ≤ 1 + t := by linarith [htI.1]
    dsimp [g, harperFejerTriangle]
    rw [abs_of_nonpos htI.2, max_eq_left (by linarith)]
    push_cast
    ring
  have hright :
      (∫ t in 0..s, g t) =
        ∫ t in 0..s, (0 : ℂ) + (1 : ℂ) * (t : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc 0 s := by
      simpa [uIcc_of_le hs0] using ht
    have hnonneg : 0 ≤ 1 - t := by linarith [htI.2]
    dsimp [g, harperFejerTriangle]
    rw [abs_of_nonneg htI.1, max_eq_left hnonneg]
    push_cast
    ring
  rw [hleft, hright, intervalIntegral_affine, intervalIntegral_affine]
  push_cast
  ring


theorem harperFejerMeasure_tail_le_two_div
    {r : ℝ} (hr : 2 ≤ r) :
    harperFejerMeasure.real {x | r < |x|} ≤ 2 / r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hs0 : 0 ≤ 2 * r⁻¹ := by positivity
  have hs1 : 2 * r⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one₀ hr0]
    exact hr
  have htail := measureReal_abs_gt_le_integral_charFun
    (μ := harperFejerMeasure) hr0
  rw [show (-2 * r⁻¹ : ℝ) = -(2 * r⁻¹) by ring] at htail
  simp_rw [charFun_harperFejerMeasure] at htail
  rw [intervalIntegral_one_sub_harperFejerTriangle hs0 hs1] at htail
  norm_cast at htail
  have hrne : r ≠ 0 := hr0.ne'
  have habs : |(2 * r⁻¹) ^ 2| = (2 * r⁻¹) ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  rw [Real.norm_eq_abs, habs] at htail
  calc
    harperFejerMeasure.real {x | r < |x|} ≤
        2⁻¹ * r * (2 * r⁻¹) ^ 2 := htail
    _ = 2 / r := by field_simp


noncomputable def harperFejerMeasureScaled (T : ℝ) : Measure ℝ :=
  harperFejerMeasure.map (T⁻¹ * ·)

noncomputable instance harperFejerMeasureScaled_isProbabilityMeasure (T : ℝ) :
    IsProbabilityMeasure (harperFejerMeasureScaled T) := by
  unfold harperFejerMeasureScaled
  exact Measure.isProbabilityMeasure_map (by fun_prop)




theorem harperFejerMeasureScaled_tail_le_quarter
    {T : ℝ} (hT : 0 < T) :
    (harperFejerMeasureScaled T).real {x | 8 / T < |x|} ≤ 1 / 4 := by
  have hset : (T⁻¹ * ·) ⁻¹' {x : ℝ | 8 / T < |x|} =
      {x : ℝ | 8 < |x|} := by
    ext x
    simp only [preimage_setOf_eq, mem_setOf_eq]
    rw [show T⁻¹ * x = x / T by field_simp, abs_div, abs_of_pos hT,
      div_lt_div_iff_of_pos_right hT]
  rw [harperFejerMeasureScaled,
    map_measureReal_apply (by fun_prop)
      (measurableSet_lt measurable_const measurable_abs), hset]
  calc
    harperFejerMeasure.real {x : ℝ | 8 < |x|} ≤ 2 / 8 :=
      harperFejerMeasure_tail_le_two_div (r := (8 : ℝ)) (by norm_num)
    _ = 1 / 4 := by norm_num

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperSmoothCDFSwap.lean.
section

open MeasureTheory ProbabilityTheory Set

namespace Erdos
namespace Problem520





theorem harperSmooth_cdf_eq_integral_cdf_sub
    (mu kappa : Measure ℝ)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure kappa]
    (x : ℝ) :
    harperSmooth kappa (cdf mu) x =
      ∫ z, cdf kappa (x - z) ∂mu := by
  let H : ℝ → ℝ → ℝ := fun y z ↦
    if z + y ≤ x then 1 else 0
  have hHmeas : Measurable (Function.uncurry H) := by
    dsimp [H, Function.uncurry]
    exact Measurable.ite
      (measurableSet_le (measurable_snd.add measurable_fst) measurable_const)
      measurable_const measurable_const
  have hHint : Integrable (Function.uncurry H) (kappa.prod mu) := by
    refine (integrable_const (μ := kappa.prod mu) (1 : ℝ)).mono'
      hHmeas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp [H, Function.uncurry]
    split_ifs <;> simp
  have hleft (y : ℝ) : (∫ z, H y z ∂mu) = cdf mu (x - y) := by
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [H]
    by_cases hz : z ∈ Iic (x - y)
    · have hz' : z + y ≤ x := by
        have : z ≤ x - y := hz
        linarith
      rw [Set.indicator_of_mem hz, if_pos hz']
      simp
    · have hz' : ¬ z + y ≤ x := by
        have : x - y < z := by simpa only [Set.mem_Iic, not_le] using hz
        linarith
      rw [Set.indicator_of_notMem hz, if_neg hz']
  have hright (z : ℝ) : (∫ y, H y z ∂kappa) = cdf kappa (x - z) := by
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [H]
    by_cases hy : y ∈ Iic (x - z)
    · have hy' : z + y ≤ x := by
        have : y ≤ x - z := hy
        linarith
      rw [Set.indicator_of_mem hy, if_pos hy']
      simp
    · have hy' : ¬ z + y ≤ x := by
        have : x - z < y := by simpa only [Set.mem_Iic, not_le] using hy
        linarith
      rw [Set.indicator_of_notMem hy, if_neg hy']
  unfold harperSmooth
  calc
    (∫ y, cdf mu (x - y) ∂kappa) =
        ∫ y, ∫ z, H y z ∂mu ∂kappa := by
      apply integral_congr_ae
      filter_upwards with y
      exact (hleft y).symm
    _ = ∫ z, ∫ y, H y z ∂kappa ∂mu :=
      integral_integral_swap hHint
    _ = ∫ z, cdf kappa (x - z) ∂mu := by
      apply integral_congr_ae
      filter_upwards with z
      exact hright z

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperGaussianWalk.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520

noncomputable section













noncomputable def gaussianKilledPotential : ℕ → ℝ → ℝ
  | 0, x => x + 2
  | n + 1, x =>
      ∫ z in Iic x, gaussianKilledPotential n (x - z) ∂gaussianReal 0 1

@[simp]
theorem gaussianKilledPotential_zero (x : ℝ) :
    gaussianKilledPotential 0 x = x + 2 := rfl

@[simp]
theorem gaussianKilledPotential_succ (n : ℕ) (x : ℝ) :
    gaussianKilledPotential (n + 1) x =
      ∫ z in Iic x, gaussianKilledPotential n (x - z) ∂gaussianReal 0 1 := rfl







def gaussianWalkTerminalDistance (n : ℕ) (x : ℝ) (omega : Fin n → ℝ) : ℝ :=
  x - ∑ i, omega i



def gaussianWalkSurvives : (n : ℕ) → ℝ → (Fin n → ℝ) → Prop
  | 0, _x, _omega => True
  | n + 1, x, omega =>
      omega 0 ≤ x ∧ gaussianWalkSurvives n (x - omega 0) (fun i ↦ omega i.succ)


def gaussianWalkKilledPayoff : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0, x, _omega => x + 2
  | n + 1, x, omega =>
      if omega 0 ≤ x then
        gaussianWalkKilledPayoff n (x - omega 0) (fun i ↦ omega i.succ)
      else 0

@[simp]
theorem gaussianWalkKilledPayoff_zero (x : ℝ) (omega : Fin 0 → ℝ) :
    gaussianWalkKilledPayoff 0 x omega = x + 2 := rfl

@[simp]
theorem gaussianWalkKilledPayoff_succ (n : ℕ) (x : ℝ)
    (omega : Fin (n + 1) → ℝ) :
    gaussianWalkKilledPayoff (n + 1) x omega =
      if omega 0 ≤ x then
        gaussianWalkKilledPayoff n (x - omega 0) (fun i ↦ omega i.succ)
      else 0 := rfl

theorem measurable_gaussianWalkKilledPayoff_joint (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦
      gaussianWalkKilledPayoff n p.1 p.2) := by
  induction n with
  | zero =>
      simp only [gaussianWalkKilledPayoff_zero]
      exact measurable_fst.add measurable_const
  | succ n ih =>
      simp only [gaussianWalkKilledPayoff_succ]
      have hhead : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have htail : Measurable
          (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ fun i : Fin n ↦ p.2 i.succ) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i.succ).comp measurable_snd
      apply Measurable.ite
      · exact measurableSet_le hhead measurable_fst
      · exact ih.comp ((measurable_fst.sub hhead).prodMk htail)
      · exact measurable_const

theorem measurable_gaussianWalkKilledPayoff (n : ℕ) (x : ℝ) :
    Measurable (gaussianWalkKilledPayoff n x) := by
  exact (measurable_gaussianWalkKilledPayoff_joint n).comp
    (measurable_const.prodMk measurable_id)



theorem gaussianWalkKilledPayoff_eq_of_survives (n : ℕ) (x : ℝ)
    (omega : Fin n → ℝ) (h : gaussianWalkSurvives n x omega) :
    gaussianWalkKilledPayoff n x omega =
      gaussianWalkTerminalDistance n x omega + 2 := by
  induction n generalizing x with
  | zero => simp [gaussianWalkTerminalDistance]
  | succ n ih =>
    rw [gaussianWalkKilledPayoff_succ]
    have hfirst : omega 0 ≤ x := h.1
    rw [if_pos hfirst,
      ih (x - omega 0) (fun i ↦ omega i.succ) h.2]
    simp only [gaussianWalkTerminalDistance]
    rw [Fin.sum_univ_succ]
    ring


theorem gaussianWalkKilledPayoff_eq_zero_of_not_survives (n : ℕ) (x : ℝ)
    (omega : Fin n → ℝ) (h : ¬gaussianWalkSurvives n x omega) :
    gaussianWalkKilledPayoff n x omega = 0 := by
  induction n generalizing x with
  | zero => exact (h trivial).elim
  | succ n ih =>
      rw [gaussianWalkKilledPayoff_succ]
      by_cases hfirst : omega 0 ≤ x
      · rw [if_pos hfirst]
        apply ih
        intro htail
        exact h ⟨hfirst, htail⟩
      · rw [if_neg hfirst]


theorem norm_gaussianWalkKilledPayoff_le (n : ℕ) (x : ℝ)
    (omega : Fin n → ℝ) :
    ‖gaussianWalkKilledPayoff n x omega‖ ≤
      |x| + ∑ i, |omega i| + 2 := by
  by_cases h : gaussianWalkSurvives n x omega
  · rw [gaussianWalkKilledPayoff_eq_of_survives n x omega h]
    simp only [gaussianWalkTerminalDistance]
    calc
      |x - ∑ i, omega i + 2| ≤ |x - ∑ i, omega i| + 2 := by
        simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
          abs_add_le (x - ∑ i, omega i) 2
      _ ≤ |x| + |∑ i, omega i| + 2 := by
        gcongr
        exact abs_sub x (∑ i, omega i)
      _ ≤ |x| + ∑ i, |omega i| + 2 := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
  · rw [gaussianWalkKilledPayoff_eq_zero_of_not_survives n x omega h, norm_zero]
    positivity





theorem gaussianWalkTerminalDistance_nonneg_of_survives
    (n : ℕ) (x : ℝ) (omega : Fin n → ℝ) (hx : 0 ≤ x)
    (h : gaussianWalkSurvives n x omega) :
    0 ≤ gaussianWalkTerminalDistance n x omega := by
  induction n generalizing x with
  | zero =>
      simpa [gaussianWalkTerminalDistance] using hx
  | succ n ih =>
      have htail := ih (x - omega 0) (fun i ↦ omega i.succ)
        (sub_nonneg.mpr h.1) h.2
      simp only [gaussianWalkTerminalDistance] at htail ⊢
      rw [Fin.sum_univ_succ]
      linarith


def gaussianWalkSurvivalSet (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {omega | gaussianWalkSurvives n x omega}

theorem measurableSet_gaussianWalkSurvivalSet (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    MeasurableSet (gaussianWalkSurvivalSet n x) := by
  have heq : gaussianWalkSurvivalSet n x =
      gaussianWalkKilledPayoff n x ⁻¹' Ioi 0 := by
    ext omega
    simp only [gaussianWalkSurvivalSet, mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · intro h
      rw [gaussianWalkKilledPayoff_eq_of_survives n x omega h]
      linarith [gaussianWalkTerminalDistance_nonneg_of_survives n x omega hx h]
    · intro hpos
      by_contra hsurv
      rw [gaussianWalkKilledPayoff_eq_zero_of_not_survives n x omega hsurv]
        at hpos
      linarith
  rw [heq]
  exact (measurable_gaussianWalkKilledPayoff n x) measurableSet_Ioi







theorem measureReal_gaussianWalk_barrier_le
    {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega)
    [IsFiniteMeasure P] {A : Set Omega} (hA : MeasurableSet A)
    {D : Omega → ℝ} (hDmeas : Measurable D)
    {x : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hlaw : P.map D = gaussianReal x v)
    (hDnonneg : ∀ omega ∈ A, 0 ≤ D omega)
    (hDintegrable : IntegrableOn (fun omega ↦ D omega + 2) A P)
    (hweighted : ∫ omega in A, (D omega + 2) ∂P ≤ x + 2) :
    P.real A ≤ (x + 2) / r + r / Real.sqrt (v : ℝ) := by
  let near : Set Omega := D ⁻¹' Icc 0 r
  have hnear : MeasurableSet near := hDmeas measurableSet_Icc
  have hfar : ∀ omega ∈ A \ near, r ≤ D omega + 2 := by
    intro omega homega
    have hD0 : 0 ≤ D omega := hDnonneg omega homega.1
    have hnot : D omega ∉ Icc (0 : ℝ) r := homega.2
    have hrD : r < D omega := by
      by_contra h
      exact hnot ⟨hD0, le_of_not_gt h⟩
    linarith
  have hnearMass : P.real (A ∩ near) ≤
      r * (1 / Real.sqrt (v : ℝ)) := by
    calc
      P.real (A ∩ near) ≤ P.real near :=
        measureReal_mono inter_subset_right
      _ = (P.map D).real (Icc 0 r) := by
        exact (map_measureReal_apply hDmeas measurableSet_Icc).symm
      _ = (gaussianReal x v).real (Icc 0 r) := by rw [hlaw]
      _ ≤ r / Real.sqrt (v : ℝ) := by
        simpa only [sub_zero] using
          gaussianReal_real_Icc_le_inv_sqrt x hv hr.le
      _ = r * (1 / Real.sqrt (v : ℝ)) := by ring
  have hsplit := measureReal_barrier_le_of_terminal_split P hA hnear hr
    (D := fun omega ↦ D omega + 2)
    (fun omega homega ↦ by linarith [hDnonneg omega homega])
    hDintegrable hfar hweighted hnearMass
  simpa only [div_eq_mul_inv, one_mul] using hsplit




theorem measureReal_gaussianWalk_barrier_le_optimized
    {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega)
    [IsFiniteMeasure P] {A : Set Omega} (hA : MeasurableSet A)
    {D : Omega → ℝ} (hDmeas : Measurable D)
    {x : ℝ} (hx : 0 ≤ x) {v : ℝ≥0} (hv : v ≠ 0)
    (hlaw : P.map D = gaussianReal x v)
    (hDnonneg : ∀ omega ∈ A, 0 ≤ D omega)
    (hDintegrable : IntegrableOn (fun omega ↦ D omega + 2) A P)
    (hweighted : ∫ omega in A, (D omega + 2) ∂P ≤ x + 2) :
    P.real A ≤
      2 * Real.sqrt (x + 2) / Real.sqrt (Real.sqrt (v : ℝ)) := by
  let a : ℝ := x + 2
  let b : ℝ := Real.sqrt (v : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hvreal : 0 < (v : ℝ) := by positivity
  have hb : 0 < b := by exact Real.sqrt_pos.2 hvreal
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hr : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have hbase := measureReal_gaussianWalk_barrier_le P hA hDmeas hv hr
    hlaw hDnonneg hDintegrable hweighted
  have hsqrtMul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := by
    rw [Real.sqrt_mul ha.le]
  calc
    P.real A ≤ a / Real.sqrt (a * b) + Real.sqrt (a * b) / b := by
      simpa only [a, b] using hbase
    _ = 2 * Real.sqrt a / Real.sqrt b := by
      rw [hsqrtMul]
      have hsaSq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
      have hsbSq : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
      field_simp [hsa.ne', hsb.ne', hb.ne']
      nlinarith
    _ = 2 * Real.sqrt (x + 2) /
        Real.sqrt (Real.sqrt (v : ℝ)) := by rfl






noncomputable def gaussianKilledExpectation : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n + 1, f, x =>
      ∫ z in Iic x, gaussianKilledExpectation n f (x - z)
        ∂gaussianReal 0 1

@[simp]
theorem gaussianKilledExpectation_zero (f : ℝ → ℝ) (x : ℝ) :
    gaussianKilledExpectation 0 f x = f x := rfl

@[simp]
theorem gaussianKilledExpectation_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    gaussianKilledExpectation (n + 1) f x =
      ∫ z in Iic x, gaussianKilledExpectation n f (x - z)
        ∂gaussianReal 0 1 := rfl



noncomputable def gaussianWalkKilledTerminalPayoff
    (f : ℝ → ℝ) : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0, x, _omega => f x
  | n + 1, x, omega =>
      if omega 0 ≤ x then
        gaussianWalkKilledTerminalPayoff f n (x - omega 0)
          (fun i ↦ omega i.succ)
      else 0

theorem measurable_gaussianWalkKilledTerminalPayoff_joint
    {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦
      gaussianWalkKilledTerminalPayoff f n p.1 p.2) := by
  induction n with
  | zero => exact hf.comp measurable_fst
  | succ n ih =>
      simp only [gaussianWalkKilledTerminalPayoff]
      have hhead : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have htail : Measurable
          (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ fun i : Fin n ↦ p.2 i.succ) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i.succ).comp measurable_snd
      apply Measurable.ite
      · exact measurableSet_le hhead measurable_fst
      · exact ih.comp ((measurable_fst.sub hhead).prodMk htail)
      · exact measurable_const

theorem measurable_gaussianWalkKilledTerminalPayoff
    {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) (x : ℝ) :
    Measurable (gaussianWalkKilledTerminalPayoff f n x) :=
  (measurable_gaussianWalkKilledTerminalPayoff_joint hf n).comp
    (measurable_const.prodMk measurable_id)

theorem norm_gaussianWalkKilledTerminalPayoff_le
    {f : ℝ → ℝ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    (n : ℕ) (x : ℝ) (omega : Fin n → ℝ) :
    ‖gaussianWalkKilledTerminalPayoff f n x omega‖ ≤ C := by
  induction n generalizing x with
  | zero => simpa [gaussianWalkKilledTerminalPayoff] using hC x
  | succ n ih =>
      rw [gaussianWalkKilledTerminalPayoff]
      split_ifs
      · exact ih (x - omega 0) (fun i ↦ omega i.succ)
      · simpa only [norm_zero] using (norm_nonneg (f x)).trans (hC x)



theorem gaussianWalkKilledTerminalPayoff_eq_of_survives
    (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (omega : Fin n → ℝ)
    (h : gaussianWalkSurvives n x omega) :
    gaussianWalkKilledTerminalPayoff f n x omega =
      f (gaussianWalkTerminalDistance n x omega) := by
  induction n generalizing x with
  | zero => simp [gaussianWalkKilledTerminalPayoff, gaussianWalkTerminalDistance]
  | succ n ih =>
      rw [gaussianWalkKilledTerminalPayoff, if_pos h.1,
        ih (x - omega 0) (fun i ↦ omega i.succ) h.2]
      simp only [gaussianWalkTerminalDistance]
      rw [Fin.sum_univ_succ]
      congr 1
      ring

theorem gaussianWalkKilledTerminalPayoff_eq_zero_of_not_survives
    (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (omega : Fin n → ℝ)
    (h : ¬gaussianWalkSurvives n x omega) :
    gaussianWalkKilledTerminalPayoff f n x omega = 0 := by
  induction n generalizing x with
  | zero => exact (h trivial).elim
  | succ n ih =>
      rw [gaussianWalkKilledTerminalPayoff]
      by_cases hfirst : omega 0 ≤ x
      · rw [if_pos hfirst]
        exact ih (x - omega 0) (fun i ↦ omega i.succ)
          (fun htail ↦ h ⟨hfirst, htail⟩)
      · rw [if_neg hfirst]



noncomputable def gaussianWalkSurvivalProbability (n : ℕ) (x : ℝ) : ℝ :=
  gaussianKilledExpectation n (fun _ ↦ 1) x









theorem integral_sqrt_le_sqrt_measure_mul_integral
    {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega)
    [IsFiniteMeasure P] {g : Omega → ℝ} (hgmeas : Measurable g)
    (hgnonneg : 0 ≤ᵐ[P] g) (hgint : Integrable g P) :
    (∫ omega, Real.sqrt (g omega) ∂P) ≤
      Real.sqrt (P.real univ) * Real.sqrt (∫ omega, g omega ∂P) := by
  have hsmeas : AEStronglyMeasurable (fun omega ↦ Real.sqrt (g omega)) P :=
    (Real.continuous_sqrt.measurable.comp hgmeas).aestronglyMeasurable
  have hsquare : Integrable (fun omega ↦ (Real.sqrt (g omega)) ^ 2) P := by
    apply hgint.congr
    filter_upwards [hgnonneg] with omega homega
    exact (Real.sq_sqrt homega).symm
  have hsLp : MemLp (fun omega ↦ Real.sqrt (g omega)) 2 P :=
    (memLp_two_iff_integrable_sq hsmeas).2 hsquare
  have hsLp' : MemLp (fun omega ↦ Real.sqrt (g omega))
      (ENNReal.ofReal (2 : ℝ)) P := by simpa using hsLp
  have honeMeas : AEStronglyMeasurable (fun _omega : Omega ↦ (1 : ℝ)) P :=
    aestronglyMeasurable_const
  have honeLp : MemLp (fun _omega : Omega ↦ (1 : ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq honeMeas).2 (by
      simpa only [one_pow] using (integrable_const (μ := P) (1 : ℝ)))
  have honeLp' : MemLp (fun _omega : Omega ↦ (1 : ℝ))
      (ENNReal.ofReal (2 : ℝ)) P := by simpa using honeLp
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (μ := P)
    (f := fun _omega : Omega ↦ (1 : ℝ))
    (g := fun omega ↦ Real.sqrt (g omega))
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun omega ↦ Real.sqrt_nonneg (g omega))
    honeLp' hsLp'
  have hsquareIntegral :
      (∫ omega, (Real.sqrt (g omega)) ^ (2 : ℝ) ∂P) =
        ∫ omega, g omega ∂P := by
    apply integral_congr_ae
    filter_upwards [hgnonneg] with omega homega
    simpa using Real.sq_sqrt homega
  have honeIntegral :
      (∫ _omega : Omega, (1 : ℝ) ^ (2 : ℝ) ∂P) = P.real univ := by
    simp
  rw [honeIntegral, hsquareIntegral] at hholder
  simpa only [one_mul, Real.sqrt_eq_rpow] using hholder


















def gaussianWalkTimeBarrierSurvives :
    (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | 0, _s, _b, _omega => True
  | n + 1, s, b, omega =>
      s + omega 0 ≤ b 0 ∧
        gaussianWalkTimeBarrierSurvives n (s + omega 0)
          (fun i ↦ b i.succ) (fun i ↦ omega i.succ)

def gaussianWalkTimeBarrierSet (n : ℕ) (s : ℝ) (b : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {omega | gaussianWalkTimeBarrierSurvives n s b omega}

theorem gaussianWalkTimeBarrierSurvives_mono
    (n : ℕ) (s : ℝ) {b c : Fin n → ℝ}
    (hbc : ∀ i, b i ≤ c i) {omega : Fin n → ℝ}
    (h : gaussianWalkTimeBarrierSurvives n s b omega) :
    gaussianWalkTimeBarrierSurvives n s c omega := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
      exact ⟨h.1.trans (hbc 0),
        ih (s + omega 0) (fun i ↦ hbc i.succ) h.2⟩

theorem gaussianWalkTimeBarrierSurvives_const_iff
    (n : ℕ) (s B : ℝ) (omega : Fin n → ℝ) :
    gaussianWalkTimeBarrierSurvives n s (fun _ ↦ B) omega ↔
      gaussianWalkSurvives n (B - s) omega := by
  induction n generalizing s with
  | zero => simp only [gaussianWalkTimeBarrierSurvives, gaussianWalkSurvives]
  | succ n ih =>
      simp only [gaussianWalkTimeBarrierSurvives, gaussianWalkSurvives]
      rw [ih (s + omega 0)]
      constructor <;> rintro ⟨hfirst, htail⟩
      · constructor
        · linarith
        · convert htail using 1 <;> ring
      · constructor
        · linarith
        · convert htail using 1 <;> ring



end
end Problem520
end Erdos

end
