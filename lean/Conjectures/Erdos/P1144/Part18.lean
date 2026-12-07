import Conjectures.Erdos.P1144.Part17
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Erdos.P1144.Part14

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperIncrementOneSidedBridge.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144











noncomputable def leftValue
    (leftEnd : ℕ → ℕ → ℕ) (omega : Omega) (j r : ℕ) : ℝ :=
  normSum omega (leftEnd j r)


noncomputable def rightValue
    (rightEnd : ℕ → ℕ → ℕ) (omega : Omega) (j r : ℕ) : ℝ :=
  normSum omega (rightEnd j r)


noncomputable def incrementValue
    (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (omega : Omega) (j r : ℕ) : ℝ :=
  rightValue rightEnd omega j r - leftValue leftEnd omega j r


noncomputable def incrementLargePrime
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (omega : Omega) (j r : ℕ) : ℝ :=
  largePrimeIncrementProcess omega (cut j) (leftEnd j r) (rightEnd j r)



noncomputable def remainderError
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (omega : Omega) (j r : ℕ) : ℝ :=
  incrementValue leftEnd rightEnd omega j r -
    incrementLargePrime cut leftEnd rightEnd omega j r


def positiveIncrementSuccess
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (U bufferLeft bufferErr : ℕ → ℝ)
    (omega : Omega) (j r : ℕ) : Prop :=
  U j ≤ incrementLargePrime cut leftEnd rightEnd omega j r ∧
    -bufferLeft j ≤ leftValue leftEnd omega j r ∧
      -bufferErr j ≤ remainderError cut leftEnd rightEnd omega j r



theorem rightValue_ge_of_positiveIncrementSuccess
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (M U bufferLeft bufferErr : ℕ → ℝ)
    (omega : Omega) (j r : ℕ)
    (hmargin : M j + bufferLeft j + bufferErr j ≤ U j)
    (hsucc :
      positiveIncrementSuccess cut leftEnd rightEnd
        U bufferLeft bufferErr omega j r) :
    M j ≤ rightValue rightEnd omega j r := by
  rcases hsucc with ⟨hlarge, hleft, herr⟩
  unfold remainderError incrementValue at herr
  unfold incrementLargePrime at hlarge
  unfold leftValue at hleft
  unfold rightValue leftValue incrementLargePrime at herr
  unfold rightValue
  linarith


noncomputable def positiveIncrementExceedanceSet
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Finset ℕ := by
  classical
  exact
    (indexSet j).filter fun r =>
      U j ≤ incrementLargePrime cut leftEnd rightEnd omega j r

theorem mem_positiveIncrementExceedanceSet
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ)
    (omega : Omega) (j r : ℕ) :
    r ∈ positiveIncrementExceedanceSet cut leftEnd rightEnd indexSet U omega j ↔
      r ∈ indexSet j ∧
        U j ≤ incrementLargePrime cut leftEnd rightEnd omega j r := by
  classical
  unfold positiveIncrementExceedanceSet
  simp



def positiveIncrementExceedanceEvent
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (U : ℕ → ℝ) (j r : ℕ) : Set Omega :=
  {omega | U j ≤ incrementLargePrime cut leftEnd rightEnd omega j r}



def positiveIncrementPairExceedanceEvent
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (U : ℕ → ℝ) (j r s : ℕ) : Set Omega :=
  positiveIncrementExceedanceEvent cut leftEnd rightEnd U j r ∩
    positiveIncrementExceedanceEvent cut leftEnd rightEnd U j s


theorem measurable_incrementLargePrime
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (j r : ℕ) :
    Measurable fun omega : Omega =>
      incrementLargePrime cut leftEnd rightEnd omega j r := by
  unfold incrementLargePrime largePrimeIncrementProcess
  exact (measurable_largePrimeProcess (cut j) (rightEnd j r)).sub
    (measurable_largePrimeProcess (cut j) (leftEnd j r))


theorem measurableSet_positiveIncrementExceedanceEvent
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (U : ℕ → ℝ) (j r : ℕ) :
    MeasurableSet
      (positiveIncrementExceedanceEvent cut leftEnd rightEnd U j r) := by
  unfold positiveIncrementExceedanceEvent
  exact measurableSet_le measurable_const
    (measurable_incrementLargePrime cut leftEnd rightEnd j r)


theorem measurableSet_positiveIncrementPairExceedanceEvent
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (U : ℕ → ℝ) (j r s : ℕ) :
    MeasurableSet
      (positiveIncrementPairExceedanceEvent cut leftEnd rightEnd U j r s) := by
  exact
    (measurableSet_positiveIncrementExceedanceEvent
      cut leftEnd rightEnd U j r).inter
      (measurableSet_positiveIncrementExceedanceEvent
        cut leftEnd rightEnd U j s)


noncomputable def positiveIncrementExceedanceCountReal
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ)
    (j : ℕ) (omega : Omega) : ℝ :=
  ((positiveIncrementExceedanceSet
    cut leftEnd rightEnd indexSet U omega j).card : ℝ)


theorem positiveIncrementExceedanceCountReal_eq_sum_indicator
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ)
    (j : ℕ) (omega : Omega) :
    positiveIncrementExceedanceCountReal
        cut leftEnd rightEnd indexSet U j omega =
      ∑ r ∈ indexSet j,
        (positiveIncrementExceedanceEvent
          cut leftEnd rightEnd U j r).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  unfold positiveIncrementExceedanceCountReal positiveIncrementExceedanceSet
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases h :
      U j ≤ incrementLargePrime cut leftEnd rightEnd omega j r
  · simp [positiveIncrementExceedanceEvent, h]
  · simp [positiveIncrementExceedanceEvent, h]



theorem positiveIncrementExceedanceCountReal_sq_eq_sum_pair_indicator
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ)
    (j : ℕ) (omega : Omega) :
    (positiveIncrementExceedanceCountReal
        cut leftEnd rightEnd indexSet U j omega) ^ 2 =
      ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        (positiveIncrementPairExceedanceEvent
          cut leftEnd rightEnd U j r s).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  rw [positiveIncrementExceedanceCountReal_eq_sum_indicator]
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases hrω :
      omega ∈ positiveIncrementExceedanceEvent cut leftEnd rightEnd U j r
  · by_cases hsω :
        omega ∈ positiveIncrementExceedanceEvent cut leftEnd rightEnd U j s
    · simp [positiveIncrementPairExceedanceEvent, hrω, hsω]
    · simp [positiveIncrementPairExceedanceEvent, hrω, hsω]
  · simp [positiveIncrementPairExceedanceEvent, hrω]


theorem integrable_positiveIncrementExceedanceCountReal
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ) (j : ℕ) :
    Integrable
      (positiveIncrementExceedanceCountReal
        cut leftEnd rightEnd indexSet U j)
      mu := by
  classical
  rw [show
      positiveIncrementExceedanceCountReal
          cut leftEnd rightEnd indexSet U j =
        fun omega =>
          ∑ r ∈ indexSet j,
            (positiveIncrementExceedanceEvent
              cut leftEnd rightEnd U j r).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact positiveIncrementExceedanceCountReal_eq_sum_indicator
          cut leftEnd rightEnd indexSet U j omega]
  refine integrable_finsetSum (indexSet j) ?_
  intro r hr
  exact
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_positiveIncrementExceedanceEvent
        cut leftEnd rightEnd U j r)


theorem integrable_positiveIncrementExceedanceCountReal_sq
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ) (j : ℕ) :
    Integrable
      (fun omega =>
        (positiveIncrementExceedanceCountReal
          cut leftEnd rightEnd indexSet U j omega) ^ 2)
      mu := by
  classical
  rw [show
      (fun omega =>
        (positiveIncrementExceedanceCountReal
          cut leftEnd rightEnd indexSet U j omega) ^ 2) =
        fun omega =>
          ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
            (positiveIncrementPairExceedanceEvent
              cut leftEnd rightEnd U j r s).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact positiveIncrementExceedanceCountReal_sq_eq_sum_pair_indicator
          cut leftEnd rightEnd indexSet U j omega]
  refine integrable_finsetSum (indexSet j) ?_
  intro r hr
  refine integrable_finsetSum (indexSet j) ?_
  intro s hs
  exact
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_positiveIncrementPairExceedanceEvent
        cut leftEnd rightEnd U j r s)


theorem integral_positiveIncrementExceedanceCountReal
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ) (j : ℕ) :
    (∫ omega,
      positiveIncrementExceedanceCountReal
        cut leftEnd rightEnd indexSet U j omega ∂mu)
      =
    ∑ r ∈ indexSet j,
      mu.real
        (positiveIncrementExceedanceEvent
          cut leftEnd rightEnd U j r) := by
  classical
  rw [show
      (fun omega =>
        positiveIncrementExceedanceCountReal
          cut leftEnd rightEnd indexSet U j omega) =
        fun omega =>
          ∑ r ∈ indexSet j,
            (positiveIncrementExceedanceEvent
              cut leftEnd rightEnd U j r).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact positiveIncrementExceedanceCountReal_eq_sum_indicator
          cut leftEnd rightEnd indexSet U j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun r hr => ?_
    exact
      MeasureTheory.integral_indicator_one
        (measurableSet_positiveIncrementExceedanceEvent
          cut leftEnd rightEnd U j r)
  · intro r hr
    exact
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_positiveIncrementExceedanceEvent
          cut leftEnd rightEnd U j r)


theorem integral_positiveIncrementExceedanceCountReal_sq
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ) (j : ℕ) :
    (∫ omega,
      (positiveIncrementExceedanceCountReal
        cut leftEnd rightEnd indexSet U j omega) ^ 2 ∂mu)
      =
    ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
      mu.real
        (positiveIncrementPairExceedanceEvent
          cut leftEnd rightEnd U j r s) := by
  classical
  rw [show
      (fun omega =>
        (positiveIncrementExceedanceCountReal
          cut leftEnd rightEnd indexSet U j omega) ^ 2) =
        fun omega =>
          ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
            (positiveIncrementPairExceedanceEvent
              cut leftEnd rightEnd U j r s).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact positiveIncrementExceedanceCountReal_sq_eq_sum_pair_indicator
          cut leftEnd rightEnd indexSet U j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun s hs => ?_
      exact
        MeasureTheory.integral_indicator_one
          (measurableSet_positiveIncrementPairExceedanceEvent
            cut leftEnd rightEnd U j r s)
    · intro s hs
      exact
        (integrable_const (1 : ℝ)).indicator
          (measurableSet_positiveIncrementPairExceedanceEvent
            cut leftEnd rightEnd U j r s)
  · intro r hr
    refine integrable_finsetSum (indexSet j) ?_
    intro s hs
    exact
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_positiveIncrementPairExceedanceEvent
          cut leftEnd rightEnd U j r s)


def incrementFewPositiveExceedances
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ) (U : ℕ → ℝ)
    (r : ℕ → ℕ) (j : ℕ) : Set Omega :=
  {omega |
    (positiveIncrementExceedanceSet
      cut leftEnd rightEnd indexSet U omega j).card < r j}






structure PositiveIncrementAbundanceCertificate where
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  U : ℕ → ℝ
  r : ℕ → ℕ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (positiveIncrementExceedanceCountReal
              cut leftEnd rightEnd indexSet U j omega -
            ∫ omega',
              positiveIncrementExceedanceCountReal
                cut leftEnd rightEnd indexSet U j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega,
          positiveIncrementExceedanceCountReal
            cut leftEnd rightEnd indexSet U j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (positiveIncrementExceedanceCountReal
              cut leftEnd rightEnd indexSet U j omega -
            ∫ omega',
              positiveIncrementExceedanceCountReal
                cut leftEnd rightEnd indexSet U j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j




theorem centered_second_le_four_raw_second
    (D : Omega → ℝ)
    (hD_int : Integrable D mu)
    (hD2_int : Integrable (fun omega => D omega ^ 2) mu) :
    (∫ omega, (D omega - ∫ omega, D omega ∂mu) ^ 2 ∂mu)
      ≤ 4 * ∫ omega, D omega ^ 2 ∂mu := by
  let m : ℝ := ∫ omega, D omega ∂mu
  have hpoly : ∀ x : ℝ, (x - m) ^ 2 ≤ 2 * (x ^ 2 + m ^ 2) := by
    intro x
    nlinarith [sq_nonneg (x - m), sq_nonneg (x + m)]
  have hbound_ae :
      (fun omega => (D omega - m) ^ 2) ≤ᵐ[mu]
        (fun omega => 2 * (D omega ^ 2 + m ^ 2)) :=
    ae_of_all _ fun omega => hpoly (D omega)
  have hmajor_int :
      Integrable (fun omega => 2 * (D omega ^ 2 + m ^ 2)) mu := by
    exact (hD2_int.add (integrable_const (m ^ 2))).const_mul 2
  have hcenter_int : Integrable (fun omega => (D omega - m) ^ 2) mu := by
    refine Integrable.mono' hmajor_int ?_ ?_
    · exact (((hD_int.sub (integrable_const m)).aemeasurable.pow_const 2).aestronglyMeasurable)
    · filter_upwards [hbound_ae] with omega homega
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (D omega - m) ^ 2)]
      exact homega
  have hle_int :
      (∫ omega, (D omega - m) ^ 2 ∂mu) ≤
        ∫ omega, 2 * (D omega ^ 2 + m ^ 2) ∂mu :=
    integral_mono_ae hcenter_int hmajor_int hbound_ae
  have hc : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x ^ 2) := by
    simpa using ((by norm_num : Even 2).convexOn_pow (𝕜 := ℝ))
  have hcont : ContinuousOn (fun x : ℝ => x ^ 2) (Set.univ : Set ℝ) := by
    fun_prop
  have hmap : (∀ᵐ omega ∂mu, D omega ∈ (Set.univ : Set ℝ)) := by
    simp
  have hmean2 : m ^ 2 ≤ ∫ omega, D omega ^ 2 ∂mu := by
    simpa [m] using
      ConvexOn.map_integral_le (μ := mu) hc hcont isClosed_univ hmap
        hD_int hD2_int
  have hmajor_eval :
      (∫ omega, 2 * (D omega ^ 2 + m ^ 2) ∂mu)
        = 2 * (∫ omega, D omega ^ 2 ∂mu) + 2 * m ^ 2 := by
    calc
      (∫ omega, 2 * (D omega ^ 2 + m ^ 2) ∂mu)
          = ∫ omega, (2 * D omega ^ 2 + 2 * m ^ 2) ∂mu := by
            congr 1
            ext omega
            ring
      _ = (∫ omega, 2 * D omega ^ 2 ∂mu) +
            ∫ omega, 2 * m ^ 2 ∂mu := by
            rw [integral_add]
            · exact (hD2_int.const_mul 2)
            · exact integrable_const (2 * m ^ 2)
      _ = 2 * (∫ omega, D omega ^ 2 ∂mu) + 2 * m ^ 2 := by
            rw [integral_const_mul 2 (fun omega => D omega ^ 2)]
            simp [integral_const]
  rw [show
      (∫ omega, (D omega - ∫ omega, D omega ∂mu) ^ 2 ∂mu)
        = ∫ omega, (D omega - m) ^ 2 ∂mu by rfl]
  calc
    (∫ omega, (D omega - m) ^ 2 ∂mu)
        ≤ ∫ omega, 2 * (D omega ^ 2 + m ^ 2) ∂mu := hle_int
    _ = 2 * (∫ omega, D omega ^ 2 ∂mu) + 2 * m ^ 2 := hmajor_eval
    _ ≤ 4 * ∫ omega, D omega ^ 2 ∂mu := by nlinarith







structure PositiveIncrementRawSecondMomentCertificate where
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  U : ℕ → ℝ
  r : ℕ → ℕ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  count_integrable :
    ∀ j,
      Integrable
        (positiveIncrementExceedanceCountReal
          cut leftEnd rightEnd indexSet U j)
        mu
  count_sq_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (positiveIncrementExceedanceCountReal
            cut leftEnd rightEnd indexSet U j omega) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega,
          positiveIncrementExceedanceCountReal
            cut leftEnd rightEnd indexSet U j omega ∂mu
  count_raw_second_upper :
    ∀ j,
      (∫ omega,
          (positiveIncrementExceedanceCountReal
            cut leftEnd rightEnd indexSet U j omega) ^ 2 ∂mu)
        ≤ countRawSecond j








structure PositiveIncrementTailProbabilityCertificate where
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  U : ℕ → ℝ
  r : ℕ → ℕ
  tailLower : ℕ → ℕ → ℝ
  pairUpper : ℕ → ℕ → ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  countMean_le_tailLower_sum :
    ∀ j,
      countMean j ≤
        ∑ r ∈ indexSet j, tailLower j r
  pairUpper_sum_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j, pairUpper j r s)
        ≤ countRawSecond j
  tailLower_le_prob :
    ∀ (j r : ℕ), r ∈ indexSet j →
      tailLower j r ≤
        mu.real
          (positiveIncrementExceedanceEvent
            cut leftEnd rightEnd U j r)
  pair_prob_le_pairUpper :
    ∀ (j r s : ℕ), r ∈ indexSet j → s ∈ indexSet j →
      mu.real
        (positiveIncrementPairExceedanceEvent
          cut leftEnd rightEnd U j r s)
        ≤ pairUpper j r s








structure PositiveIncrementUniformTailProbabilityCertificate where
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  U : ℕ → ℝ
  r : ℕ → ℕ
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _r ∈ indexSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        if r = s then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ (j r : ℕ), r ∈ indexSet j →
      beta j ≤
        mu.real
          (positiveIncrementExceedanceEvent
            cut leftEnd rightEnd U j r)
  tail_prob_le_tailUpper :
    ∀ (j r : ℕ), r ∈ indexSet j →
      mu.real
        (positiveIncrementExceedanceEvent
          cut leftEnd rightEnd U j r)
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ (j r s : ℕ), r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real
        (positiveIncrementPairExceedanceEvent
          cut leftEnd rightEnd U j r s)
        ≤ pairUpper j




noncomputable def positiveIncrementTailProbabilityCertificate_of_uniform
    (h : PositiveIncrementUniformTailProbabilityCertificate) :
    PositiveIncrementTailProbabilityCertificate where
  cut := h.cut
  leftEnd := h.leftEnd
  rightEnd := h.rightEnd
  indexSet := h.indexSet
  U := h.U
  r := h.r
  tailLower := fun j _r => h.beta j
  pairUpper := fun j r s =>
    if r = s then h.tailUpper j else h.pairUpper j
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  countMean_le_tailLower_sum := h.countMean_le_beta_sum
  pairUpper_sum_le_countRawSecond := h.pairBudget_le_countRawSecond
  tailLower_le_prob := h.beta_le_tail_prob
  pair_prob_le_pairUpper := by
    intro j r s hr hs
    by_cases hrs : r = s
    · subst s
      have hsubset :
          positiveIncrementPairExceedanceEvent
              h.cut h.leftEnd h.rightEnd h.U j r r ⊆
            positiveIncrementExceedanceEvent
              h.cut h.leftEnd h.rightEnd h.U j r := by
        intro omega homega
        exact homega.1
      have hdiag :
          mu.real
              (positiveIncrementPairExceedanceEvent
                h.cut h.leftEnd h.rightEnd h.U j r r)
            ≤
          mu.real
              (positiveIncrementExceedanceEvent
                h.cut h.leftEnd h.rightEnd h.U j r) :=
        measureReal_mono hsubset
      simpa using (hdiag.trans (h.tail_prob_le_tailUpper j r hr))
    · simpa [hrs] using h.offdiag_pair_prob_le_pairUpper j r s hr hs hrs






noncomputable def positiveIncrementRawSecondMomentCertificate_of_tailProbability
    (h : PositiveIncrementTailProbabilityCertificate) :
    PositiveIncrementRawSecondMomentCertificate where
  cut := h.cut
  leftEnd := h.leftEnd
  rightEnd := h.rightEnd
  indexSet := h.indexSet
  U := h.U
  r := h.r
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  count_integrable := by
    intro j
    exact integrable_positiveIncrementExceedanceCountReal
      h.cut h.leftEnd h.rightEnd h.indexSet h.U j
  count_sq_integrable := by
    intro j
    exact integrable_positiveIncrementExceedanceCountReal_sq
      h.cut h.leftEnd h.rightEnd h.indexSet h.U j
  count_mean_lower := by
    intro j
    calc
      h.countMean j
          ≤ ∑ r ∈ h.indexSet j, h.tailLower j r :=
            h.countMean_le_tailLower_sum j
      _ ≤
          ∑ r ∈ h.indexSet j,
            mu.real
              (positiveIncrementExceedanceEvent
                h.cut h.leftEnd h.rightEnd h.U j r) := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact h.tailLower_le_prob j r hr
      _ =
          ∫ omega,
            positiveIncrementExceedanceCountReal
              h.cut h.leftEnd h.rightEnd h.indexSet h.U j omega ∂mu := by
            exact
              (integral_positiveIncrementExceedanceCountReal
                h.cut h.leftEnd h.rightEnd h.indexSet h.U j).symm
  count_raw_second_upper := by
    intro j
    calc
      (∫ omega,
          (positiveIncrementExceedanceCountReal
            h.cut h.leftEnd h.rightEnd h.indexSet h.U j omega) ^ 2 ∂mu)
          =
          ∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
            mu.real
              (positiveIncrementPairExceedanceEvent
                h.cut h.leftEnd h.rightEnd h.U j r s) :=
            integral_positiveIncrementExceedanceCountReal_sq
              h.cut h.leftEnd h.rightEnd h.indexSet h.U j
      _ ≤
          ∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
            h.pairUpper j r s := by
            refine Finset.sum_le_sum fun r hr => ?_
            refine Finset.sum_le_sum fun s hs => ?_
            exact h.pair_prob_le_pairUpper j r s hr hs
      _ ≤ h.countRawSecond j :=
            h.pairUpper_sum_le_countRawSecond j



noncomputable def positiveIncrementAbundanceCertificate_of_rawSecond
    (h : PositiveIncrementRawSecondMomentCertificate) :
    PositiveIncrementAbundanceCertificate where
  cut := h.cut
  leftEnd := h.leftEnd
  rightEnd := h.rightEnd
  indexSet := h.indexSet
  U := h.U
  r := h.r
  countMean := h.countMean
  countSecond := fun j => 4 * h.countRawSecond j
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  count_centered_second_integrable := by
    intro j
    let D : Omega → ℝ :=
      positiveIncrementExceedanceCountReal
        h.cut h.leftEnd h.rightEnd h.indexSet h.U j
    have hmajor_int :
        Integrable (fun omega => 2 *
          (D omega ^ 2 + (∫ omega, D omega ∂mu) ^ 2)) mu := by
      exact ((h.count_sq_integrable j).add
        (integrable_const ((∫ omega, D omega ∂mu) ^ 2))).const_mul 2
    refine Integrable.mono' hmajor_int ?_ ?_
    · exact
        ((((h.count_integrable j).sub
          (integrable_const (∫ omega, D omega ∂mu))).aemeasurable.pow_const 2).aestronglyMeasurable)
    · filter_upwards [] with omega
      rw [Real.norm_eq_abs,
        abs_of_nonneg
          (by positivity :
            0 ≤ (D omega - ∫ omega, D omega ∂mu) ^ 2)]
      have hpoly :
          (D omega - ∫ omega, D omega ∂mu) ^ 2 ≤
            2 * (D omega ^ 2 + (∫ omega, D omega ∂mu) ^ 2) := by
        nlinarith [sq_nonneg (D omega - ∫ omega, D omega ∂mu),
          sq_nonneg (D omega + ∫ omega, D omega ∂mu)]
      exact hpoly
  count_mean_lower := h.count_mean_lower
  count_centered_second_upper := by
    intro j
    let D : Omega → ℝ :=
      positiveIncrementExceedanceCountReal
        h.cut h.leftEnd h.rightEnd h.indexSet h.U j
    calc
      (∫ omega,
          (D omega - ∫ omega', D omega' ∂mu) ^ 2 ∂mu)
          ≤ 4 * ∫ omega, D omega ^ 2 ∂mu :=
            centered_second_le_four_raw_second
              (D := D) (h.count_integrable j) (h.count_sq_integrable j)
      _ ≤ 4 * h.countRawSecond j := by
            exact mul_le_mul_of_nonneg_left
              (h.count_raw_second_upper j) (by norm_num : (0 : ℝ) ≤ 4)


theorem measure_incrementFewPositiveExceedances_le
    (h : PositiveIncrementAbundanceCertificate) (j : ℕ) :
    mu (incrementFewPositiveExceedances
      h.cut h.leftEnd h.rightEnd h.indexSet h.U h.r j)
      ≤ ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2) := by
  let R : Omega → ℝ :=
    positiveIncrementExceedanceCountReal
      h.cut h.leftEnd h.rightEnd h.indexSet h.U j
  let few : Set Omega :=
    incrementFewPositiveExceedances
      h.cut h.leftEnd h.rightEnd h.indexSet h.U h.r j
  have hfew_subset :
      few ⊆ {omega | R omega < h.countMean j / 2} := by
    intro omega hfew
    have hcard_lt :
        ((positiveIncrementExceedanceSet
            h.cut h.leftEnd h.rightEnd h.indexSet h.U omega j).card : ℝ)
          < (h.r j : ℝ) :=
      Nat.cast_lt.mpr hfew
    have hRdef :
        R omega =
          ((positiveIncrementExceedanceSet
            h.cut h.leftEnd h.rightEnd h.indexSet h.U omega j).card : ℝ) :=
      rfl
    change R omega < h.countMean j / 2
    rw [hRdef]
    exact lt_of_lt_of_le hcard_lt (h.r_le_half_countMean j)
  calc
    mu few ≤ mu {omega | R omega < h.countMean j / 2} :=
      measure_mono hfew_subset
    _ ≤ ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2) := by
      exact measure_lt_half_mean_le_centered_second
        (R := R) (m := h.countMean j) (V := h.countSecond j)
        (h.countMean_pos j)
        (by simpa [R] using h.count_centered_second_integrable j)
        (by simpa [R] using h.count_mean_lower j)
        (by simpa [R] using h.count_centered_second_upper j)


def selectedLeftBad
    (leftEnd : ℕ → ℕ → ℕ) (bufferLeft : ℕ → ℝ)
    (selector : ℕ → Omega → ℕ) (j : ℕ) : Set Omega :=
  {omega | leftValue leftEnd omega j (selector j omega) < -bufferLeft j}


def selectedRemainderBad
    (cut : ℕ → ℕ) (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (bufferErr : ℕ → ℝ) (selector : ℕ → Omega → ℕ)
    (j : ℕ) : Set Omega :=
  {omega |
    remainderError cut leftEnd rightEnd omega j (selector j omega) <
      -bufferErr j}



theorem blockFailure_subset_increment_few_union_selected_bad
    (lo hi cut : ℕ → ℕ)
    (leftEnd rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ)
    (selector : ℕ → Omega → ℕ)
    (M U bufferLeft bufferErr : ℕ → ℝ)
    (r : ℕ → ℕ) (j : ℕ)
    (rightEnd_in_block :
      ∀ r, r ∈ indexSet j → rightEnd j r ∈ Finset.Icc (lo j) (hi j))
    (hmargin : M j + bufferLeft j + bufferErr j ≤ U j)
    (selector_mem_of_not_few :
      ∀ omega,
        omega ∉ incrementFewPositiveExceedances
          cut leftEnd rightEnd indexSet U r j →
        selector j omega ∈
          positiveIncrementExceedanceSet
            cut leftEnd rightEnd indexSet U omega j) :
    blockFailure lo hi M j ⊆
      incrementFewPositiveExceedances cut leftEnd rightEnd indexSet U r j ∪
        (selectedLeftBad leftEnd bufferLeft selector j ∪
          selectedRemainderBad cut leftEnd rightEnd bufferErr selector j) := by
  intro omega hfail
  by_cases hfew :
      omega ∈ incrementFewPositiveExceedances
        cut leftEnd rightEnd indexSet U r j
  · exact Or.inl hfew
  · right
    by_cases hleftbad :
        omega ∈ selectedLeftBad leftEnd bufferLeft selector j
    · exact Or.inl hleftbad
    · right
      by_cases herrbad :
          omega ∈ selectedRemainderBad
            cut leftEnd rightEnd bufferErr selector j
      · exact herrbad
      · exfalso
        have hsel_mem :=
          selector_mem_of_not_few omega hfew
        rw [mem_positiveIncrementExceedanceSet] at hsel_mem
        rcases hsel_mem with ⟨hsel_index, hlarge⟩
        have hleft :
            -bufferLeft j ≤
              leftValue leftEnd omega j (selector j omega) :=
          not_lt.mp hleftbad
        have herr :
            -bufferErr j ≤
              remainderError cut leftEnd rightEnd omega j (selector j omega) :=
          not_lt.mp herrbad
        have hright :
            M j ≤ rightValue rightEnd omega j (selector j omega) :=
          rightValue_ge_of_positiveIncrementSuccess
            cut leftEnd rightEnd M U bufferLeft bufferErr omega j
            (selector j omega) hmargin ⟨hlarge, hleft, herr⟩
        have hblock : blockSuccess lo hi M omega j :=
          ⟨rightEnd j (selector j omega),
            rightEnd_in_block (selector j omega) hsel_index,
            hright⟩
        exact hfail hblock






structure OneSidedIncrementBridgeCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  selector : ℕ → Omega → ℕ
  M : ℕ → ℝ
  U : ℕ → ℝ
  bufferLeft : ℕ → ℝ
  bufferErr : ℕ → ℝ
  r : ℕ → ℕ
  failIncrement : ℕ → ℝ≥0∞
  failLeft : ℕ → ℝ≥0∞
  failRemainder : ℕ → ℝ≥0∞
  r_pos : ∀ j, 0 < r j
  rightEnd_in_block :
    ∀ j r, r ∈ indexSet j → rightEnd j r ∈ Finset.Icc (lo j) (hi j)
  margin : ∀ j, M j + bufferLeft j + bufferErr j ≤ U j
  selector_mem_of_not_few :
    ∀ j omega,
      omega ∉ incrementFewPositiveExceedances
        cut leftEnd rightEnd indexSet U r j →
      selector j omega ∈
        positiveIncrementExceedanceSet
          cut leftEnd rightEnd indexSet U omega j
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j, (failIncrement j + failLeft j + failRemainder j)) ≠ ⊤
  prob_few_increment :
    ∀ j,
      mu (incrementFewPositiveExceedances
        cut leftEnd rightEnd indexSet U r j) ≤ failIncrement j
  prob_selected_left_bad :
    ∀ j,
      mu (selectedLeftBad leftEnd bufferLeft selector j) ≤ failLeft j
  prob_selected_remainder_bad :
    ∀ j,
      mu (selectedRemainderBad
        cut leftEnd rightEnd bufferErr selector j) ≤ failRemainder j



structure OneSidedIncrementBridgeAbundanceCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  selector : ℕ → Omega → ℕ
  M : ℕ → ℝ
  U : ℕ → ℝ
  bufferLeft : ℕ → ℝ
  bufferErr : ℕ → ℝ
  r : ℕ → ℕ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  failLeft : ℕ → ℝ≥0∞
  failRemainder : ℕ → ℝ≥0∞
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  rightEnd_in_block :
    ∀ j r, r ∈ indexSet j → rightEnd j r ∈ Finset.Icc (lo j) (hi j)
  margin : ∀ j, M j + bufferLeft j + bufferErr j ≤ U j
  selector_mem_of_not_few :
    ∀ j omega,
      omega ∉ incrementFewPositiveExceedances
        cut leftEnd rightEnd indexSet U r j →
      selector j omega ∈
        positiveIncrementExceedanceSet
          cut leftEnd rightEnd indexSet U omega j
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (positiveIncrementExceedanceCountReal
              cut leftEnd rightEnd indexSet U j omega -
            ∫ omega',
              positiveIncrementExceedanceCountReal
                cut leftEnd rightEnd indexSet U j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega,
          positiveIncrementExceedanceCountReal
            cut leftEnd rightEnd indexSet U j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (positiveIncrementExceedanceCountReal
              cut leftEnd rightEnd indexSet U j omega -
            ∫ omega',
              positiveIncrementExceedanceCountReal
                cut leftEnd rightEnd indexSet U j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j
  fail_summable :
    (∑' j,
      (ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failLeft j + failRemainder j)) ≠ ⊤
  prob_selected_left_bad :
    ∀ j,
      mu (selectedLeftBad leftEnd bufferLeft selector j) ≤ failLeft j
  prob_selected_remainder_bad :
    ∀ j,
      mu (selectedRemainderBad
        cut leftEnd rightEnd bufferErr selector j) ≤ failRemainder j



noncomputable def oneSidedIncrementBridgeCertificate_of_abundance
    (h : OneSidedIncrementBridgeAbundanceCertificate) :
    OneSidedIncrementBridgeCertificate where
  lo := h.lo
  hi := h.hi
  cut := h.cut
  leftEnd := h.leftEnd
  rightEnd := h.rightEnd
  indexSet := h.indexSet
  selector := h.selector
  M := h.M
  U := h.U
  bufferLeft := h.bufferLeft
  bufferErr := h.bufferErr
  r := h.r
  failIncrement := fun j =>
    ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2)
  failLeft := h.failLeft
  failRemainder := h.failRemainder
  r_pos := h.r_pos
  rightEnd_in_block := h.rightEnd_in_block
  margin := h.margin
  selector_mem_of_not_few := h.selector_mem_of_not_few
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_few_increment := by
    intro j
    exact measure_incrementFewPositiveExceedances_le
      ({ cut := h.cut
         leftEnd := h.leftEnd
         rightEnd := h.rightEnd
         indexSet := h.indexSet
         U := h.U
         r := h.r
         countMean := h.countMean
         countSecond := h.countSecond
         r_pos := h.r_pos
         countMean_pos := h.countMean_pos
         r_le_half_countMean := h.r_le_half_countMean
         count_centered_second_integrable :=
           h.count_centered_second_integrable
         count_mean_lower := h.count_mean_lower
         count_centered_second_upper :=
           h.count_centered_second_upper } :
        PositiveIncrementAbundanceCertificate) j
  prob_selected_left_bad := h.prob_selected_left_bad
  prob_selected_remainder_bad := h.prob_selected_remainder_bad



noncomputable def positiveBlockOmega_of_oneSidedIncrementBridgeCertificate
    (h : OneSidedIncrementBridgeCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := fun j => h.failIncrement j + h.failLeft j + h.failRemainder j
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    let few :=
      incrementFewPositiveExceedances
        h.cut h.leftEnd h.rightEnd h.indexSet h.U h.r j
    let leftBad :=
      selectedLeftBad h.leftEnd h.bufferLeft h.selector j
    let remBad :=
      selectedRemainderBad
        h.cut h.leftEnd h.rightEnd h.bufferErr h.selector j
    calc
      mu (blockFailure h.lo h.hi h.M j)
          ≤ mu (few ∪ (leftBad ∪ remBad)) := by
            exact
              measure_mono
                (blockFailure_subset_increment_few_union_selected_bad
                  h.lo h.hi h.cut h.leftEnd h.rightEnd h.indexSet
                  h.selector h.M h.U h.bufferLeft h.bufferErr h.r j
                  (h.rightEnd_in_block j)
                  (h.margin j)
                  (h.selector_mem_of_not_few j))
      _ ≤ mu few + mu (leftBad ∪ remBad) :=
            measure_union_le _ _
      _ ≤ mu few + (mu leftBad + mu remBad) :=
            (add_le_add) (le_refl _) (measure_union_le _ _)
      _ ≤ h.failIncrement j + (h.failLeft j + h.failRemainder j) :=
            (add_le_add)
              (h.prob_few_increment j)
              (add_le_add
                (h.prob_selected_left_bad j)
                (h.prob_selected_remainder_bad j))
      _ = h.failIncrement j + h.failLeft j + h.failRemainder j := by
            rw [add_assoc]




noncomputable def positiveBlockOmega_of_oneSidedIncrementBridgeAbundanceCertificate
    (h : OneSidedIncrementBridgeAbundanceCertificate) :
    PositiveBlockOmega :=
  positiveBlockOmega_of_oneSidedIncrementBridgeCertificate
    (oneSidedIncrementBridgeCertificate_of_abundance h)


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPrimeBlockAsymptotic.lean.
section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators Interval

noncomputable section

namespace Erdos
namespace Problem520













noncomputable def reciprocalPrimeKernel (x : ℝ) : ℝ :=
  (x * Real.log x)⁻¹

noncomputable def reciprocalPrimeKernelDeriv (x : ℝ) : ℝ :=
  -(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)

theorem hasDerivAt_reciprocalPrimeKernel
    {x : ℝ} (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    HasDerivAt reciprocalPrimeKernel (reciprocalPrimeKernelDeriv x) x := by
  have hprod : HasDerivAt (fun y : ℝ ↦ y * Real.log y)
      (Real.log x + 1) x := by
    convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hx) using 1
    · rfl
    · dsimp only [id_eq]
      field_simp <;> ring
  have hinv := hprod.inv (mul_ne_zero hx hlog)
  unfold reciprocalPrimeKernel reciprocalPrimeKernelDeriv
  convert hinv using 1
  field_simp

theorem deriv_reciprocalPrimeKernel
    {x : ℝ} (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv reciprocalPrimeKernel x = reciprocalPrimeKernelDeriv x :=
  (hasDerivAt_reciprocalPrimeKernel hx hlog).deriv

theorem integral_reciprocalPrimeKernel
    {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    (∫ x in A..B, reciprocalPrimeKernel x) =
      Real.log (Real.log B) - Real.log (Real.log A) := by
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hB : 1 < B := hA.trans_le hAB
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hint : IntervalIntegrable reciprocalPrimeKernel volume A B := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hxIcc : x ∈ Set.Icc A B := by
      simpa [Set.uIcc_of_le hAB] using hx
    have hx1 : 1 < x := hA.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    unfold reciprocalPrimeKernel
    exact (continuousAt_id.mul (Real.continuousAt_log hx0)).inv₀
      (mul_ne_zero hx0 hlogx)
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := A) (b := B)
    (f := fun x : ℝ ↦ Real.log (Real.log x))
    (f' := reciprocalPrimeKernel)
    (fun x hx ↦ by
      have hxIcc : x ∈ Set.Icc A B := by
        simpa [Set.uIcc_of_le hAB] using hx
      have hx1 : 1 < x := hA.trans_le hxIcc.1
      have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
      have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
      unfold reciprocalPrimeKernel
      convert (Real.hasDerivAt_log hx0).log hlogx using 1 <;> field_simp)
    hint
  exact hfund

set_option maxHeartbeats 800000 in


theorem freshReciprocalSum_eq_thetaError_abel
    {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    freshReciprocalSum A B =
      (Real.log (Real.log (B : ℝ)) -
          Real.log (Real.log (A : ℝ))) +
        reciprocalPrimeKernel B * thetaError B -
        reciprocalPrimeKernel A * thetaError A -
        ∫ x in (A : ℝ)..B,
          reciprocalPrimeKernelDeriv x * thetaError x := by
  have hAreal : (1 : ℝ) < A := by exact_mod_cast hA
  have hApos : (0 : ℝ) < A := zero_lt_one.trans hAreal
  have hBreal : (1 : ℝ) < B := hAreal.trans_le (by exact_mod_cast hAB)
  have hBpos : (0 : ℝ) < B := zero_lt_one.trans hBreal
  have hABreal : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hdiff : ∀ x ∈ Set.Icc (A : ℝ) B,
      DifferentiableAt ℝ reciprocalPrimeKernel x := by
    intro x hx
    have hx1 : 1 < x := hAreal.trans_le hx.1
    exact (hasDerivAt_reciprocalPrimeKernel
      (ne_of_gt (zero_lt_one.trans hx1))
      (ne_of_gt (Real.log_pos hx1))).differentiableAt
  have hderivEq : ∀ x ∈ Set.Icc (A : ℝ) B,
      deriv reciprocalPrimeKernel x = reciprocalPrimeKernelDeriv x := by
    intro x hx
    have hx1 : 1 < x := hAreal.trans_le hx.1
    exact deriv_reciprocalPrimeKernel
      (ne_of_gt (zero_lt_one.trans hx1))
      (ne_of_gt (Real.log_pos hx1))
  have hDcont : ContinuousOn reciprocalPrimeKernelDeriv
      (Set.Icc (A : ℝ) B) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx1 : 1 < x := hAreal.trans_le hx.1
    have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
    have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    unfold reciprocalPrimeKernelDeriv
    exact ((Real.continuousAt_log hx0).add continuousAt_const).neg.div
      ((continuousAt_id.pow 2).mul ((Real.continuousAt_log hx0).pow 2))
      (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hlog))
  have hfint : IntegrableOn (deriv reciprocalPrimeKernel)
      (Set.Icc (A : ℝ) B) :=
    hDcont.integrableOn_Icc.congr_fun
      (fun x hx ↦ (hderivEq x hx).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul'
    primeLogCoeff hAB hdiff hfint
  rw [sum_primeLogCoeff_Icc_nat, sum_primeLogCoeff_Icc_nat] at habel
  simp_rw [sum_primeLogCoeff_Icc] at habel
  rw [← intervalIntegral.integral_of_le hABreal] at habel
  have hthetaInt : IntegrableOn
      (fun x : ℝ ↦ reciprocalPrimeKernelDeriv x * Chebyshev.theta x)
      (Set.Icc (A : ℝ) B) := by
    have hbase := integrableOn_mul_sum_Icc (m := 0) primeLogCoeff
      (show (0 : ℝ) ≤ A by positivity) hfint
    exact hbase.congr_fun (fun x hx ↦ by
      dsimp only
      rw [hderivEq x hx, sum_primeLogCoeff_Icc]) measurableSet_Icc
  have hxInt : IntegrableOn
      (fun x : ℝ ↦ reciprocalPrimeKernelDeriv x * x)
      (Set.Icc (A : ℝ) B) :=
    (hDcont.mul continuousOn_id).integrableOn_Icc
  have herrInt : IntegrableOn
      (fun x : ℝ ↦ reciprocalPrimeKernelDeriv x * thetaError x)
      (Set.Icc (A : ℝ) B) := by
    have hsub := hthetaInt.sub hxInt
    exact hsub.congr_fun (fun x hx ↦ by
      change reciprocalPrimeKernelDeriv x * Chebyshev.theta x -
          reciprocalPrimeKernelDeriv x * x =
        reciprocalPrimeKernelDeriv x * thetaError x
      unfold thetaError
      ring) measurableSet_Icc
  have hkernelInt : IntegrableOn reciprocalPrimeKernel
      (Set.Icc (A : ℝ) B) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    have hx1 : 1 < x := hAreal.trans_le hx.1
    exact (hasDerivAt_reciprocalPrimeKernel
      (ne_of_gt (zero_lt_one.trans hx1))
      (ne_of_gt (Real.log_pos hx1))).continuousAt.continuousWithinAt
  have hDinterval : IntervalIntegrable reciprocalPrimeKernelDeriv volume
      (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact hDcont.integrableOn_Icc
  have hxInterval : IntervalIntegrable
      (fun x : ℝ ↦ reciprocalPrimeKernelDeriv x * x) volume (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact hxInt
  have herrInterval : IntervalIntegrable
      (fun x : ℝ ↦ reciprocalPrimeKernelDeriv x * thetaError x)
      volume (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact herrInt
  have hkernelInterval : IntervalIntegrable reciprocalPrimeKernel volume
      (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact hkernelInt
  have hibp :
      (∫ x in (A : ℝ)..B,
          reciprocalPrimeKernelDeriv x * x + reciprocalPrimeKernel x) =
        reciprocalPrimeKernel B * B - reciprocalPrimeKernel A * A := by
    have hibp' := intervalIntegral.integral_deriv_mul_eq_sub
      (a := (A : ℝ)) (b := (B : ℝ))
      (u := reciprocalPrimeKernel) (v := fun x : ℝ ↦ x)
      (u' := reciprocalPrimeKernelDeriv) (v' := fun _ : ℝ ↦ 1)
      (fun x hx ↦ hasDerivAt_reciprocalPrimeKernel
        (ne_of_gt (zero_lt_one.trans <|
          lt_of_lt_of_le (lt_min hAreal hBreal) hx.1))
        (ne_of_gt (Real.log_pos <|
          lt_of_lt_of_le (lt_min hAreal hBreal) hx.1)))
      (fun x _ ↦ hasDerivAt_id x)
      hDinterval continuousOn_const.intervalIntegrable
    simpa only [mul_one] using hibp'
  have hsplit :
      (∫ x in (A : ℝ)..B,
          reciprocalPrimeKernelDeriv x * Chebyshev.theta x) =
        (∫ x in (A : ℝ)..B, reciprocalPrimeKernelDeriv x * x) +
          ∫ x in (A : ℝ)..B,
            reciprocalPrimeKernelDeriv x * thetaError x := by
    rw [← intervalIntegral.integral_add hxInterval herrInterval]
    apply intervalIntegral.integral_congr
    intro x hx
    unfold thetaError
    ring
  have hderivIntegral :
      (∫ x in (A : ℝ)..B,
          deriv reciprocalPrimeKernel x * Chebyshev.theta x) =
        ∫ x in (A : ℝ)..B,
          reciprocalPrimeKernelDeriv x * Chebyshev.theta x := by
    apply intervalIntegral.integral_congr
    intro x hx
    change deriv reciprocalPrimeKernel x * Chebyshev.theta x =
      reciprocalPrimeKernelDeriv x * Chebyshev.theta x
    rw [hderivEq x (by
      simpa [Set.uIcc_of_le hABreal] using hx)]
  have hmain := integral_reciprocalPrimeKernel hAreal hABreal
  have hsum : freshReciprocalSum A B =
      ∑ n ∈ Finset.Ioc A B,
        reciprocalPrimeKernel n * primeLogCoeff n := by
    rw [freshReciprocalSum, freshPrimes_eq_Ioc_filter_prime,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp only [hp, if_true, primeLogCoeff, reciprocalPrimeKernel]
      have hnPos : (0 : ℝ) < n := by exact_mod_cast hp.pos
      have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos <| by
        exact_mod_cast hp.one_lt).ne'
      field_simp
    · simp [hp, primeLogCoeff]
  rw [hderivIntegral] at habel
  rw [hsplit] at habel
  rw [intervalIntegral.integral_add hxInterval hkernelInterval] at hibp
  have hxEval :
      (∫ x in (A : ℝ)..B, reciprocalPrimeKernelDeriv x * x) =
        reciprocalPrimeKernel B * B - reciprocalPrimeKernel A * A -
          ∫ x in (A : ℝ)..B, reciprocalPrimeKernel x := by
    linarith [hibp]
  rw [hsum, habel, hxEval, hmain]
  unfold thetaError
  ring

theorem log_log_nat_square_sub_log_log_eq_log_two
    {A : ℕ} (hA : 1 < A) :
    Real.log (Real.log ((A ^ 2 : ℕ) : ℝ)) -
        Real.log (Real.log (A : ℝ)) = Real.log 2 := by
  have hlog : Real.log (A : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hA)).ne'
  push_cast
  rw [Real.log_pow]
  norm_num
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlog]
  ring

theorem invLog_nat_square_eq_half
    {A : ℕ} (hA : 1 < A) :
    invLog ((A ^ 2 : ℕ) : ℝ) = (1 / 2 : ℝ) * invLog A := by
  have hlog : Real.log (A : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hA)).ne'
  push_cast
  unfold invLog
  rw [Real.log_pow]
  norm_num
  field_simp

noncomputable def reciprocalPrimeErrorPrimitive (x : ℝ) : ℝ :=
  Real.log (Real.log x) - invLog x

theorem hasDerivAt_reciprocalPrimeErrorPrimitive
    {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalPrimeErrorPrimitive
      (-reciprocalPrimeKernelDeriv x * x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hloglog : HasDerivAt (fun y : ℝ ↦ Real.log (Real.log y))
      (reciprocalPrimeKernel x) x := by
    unfold reciprocalPrimeKernel
    convert (Real.hasDerivAt_log hx0).log hlog using 1
    field_simp
  have hinv := hasDerivAt_invLog hx0 hlog
  unfold reciprocalPrimeErrorPrimitive
  convert hloglog.sub hinv using 1
  unfold reciprocalPrimeKernel reciprocalPrimeKernelDeriv invLogDeriv
  field_simp
  ring

theorem integral_neg_reciprocalPrimeKernelDeriv_mul_id_square
    {A : ℕ} (hA : 2 ≤ A) :
    (∫ x in (A : ℝ)..(A ^ 2 : ℕ),
        -reciprocalPrimeKernelDeriv x * x) =
      Real.log 2 + (1 / 2 : ℝ) * invLog A := by
  have hAone : 1 < A := by omega
  have hAoneReal : (1 : ℝ) < A := by exact_mod_cast hAone
  have hAB : (A : ℝ) ≤ (A ^ 2 : ℕ) := by
    exact_mod_cast (show A ≤ A ^ 2 by nlinarith)
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ -reciprocalPrimeKernelDeriv x * x)
      volume (A : ℝ) (A ^ 2 : ℕ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hxIcc := hx
    rw [Set.uIcc_of_le hAB] at hxIcc
    have hx1 : 1 < x := hAoneReal.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    unfold reciprocalPrimeKernelDeriv
    fun_prop (disch := aesop)
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (A : ℝ)) (b := ((A ^ 2 : ℕ) : ℝ))
    (f := reciprocalPrimeErrorPrimitive)
    (f' := fun x : ℝ ↦ -reciprocalPrimeKernelDeriv x * x)
    (fun x hx ↦ by
      have hxIcc := hx
      rw [Set.uIcc_of_le hAB] at hxIcc
      exact hasDerivAt_reciprocalPrimeErrorPrimitive
        (hAoneReal.trans_le hxIcc.1))
    hint
  rw [hfund]
  unfold reciprocalPrimeErrorPrimitive
  have hlogDiff := log_log_nat_square_sub_log_log_eq_log_two hAone
  have hinvSq := invLog_nat_square_eq_half hAone
  rw [hinvSq]
  linarith

theorem reciprocalPrimeKernelDeriv_nonpos
    {x : ℝ} (hx : 1 < x) :
    reciprocalPrimeKernelDeriv x ≤ 0 := by
  unfold reciprocalPrimeKernelDeriv
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hnum : 0 ≤ Real.log x + 1 :=
    (add_nonneg) hlogpos.le (by norm_num)
  have hden : 0 ≤ x ^ 2 * Real.log x ^ 2 :=
    mul_nonneg (sq_nonneg x) (sq_nonneg (Real.log x))
  simpa only [neg_div] using neg_nonpos.mpr (div_nonneg hnum hden)

theorem abs_reciprocalPrimeKernel_mul_thetaError_le
    {x delta : ℝ} (hx : 1 < x) (hdelta : 0 ≤ delta)
    (herror : |thetaError x| ≤ delta * x) :
    |reciprocalPrimeKernel x * thetaError x| ≤ delta * invLog x := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hkernel : 0 < reciprocalPrimeKernel x := by
    unfold reciprocalPrimeKernel
    positivity
  rw [abs_mul, abs_of_pos hkernel]
  calc
    reciprocalPrimeKernel x * |thetaError x| ≤
        reciprocalPrimeKernel x * (delta * x) :=
      mul_le_mul_of_nonneg_left herror hkernel.le
    _ = delta * invLog x := by
      unfold reciprocalPrimeKernel invLog
      field_simp




theorem abs_freshReciprocalSum_square_sub_log_two_le_of_thetaError
    {A : ℕ} (hA : 2 ≤ A)
    (hlogA : (1 : ℝ) ≤ Real.log (A : ℝ))
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (herror : ∀ x ∈ Set.Icc (A : ℝ) (A ^ 2 : ℕ),
      |thetaError x| ≤ delta * x) :
    |freshReciprocalSum A (A ^ 2) - Real.log 2| ≤ 4 * delta := by
  have hAone : 1 < A := by omega
  have hAoneReal : (1 : ℝ) < A := by exact_mod_cast hAone
  have hApos : (0 : ℝ) < A := zero_lt_one.trans hAoneReal
  have hABNat : A ≤ A ^ 2 := by nlinarith
  have hAB : (A : ℝ) ≤ (A ^ 2 : ℕ) := by exact_mod_cast hABNat
  have hlogApos : 0 < Real.log (A : ℝ) := Real.log_pos hAoneReal
  have hinvApos : 0 < invLog (A : ℝ) := invLog_pos hAoneReal
  have hinvAle : invLog (A : ℝ) ≤ 1 := by
    unfold invLog
    exact (inv_le_one₀ hlogApos).2 hlogA
  have hmain := freshReciprocalSum_eq_thetaError_abel hA hABNat
  rw [log_log_nat_square_sub_log_log_eq_log_two hAone] at hmain
  have hA_mem : (A : ℝ) ∈ Set.Icc (A : ℝ) (A ^ 2 : ℕ) :=
    ⟨le_rfl, hAB⟩
  have hB_mem : ((A ^ 2 : ℕ) : ℝ) ∈
      Set.Icc (A : ℝ) (A ^ 2 : ℕ) := ⟨hAB, le_rfl⟩
  have hboundA :
      |reciprocalPrimeKernel A * thetaError A| ≤ delta := by
    have h := abs_reciprocalPrimeKernel_mul_thetaError_le
      hAoneReal hdelta (herror A hA_mem)
    exact h.trans (by nlinarith)
  have hBone : 1 < (A ^ 2 : ℕ) := hAone.trans_le hABNat
  have hboundB :
      |reciprocalPrimeKernel (A ^ 2 : ℕ) * thetaError (A ^ 2 : ℕ)| ≤
        delta := by
    have h := abs_reciprocalPrimeKernel_mul_thetaError_le
      (by exact_mod_cast hBone) hdelta (herror (A ^ 2 : ℕ) hB_mem)
    rw [invLog_nat_square_eq_half hAone] at h
    exact h.trans (by nlinarith)
  have hmajorInt : IntervalIntegrable
      (fun x : ℝ ↦ delta * (-reciprocalPrimeKernelDeriv x * x))
      volume (A : ℝ) (A ^ 2 : ℕ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hxIcc := hx
    rw [Set.uIcc_of_le hAB] at hxIcc
    have hx1 : 1 < x := hAoneReal.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    unfold reciprocalPrimeKernelDeriv
    fun_prop (disch := aesop)
  have hpoint : ∀ x ∈ Set.Ioc (A : ℝ) (A ^ 2 : ℕ),
      |reciprocalPrimeKernelDeriv x * thetaError x| ≤
        delta * (-reciprocalPrimeKernelDeriv x * x) := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (A : ℝ) (A ^ 2 : ℕ) := ⟨hx.1.le, hx.2⟩
    have hx1 : 1 < x := hAoneReal.trans hx.1
    have hDnonpos := reciprocalPrimeKernelDeriv_nonpos hx1
    rw [abs_mul, abs_of_nonpos hDnonpos]
    calc
      -reciprocalPrimeKernelDeriv x * |thetaError x| ≤
          -reciprocalPrimeKernelDeriv x * (delta * x) :=
        mul_le_mul_of_nonneg_left (herror x hxIcc)
          (neg_nonneg.mpr hDnonpos)
      _ = delta * (-reciprocalPrimeKernelDeriv x * x) := by ring
  have hinterr :
      |∫ x in (A : ℝ)..(A ^ 2 : ℕ),
          reciprocalPrimeKernelDeriv x * thetaError x| ≤ 2 * delta := by
    have hnorm :
        ‖∫ x in (A : ℝ)..(A ^ 2 : ℕ),
            reciprocalPrimeKernelDeriv x * thetaError x‖ ≤
          ∫ x in (A : ℝ)..(A ^ 2 : ℕ),
            delta * (-reciprocalPrimeKernelDeriv x * x) :=
      intervalIntegral.norm_integral_le_of_norm_le
        (μ := volume) hAB
        (Filter.Eventually.of_forall fun x ↦ by
          intro hx
          simpa only [Real.norm_eq_abs] using hpoint x hx)
        hmajorInt
    rw [intervalIntegral.integral_const_mul,
      integral_neg_reciprocalPrimeKernelDeriv_mul_id_square hA] at hnorm
    rw [Real.norm_eq_abs] at hnorm
    have hlogTwo : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    exact hnorm.trans (by nlinarith)
  rw [hmain]
  have htri :
      |(Real.log 2 + reciprocalPrimeKernel ↑(A ^ 2) * thetaError ↑(A ^ 2) -
          reciprocalPrimeKernel ↑A * thetaError ↑A -
          ∫ x in (A : ℝ)..↑(A ^ 2),
            reciprocalPrimeKernelDeriv x * thetaError x) - Real.log 2| ≤
        |reciprocalPrimeKernel ↑(A ^ 2) * thetaError ↑(A ^ 2)| +
          |reciprocalPrimeKernel ↑A * thetaError ↑A| +
          |∫ x in (A : ℝ)..↑(A ^ 2),
            reciprocalPrimeKernelDeriv x * thetaError x| := by
    calc
      |(Real.log 2 + reciprocalPrimeKernel ↑(A ^ 2) * thetaError ↑(A ^ 2) -
          reciprocalPrimeKernel ↑A * thetaError ↑A -
          ∫ x in (A : ℝ)..↑(A ^ 2),
            reciprocalPrimeKernelDeriv x * thetaError x) - Real.log 2| =
        |reciprocalPrimeKernel ↑(A ^ 2) * thetaError ↑(A ^ 2) -
          reciprocalPrimeKernel ↑A * thetaError ↑A -
          ∫ x in (A : ℝ)..↑(A ^ 2),
            reciprocalPrimeKernelDeriv x * thetaError x| := by ring
      _ ≤ |reciprocalPrimeKernel ↑(A ^ 2) * thetaError ↑(A ^ 2) -
          reciprocalPrimeKernel ↑A * thetaError ↑A| +
          |∫ x in (A : ℝ)..↑(A ^ 2),
            reciprocalPrimeKernelDeriv x * thetaError x| := abs_sub _ _
      _ ≤ (|reciprocalPrimeKernel ↑(A ^ 2) * thetaError ↑(A ^ 2)| +
          |reciprocalPrimeKernel ↑A * thetaError ↑A|) +
          |∫ x in (A : ℝ)..↑(A ^ 2),
            reciprocalPrimeKernelDeriv x * thetaError x| := by
        gcongr
        exact abs_sub _ _
      _ = _ := by ring
  exact htri.trans (by linarith)



theorem tendsto_square_primeReciprocalBlock_log_two :
    Tendsto (fun A : ℕ ↦ freshReciprocalSum A (A ^ 2))
      atTop (𝓝 (Real.log 2)) := by
  obtain ⟨c, hc, C, hC, X₀, hX₀two, htheta⟩ := exists_mediumThetaError
  let delta : ℕ → ℝ := fun A ↦ mediumThetaBlockDelta c C A (A ^ 2)
  have hdelta : Tendsto delta atTop (𝓝 0) := by
    have htReal := tendsto_mediumThetaSquareDelta_zero (C := C) hc
    have htNat := htReal.comp tendsto_natCast_atTop_atTop
    apply htNat.congr'
    filter_upwards [] with A
    dsimp [delta]
    rw [mediumThetaBlockDelta_square_eq]
  obtain ⟨NX, hNX⟩ := exists_nat_ge X₀
  obtain ⟨Ne, hNe⟩ := exists_nat_ge (Real.exp 1)
  let N := max 2 (max NX Ne)
  have hbound : ∀ᶠ A : ℕ in atTop,
      |freshReciprocalSum A (A ^ 2) - Real.log 2| ≤ 4 * delta A := by
    filter_upwards [eventually_ge_atTop N] with A hNA
    have hA2 : 2 ≤ A := (le_max_left 2 _).trans hNA
    have hANX : NX ≤ A :=
      (le_max_left NX Ne).trans ((le_max_right 2 _).trans hNA)
    have hANe : Ne ≤ A :=
      (le_max_right NX Ne).trans ((le_max_right 2 _).trans hNA)
    have hApos : (0 : ℝ) < A := by positivity
    have hAB : A ≤ A ^ 2 := by nlinarith
    have hX₀A : X₀ ≤ (A : ℝ) := hNX.trans (by exact_mod_cast hANX)
    have hexpA : Real.exp 1 ≤ (A : ℝ) :=
      hNe.trans (by exact_mod_cast hANe)
    have hlogA : (1 : ℝ) ≤ Real.log (A : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) hexpA
      simpa using this
    have hdeltaNonneg : 0 ≤ delta A := by
      dsimp [delta]
      unfold mediumThetaBlockDelta
      positivity
    apply abs_freshReciprocalSum_square_sub_log_two_le_of_thetaError
      hA2 hlogA hdeltaNonneg
    intro x hx
    exact thetaError_le_mediumThetaBlockDelta hc hC.le htheta
      hA2 hAB hX₀A hx
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun A ↦
      norm_nonneg (freshReciprocalSum A (A ^ 2) - Real.log 2))
    (by
      filter_upwards [hbound] with A hA
      simpa only [Real.norm_eq_abs] using hA)
  have hfour : Tendsto (fun _ : ℕ ↦ (4 : ℝ)) atTop (nhds 4) :=
    tendsto_const_nhds
  convert hfour.mul hdelta using 1 <;> norm_num




theorem exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ y : ℕ,
      harperBlockEndpoint (j + 1) ≤ y →
        |∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ -
            Real.log 2| < ε := by
  have ht : Tendsto
      (fun j : ℕ ↦ freshReciprocalSum (harperBlockEndpoint j)
        (harperBlockEndpoint j ^ 2)) atTop (𝓝 (Real.log 2)) :=
    tendsto_square_primeReciprocalBlock_log_two.comp
      strictMono_harperBlockEndpoint.tendsto_atTop
  have hnorm : Tendsto
      (fun j : ℕ ↦
        ‖freshReciprocalSum (harperBlockEndpoint j)
            (harperBlockEndpoint j ^ 2) - Real.log 2‖)
      atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 ht
  have hevent : ∀ᶠ j : ℕ in atTop,
      |freshReciprocalSum (harperBlockEndpoint j)
          (harperBlockEndpoint j ^ 2) - Real.log 2| < ε := by
    have hlt := (tendsto_order.mp hnorm).2 ε hε
    simpa only [Real.norm_eq_abs] using hlt
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨J, ?_⟩
  intro j hj y hy
  rw [sum_harperScheduledPrimeBlock_inv_eq_freshReciprocalSum hy,
    harperBlockEndpoint_succ]
  exact hJ j hj



noncomputable def harperScheduledVarianceBiasLoss
    (y j : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    (Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) *
      harperTiltBias p.1 t ^ 2

theorem harperScheduledVarianceBiasLoss_nonneg
    (y j : ℕ) (t : ℝ) :
    0 ≤ harperScheduledVarianceBiasLoss y j t := by
  unfold harperScheduledVarianceBiasLoss
  exact Finset.sum_nonneg fun p hp ↦
    mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg _)

theorem harperScheduledDiagonalVariance_eq_cosineMass_sub_biasLoss
    (y j : ℕ) (t : ℝ) :
    harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t t =
      (∑ p ∈ harperScheduledPrimeBlock y j,
        Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) -
        harperScheduledVarianceBiasLoss y j t := by
  unfold harperLinearBlockVariance harperScheduledVarianceBiasLoss
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  unfold harperLinearPrimeCenteredVariance
  rw [harperPrimeCoefficient_sq (by
    have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
    omega)]
  ring



theorem harperScheduledVarianceBiasLoss_le
    (y j : ℕ) (t : ℝ) :
    harperScheduledVarianceBiasLoss y j t ≤
      (4 / (harperBlockEndpoint j : ℝ)) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ := by
  unfold harperScheduledVarianceBiasLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpNat : 0 < p.1 := by
    have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
    omega
  have hpReal : (0 : ℝ) < p.1 := by exact_mod_cast hpNat
  have hANat : 0 < harperBlockEndpoint j := by
    have := harperBlockEndpoint_ge_sixteen j
    omega
  have hAReal : (0 : ℝ) < harperBlockEndpoint j := by exact_mod_cast hANat
  have hApNat : harperBlockEndpoint j ≤ p.1 :=
    ((mem_harperScheduledPrimeBlock p).mp hp).1.le
  have hApReal : (harperBlockEndpoint j : ℝ) ≤ p.1 := by
    exact_mod_cast hApNat
  have hcosSq : Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [Real.neg_one_le_cos (t * Real.log (p.1 : ℝ)),
      Real.cos_le_one (t * Real.log (p.1 : ℝ))]
  have hcoeffNonneg :
      0 ≤ Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1 :=
    div_nonneg (sq_nonneg _) hpReal.le
  have hcoeffLe :
      Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1 ≤
        (p.1 : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff_of_pos_right hpReal).2 hcosSq
  have hfourDiv : 4 / (p.1 : ℝ) ≤
      4 / (harperBlockEndpoint j : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) hAReal hApReal
  calc
    (Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) *
        harperTiltBias p.1 t ^ 2 ≤
      (Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) *
        (4 / (p.1 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (harperTiltBias_sq_le_four_div hpNat t) hcoeffNonneg
    _ ≤ (p.1 : ℝ)⁻¹ * (4 / (p.1 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeffLe (by positivity)
    _ ≤ (p.1 : ℝ)⁻¹ *
        (4 / (harperBlockEndpoint j : ℝ)) :=
      mul_le_mul_of_nonneg_left hfourDiv (by positivity)
    _ = (4 / (harperBlockEndpoint j : ℝ)) * (p.1 : ℝ)⁻¹ := by
      ring



theorem exists_eventually_harperScheduledVarianceBiasLoss_lt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ y : ℕ,
      harperBlockEndpoint (j + 1) ≤ y → ∀ t : ℝ,
        harperScheduledVarianceBiasLoss y j t < ε := by
  obtain ⟨Jmass, hmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_inv_bounds
  have hend : Tendsto harperBlockEndpoint atTop atTop :=
    strictMono_harperBlockEndpoint.tendsto_atTop
  have hcast : Tendsto (fun j : ℕ ↦ (harperBlockEndpoint j : ℝ))
      atTop atTop := tendsto_natCast_atTop_atTop.comp hend
  have hinv : Tendsto
      (fun j : ℕ ↦ (harperBlockEndpoint j : ℝ)⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
  have hsixConst : Tendsto (fun _ : ℕ ↦ (6 : ℝ)) atTop (𝓝 6) :=
    tendsto_const_nhds
  have hsix : Tendsto
      (fun j : ℕ ↦ 6 * (harperBlockEndpoint j : ℝ)⁻¹)
      atTop (𝓝 0) := by
    convert hsixConst.mul hinv using 1 <;> norm_num
  have hevent : ∀ᶠ j : ℕ in atTop,
      6 * (harperBlockEndpoint j : ℝ)⁻¹ < ε :=
    (tendsto_order.mp hsix).2 ε hε
  obtain ⟨Jsmall, hsmall⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨max Jmass Jsmall, ?_⟩
  intro j hj y hy t
  have hjmass : Jmass ≤ j := (le_max_left Jmass Jsmall).trans hj
  have hjsmall : Jsmall ≤ j := (le_max_right Jmass Jsmall).trans hj
  have hApos : (0 : ℝ) < harperBlockEndpoint j := by
    exact_mod_cast (show 0 < harperBlockEndpoint j by
      have := harperBlockEndpoint_ge_sixteen j
      omega)
  calc
    harperScheduledVarianceBiasLoss y j t ≤
        (4 / (harperBlockEndpoint j : ℝ)) *
          ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
      harperScheduledVarianceBiasLoss_le y j t
    _ ≤ (4 / (harperBlockEndpoint j : ℝ)) * (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (hmass j hjmass y hy).2 (by positivity)
    _ = 6 * (harperBlockEndpoint j : ℝ)⁻¹ := by ring
    _ < ε := hsmall j hjsmall



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperEsseen.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace Erdos
namespace Problem520


















noncomputable def harperKolmogorovDistance (F G : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |F x - G x|)

theorem abs_sub_le_harperKolmogorovDistance
    {F G : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |F x - G x| ≤ B) (x : ℝ) :
    |F x - G x| ≤ harperKolmogorovDistance F G := by
  unfold harperKolmogorovDistance
  apply le_csSup
  · exact ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  · exact ⟨x, rfl⟩

theorem harperKolmogorovDistance_le
    {F G : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |F x - G x| ≤ B) :
    harperKolmogorovDistance F G ≤ B := by
  unfold harperKolmogorovDistance
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact hB x

theorem harperKolmogorovDistance_nonneg
    {F G : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |F x - G x| ≤ B) :
    0 ≤ harperKolmogorovDistance F G := by
  exact (abs_nonneg (F 0 - G 0)).trans
    (abs_sub_le_harperKolmogorovDistance hB 0)





noncomputable def harperSmooth (κ : Measure ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, F (x - y) ∂κ

private theorem integrable_comp_sub_of_mem_Icc
    {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {F : ℝ → ℝ} (hFmeas : Measurable F)
    (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    Integrable (fun y ↦ F (x - y)) κ := by
  refine (integrable_const (μ := κ) (1 : ℝ)).mono
    (hFmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (hF (x - y)).1]
  simpa using (hF (x - y)).2

private theorem integrable_indicator_real
    {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ : ℝ ↦ (1 : ℝ))) κ := by
  exact (integrable_const (μ := κ) (1 : ℝ)).indicator hs





theorem abs_sub_le_of_smooth_le
    {F G : ℝ → ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {M δ α ε B : ℝ}
    (hFmono : Monotone F)
    (hFmeas : Measurable F) (hGmeas : Measurable G)
    (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (hG : ∀ x, G x ∈ Icc (0 : ℝ) 1)
    (hGlip : ∀ x y, |G x - G y| ≤ M * |x - y|)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hglobal : ∀ x, |F x - G x| ≤ B)
    (htail : κ.real {y | δ < |y|} ≤ α)
    (hsmooth : ∀ x, |harperSmooth κ F x - harperSmooth κ G x| ≤ ε)
    (x : ℝ) :
    |F x - G x| ≤ ε + 2 * M * δ + 2 * B * α := by
  let bad : Set ℝ := {y | δ < |y|}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const measurable_abs
  have hFint (z : ℝ) : Integrable (fun y ↦ F (z - y)) κ :=
    integrable_comp_sub_of_mem_Icc hFmeas hF z
  have hGint (z : ℝ) : Integrable (fun y ↦ G (z - y)) κ :=
    integrable_comp_sub_of_mem_Icc hGmeas hG z
  have hind : Integrable (bad.indicator (fun _ : ℝ ↦ (1 : ℝ))) κ :=
    integrable_indicator_real hbad
  have hD := hglobal x
  have hupper : F x - G x ≤ ε + 2 * M * δ + 2 * B * α := by
    let z := x + δ
    have hpoint : ∀ y : ℝ,
        F x - G x - 2 * M * δ -
            2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y ≤
          F (z - y) - G (z - y) := by
      intro y
      by_cases hy : y ∈ bad
      · simp only [Set.indicator_of_mem hy, mul_one]
        have hzbound : -B ≤ F (z - y) - G (z - y) := by
          exact (neg_le_of_abs_le (hglobal (z - y)))
        have hxB : F x - G x ≤ B := le_trans (le_abs_self _) hD
        calc
          F x - G x - 2 * M * δ - 2 * B ≤ -B := by
            nlinarith [mul_nonneg hM hδ]
          _ ≤ F (z - y) - G (z - y) := hzbound
      · simp only [Set.indicator_of_notMem hy, mul_zero, sub_zero]
        have hyabs : |y| ≤ δ := le_of_not_gt hy
        have hylo : x ≤ z - y := by
          dsimp [z]
          have : y ≤ δ := le_trans (le_abs_self y) hyabs
          linarith
        have hyhi : z - y ≤ x + 2 * δ := by
          dsimp [z]
          have : -δ ≤ y := by
            exact (neg_le_of_abs_le hyabs)
          linarith
        have hFm : F x ≤ F (z - y) := hFmono hylo
        have hGdiff : G (z - y) - G x ≤ 2 * M * δ := by
          have hLip := hGlip (z - y) x
          have habsxy : |z - y - x| ≤ 2 * δ := by
            rw [abs_le]
            constructor <;> linarith
          calc
            G (z - y) - G x ≤ |G (z - y) - G x| := le_abs_self _
            _ ≤ M * |z - y - x| := hLip
            _ ≤ M * (2 * δ) := mul_le_mul_of_nonneg_left habsxy hM
            _ = 2 * M * δ := by ring
        linarith
    have hlower :
        F x - G x - 2 * M * δ - 2 * B * κ.real bad ≤
          harperSmooth κ F z - harperSmooth κ G z := by
      have hconstInt : Integrable
          (fun y : ℝ ↦ F x - G x - 2 * M * δ -
            2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y) κ := by
        fun_prop
      have hdiffInt := (hFint z).sub (hGint z)
      have hmono :
          (∫ y, F x - G x - 2 * M * δ -
              2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y ∂κ) ≤
            ∫ y, F (z - y) - G (z - y) ∂κ := by
        simpa only [Pi.sub_apply] using
          (integral_mono hconstInt hdiffInt hpoint)
      have hleft :
          (∫ y, F x - G x - 2 * M * δ -
              2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y ∂κ) =
            F x - G x - 2 * M * δ - 2 * B * κ.real bad := by
        have hi :
            (∫ a, bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) a ∂κ) =
              κ.real bad := by
          exact (integral_indicator_one (μ := κ) hbad)
        rw [integral_sub (integrable_const _) (hind.const_mul (2 * B)),
          integral_const, probReal_univ, one_smul,
          integral_const_mul, hi]
      have hright :
          (∫ y, F (z - y) - G (z - y) ∂κ) =
            harperSmooth κ F z - harperSmooth κ G z := by
        rw [integral_sub (hFint z) (hGint z)]
        rfl
      rwa [hleft, hright] at hmono
    have hsmoothUpper :
        harperSmooth κ F z - harperSmooth κ G z ≤ ε :=
      le_trans (le_abs_self _) (hsmooth z)
    have htail' : κ.real bad ≤ α := by simpa [bad] using htail
    calc
      F x - G x ≤ ε + 2 * M * δ + 2 * B * κ.real bad := by linarith
      _ ≤ ε + 2 * M * δ + 2 * B * α := by
        gcongr
  have hlower : -(ε + 2 * M * δ + 2 * B * α) ≤ F x - G x := by
    let z := x - δ
    have hpoint : ∀ y : ℝ,
        F (z - y) - G (z - y) ≤
          F x - G x + 2 * M * δ +
            2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ bad
      · simp only [Set.indicator_of_mem hy, mul_one]
        have hzbound : F (z - y) - G (z - y) ≤ B :=
          le_trans (le_abs_self _) (hglobal (z - y))
        have hxB : -B ≤ F x - G x := neg_le_of_abs_le hD
        calc
          F (z - y) - G (z - y) ≤ B := hzbound
          _ ≤ F x - G x + 2 * M * δ + 2 * B := by
            nlinarith [mul_nonneg hM hδ]
      · simp only [Set.indicator_of_notMem hy, mul_zero, add_zero]
        have hyabs : |y| ≤ δ := le_of_not_gt hy
        have hylo : x - 2 * δ ≤ z - y := by
          dsimp [z]
          have : y ≤ δ := le_trans (le_abs_self y) hyabs
          linarith
        have hyhi : z - y ≤ x := by
          dsimp [z]
          have : -δ ≤ y := neg_le_of_abs_le hyabs
          linarith
        have hFm : F (z - y) ≤ F x := hFmono hyhi
        have hGdiff : G x - G (z - y) ≤ 2 * M * δ := by
          have hLip := hGlip x (z - y)
          have habsxy : |x - (z - y)| ≤ 2 * δ := by
            rw [abs_le]
            constructor <;> linarith
          calc
            G x - G (z - y) ≤ |G x - G (z - y)| := le_abs_self _
            _ ≤ M * |x - (z - y)| := hLip
            _ ≤ M * (2 * δ) := mul_le_mul_of_nonneg_left habsxy hM
            _ = 2 * M * δ := by ring
        linarith
    have hupperInt :
        harperSmooth κ F z - harperSmooth κ G z ≤
          F x - G x + 2 * M * δ + 2 * B * κ.real bad := by
      have hconstInt : Integrable
          (fun y : ℝ ↦ F x - G x + 2 * M * δ +
            2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y) κ := by
        fun_prop
      have hdiffInt := (hFint z).sub (hGint z)
      have hmono :
          (∫ y, F (z - y) - G (z - y) ∂κ) ≤
            ∫ y, F x - G x + 2 * M * δ +
              2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y ∂κ := by
        simpa only [Pi.sub_apply] using
          (integral_mono hdiffInt hconstInt hpoint)
      have hleft :
          (∫ y, F (z - y) - G (z - y) ∂κ) =
            harperSmooth κ F z - harperSmooth κ G z := by
        rw [integral_sub (hFint z) (hGint z)]
        rfl
      have hright :
          (∫ y, F x - G x + 2 * M * δ +
              2 * B * bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) y ∂κ) =
            F x - G x + 2 * M * δ + 2 * B * κ.real bad := by
        have hi :
            (∫ a, bad.indicator (fun _ : ℝ ↦ (1 : ℝ)) a ∂κ) =
              κ.real bad := by
          exact (integral_indicator_one (μ := κ) hbad)
        rw [integral_add (integrable_const _) (hind.const_mul (2 * B)),
          integral_const, probReal_univ, one_smul,
          integral_const_mul, hi]
      rwa [hleft, hright] at hmono
    have hsmoothLower :
        -ε ≤ harperSmooth κ F z - harperSmooth κ G z :=
      (neg_le_of_abs_le (hsmooth z))
    have htail' : κ.real bad ≤ α := by simpa [bad] using htail
    calc
      -(ε + 2 * M * δ + 2 * B * α) ≤
          -(ε + 2 * M * δ + 2 * B * κ.real bad) := by
        gcongr
      _ ≤ F x - G x := by linarith
  rw [abs_le]
  exact ⟨hlower, hupper⟩




theorem harperKolmogorovDistance_le_of_smooth_le
    {F G : ℝ → ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {M δ α ε : ℝ}
    (hFmono : Monotone F)
    (hFmeas : Measurable F) (hGmeas : Measurable G)
    (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (hG : ∀ x, G x ∈ Icc (0 : ℝ) 1)
    (hGlip : ∀ x y, |G x - G y| ≤ M * |x - y|)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hαhalf : 2 * α < 1)
    (htail : κ.real {y | δ < |y|} ≤ α)
    (hsmooth : ∀ x, |harperSmooth κ F x - harperSmooth κ G x| ≤ ε) :
    harperKolmogorovDistance F G ≤
      (ε + 2 * M * δ) / (1 - 2 * α) := by
  have hOne : ∀ x, |F x - G x| ≤ (1 : ℝ) := by
    intro x
    rw [abs_le]
    constructor <;> linarith [(hF x).1, (hF x).2, (hG x).1, (hG x).2]
  let D := harperKolmogorovDistance F G
  have hD0 : 0 ≤ D := harperKolmogorovDistance_nonneg hOne
  have hD : ∀ x, |F x - G x| ≤ D :=
    abs_sub_le_harperKolmogorovDistance hOne
  have hpoint : ∀ x, |F x - G x| ≤
      ε + 2 * M * δ + 2 * D * α := by
    intro x
    exact abs_sub_le_of_smooth_le hFmono hFmeas hGmeas hF hG hGlip
      hM hδ hD0 hD htail hsmooth x
  have hself : D ≤ ε + 2 * M * δ + 2 * D * α :=
    harperKolmogorovDistance_le hpoint
  have hdenom : 0 < 1 - 2 * α := by linarith
  apply (le_div_iff₀ hdenom).2
  dsimp [D] at hself ⊢
  nlinarith




noncomputable def harperCDFDistance (μ ν : Measure ℝ) : ℝ :=
  harperKolmogorovDistance (cdf μ) (cdf ν)

theorem harperCDFDistance_le_of_smooth_le
    (μ ν κ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure κ]
    {M δ α ε : ℝ}
    (hνlip : ∀ x y, |cdf ν x - cdf ν y| ≤ M * |x - y|)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hαhalf : 2 * α < 1)
    (htail : κ.real {y | δ < |y|} ≤ α)
    (hsmooth : ∀ x,
      |harperSmooth κ (cdf μ) x - harperSmooth κ (cdf ν) x| ≤ ε) :
    harperCDFDistance μ ν ≤
      (ε + 2 * M * δ) / (1 - 2 * α) := by
  unfold harperCDFDistance
  exact harperKolmogorovDistance_le_of_smooth_le
    (monotone_cdf μ) (monotone_cdf μ).measurable
    (monotone_cdf ν).measurable
    (fun x ↦ ⟨cdf_nonneg μ x, cdf_le_one μ x⟩)
    (fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩)
    hνlip hM hδ hαhalf htail hsmooth




theorem continuous_harperTiltedLinearPrimeCharacteristic
    (p : ℕ) (t u : ℝ) :
    Continuous (fun v ↦ harperTiltedLinearPrimeCharacteristic p t u v) := by
  have hrepr :
      (fun v ↦ harperTiltedLinearPrimeCharacteristic p t u v) =
        fun v ↦ ∑ b : Bool,
          (harperTiltedCoin p t).real {b} •
            Complex.exp (harperCharacteristicExponent p t u v b) := by
    funext v
    rw [harperTiltedLinearPrimeCharacteristic,
      integral_fintype Integrable.of_finite]
  rw [hrepr]
  unfold harperCharacteristicExponent
  fun_prop

theorem continuous_harperTiltedLinearPrimeBlockCharacteristic
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    Continuous
      (fun v ↦ harperTiltedLinearPrimeBlockCharacteristic y S t u v) := by
  have hrepr :
      (fun v ↦ harperTiltedLinearPrimeBlockCharacteristic y S t u v) =
        fun v ↦ ∏ p ∈ S,
          harperTiltedLinearPrimeCharacteristic p.1 t u v := by
    funext v
    exact harperTiltedLinearPrimeBlockCharacteristic_eq_prod y S t u v
  rw [hrepr]
  exact continuous_finsetProd S fun p _ ↦
    continuous_harperTiltedLinearPrimeCharacteristic p.1 t u

theorem continuous_harperBlockGaussianCharacteristic
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    Continuous (fun v ↦
      Complex.exp
        (-((v ^ 2 * harperLinearBlockVariance y S t u / 2 : ℝ) : ℂ))) := by
  fun_prop


noncomputable def harperEsseenIntegrand
    (φ ψ : ℝ → ℂ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else ‖φ t - ψ t‖ / |t|

theorem measurable_harperEsseenIntegrand
    {φ ψ : ℝ → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    Measurable (harperEsseenIntegrand φ ψ) := by
  unfold harperEsseenIntegrand
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((hφ.sub hψ).norm.div measurable_abs)

theorem harperEsseenIntegrand_nonneg
    (φ ψ : ℝ → ℂ) (t : ℝ) :
    0 ≤ harperEsseenIntegrand φ ψ t := by
  unfold harperEsseenIntegrand
  split_ifs
  · exact le_rfl
  · positivity



theorem harperEsseenIntegrand_le_of_cubic_quartic
    {φ ψ : ℝ → ℂ} {A B T t : ℝ}
    (ht : |t| ≤ T)
    (hφψ : ‖φ t - ψ t‖ ≤ A * |t| ^ 3 + B * |t| ^ 4) :
    harperEsseenIntegrand φ ψ t ≤ A * |t| ^ 2 + B * |t| ^ 3 := by
  by_cases ht0 : t = 0
  · subst t
    simp [harperEsseenIntegrand]
  · have habs : 0 < |t| := abs_pos.mpr ht0
    rw [harperEsseenIntegrand, if_neg ht0]
    apply (div_le_iff₀ habs).2
    calc
      ‖φ t - ψ t‖ ≤ A * |t| ^ 3 + B * |t| ^ 4 := hφψ
      _ = (A * |t| ^ 2 + B * |t| ^ 3) * |t| := by ring


noncomputable def harperEsseenIntegral
    (φ ψ : ℝ → ℂ) (T : ℝ) : ℝ :=
  ∫ t in Icc (-T) T, harperEsseenIntegrand φ ψ t




theorem harperEsseenIntegral_le_of_cubic_quartic
    {φ ψ : ℝ → ℂ} {A B T : ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hφψ : ∀ t, |t| ≤ T →
      ‖φ t - ψ t‖ ≤ A * |t| ^ 3 + B * |t| ^ 4) :
    harperEsseenIntegral φ ψ T ≤
      2 * T * (A * T ^ 2 + B * T ^ 3) := by
  let C := A * T ^ 2 + B * T ^ 3
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hpoint : ∀ t ∈ Icc (-T) T,
      harperEsseenIntegrand φ ψ t ≤ C := by
    intro t ht
    have habs : |t| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [ht.1], ht.2⟩
    have hlocal := harperEsseenIntegrand_le_of_cubic_quartic habs
      (hφψ t habs)
    calc
      harperEsseenIntegrand φ ψ t ≤ A * |t| ^ 2 + B * |t| ^ 3 := hlocal
      _ ≤ A * T ^ 2 + B * T ^ 3 := by
        gcongr
  have hmeas : StronglyMeasurable (harperEsseenIntegrand φ ψ) :=
    (measurable_harperEsseenIntegrand hφ.measurable hψ.measurable).stronglyMeasurable
  have hInt : IntegrableOn (harperEsseenIntegrand φ ψ) (Icc (-T) T) := by
    rw [IntegrableOn]
    exact (integrable_const (μ := volume.restrict (Icc (-T) T)) C).mono'
      hmeas.aestronglyMeasurable.restrict
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs,
          abs_of_nonneg (harperEsseenIntegrand_nonneg φ ψ t)]
        exact hpoint t ht)
  have hConst : IntegrableOn (fun _ : ℝ ↦ C) (Icc (-T) T) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hmono := setIntegral_mono_on hInt hConst measurableSet_Icc hpoint
  unfold harperEsseenIntegral
  calc
    (∫ t in Icc (-T) T, harperEsseenIntegrand φ ψ t) ≤
        ∫ _t in Icc (-T) T, C := hmono
    _ = 2 * T * C := by
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    _ = 2 * T * (A * T ^ 2 + B * T ^ 3) := rfl





noncomputable def harperBlockGaussianQuarticBudget
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) : ℝ :=
  ∑ p ∈ S, (harperCenteredLinearPrimeVariance p.1 t u / 2) ^ 2

theorem harperBlockGaussianQuarticBudget_nonneg
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    0 ≤ harperBlockGaussianQuarticBudget y S t u := by
  unfold harperBlockGaussianQuarticBudget
  positivity

theorem sum_harperPrimeGaussianQuadratic_sq_eq_quartic
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u v : ℝ) :
    (∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v ^ 2) =
      |v| ^ 4 * harperBlockGaussianQuarticBudget y S t u := by
  unfold harperPrimeGaussianQuadratic harperBlockGaussianQuarticBudget
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← sq_abs v]
  ring



theorem norm_harperScheduledBlockCharacteristic_sub_gaussian_le_cubic_quartic
    (y j : ℕ) (t u v : ℝ)
    (hsmall : ∀ p ∈ harperScheduledPrimeBlock y j,
      |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1)
    (hquad : ∀ p ∈ harperScheduledPrimeBlock y j,
      harperPrimeGaussianQuadratic p.1 t u v ≤ 1 / 2) :
    ‖harperTiltedLinearPrimeBlockCharacteristic y
          (harperScheduledPrimeBlock y j) t u v -
        Complex.exp
          (-((v ^ 2 * harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t u / 2 : ℝ) : ℂ))‖ ≤
      (16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 3 +
        harperBlockGaussianQuarticBudget y
          (harperScheduledPrimeBlock y j) t u * |v| ^ 4 := by
  have hbase := norm_harperScheduledBlockCharacteristic_sub_gaussian_le
    y j t u v hsmall hquad
  rw [sum_harperPrimeGaussianQuadratic_sq_eq_quartic] at hbase
  nlinarith




theorem harperScheduledBlockEsseenIntegral_le
    (y j : ℕ) (t u T : ℝ)
    (hT : 0 ≤ T)
    (hsmall : ∀ v, |v| ≤ T →
      ∀ p ∈ harperScheduledPrimeBlock y j,
        |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1)
    (hquad : ∀ v, |v| ≤ T →
      ∀ p ∈ harperScheduledPrimeBlock y j,
        harperPrimeGaussianQuadratic p.1 t u v ≤ 1 / 2) :
    harperEsseenIntegral
        (fun v ↦ harperTiltedLinearPrimeBlockCharacteristic y
          (harperScheduledPrimeBlock y j) t u v)
        (fun v ↦ Complex.exp
          (-((v ^ 2 * harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t u / 2 : ℝ) : ℂ))) T ≤
      2 * T *
        ((16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * T ^ 2 +
          harperBlockGaussianQuarticBudget y
            (harperScheduledPrimeBlock y j) t u * T ^ 3) := by
  apply harperEsseenIntegral_le_of_cubic_quartic
    (continuous_harperTiltedLinearPrimeBlockCharacteristic y
      (harperScheduledPrimeBlock y j) t u)
    (continuous_harperBlockGaussianCharacteristic y
      (harperScheduledPrimeBlock y j) t u)
  · positivity
  · exact harperBlockGaussianQuarticBudget_nonneg y
      (harperScheduledPrimeBlock y j) t u
  · exact hT
  · intro v hv
    exact norm_harperScheduledBlockCharacteristic_sub_gaussian_le_cubic_quartic
      y j t u v (hsmall v hv) (hquad v hv)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperGaussianBarrier.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520




















noncomputable def standardGaussianKernel (x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * x ^ 2)

theorem standardGaussianKernel_pos (x : ℝ) :
    0 < standardGaussianKernel x := by
  exact Real.exp_pos _

theorem continuous_standardGaussianKernel :
    Continuous standardGaussianKernel := by
  unfold standardGaussianKernel
  fun_prop

theorem hasDerivAt_standardGaussianKernel (x : ℝ) :
    HasDerivAt standardGaussianKernel
      (-x * standardGaussianKernel x) x := by
  unfold standardGaussianKernel
  have hinner : HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ))) using 1
    · rfl
    · dsimp only [id_eq]
      ring
  convert (Real.hasDerivAt_exp _).comp x hinner using 1
  · rfl
  · ring

theorem integrable_standardGaussianKernel :
    Integrable standardGaussianKernel := by
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

theorem integrable_id_mul_standardGaussianKernel :
    Integrable (fun x : ℝ ↦ x * standardGaussianKernel x) := by
  simpa only [standardGaussianKernel] using
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))

theorem tendsto_standardGaussianKernel_atBot :
    Filter.Tendsto standardGaussianKernel Filter.atBot (nhds 0) := by
  apply tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (f' := fun x : ℝ ↦ -x * standardGaussianKernel x)
  · intro x hx
    exact hasDerivAt_standardGaussianKernel x
  · simpa only [Pi.neg_def, neg_mul] using
      integrable_id_mul_standardGaussianKernel.neg.integrableOn
  · exact integrable_standardGaussianKernel.integrableOn



theorem integral_Iic_id_mul_standardGaussianKernel (x : ℝ) :
    (∫ z in Iic x, z * standardGaussianKernel z) =
      -standardGaussianKernel x := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (a := x) (m := (0 : ℝ))
    (f := standardGaussianKernel)
    (f' := fun z : ℝ ↦ -z * standardGaussianKernel z)
    (fun z hz ↦ hasDerivAt_standardGaussianKernel z)
    (by simpa only [Pi.neg_def, neg_mul] using
      integrable_id_mul_standardGaussianKernel.neg.integrableOn)
    tendsto_standardGaussianKernel_atBot
  simp only [neg_mul, integral_neg, sub_zero] at h
  linarith



theorem intervalIntegral_exp_neg_mul (a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in (0 : ℝ)..1, Real.exp (-a * u)) =
      (1 - Real.exp (-a)) / a := by
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-a * u) / a
  have hF (u : ℝ) : HasDerivAt F (Real.exp (-a * u)) u := by
    have hinner : HasDerivAt (fun z : ℝ ↦ -a * z) (-a) u := by
      simpa [id] using (hasDerivAt_id u).const_mul (-a)
    have hexp := (Real.hasDerivAt_exp _).comp u hinner
    unfold F
    convert hexp.neg.div_const a using 1
    · funext z
      dsimp only [Function.comp_apply, Pi.neg_apply] <;> ring
    · field_simp [ha.ne'] <;> ring
  calc
    (∫ u : ℝ in (0 : ℝ)..1, Real.exp (-a * u)) = F 1 - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      · exact ((Real.continuous_exp.comp
          (continuous_const.neg.mul continuous_id)).neg.div_const a).continuousOn
      · intro u hu
        exact hF u
      · exact (Real.continuous_exp.comp
          (continuous_const.neg.mul continuous_id)).intervalIntegrable _ _
    _ = (1 - Real.exp (-a)) / a := by
      unfold F
      simp only [mul_one, mul_zero, Real.exp_zero]
      field_simp [ha.ne']
      ring



theorem one_div_add_two_le_intervalIntegral_exp
    {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 2) ≤
      ∫ u : ℝ in (0 : ℝ)..1,
        Real.exp (-(x + 1 / 2) * u) := by
  let a : ℝ := x + 1 / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : 0 < a + 1 := by linarith
  have ha32 : a + 1 ≤ a + 3 / 2 := by norm_num
  have hexpLower : a + 1 ≤ Real.exp a := by
    simpa only [add_comm] using Real.add_one_le_exp a
  have hexpNeg : Real.exp (-a) ≤ 1 / (a + 1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ ha1 hexpLower
  have hnum : a / (a + 1) ≤ 1 - Real.exp (-a) := by
    calc
      a / (a + 1) = 1 - 1 / (a + 1) := by
        field_simp [ha1.ne']
        ring
      _ ≤ 1 - Real.exp (-a) := sub_le_sub_left hexpNeg 1
  have hratio : 1 / (a + 1) ≤ (1 - Real.exp (-a)) / a := by
    rw [le_div_iff₀ ha]
    calc
      1 / (a + 1) * a = a / (a + 1) := by ring
      _ ≤ 1 - Real.exp (-a) := hnum
  rw [intervalIntegral_exp_neg_mul a ha]
  calc
    1 / (x + 2) = 1 / (a + 3 / 2) := by
      dsimp [a]
      ring
    _ ≤ 1 / (a + 1) := by
      simpa only [one_div] using inv_anti₀ ha1 ha32
    _ ≤ (1 - Real.exp (-a)) / a := hratio

theorem standardGaussianKernel_mul_exp_le_add
    {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    standardGaussianKernel x * Real.exp (-(x + 1 / 2) * u) ≤
      standardGaussianKernel (x + u) := by
  unfold standardGaussianKernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have huu : u ^ 2 ≤ u := by nlinarith
  nlinarith




theorem standardGaussianKernel_le_add_two_mul_tail
    {x : ℝ} (hx : 0 ≤ x) :
    standardGaussianKernel x ≤
      (x + 2) * ∫ z in Ioi x, standardGaussianKernel z := by
  have hx2 : 0 < x + 2 := by linarith
  have hpoint : ∀ u ∈ Icc (0 : ℝ) 1,
      standardGaussianKernel x * Real.exp (-(x + 1 / 2) * u) ≤
        standardGaussianKernel (x + u) := by
    intro u hu
    exact standardGaussianKernel_mul_exp_le_add hu.1 hu.2
  have hinterval :
      standardGaussianKernel x /
          (x + 2) ≤
        ∫ u : ℝ in (0 : ℝ)..1, standardGaussianKernel (x + u) := by
    calc
      standardGaussianKernel x / (x + 2) =
          standardGaussianKernel x * (1 / (x + 2)) := by ring
      _ ≤ standardGaussianKernel x *
          (∫ u : ℝ in (0 : ℝ)..1,
            Real.exp (-(x + 1 / 2) * u)) := by
        exact mul_le_mul_of_nonneg_left
          (one_div_add_two_le_intervalIntegral_exp hx)
          (standardGaussianKernel_pos x).le
      _ = ∫ u : ℝ in (0 : ℝ)..1,
          standardGaussianKernel x *
            Real.exp (-(x + 1 / 2) * u) := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ u : ℝ in (0 : ℝ)..1,
          standardGaussianKernel (x + u) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (continuous_const.mul <|
            Real.continuous_exp.comp
              (continuous_const.neg.mul continuous_id)).intervalIntegrable _ _
        · exact (continuous_standardGaussianKernel.comp
            (continuous_const.add continuous_id)).intervalIntegrable _ _
        · exact hpoint
  have htranslate :
      (∫ u : ℝ in (0 : ℝ)..1, standardGaussianKernel (x + u)) =
        ∫ z : ℝ in x..x + 1, standardGaussianKernel z := by
    simpa only [zero_add, add_zero, add_comm] using
      (intervalIntegral.integral_comp_add_right
        (a := (0 : ℝ)) (b := 1) standardGaussianKernel x)
  have hset :
      (∫ z : ℝ in x..x + 1, standardGaussianKernel z) ≤
        ∫ z in Ioi x, standardGaussianKernel z := by
    rw [intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
    apply setIntegral_mono_set integrable_standardGaussianKernel.integrableOn
    · change ∀ᵐ z ∂volume.restrict (Ioi x),
        (0 : ℝ) ≤ standardGaussianKernel z
      exact Filter.Eventually.of_forall fun z ↦
        (standardGaussianKernel_pos z).le
    · filter_upwards with z
      exact fun hz ↦ hz.1
  rw [htranslate] at hinterval
  have hdiv : standardGaussianKernel x / (x + 2) ≤
      ∫ z in Ioi x, standardGaussianKernel z := hinterval.trans hset
  simpa only [mul_comm] using (div_le_iff₀ hx2).mp hdiv



theorem integral_Iic_gaussianBarrierPotential_le
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ z in Iic x,
        (x - z + 2) * standardGaussianKernel z) ≤
      (x + 2) * ∫ z : ℝ, standardGaussianKernel z := by
  have hx2 : 0 ≤ x + 2 := by linarith
  have hconstInt : IntegrableOn
      (fun z : ℝ ↦ (x + 2) * standardGaussianKernel z) (Iic x) :=
    integrable_standardGaussianKernel.const_mul (x + 2) |>.integrableOn
  have hidInt : IntegrableOn
      (fun z : ℝ ↦ z * standardGaussianKernel z) (Iic x) :=
    integrable_id_mul_standardGaussianKernel.integrableOn
  calc
    (∫ z in Iic x,
        (x - z + 2) * standardGaussianKernel z) =
        (∫ z in Iic x,
          ((x + 2) * standardGaussianKernel z -
            z * standardGaussianKernel z)) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro z hz
      ring
    _ = (x + 2) * (∫ z in Iic x, standardGaussianKernel z) -
        ∫ z in Iic x, z * standardGaussianKernel z := by
      rw [integral_sub hconstInt hidInt, integral_const_mul]
    _ = (x + 2) * (∫ z in Iic x, standardGaussianKernel z) +
        standardGaussianKernel x := by
      rw [integral_Iic_id_mul_standardGaussianKernel]
      ring
    _ ≤ (x + 2) * (∫ z in Iic x, standardGaussianKernel z) +
        (x + 2) * ∫ z in Ioi x, standardGaussianKernel z := by
      simpa only [add_comm] using add_le_add_left
        (standardGaussianKernel_le_add_two_mul_tail hx)
        ((x + 2) * ∫ z in Iic x, standardGaussianKernel z)
    _ = (x + 2) * ∫ z : ℝ, standardGaussianKernel z := by
      rw [← mul_add]
      congr 1
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          integrable_standardGaussianKernel.integrableOn
          integrable_standardGaussianKernel.integrableOn,
        Set.Iic_union_Ioi, setIntegral_univ]


theorem setIntegral_gaussianReal_eq_integral_mul
    {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂gaussianReal m v) =
      ∫ x in s, gaussianPDFReal m v x * f x := by
  rw [← integral_indicator hs,
    integral_gaussianReal_eq_integral_smul (f := s.indicator f) hv,
    ← integral_indicator hs]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx, smul_eq_mul]

theorem gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * standardGaussianKernel x := by
  unfold gaussianPDFReal standardGaussianKernel
  simp only [NNReal.coe_one, mul_one, sub_zero]
  change (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2)
  congr 2
  ring



theorem integral_Iic_gaussianReal_barrierPotential_le
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ z in Iic x, (x - z + 2) ∂gaussianReal 0 1) ≤ x + 2 := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [setIntegral_gaussianReal_eq_integral_mul (by norm_num) (Iic x)
    measurableSet_Iic]
  calc
    (∫ z in Iic x,
        gaussianPDFReal 0 1 z * (x - z + 2)) =
        c * ∫ z in Iic x,
          (x - z + 2) * standardGaussianKernel z := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Iic
      intro z hz
      change gaussianPDFReal 0 1 z * (x - z + 2) =
        c * ((x - z + 2) * standardGaussianKernel z)
      rw [gaussianPDFReal_zero_one_eq]
      dsimp [c]
      ring
    _ ≤ c * ((x + 2) * ∫ z : ℝ, standardGaussianKernel z) := by
      exact mul_le_mul_of_nonneg_left
        (integral_Iic_gaussianBarrierPotential_le hx) hc
    _ = (x + 2) * (c * ∫ z : ℝ, standardGaussianKernel z) := by ring
    _ = (x + 2) * ∫ z : ℝ, gaussianPDFReal 0 1 z := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by
        rw [gaussianPDFReal_zero_one_eq]
    _ = x + 2 := by
      rw [integral_gaussianPDFReal_eq_one 0 (by norm_num)]
      ring



theorem gaussianPDFReal_le_peak
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  unfold gaussianPDFReal
  have hden : 0 < (2 : ℝ) * (v : ℝ) := by
    positivity
  have hexponent : -(x - m) ^ 2 / (2 * (v : ℝ)) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden.le
  have hexp : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hexponent
  exact mul_le_of_le_one_right (by positivity) hexp



theorem gaussianReal_real_Icc_le
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal m v).real (Icc a b) ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) := by
  rw [Measure.real, gaussianReal_apply_eq_integral m hv]
  rw [ENNReal.toReal_ofReal]
  · calc
      (∫ x in Icc a b, gaussianPDFReal m v x) ≤
          ∫ _x in Icc a b,
            (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
        apply setIntegral_mono_on
        · exact (integrable_gaussianPDFReal m v).integrableOn
        · exact integrableOn_const (by simp)
        · exact measurableSet_Icc
        · intro x hx
          exact gaussianPDFReal_le_peak m hv x
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        simp only [smul_eq_mul]
        ring
  · exact integral_nonneg fun x ↦ gaussianPDFReal_nonneg m v x


theorem gaussianReal_real_Icc_le_inv_sqrt
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal m v).real (Icc a b) ≤
      (b - a) / Real.sqrt (v : ℝ) := by
  have hpi : 1 ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hv0 : 0 ≤ (v : ℝ) := v.2
  have hsqrtv : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsqrt : Real.sqrt (v : ℝ) ≤
      Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  calc
    (gaussianReal m v).real (Icc a b) ≤
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) :=
      gaussianReal_real_Icc_le m hv hab
    _ ≤ (Real.sqrt (v : ℝ))⁻¹ * (b - a) := by
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hsqrtv hsqrt)
        (sub_nonneg.mpr hab)
    _ = (b - a) / Real.sqrt (v : ℝ) := by ring




theorem measureReal_barrier_le_of_terminal_split
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A near : Set Ω} (hA : MeasurableSet A)
    (hnear : MeasurableSet near) {D : Ω → ℝ} {r V M : ℝ}
    (hr : 0 < r)
    (hDnonneg : ∀ omega ∈ A, 0 ≤ D omega)
    (hDintegrable : IntegrableOn D A P)
    (hD : ∀ omega ∈ A \ near, r ≤ D omega)
    (hweighted : ∫ omega in A, D omega ∂P ≤ V)
    (hnearMass : P.real (A ∩ near) ≤ r * M) :
    P.real A ≤ V / r + r * M := by
  have hfarMeas : MeasurableSet (A \ near) := hA.diff hnear
  have hsplit : A = (A ∩ near) ∪ (A \ near) := by
    ext omega
    by_cases h : omega ∈ near <;> simp
  have hfarWeighted :
      r * P.real (A \ near) ≤ ∫ omega in A \ near, D omega ∂P := by
    calc
      r * P.real (A \ near) = ∫ _omega in A \ near, r ∂P := by
        rw [setIntegral_const]
        simp only [smul_eq_mul]
        ring
      _ ≤ ∫ omega in A \ near, D omega ∂P := by
        apply setIntegral_mono_on
        · exact integrableOn_const
        · exact hDintegrable.mono_set diff_subset
        · exact hfarMeas
        · intro omega homega
          exact hD omega homega
  have hfarIntegral_le :
      (∫ omega in A \ near, D omega ∂P) ≤ ∫ omega in A, D omega ∂P := by
    apply setIntegral_mono_set hDintegrable
    · change ∀ᵐ omega ∂P.restrict A, (0 : ℝ) ≤ D omega
      rw [ae_restrict_iff' hA]
      exact Filter.Eventually.of_forall fun omega homega ↦
        hDnonneg omega homega
    · filter_upwards with omega
      exact fun homega ↦ diff_subset homega
  have hfarMass : P.real (A \ near) ≤ V / r := by
    rw [le_div_iff₀ hr]
    rw [mul_comm]
    exact (hfarWeighted.trans hfarIntegral_le).trans hweighted
  rw [hsplit]
  calc
    P.real ((A ∩ near) ∪ (A \ near)) ≤
        P.real (A ∩ near) + P.real (A \ near) :=
      measureReal_union_le _ _
    _ ≤ r * M + V / r := add_le_add hnearMass hfarMass
    _ = V / r + r * M := add_comm _ _

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperRankinCharacteristic.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem1144

noncomputable section











noncomputable def harperRankinCharacteristicExponent
    (p : ℕ) (a t u v : ℝ) (b : Bool) : ℂ :=
  ((v * harperRankinCenteredLinearPrimeIncrement p a t u b : ℝ) : ℂ) *
    Complex.I

theorem norm_harperRankinCharacteristicExponent
    (p : ℕ) (a t u v : ℝ) (b : Bool) :
    ‖harperRankinCharacteristicExponent p a t u v b‖ =
      |v| * |harperRankinCenteredLinearPrimeIncrement p a t u b| := by
  rw [harperRankinCharacteristicExponent, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul]

theorem norm_harperRankinCharacteristicExponent_le_one
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a)
    (t u v : ℝ)
    (hsmall : |v| * (2 * (Real.sqrt (p : ℝ))⁻¹) ≤ 1)
    (b : Bool) :
    ‖harperRankinCharacteristicExponent p a t u v b‖ ≤ 1 := by
  rw [norm_harperRankinCharacteristicExponent]
  exact (mul_le_mul_of_nonneg_left
      (abs_harperRankinCenteredLinearPrimeIncrement_le hp ha t u b)
      (abs_nonneg v)).trans hsmall



noncomputable def harperRankinCharacteristicQuadratic
    (p : ℕ) (a t u v : ℝ) (b : Bool) : ℂ :=
  1 + harperRankinCharacteristicExponent p a t u v b +
    harperRankinCharacteristicExponent p a t u v b ^ 2 / 2

theorem norm_exp_harperRankinCharacteristicExponent_sub_quadratic_le
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a)
    (t u v : ℝ)
    (hsmall : |v| * (2 * (Real.sqrt (p : ℝ))⁻¹) ≤ 1)
    (b : Bool) :
    ‖Complex.exp (harperRankinCharacteristicExponent p a t u v b) -
        harperRankinCharacteristicQuadratic p a t u v b‖ ≤
      |v| ^ 3 *
        |harperRankinCenteredLinearPrimeIncrement p a t u b| ^ 3 := by
  let z := harperRankinCharacteristicExponent p a t u v b
  have hz : ‖z‖ ≤ 1 :=
    norm_harperRankinCharacteristicExponent_le_one hp ha t u v hsmall b
  have hExp := Complex.exp_bound hz (n := 3) (by decide)
  have hpoly :
      (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) =
        harperRankinCharacteristicQuadratic p a t u v b := by
    dsimp [harperRankinCharacteristicQuadratic, z]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hpoly] at hExp
  calc
    ‖Complex.exp z - harperRankinCharacteristicQuadratic p a t u v b‖ ≤
        ‖z‖ ^ 3 *
          ((Nat.succ 3 : ℝ) * ((Nat.factorial 3) * (3 : ℕ) : ℝ)⁻¹) :=
      hExp
    _ ≤ ‖z‖ ^ 3 := by
      have hzpow : 0 ≤ ‖z‖ ^ 3 := by positivity
      norm_num [Nat.factorial]
      linarith
    _ = |v| ^ 3 *
        |harperRankinCenteredLinearPrimeIncrement p a t u b| ^ 3 := by
      rw [norm_harperRankinCharacteristicExponent]
      ring


noncomputable def harperRankinTiltedLinearPrimeCharacteristic
    (p : ℕ) (a t u v : ℝ) : ℂ :=
  ∫ b, Complex.exp (harperRankinCharacteristicExponent p a t u v b)
    ∂harperRankinTiltedCoin p a t

theorem integral_harperRankinCharacteristicExponent
    (p : ℕ) (a t u v : ℝ) :
    (∫ b, harperRankinCharacteristicExponent p a t u v b
        ∂harperRankinTiltedCoin p a t) = 0 := by
  unfold harperRankinCharacteristicExponent
  calc
    (∫ b,
        ((v * harperRankinCenteredLinearPrimeIncrement p a t u b : ℝ) : ℂ) *
          Complex.I ∂harperRankinTiltedCoin p a t) =
        (∫ b,
          ((v * harperRankinCenteredLinearPrimeIncrement p a t u b : ℝ) : ℂ)
          ∂harperRankinTiltedCoin p a t) * Complex.I :=
      integral_mul_const Complex.I _
    _ =
        (((∫ b, v * harperRankinCenteredLinearPrimeIncrement p a t u b
            ∂harperRankinTiltedCoin p a t : ℝ) : ℂ) * Complex.I) := by
      congr 1
      exact integral_ofReal
    _ = 0 := by
      rw [integral_const_mul,
        integral_harperRankinCenteredLinearPrimeIncrement]
      simp

theorem integral_harperRankinCharacteristicExponent_sq
    (p : ℕ) (a t u v : ℝ) :
    (∫ b, harperRankinCharacteristicExponent p a t u v b ^ 2
        ∂harperRankinTiltedCoin p a t) =
      -((v ^ 2 * harperRankinCenteredLinearPrimeVariance p a t u : ℝ) : ℂ) := by
  have hpoint (b : Bool) :
      harperRankinCharacteristicExponent p a t u v b ^ 2 =
        -((v ^ 2 *
          harperRankinCenteredLinearPrimeIncrement p a t u b ^ 2 : ℝ) : ℂ) := by
    unfold harperRankinCharacteristicExponent
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  simp_rw [hpoint]
  rw [integral_neg]
  have hcast :
      (∫ b,
          ((v ^ 2 *
            harperRankinCenteredLinearPrimeIncrement p a t u b ^ 2 : ℝ) : ℂ)
          ∂harperRankinTiltedCoin p a t) =
        ((∫ b, v ^ 2 *
            harperRankinCenteredLinearPrimeIncrement p a t u b ^ 2
            ∂harperRankinTiltedCoin p a t : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast, integral_const_mul,
    integral_harperRankinCenteredLinearPrimeIncrement_sq]

theorem integral_harperRankinCharacteristicQuadratic
    (p : ℕ) (a t u v : ℝ) :
    (∫ b, harperRankinCharacteristicQuadratic p a t u v b
        ∂harperRankinTiltedCoin p a t) =
      1 - ((v ^ 2 * harperRankinCenteredLinearPrimeVariance p a t u / 2 : ℝ) : ℂ) := by
  have hone :
      (∫ _b : Bool, (1 : ℂ) ∂harperRankinTiltedCoin p a t) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hdiv :
      (∫ b, harperRankinCharacteristicExponent p a t u v b ^ 2 / 2
          ∂harperRankinTiltedCoin p a t) =
        -((v ^ 2 * harperRankinCenteredLinearPrimeVariance p a t u : ℝ) : ℂ) /
          2 := by
    calc
      (∫ b, harperRankinCharacteristicExponent p a t u v b ^ 2 / 2
          ∂harperRankinTiltedCoin p a t) =
          (∫ b, harperRankinCharacteristicExponent p a t u v b ^ 2
            ∂harperRankinTiltedCoin p a t) / 2 := integral_div 2 _
      _ = _ := by rw [integral_harperRankinCharacteristicExponent_sq]
  unfold harperRankinCharacteristicQuadratic
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    hone, integral_harperRankinCharacteristicExponent, hdiv]
  push_cast
  ring



theorem norm_harperRankinTiltedLinearPrimeCharacteristic_sub_quadratic_le
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a)
    (t u v : ℝ)
    (hsmall : |v| * (2 * (Real.sqrt (p : ℝ))⁻¹) ≤ 1) :
    ‖harperRankinTiltedLinearPrimeCharacteristic p a t u v -
        (1 - ((v ^ 2 * harperRankinCenteredLinearPrimeVariance p a t u / 2 : ℝ) : ℂ))‖ ≤
      8 * |v| ^ 3 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  let R : Bool → ℂ := fun b ↦
    Complex.exp (harperRankinCharacteristicExponent p a t u v b) -
      harperRankinCharacteristicQuadratic p a t u v b
  have hidentity :
      harperRankinTiltedLinearPrimeCharacteristic p a t u v -
          (1 - ((v ^ 2 * harperRankinCenteredLinearPrimeVariance p a t u / 2 : ℝ) : ℂ)) =
        ∫ b, R b ∂harperRankinTiltedCoin p a t := by
    rw [← integral_harperRankinCharacteristicQuadratic p a t u v]
    exact (integral_sub Integrable.of_finite Integrable.of_finite).symm
  rw [hidentity]
  calc
    ‖∫ b, R b ∂harperRankinTiltedCoin p a t‖ ≤
        ∫ b, ‖R b‖ ∂harperRankinTiltedCoin p a t :=
      norm_integral_le_integral_norm R
    _ ≤ ∫ b,
        |v| ^ 3 * |harperRankinCenteredLinearPrimeIncrement p a t u b| ^ 3
        ∂harperRankinTiltedCoin p a t := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro b
      exact norm_exp_harperRankinCharacteristicExponent_sub_quadratic_le
        hp ha t u v hsmall b
    _ = |v| ^ 3 *
        ∫ b, |harperRankinCenteredLinearPrimeIncrement p a t u b| ^ 3
          ∂harperRankinTiltedCoin p a t := by
      rw [integral_const_mul]
    _ ≤ |v| ^ 3 * (8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
      exact mul_le_mul_of_nonneg_left
        (integral_abs_harperRankinCenteredLinearPrimeIncrement_pow_three_le
          hp ha t u) (by positivity)
    _ = 8 * |v| ^ 3 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by ring




noncomputable def harperRankinCenteredLinearPrimeBlockSum
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) (eta : Problem520.HarperPrimeCube y) : ℝ :=
  ∑ p ∈ S, harperRankinCenteredLinearPrimeIncrement p.1 a t u (eta p)


noncomputable def harperRankinLinearBlockVariance
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) : ℝ :=
  ∑ p ∈ S, harperRankinCenteredLinearPrimeVariance p.1 a t u

theorem harperRankinCenteredLinearPrimeVariance_nonneg
    (p : ℕ) (a t u : ℝ) :
    0 ≤ harperRankinCenteredLinearPrimeVariance p a t u := by
  rw [← integral_harperRankinCenteredLinearPrimeIncrement_sq]
  exact integral_nonneg fun b ↦ sq_nonneg _

theorem harperRankinLinearBlockVariance_nonneg
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) :
    0 ≤ harperRankinLinearBlockVariance y S a t u := by
  unfold harperRankinLinearBlockVariance
  exact Finset.sum_nonneg fun p hp ↦
    harperRankinCenteredLinearPrimeVariance_nonneg p.1 a t u



theorem harperRankinCenteredLinearPrimeVariance_le_inv
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t u : ℝ) :
    harperRankinCenteredLinearPrimeVariance p a t u ≤ (p : ℝ)⁻¹ := by
  let r : ℝ := harperRankinEulerRadius p a
  let c : ℝ := Real.cos (u * Real.log (p : ℝ))
  let bias : ℝ := harperRankinTiltBias p a t
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hrle : r ≤ (Real.sqrt (p : ℝ))⁻¹ :=
    harperRankinEulerRadius_le_inv_sqrt hp ha
  have hcSq : c ^ 2 ≤ 1 := by
    dsimp only [c]
    nlinarith [Real.neg_one_le_cos (u * Real.log (p : ℝ)),
      Real.cos_le_one (u * Real.log (p : ℝ))]
  have hbAbs : |bias| ≤ 1 := abs_harperRankinTiltBias_le_one p a t
  have hbSq : bias ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg bias) hbAbs
  have hbFactor0 : 0 ≤ 1 - bias ^ 2 := sub_nonneg.mpr hbSq
  have hrSq : r ^ 2 ≤ (Real.sqrt (p : ℝ))⁻¹ ^ 2 :=
    pow_le_pow_left₀ hr hrle 2
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hinvSq : (Real.sqrt (p : ℝ))⁻¹ ^ 2 = (p : ℝ)⁻¹ := by
    calc
      (Real.sqrt (p : ℝ))⁻¹ ^ 2 =
          (Real.sqrt (p : ℝ) ^ 2)⁻¹ := by rw [inv_pow]
      _ = (p : ℝ)⁻¹ := by rw [Real.sq_sqrt hpR]
  unfold harperRankinCenteredLinearPrimeVariance
  change (r * c) ^ 2 * (1 - bias ^ 2) ≤ (p : ℝ)⁻¹
  calc
    (r * c) ^ 2 * (1 - bias ^ 2) ≤ (r * c) ^ 2 * 1 := by
      gcongr
      nlinarith [sq_nonneg bias]
    _ = r ^ 2 * c ^ 2 := by ring
    _ ≤ r ^ 2 * 1 := by gcongr
    _ ≤ (Real.sqrt (p : ℝ))⁻¹ ^ 2 := by simpa using hrSq
    _ = (p : ℝ)⁻¹ := hinvSq


noncomputable def harperRankinCharacteristicBlockExponent
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) (eta : Problem520.HarperPrimeCube y) : ℂ :=
  ((v * harperRankinCenteredLinearPrimeBlockSum y S a t u eta : ℝ) : ℂ) *
    Complex.I

theorem harperRankinCharacteristicBlockExponent_eq_sum
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) (eta : Problem520.HarperPrimeCube y) :
    harperRankinCharacteristicBlockExponent y S a t u v eta =
      ∑ p ∈ S,
        harperRankinCharacteristicExponent p.1 a t u v (eta p) := by
  unfold harperRankinCharacteristicBlockExponent
    harperRankinCenteredLinearPrimeBlockSum harperRankinCharacteristicExponent
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

theorem exp_harperRankinCharacteristicBlockExponent_eq_prod
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) (eta : Problem520.HarperPrimeCube y) :
    Complex.exp (harperRankinCharacteristicBlockExponent y S a t u v eta) =
      ∏ p ∈ S,
        Complex.exp (harperRankinCharacteristicExponent p.1 a t u v (eta p)) := by
  rw [harperRankinCharacteristicBlockExponent_eq_sum, Complex.exp_sum]


noncomputable def harperRankinTiltedLinearPrimeBlockCharacteristic
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) : ℂ :=
  ∫ eta, Complex.exp
      (harperRankinCharacteristicBlockExponent y S a t u v eta)
    ∂harperRankinTiltedCubeLaw y a t

theorem integral_harperRankinTiltedCube_eval_complex
    (y : ℕ) (a t : ℝ) (p : Problem520.HarperPrimeIndex y)
    (g : Bool → ℂ) :
    (∫ eta, g (eta p) ∂harperRankinTiltedCubeLaw y a t) =
      ∫ b, g b ∂harperRankinTiltedCoin p.1 a t := by
  have hmp := measurePreserving_harperRankinTiltedCube_eval y a t p
  calc
    (∫ eta, g (eta p) ∂harperRankinTiltedCubeLaw y a t) =
        ∫ b, g b ∂Measure.map
          (fun eta : Problem520.HarperPrimeCube y ↦ eta p)
          (harperRankinTiltedCubeLaw y a t) := by
      symm
      exact integral_map hmp.measurable.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ b, g b ∂harperRankinTiltedCoin p.1 a t := by
      rw [hmp.map_eq]

theorem harperRankinTiltedLinearPrimeBlockCharacteristic_eq_prod
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) :
    harperRankinTiltedLinearPrimeBlockCharacteristic y S a t u v =
      ∏ p ∈ S,
        harperRankinTiltedLinearPrimeCharacteristic p.1 a t u v := by
  let coord : S → Problem520.HarperPrimeCube y → Bool :=
    fun p eta ↦ eta p.1
  let g : (p : S) → Bool → ℂ := fun p b ↦
    Complex.exp (harperRankinCharacteristicExponent p.1.1 a t u v b)
  have hcoord : iIndepFun coord (harperRankinTiltedCubeLaw y a t) := by
    exact iIndepFun.precomp Subtype.val_injective
      (iIndepFun_harperRankinTiltedCube_coordinates y a t)
  have hfunctions : iIndepFun
      (fun p : S ↦ g p ∘ coord p) (harperRankinTiltedCubeLaw y a t) :=
    hcoord.comp g (fun _ ↦ measurable_of_finite _)
  have hprod := hfunctions.integral_fun_prod_eq_prod_integral
    (fun p ↦ (measurable_of_finite (g p ∘ coord p)).aestronglyMeasurable)
  calc
    harperRankinTiltedLinearPrimeBlockCharacteristic y S a t u v =
        ∫ eta, ∏ p ∈ S,
          Complex.exp
            (harperRankinCharacteristicExponent p.1 a t u v (eta p))
          ∂harperRankinTiltedCubeLaw y a t := by
      apply integral_congr_ae
      exact ae_of_all _ fun eta ↦
        exp_harperRankinCharacteristicBlockExponent_eq_prod
          y S a t u v eta
    _ = ∫ eta, ∏ p : S,
          Complex.exp
            (harperRankinCharacteristicExponent p.1.1 a t u v (eta p.1))
          ∂harperRankinTiltedCubeLaw y a t := by
      congr 1
      funext eta
      exact (Finset.prod_coe_sort S
        (fun p ↦ Complex.exp
          (harperRankinCharacteristicExponent p.1 a t u v (eta p)))).symm
    _ = ∏ p : S,
        ∫ eta,
          Complex.exp
            (harperRankinCharacteristicExponent p.1.1 a t u v (eta p.1))
          ∂harperRankinTiltedCubeLaw y a t := by
      simpa only [coord, g, Function.comp_apply] using hprod
    _ = ∏ p : S,
        harperRankinTiltedLinearPrimeCharacteristic p.1.1 a t u v := by
      apply Finset.prod_congr rfl
      intro p hp
      simpa only [harperRankinTiltedLinearPrimeCharacteristic] using
        integral_harperRankinTiltedCube_eval_complex y a t p.1
          (fun b ↦ Complex.exp
            (harperRankinCharacteristicExponent p.1.1 a t u v b))
    _ = ∏ p ∈ S,
        harperRankinTiltedLinearPrimeCharacteristic p.1 a t u v :=
      Finset.prod_coe_sort S
        (fun p ↦ harperRankinTiltedLinearPrimeCharacteristic p.1 a t u v)


noncomputable def harperRankinPrimeGaussianQuadratic
    (p : ℕ) (a t u v : ℝ) : ℝ :=
  v ^ 2 * harperRankinCenteredLinearPrimeVariance p a t u / 2

theorem harperRankinPrimeGaussianQuadratic_nonneg
    (p : ℕ) (a t u v : ℝ) :
    0 ≤ harperRankinPrimeGaussianQuadratic p a t u v := by
  unfold harperRankinPrimeGaussianQuadratic
  exact div_nonneg
    (mul_nonneg (sq_nonneg v)
      (harperRankinCenteredLinearPrimeVariance_nonneg p a t u))
    (by norm_num)

theorem sum_harperRankinPrimeGaussianQuadratic
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) :
    (∑ p ∈ S, harperRankinPrimeGaussianQuadratic p.1 a t u v) =
      v ^ 2 * harperRankinLinearBlockVariance y S a t u / 2 := by
  unfold harperRankinPrimeGaussianQuadratic harperRankinLinearBlockVariance
  rw [← Finset.sum_div, ← Finset.mul_sum]

theorem norm_harperRankinTiltedLinearPrimeCharacteristic_le_one
    (p : ℕ) (a t u v : ℝ) :
    ‖harperRankinTiltedLinearPrimeCharacteristic p a t u v‖ ≤ 1 := by
  unfold harperRankinTiltedLinearPrimeCharacteristic
  calc
    ‖∫ b, Complex.exp (harperRankinCharacteristicExponent p a t u v b)
        ∂harperRankinTiltedCoin p a t‖ ≤
        ∫ b, ‖Complex.exp (harperRankinCharacteristicExponent p a t u v b)‖
          ∂harperRankinTiltedCoin p a t := norm_integral_le_integral_norm _
    _ = ∫ _b : Bool, (1 : ℝ) ∂harperRankinTiltedCoin p a t := by
      apply integral_congr_ae
      exact ae_of_all _ fun b ↦ by
        unfold harperRankinCharacteristicExponent
        exact Complex.norm_exp_ofReal_mul_I _
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

theorem prod_exp_neg_harperRankinPrimeGaussianQuadratic
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) :
    (∏ p ∈ S,
        Complex.exp (-(harperRankinPrimeGaussianQuadratic p.1 a t u v : ℂ))) =
      Complex.exp
        (-((v ^ 2 * harperRankinLinearBlockVariance y S a t u / 2 : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum]
  congr 1
  rw [← sum_harperRankinPrimeGaussianQuadratic y S a t u v]
  push_cast
  rw [Finset.sum_neg_distrib]



theorem norm_harperRankinTiltedLinearPrimeBlockCharacteristic_sub_gaussian_le
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (hprime : ∀ p ∈ S, 1 ≤ p.1) {a : ℝ} (ha : 0 ≤ a)
    (t u v : ℝ)
    (hsmall : ∀ p ∈ S,
      |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1)
    (hquad : ∀ p ∈ S,
      harperRankinPrimeGaussianQuadratic p.1 a t u v ≤ 1 / 2) :
    ‖harperRankinTiltedLinearPrimeBlockCharacteristic y S a t u v -
        Complex.exp
          (-((v ^ 2 * harperRankinLinearBlockVariance y S a t u / 2 : ℝ) : ℂ))‖ ≤
      (∑ p ∈ S, 8 * |v| ^ 3 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) +
        ∑ p ∈ S, harperRankinPrimeGaussianQuadratic p.1 a t u v ^ 2 := by
  let phi : Problem520.HarperPrimeIndex y → ℂ := fun p ↦
    harperRankinTiltedLinearPrimeCharacteristic p.1 a t u v
  let linearGaussian : Problem520.HarperPrimeIndex y → ℂ := fun p ↦
    (1 : ℂ) - (harperRankinPrimeGaussianQuadratic p.1 a t u v : ℂ)
  let exactGaussian : Problem520.HarperPrimeIndex y → ℂ := fun p ↦
    Complex.exp (-(harperRankinPrimeGaussianQuadratic p.1 a t u v : ℂ))
  have hphi : ∀ p ∈ S, ‖phi p‖ ≤ 1 := fun p hp ↦
    norm_harperRankinTiltedLinearPrimeCharacteristic_le_one p.1 a t u v
  have hlinear' : ∀ p ∈ S, ‖linearGaussian p‖ ≤ 1 := by
    intro p hp
    have hq0 := harperRankinPrimeGaussianQuadratic_nonneg p.1 a t u v
    have hq1 : harperRankinPrimeGaussianQuadratic p.1 a t u v ≤ 1 :=
      (hquad p hp).trans (by norm_num)
    rw [show linearGaussian p =
      (1 : ℂ) - (harperRankinPrimeGaussianQuadratic p.1 a t u v : ℂ) by rfl,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq1)]
    linarith
  have hexact : ∀ p ∈ S, ‖exactGaussian p‖ ≤ 1 := by
    intro p hp
    rw [show exactGaussian p =
      Complex.exp (-(harperRankinPrimeGaussianQuadratic p.1 a t u v : ℂ)) by rfl,
      Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (harperRankinPrimeGaussianQuadratic_nonneg p.1 a t u v))
  have hfirst := Problem520.norm_prod_sub_prod_le_sum_norm_sub
    S phi linearGaussian hphi hlinear'
  have hsecond := Problem520.norm_prod_sub_prod_le_sum_norm_sub
    S linearGaussian exactGaussian hlinear' hexact
  rw [harperRankinTiltedLinearPrimeBlockCharacteristic_eq_prod,
    ← prod_exp_neg_harperRankinPrimeGaussianQuadratic y S a t u v]
  calc
    ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, exactGaussian p‖ ≤
        ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, linearGaussian p‖ +
          ‖(∏ p ∈ S, linearGaussian p) - ∏ p ∈ S, exactGaussian p‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ p ∈ S,
          8 * |v| ^ 3 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) +
        ∑ p ∈ S, harperRankinPrimeGaussianQuadratic p.1 a t u v ^ 2 := by
      apply add_le_add
      · exact hfirst.trans (Finset.sum_le_sum fun p hp ↦ by
          simpa only [phi, linearGaussian,
            harperRankinPrimeGaussianQuadratic] using
            norm_harperRankinTiltedLinearPrimeCharacteristic_sub_quadratic_le
              (hprime p hp) ha t u v (hsmall p hp))
      · exact hsecond.trans (Finset.sum_le_sum fun p hp ↦ by
          simpa only [linearGaussian, exactGaussian] using
            Problem520.norm_one_sub_sub_exp_neg_le_sq
              (harperRankinPrimeGaussianQuadratic_nonneg p.1 a t u v)
              ((hquad p hp).trans (by norm_num)))



theorem norm_harperRankinScheduledBlockCharacteristic_sub_gaussian_le
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t u v : ℝ)
    (hsmall : ∀ p ∈ Problem520.harperScheduledPrimeBlock y j,
      |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1)
    (hquad : ∀ p ∈ Problem520.harperScheduledPrimeBlock y j,
      harperRankinPrimeGaussianQuadratic p.1 a t u v ≤ 1 / 2) :
    ‖harperRankinTiltedLinearPrimeBlockCharacteristic y
          (Problem520.harperScheduledPrimeBlock y j) a t u v -
        Complex.exp
          (-((v ^ 2 * harperRankinLinearBlockVariance y
            (Problem520.harperScheduledPrimeBlock y j) a t u / 2 : ℝ) : ℂ))‖ ≤
      16 * |v| ^ 3 *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ +
        ∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
          harperRankinPrimeGaussianQuadratic p.1 a t u v ^ 2 := by
  let S := Problem520.harperScheduledPrimeBlock y j
  have hgeneral :=
    norm_harperRankinTiltedLinearPrimeBlockCharacteristic_sub_gaussian_le
      y S
      (fun p hp ↦ by
        have := Problem520.four_le_prime_of_mem_harperScheduledPrimeBlock hp
        omega)
      ha t u v hsmall hquad
  rw [Problem520.sum_characteristicCubic_eq_blockCubicRemainder] at hgeneral
  have hcubic := Problem520.harperBlockCubicRemainder_scheduled_le y j
  calc
    ‖harperRankinTiltedLinearPrimeBlockCharacteristic y S a t u v -
        Complex.exp
          (-((v ^ 2 * harperRankinLinearBlockVariance y S a t u / 2 : ℝ) : ℂ))‖ ≤
        12 * |v| ^ 3 * Problem520.harperBlockCubicRemainder y S +
          ∑ p ∈ S, harperRankinPrimeGaussianQuadratic p.1 a t u v ^ 2 :=
      hgeneral
    _ ≤ 12 * |v| ^ 3 *
          ((4 / 3 : ℝ) *
            (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) +
          ∑ p ∈ S, harperRankinPrimeGaussianQuadratic p.1 a t u v ^ 2 := by
      gcongr
    _ = 16 * |v| ^ 3 *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ +
          ∑ p ∈ S, harperRankinPrimeGaussianQuadratic p.1 a t u v ^ 2 := by
      ring

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperEconomicalScaleComparison.lean.
section

namespace Erdos
namespace Problem520










theorem eight_le_harperEconomicalShellPathLength
    {y J shell : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    8 ≤ harperEconomicalShellPathLength y J shell := by
  have hquarter := harperEconomical_shellShift_le_quarter hlarge hshell
  unfold harperEconomicalShellPathLength harperEconomicalPathLength
    harperEconomicalStart
  omega

theorem eight_le_harperEconomicalCentralPathLength
    {y J depth : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hdepth : depth < harperEconomicalCentralDepth y) :
    8 ≤ harperEconomicalCentralPathLength y J depth := by
  unfold harperEconomicalCentralDepth at hdepth
  unfold harperEconomicalCentralPathLength harperEconomicalPathLength
    harperEconomicalStart
  omega

theorem one_add_logLogNat_le_four_mul_economicalShellPathLength
    {y J shell : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    1 + logLogNat y ≤
      4 * (harperEconomicalShellPathLength y J shell : ℝ) := by
  have hscale :=
    one_add_logLogNat_le_two_mul_economicalShellPathLength_add_ten
      hlarge hshell
  have hpath : (5 : ℝ) ≤
      harperEconomicalShellPathLength y J shell := by
    exact_mod_cast (show 5 ≤ harperEconomicalShellPathLength y J shell by
      exact (by omega : 5 ≤ 8).trans
        (eight_le_harperEconomicalShellPathLength hlarge hshell))
  linarith

theorem one_add_logLogNat_le_four_mul_economicalCentralPathLength
    {y J depth : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hdepth : depth < harperEconomicalCentralDepth y) :
    1 + logLogNat y ≤
      4 * (harperEconomicalCentralPathLength y J depth : ℝ) := by
  have hscale :=
    one_add_logLogNat_le_two_mul_economicalCentralPathLength_add_ten
      hlarge hdepth
  have hpath : (5 : ℝ) ≤
      harperEconomicalCentralPathLength y J depth := by
    exact_mod_cast (show 5 ≤ harperEconomicalCentralPathLength y J depth by
      exact (by omega : 5 ≤ 8).trans
        (eight_le_harperEconomicalCentralPathLength hlarge hdepth))
  linarith



theorem rpow_neg_one_third_le_of_scale_le_four_mul_path
    {scale path : ℝ} (hscale : 0 < scale) (hpath : 0 < path)
    (hcompare : scale ≤ 4 * path) :
    path ^ (-(1 : ℝ) / 3) ≤
      4 ^ ((1 : ℝ) / 3) * scale ^ (-(1 : ℝ) / 3) := by
  have hquarter : scale / 4 ≤ path := by linarith
  have hquarterPos : 0 < scale / 4 := div_pos hscale (by norm_num)
  have hmono :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
      (show (-(1 : ℝ) / 3) ≤ 0 by norm_num)
  have hpow : path ^ (-(1 : ℝ) / 3) ≤
      (scale / 4) ^ (-(1 : ℝ) / 3) :=
    hmono hquarterPos hpath hquarter
  calc
    path ^ (-(1 : ℝ) / 3) ≤
        (scale / 4) ^ (-(1 : ℝ) / 3) := hpow
    _ = scale ^ (-(1 : ℝ) / 3) /
        4 ^ (-(1 : ℝ) / 3) := by
      rw [Real.div_rpow hscale.le (by norm_num : (0 : ℝ) ≤ 4)]
    _ = 4 ^ ((1 : ℝ) / 3) * scale ^ (-(1 : ℝ) / 3) := by
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
        inv_inv]
      ring

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperRestrictedLocalFirstMoment.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520













noncomputable def normalizedHarperEulerLocalMass
    (y : ℕ) (positive : Bool) (n : ℕ) (omega : Omega) : ℝ :=
  ∫ t in harperEulerUnitInterval positive n,
    normalizedHarperEulerDensity y omega t


theorem volume_real_harperEulerUnitInterval_eq_one
    (positive : Bool) (n : ℕ) :
    volume.real (harperEulerUnitInterval positive n) = 1 := by
  cases positive <;>
    simp [harperEulerUnitInterval, Measure.real,
      Real.volume_Ioc, Real.volume_Ico]



end Problem520
end Erdos

end
