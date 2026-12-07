import Conjectures.Erdos.P1144.Part13
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Moments.Variance
import Conjectures.Erdos.P1144.Part14
import Conjectures.Erdos.P1144.Part10
import Conjectures.Erdos.P1144.Part09
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part01
import Conjectures.Erdos.P1144.Part05
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Conjectures.Erdos.P1144.Part12
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperWeightedProp3.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144











noncomputable def loglogNat (X : ℕ) : ℝ :=
  Real.log (Real.log (X : ℝ))


noncomputable def logloglogNat (X : ℕ) : ℝ :=
  Real.log (loglogNat X)


noncomputable def intervalLength (a b : ℝ) : ℝ :=
  max 0 (b - a)

theorem intervalLength_nonneg (a b : ℝ) :
    0 ≤ intervalLength a b := by
  unfold intervalLength
  exact le_max_left _ _


noncomputable def weightedIntervalMass (H : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in Set.Icc a b, (‖H t‖) ^ 2







structure HarperWeight
    (X : ℕ) (B ell M : ℝ) (H : ℝ → ℂ) where
  a0 : ℝ
  a1 : ℝ
  Cmu : ℝ
  a0_pos : 0 < a0
  a1_nonneg : 0 ≤ a1
  Cmu_nonneg : 0 ≤ Cmu
  ell_nonneg : 0 ≤ ell
  M_nonneg : 0 ≤ M
  interval_mass_nonneg :
    ∀ a b : ℝ, 0 ≤ weightedIntervalMass H a b
  mass_lower : a0 * ell ≤ M
  mass_upper : M ≤ a1 * ell
  local_mass :
    ∀ a b : ℝ,
      weightedIntervalMass H a b ≤
        Cmu * M * min 1 (ell * intervalLength a b)
  ell_polylog : ell ≤ (loglogNat X) ^ B


abbrev HarperWeightAdmissible := HarperWeight




structure PerronHarperWeight
    (X : ℕ) (B ell M : ℝ) (H : ℝ → ℂ)
    extends HarperWeight X B ell M H where
  supported_on_harper_range :
    ∀ t : ℝ, H t ≠ 0 →
      (loglogNat X) ^ (-(2 : ℝ)) ≤ |t| ∧ |t| ≤ (loglogNat X) ^ 2
  continuous_on_range :
    ContinuousOn H {t : ℝ | |t| ≤ (loglogNat X) ^ 2}
  c1_bound_on_range :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℝ, |t| ≤ (loglogNat X) ^ 2 → ‖deriv H t‖ ≤ K


section Volume

variable {ι : Type*}







structure WeightedGapCell (ι : Type*) where
  gaps : Finset ι
  left : ι → ℝ
  right : ι → ℝ
  gapLength : ι → ℝ
  length_le :
    ∀ i ∈ gaps, intervalLength (left i) (right i) ≤ gapLength i
  length_nonneg : ∀ i ∈ gaps, 0 ≤ gapLength i


noncomputable def weightedOrderedGapCellVolume
    {ι : Type*} (H : ℝ → ℂ) (cell : WeightedGapCell ι) : ℝ :=
  ∏ i ∈ cell.gaps, weightedIntervalMass H (cell.left i) (cell.right i)


noncomputable def weightedOrderedGapCellUpper
    {ι : Type*} {X : ℕ} {B ell M : ℝ} {H : ℝ → ℂ}
    (hH : HarperWeightAdmissible X B ell M H)
    (cell : WeightedGapCell ι) : ℝ :=
  ∏ i ∈ cell.gaps,
    hH.Cmu * M * min 1 (ell * cell.gapLength i)



structure WeightedResonantGapCell (ι : Type*) where
  cell : WeightedGapCell ι
  hyperLeft : ℝ
  hyperRight : ℝ
  hyperWidth : ℝ
  hyper_length_le : intervalLength hyperLeft hyperRight ≤ hyperWidth
  hyper_nonneg : 0 ≤ hyperWidth



noncomputable def weightedResonantHyperplaneVolume
    {ι : Type*} (H : ℝ → ℂ) (cell : WeightedResonantGapCell ι) : ℝ :=
  weightedIntervalMass H cell.hyperLeft cell.hyperRight *
    weightedOrderedGapCellVolume H cell.cell


noncomputable def weightedResonantHyperplaneUpper
    {ι : Type*} {X : ℕ} {B ell M : ℝ} {H : ℝ → ℂ}
    (hH : HarperWeightAdmissible X B ell M H)
    (cell : WeightedResonantGapCell ι) : ℝ :=
  (hH.Cmu * M * min 1 (ell * cell.hyperWidth)) *
    weightedOrderedGapCellUpper hH cell.cell


end Volume




noncomputable def truncatedZetaPoleFactor (_X : ℕ) (_t : ℝ) : ℂ :=
  1




noncomputable def completeIncrementWeight (X : ℕ) (ell : ℝ) : ℝ → ℂ :=
  fun t =>
    (Complex.exp (Complex.I * ((ell * t : ℝ) : ℂ)) - 1) *
      truncatedZetaPoleFactor X t




structure CompleteIncrementWeightAdmissibleInput
    (X : ℕ) (B ell M : ℝ) where
  a0 : ℝ
  a1 : ℝ
  Cmu : ℝ
  a0_pos : 0 < a0
  a1_nonneg : 0 ≤ a1
  Cmu_nonneg : 0 ≤ Cmu
  ell_nonneg : 0 ≤ ell
  M_nonneg : 0 ≤ M
  interval_mass_nonneg :
    ∀ a b : ℝ,
      0 ≤ weightedIntervalMass (completeIncrementWeight X ell) a b
  mass_lower : a0 * ell ≤ M
  mass_upper : M ≤ a1 * ell
  local_mass :
    ∀ a b : ℝ,
      weightedIntervalMass (completeIncrementWeight X ell) a b ≤
        Cmu * M * min 1 (ell * intervalLength a b)
  ell_polylog : ell ≤ (loglogNat X) ^ B





structure CompleteIncrementWeightBasicInput
    (X : ℕ) (B ell M : ℝ) where
  a0 : ℝ
  a1 : ℝ
  Kinf : ℝ
  Cmu : ℝ
  a0_pos : 0 < a0
  a1_nonneg : 0 ≤ a1
  Kinf_nonneg : 0 ≤ Kinf
  Cmu_nonneg : 0 ≤ Cmu
  ell_nonneg : 0 ≤ ell
  M_nonneg : 0 ≤ M
  interval_mass_nonneg :
    ∀ a b : ℝ,
      0 ≤ weightedIntervalMass (completeIncrementWeight X ell) a b
  mass_lower : a0 * ell ≤ M
  mass_upper : M ≤ a1 * ell
  interval_mass_le_mass :
    ∀ a b : ℝ,
      weightedIntervalMass (completeIncrementWeight X ell) a b ≤ M
  linfty_interval_mass :
    ∀ a b : ℝ,
      weightedIntervalMass (completeIncrementWeight X ell) a b ≤
        Kinf ^ 2 * ell ^ 2 * intervalLength a b
  Cmu_large : 1 ≤ Cmu
  Cmu_linf_large : Kinf ^ 2 ≤ Cmu * a0
  ell_polylog : ell ≤ (loglogNat X) ^ B




def completeIncrementWeightAdmissibleInput_of_basic
    {X : ℕ} {B ell M : ℝ}
    (h : CompleteIncrementWeightBasicInput X B ell M) :
    CompleteIncrementWeightAdmissibleInput X B ell M where
  a0 := h.a0
  a1 := h.a1
  Cmu := h.Cmu
  a0_pos := h.a0_pos
  a1_nonneg := h.a1_nonneg
  Cmu_nonneg := h.Cmu_nonneg
  ell_nonneg := h.ell_nonneg
  M_nonneg := h.M_nonneg
  interval_mass_nonneg := h.interval_mass_nonneg
  mass_lower := h.mass_lower
  mass_upper := h.mass_upper
  local_mass := by
    intro a b
    let len := intervalLength a b
    have hglobal :
        weightedIntervalMass (completeIncrementWeight X ell) a b ≤ h.Cmu * M := by
      exact (h.interval_mass_le_mass a b).trans
        (by
          calc
            M = 1 * M := by ring
            _ ≤ h.Cmu * M :=
              mul_le_mul_of_nonneg_right h.Cmu_large h.M_nonneg)
    have hlen_nonneg : 0 ≤ len := intervalLength_nonneg a b
    have hell_len_nonneg : 0 ≤ ell * len :=
      mul_nonneg h.ell_nonneg hlen_nonneg
    have hlinf_coeff : h.Kinf ^ 2 * ell ≤ h.Cmu * M := by
      calc
        h.Kinf ^ 2 * ell ≤ (h.Cmu * h.a0) * ell :=
          mul_le_mul_of_nonneg_right h.Cmu_linf_large h.ell_nonneg
        _ = h.Cmu * (h.a0 * ell) := by ring
        _ ≤ h.Cmu * M :=
          mul_le_mul_of_nonneg_left h.mass_lower h.Cmu_nonneg
    have hsmall :
        weightedIntervalMass (completeIncrementWeight X ell) a b ≤
          h.Cmu * M * (ell * intervalLength a b) := by
      have hlinf := h.linfty_interval_mass a b
      have hcoeff :
          h.Kinf ^ 2 * ell ^ 2 * len ≤ h.Cmu * M * (ell * len) := by
        calc
          h.Kinf ^ 2 * ell ^ 2 * len =
              (h.Kinf ^ 2 * ell) * (ell * len) := by ring
          _ ≤ (h.Cmu * M) * (ell * len) :=
              mul_le_mul_of_nonneg_right hlinf_coeff hell_len_nonneg
          _ = h.Cmu * M * (ell * len) := by ring
      exact hlinf.trans hcoeff
    by_cases hcase : ell * intervalLength a b ≤ 1
    · have hmin : min 1 (ell * intervalLength a b) =
          ell * intervalLength a b := min_eq_right hcase
      simpa [hmin] using hsmall
    · have hmin : min 1 (ell * intervalLength a b) = 1 := by
        exact min_eq_left (le_of_lt (lt_of_not_ge hcase))
      simpa [hmin] using hglobal
  ell_polylog := h.ell_polylog



def completeIncrementWeight_admissible
    {X : ℕ} {B ell M : ℝ}
    (h : CompleteIncrementWeightAdmissibleInput X B ell M) :
    HarperWeightAdmissible X B ell M (completeIncrementWeight X ell) where
  a0 := h.a0
  a1 := h.a1
  Cmu := h.Cmu
  a0_pos := h.a0_pos
  a1_nonneg := h.a1_nonneg
  Cmu_nonneg := h.Cmu_nonneg
  ell_nonneg := h.ell_nonneg
  M_nonneg := h.M_nonneg
  interval_mass_nonneg := h.interval_mass_nonneg
  mass_lower := h.mass_lower
  mass_upper := h.mass_upper
  local_mass := h.local_mass
  ell_polylog := h.ell_polylog




noncomputable def weightedCovarianceIntegral
    (_X _R : ℕ) (_H : ℝ → ℂ) (_alpha : ℕ → ℝ)
    (_omega : Omega) (_r _u : ℕ) : ℂ :=
  0


noncomputable def weightedRowMoment
    (X R k : ℕ) (H : ℝ → ℂ) (alpha : ℕ → ℝ)
    (omega : Omega) (r : ℕ) : ℝ :=
  ∑ u ∈ Finset.range R,
    (‖weightedCovarianceIntegral X R H alpha omega r u‖) ^ (2 * k)




noncomputable def weightedBarrierResidualExponent (B Q : ℝ) : ℝ :=
  Q - B - 15





noncomputable def weightedGapCost (X : ℕ) (ell h htilde : ℝ) : ℝ :=
  (Real.log (X : ℝ) / Real.exp htilde) *
    min 1 (ell * Real.exp h / Real.log (X : ℝ))





noncomputable def weightedResonantIndexCost
    (ell G Lpow : ℝ) : ℝ :=
  ell / (G * Lpow)



noncomputable def weightedProp3NonresonantBound
    (X R k : ℕ) (M C_B Cmu : ℝ) : ℝ :=
  (R : ℝ) * M ^ (2 * k) *
    ((Real.log (X : ℝ)) ^ ((2 : ℝ) / 3) / (R : ℝ) *
      (C_B * Cmu * (loglogNat X) ^ C_B) ^ (2 * k))




noncomputable def weightedProp3ResonantBound
    (X R k : ℕ) (M C_B Cmu : ℝ) : ℝ :=
  (R : ℝ) * M ^ (2 * k) *
    ((Real.log (X : ℝ)) ^ (-(1 : ℝ) / 3) *
      (C_B * Cmu * (k : ℝ) ^ 29 * (loglogNat X) ^ C_B) ^ (2 * k))



noncomputable def weightedProp3BarrierBound
    (X R k : ℕ) (B Q M C_B Cmu : ℝ) : ℝ :=
  (R : ℝ) * M ^ (2 * k) *
    ((C_B * Cmu * (k : ℝ) ^ 29 /
        (loglogNat X) ^ (weightedBarrierResidualExponent B Q)) ^ (2 * k))


noncomputable def weightedProp3ExplicitRowBound
    (X R k : ℕ) (B Q M C_B Cmu : ℝ) : ℝ :=
  weightedProp3NonresonantBound X R k M C_B Cmu +
    weightedProp3ResonantBound X R k M C_B Cmu +
      weightedProp3BarrierBound X R k B Q M C_B Cmu




noncomputable def weightedEnergyShellIntegral
    (_X : ℕ) (_H : ℝ → ℂ) (_omega : Omega) (_N : ℕ) : ℝ :=
  0




noncomputable def weightedNonresonantEnergyTerm
    (X k : ℕ) (H : ℝ → ℂ) (shells : Finset ℕ)
    (omega : Omega) : ℝ :=
  (Real.log (X : ℝ)) ^ ((2 : ℝ) / 3) *
    ∑ N ∈ shells,
      (1 / (((N : ℝ) ^ 2) + 1)) *
        (((logloglogNat X) / Real.log (X : ℝ) *
            weightedEnergyShellIntegral X H omega N) ^ (2 * k))




structure WeightedNonresonantEnergyCertificate where
  X : ℕ
  R : ℕ
  k : ℕ
  B : ℝ
  ell : ℝ
  M : ℝ
  C_B : ℝ
  H : ℝ → ℂ
  shells : Finset ℕ
  energyGood : Set Omega
  failEnergy : ℝ≥0∞
  weight : HarperWeight X B ell M H
  energy_bound :
    ∀ omega ∈ energyGood,
      weightedNonresonantEnergyTerm X k H shells omega ≤
        weightedProp3NonresonantBound X R k M C_B weight.Cmu
  prob_energy_compl : mu energyGoodᶜ ≤ failEnergy





noncomputable def weightedResonantGapContribution
    (_X _R _k : ℕ) (_B _Q _ell _M _G : ℝ)
    (_H : ℝ → ℂ) (_alpha : ℕ → ℝ)
    (_omega : Omega) (_r : ℕ) : ℝ :=
  0




noncomputable def weightedBarrierGapContribution
    (_X _R _k : ℕ) (_B _Q _ell _M _G : ℝ)
    (_H : ℝ → ℂ) (_alpha : ℕ → ℝ)
    (_omega : Omega) (_r : ℕ) : ℝ :=
  0





structure WeightedResonantGapCertificate where
  X : ℕ
  R : ℕ
  k : ℕ
  B : ℝ
  Q : ℝ
  ell : ℝ
  M : ℝ
  G : ℝ
  C_B : ℝ
  H : ℝ → ℂ
  alpha : ℕ → ℝ
  resonantGood : Set Omega
  failResonant : ℝ≥0∞
  weight : HarperWeight X B ell M H
  grid_spacing : ∀ r : ℕ, alpha r = alpha 0 + (r : ℝ) * G
  barrier_large : B + 115 ≤ Q
  large_pair_bound :
    ∀ omega ∈ resonantGood, ∀ r : ℕ, r < R →
      weightedResonantGapContribution X R k B Q ell M G H alpha omega r ≤
        weightedProp3ResonantBound X R k M C_B weight.Cmu
  low_barrier_bound :
    ∀ omega ∈ resonantGood, ∀ r : ℕ, r < R →
      weightedBarrierGapContribution X R k B Q ell M G H alpha omega r ≤
        weightedProp3BarrierBound X R k B Q M C_B weight.Cmu
  prob_resonant_compl : mu resonantGoodᶜ ≤ failResonant




noncomputable def weightedBadNeighborSet
    (X R : ℕ) (H : ℝ → ℂ) (alpha : ℕ → ℝ)
    (rho M : ℝ) (omega : Omega) (r : ℕ) : Finset ℕ := by
  classical
  exact
    (Finset.range R).filter fun u =>
      rho * M < ‖weightedCovarianceIntegral X R H alpha omega r u‖


noncomputable def weightedBadDegreeReal
    (X R : ℕ) (H : ℝ → ℂ) (alpha : ℕ → ℝ)
    (rho M : ℝ) (omega : Omega) (r : ℕ) : ℝ :=
  ((weightedBadNeighborSet X R H alpha rho M omega r).card : ℝ)




noncomputable def incrementCovarianceBadNeighborSet
    (X R : ℕ) (leftEnd rightEnd : ℕ → ℕ)
    (rho V : ℝ) (omega : Omega) (r : ℕ) : Finset ℕ := by
  classical
  exact
    (Finset.range R).filter fun u =>
      rho * V <
        |largePrimeIncrementCovariance omega X
          (leftEnd r) (rightEnd r) (leftEnd u) (rightEnd u)|




noncomputable def incrementCovarianceBadDegreeReal
    (X R : ℕ) (leftEnd rightEnd : ℕ → ℕ)
    (rho V : ℝ) (omega : Omega) (r : ℕ) : ℝ :=
  ((incrementCovarianceBadNeighborSet X R leftEnd rightEnd rho V omega r).card : ℝ)



def incrementCovarianceBadDegreeEvent
    (X R : ℕ) (leftEnd rightEnd : ℕ → ℕ)
    (rho V degreeBound : ℝ) : Set Omega :=
  {omega |
    ∀ r : ℕ, r < R →
      incrementCovarianceBadDegreeReal X R leftEnd rightEnd rho V omega r ≤
        degreeBound}


def incrementCovarianceBadDegreeNatEvent
    (X R : ℕ) (leftEnd rightEnd : ℕ → ℕ)
    (rho V : ℝ) (D : ℕ) : Set Omega :=
  {omega |
    ∀ r : ℕ, r < R →
      (incrementCovarianceBadNeighborSet X R leftEnd rightEnd rho V omega r).card ≤ D}


private def pairwiseNoBadOn
    (base : Finset ℕ) (bad : ℕ → ℕ → Prop) (s : Finset ℕ) : Prop :=
  s ⊆ base ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ bad a b







structure WeightedHarperProp3Certificate where
  X : ℕ
  R : ℕ
  k : ℕ
  B : ℝ
  ell : ℝ
  M : ℝ
  G : ℝ
  rho : ℝ
  H : ℝ → ℂ
  alpha : ℕ → ℝ
  good : Set Omega
  fail : ℝ≥0∞
  rowBound : ℝ
  degreeBound : ℝ
  weight_admissible : HarperWeightAdmissible X B ell M H
  grid_spacing : ∀ r : ℕ, alpha r = alpha 0 + (r : ℝ) * G
  rhoM_pos : 0 < rho * M
  moment_row_bound :
    ∀ omega ∈ good, ∀ r : ℕ, r < R →
      weightedRowMoment X R k H alpha omega r ≤ rowBound
  rowBound_degree :
    rowBound / (rho * M) ^ (2 * k) ≤ degreeBound
  prob_good_compl : mu goodᶜ ≤ fail


def incrementCovariancePairwiseGoodEvent
    (X : ℕ) (leftEnd rightEnd : ℕ → ℕ)
    (rho V : ℝ) (indexSet : Finset ℕ) : Set Omega :=
  {omega |
    ∀ r ∈ indexSet, ∀ u ∈ indexSet, r ≠ u →
      |largePrimeIncrementCovariance omega X
        (leftEnd r) (rightEnd r) (leftEnd u) (rightEnd u)| ≤ rho * V}





def incrementCovariancePrunedPairwiseEvent
    (X R : ℕ) (leftEnd rightEnd : ℕ → ℕ)
    (rho V : ℝ) (K : ℕ) : Set Omega :=
  {omega |
    ∃ indexSet : Finset ℕ,
      indexSet ⊆ Finset.range R ∧
        K ≤ indexSet.card ∧
          omega ∈ incrementCovariancePairwiseGoodEvent
            X leftEnd rightEnd rho V indexSet}










structure IncrementCovariancePrunedSubmeshCertificate where
  X : ℕ
  R : ℕ
  K : ℕ
  leftEnd : ℕ → ℕ
  rightEnd : ℕ → ℕ
  rho : ℝ
  V : ℝ
  good : Set Omega
  fail : ℝ≥0∞
  select : Omega → Finset ℕ
  select_subset_range :
    ∀ omega ∈ good, select omega ⊆ Finset.range R
  select_card_lower :
    ∀ omega ∈ good, K ≤ (select omega).card
  select_no_bad_pairs :
    ∀ omega ∈ good,
      ∀ r ∈ select omega, ∀ u ∈ select omega, r ≠ u →
        u ∉ incrementCovarianceBadNeighborSet
          X R leftEnd rightEnd rho V omega r
  prob_good_compl : mu goodᶜ ≤ fail





structure WeightedPerronReductionCertificate where
  prop3 : WeightedHarperProp3Certificate
  leftEnd : ℕ → ℕ
  rightEnd : ℕ → ℕ
  rhoActual : ℝ
  V : ℝ
  err : ℝ
  perronGood : Set Omega
  failPerron : ℝ≥0∞
  threshold_slack : prop3.rho * prop3.M + err ≤ rhoActual * V
  perron_error :
    ∀ omega ∈ perronGood, ∀ r : ℕ, r < prop3.R →
      ∀ u : ℕ, u < prop3.R →
        |largePrimeIncrementCovariance omega prop3.X
          (leftEnd r) (rightEnd r) (leftEnd u) (rightEnd u)| ≤
          ‖weightedCovarianceIntegral prop3.X prop3.R
            prop3.H prop3.alpha omega r u‖ + err
  prob_perron_compl : mu perronGoodᶜ ≤ failPerron




structure WeightedHarperProp3ExplicitCertificate where
  X : ℕ
  R : ℕ
  k : ℕ
  B : ℝ
  Q : ℝ
  ell : ℝ
  M : ℝ
  G : ℝ
  rho : ℝ
  C_B : ℝ
  Cprime_B : ℝ
  H : ℝ → ℂ
  alpha : ℕ → ℝ
  good : Set Omega
  fail : ℝ≥0∞
  degreeBound : ℝ
  weight : HarperWeight X B ell M H
  grid_spacing : ∀ r : ℕ, alpha r = alpha 0 + (r : ℝ) * G
  barrier_large : B + 115 ≤ Q
  moment_range :
    (k : ℝ) ≤ loglogNat X / (Cprime_B * logloglogNat X)
  Cprime_large :
    12 * (29 + C_B) ≤ Cprime_B
  rhoM_pos : 0 < rho * M
  moment_row_bound :
    ∀ omega ∈ good, ∀ r : ℕ, r < R →
      weightedRowMoment X R k H alpha omega r ≤
        weightedProp3ExplicitRowBound X R k B Q M C_B weight.Cmu
  rowBound_degree :
    weightedProp3ExplicitRowBound X R k B Q M C_B weight.Cmu /
      (rho * M) ^ (2 * k) ≤ degreeBound
  prob_good_compl : mu goodᶜ ≤ fail









structure WeightedHarperProp3ProofStepCertificate where
  X : ℕ
  R : ℕ
  k : ℕ
  B : ℝ
  Q : ℝ
  ell : ℝ
  M : ℝ
  G : ℝ
  rho : ℝ
  C_B : ℝ
  Cprime_B : ℝ
  H : ℝ → ℂ
  alpha : ℕ → ℝ
  energyGood : Set Omega
  resonantGood : Set Omega
  failEnergy : ℝ≥0∞
  failResonant : ℝ≥0∞
  degreeBound : ℝ
  nonresonantContribution : Omega → ℕ → ℝ
  resonantContribution : Omega → ℕ → ℝ
  barrierContribution : Omega → ℕ → ℝ
  weight : HarperWeight X B ell M H
  grid_spacing : ∀ r : ℕ, alpha r = alpha 0 + (r : ℝ) * G
  barrier_large : B + 115 ≤ Q
  moment_range :
    (k : ℝ) ≤ loglogNat X / (Cprime_B * logloglogNat X)
  Cprime_large :
    12 * (29 + C_B) ≤ Cprime_B
  rhoM_pos : 0 < rho * M
  row_decomposition :
    ∀ omega ∈ energyGood ∩ resonantGood, ∀ r : ℕ, r < R →
      weightedRowMoment X R k H alpha omega r ≤
        nonresonantContribution omega r +
          resonantContribution omega r +
            barrierContribution omega r
  nonresonant_bound :
    ∀ omega ∈ energyGood, ∀ r : ℕ, r < R →
      nonresonantContribution omega r ≤
        weightedProp3NonresonantBound X R k M C_B weight.Cmu
  resonant_bound :
    ∀ omega ∈ resonantGood, ∀ r : ℕ, r < R →
      resonantContribution omega r ≤
        weightedProp3ResonantBound X R k M C_B weight.Cmu
  barrier_bound :
    ∀ omega ∈ resonantGood, ∀ r : ℕ, r < R →
      barrierContribution omega r ≤
        weightedProp3BarrierBound X R k B Q M C_B weight.Cmu
  rowBound_degree :
    weightedProp3ExplicitRowBound X R k B Q M C_B weight.Cmu /
      (rho * M) ^ (2 * k) ≤ degreeBound
  prob_energy_compl : mu energyGoodᶜ ≤ failEnergy
  prob_resonant_compl : mu resonantGoodᶜ ≤ failResonant





structure WeightedHarperProp3StructuredCertificate where
  X : ℕ
  R : ℕ
  k : ℕ
  B : ℝ
  Q : ℝ
  ell : ℝ
  M : ℝ
  G : ℝ
  rho : ℝ
  C_B : ℝ
  Cprime_B : ℝ
  H : ℝ → ℂ
  alpha : ℕ → ℝ
  shells : Finset ℕ
  energyGood : Set Omega
  resonantGood : Set Omega
  failEnergy : ℝ≥0∞
  failResonant : ℝ≥0∞
  degreeBound : ℝ
  weight : HarperWeight X B ell M H
  grid_spacing : ∀ r : ℕ, alpha r = alpha 0 + (r : ℝ) * G
  barrier_large : B + 115 ≤ Q
  moment_range :
    (k : ℝ) ≤ loglogNat X / (Cprime_B * logloglogNat X)
  Cprime_large :
    12 * (29 + C_B) ≤ Cprime_B
  rhoM_pos : 0 < rho * M
  row_decomposition :
    ∀ omega ∈ energyGood ∩ resonantGood, ∀ r : ℕ, r < R →
      weightedRowMoment X R k H alpha omega r ≤
        weightedNonresonantEnergyTerm X k H shells omega +
          weightedResonantGapContribution X R k B Q ell M G H alpha omega r +
            weightedBarrierGapContribution X R k B Q ell M G H alpha omega r
  energy_bound :
    ∀ omega ∈ energyGood,
      weightedNonresonantEnergyTerm X k H shells omega ≤
        weightedProp3NonresonantBound X R k M C_B weight.Cmu
  large_pair_bound :
    ∀ omega ∈ resonantGood, ∀ r : ℕ, r < R →
      weightedResonantGapContribution X R k B Q ell M G H alpha omega r ≤
        weightedProp3ResonantBound X R k M C_B weight.Cmu
  low_barrier_bound :
    ∀ omega ∈ resonantGood, ∀ r : ℕ, r < R →
      weightedBarrierGapContribution X R k B Q ell M G H alpha omega r ≤
        weightedProp3BarrierBound X R k B Q M C_B weight.Cmu
  rowBound_degree :
    weightedProp3ExplicitRowBound X R k B Q M C_B weight.Cmu /
      (rho * M) ^ (2 * k) ≤ degreeBound
  prob_energy_compl : mu energyGoodᶜ ≤ failEnergy
  prob_resonant_compl : mu resonantGoodᶜ ≤ failResonant



noncomputable def weightedHarperProp3ProofSteps_of_structured
    (h : WeightedHarperProp3StructuredCertificate) :
    WeightedHarperProp3ProofStepCertificate where
  X := h.X
  R := h.R
  k := h.k
  B := h.B
  Q := h.Q
  ell := h.ell
  M := h.M
  G := h.G
  rho := h.rho
  C_B := h.C_B
  Cprime_B := h.Cprime_B
  H := h.H
  alpha := h.alpha
  energyGood := h.energyGood
  resonantGood := h.resonantGood
  failEnergy := h.failEnergy
  failResonant := h.failResonant
  degreeBound := h.degreeBound
  nonresonantContribution :=
    fun omega _r => weightedNonresonantEnergyTerm h.X h.k h.H h.shells omega
  resonantContribution :=
    fun omega r =>
      weightedResonantGapContribution
        h.X h.R h.k h.B h.Q h.ell h.M h.G h.H h.alpha omega r
  barrierContribution :=
    fun omega r =>
      weightedBarrierGapContribution
        h.X h.R h.k h.B h.Q h.ell h.M h.G h.H h.alpha omega r
  weight := h.weight
  grid_spacing := h.grid_spacing
  barrier_large := h.barrier_large
  moment_range := h.moment_range
  Cprime_large := h.Cprime_large
  rhoM_pos := h.rhoM_pos
  row_decomposition := h.row_decomposition
  nonresonant_bound := by
    intro omega homega _r _hr
    exact h.energy_bound omega homega
  resonant_bound := h.large_pair_bound
  barrier_bound := h.low_barrier_bound
  rowBound_degree := h.rowBound_degree
  prob_energy_compl := h.prob_energy_compl
  prob_resonant_compl := h.prob_resonant_compl



def weightedProp3ProofStepGood
    (h : WeightedHarperProp3ProofStepCertificate) : Set Omega :=
  h.energyGood ∩ h.resonantGood



def weightedProp3ProofStepFail
    (h : WeightedHarperProp3ProofStepCertificate) : ℝ≥0∞ :=
  h.failEnergy + h.failResonant



theorem prob_weightedProp3ProofStepGood_compl_le
    (h : WeightedHarperProp3ProofStepCertificate) :
    mu (weightedProp3ProofStepGood h)ᶜ ≤ weightedProp3ProofStepFail h := by
  have hsub :
      (weightedProp3ProofStepGood h)ᶜ ⊆ h.energyGoodᶜ ∪ h.resonantGoodᶜ := by
    intro omega hnot
    by_cases henergy : omega ∈ h.energyGood
    · right
      intro hres
      exact hnot ⟨henergy, hres⟩
    · left
      exact henergy
  calc
    mu (weightedProp3ProofStepGood h)ᶜ
        ≤ mu (h.energyGoodᶜ ∪ h.resonantGoodᶜ) :=
          measure_mono hsub
    _ ≤ mu h.energyGoodᶜ + mu h.resonantGoodᶜ :=
          measure_union_le _ _
    _ ≤ h.failEnergy + h.failResonant :=
          (add_le_add) h.prob_energy_compl h.prob_resonant_compl



noncomputable def weightedHarperProp3ExplicitCertificate_of_proofSteps
    (h : WeightedHarperProp3ProofStepCertificate) :
    WeightedHarperProp3ExplicitCertificate where
  X := h.X
  R := h.R
  k := h.k
  B := h.B
  Q := h.Q
  ell := h.ell
  M := h.M
  G := h.G
  rho := h.rho
  C_B := h.C_B
  Cprime_B := h.Cprime_B
  H := h.H
  alpha := h.alpha
  good := weightedProp3ProofStepGood h
  fail := weightedProp3ProofStepFail h
  degreeBound := h.degreeBound
  weight := h.weight
  grid_spacing := h.grid_spacing
  barrier_large := h.barrier_large
  moment_range := h.moment_range
  Cprime_large := h.Cprime_large
  rhoM_pos := h.rhoM_pos
  moment_row_bound := by
    intro omega homega r hr
    have henergy : omega ∈ h.energyGood := homega.1
    have hres : omega ∈ h.resonantGood := homega.2
    have hdec := h.row_decomposition omega homega r hr
    have hnon := h.nonresonant_bound omega henergy r hr
    have hresb := h.resonant_bound omega hres r hr
    have hbar := h.barrier_bound omega hres r hr
    unfold weightedProp3ExplicitRowBound
    linarith
  rowBound_degree := h.rowBound_degree
  prob_good_compl := prob_weightedProp3ProofStepGood_compl_le h




noncomputable def weightedHarperProp3Certificate_of_explicit
    (h : WeightedHarperProp3ExplicitCertificate) :
    WeightedHarperProp3Certificate where
  X := h.X
  R := h.R
  k := h.k
  B := h.B
  ell := h.ell
  M := h.M
  G := h.G
  rho := h.rho
  H := h.H
  alpha := h.alpha
  good := h.good
  fail := h.fail
  rowBound :=
    weightedProp3ExplicitRowBound h.X h.R h.k h.B h.Q h.M h.C_B h.weight.Cmu
  degreeBound := h.degreeBound
  weight_admissible := h.weight
  grid_spacing := h.grid_spacing
  rhoM_pos := h.rhoM_pos
  moment_row_bound := h.moment_row_bound
  rowBound_degree := h.rowBound_degree
  prob_good_compl := h.prob_good_compl



def weightedProp3BadDegreeEvent
    (h : WeightedHarperProp3Certificate) : Set Omega :=
  {omega |
    ∀ r : ℕ, r < h.R →
      weightedBadDegreeReal h.X h.R h.H h.alpha h.rho h.M omega r ≤
        h.degreeBound}




def weightedPerronIncrementGood
    (h : WeightedPerronReductionCertificate) : Set Omega :=
  weightedProp3BadDegreeEvent h.prop3 ∩ h.perronGood



def weightedPerronIncrementFail
    (h : WeightedPerronReductionCertificate) : ℝ≥0∞ :=
  h.prop3.fail + h.failPerron




end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPrimeBlocks.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520















def harperPrimeCoordinates
    (y : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Finset (HarperPrimeIndex y) :=
  Finset.univ.filter fun p ↦ P p.1

@[simp] theorem mem_harperPrimeCoordinates
    {y : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (p : HarperPrimeIndex y) :
    p ∈ harperPrimeCoordinates y P ↔ P p.1 := by
  simp [harperPrimeCoordinates]



def harperPrimeInterval (y lo hi : ℕ) :
    Finset (HarperPrimeIndex y) :=
  harperPrimeCoordinates y fun p ↦ lo < p ∧ p ≤ hi

@[simp] theorem mem_harperPrimeInterval
    {y lo hi : ℕ} (p : HarperPrimeIndex y) :
    p ∈ harperPrimeInterval y lo hi ↔ lo < p.1 ∧ p.1 ≤ hi := by
  simp [harperPrimeInterval]



abbrev HarperPrimeIntervalIndex (y lo hi : ℕ) :=
  ↥(harperPrimeInterval y lo hi)





noncomputable def harperLinearPrimeMean (p : ℕ) (t u : ℝ) : ℝ :=
  harperTiltBias p t *
    (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))


noncomputable def harperLinearPrimeCenteredVariance
    (p : ℕ) (t u : ℝ) : ℝ :=
  (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2 *
    (1 - harperTiltBias p t ^ 2)


noncomputable def harperLinearBlockSum
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (u : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∑ p ∈ S, harperLinearPrimeIncrement p.1 u (eta p)


noncomputable def harperLinearBlockMean
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u : ℝ) : ℝ :=
  ∑ p ∈ S, harperLinearPrimeMean p.1 t u


noncomputable def harperLinearBlockVariance
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u : ℝ) : ℝ :=
  ∑ p ∈ S, harperLinearPrimeCenteredVariance p.1 t u



theorem integral_harperTiltedCube_eval
    (y : ℕ) (t : ℝ) (p : HarperPrimeIndex y) (g : Bool → ℝ) :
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


theorem integral_harperLinearBlockSum
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    (∫ eta, harperLinearBlockSum y S u eta
        ∂harperTiltedCubeLaw y t) =
      harperLinearBlockMean y S t u := by
  unfold harperLinearBlockSum harperLinearBlockMean
  rw [integral_finsetSum S fun _ _ ↦ Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_harperTiltedCube_eval,
    integral_harperLinearPrimeIncrement]
  rfl



theorem variance_harperLinearPrimeCoordinate
    (y : ℕ) (t u : ℝ) (p : HarperPrimeIndex y) :
    variance
        (fun eta : HarperPrimeCube y ↦
          harperLinearPrimeIncrement p.1 u (eta p))
        (harperTiltedCubeLaw y t) =
      harperLinearPrimeCenteredVariance p.1 t u := by
  have hmp := measurePreserving_harperTiltedCube_eval y t p
  let f : Bool → ℝ := harperLinearPrimeIncrement p.1 u
  calc
    variance (fun eta : HarperPrimeCube y ↦ f (eta p))
        (harperTiltedCubeLaw y t) =
        variance f
          (Measure.map (fun eta : HarperPrimeCube y ↦ eta p)
            (harperTiltedCubeLaw y t)) := by
      symm
      exact (variance_map
          (X := f)
          (Y := fun eta : HarperPrimeCube y ↦ eta p)
          (measurable_of_finite f).aemeasurable
          hmp.measurable.aemeasurable)
    _ = variance f (harperTiltedCoin p.1 t) := by
      rw [hmp.map_eq]
    _ = harperLinearPrimeCenteredVariance p.1 t u := by
      rw [variance_eq_integral (measurable_of_finite f).aemeasurable]
      dsimp [f]
      rw [integral_harperLinearPrimeIncrement,
        integral_harperLinearPrimeIncrement_sub_mean_sq]
      rfl



theorem pairwise_indepFun_harperLinearPrimeCoordinates
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    Set.Pairwise (↑S : Set (HarperPrimeIndex y)) fun p q ↦
      (fun eta : HarperPrimeCube y ↦
          harperLinearPrimeIncrement p.1 u (eta p)) ⟂ᵢ[
            harperTiltedCubeLaw y t]
        (fun eta : HarperPrimeCube y ↦
          harperLinearPrimeIncrement q.1 u (eta q)) := by
  intro p hp q hq hpq
  have hcoord :=
    (iIndepFun_harperTiltedCube_coordinates y t).indepFun hpq
  have hcomp := hcoord.comp
    (measurable_of_finite (harperLinearPrimeIncrement p.1 u))
    (measurable_of_finite (harperLinearPrimeIncrement q.1 u))
  exact hcomp



theorem variance_harperLinearBlockSum
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    variance (harperLinearBlockSum y S u)
        (harperTiltedCubeLaw y t) =
      harperLinearBlockVariance y S t u := by
  let X : HarperPrimeIndex y → HarperPrimeCube y → ℝ :=
    fun p eta ↦ harperLinearPrimeIncrement p.1 u (eta p)
  have hmem : ∀ p ∈ S, MemLp (X p) 2 (harperTiltedCubeLaw y t) := by
    intro p hp
    exact (memLp_two_iff_integrable_sq
      (measurable_of_finite (X p)).aestronglyMeasurable).2
        Integrable.of_finite
  have hindep : Set.Pairwise (↑S : Set (HarperPrimeIndex y)) fun p q ↦
      X p ⟂ᵢ[harperTiltedCubeLaw y t] X q := by
    simpa only [X] using
      pairwise_indepFun_harperLinearPrimeCoordinates y S t u
  have hvariance := ProbabilityTheory.IndepFun.variance_sum hmem hindep
  rw [harperLinearBlockVariance]
  calc
    variance (harperLinearBlockSum y S u)
        (harperTiltedCubeLaw y t) =
        ∑ p ∈ S,
          variance (X p) (harperTiltedCubeLaw y t) := by
      rw [show harperLinearBlockSum y S u = ∑ p ∈ S, X p by
        funext eta
        simp only [harperLinearBlockSum, X, Finset.sum_apply]]
      exact hvariance
    _ = ∑ p ∈ S, harperLinearPrimeCenteredVariance p.1 t u := by
      apply Finset.sum_congr rfl
      intro p hp
      exact variance_harperLinearPrimeCoordinate y t u p


theorem integral_harperLinearBlockSum_sub_mean_sq
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    (∫ eta,
        (harperLinearBlockSum y S u eta -
          harperLinearBlockMean y S t u) ^ 2
        ∂harperTiltedCubeLaw y t) =
      harperLinearBlockVariance y S t u := by
  have hvariance := variance_harperLinearBlockSum y S t u
  rw [variance_eq_integral
    (measurable_of_finite (harperLinearBlockSum y S u)).aemeasurable,
    integral_harperLinearBlockSum] at hvariance
  exact hvariance




noncomputable def harperLogBlockSum
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (u : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∑ p ∈ S, harperCoordinateLogIncrement p.1 u (eta p)


noncomputable def harperLogMainBlockSum
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (u : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∑ p ∈ S, harperCoordinateLogMain p.1 u (eta p)


noncomputable def harperLogMainBlockMean
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u : ℝ) : ℝ :=
  ∑ p ∈ S,
    (harperLinearPrimeMean p.1 t u - harperPrimeSecondHarmonic p.1 u)


noncomputable def harperBlockCubicRemainder
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) : ℝ :=
  ∑ p ∈ S, (2 / 3 : ℝ) * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3

theorem harperBlockCubicRemainder_nonneg
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) :
    0 ≤ harperBlockCubicRemainder y S := by
  unfold harperBlockCubicRemainder
  exact Finset.sum_nonneg fun p hp ↦ by positivity



theorem abs_harperLogBlockSum_sub_main_le
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (h4 : ∀ p ∈ S, 4 ≤ p.1) (u : ℝ) (eta : HarperPrimeCube y) :
    |harperLogBlockSum y S u eta - harperLogMainBlockSum y S u eta| ≤
      harperBlockCubicRemainder y S := by
  unfold harperLogBlockSum harperLogMainBlockSum
    harperBlockCubicRemainder
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperCoordinateLogIncrement p.1 u (eta p) -
          harperCoordinateLogMain p.1 u (eta p))| ≤
        ∑ p ∈ S,
          |harperCoordinateLogIncrement p.1 u (eta p) -
            harperCoordinateLogMain p.1 u (eta p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S,
        (2 / 3 : ℝ) * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3 := by
      apply Finset.sum_le_sum
      intro p hp
      exact abs_harperCoordinateLogIncrement_sub_main_le (h4 p hp) u (eta p)





end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperTiltedBounds.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos
namespace Problem520













theorem abs_harperTiltBias_le
    {p : ℕ} (hp : 0 < p) (t : ℝ) :
    |harperTiltBias p t| ≤ 2 * (Real.sqrt (p : ℝ))⁻¹ := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrt : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hpR
  have hnormalizer : 1 ≤ 1 + (p : ℝ)⁻¹ := by
    exact le_add_of_nonneg_right (inv_nonneg.mpr hpR.le)
  rw [harperTiltBias, abs_div, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos hsqrt, abs_of_pos (by positivity : (0 : ℝ) < 1 + (p : ℝ)⁻¹)]
  have hcos : |Real.cos (t * Real.log (p : ℝ))| ≤ 1 :=
    Real.abs_cos_le_one _
  rw [← div_eq_mul_inv]
  have hnum : 2 * |Real.cos (t * Real.log (p : ℝ))| ≤ (2 : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hcos (by norm_num : (0 : ℝ) ≤ 2)
  exact div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) hnum hsqrt
    (le_mul_of_one_le_right hsqrt.le hnormalizer)


theorem harperTiltBias_sq_le_four_div
    {p : ℕ} (hp : 0 < p) (t : ℝ) :
    harperTiltBias p t ^ 2 ≤ 4 / (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  have h := sq_le_sq₀ (abs_nonneg (harperTiltBias p t))
    (by positivity : 0 ≤ 2 * (Real.sqrt (p : ℝ))⁻¹)
  have hsq := h.mpr (abs_harperTiltBias_le hp t)
  rw [sq_abs] at hsq
  calc
    harperTiltBias p t ^ 2 ≤
        (2 * (Real.sqrt (p : ℝ))⁻¹) ^ 2 := hsq
    _ = 4 / (p : ℝ) := by
      rw [mul_pow, inv_pow, hsqrtSq]
      ring



theorem three_fourths_le_one_sub_harperTiltBias_sq
    {p : ℕ} (hp : 16 ≤ p) (t : ℝ) :
    (3 / 4 : ℝ) ≤ 1 - harperTiltBias p t ^ 2 := by
  have hp0 : 0 < p := by omega
  have hpR : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hdiv : 4 / (p : ℝ) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))).2
    nlinarith
  have hb := harperTiltBias_sq_le_four_div hp0 t
  linarith

theorem one_sub_harperTiltBias_sq_le_one (p : ℕ) (t : ℝ) :
    1 - harperTiltBias p t ^ 2 ≤ 1 := by
  exact sub_le_self _ (sq_nonneg _)


theorem abs_cubeSign_sub_harperTiltBias_le_two
    {p : ℕ} (hp : 4 ≤ p) (t : ℝ) (b : Bool) :
    |cubeSign b - harperTiltBias p t| ≤ 2 := by
  have hbias : |harperTiltBias p t| ≤ 1 := by
    have hsqrt : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hp
    have h := abs_harperTiltBias_le (by omega : 0 < p) t
    have hinv : 2 * (Real.sqrt (p : ℝ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2
        (by simpa using hsqrt)
    exact h.trans hinv
  calc
    |cubeSign b - harperTiltBias p t| ≤
        |cubeSign b| + |harperTiltBias p t| := abs_sub _ _
    _ ≤ 2 := by
      cases b <;> norm_num [cubeSign] <;> linarith



theorem abs_harperLinearPrimeIncrement_sub_mean_le
    {p : ℕ} (hp : 4 ≤ p) (t u : ℝ) (b : Bool) :
    |harperLinearPrimeIncrement p u b -
        harperTiltBias p t *
          (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))| ≤
      2 * (Real.sqrt (p : ℝ))⁻¹ := by
  have hpoint :
      harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) =
        (cubeSign b - harperTiltBias p t) *
          Real.cos (u * Real.log (p : ℝ)) *
            (Real.sqrt (p : ℝ))⁻¹ := by
    unfold harperLinearPrimeIncrement
    ring
  rw [hpoint, abs_mul, abs_mul]
  have hsign := abs_cubeSign_sub_harperTiltBias_le_two hp t b
  have hcos : |Real.cos (u * Real.log (p : ℝ))| ≤ 1 :=
    Real.abs_cos_le_one _
  have hinv : 0 ≤ |(Real.sqrt (p : ℝ))⁻¹| := abs_nonneg _
  calc
    |cubeSign b - harperTiltBias p t| *
          |Real.cos (u * Real.log (p : ℝ))| *
        |(Real.sqrt (p : ℝ))⁻¹| ≤
      2 * 1 * |(Real.sqrt (p : ℝ))⁻¹| := by gcongr
    _ = 2 * (Real.sqrt (p : ℝ))⁻¹ := by
      rw [abs_of_nonneg (by positivity)]
      ring



theorem abs_harperLinearPrimeIncrement_sub_mean_pow_three_le
    {p : ℕ} (hp : 4 ≤ p) (t u : ℝ) (b : Bool) :
    |harperLinearPrimeIncrement p u b -
        harperTiltBias p t *
          (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))| ^ 3 ≤
      8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  have h := abs_harperLinearPrimeIncrement_sub_mean_le hp t u b
  have hpow := pow_le_pow_left₀ (abs_nonneg _) h 3
  calc
    |harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u * Real.log (p : ℝ)) /
              Real.sqrt (p : ℝ))| ^ 3 ≤
        (2 * (Real.sqrt (p : ℝ))⁻¹) ^ 3 := hpow
    _ = 8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by ring



theorem integral_abs_harperLinearPrimeIncrement_sub_mean_pow_three_le
    {p : ℕ} (hp : 4 ≤ p) (t u : ℝ) :
    (∫ b,
        |harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u * Real.log (p : ℝ)) /
              Real.sqrt (p : ℝ))| ^ 3
        ∂harperTiltedCoin p t) ≤
      8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  rw [integral_harperTiltedCoin]
  let R : ℝ := 8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3
  have hwf := harperTiltedCoinWeight_nonneg p t false
  have hwt := harperTiltedCoinWeight_nonneg p t true
  have hf :=
    abs_harperLinearPrimeIncrement_sub_mean_pow_three_le hp t u false
  have ht :=
    abs_harperLinearPrimeIncrement_sub_mean_pow_three_le hp t u true
  have hsum := harperTiltedCoinWeight_false_add_true p t
  change harperTiltedCoinWeight p t false * _ +
      harperTiltedCoinWeight p t true * _ ≤ R
  calc
    harperTiltedCoinWeight p t false *
          |harperLinearPrimeIncrement p u false -
            harperTiltBias p t *
              (Real.cos (u * Real.log (p : ℝ)) /
                Real.sqrt (p : ℝ))| ^ 3 +
        harperTiltedCoinWeight p t true *
          |harperLinearPrimeIncrement p u true -
            harperTiltBias p t *
              (Real.cos (u * Real.log (p : ℝ)) /
                Real.sqrt (p : ℝ))| ^ 3 ≤
        harperTiltedCoinWeight p t false * R +
          harperTiltedCoinWeight p t true * R :=
      (add_le_add) (mul_le_mul_of_nonneg_left hf hwf)
        (mul_le_mul_of_nonneg_left ht hwt)
    _ = R := by rw [← add_mul, hsum, one_mul]



theorem harperPrimeCoefficient_sq
    {p : ℕ} (hp : 0 < p) (u : ℝ) :
    (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2 =
      Real.cos (u * Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [div_pow, Real.sq_sqrt hpR.le]



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperSpecialization.lean.
section

open Finset MeasureTheory Set

namespace Erdos
namespace Problem520

































noncomputable def harperInitialNormalizedEnergy
    (y : ℕ) (omega : Omega) : ℝ :=
  (2 * Real.pi) * smoothEnergy omega y / Real.log (y : ℝ)

theorem caichNormalizedEnergy_initial_eq_harper
    (ell K y : ℕ) (hy : 1 < y) (omega : Omega) :
    caichNormalizedEnergy ell K y y omega =
      harperInitialNormalizedEnergy y omega := by
  exact caichNormalizedEnergy_initial_eq ell K y hy omega








def HarperRademacherInitialMomentBound (C : ℝ) (Y : ℕ) : Prop :=
  ∀ y : ℕ, Y ≤ y → 2 ≤ y →
    (∫ omega,
        harperInitialNormalizedEnergy y omega ^ ((2 : ℝ) / 3) ∂μ) ≤
      C / (1 + logLogNat y) ^ ((1 : ℝ) / 3)




def HarperRademacherInitialMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Y : ℕ, 2 ≤ Y ∧
    HarperRademacherInitialMomentBound C Y









end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichWoverX.lean.
section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

namespace Erdos
namespace Problem520






















noncomputable def caichWShortSupport (x p : ℕ) (t : ℝ) : Finset ℕ :=
  Nat.smoothNumbersUpTo (x / p) p \
    Nat.smoothNumbersUpTo (Nat.floor ((x : ℝ) / t)) p



theorem caichW_floor_div_le_nat_div
    (x p : ℕ) {t : ℝ} (hp : 0 < p) (hpt : (p : ℝ) ≤ t) :
    Nat.floor ((x : ℝ) / t) ≤ x / p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hdiv : (x : ℝ) / t ≤ (x : ℝ) / (p : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hpR hpt
  have hfloor := Nat.floor_mono hdiv
  simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using hfloor

theorem caichW_lowerSmooth_subset_upper
    (x p : ℕ) {t : ℝ} (hp : 0 < p) (hpt : (p : ℝ) ≤ t) :
    Nat.smoothNumbersUpTo (Nat.floor ((x : ℝ) / t)) p ⊆
      Nat.smoothNumbersUpTo (x / p) p := by
  intro n hn
  rw [Nat.mem_smoothNumbersUpTo] at hn ⊢
  exact ⟨hn.1.trans (caichW_floor_div_le_nat_div x p hp hpt), hn.2⟩


noncomputable def caichWShortDifference
    (x p : ℕ) (t : ℝ) (omega : Omega) : ℝ :=
  Ψ' omega (x / p) p -
    caichStrictSmoothReal omega ((x : ℝ) / t) p



theorem caichWShortDifference_eq_sum
    (x p : ℕ) {t : ℝ} (hp : 0 < p) (hpt : (p : ℝ) ≤ t)
    (omega : Omega) :
    caichWShortDifference x p t omega =
      ∑ n ∈ caichWShortSupport x p t, f omega n := by
  unfold caichWShortDifference caichStrictSmoothReal ΨReal Ψ'
    caichWShortSupport Ψ
  rw [Finset.sum_sdiff_eq_sub
    (caichW_lowerSmooth_subset_upper x p hp hpt)]
  rw [Nat.sub_add_cancel hp]


theorem caichWShortSupport_subset_Ioc (x p : ℕ) (t : ℝ) :
    caichWShortSupport x p t ⊆ Finset.Ioc 0 (x / p) := by
  intro n hn
  have hupper : n ∈ Nat.smoothNumbersUpTo (x / p) p :=
    Finset.sdiff_subset hn
  rw [Nat.mem_smoothNumbersUpTo] at hupper
  exact Finset.mem_Ioc.mpr
    ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hupper.2), hupper.1⟩



set_option maxHeartbeats 800000 in
theorem measurable_caichWShortDifference (x : ℕ) {p : ℕ} (hp : 0 < p) :
    Measurable fun u : ℝ × Omega ↦
      caichWShortDifference x p u.1 u.2 := by
  have hfirst : Measurable fun u : ℝ × Omega ↦ Ψ' u.2 (x / p) p := by
    have hΨ : Measurable fun omega : Omega ↦ Ψ' omega (x / p) p := by
      simpa only [Ψ'_eq_Ψ_pred _ (x / p) hp] using
        (((stronglyMeasurable_Ψ_filtration (x / p) (p - 1)).mono
          (εFiltration.le (p - 1))).measurable)
    exact hΨ.comp measurable_snd
  have hsecond : Measurable fun u : ℝ × Omega ↦
      caichStrictSmoothReal u.2 ((x : ℝ) / u.1) p := by
    change Measurable fun u : ℝ × Omega ↦
      ΨReal u.2 ((x : ℝ) / u.1) (p - 1)
    have harg : Measurable (fun u : ℝ × Omega => ((x : ℝ) / u.1, u.2)) :=
      (measurable_const.div measurable_fst).prodMk measurable_snd
    have hresult := (measurable_ΨReal_joint (p - 1)).comp harg
    exact hresult
  exact hfirst.sub hsecond

theorem measurable_caichWShortKernel (x : ℕ) {p : ℕ} (hp : 0 < p) :
    Measurable fun u : ℝ × Omega ↦
      |caichWShortDifference x p u.1 u.2| ^ 2 :=
  (measurable_caichWShortDifference x hp).abs.pow_const 2



noncomputable def caichWShortUniformBound (x p : ℕ) : ℝ :=
  (squarefreeSmoothSets (x / p) (p - 1)).card +
    ((p - 1 + 1).primesBelow.powerset.card : ℝ)

theorem abs_caichWShortDifference_le
    (x : ℕ) {p : ℕ} (hp : 0 < p) (t : ℝ) (omega : Omega) :
    |caichWShortDifference x p t omega| ≤
      caichWShortUniformBound x p := by
  have hfirst : |Ψ' omega (x / p) p| ≤
      (squarefreeSmoothSets (x / p) (p - 1)).card := by
    rw [Ψ'_eq_Ψ_pred omega (x / p) hp]
    simpa only [Real.norm_eq_abs] using
      norm_Ψ_le_card omega (x / p) (p - 1)
  have hsecond := abs_caichStrictSmoothReal_le omega ((x : ℝ) / t) p
  unfold caichWShortDifference caichWShortUniformBound
  exact (abs_sub _ _).trans (add_le_add hfirst hsecond)

theorem integrable_caichWShortKernel_pow
    (x : ℕ) {p q : ℕ} (hp : 0 < p) (t : ℝ) :
    Integrable (fun omega ↦
      |caichWShortDifference x p t omega| ^ (2 * q)) μ := by
  have hmeas : Measurable fun omega : Omega ↦
      |caichWShortDifference x p t omega| ^ (2 * q) :=
    (measurable_caichWShortDifference x hp).comp
      (measurable_const.prodMk measurable_id) |>.abs.pow_const (2 * q)
  apply Integrable.of_bound hmeas.aestronglyMeasurable
    (caichWShortUniformBound x p ^ (2 * q))
  exact ae_of_all μ fun omega ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_caichWShortDifference_le x hp t omega) _

theorem memLp_abs_caichWShortDifference_pow
    (x : ℕ) {p : ℕ} (hp : 0 < p) (t : ℝ) (k : ℕ)
    (q : ℝ≥0∞) :
    MemLp (fun omega ↦ |caichWShortDifference x p t omega| ^ k) q μ := by
  have hmeas : Measurable fun omega : Omega ↦
      |caichWShortDifference x p t omega| ^ k :=
    (measurable_caichWShortDifference x hp).comp
      (measurable_const.prodMk measurable_id) |>.abs.pow_const k
  apply MemLp.of_bound hmeas.aestronglyMeasurable
    (caichWShortUniformBound x p ^ k)
  exact ae_of_all μ fun omega ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_caichWShortDifference_le x hp t omega) _




theorem integral_sq_sum_f_finset (s : Finset ℕ) :
    ∫ omega, (∑ n ∈ s, f omega n) ^ 2 ∂μ =
      ∑ n ∈ s, if Squarefree n then 1 else 0 := by
  rw [show (fun omega : Omega ↦ (∑ n ∈ s, f omega n) ^ 2) =
      fun omega ↦ ∑ m ∈ s, ∑ n ∈ s, f omega m * f omega n by
    funext omega
    rw [pow_two, Finset.sum_mul_sum],
    integral_finsetSum s (fun m _ ↦
      integrable_finsetSum s fun n _ ↦ integrable_f_mul_f m n)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_finsetSum s
    (fun n _ ↦ integrable_f_mul_f m n)]
  by_cases hsq : Squarefree m
  · rw [if_pos hsq]
    have hdiag :
        (∫ omega, f omega m * f omega m ∂μ) = 1 := by
      rw [integral_f_mul_f]
      simp [hsq]
    rw [← hdiag]
    apply Finset.sum_eq_single m
    · intro n hn hne
      rw [integral_f_mul_f, if_neg]
      exact fun h ↦ hne h.2.2.symm
    · exact fun h ↦ (h hm).elim
  · rw [if_neg hsq]
    apply Finset.sum_eq_zero
    intro n hn
    rw [integral_f_mul_f]
    simp [hsq]

theorem integral_sq_sum_f_finset_le_card (s : Finset ℕ) :
    ∫ omega, (∑ n ∈ s, f omega n) ^ 2 ∂μ ≤ s.card := by
  rw [integral_sq_sum_f_finset]
  calc
    (∑ n ∈ s, if Squarefree n then 1 else 0) ≤
        ∑ _n ∈ s, (1 : ℝ) := by
      gcongr with n hn
      split_ifs <;> norm_num
    _ = s.card := by simp


noncomputable def caichWShortDivisorEnergy
    (r x p : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ caichWShortSupport x p t,
    (orderedDivisorCount (4 * r - 3) n : ℝ)



theorem caichWShort_highMoment_root_le
    (r x : ℕ) {p : ℕ} (hr : 1 ≤ r) (hp : 0 < p)
    {t : ℝ} (hpt : (p : ℝ) ≤ t) :
    (∫ omega, |caichWShortDifference x p t omega| ^
        (2 * (2 * r - 1)) ∂μ) ^ (1 / ((2 * r - 1 : ℕ) : ℝ)) ≤
      caichWShortDivisorEnergy r x p t := by
  let q : ℕ := 2 * r - 1
  have hq : 1 ≤ q := by omega
  have hsub := caichWShortSupport_subset_Ioc x p t
  have hhyper := caichFiniteRMFSum_hypercontractive q hq (x / p)
    (caichWShortSupport x p t) (fun _ ↦ 1) hsub
  simp only [caichFiniteRMFSum_one, one_pow, mul_one] at hhyper
  simp_rw [caichWShortDifference_eq_sum x p hp hpt]
  simpa only [q, caichWShortDivisorEnergy,
    show 2 * (2 * r - 1) - 1 = 4 * r - 3 by omega] using hhyper


theorem caichWShort_highMoment_le
    (r x : ℕ) {p : ℕ} (hr : 1 ≤ r) (hp : 0 < p)
    {t : ℝ} (hpt : (p : ℝ) ≤ t) :
    (∫ omega, |caichWShortDifference x p t omega| ^
        (2 * (2 * r - 1)) ∂μ) ≤
      caichWShortDivisorEnergy r x p t ^ (2 * r - 1) := by
  let I : ℝ := ∫ omega, |caichWShortDifference x p t omega| ^
    (2 * (2 * r - 1)) ∂μ
  let E : ℝ := caichWShortDivisorEnergy r x p t
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have hroot : I ^ (1 / ((2 * r - 1 : ℕ) : ℝ)) ≤ E := by
    simpa only [I, E] using caichWShort_highMoment_root_le r x hr hp hpt
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hI _) hroot (2 * r - 1)
  have hq0 : 2 * r - 1 ≠ 0 := by omega
  simpa only [I, E, one_div, Real.rpow_inv_natCast_pow hI hq0] using hpow



noncomputable def caichWShortMomentRootBudget
    (r x p : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (caichWShortSupport x p t).card *
      Real.sqrt (caichWShortDivisorEnergy r x p t ^ (2 * r - 1))) ^
    (1 / (r : ℝ))




theorem caichWShort_moment_root_le
    (r x : ℕ) {p : ℕ} (hr : 1 ≤ r) (hp : 0 < p)
    {t : ℝ} (hpt : (p : ℝ) ≤ t) :
    (∫ omega, |caichWShortDifference x p t omega| ^ (2 * r) ∂μ) ^
        (1 / (r : ℝ)) ≤ caichWShortMomentRootBudget r x p t := by
  let D : Omega → ℝ := fun omega ↦
    |caichWShortDifference x p t omega|
  let I₂ : ℝ := ∫ omega, D omega ^ 2 ∂μ
  let Ihi : ℝ := ∫ omega, D omega ^ (2 * (2 * r - 1)) ∂μ
  let C : ℝ := ((caichWShortSupport x p t).card : ℝ)
  let E : ℝ := caichWShortDivisorEnergy r x p t
  have hholder :
      (∫ omega, D omega ^ (2 * r) ∂μ) ≤
        Real.sqrt I₂ * Real.sqrt Ihi := by
    have hmem₁ : MemLp D (ENNReal.ofReal 2) μ := by
      simpa only [D, pow_one, ENNReal.ofReal_ofNat] using
        (memLp_abs_caichWShortDifference_pow x hp t 1 2)
    have hmemhi : MemLp (fun omega ↦ D omega ^ (2 * r - 1))
        (ENNReal.ofReal 2) μ := by
      simpa only [D, ENNReal.ofReal_ofNat] using
        (memLp_abs_caichWShortDifference_pow x hp t (2 * r - 1) 2)
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
      (f := D) (g := fun omega ↦ D omega ^ (2 * r - 1))
      (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := μ)
      (Real.holderConjugate_iff.mpr (by norm_num))
      (Eventually.of_forall fun omega ↦ abs_nonneg _)
      (Eventually.of_forall fun omega ↦ pow_nonneg (abs_nonneg _) _)
      hmem₁ hmemhi
    have hleft : (fun omega ↦ D omega ^ (2 * r)) =
        fun omega ↦ D omega * D omega ^ (2 * r - 1) := by
      funext omega
      rw [← pow_succ']
      congr 1
      omega
    rw [hleft]
    simpa only [D, I₂, Ihi, Real.rpow_two, ← Real.sqrt_eq_rpow,
      one_mul, pow_one, ← pow_mul, Nat.mul_comm] using hcs
  have hsecond : I₂ ≤ C := by
    have h := integral_sq_sum_f_finset_le_card
      (caichWShortSupport x p t)
    simp_rw [← caichWShortDifference_eq_sum x p hp hpt] at h
    simpa only [D, I₂, C, sq_abs] using h
  have hhigh : Ihi ≤ E ^ (2 * r - 1) := by
    simpa only [D, Ihi, E] using caichWShort_highMoment_le r x hr hp hpt
  have hraw :
      (∫ omega, D omega ^ (2 * r) ∂μ) ≤
        Real.sqrt C * Real.sqrt (E ^ (2 * r - 1)) :=
    hholder.trans (mul_le_mul (Real.sqrt_le_sqrt hsecond)
      (Real.sqrt_le_sqrt hhigh) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hleft_nonneg : 0 ≤ ∫ omega, D omega ^ (2 * r) ∂μ :=
    integral_nonneg fun omega ↦ pow_nonneg (abs_nonneg _) _
  have hexp : 0 ≤ 1 / (r : ℝ) := by positivity
  unfold caichWShortMomentRootBudget
  exact Real.rpow_le_rpow hleft_nonneg hraw hexp





noncomputable def caichWShortKernel
    (x p : ℕ) (t : ℝ) (omega : Omega) : ℝ :=
  |caichWShortDifference x p t omega| ^ 2

noncomputable def caichWPrimeContribution
    (X : ℝ) (x p : ℕ) (omega : Omega) : ℝ :=
  caichShortPrimeAverage X p (fun t ↦ caichWShortKernel x p t omega)

theorem caichInitialSmoothingError_eq_sum_primeContributions
    (X : ℝ) (omega : Omega) (x a b : ℕ) :
    caichInitialSmoothingError X omega x a b =
      ∑ p ∈ freshPrimes a b, caichWPrimeContribution X x p omega := by
  rfl

theorem caichWShortKernel_nonneg
    (x p : ℕ) (t : ℝ) (omega : Omega) :
    0 ≤ caichWShortKernel x p t omega := by
  exact sq_nonneg _

theorem caichWPrimeContribution_nonneg
    {X : ℝ} (hX : 0 < X) (x : ℕ) {p : ℕ} (hp : 0 < p)
    (omega : Omega) :
    0 ≤ caichWPrimeContribution X x p omega := by
  exact caichShortPrimeAverage_nonneg hX hp _
    (fun t ↦ caichWShortKernel_nonneg x p t omega)

noncomputable def caichWPrimeUniformBound
    (X : ℝ) (x p : ℕ) : ℝ :=
  |X / (p : ℝ)| *
    (caichWShortUniformBound x p ^ 2 *
      |(p : ℝ) * (1 + 1 / X) - (p : ℝ)|)

theorem norm_caichWPrimeContribution_le
    (X : ℝ) (x : ℕ) {p : ℕ} (hp : 0 < p) (omega : Omega) :
    ‖caichWPrimeContribution X x p omega‖ ≤
      caichWPrimeUniformBound X x p := by
  unfold caichWPrimeContribution caichShortPrimeAverage
    caichWPrimeUniformBound caichWShortKernel
  rw [norm_mul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_caichWShortDifference_le x hp t omega) 2

set_option maxHeartbeats 800000 in
theorem measurable_caichWPrimeContribution
    {X : ℝ} (hX : 0 < X) (x : ℕ) {p : ℕ} (hp : 0 < p) :
    Measurable fun omega ↦ caichWPrimeContribution X x p omega := by
  let q : ℝ := (p : ℝ) * (1 + 1 / X)
  have hpq : (p : ℝ) ≤ q := by
    have hinv : 0 ≤ 1 / X := by positivity
    dsimp only [q]
    have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
    nlinarith
  have hkernel : Measurable fun u : ℝ × Omega ↦
      caichWShortKernel x p u.1 u.2 := by
    simpa only [caichWShortKernel] using measurable_caichWShortKernel x hp
  have hswap : StronglyMeasurable fun u : Omega × ℝ ↦
      caichWShortKernel x p u.2 u.1 :=
    (hkernel.comp measurable_swap).stronglyMeasurable
  have hint : StronglyMeasurable fun omega ↦
      ∫ t in Set.Ioc (p : ℝ) q, caichWShortKernel x p t omega :=
    hswap.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (p : ℝ) q))
  unfold caichWPrimeContribution caichShortPrimeAverage
  have heq : (fun omega ↦
      (X / (p : ℝ)) * ∫ t in (p : ℝ)..q,
        caichWShortKernel x p t omega) =
      fun omega ↦ (X / (p : ℝ)) *
        ∫ t in Set.Ioc (p : ℝ) q,
          caichWShortKernel x p t omega := by
    funext omega
    rw [intervalIntegral.integral_of_le hpq]
  rw [heq]
  exact measurable_const.mul hint.measurable

theorem memLp_caichWPrimeContribution
    {X : ℝ} (hX : 0 < X) (x : ℕ) {p : ℕ} (hp : 0 < p)
    (q : ℝ≥0∞) :
    MemLp (caichWPrimeContribution X x p) q μ := by
  apply MemLp.of_bound
    (measurable_caichWPrimeContribution hX x hp).aestronglyMeasurable
    (caichWPrimeUniformBound X x p)
  exact ae_of_all μ (norm_caichWPrimeContribution_le X x hp)


theorem measurable_caichWShortMomentRootBudget
    {r : ℕ} (hr : 0 < r) (x p : ℕ) :
    Measurable fun t ↦ caichWShortMomentRootBudget r x p t := by
  let B : ℕ → ℝ := fun z ↦
    (Real.sqrt
        ((Nat.smoothNumbersUpTo (x / p) p \
          Nat.smoothNumbersUpTo z p).card : ℝ) *
      Real.sqrt
        ((∑ n ∈ (Nat.smoothNumbersUpTo (x / p) p \
            Nat.smoothNumbersUpTo z p),
              (orderedDivisorCount (4 * r - 3) n : ℝ)) ^
          (2 * r - 1))) ^ (1 / (r : ℝ))
  have hB : Measurable B := measurable_of_countable B
  have hfloor : Measurable fun t : ℝ ↦ Nat.floor ((x : ℝ) / t) :=
    Nat.measurable_floor.comp (measurable_const.div measurable_id)
  exact hB.comp hfloor



noncomputable def caichWShortMomentUniformBudget
    (r x p : ℕ) : ℝ :=
  (Real.sqrt (Nat.smoothNumbersUpTo (x / p) p).card *
      Real.sqrt
        ((∑ n ∈ Nat.smoothNumbersUpTo (x / p) p,
          (orderedDivisorCount (4 * r - 3) n : ℝ)) ^ (2 * r - 1))) ^
    (1 / (r : ℝ))

theorem caichWShortMomentRootBudget_nonneg
    (r x p : ℕ) (t : ℝ) :
    0 ≤ caichWShortMomentRootBudget r x p t := by
  unfold caichWShortMomentRootBudget
  positivity

theorem caichWShortMomentRootBudget_le_uniform
    {r : ℕ} (hr : 0 < r) (x p : ℕ) (t : ℝ) :
    caichWShortMomentRootBudget r x p t ≤
      caichWShortMomentUniformBudget r x p := by
  let s : Finset ℕ := caichWShortSupport x p t
  let S : Finset ℕ := Nat.smoothNumbersUpTo (x / p) p
  let e : ℝ := ∑ n ∈ s,
    (orderedDivisorCount (4 * r - 3) n : ℝ)
  let E : ℝ := ∑ n ∈ S,
    (orderedDivisorCount (4 * r - 3) n : ℝ)
  have hsS : s ⊆ S := by
    exact Finset.sdiff_subset
  have hcard : ((s.card : ℕ) : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card hsS
  have henergy : e ≤ E := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsS
      (fun n hn hns ↦ by positivity)
  have he : 0 ≤ e := Finset.sum_nonneg fun n hn ↦ by positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun n hn ↦ by positivity
  have hpow : e ^ (2 * r - 1) ≤ E ^ (2 * r - 1) :=
    pow_le_pow_left₀ he henergy _
  have hbase :
      Real.sqrt (s.card : ℝ) * Real.sqrt (e ^ (2 * r - 1)) ≤
        Real.sqrt (S.card : ℝ) * Real.sqrt (E ^ (2 * r - 1)) :=
    mul_le_mul (Real.sqrt_le_sqrt hcard) (Real.sqrt_le_sqrt hpow)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbase_nonneg :
      0 ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (e ^ (2 * r - 1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hexp : 0 ≤ 1 / (r : ℝ) := by positivity
  simpa only [caichWShortMomentRootBudget,
    caichWShortMomentUniformBudget, s, S, e, E,
    caichWShortDivisorEnergy] using
      Real.rpow_le_rpow hbase_nonneg hbase hexp

theorem intervalIntegrable_caichWShortMomentRootBudget
    {r : ℕ} (hr : 0 < r) (x p : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ caichWShortMomentRootBudget r x p t)
      volume a b := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound (by rw [Real.volume_uIoc]; finiteness)
    (measurable_caichWShortMomentRootBudget hr x p).aestronglyMeasurable
    (caichWShortMomentUniformBudget r x p)
  exact ae_of_all _ fun t ↦ by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (caichWShortMomentRootBudget_nonneg r x p t)]
    exact caichWShortMomentRootBudget_le_uniform hr x p t



noncomputable def caichWPrimeMomentRootBudget
    (r : ℕ) (X : ℝ) (x p : ℕ) : ℝ :=
  (X / (p : ℝ)) *
    ∫ t in (p : ℝ)..(p : ℝ) * (1 + 1 / X),
      caichWShortMomentRootBudget r x p t

set_option maxHeartbeats 1200000 in


theorem caichWPrimeContribution_moment_root_le
    (r x : ℕ) {X : ℝ} {p : ℕ}
    (hr : 1 ≤ r) (hX : 0 < X) (hp : p.Prime) :
    (∫ omega, caichWPrimeContribution X x p omega ^ r ∂μ) ^
        (1 / (r : ℝ)) ≤ caichWPrimeMomentRootBudget r X x p := by
  let q : ℝ := (p : ℝ) * (1 + 1 / X)
  let ν : Measure ℝ := volume.restrict (Set.Ioc (p : ℝ) q)
  let G : ℝ → Omega → ℝ := fun t omega ↦
    caichWShortKernel x p t omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpq : (p : ℝ) ≤ q := by
    have hinv : 0 ≤ 1 / X := by positivity
    dsimp only [q]
    nlinarith
  have hc : 0 ≤ X / (p : ℝ) := div_nonneg hX.le hpR.le
  have hG : Measurable fun u : ℝ × Omega ↦ G u.1 u.2 := by
    simpa only [G, caichWShortKernel] using
      measurable_caichWShortKernel x hp.pos
  have hG_nonneg : ∀ t omega, 0 ≤ G t omega :=
    fun t omega ↦ caichWShortKernel_nonneg x p t omega
  have hG_bound : ∀ t omega, ‖G t omega‖ ≤
      caichWShortUniformBound x p ^ 2 := by
    intro t omega
    change ‖|caichWShortDifference x p t omega| ^ 2‖ ≤ _
    simpa only [norm_pow, Real.norm_eq_abs, abs_abs] using
      (pow_le_pow_left₀ (abs_nonneg _)
        (abs_caichWShortDifference_le x hp.pos t omega) 2)
  have hinner : ∀ omega, Integrable (fun t ↦ G t omega) ν := by
    intro omega
    apply Integrable.of_bound
      ((hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (caichWShortUniformBound x p ^ 2)
    exact ae_of_all ν fun t ↦ hG_bound t omega
  have hAmeas : StronglyMeasurable fun omega ↦ ∫ t, G t omega ∂ν := by
    have hswap : StronglyMeasurable fun u : Omega × ℝ ↦ G u.2 u.1 :=
      (hG.comp measurable_swap).stronglyMeasurable
    exact hswap.integral_prod_right' (ν := ν)
  have hAbound : ∀ omega, ‖∫ t, G t omega ∂ν‖ ≤
      (caichWShortUniformBound x p ^ 2) * ν.real univ := by
    intro omega
    exact norm_integral_le_of_norm_le_const
      (ae_of_all ν fun t ↦ hG_bound t omega)
  have hmoment : Integrable
      (fun omega ↦ (∫ t, G t omega ∂ν) ^ r) μ := by
    apply Integrable.of_bound
      ((hAmeas.measurable.pow_const r).aestronglyMeasurable)
      (((caichWShortUniformBound x p ^ 2) * ν.real univ) ^ r)
    exact ae_of_all μ fun omega ↦ by
      change ‖(∫ t, G t omega ∂ν) ^ r‖ ≤ _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAbound omega) r
  have hsection : ∀ t, Integrable (fun omega ↦ G t omega ^ r) μ := by
    intro t
    simpa only [G, caichWShortKernel, ← pow_mul, Nat.mul_comm] using
      (integrable_caichWShortKernel_pow (q := r) x hp.pos t)
  have hroot_meas : StronglyMeasurable fun t ↦
      (∫ omega, G t omega ^ r ∂μ) ^ (1 / (r : ℝ)) := by
    have hpow : StronglyMeasurable fun u : ℝ × Omega ↦
        G u.1 u.2 ^ r := (hG.pow_const r).stronglyMeasurable
    have hint : StronglyMeasurable fun t ↦
        ∫ omega, G t omega ^ r ∂μ :=
      hpow.integral_prod_right' (ν := μ)
    exact (Real.continuous_rpow_const (by positivity :
      0 ≤ 1 / (r : ℝ))).measurable.comp hint.measurable |>.stronglyMeasurable
  have hsectionIntegralBound : ∀ t,
      (∫ omega, G t omega ^ r ∂μ) ^ (1 / (r : ℝ)) ≤
        (caichWShortUniformBound x p ^ (2 * r)) ^ (1 / (r : ℝ)) := by
    intro t
    have hnonneg : 0 ≤ ∫ omega, G t omega ^ r ∂μ :=
      integral_nonneg fun omega ↦ pow_nonneg (hG_nonneg t omega) r
    have hraw : ∫ omega, G t omega ^ r ∂μ ≤
        caichWShortUniformBound x p ^ (2 * r) := by
      have hnorm := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun omega ↦ G t omega ^ r)
        (C := caichWShortUniformBound x p ^ (2 * r))
        (ae_of_all μ fun omega ↦ by
          change ‖G t omega ^ r‖ ≤ _
          rw [norm_pow]
          have hk := hG_bound t omega
          have hpower : caichWShortUniformBound x p ^ (2 * r) =
              (caichWShortUniformBound x p ^ 2) ^ r := by
            rw [← pow_mul]
          rw [hpower]
          exact pow_le_pow_left₀ (norm_nonneg _) hk r)
      simpa only [probReal_univ, mul_one,
        Real.norm_of_nonneg hnonneg] using hnorm
    exact Real.rpow_le_rpow hnonneg hraw (by positivity)
  have hroot : Integrable (fun t ↦
      (∫ omega, G t omega ^ r ∂μ) ^ (1 / (r : ℝ))) ν := by
    apply Integrable.of_bound hroot_meas.aestronglyMeasurable
      ((caichWShortUniformBound x p ^ (2 * r)) ^ (1 / (r : ℝ)))
    exact ae_of_all ν fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
        (integral_nonneg fun omega ↦ pow_nonneg (hG_nonneg t omega) r) _)]
      exact hsectionIntegralBound t
  have hmink := IntegralMinkowski.integral_Lp_const_mul_integral_le
    (ν := ν) (μ := μ) hG hG_nonneg hr hc hinner hmoment hsection hroot
  have hbudgetOn : Integrable (fun t ↦
      caichWShortMomentRootBudget r x p t) ν := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mp
      (intervalIntegrable_caichWShortMomentRootBudget
        (lt_of_lt_of_le Nat.zero_lt_one hr) x p (p : ℝ) q)
  have hroot_le_budget :
      (∫ t, (∫ omega, G t omega ^ r ∂μ) ^
          (1 / (r : ℝ)) ∂ν) ≤
        ∫ t, caichWShortMomentRootBudget r x p t ∂ν := by
    apply integral_mono_ae hroot hbudgetOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [G, caichWShortKernel, ← pow_mul, Nat.mul_comm] using
      caichWShort_moment_root_le r x hr hp.pos ht.1.le
  have hscaled := hmink.trans
    (mul_le_mul_of_nonneg_left hroot_le_budget hc)
  unfold caichWPrimeContribution caichShortPrimeAverage
    caichWPrimeMomentRootBudget
  simpa only [G, q, ν, intervalIntegral.integral_of_le hpq] using hscaled



noncomputable def caichWTotalMomentRootBudget
    (r : ℕ) (X : ℝ) (x a b : ℕ) : ℝ :=
  ∑ p ∈ freshPrimes a b, caichWPrimeMomentRootBudget r X x p

theorem measurable_caichInitialSmoothingError
    {X : ℝ} (hX : 0 < X) (x a b : ℕ) :
    Measurable fun omega ↦ caichInitialSmoothingError X omega x a b := by
  rw [show (fun omega ↦ caichInitialSmoothingError X omega x a b) =
      fun omega ↦ ∑ p ∈ freshPrimes a b,
        caichWPrimeContribution X x p omega by
    funext omega
    exact caichInitialSmoothingError_eq_sum_primeContributions X omega x a b]
  exact Finset.measurable_fun_sum _ fun p hp ↦
    measurable_caichWPrimeContribution hX x (mem_freshPrimes.mp hp).1.pos



set_option maxHeartbeats 800000 in


theorem caichInitialSmoothingError_moment_root_le
    (r x a b : ℕ) {X : ℝ} (hr : 1 ≤ r) (hX : 0 < X) :
    (∫ omega, caichInitialSmoothingError X omega x a b ^ r ∂μ) ^
        (1 / (r : ℝ)) ≤ caichWTotalMomentRootBudget r X x a b := by
  let P : Finset ℕ := freshPrimes a b
  let F : ℕ → Omega → ℝ := fun p ↦ caichWPrimeContribution X x p
  have hr0 : r ≠ 0 := by omega
  have hsum := lpNorm_sum_le
    (p := (r : ℝ≥0∞)) (μ := μ) (s := P) (f := F)
    (fun p hp ↦ memLp_caichWPrimeContribution hX x
      (mem_freshPrimes.mp hp).1.pos (r : ℝ≥0∞))
    (by exact_mod_cast hr)
  have hsum_eq : (∑ p ∈ P, F p) =
      fun omega ↦ caichInitialSmoothingError X omega x a b := by
    funext omega
    simpa only [Finset.sum_apply] using
      (caichInitialSmoothingError_eq_sum_primeContributions
        X omega x a b).symm
  have hleft : lpNorm (fun omega ↦
      caichInitialSmoothingError X omega x a b) (r : ℝ≥0∞) μ =
      (∫ omega, caichInitialSmoothingError X omega x a b ^ r ∂μ) ^
        (1 / (r : ℝ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hr0)
      (by simp) (measurable_caichInitialSmoothingError hX x a b).aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (caichInitialSmoothingError_nonneg hX _ _ _ _), inv_eq_one_div]
  have hprime (p : ℕ) (hp : p ∈ P) :
      lpNorm (F p) (r : ℝ≥0∞) μ ≤
        caichWPrimeMomentRootBudget r X x p := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hr0)
      (by simp) (measurable_caichWPrimeContribution hX x
        (mem_freshPrimes.mp hp).1.pos).aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (caichWPrimeContribution_nonneg hX x
        (mem_freshPrimes.mp hp).1.pos _), inv_eq_one_div]
    exact caichWPrimeContribution_moment_root_le r x hr hX
      (mem_freshPrimes.mp hp).1
  rw [hsum_eq, hleft] at hsum
  exact hsum.trans (by
    unfold caichWTotalMomentRootBudget P
    exact Finset.sum_le_sum fun p hp ↦ hprime p hp)






def caichWSmoothingExponent (r : ℕ) : ℕ :=
  8 * r ^ 2 - 8 * r + 4

noncomputable def caichWSmoothingParameter (r x : ℕ) : ℝ :=
  Real.log (x : ℝ) ^ caichWSmoothingExponent r





noncomputable def caichWSmoothingParameterNat (r x : ℕ) : ℕ :=
  max 1 (Nat.floor (caichWSmoothingParameter r x))

noncomputable def caichWSmoothingParameterNatCast (r x : ℕ) : ℝ :=
  (caichWSmoothingParameterNat r x : ℝ)






noncomputable def caichAlignedConcreteWoverX
    (r m : ℕ) (a : ℕ → ℕ → ℕ)
    (ell i : ℕ) (omega : Omega) : ℝ :=
  caichConcreteWoverX
    (fun _ell i ↦ caichWSmoothingParameter r
      (alignedRootExpTestPoint m i))
    (fun _ell i ↦ alignedRootExpTestPoint m i)
    a
    (fun _ell i ↦ alignedRootExpTestPoint m i)
    ell i omega






def CaichWDivisorPrimeBudgetBound
    (r K m : ℕ) (a : ℕ → ℕ → ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ ell i, i ∈ alignedRootExpTests K m ell →
    caichWTotalMomentRootBudget r
        (caichWSmoothingParameter r (alignedRootExpTestPoint m i))
        (alignedRootExpTestPoint m i) (a ell i)
        (alignedRootExpTestPoint m i) ≤
      C * (alignedRootExpTestPoint m i : ℝ) /
        Real.log (alignedRootExpTestPoint m i : ℝ)

noncomputable def caichAlignedWMoment
    (r m : ℕ) (C : ℝ) (_ell i : ℕ) : ℝ :=
  (C / Real.log (alignedRootExpTestPoint m i : ℝ)) ^ r



noncomputable def caichAlignedWSafeThreshold (K ell : ℕ) : ℝ :=
  if ell < 5 then 1 else caichWAuxThreshold K ell





def CaichWAlignedScalarSummability
    (r K m : ℕ) (C : ℝ) : Prop :=
  Summable (caichAuxiliaryFiniteUnionMomentBudget
    (alignedRootExpTests K m)
    (fun ell i ↦ if i ∈ alignedRootExpTests K m ell then
      caichAlignedWMoment r m C ell i else 0)
    (caichAlignedWSafeThreshold K) r)





end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateScreen.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144










section Screen

variable {α ι : Type*} [Fintype ι]


noncomputable def candidateGoodIndices (A : α → ι → ℝ) (b : ℝ) (ω : α) : Finset ι :=
  Finset.univ.filter fun i => -b ≤ A ω i



noncomputable def candidateRetainedIndices
    (A : α → ι → ℝ) (b ρ : ℝ) (ω : α) : Finset ι :=
  if ρ * Fintype.card ι ≤ (candidateGoodIndices A b ω).card then
    candidateGoodIndices A b ω else Finset.univ


noncomputable def candidateOldBadCount (A : α → ι → ℝ) (b : ℝ) (ω : α) : ℝ :=
  ∑ i, if A ω i < -b then 1 else 0

@[simp] theorem mem_candidateGoodIndices (A : α → ι → ℝ) (b : ℝ) (ω : α) (i : ι) :
    i ∈ candidateGoodIndices A b ω ↔ -b ≤ A ω i := by
  classical
  simp [candidateGoodIndices]

theorem candidateGoodIndices_card_add_badCount (A : α → ι → ℝ) (b : ℝ) (ω : α) :
    ((candidateGoodIndices A b ω).card : ℝ) + candidateOldBadCount A b ω =
      Fintype.card ι := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : ι => -b ≤ A ω i)
  have hc := congrArg (fun n : ℕ => (n : ℝ)) h
  simpa [candidateGoodIndices, candidateOldBadCount, not_le] using hc

theorem candidateGoodIndices_dense_iff_badCount
    (A : α → ι → ℝ) (b ρ : ℝ) (ω : α) :
    ρ * Fintype.card ι ≤ (candidateGoodIndices A b ω).card ↔
      candidateOldBadCount A b ω ≤ (1 - ρ) * Fintype.card ι := by
  have h := candidateGoodIndices_card_add_badCount A b ω
  constructor <;> intro hd <;> nlinarith

theorem candidateRetainedIndices_card_lower
    (A : α → ι → ℝ) (b ρ : ℝ) (hρ : ρ ≤ 1) (ω : α) :
    ρ * Fintype.card ι ≤ (candidateRetainedIndices A b ρ ω).card := by
  classical
  unfold candidateRetainedIndices
  split_ifs with h
  · exact h
  · simpa using mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι)

theorem candidateRetainedIndices_invariant
    (A : α → ι → ℝ) (b ρ : ℝ) (τ : α → α)
    (hA : ∀ ω i, A (τ ω) i = A ω i) (ω : α) :
    candidateRetainedIndices A b ρ (τ ω) = candidateRetainedIndices A b ρ ω := by
  classical
  have hg : candidateGoodIndices A b (τ ω) = candidateGoodIndices A b ω := by
    ext i
    simp [hA]
  simp only [candidateRetainedIndices, hg]

variable [MeasurableSpace α]

theorem measurable_candidateOldBadCount
    (A : α → ι → ℝ) (hA : ∀ i, Measurable fun ω => A ω i) (b : ℝ) :
    Measurable (candidateOldBadCount A b) := by
  classical
  unfold candidateOldBadCount
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.ite (measurableSet_lt (hA i) measurable_const) measurable_const

theorem measurableSet_mem_candidateRetainedIndices
    (A : α → ι → ℝ) (hA : ∀ i, Measurable fun ω => A ω i)
    (b ρ : ℝ) (i : ι) :
    MeasurableSet {ω | i ∈ candidateRetainedIndices A b ρ ω} := by
  classical
  have hd : MeasurableSet {ω | ρ * Fintype.card ι ≤
      (candidateGoodIndices A b ω).card} := by
    simp_rw [candidateGoodIndices_dense_iff_badCount]
    exact measurableSet_le (measurable_candidateOldBadCount A hA b) measurable_const
  have hgood : MeasurableSet {ω | -b ≤ A ω i} :=
    measurableSet_le measurable_const (hA i)
  have heq : {ω | i ∈ candidateRetainedIndices A b ρ ω} =
      ({ω | ρ * Fintype.card ι ≤ (candidateGoodIndices A b ω).card} ∩
        {ω | -b ≤ A ω i}) ∪
      {ω | ρ * Fintype.card ι ≤ (candidateGoodIndices A b ω).card}ᶜ := by
    ext ω
    simp only [candidateRetainedIndices, Set.mem_setOf_eq, Set.mem_union,
      Set.mem_inter_iff, Set.mem_compl_iff]
    split_ifs <;> simp_all
  rw [heq]
  exact (hd.inter hgood).union hd.compl

variable {ν : Measure α} [IsFiniteMeasure ν]

private theorem candidateOldBadIndicator_eq
    (A : α → ι → ℝ) (b : ℝ) (i : ι) :
    (fun a => if A a i < -b then (1 : ℝ) else 0) =
      ({a | A a i < -b} : Set α).indicator (1 : α → ℝ) := by
  classical
  funext a
  by_cases ha : A a i < -b <;> simp [ha]

theorem integrable_candidateOldBadCount
    (A : α → ι → ℝ) (hA : ∀ i, Measurable fun ω => A ω i) (b : ℝ) :
    Integrable (candidateOldBadCount A b) ν := by
  classical
  unfold candidateOldBadCount
  apply integrable_finsetSum
  intro i _
  rw [candidateOldBadIndicator_eq]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_lt (hA i) measurable_const)


theorem integral_candidateOldBadCount
    (A : α → ι → ℝ) (hA : ∀ i, Measurable fun ω => A ω i) (b : ℝ) :
    (∫ ω, candidateOldBadCount A b ω ∂ν) =
      ∑ i, ν.real {ω | A ω i < -b} := by
  classical
  unfold candidateOldBadCount
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [candidateOldBadIndicator_eq]
    exact integral_indicator_one (μ := ν) (measurableSet_lt (hA i) measurable_const)
  · intro i _
    rw [candidateOldBadIndicator_eq]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_lt (hA i) measurable_const)


theorem candidate_measureReal_sparse_good_le
    [Nonempty ι] (A : α → ι → ℝ) (hA : ∀ i, Measurable fun ω => A ω i)
    (b ρ B : ℝ) (hρ : ρ < 1)
    (hbudget : (∑ i, ν.real {ω | A ω i < -b}) ≤ B * Fintype.card ι) :
    ν.real {ω | ((candidateGoodIndices A b ω).card : ℝ) < ρ * Fintype.card ι} ≤
      B / (1 - ρ) := by
  classical
  let d : ℝ := (1 - ρ) * Fintype.card ι
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := mul_pos (sub_pos.mpr hρ) hn
  have hnonneg : ∀ ω, 0 ≤ candidateOldBadCount A b ω := by
    intro ω
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hint := (integrable_candidateOldBadCount (ν := ν) A hA b).div_const d
  have hmark := hint.measure_le_integral (ae_of_all _ fun ω => div_nonneg (hnonneg ω) hd.le)
    (s := {ω | ((candidateGoodIndices A b ω).card : ℝ) < ρ * Fintype.card ι})
    (by
      intro ω hω
      apply (one_le_div hd).mpr
      have hcard := candidateGoodIndices_card_add_badCount A b ω
      change ((candidateGoodIndices A b ω).card : ℝ) < ρ * Fintype.card ι at hω
      dsimp [d]
      nlinarith)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω => div_nonneg (hnonneg ω) hd.le),
    integral_div, integral_candidateOldBadCount A hA b] at hreal
  refine hreal.trans ?_
  calc
    (∑ i, ν.real {ω | A ω i < -b}) / d ≤ (B * Fintype.card ι) / d :=
      div_le_div_of_nonneg_right hbudget hd.le
    _ = B / (1 - ρ) := by dsimp [d]; field_simp

omit [IsFiniteMeasure ν] in


theorem candidate_measureReal_envelope_le_of_absolute_crossing
    [Nonempty ι] [IsProbabilityMeasure ν]
    (A Z : α → ι → ℝ) (hAmeas : ∀ i, Measurable fun ω => A ω i)
    (τ : α → α) (hτ : MeasurePreserving τ ν ν)
    (hA : ∀ ω i, A (τ ω) i = A ω i)
    (hZ : ∀ ω i, Z (τ ω) i = -Z ω i)
    (M b ρ p B : ℝ) (hρ : ρ < 1)
    (hbudget : (∑ i, ν.real {ω | A ω i < -b}) ≤ B * Fintype.card ι)
    (hcross : p ≤ ν.real {ω | ∃ i ∈ candidateRetainedIndices A b ρ ω,
      M + b < |Z ω i|})
    {E : Set α} (hE : MeasurableSet E)
    (hcap : ∀ ω ∈ E, ∀ i, A ω i + Z ω i ≤ M) :
    ν.real E ≤ 1 - p / 2 + B / (1 - ρ) := by
  classical
  let P : Set α := {ω | ∃ i ∈ candidateRetainedIndices A b ρ ω, M + b < Z ω i}
  let F : Set α :=
    {ω | ((candidateGoodIndices A b ω).card : ℝ) < ρ * Fintype.card ι}
  have hpositive := candidate_measureReal_selected_positive_ge_half_absolute hτ Z
    (fun ω i => i ∈ candidateRetainedIndices A b ρ ω) (M + b)
    (fun ω i => by
      rw [candidateRetainedIndices_invariant A b ρ τ hA]) hZ
  have hcover : P ⊆ Eᶜ ∪ F := by
    rintro ω ⟨i, hi, hz⟩
    by_cases he : ω ∈ E
    · right
      change ((candidateGoodIndices A b ω).card : ℝ) < ρ * Fintype.card ι
      by_contra hd
      have hd' : ρ * Fintype.card ι ≤ (candidateGoodIndices A b ω).card := le_of_not_gt hd
      have hgood : -b ≤ A ω i := by
        simpa only [candidateRetainedIndices, if_pos hd', mem_candidateGoodIndices] using hi
      have hfull := hcap ω he i
      linarith
    · exact Or.inl he
  have hupper : ν.real P ≤ 1 - ν.real E + B / (1 - ρ) := by
    calc
      ν.real P ≤ ν.real (Eᶜ ∪ F) := measureReal_mono hcover
      _ ≤ ν.real Eᶜ + ν.real F := measureReal_union_le _ _
      _ ≤ (1 - ν.real E) + B / (1 - ρ) := by
        rw [probReal_compl_eq_one_sub hE]
        exact add_le_add_right (candidate_measureReal_sparse_good_le A hAmeas b ρ B hρ hbudget) _
  change _ ≤ ν.real P at hpositive
  linarith

end Screen




theorem candidate_measureReal_complete_envelope_le_of_absolute_crossing
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure Omega} [IsProbabilityMeasure ν]
    (X : ℕ) (N : ι → ℕ) (hN : ∀ i, N i < X ^ 2)
    (hν : MeasurePreserving (freshSignFlip (candidateGridFreshPrimes X N)) ν ν)
    (M b ρ p B : ℝ) (hρ : ρ < 1)
    (hbudget : (∑ i, ν.real {ω | smoothProcess ω X (N i) < -b}) ≤
      B * Fintype.card ι)
    (hcross : p ≤ ν.real {ω | ∃ i ∈ candidateRetainedIndices
      (fun ω i => smoothProcess ω X (N i)) b ρ ω,
      M + b < |largePrimeProcess ω X (N i)|})
    {E : Set Omega} (hE : MeasurableSet E)
    (hcap : ∀ ω ∈ E, ∀ i, cutoffNormSum ω (N i) ≤ M) :
    ν.real E ≤ 1 - p / 2 + B / (1 - ρ) := by
  apply candidate_measureReal_envelope_le_of_absolute_crossing
    (fun ω i => smoothProcess ω X (N i))
    (fun ω i => largePrimeProcess ω X (N i))
    (fun i => measurable_smoothProcess X (N i))
    (freshSignFlip (candidateGridFreshPrimes X N)) hν
    (fun ω i => smoothProcess_freshSignFlip_eq_of_above _ ω X (N i)
      (candidateGridFreshPrimes_above X N))
    (largePrimeProcess_candidateGridFreshFlip_eq_neg X N hN)
    M b ρ p B hρ hbudget hcross hE
  intro ω hω i
  simpa only [cutoffNormSum_eq_smoothProcess_add_largePrimeProcess ω (hN i)]
    using hcap ω hω i

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianComparison.lean.
section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators RealInnerProductSpace

namespace Erdos.Problem1144












section Covariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem candidate_multivariateGaussian_conv
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (multivariateGaussian 0 A).conv (multivariateGaussian 0 B) =
      multivariateGaussian 0 (A + B) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv, charFun_multivariateGaussian hA,
    charFun_multivariateGaussian hB, charFun_multivariateGaussian (hA.add hB),
    ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  ring



theorem candidate_measurePreserving_neg_multivariateGaussian
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ -x)
      (multivariateGaussian 0 A) (multivariateGaussian 0 A) := by
  refine ⟨by fun_prop, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  have hmap := charFun_map_smul (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) A)
    (-1 : ℝ) t
  simp only [neg_one_smul] at hmap
  rw [hmap, charFun_multivariateGaussian hA, charFun_multivariateGaussian hA]
  simp [Matrix.mulVec_neg]




theorem candidate_multivariateGaussian_selected_absolute_ge_half
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef)
    (J : Finset ι) (K : ℝ) :
    (multivariateGaussian 0 A).real {x | ∃ i ∈ J, K < |x i|} / 2 ≤
      (multivariateGaussian 0 B).real {x | ∃ i ∈ J, K < |x i|} := by
  classical
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) A
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) (B - A)
  let E : Set (EuclideanSpace ℝ ι) := {x | ∃ i ∈ J, K < |x i|}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ i ∈ J, {x : EuclideanSpace ℝ ι | K < |x i|} by ext; simp [E]]
    exact Finset.measurableSet_biUnion J fun i _ ↦
      measurableSet_lt measurable_const (by fun_prop)
  have hτ : MeasurePreserving
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (z.1, -z.2))
      (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (candidate_measurePreserving_neg_multivariateGaussian hBA)
  have htwice := candidate_measureReal_le_two_of_reflection_cover hτ
    (E := E ×ˢ Set.univ)
    (P := {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | z.1 + z.2 ∈ E})
    (by
      rintro ⟨x, y⟩ ⟨⟨i, hi, hx⟩, _⟩
      by_cases hp : K < |x i + y i|
      · exact Or.inl ⟨i, hi, hp⟩
      · right
        refine ⟨i, hi, ?_⟩
        change K < |x i + -y i|
        by_contra hn
        have htri := abs_add_le (x i + y i) (x i + -y i)
        rw [show (x i + y i) + (x i + -y i) = 2 * x i by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith)
  have hsrc : (μ.prod ν).real (E ×ˢ Set.univ) = μ.real E := by
    rw [measureReal_prod_prod]
    simp
  have hsum : μ.conv ν = multivariateGaussian 0 B := by
    have h := candidate_multivariateGaussian_conv hA hBA
    simpa [μ, ν] using h
  have htarget :
      (μ.prod ν).real {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | z.1 + z.2 ∈ E} =
      (multivariateGaussian 0 B).real E := by
    rw [← hsum]
    change _ = (((μ.prod ν).map (fun z ↦ z.1 + z.2)) E).toReal
    rw [Measure.map_apply (by fun_prop) hE]
    rfl
  rw [hsrc, htarget] at htwice
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa [mul_comm] using htwice)

end Covariance

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralTransform.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144



theorem candidate_fourier_tsum_translates
    {f : ℝ → ℂ} (hf : Integrable f) {c : ℕ → ℂ}
    (hc : Summable fun r => ‖c r‖) (d : ℕ → ℝ) (ξ : ℝ) :
    Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ∑' r, c r * f (t - d r)) ξ =
      (∑' r, c r * (Real.fourierChar (-(d r * ξ)) : ℂ)) *
        Fourier.fourierIntegral Real.fourierChar volume f ξ := by
  have hshift (r : ℕ) : Integrable fun t => c r * f (t - d r) := by
    simpa only [sub_eq_add_neg] using (hf.comp_add_right (-d r)).const_mul (c r)
  have hphase (r : ℕ) : Integrable fun t =>
      Real.fourierChar (-(t * ξ)) • (c r * f (t - d r)) := by
    exact (VectorFourier.fourierIntegral_convergent_iff
      (L := LinearMap.mul ℝ ℝ) Real.continuous_fourierChar continuous_mul ξ).mpr
        (hshift r)
  have hnorm (r : ℕ) :
      (∫ t, ‖Real.fourierChar (-(t * ξ)) • (c r * f (t - d r))‖) =
        ‖c r‖ * ∫ t, ‖f t‖ := by
    simp only [Circle.norm_smul, norm_mul, integral_const_mul]
    congr 1
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun t => ‖f t‖) (-d r)
  rw [Fourier.fourierIntegral_def]
  simp_rw [← tsum_const_smul']
  rw [← integral_tsum_of_summable_integral_norm hphase
    (by simpa only [hnorm] using hc.mul_right (∫ t, ‖f t‖))]
  calc
    _ = ∑' r, (c r * (Real.fourierChar (-(d r * ξ)) : ℂ)) *
        Fourier.fourierIntegral Real.fourierChar volume f ξ := by
      apply tsum_congr
      intro r
      change Fourier.fourierIntegral Real.fourierChar volume
        (c r • (f ∘ fun t => t + -d r)) ξ = _
      rw [Fourier.fourierIntegral_const_smul,
        Fourier.fourierIntegral_comp_add_right]
      simp only [Pi.smul_apply, Circle.smul_def, smul_eq_mul, neg_mul]
      ring
    _ = _ := tsum_mul_right



theorem candidate_square_translation_phase_eq_cpow
    {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) (r : ℕ) :
    (candidateSquareTranslationWeight σ r : ℂ) *
        (Real.fourierChar (-(2 * Real.log r * ξ)) : ℂ) =
      1 / (r : ℂ) ^ (((1 + 2 * σ : ℝ) : ℂ) +
        ((4 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  by_cases hr : r = 0
  · subst r
    have hs : (((1 + 2 * σ : ℝ) : ℂ) +
        ((4 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_self, add_zero, Complex.zero_re] at hh
      linarith
    simp only [candidateSquareTranslationWeight, Nat.cast_zero, div_zero,
      zero_mul, Complex.ofReal_zero]
    rw [Complex.zero_cpow hs]
    simp
  · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    rw [candidateSquareTranslationWeight_eq_rpow hσ,
      Real.rpow_def_of_pos hrpos, Complex.ofReal_exp, Real.fourierChar_apply,
      ← Complex.exp_add, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hr),
      ← Complex.natCast_log, one_div, ← Complex.exp_neg]
    congr 1
    push_cast
    ring



theorem candidate_square_translation_multiplier_eq_zeta
    {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    (∑' r : ℕ, (candidateSquareTranslationWeight σ r : ℂ) *
      (Real.fourierChar (-(2 * Real.log r * ξ)) : ℂ)) =
      riemannZeta (((1 + 2 * σ : ℝ) : ℂ) +
        ((4 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  simp_rw [candidate_square_translation_phase_eq_cpow hσ]
  symm
  apply zeta_eq_tsum_one_div_nat_cpow
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_self, add_zero]
  linarith




theorem harperCandidateLogProcess_fourier_eq_zeta_mul
    (ω : Omega) {σ : ℝ} (hσ : 0 < σ)
    (hm : Integrable fun t : ℝ =>
      ((Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ))
    (ξ : ℝ) :
    Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) * harperCandidateLogProcess ω t : ℝ) : ℂ)) ξ =
      riemannZeta (((1 + 2 * σ : ℝ) : ℂ) +
        ((4 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
      Fourier.fourierIntegral Real.fourierChar volume
        (fun t => ((Real.exp (-σ * t) *
          harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ)) ξ := by
  have hc : Summable fun r : ℕ => ‖(candidateSquareTranslationWeight σ r : ℂ)‖ := by
    simpa only [Complex.norm_real] using
      (summable_candidateSquareTranslationWeight hσ).norm
  have hid : (fun t => ((Real.exp (-σ * t) *
      harperCandidateLogProcess ω t : ℝ) : ℂ)) =
      (fun t => ∑' r : ℕ, (candidateSquareTranslationWeight σ r : ℂ) *
        ((Real.exp (-σ * (t - 2 * Real.log r)) *
          harperCandidateSquarefreeLogProcess ω (t - 2 * Real.log r) : ℝ) : ℂ)) := by
    funext t
    rw [harperCandidateLogProcess_damped_eq_tsum_translates,
      Complex.ofReal_tsum]
    apply tsum_congr
    intro r
    exact Complex.ofReal_mul _ _
  rw [hid, candidate_fourier_tsum_translates hm hc
    (fun r => 2 * Real.log r) ξ,
    candidate_square_translation_multiplier_eq_zeta hσ]



theorem harperCandidateLogProcess_fourier_angular_eq_zeta_mul
    (ω : Omega) {σ : ℝ} (hσ : 0 < σ)
    (hm : Integrable fun t : ℝ =>
      ((Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ))
    (τ : ℝ) :
    Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) * harperCandidateLogProcess ω t : ℝ) : ℂ))
      (τ / (2 * Real.pi)) =
      riemannZeta (((1 + 2 * σ : ℝ) : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I) *
      Fourier.fourierIntegral Real.fourierChar volume
        (fun t => ((Real.exp (-σ * t) *
          harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ)) (τ / (2 * Real.pi)) := by
  have hfreq : 4 * Real.pi * (τ / (2 * Real.pi)) = 2 * τ := by
    field_simp
    ring
  simpa only [hfreq] using
    harperCandidateLogProcess_fourier_eq_zeta_mul ω hσ hm (τ / (2 * Real.pi))

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateLaplaceIntegrability.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144










theorem candidate_integrable_normSum_sq (N : ℕ) :
    Integrable (fun ω : Omega ↦ normSum ω N ^ 2) mu := by
  simp_rw [normSum_eq_canonicalWeightedSum]
  exact integrable_squarefreeWeightedSum_sq _ _



theorem candidate_integral_normSum_sq_le_harmonic (N : ℕ) :
    (∫ ω, normSum ω N ^ 2 ∂mu) ≤ (harmonic (N + 1) : ℝ) := by
  simp_rw [normSum_eq_canonicalWeightedSum]
  rw [integral_squarefreeWeightedSum_sq_eq_diag _ _
    (fun _ hd ↦ trackBGridErrorCanonicalSupport_pos hd)
    (fun _ hd ↦ trackBGridErrorCanonicalSupport_squarefree hd)]
  calc
    _ ≤ ∑ d ∈ trackBGridErrorCanonicalSupport N, (d : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos := trackBGridErrorCanonicalSupport_pos hd
      have hle : trackBCompleteCanonicalWeight N d ≤ (Real.sqrt (d : ℝ))⁻¹ := by
        have h := trackBGridErrorCanonicalWeight_le_zero_aux (Nat.succ_pos N) hdpos
        change trackBCompleteCanonicalWeight N d - (Real.sqrt (d : ℝ))⁻¹ ≤ 0 at h
        linarith
      have hnonneg : 0 ≤ trackBCompleteCanonicalWeight N d := by
        unfold trackBCompleteCanonicalWeight
        positivity
      calc
        trackBCompleteCanonicalWeight N d ^ 2 ≤ (Real.sqrt (d : ℝ))⁻¹ ^ 2 :=
          pow_le_pow_left₀ hnonneg hle 2
        _ = (d : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    _ ≤ ∑ d ∈ Finset.Icc 1 (N + 1), (d : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro d _ _
        positivity
    _ = (harmonic (N + 1) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem candidate_integrable_logProcess (t : ℝ) :
    Integrable (fun ω ↦ harperCandidateLogProcess ω t) mu := by
  apply Integrable.of_bound
    (measurable_harperCandidateLogProcess.comp measurable_prodMk_right).aestronglyMeasurable
    ((⌊Real.exp t⌋₊ : ℝ) / Real.exp (t / 2))
  filter_upwards [] with ω
  change ‖harperCandidateLogProcess ω t‖ ≤ (⌊Real.exp t⌋₊ : ℝ) / Real.exp (t / 2)
  by_cases ht : 0 ≤ t
  · simp only [harperCandidateLogProcess, if_pos ht, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_right (abs_S_le ω _) (Real.exp_pos _).le
  · simp only [harperCandidateLogProcess, if_neg ht, norm_zero]
    positivity

theorem candidate_integrable_logProcess_sq (t : ℝ) :
    Integrable (fun ω ↦ harperCandidateLogProcess ω t ^ 2) mu := by
  by_cases ht : 0 ≤ t
  · have hcut := harperCandidateLogCutoff_pos ht
    have heq (ω : Omega) : harperCandidateLogProcess ω t =
        normSum ω (⌊Real.exp t⌋₊ - 1) * harperCandidateLogNormalization t := by
      rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht,
        normSum_eq_cutoffNormSum_succ, Nat.sub_add_cancel hcut]
    simp_rw [heq, mul_pow]
    exact (candidate_integrable_normSum_sq _).mul_const _
  · simpa only [harperCandidateLogProcess, if_neg ht, zero_pow (by decide : 2 ≠ 0)]
      using (integrable_const (μ := mu) (0 : ℝ))


theorem candidate_integral_logProcess_sq_le {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, harperCandidateLogProcess ω t ^ 2 ∂mu) ≤ 1 + t := by
  have hcut := harperCandidateLogCutoff_pos ht
  have heq (ω : Omega) : harperCandidateLogProcess ω t =
      normSum ω (⌊Real.exp t⌋₊ - 1) * harperCandidateLogNormalization t := by
    rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht,
      normSum_eq_cutoffNormSum_succ, Nat.sub_add_cancel hcut]
  have hfactor := harperCandidateLogNormalization_mem_Icc t
  calc
    _ ≤ ∫ ω, normSum ω (⌊Real.exp t⌋₊ - 1) ^ 2 ∂mu := by
      apply integral_mono (candidate_integrable_logProcess_sq t)
        (candidate_integrable_normSum_sq _)
      intro ω
      dsimp only
      rw [heq, mul_pow]
      have hf : harperCandidateLogNormalization t ^ 2 ≤ 1 := by nlinarith [hfactor.1, hfactor.2]
      exact mul_le_of_le_one_right (sq_nonneg _) hf
    _ ≤ (harmonic ⌊Real.exp t⌋₊ : ℝ) := by
      simpa only [Nat.sub_add_cancel hcut] using
        candidate_integral_normSum_sq_le_harmonic (⌊Real.exp t⌋₊ - 1)
    _ ≤ 1 + t := by
      simpa only [Real.log_exp] using
        harmonic_floor_le_one_add_log (Real.exp t) (Real.one_le_exp_iff.mpr ht)


theorem candidate_integral_abs_logProcess_le {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, |harperCandidateLogProcess ω t| ∂mu) ≤ 2 + t := by
  have hpoint (ω : Omega) : |harperCandidateLogProcess ω t| ≤
      harperCandidateLogProcess ω t ^ 2 + 1 := by
    have hs := sq_abs (harperCandidateLogProcess ω t)
    nlinarith [sq_nonneg (|harperCandidateLogProcess ω t| - 1)]
  have h := integral_mono (candidate_integrable_logProcess t).abs
    ((candidate_integrable_logProcess_sq t).add (integrable_const (1 : ℝ))) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (candidate_integrable_logProcess_sq t) (integrable_const (1 : ℝ))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith [candidate_integral_logProcess_sq_le ht]



theorem candidate_integrable_laplace_majorant {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / T) * (2 + t)) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t / T)) (Ioi 0) := by
    simpa only [Real.rpow_one, div_eq_mul_inv, mul_comm, mul_neg, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := 1) (p := 1) (b := T⁻¹) (by norm_num) (by norm_num) (inv_pos.mpr hT)
  have he : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / T)) (Ioi 0) := by
    simpa only [div_eq_mul_inv, mul_comm, mul_neg, neg_mul] using
      integrableOn_exp_mul_Ioi (a := -T⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hT)) 0
  have hs : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t / T) +
      t * Real.exp (-t / T)) (Ioi 0) := (he.const_mul 2).add hi
  refine hs.congr (ae_of_all _ fun t ↦ ?_)
  ring



theorem candidate_integrable_laplace_product {T : ℝ} (hT : 0 < T) :
    Integrable (fun z : ℝ × Omega ↦ Real.exp (-z.1 / T) *
      harperCandidateLogProcess z.2 z.1) ((volume.restrict (Ioi 0)).prod mu) := by
  let F : ℝ × Omega → ℝ := fun z ↦ Real.exp (-z.1 / T) *
    harperCandidateLogProcess z.2 z.1
  have hF : Measurable F := by
    exact (Real.measurable_exp.comp (measurable_fst.neg.div_const T)).mul
      (measurable_harperCandidateLogProcess.comp measurable_swap)
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun t ↦
      (candidate_integrable_logProcess t).const_mul (Real.exp (-t / T))
  · apply (candidate_integrable_laplace_majorant hT).mono'
      hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖∫ ω, ‖Real.exp (-t / T) * harperCandidateLogProcess ω t‖ ∂mu‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (candidate_integral_abs_logProcess_le ht.le)
      (Real.exp_pos _).le



theorem candidate_ae_integrable_laplace {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂mu, IntegrableOn
      (fun t ↦ Real.exp (-t / T) * harperCandidateLogProcess ω t) (Ioi 0) :=
  (candidate_integrable_laplace_product hT).prod_left_ae



theorem candidateCylinderLaw_ae_integrable_laplace
    (s : Finset ℕ) (η : s → Bool) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, IntegrableOn
      (fun t ↦ Real.exp (-t / T) * harperCandidateLogProcess ω t) (Ioi 0) := by
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le (candidate_ae_integrable_laplace hT)


theorem candidate_integrable_laplaceTransform {T : ℝ} (hT : 0 < T) :
    Integrable (fun ω ↦ ∫ t in Ioi 0,
      Real.exp (-t / T) * harperCandidateLogProcess ω t) mu :=
  (candidate_integrable_laplace_product hT).integral_prod_right

end Erdos.Problem1144

end
