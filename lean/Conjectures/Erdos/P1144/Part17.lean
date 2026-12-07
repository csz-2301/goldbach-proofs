import Conjectures.Erdos.P1144.Part16
import Conjectures.Erdos.P1144.Part13
import Conjectures.Erdos.P1144.Part15
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.P1144.Part11
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Erdos.P1144.Part02

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationDiscrete.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144










theorem candidate_integral_S_sub_sq_le {M N : ℕ} (hMN : M ≤ N) :
    (∫ ω, (S ω N - S ω M) ^ 2 ∂mu) ≤
      (∫ ω, S ω N ^ 2 ∂mu) - ∫ ω, S ω M ^ 2 ∂mu := by
  have heq : (fun ω ↦ (S ω N - S ω M) ^ 2) =
      (fun ω ↦ S ω N ^ 2 + S ω M ^ 2 - 2 * (S ω N * S ω M)) := by funext ω; ring
  rw [heq]
  have hsum : Integrable (fun ω ↦ S ω N ^ 2 + S ω M ^ 2) mu :=
    (integrable_S_sq N).add (integrable_S_sq M)
  rw [integral_sub hsum ((integrable_S_mul_S N M).const_mul 2),
    integral_add (integrable_S_sq N) (integrable_S_sq M), integral_const_mul]
  linarith [candidate_integral_S_sq_le_cross hMN]


noncomputable def candidateLogWindowSecondMoment (u v : ℝ) : ℝ :=
  ∫ ω, ((S ω ⌊Real.exp v⌋₊ - S ω ⌊Real.exp u⌋₊) / Real.exp (u / 2)) ^ 2 ∂mu

theorem candidateLogWindowSecondMoment_nonneg (u v : ℝ) :
    0 ≤ candidateLogWindowSecondMoment u v := integral_nonneg fun _ ↦ sq_nonneg _



theorem candidateLogWindowSecondMoment_le {w : ℝ} (hw : 0 ≤ w) (u : ℝ) :
    candidateLogWindowSecondMoment u (u + w) ≤
      Real.exp w * candidateLogSecondMoment (u + w) - candidateLogSecondMoment u := by
  have hMN : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp (u + w)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (le_add_of_nonneg_right hw))
  unfold candidateLogWindowSecondMoment
  simp_rw [div_pow]
  rw [integral_div]
  apply (div_le_div_of_nonneg_right (candidate_integral_S_sub_sq_le hMN)
    (sq_nonneg (Real.exp (u / 2)))).trans_eq
  unfold candidateLogSecondMoment
  simp_rw [candidate_logProcess_eq_S_div_exp, div_pow, integral_div]
  have hexp : Real.exp ((u + w) / 2) ^ 2 = Real.exp w * Real.exp (u / 2) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp

private theorem candidate_sum_shift_difference (F : ℕ → ℝ) (n k : ℕ) :
    (∑ j ∈ Finset.range n, (F (j + k) - F j)) =
      (∑ j ∈ Finset.range k, F (j + n)) - ∑ j ∈ Finset.range k, F j := by
  have h₁ := Finset.sum_range_add F n k
  have h₂ := Finset.sum_range_add F k n
  have hn : n + k = k + n := Nat.add_comm _ _
  rw [hn] at h₁
  simp_rw [Nat.add_comm n, Nat.add_comm k] at h₁ h₂
  rw [Finset.sum_sub_distrib]
  linarith



theorem candidate_sum_logWindowSecondMoment_le
    {a L h : ℝ} {n k : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hcover : a + ((n + k : ℕ) : ℝ) * h ≤ L) :
    h * (∑ j ∈ Finset.range n,
      candidateLogWindowSecondMoment (a + (j : ℝ) * h) (a + ((j + k : ℕ) : ℝ) * h)) ≤
        h * ((k : ℝ) + (Real.exp ((k : ℝ) * h) - 1) * (n : ℝ)) * (1 + L) := by
  let F : ℕ → ℝ := fun j ↦ candidateLogSecondMoment (a + (j : ℝ) * h)
  have hF0 (j : ℕ) : 0 ≤ F j := candidateLogSecondMoment_nonneg _
  have hFB {j : ℕ} (hj : j ≤ n + k) : F j ≤ 1 + L := by
    apply candidateLogSecondMoment_le_of_le hL
    have hjR : (j : ℝ) ≤ (n + k : ℕ) := by exact_mod_cast hj
    have hmul := mul_le_mul_of_nonneg_right hjR hh
    linarith
  have hw : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
  have hpoint (j : ℕ) :
      candidateLogWindowSecondMoment (a + (j : ℝ) * h) (a + ((j + k : ℕ) : ℝ) * h) ≤
        (F (j + k) - F j) + (Real.exp ((k : ℝ) * h) - 1) * F (j + k) := by
    have hb := candidateLogWindowSecondMoment_le hw (a + (j : ℝ) * h)
    have heq : (a + (j : ℝ) * h) + (k : ℝ) * h =
        a + ((j + k : ℕ) : ℝ) * h := by push_cast; ring
    rw [heq] at hb
    dsimp only [F]
    linarith
  have htail : (∑ j ∈ Finset.range k, F (j + n)) ≤ (k : ℝ) * (1 + L) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, (1 + L) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hFB (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by simp; ring
  have hfuture : (∑ j ∈ Finset.range n, F (j + k)) ≤ (n : ℝ) * (1 + L) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, (1 + L) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hFB (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by simp; ring
  have hexp : 0 ≤ Real.exp ((k : ℝ) * h) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr hw)
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun j _ ↦ hpoint j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, candidate_sum_shift_difference] at hsum
  have hfirst : 0 ≤ ∑ j ∈ Finset.range k, F j := Finset.sum_nonneg fun j _ ↦ hF0 j
  have hfuture_mul := mul_le_mul_of_nonneg_left hfuture hexp
  have htotal : (∑ j ∈ Finset.range n,
      candidateLogWindowSecondMoment (a + (j : ℝ) * h) (a + ((j + k : ℕ) : ℝ) * h)) ≤
        ((k : ℝ) + (Real.exp ((k : ℝ) * h) - 1) * (n : ℝ)) * (1 + L) := by
    nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htotal hh




theorem candidate_sum_logWindowSecondMoment_le_mesh
    {a L h : ℝ} {n k : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hcover : a + ((n + k : ℕ) : ℝ) * h ≤ L) :
    h * (∑ j ∈ Finset.range n,
      candidateLogWindowSecondMoment (a + (j : ℝ) * h) (a + ((j + k : ℕ) : ℝ) * h)) ≤
        (k : ℝ) * h * (1 + (n : ℝ) * h * Real.exp ((k : ℝ) * h)) * (1 + L) := by
  have hb := candidate_sum_logWindowSecondMoment_le hh hL hcover
  have he : Real.exp ((k : ℝ) * h) - 1 ≤ (k : ℝ) * h * Real.exp ((k : ℝ) * h) := by
    have he := Real.add_one_le_exp (-((k : ℝ) * h))
    have hp := mul_le_mul_of_nonneg_right he (Real.exp_pos ((k : ℝ) * h)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at hp
    nlinarith
  apply hb.trans
  have hmul := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hall := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hmul (k : ℝ)) hh) (by linarith : 0 ≤ 1 + L)
  nlinarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperIncrementGeometry.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144


noncomputable def cSf : ℝ := 6 / Real.pi ^ 2


noncomputable def brownianI (a : ℝ) : ℝ :=
  a * Real.log a - a + 1



noncomputable def largePrimeCovarianceMean (X M N : ℕ) : ℝ :=
  ∫ omega, largePrimeCovariance omega X M N ∂mu



noncomputable def kernelIncrementVariance
    (K : ℕ → ℝ → ℝ → ℝ) (X : ℕ) (a eta : ℝ) : ℝ :=
  K X (a + eta) (a + eta) + K X a a - 2 * K X a (a + eta)



noncomputable def kernelIncrementCovariance
    (K : ℕ → ℝ → ℝ → ℝ) (X : ℕ)
    (a eta b theta : ℝ) : ℝ :=
  K X (a + eta) (b + theta) -
    K X (a + eta) b -
      K X a (b + theta) +
        K X a b


def rawKernelApproxAt
    (K : ℕ → ℝ → ℝ → ℝ) (C : ℝ) (X : ℕ) (a b : ℝ) : Prop :=
  |K X a b - cSf * brownianI (min a b) * Real.log (X : ℝ)| ≤ C





structure RawKernelAsymptotic where
  K : ℕ → ℝ → ℝ → ℝ
  C : ℝ
  C_nonneg : 0 ≤ C
  aMin : ℝ
  aMax : ℝ
  eventually_bound :
    ∀ᶠ X in atTop,
      ∀ a b : ℝ,
        aMin ≤ a → a ≤ aMax →
        aMin ≤ b → b ≤ aMax →
          rawKernelApproxAt K C X a b









structure IncrementParameterConditions where
  X : ℕ → ℕ
  ell : ℕ → ℝ
  rho : ℕ → ℝ
  u : ℕ → ℝ
  V : ℕ → ℝ
  ell_tendsto_atTop : Tendsto ell atTop atTop
  ell_over_logX_tendsto_zero :
    Tendsto (fun j => ell j / Real.log (X j : ℝ)) atTop (nhds 0)
  rho_u_sq_summable : Summable fun j => rho j * (u j) ^ 2
  rho_V_tendsto_atTop : Tendsto (fun j => rho j * V j) atTop atTop


noncomputable def safeIncrementEll (j : ℕ) : ℝ :=
  (((j + 1 : ℕ) : ℝ) ^ 6)


noncomputable def safeIncrementRho (j : ℕ) : ℝ :=
  (((j + 1 : ℕ) : ℝ) ^ 4)⁻¹


noncomputable def safeIncrementU (j : ℕ) : ℝ :=
  4 * ((j + 1 : ℕ) : ℝ)



theorem safeIncrement_rho_u_sq_summable :
    Summable fun j => safeIncrementRho j * (safeIncrementU j) ^ 2 := by
  have hbase : Summable fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  have hshift :
      Summable fun j : ℕ => ((((j + 1 : ℕ) : ℝ) ^ (2 : ℝ)))⁻¹ := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) 1).mpr
        hbase
  refine (Summable.mul_left 16 hshift).congr ?_
  intro j
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp [safeIncrementRho, safeIncrementU]
  field_simp [hj]
  ring




noncomputable def safePolynomialIncrementParameters
    (X : ℕ → ℕ) (V : ℕ → ℝ)
    (hell : Tendsto safeIncrementEll atTop atTop)
    (hell_log :
      Tendsto
        (fun j => safeIncrementEll j / Real.log (X j : ℝ))
        atTop (nhds 0))
    (hrhoV :
      Tendsto (fun j => safeIncrementRho j * V j) atTop atTop) :
    IncrementParameterConditions where
  X := X
  ell := safeIncrementEll
  rho := safeIncrementRho
  u := safeIncrementU
  V := V
  ell_tendsto_atTop := hell
  ell_over_logX_tendsto_zero := hell_log
  rho_u_sq_summable := safeIncrement_rho_u_sq_summable
  rho_V_tendsto_atTop := hrhoV



def incrementGeometryGood
    (cut : ℕ → ℕ)
    (leftEnd : ℕ → ℕ → ℕ)
    (rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ)
    (V : ℕ → ℝ)
    (rho : ℕ → ℝ)
    (flat : ℕ → ℝ)
    (K : ℕ → ℕ)
    (j : ℕ) : Set Omega :=
  {omega |
    K j ≤ (indexSet j).card ∧
      (∀ r ∈ indexSet j,
      (1 - (j + 1 : ℝ)⁻¹) * V j ≤
        largePrimeIncrementVariance omega (cut j) (leftEnd j r) (rightEnd j r) ∧
      largePrimeIncrementVariance omega (cut j) (leftEnd j r) (rightEnd j r) ≤
        (1 + (j + 1 : ℝ)⁻¹) * V j) ∧
    (∀ r ∈ indexSet j, ∀ s ∈ indexSet j, r ≠ s →
      |largePrimeIncrementCovariance omega (cut j)
        (leftEnd j r) (rightEnd j r) (leftEnd j s) (rightEnd j s)| ≤
          rho j * V j) ∧
    (∀ r ∈ indexSet j, ∀ p ∈ largePrimeIncrementSupport (cut j) (leftEnd j r) (rightEnd j r),
      |largePrimeIncrementCoeff omega (cut j) (leftEnd j r) (rightEnd j r) p| ≤ flat j)}




structure HarperIncrementGeometryCertificate where
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  V : ℕ → ℝ
  rho : ℕ → ℝ
  flat : ℕ → ℝ
  K : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  params : IncrementParameterConditions
  fail_summable : (∑' j, failGood j) ≠ ⊤
  prob_good :
    ∀ j,
      mu (incrementGeometryGood cut leftEnd rightEnd indexSet V rho flat K j)ᶜ ≤
        failGood j




noncomputable def incrementExceedanceSet
    (cut : ℕ → ℕ)
    (leftEnd : ℕ → ℕ → ℕ)
    (rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ)
    (threshold : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Finset ℕ := by
  classical
  exact
    (indexSet j).filter fun r =>
      threshold j ≤
        |largePrimeIncrementProcess omega (cut j) (leftEnd j r) (rightEnd j r)|

noncomputable def incrementExceedanceCountReal
    (cut : ℕ → ℕ)
    (leftEnd : ℕ → ℕ → ℕ)
    (rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ)
    (threshold : ℕ → ℝ)
    (j : ℕ) (omega : Omega) : ℝ :=
  ((incrementExceedanceSet cut leftEnd rightEnd indexSet threshold omega j).card : ℝ)

def incrementFewExceedances
    (cut : ℕ → ℕ)
    (leftEnd : ℕ → ℕ → ℕ)
    (rightEnd : ℕ → ℕ → ℕ)
    (indexSet : ℕ → Finset ℕ)
    (threshold : ℕ → ℝ)
    (r : ℕ → ℕ)
    (j : ℕ) : Set Omega :=
  {omega | (incrementExceedanceSet cut leftEnd rightEnd indexSet threshold omega j).card < r j}




structure HarperIncrementAbundanceCertificate where
  cut : ℕ → ℕ
  leftEnd : ℕ → ℕ → ℕ
  rightEnd : ℕ → ℕ → ℕ
  indexSet : ℕ → Finset ℕ
  threshold : ℕ → ℝ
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
          (incrementExceedanceCountReal
              cut leftEnd rightEnd indexSet threshold j omega -
            ∫ omega',
              incrementExceedanceCountReal
                cut leftEnd rightEnd indexSet threshold j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega, incrementExceedanceCountReal cut leftEnd rightEnd indexSet threshold j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (incrementExceedanceCountReal
              cut leftEnd rightEnd indexSet threshold j omega -
            ∫ omega',
              incrementExceedanceCountReal
                cut leftEnd rightEnd indexSet threshold j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j






structure IncrementToPositiveValueBridge where
  description : Prop

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTrackBThresholdAbundance.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144






























noncomputable def trackBThresholdExceedanceSet
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (omega : Omega) (j : ℕ) : Finset ℕ := by
  classical
  exact (testSet j).filter fun N => M j + buffer j ≤ core omega j N



noncomputable def trackBThresholdRemainderBadSet
    (testSet : ℕ → Finset ℕ)
    (remainder : Omega → ℕ → ℕ → ℝ)
    (buffer : ℕ → ℝ) (omega : Omega) (j : ℕ) : Finset ℕ := by
  classical
  exact (testSet j).filter fun N => remainder omega j N < -buffer j



noncomputable def trackBThresholdOverlapSet
    (testSet : ℕ → Finset ℕ)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (omega : Omega) (j : ℕ) : Finset ℕ := by
  classical
  exact
    (testSet j).filter fun N =>
      M j + buffer j ≤ core omega j N ∧
        remainder omega j N < -buffer j

theorem mem_trackBThresholdExceedanceSet
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (omega : Omega) (j N : ℕ) :
    N ∈ trackBThresholdExceedanceSet testSet core M buffer omega j ↔
      N ∈ testSet j ∧ M j + buffer j ≤ core omega j N := by
  classical
  unfold trackBThresholdExceedanceSet
  simp

theorem mem_trackBThresholdRemainderBadSet
    (testSet : ℕ → Finset ℕ)
    (remainder : Omega → ℕ → ℕ → ℝ)
    (buffer : ℕ → ℝ) (omega : Omega) (j N : ℕ) :
    N ∈ trackBThresholdRemainderBadSet testSet remainder buffer omega j ↔
      N ∈ testSet j ∧ remainder omega j N < -buffer j := by
  classical
  unfold trackBThresholdRemainderBadSet
  simp

theorem mem_trackBThresholdOverlapSet
    (testSet : ℕ → Finset ℕ)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (omega : Omega) (j N : ℕ) :
    N ∈ trackBThresholdOverlapSet testSet core remainder M buffer omega j ↔
      N ∈ testSet j ∧
        M j + buffer j ≤ core omega j N ∧
          remainder omega j N < -buffer j := by
  classical
  unfold trackBThresholdOverlapSet
  simp


theorem trackBThresholdOverlapSet_subset_remainderBadSet
    (testSet : ℕ → Finset ℕ)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (omega : Omega) (j : ℕ) :
    trackBThresholdOverlapSet testSet core remainder M buffer omega j ⊆
      trackBThresholdRemainderBadSet testSet remainder buffer omega j := by
  intro N hN
  rw [mem_trackBThresholdRemainderBadSet]
  exact ⟨(mem_trackBThresholdOverlapSet testSet core remainder M buffer omega j N).mp hN |>.1,
    (mem_trackBThresholdOverlapSet testSet core remainder M buffer omega j N).mp hN |>.2.2⟩


theorem trackBThresholdOverlapSet_card_le_remainderBadSet_card
    (testSet : ℕ → Finset ℕ)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (omega : Omega) (j : ℕ) :
    (trackBThresholdOverlapSet testSet core remainder M buffer omega j).card ≤
      (trackBThresholdRemainderBadSet testSet remainder buffer omega j).card :=
  Finset.card_le_card
    (trackBThresholdOverlapSet_subset_remainderBadSet testSet core remainder M buffer omega j)


def trackBThresholdFewExceedances
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (r : ℕ → ℕ) (j : ℕ) : Set Omega :=
  {omega |
    (trackBThresholdExceedanceSet testSet core M buffer omega j).card < r j}


def trackBThresholdOverlapMany
    (testSet : ℕ → Finset ℕ)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (r : ℕ → ℕ) (j : ℕ) : Set Omega :=
  {omega |
    r j ≤
      (trackBThresholdOverlapSet testSet core remainder M buffer omega j).card}




theorem trackBThresholdOverlapMany_subset_remainderBadMany
    (testSet : ℕ → Finset ℕ)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (r : ℕ → ℕ) (j : ℕ) :
    trackBThresholdOverlapMany testSet core remainder M buffer r j ⊆
      {omega |
        r j ≤ (trackBThresholdRemainderBadSet testSet remainder buffer omega j).card} := by
  intro omega homega
  exact le_trans homega
    (trackBThresholdOverlapSet_card_le_remainderBadSet_card
      testSet core remainder M buffer omega j)




theorem trackBThresholdRemainderBadMany_subset_exists_bad
    (testSet : ℕ → Finset ℕ)
    (remainder : Omega → ℕ → ℕ → ℝ)
    (buffer : ℕ → ℝ) (r : ℕ → ℕ) (j : ℕ)
    (hr_pos : 0 < r j) :
    {omega |
      r j ≤ (trackBThresholdRemainderBadSet testSet remainder buffer omega j).card} ⊆
      ⋃ N ∈ testSet j, {omega | remainder omega j N < -buffer j} := by
  intro omega homega
  have hcard_pos :
      0 < (trackBThresholdRemainderBadSet testSet remainder buffer omega j).card :=
    lt_of_lt_of_le hr_pos homega
  rcases Finset.card_pos.mp hcard_pos with ⟨N, hNbad⟩
  rcases (mem_trackBThresholdRemainderBadSet testSet remainder buffer omega j N).mp hNbad
    with ⟨hNtest, hbad⟩
  exact Set.mem_iUnion₂.mpr ⟨N, hNtest, hbad⟩



theorem measure_trackBThresholdRemainderBadMany_le_sum_single
    (testSet : ℕ → Finset ℕ)
    (remainder : Omega → ℕ → ℕ → ℝ)
    (buffer : ℕ → ℝ) (r : ℕ → ℕ) (j : ℕ)
    (hr_pos : 0 < r j) :
    mu {omega |
        r j ≤ (trackBThresholdRemainderBadSet testSet remainder buffer omega j).card}
      ≤
        ∑ N ∈ testSet j,
          mu {omega | remainder omega j N < -buffer j} := by
  exact le_trans
    (measure_mono
      (trackBThresholdRemainderBadMany_subset_exists_bad
        testSet remainder buffer r j hr_pos))
    (measure_biUnion_finset_le (μ := mu) (testSet j)
      fun N => {omega | remainder omega j N < -buffer j})


noncomputable def trackBThresholdExceedanceCountReal
    (testSet : ℕ → Finset ℕ)
    (core : Omega → ℕ → ℕ → ℝ)
    (M buffer : ℕ → ℝ) (j : ℕ) (omega : Omega) : ℝ :=
  ((trackBThresholdExceedanceSet testSet core M buffer omega j).card : ℝ)



theorem trackBThresholdExceedanceSet_subset_overlapSet_of_blockFailure
    (lo hi : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (testSet : ℕ → Finset ℕ)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (omega : Omega) (j : ℕ)
    (testSet_in_block :
      ∀ N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j))
    (absorb :
      ∀ N, N ∈ testSet j →
        M j + buffer j ≤ core omega j N →
        -buffer j ≤ remainder omega j N →
        M j ≤ normSum omega N)
    (hfail : omega ∈ blockFailure lo hi M j) :
    trackBThresholdExceedanceSet testSet core M buffer omega j ⊆
      trackBThresholdOverlapSet testSet core remainder M buffer omega j := by
  intro N hN
  rw [mem_trackBThresholdExceedanceSet] at hN
  rcases hN with ⟨hNtest, hcore⟩
  rw [mem_trackBThresholdOverlapSet]
  refine ⟨hNtest, hcore, ?_⟩
  by_contra hrem_not_bad
  have hrem : -buffer j ≤ remainder omega j N := not_lt.mp hrem_not_bad
  have hsucc : blockSuccess lo hi M omega j := by
    refine ⟨N, testSet_in_block N hNtest, ?_⟩
    exact absorb N hNtest hcore hrem
  exact hfail hsucc


theorem blockFailure_subset_trackBThreshold_good_compl_union_few_union_overlapMany
    (lo hi : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (testSet : ℕ → Finset ℕ) (good : ℕ → Set Omega)
    (core remainder : Omega → ℕ → ℕ → ℝ)
    (r : ℕ → ℕ) (j : ℕ)
    (testSet_in_block :
      ∀ N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j))
    (absorb :
      ∀ omega N, N ∈ testSet j →
        M j + buffer j ≤ core omega j N →
        -buffer j ≤ remainder omega j N →
        M j ≤ normSum omega N) :
    blockFailure lo hi M j ⊆
      (good j)ᶜ ∪
        ((good j ∩
            trackBThresholdFewExceedances testSet core M buffer r j) ∪
          trackBThresholdOverlapMany testSet core remainder M buffer r j) := by
  intro omega hfail
  by_cases hgood : omega ∈ good j
  · by_cases hfew :
      omega ∈ trackBThresholdFewExceedances testSet core M buffer r j
    · exact Or.inr (Or.inl ⟨hgood, hfew⟩)
    · right
      right
      have hnotfew :
          r j ≤
            (trackBThresholdExceedanceSet testSet core M buffer omega j).card :=
        not_lt.mp hfew
      have hcard :
          (trackBThresholdExceedanceSet testSet core M buffer omega j).card ≤
            (trackBThresholdOverlapSet testSet core remainder M buffer omega j).card :=
        Finset.card_le_card
          (trackBThresholdExceedanceSet_subset_overlapSet_of_blockFailure
            lo hi M buffer testSet core remainder omega j testSet_in_block
            (fun N hN => absorb omega N hN) hfail)
      exact le_trans hnotfew hcard
  · exact Or.inl hgood




structure TrackBThresholdAbundanceCertificate where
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
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (trackBThresholdExceedanceCountReal testSet core M buffer j omega -
            ∫ omega',
              trackBThresholdExceedanceCountReal testSet core M buffer j omega'
                ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega, trackBThresholdExceedanceCountReal testSet core M buffer j omega
          ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (trackBThresholdExceedanceCountReal testSet core M buffer j omega -
            ∫ omega',
              trackBThresholdExceedanceCountReal testSet core M buffer j omega'
                ∂mu) ^ 2 ∂mu)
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
      mu
          (trackBThresholdOverlapMany testSet core remainder M buffer r j) ≤
        failOverlap j


noncomputable def positiveBlockOmega_of_trackBThresholdAbundanceCertificate
    (h : TrackBThresholdAbundanceCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := fun j =>
    h.failGood j +
      ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2) +
      h.failOverlap j
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    let R : Omega → ℝ :=
      trackBThresholdExceedanceCountReal h.testSet h.core h.M h.buffer j
    let few : Set Omega :=
      trackBThresholdFewExceedances h.testSet h.core h.M h.buffer h.r j
    let overlap : Set Omega :=
      trackBThresholdOverlapMany h.testSet h.core h.remainder h.M h.buffer h.r j
    have hfew_subset :
        h.good j ∩ few ⊆ {omega | R omega < h.countMean j / 2} := by
      intro omega homega
      rcases homega with ⟨_, hfew⟩
      have hcard_lt :
          ((trackBThresholdExceedanceSet h.testSet h.core h.M h.buffer omega j).card : ℝ)
            < (h.r j : ℝ) :=
        Nat.cast_lt.mpr hfew
      have hRdef :
          R omega =
            ((trackBThresholdExceedanceSet h.testSet h.core h.M h.buffer omega j).card : ℝ) :=
        rfl
      change R omega < h.countMean j / 2
      rw [hRdef]
      exact lt_of_lt_of_le hcard_lt (h.r_le_half_countMean j)
    calc
      mu (blockFailure h.lo h.hi h.M j)
          ≤ mu ((h.good j)ᶜ ∪ ((h.good j ∩ few) ∪ overlap)) := by
            exact
              measure_mono
                (blockFailure_subset_trackBThreshold_good_compl_union_few_union_overlapMany
                  h.lo h.hi h.M h.buffer h.testSet h.good h.core h.remainder h.r j
                  (h.testSet_in_block j) (h.absorb · j ·))
      _ ≤ mu (h.good j)ᶜ + (mu (h.good j ∩ few) + mu overlap) := by
            calc
              mu ((h.good j)ᶜ ∪ ((h.good j ∩ few) ∪ overlap))
                  ≤ mu (h.good j)ᶜ + mu ((h.good j ∩ few) ∪ overlap) :=
                    measure_union_le (h.good j)ᶜ ((h.good j ∩ few) ∪ overlap)
              _ ≤ mu (h.good j)ᶜ + (mu (h.good j ∩ few) + mu overlap) := by
                    gcongr
                    exact measure_union_le (h.good j ∩ few) overlap
      _ ≤ h.failGood j +
            (ENNReal.ofReal
              (4 * h.countSecond j / h.countMean j ^ 2) +
              h.failOverlap j) := by
            gcongr
            · exact h.prob_good_compl j
            · calc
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
            · exact h.prob_overlap_many j
      _ = h.failGood j +
            ENNReal.ofReal
              (4 * h.countSecond j / h.countMean j ^ 2) +
            h.failOverlap j := by
            simp [add_assoc]


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPrimeBlockWindow.lean.
section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators Interval

noncomputable section

namespace Erdos
namespace Problem520















theorem harperDiagonalPrimeMainMean_eq
    {p : ℕ} (hp : 0 < p) (t : ℝ) :
    harperLinearPrimeMean p t t - harperPrimeSecondHarmonic p t =
      (p : ℝ)⁻¹ +
        Real.cos (2 * (t * Real.log (p : ℝ))) / (2 * p) -
        (1 + Real.cos (2 * (t * Real.log (p : ℝ)))) /
          ((p : ℝ) * (p + 1)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsqrt : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  unfold harperLinearPrimeMean harperPrimeSecondHarmonic harperTiltBias
  rw [Real.cos_two_mul]
  have hsqrtNe : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hpR
  field_simp [hsqrtNe]
  rw [hsqrt]
  ring

theorem sum_harperScheduledPrimeBlock_cos_sq_div
    (y j : ℕ) (t : ℝ) :
    (∑ p ∈ harperScheduledPrimeBlock y j,
        Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) =
      (1 / 2 : ℝ) *
        ((∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) +
          ∑ p ∈ harperScheduledPrimeBlock y j,
            Real.cos ((2 * t) * Real.log (p.1 : ℝ)) / p.1) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show (2 * t) * Real.log (p.1 : ℝ) =
      2 * (t * Real.log (p.1 : ℝ)) by ring,
    Real.cos_two_mul]
  ring


theorem blockVariance_le_cos_sq_sum
    (y j : ℕ) (t : ℝ) :
    harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t t ≤
      ∑ p ∈ harperScheduledPrimeBlock y j,
        Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1 := by
  unfold harperLinearBlockVariance
  apply Finset.sum_le_sum
  intro p hp
  unfold harperLinearPrimeCenteredVariance
  rw [harperPrimeCoefficient_sq (by
    have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
    omega)]
  exact mul_le_of_le_one_right (by positivity)
    (one_sub_harperTiltBias_sq_le_one p.1 t)


theorem sixtyFour_le_prime_of_mem_harperScheduledPrimeBlock
    {y j : ℕ} {p : HarperPrimeIndex y}
    (hp : p ∈ harperScheduledPrimeBlock y j) :
    64 ≤ p.1 := by
  have hexp : 6 ≤ 16 * 2 ^ j := by
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hscale : 64 ≤ harperBlockEndpoint j := by
    unfold harperBlockEndpoint
    have hmono := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
    norm_num at hmono ⊢
    exact hmono
  have hp' := (mem_harperScheduledPrimeBlock p).mp hp
  omega

theorem harperDiagonalCorrection_nonneg
    {p : ℕ} (hp : 0 < p) (t : ℝ) :
    0 ≤ (1 + Real.cos (2 * (t * Real.log (p : ℝ)))) /
      ((p : ℝ) * (p + 1)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  exact div_nonneg
    (by linarith [Real.neg_one_le_cos (2 * (t * Real.log (p : ℝ)))])
    (mul_nonneg hpR.le (by positivity))


theorem harperScheduledDiagonalMainMean_eq
    (y j : ℕ) (t : ℝ) :
    harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t t =
      (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) +
        (1 / 2 : ℝ) *
          (∑ p ∈ harperScheduledPrimeBlock y j,
            Real.cos ((2 * t) * Real.log (p.1 : ℝ)) / p.1) -
        ∑ p ∈ harperScheduledPrimeBlock y j,
          (1 + Real.cos (2 * (t * Real.log (p.1 : ℝ)))) /
            ((p.1 : ℝ) * (p.1 + 1)) := by
  unfold harperLogMainBlockMean
  calc
    (∑ p ∈ harperScheduledPrimeBlock y j,
        (harperLinearPrimeMean p.1 t t -
          harperPrimeSecondHarmonic p.1 t)) =
        ∑ p ∈ harperScheduledPrimeBlock y j,
          ((p.1 : ℝ)⁻¹ +
            Real.cos (2 * (t * Real.log (p.1 : ℝ))) / (2 * p.1) -
            (1 + Real.cos (2 * (t * Real.log (p.1 : ℝ)))) /
              ((p.1 : ℝ) * (p.1 + 1))) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact harperDiagonalPrimeMainMean_eq (by
        have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
        omega) t
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      apply congrArg₂ (· - ·) ?_ rfl
      apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro p hp
      rw [show 2 * (t * Real.log (p.1 : ℝ)) =
          (2 * t) * Real.log (p.1 : ℝ) by ring]
      ring



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeBins.lean.
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144











theorem candidate_log_floor_exp_error {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.log (⌊Real.exp u⌋₊ : ℝ) ∧
      u - Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ (⌊Real.exp u⌋₊ : ℝ)⁻¹ := by
  let A := ⌊Real.exp u⌋₊
  have hA : 1 ≤ A := by
    apply (Nat.one_le_floor_iff _).mpr
    exact Real.one_le_exp_iff.mpr hu
  have hApos : (0 : ℝ) < A := by exact_mod_cast (Nat.zero_lt_of_lt hA)
  have hfloor : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hnext : Real.exp u < (A : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
  have hlog : Real.log (A : ℝ) ≤ u := by
    simpa using Real.log_le_log hApos hfloor
  refine ⟨sub_nonneg.mpr hlog, ?_⟩
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos u) hApos)
  rw [Real.log_div (Real.exp_ne_zero u) hApos.ne', Real.log_exp] at h
  apply h.trans
  rw [sub_le_iff_le_add, div_le_iff₀ hApos]
  calc
    Real.exp u ≤ (A : ℝ) + 1 := hnext.le
    _ = ((A : ℝ)⁻¹ + 1) * A := by field_simp; ring



theorem candidate_log_floor_exp_bin_error {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) :
    |Real.log ((⌊Real.exp (u + d)⌋₊ : ℝ) / ⌊Real.exp u⌋₊) - d| ≤
      (⌊Real.exp u⌋₊ : ℝ)⁻¹ := by
  have hA : 1 ≤ ⌊Real.exp u⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hu)
  have hAB : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp (u + d)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hApos : (0 : ℝ) < ⌊Real.exp u⌋₊ := by exact_mod_cast (by omega : 0 < ⌊Real.exp u⌋₊)
  have hBpos : (0 : ℝ) < ⌊Real.exp (u + d)⌋₊ := by
    exact_mod_cast (by omega : 0 < ⌊Real.exp (u + d)⌋₊)
  have ha := candidate_log_floor_exp_error hu
  have hb := candidate_log_floor_exp_error (add_nonneg hu hd)
  have hi : (⌊Real.exp (u + d)⌋₊ : ℝ)⁻¹ ≤ (⌊Real.exp u⌋₊ : ℝ)⁻¹ :=
    inv_le_inv₀ hBpos hApos |>.mpr (by exact_mod_cast hAB)
  rw [Real.log_div hBpos.ne' hApos.ne', abs_le]
  constructor <;> linarith



theorem candidate_prime_bin_mass_error_of_theta
    {u d δ : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hδ : 0 ≤ δ)
    (herror : ∀ x ∈ Icc (⌊Real.exp u⌋₊ : ℝ) ⌊Real.exp (u + d)⌋₊,
      |Problem520.thetaError x| ≤ δ * x) :
    |Problem520.weightedPrimeReciprocalBlock ⌊Real.exp u⌋₊ ⌊Real.exp (u + d)⌋₊ - d| ≤
      4 * δ + (⌊Real.exp u⌋₊ : ℝ)⁻¹ := by
  have hA : 1 ≤ ⌊Real.exp u⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hu)
  have hAB : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp (u + d)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hinv : (⌊Real.exp u⌋₊ : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hA)
  have hround := candidate_log_floor_exp_bin_error hu hd
  have hmass := Problem520.abs_weightedPrimeReciprocalBlock_sub_log_le_of_thetaError
    hA hAB herror
  have hlog : Real.log ((⌊Real.exp (u + d)⌋₊ : ℝ) / ⌊Real.exp u⌋₊) ≤ 2 :=
    by linarith [(abs_le.mp hround).2]
  calc
    _ ≤ |Problem520.weightedPrimeReciprocalBlock ⌊Real.exp u⌋₊ ⌊Real.exp (u + d)⌋₊ -
        Real.log ((⌊Real.exp (u + d)⌋₊ : ℝ) / ⌊Real.exp u⌋₊)| +
        |Real.log ((⌊Real.exp (u + d)⌋₊ : ℝ) / ⌊Real.exp u⌋₊) - d| :=
      abs_sub_le _ _ _
    _ ≤ 4 * δ + (⌊Real.exp u⌋₊ : ℝ)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left hlog hδ]



theorem exists_candidate_prime_bin_mass_error :
    ∃ c > 0, ∃ C > 0, ∃ U : ℝ, 2 ≤ U ∧
      ∀ u ≥ U, ∀ d ∈ Icc (0 : ℝ) 1,
        |Problem520.weightedPrimeReciprocalBlock ⌊Real.exp u⌋₊ ⌊Real.exp (u + d)⌋₊ - d| ≤
          4 * (C * Real.exp (-c * (u / 2) ^ ((1 : ℝ) / 10)) +
            2 * (u + 1) * Real.exp (-u / 4)) + 2 * Real.exp (-u) := by
  obtain ⟨c, hc, C, hC, X₀, hX₀, htheta⟩ := Problem520.exists_mediumThetaError
  refine ⟨c, hc, C, hC, max 2 (Real.log (X₀ + 1)), le_max_left _ _, ?_⟩
  intro u hu d hd
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 ≤ u := by linarith
  let A := ⌊Real.exp u⌋₊
  let B := ⌊Real.exp (u + d)⌋₊
  have hA1 : 1 ≤ A := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hu0)
  have hApos : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hd.1]))
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hfloor : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hnext : Real.exp u < (A : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
  have hXA : X₀ ≤ (A : ℝ) := by
    have huX : Real.log (X₀ + 1) ≤ u := (le_max_right _ _).trans hu
    have he := Real.exp_le_exp.mpr huX
    rw [Real.exp_log (by linarith : 0 < X₀ + 1)] at he
    linarith
  have hA2 : 2 ≤ A := by exact_mod_cast hX₀.trans hXA
  have hlogA : u / 2 ≤ Real.log (A : ℝ) := by
    have he := (candidate_log_floor_exp_error hu0).2
    have hi : (A : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hA1)
    change u - Real.log (A : ℝ) ≤ (A : ℝ)⁻¹ at he
    linarith [he]
  have hlogB : Real.log (B : ℝ) ≤ u + 1 := by
    have he := Real.log_le_log hBpos (Nat.floor_le (Real.exp_pos (u + d)).le)
    rw [Real.log_exp] at he
    linarith [hd.2]
  have hlogB0 : 0 ≤ Real.log (B : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hA1.trans hAB))
  have hsqrt : Real.exp (u / 4) ≤ Real.sqrt A := by
    have he : u / 4 ≤ Real.log (Real.sqrt A) := by
      rw [Real.log_sqrt hApos.le]
      linarith
    simpa only [Real.exp_log (Real.sqrt_pos.mpr hApos)] using Real.exp_le_exp.mpr he
  have hdelta : Problem520.mediumThetaBlockDelta c C A B ≤
      C * Real.exp (-c * (u / 2) ^ ((1 : ℝ) / 10)) +
        2 * (u + 1) * Real.exp (-u / 4) := by
    unfold Problem520.mediumThetaBlockDelta
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (by linarith : -c ≤ 0)
      exact Real.rpow_le_rpow (by linarith) hlogA (by norm_num)
    · rw [show -u / 4 = -(u / 4) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) (by linarith) (Real.exp_pos _) hsqrt
  have hδpos : 0 ≤ Problem520.mediumThetaBlockDelta c C A B := by
    unfold Problem520.mediumThetaBlockDelta
    positivity
  have hm := candidate_prime_bin_mass_error_of_theta hu0 hd.1 hd.2 hδpos
    (fun x hx => Problem520.thetaError_le_mediumThetaBlockDelta hc hC.le htheta
      hA2 hAB hXA hx)
  have hinv : (A : ℝ)⁻¹ ≤ 2 * Real.exp (-u) := by
    rw [Real.exp_neg]
    have he : Real.exp u ≤ 2 * (A : ℝ) := by
      have hone : (1 : ℝ) ≤ A := by exact_mod_cast hA1
      linarith
    calc
      (A : ℝ)⁻¹ = 1 / (A : ℝ) := (one_div _).symm
      _ ≤ 2 / Real.exp u := (div_le_div_iff₀ hApos (Real.exp_pos u)).mpr (by simpa using he)
      _ = _ := by ring
  exact hm.trans (by linarith)




theorem candidate_tendsto_rpow_mul_exp_rpow_sub
    (q : ℝ) {ν a c : ℝ} (ha : 0 < a) (hν : ν < a) (hc : 0 < c) :
    Tendsto (fun T : ℝ => T ^ q * Real.exp (T ^ ν - c * T ^ a)) atTop (𝓝 0) := by
  have hratio : Tendsto (fun T : ℝ => T ^ ν / T ^ a) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop (sub_pos.mpr hν)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [neg_sub, Real.rpow_sub hT]
  have hsmall : ∀ᶠ T : ℝ in atTop, T ^ ν ≤ (c / 2) * T ^ a := by
    filter_upwards [(tendsto_order.mp hratio).2 (c / 2) (by positivity),
      eventually_gt_atTop (0 : ℝ)] with T hT hTpos
    have he := (div_lt_iff₀ (Real.rpow_pos_of_pos hTpos a)).mp hT
    exact he.le
  have hmain : Tendsto (fun T : ℝ => T ^ q * Real.exp (-(c / 2) * T ^ a))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (q / a) (c / 2) (by positivity)).comp (tendsto_rpow_atTop ha)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul hT.le, mul_div_cancel₀ q ha.ne']
  apply squeeze_zero' _ _ hmain
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (Real.rpow_nonneg hT q) (Real.exp_pos _).le
  · filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with T hT hTpos
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hTpos q)
    apply Real.exp_le_exp.mpr
    linarith


noncomputable def candidatePrimeBinError (c C β T : ℝ) : ℝ :=
  4 * (C * Real.exp (-c * (T / 2) ^ ((1 : ℝ) / 10)) +
    2 * (β * T + 1) * Real.exp (-T / 4)) + 2 * Real.exp (-T)



theorem exists_candidate_prime_bin_uniform_error :
    ∃ c > 0, ∃ C > 0, ∃ U : ℝ, 2 ≤ U ∧
      ∀ β T : ℝ, U ≤ T → ∀ u ∈ Icc T (β * T), ∀ d ∈ Icc (0 : ℝ) 1,
        |Problem520.weightedPrimeReciprocalBlock ⌊Real.exp u⌋₊ ⌊Real.exp (u + d)⌋₊ - d| ≤
          candidatePrimeBinError c C β T := by
  obtain ⟨c, hc, C, hC, U, hU, hmass⟩ := exists_candidate_prime_bin_mass_error
  refine ⟨c, hc, C, hC, U, hU, ?_⟩
  intro β T hT u hu d hd
  apply (hmass u (hT.trans hu.1) d hd).trans
  have hT0 : 0 ≤ T := by linarith
  have hu0 : 0 ≤ u := hT0.trans hu.1
  have hp : (T / 2) ^ ((1 : ℝ) / 10) ≤ (u / 2) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow (by positivity) (by linarith [hu.1]) (by norm_num)
  have he : C * Real.exp (-c * (u / 2) ^ ((1 : ℝ) / 10)) ≤
      C * Real.exp (-c * (T / 2) ^ ((1 : ℝ) / 10)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hp (by linarith)
  have he2 : 2 * (u + 1) * Real.exp (-u / 4) ≤
      2 * (β * T + 1) * Real.exp (-T / 4) := by
    apply mul_le_mul
    · linarith [hu.2]
    · exact Real.exp_le_exp.mpr (by linarith [hu.1])
    · exact (Real.exp_pos _).le
    · linarith [hu.2]
  have he3 : Real.exp (-u) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith [hu.1])
  unfold candidatePrimeBinError
  linarith



theorem candidate_tendsto_prime_bin_relative_error
    (q C β : ℝ) {c ν : ℝ} (hc : 0 < c) (hν : ν < 1 / 10) :
    Tendsto (fun T : ℝ => T ^ q * candidatePrimeBinError c C β T /
      Real.exp (-(T ^ ν))) atTop (𝓝 0) := by
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have hfirst := candidate_tendsto_rpow_mul_exp_rpow_sub q ha hν
    (show 0 < c / (2 : ℝ) ^ ((1 : ℝ) / 10) by positivity)
  have hν1 : ν < 1 := by linarith
  have hsecond := candidate_tendsto_rpow_mul_exp_rpow_sub q zero_lt_one hν1
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hsecond' := candidate_tendsto_rpow_mul_exp_rpow_sub (q + 1) zero_lt_one hν1
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hthird := candidate_tendsto_rpow_mul_exp_rpow_sub q zero_lt_one hν1 zero_lt_one
  have h := ((hfirst.const_mul (4 * C)).add
    ((hsecond'.const_mul (8 * β)).add (hsecond.const_mul 8))).add (hthird.const_mul 2)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  unfold candidatePrimeBinError
  rw [Real.div_rpow hT.le (by norm_num)]
  simp only [Real.rpow_one, one_mul, Real.rpow_add hT, Real.exp_sub,
    Real.exp_neg, div_eq_mul_inv]
  simp only [neg_mul, Real.exp_neg, inv_inv]
  rw [show c * (T ^ (10 : ℝ)⁻¹ * ((2 : ℝ) ^ (10 : ℝ)⁻¹)⁻¹) =
    c * ((2 : ℝ) ^ (10 : ℝ)⁻¹)⁻¹ * T ^ (10 : ℝ)⁻¹ by ring,
    show T * (4 : ℝ)⁻¹ = (4 : ℝ)⁻¹ * T by ring]
  ring




theorem candidate_eventually_log_prime_bin_relative_error
    (β q : ℝ) {ν : ℝ} (hν : ν < 1 / 10) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc T (β * T),
      T ^ q * |Problem520.weightedPrimeReciprocalBlock
          ⌊Real.exp u⌋₊ ⌊Real.exp (u + Real.exp (-(T ^ ν)))⌋₊ /
            Real.exp (-(T ^ ν)) - 1| < ε := by
  obtain ⟨c, hc, C, _, U, _, hmass⟩ := exists_candidate_prime_bin_uniform_error
  have herr := candidate_tendsto_prime_bin_relative_error q C β hc hν
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (0 : ℝ),
    (tendsto_order.mp herr).2 ε hε] with T hTU hT hsmall u hu
  let δ := Real.exp (-(T ^ ν))
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hT.le ν))
  have hm := hmass β T hTU u hu δ ⟨hδ.le, hδ1⟩
  have heq : |Problem520.weightedPrimeReciprocalBlock
      ⌊Real.exp u⌋₊ ⌊Real.exp (u + δ)⌋₊ / δ - 1| =
      |Problem520.weightedPrimeReciprocalBlock
        ⌊Real.exp u⌋₊ ⌊Real.exp (u + δ)⌋₊ - δ| / δ := by
    calc
      _ = |(Problem520.weightedPrimeReciprocalBlock
          ⌊Real.exp u⌋₊ ⌊Real.exp (u + δ)⌋₊ - δ) / δ| := by
        rw [sub_div, div_self hδ.ne']
      _ = _ := by rw [abs_div, abs_of_pos hδ]
  change T ^ q * |Problem520.weightedPrimeReciprocalBlock
      ⌊Real.exp u⌋₊ ⌊Real.exp (u + δ)⌋₊ / δ - 1| < ε
  rw [heq]
  calc
    _ ≤ T ^ q * (candidatePrimeBinError c C β T / δ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hδ.le) (Real.rpow_nonneg hT.le q)
    _ < ε := by simpa only [mul_div_assoc] using hsmall

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperBlockGaussian.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem520
















theorem norm_prod_sub_prod_le_sum_norm_sub
    {ι : Type*} (S : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ S, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤
      ∑ i ∈ S, ‖f i - g i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hfa : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a S)
      have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a S)
      have hfS : ∀ i ∈ S, ‖f i‖ ≤ 1 := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hgS : ∀ i ∈ S, ‖g i‖ ≤ 1 := by
        intro i hi
        exact hg i (Finset.mem_insert_of_mem hi)
      have hprodF : ‖∏ i ∈ S, f i‖ ≤ 1 := by
        rw [Complex.norm_prod]
        exact Finset.prod_le_one₀
          (fun i hi ↦ norm_nonneg (f i)) hfS
      have htail := ih hfS hgS
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Finset.sum_insert ha]
      calc
        ‖f a * (∏ i ∈ S, f i) - g a * ∏ i ∈ S, g i‖ =
            ‖(f a - g a) * (∏ i ∈ S, f i) +
              g a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)‖ := by
          congr 1
          ring
        _ ≤ ‖f a - g a‖ * ‖∏ i ∈ S, f i‖ +
              ‖g a‖ * ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ := by
          exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
        _ ≤ ‖f a - g a‖ * 1 + 1 *
              (∑ i ∈ S, ‖f i - g i‖) := by
          gcongr
        _ = ‖f a - g a‖ + ∑ i ∈ S, ‖f i - g i‖ := by ring



theorem norm_one_sub_sub_exp_neg_le_sq
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ‖((1 : ℂ) - (q : ℂ)) - Complex.exp (-(q : ℂ))‖ ≤ q ^ 2 := by
  have hnorm : ‖-(q : ℂ)‖ ≤ 1 := by
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hq0]
    exact hq1
  have hExp := Complex.norm_exp_sub_one_sub_id_le hnorm
  calc
    ‖((1 : ℂ) - (q : ℂ)) - Complex.exp (-(q : ℂ))‖ =
        ‖Complex.exp (-(q : ℂ)) - 1 - (-(q : ℂ))‖ := by
      rw [← norm_neg]
      congr 1
      ring
    _ ≤ ‖-(q : ℂ)‖ ^ 2 := hExp
    _ = q ^ 2 := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]




noncomputable def harperPrimeGaussianQuadratic
    (p : ℕ) (t u v : ℝ) : ℝ :=
  v ^ 2 * harperCenteredLinearPrimeVariance p t u / 2

theorem harperCenteredLinearPrimeVariance_nonneg
    (p : ℕ) (t u : ℝ) :
    0 ≤ harperCenteredLinearPrimeVariance p t u := by
  rw [← integral_harperCenteredLinearPrimeIncrement_sq]
  exact integral_nonneg fun b ↦ sq_nonneg _

theorem harperPrimeGaussianQuadratic_nonneg
    (p : ℕ) (t u v : ℝ) :
    0 ≤ harperPrimeGaussianQuadratic p t u v := by
  unfold harperPrimeGaussianQuadratic
  exact div_nonneg
    (mul_nonneg (sq_nonneg v)
      (harperCenteredLinearPrimeVariance_nonneg p t u))
    (by norm_num)



theorem sum_harperPrimeGaussianQuadratic
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u v : ℝ) :
    (∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v) =
      v ^ 2 * harperLinearBlockVariance y S t u / 2 := by
  unfold harperPrimeGaussianQuadratic harperLinearBlockVariance
    harperLinearPrimeCenteredVariance harperCenteredLinearPrimeVariance
  rw [← Finset.sum_div, ← Finset.mul_sum]


theorem norm_harperTiltedLinearPrimeCharacteristic_le_one
    (p : ℕ) (t u v : ℝ) :
    ‖harperTiltedLinearPrimeCharacteristic p t u v‖ ≤ 1 := by
  unfold harperTiltedLinearPrimeCharacteristic
  calc
    ‖∫ b, Complex.exp (harperCharacteristicExponent p t u v b)
        ∂harperTiltedCoin p t‖ ≤
        ∫ b, ‖Complex.exp (harperCharacteristicExponent p t u v b)‖
          ∂harperTiltedCoin p t :=
      norm_integral_le_integral_norm _
    _ = ∫ _b : Bool, (1 : ℝ) ∂harperTiltedCoin p t := by
      apply integral_congr_ae
      exact ae_of_all _ fun b ↦ by
        unfold harperCharacteristicExponent
        change ‖Complex.exp
          (((v * harperCenteredLinearPrimeIncrement p t u b : ℝ) : ℂ) *
            Complex.I)‖ = 1
        exact Complex.norm_exp_ofReal_mul_I _
    _ = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem norm_one_sub_harperPrimeGaussianQuadratic_le_one
    {p : ℕ} {t u v : ℝ}
    (hq : harperPrimeGaussianQuadratic p t u v ≤ 1) :
    ‖(1 : ℂ) - (harperPrimeGaussianQuadratic p t u v : ℂ)‖ ≤ 1 := by
  have hq0 := harperPrimeGaussianQuadratic_nonneg p t u v
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq)]
  linarith

theorem norm_exp_neg_harperPrimeGaussianQuadratic_le_one
    (p : ℕ) (t u v : ℝ) :
    ‖Complex.exp (-(harperPrimeGaussianQuadratic p t u v : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.ofReal_re]
  exact Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (harperPrimeGaussianQuadratic_nonneg p t u v))



theorem prod_exp_neg_harperPrimeGaussianQuadratic
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u v : ℝ) :
    (∏ p ∈ S,
        Complex.exp (-(harperPrimeGaussianQuadratic p.1 t u v : ℂ))) =
      Complex.exp
        (-((v ^ 2 * harperLinearBlockVariance y S t u / 2 : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum]
  congr 1
  rw [← sum_harperPrimeGaussianQuadratic y S t u v]
  push_cast
  rw [Finset.sum_neg_distrib]






theorem norm_harperTiltedLinearPrimeBlockCharacteristic_sub_gaussian_le
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (h4 : ∀ p ∈ S, 4 ≤ p.1)
    (t u v : ℝ)
    (hsmall : ∀ p ∈ S,
      |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1)
    (hquad : ∀ p ∈ S,
      harperPrimeGaussianQuadratic p.1 t u v ≤ 1 / 2) :
    ‖harperTiltedLinearPrimeBlockCharacteristic y S t u v -
        Complex.exp
          (-((v ^ 2 * harperLinearBlockVariance y S t u / 2 : ℝ) : ℂ))‖ ≤
      (∑ p ∈ S,
        8 * |v| ^ 3 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) +
      ∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v ^ 2 := by
  let phi : HarperPrimeIndex y → ℂ :=
    fun p ↦ harperTiltedLinearPrimeCharacteristic p.1 t u v
  let linearGaussian : HarperPrimeIndex y → ℂ :=
    fun p ↦ (1 : ℂ) - (harperPrimeGaussianQuadratic p.1 t u v : ℂ)
  let exactGaussian : HarperPrimeIndex y → ℂ :=
    fun p ↦ Complex.exp (-(harperPrimeGaussianQuadratic p.1 t u v : ℂ))
  have hphi : ∀ p ∈ S, ‖phi p‖ ≤ 1 := by
    intro p hp
    exact norm_harperTiltedLinearPrimeCharacteristic_le_one p.1 t u v
  have hlinear : ∀ p ∈ S, ‖linearGaussian p‖ ≤ 1 := by
    intro p hp
    apply norm_one_sub_harperPrimeGaussianQuadratic_le_one
    linarith [hquad p hp]
  have hexact : ∀ p ∈ S, ‖exactGaussian p‖ ≤ 1 := by
    intro p hp
    exact norm_exp_neg_harperPrimeGaussianQuadratic_le_one p.1 t u v
  have hfirst := norm_prod_sub_prod_le_sum_norm_sub S phi linearGaussian
    hphi hlinear
  have hsecond := norm_prod_sub_prod_le_sum_norm_sub S linearGaussian exactGaussian
    hlinear hexact
  have hfirstBound :
      ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, linearGaussian p‖ ≤
        ∑ p ∈ S,
          8 * |v| ^ 3 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3 := by
    exact hfirst.trans (Finset.sum_le_sum fun p hp ↦ by
      simpa only [phi, linearGaussian, harperPrimeGaussianQuadratic] using
        norm_harperTiltedLinearPrimeCharacteristic_sub_quadratic_le
          (h4 p hp) t u v (hsmall p hp))
  have hsecondBound :
      ‖(∏ p ∈ S, linearGaussian p) - ∏ p ∈ S, exactGaussian p‖ ≤
        ∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v ^ 2 := by
    exact hsecond.trans (Finset.sum_le_sum fun p hp ↦ by
      simpa only [linearGaussian, exactGaussian] using
        norm_one_sub_sub_exp_neg_le_sq
          (harperPrimeGaussianQuadratic_nonneg p.1 t u v)
          (by linarith [hquad p hp] :
            harperPrimeGaussianQuadratic p.1 t u v ≤ 1))
  rw [harperTiltedLinearPrimeBlockCharacteristic_eq_prod,
    ← prod_exp_neg_harperPrimeGaussianQuadratic y S t u v]
  calc
    ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, exactGaussian p‖ ≤
        ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, linearGaussian p‖ +
          ‖(∏ p ∈ S, linearGaussian p) - ∏ p ∈ S, exactGaussian p‖ := by
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ p ∈ S,
          8 * |v| ^ 3 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) +
        ∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v ^ 2 :=
      (add_le_add) hfirstBound hsecondBound



theorem sum_characteristicCubic_eq_blockCubicRemainder
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (v : ℝ) :
    (∑ p ∈ S, 8 * |v| ^ 3 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) =
      12 * |v| ^ 3 * harperBlockCubicRemainder y S := by
  unfold harperBlockCubicRemainder
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring



theorem norm_harperScheduledBlockCharacteristic_sub_gaussian_le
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
      16 * |v| ^ 3 *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ +
        ∑ p ∈ harperScheduledPrimeBlock y j,
          harperPrimeGaussianQuadratic p.1 t u v ^ 2 := by
  let S := harperScheduledPrimeBlock y j
  have hgeneral :=
    norm_harperTiltedLinearPrimeBlockCharacteristic_sub_gaussian_le
      y S (fun p hp ↦ four_le_prime_of_mem_harperScheduledPrimeBlock hp)
      t u v hsmall hquad
  rw [sum_characteristicCubic_eq_blockCubicRemainder] at hgeneral
  have hcubic := harperBlockCubicRemainder_scheduled_le y j
  calc
    ‖harperTiltedLinearPrimeBlockCharacteristic y S t u v -
        Complex.exp
          (-((v ^ 2 * harperLinearBlockVariance y S t u / 2 : ℝ) : ℂ))‖ ≤
        12 * |v| ^ 3 * harperBlockCubicRemainder y S +
          ∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v ^ 2 := hgeneral
    _ ≤ 12 * |v| ^ 3 *
          ((4 / 3 : ℝ) *
            (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) +
          ∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v ^ 2 := by
      gcongr
    _ = 16 * |v| ^ 3 *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ +
          ∑ p ∈ S, harperPrimeGaussianQuadratic p.1 t u v ^ 2 := by ring

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperEconomicalTruncation.lean.
section

namespace Erdos
namespace Problem520













def harperEconomicalVerticalTruncation (y : ℕ) : ℕ :=
  harperAvailableLogScale y / 8



theorem harper_self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hone : 1 ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      omega

theorem harper_clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  exact Nat.clog_le_of_le_pow (harper_self_le_two_pow n)




theorem harperEconomical_shellShift_le_quarter
    {y J shell : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    J + Nat.clog 2 (shell + 2) ≤ harperAvailableLogScale y / 4 := by
  let A := harperAvailableLogScale y
  have hclog : Nat.clog 2 (shell + 2) ≤ shell + 2 :=
    harper_clog_two_le_self (shell + 2)
  have hshell' : shell < A / 8 := by
    simpa only [A, harperEconomicalVerticalTruncation] using hshell
  have hlarge' : 8 * (J + 2) ≤ A := by simpa only [A] using hlarge
  omega



theorem harperEconomical_shellShift_le_half
    {y J shell : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    J + Nat.clog 2 (shell + 2) ≤ harperAvailableLogScale y / 2 := by
  have hquarter := harperEconomical_shellShift_le_quarter hlarge hshell
  omega


theorem harperEconomical_shell_room
    {y J shell : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    J + Nat.clog 2 (shell + 2) + 5 ≤ harperAvailableLogScale y := by
  have hquarter := harperEconomical_shellShift_le_quarter hlarge hshell
  have hA : 16 ≤ harperAvailableLogScale y := by
    have hJ : 16 ≤ 8 * (J + 2) := by omega
    omega
  omega



def harperEconomicalShellStart (J shell : ℕ) : ℕ :=
  harperEconomicalStart J (Nat.clog 2 (shell + 2))


def harperEconomicalShellPathLength (y J shell : ℕ) : ℕ :=
  harperEconomicalPathLength y J (Nat.clog 2 (shell + 2))

theorem harperEconomicalShellPathLength_pos
    {y J shell : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    0 < harperEconomicalShellPathLength y J shell := by
  exact harperEconomicalPathLength_pos
    (harperEconomical_shell_room hlarge hshell)


theorem harperBlockEndpoint_economicalShellStart_add_path_le
    {y J shell : ℕ} (hy : y ≠ 0)
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    harperBlockEndpoint
        (harperEconomicalShellStart J shell +
          harperEconomicalShellPathLength y J shell) ≤ y := by
  unfold harperEconomicalShellStart harperEconomicalShellPathLength
  apply harperBlockEndpoint_economicalStart_add_le hy
  · have hroom := harperEconomical_shell_room hlarge hshell
    unfold harperEconomicalStart
    omega
  · exact le_rfl



theorem one_add_logLogNat_le_two_mul_economicalShellPathLength_add_ten
    {y J shell : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hshell : shell < harperEconomicalVerticalTruncation y) :
    1 + logLogNat y ≤
      2 * (harperEconomicalShellPathLength y J shell : ℝ) + 10 := by
  unfold harperEconomicalShellPathLength
  apply one_add_logLogNat_le_two_mul_economicalPathLength_add_ten
  · have hroom := harperEconomical_shell_room hlarge hshell
    omega
  · exact harperEconomical_shellShift_le_half hlarge hshell





def harperEconomicalCentralDepth (y : ℕ) : ℕ :=
  harperAvailableLogScale y / 8

def harperEconomicalCentralStart (J depth : ℕ) : ℕ :=
  harperEconomicalStart J depth

def harperEconomicalCentralPathLength (y J depth : ℕ) : ℕ :=
  harperEconomicalPathLength y J depth

theorem harperEconomical_centralShift_le_half
    {y J depth : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hdepth : depth < harperEconomicalCentralDepth y) :
    J + depth ≤ harperAvailableLogScale y / 2 := by
  unfold harperEconomicalCentralDepth at hdepth
  omega

theorem harperEconomical_central_room
    {y J depth : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hdepth : depth < harperEconomicalCentralDepth y) :
    J + depth + 5 ≤ harperAvailableLogScale y := by
  unfold harperEconomicalCentralDepth at hdepth
  omega

theorem harperEconomicalCentralPathLength_pos
    {y J depth : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hdepth : depth < harperEconomicalCentralDepth y) :
    0 < harperEconomicalCentralPathLength y J depth := by
  exact harperEconomicalPathLength_pos
    (harperEconomical_central_room hlarge hdepth)

theorem harperBlockEndpoint_economicalCentralStart_add_path_le
    {y J depth : ℕ} (hy : y ≠ 0)
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hdepth : depth < harperEconomicalCentralDepth y) :
    harperBlockEndpoint
        (harperEconomicalCentralStart J depth +
          harperEconomicalCentralPathLength y J depth) ≤ y := by
  unfold harperEconomicalCentralStart harperEconomicalCentralPathLength
  apply harperBlockEndpoint_economicalStart_add_le hy
  · have hroom := harperEconomical_central_room hlarge hdepth
    unfold harperEconomicalStart
    omega
  · exact le_rfl

theorem one_add_logLogNat_le_two_mul_economicalCentralPathLength_add_ten
    {y J depth : ℕ}
    (hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y)
    (hdepth : depth < harperEconomicalCentralDepth y) :
    1 + logLogNat y ≤
      2 * (harperEconomicalCentralPathLength y J depth : ℝ) + 10 := by
  unfold harperEconomicalCentralPathLength
  apply one_add_logLogNat_le_two_mul_economicalPathLength_add_ten
  · have hroom := harperEconomical_central_room hlarge hdepth
    omega
  · exact harperEconomical_centralShift_le_half hlarge hdepth

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperParsevalTail.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520











noncomputable def harperEulerDensityUniformBound (y : ℕ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow,
    (1 + (p : ℝ)⁻¹ + 2 / Real.sqrt (p : ℝ))

theorem measurable_harperEulerFactor_joint (p : ℕ) :
    Measurable (fun w : ℝ × Omega ↦ harperEulerFactor w.2 p w.1) := by
  unfold harperEulerFactor
  have heps : Measurable (fun w : ℝ × Omega ↦ ε w.2 p) :=
    (measurable_ε p).comp measurable_snd
  exact ((measurable_const.add
      ((heps.mul (Real.measurable_cos.comp
        (measurable_fst.mul measurable_const))).div measurable_const)).pow_const 2).add
    (((heps.mul (Real.measurable_sin.comp
      (measurable_fst.mul measurable_const))).div measurable_const).pow_const 2)

theorem measurable_harperEulerDensity_joint (y : ℕ) :
    Measurable (fun w : ℝ × Omega ↦ harperEulerDensity y w.2 w.1) := by
  unfold harperEulerDensity
  exact Finset.measurable_fun_prod _ fun p _ ↦
    measurable_harperEulerFactor_joint p

theorem harperEulerFactor_le_uniformFactor
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    harperEulerFactor omega p t ≤
      1 + (p : ℝ)⁻¹ + 2 / Real.sqrt (p : ℝ) := by
  rw [harperEulerFactor_eq omega hp]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrt : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hpR
  have hprod :
      ε omega p * Real.cos (t * Real.log (p : ℝ)) ≤ 1 := by
    calc
      ε omega p * Real.cos (t * Real.log (p : ℝ)) ≤
          |ε omega p * Real.cos (t * Real.log (p : ℝ))| :=
        le_abs_self _
      _ = |Real.cos (t * Real.log (p : ℝ))| := by
        rw [abs_mul, abs_ε, one_mul]
      _ ≤ 1 := Real.abs_cos_le_one _
  have hdiv :
      2 * ε omega p * Real.cos (t * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ) ≤
        2 / Real.sqrt (p : ℝ) :=
    (div_le_div_iff_of_pos_right hsqrt).2 (by nlinarith)
  linarith

theorem harperEulerDensity_le_uniformBound
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperEulerDensity y omega t ≤ harperEulerDensityUniformBound y := by
  classical
  unfold harperEulerDensity harperEulerDensityUniformBound
  apply Finset.prod_le_prod₀
  · intro p hp
    exact harperEulerFactor_nonneg omega p t
  · intro p hp
    exact harperEulerFactor_le_uniformFactor omega
      (Nat.Prime.pos (Nat.prime_of_mem_primesBelow hp)) t

theorem harperEulerDensityUniformBound_nonneg (y : ℕ) :
    0 ≤ harperEulerDensityUniformBound y := by
  classical
  unfold harperEulerDensityUniformBound
  apply Finset.prod_nonneg
  intro p hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  positivity


theorem integrable_one_div_harperCauchyKernel :
    Integrable (fun t : ℝ ↦ 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) := by
  have heq :
      (fun t : ℝ ↦ 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) =
        fun t : ℝ ↦ 1 / ((1 / 4 : ℝ) + t ^ 2) := by
    funext t
    norm_num
  rw [heq]
  have h := integrable_harperEulerDensity_div_cauchyKernel 0 (fun _ ↦ false)
  have hempty : (0 + 1).primesBelow = ∅ := by
    ext p
    constructor
    · intro hp
      have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
      have hplt := Nat.lt_of_mem_primesBelow hp
      omega
    · intro hp
      simp at hp
  simpa [harperEulerDensity, hempty] using h


noncomputable def harperEulerTailMass
    (y M : ℕ) (omega : Omega) : ℝ :=
  ∫ t in harperEulerTailSet M,
    harperEulerDensity y omega t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)

theorem harperEulerTailRemainder_eq_tailMass_div
    (y M : ℕ) (omega : Omega) :
    harperEulerTailRemainder y M omega =
      harperEulerTailMass y M omega / Real.log (y : ℝ) := by
  rfl

theorem measurable_harperEulerDensity_div_cauchyKernel_joint (y : ℕ) :
    Measurable (fun w : ℝ × Omega ↦
      harperEulerDensity y w.2 w.1 /
        ((1 / 2 : ℝ) ^ 2 + w.1 ^ 2)) := by
  exact (measurable_harperEulerDensity_joint y).div
    (measurable_const.add (measurable_fst.pow_const 2))



theorem integrable_harperEulerDensity_div_cauchyKernel_prod_tail
    (y M : ℕ) :
    Integrable
      (fun w : ℝ × Omega ↦
        harperEulerDensity y w.2 w.1 /
          ((1 / 2 : ℝ) ^ 2 + w.1 ^ 2))
      ((volume.restrict (harperEulerTailSet M)).prod μ) := by
  let ν : Measure ℝ := volume.restrict (harperEulerTailSet M)
  let k : ℝ → ℝ := fun t ↦ 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)
  let B : ℝ := harperEulerDensityUniformBound y
  let F : ℝ × Omega → ℝ := fun w ↦
    harperEulerDensity y w.2 w.1 /
      ((1 / 2 : ℝ) ^ 2 + w.1 ^ 2)
  have hk : Integrable k ν := by
    exact integrable_one_div_harperCauchyKernel.integrableOn
  have hmajor : Integrable
      (fun w : ℝ × Omega ↦ (B * k w.1) * (1 : ℝ)) (ν.prod μ) :=
    (hk.const_mul B).mul_prod (integrable_const (1 : ℝ))
  apply hmajor.mono'
    (measurable_harperEulerDensity_div_cauchyKernel_joint y).aestronglyMeasurable
  exact ae_of_all _ fun w ↦ by
    have hden : 0 < (1 / 2 : ℝ) ^ 2 + w.1 ^ 2 := by positivity
    have hquot :
        harperEulerDensity y w.2 w.1 /
              ((1 / 2 : ℝ) ^ 2 + w.1 ^ 2) ≤
            harperEulerDensityUniformBound y /
              ((1 / 2 : ℝ) ^ 2 + w.1 ^ 2) :=
      (div_le_div_iff_of_pos_right hden).2
        (harperEulerDensity_le_uniformBound y w.2 w.1)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (harperEulerDensity_nonneg y w.2 w.1) hden.le)]
    simpa only [F, B, k, mul_one, one_mul, div_eq_mul_inv] using hquot

theorem integrable_harperEulerTailMass (y M : ℕ) :
    Integrable (harperEulerTailMass y M) μ := by
  let ν : Measure ℝ := volume.restrict (harperEulerTailSet M)
  let F : ℝ × Omega → ℝ := fun w ↦
    harperEulerDensity y w.2 w.1 /
      ((1 / 2 : ℝ) ^ 2 + w.1 ^ 2)
  have hF : Integrable F (ν.prod μ) := by
    simpa only [ν, F] using
      integrable_harperEulerDensity_div_cauchyKernel_prod_tail y M
  exact hF.integral_prod_right




theorem integral_harperEulerTailMass (y M : ℕ) :
    (∫ omega, harperEulerTailMass y M omega ∂μ) =
      primeEnergyNormalizer y *
        ∫ t in harperEulerTailSet M,
          1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  let ν : Measure ℝ := volume.restrict (harperEulerTailSet M)
  let F : ℝ × Omega → ℝ := fun w ↦
    harperEulerDensity y w.2 w.1 /
      ((1 / 2 : ℝ) ^ 2 + w.1 ^ 2)
  have hF : Integrable F (ν.prod μ) := by
    simpa only [ν, F] using
      integrable_harperEulerDensity_div_cauchyKernel_prod_tail y M
  calc
    (∫ omega, harperEulerTailMass y M omega ∂μ) =
        ∫ omega, ∫ t, F (t, omega) ∂ν ∂μ := by
      rfl
    _ = ∫ w, F w ∂ν.prod μ :=
      (integral_prod_symm F hF).symm
    _ = ∫ t, ∫ omega, F (t, omega) ∂μ ∂ν :=
      integral_prod F hF
    _ = ∫ t,
        primeEnergyNormalizer y /
          ((1 / 2 : ℝ) ^ 2 + t ^ 2) ∂ν := by
      apply integral_congr_ae
      exact ae_of_all ν fun t ↦ by
        simp only [F]
        rw [integral_div, integral_harperEulerDensity]
    _ = primeEnergyNormalizer y *
        ∫ t in harperEulerTailSet M,
          1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
      change (∫ t,
          primeEnergyNormalizer y /
            ((1 / 2 : ℝ) ^ 2 + t ^ 2) ∂ν) =
        primeEnergyNormalizer y *
          ∫ t, 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) ∂ν
      simp_rw [div_eq_mul_inv]
      rw [integral_const_mul]
      congr 2
      funext t
      ring

theorem integrable_harperEulerTailRemainder (y M : ℕ) :
    Integrable (harperEulerTailRemainder y M) μ := by
  rw [show harperEulerTailRemainder y M =
      fun omega ↦ harperEulerTailMass y M omega / Real.log (y : ℝ) by
    funext omega
    exact harperEulerTailRemainder_eq_tailMass_div y M omega]
  exact (integrable_harperEulerTailMass y M).div_const _

theorem integral_harperEulerTailRemainder (y M : ℕ) :
    (∫ omega, harperEulerTailRemainder y M omega ∂μ) =
      (primeEnergyNormalizer y *
        (∫ t in harperEulerTailSet M,
          1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2))) /
        Real.log (y : ℝ) := by
  rw [show harperEulerTailRemainder y M =
      fun omega ↦ harperEulerTailMass y M omega / Real.log (y : ℝ) by
    funext omega
    exact harperEulerTailRemainder_eq_tailMass_div y M omega,
    integral_div, integral_harperEulerTailMass]


theorem integral_Ici_one_div_harperCauchyKernel_le
    {m : ℝ} (hm : 0 < m) :
    (∫ t in Ici m, 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ≤ 1 / m := by
  let k : ℝ → ℝ := fun t ↦ 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)
  have hk : IntegrableOn k (Ioi m) :=
    integrable_one_div_harperCauchyKernel.integrableOn
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi m) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hm
  rw [integral_Ici_eq_integral_Ioi]
  calc
    (∫ t in Ioi m, k t) ≤ ∫ t in Ioi m, t ^ (-2 : ℝ) := by
      apply integral_mono_ae hk hpow
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := hm.trans ht
      have hsqpos : 0 < t ^ 2 := sq_pos_of_pos htpos
      have hdenle : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 + t ^ 2 := by norm_num
      calc
        k t ≤ 1 / t ^ 2 := one_div_le_one_div_of_le hsqpos hdenle
        _ = t ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
            Real.rpow_neg htpos.le, Real.rpow_two]
          rw [one_div]
    _ = 1 / m := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hm]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring


theorem integral_Iic_neg_one_div_harperCauchyKernel_eq_Ici
    (m : ℝ) :
    (∫ t in Iic (-m), 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) =
      ∫ t in Ici m, 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  let k : ℝ → ℝ := fun t ↦ 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)
  calc
    (∫ t in Iic (-m), k t) = ∫ t in Iic (-m), k (-t) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro t ht
      unfold k
      ring
    _ = ∫ t in Ioi m, k t := by
      simpa only [neg_neg] using integral_comp_neg_Iic (-m) k
    _ = ∫ t in Ici m, k t := integral_Ici_eq_integral_Ioi.symm


theorem integral_harperEulerTailSet_one_div_cauchyKernel_le
    {M : ℕ} (hM : 1 ≤ M) :
    (∫ t in harperEulerTailSet M,
      1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ≤ 2 / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hM)
  have hdisj : Disjoint (Iic (-((M : ℕ) : ℝ))) (Ici (M : ℝ)) := by
    rw [Set.disjoint_left]
    intro t htleft htright
    change t ≤ -((M : ℕ) : ℝ) at htleft
    change (M : ℝ) ≤ t at htright
    linarith
  have hk := integrable_one_div_harperCauchyKernel
  rw [harperEulerTailSet,
    setIntegral_union hdisj measurableSet_Ici hk.integrableOn hk.integrableOn,
    integral_Iic_neg_one_div_harperCauchyKernel_eq_Ici]
  have hhalf := integral_Ici_one_div_harperCauchyKernel_le hMR
  calc
    (∫ t in Ici (M : ℝ), 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) +
          ∫ t in Ici (M : ℝ), 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) ≤
        1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add hhalf hhalf
    _ = 2 / (M : ℝ) := by ring



noncomputable def harperExplicitMertensConstant : ℝ :=
  Real.exp
    (1 - Real.log (Real.log 2) +
      2 * (Real.log 4 + 4) / Real.log 2)

theorem harperExplicitMertensConstant_pos :
    0 < harperExplicitMertensConstant := by
  unfold harperExplicitMertensConstant
  positivity



theorem integral_harperEulerTailRemainder_le
    {y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) :
    (∫ omega, harperEulerTailRemainder y M omega ∂μ) ≤
      2 * harperExplicitMertensConstant / (M : ℝ) := by
  have hlog : 0 < Real.log (y : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < y by omega)
  have hnormalizer :
      primeEnergyNormalizer y / Real.log (y : ℝ) ≤
        harperExplicitMertensConstant := by
    apply (div_le_iff₀ hlog).2
    simpa only [harperExplicitMertensConstant] using
      primeEnergyNormalizer_le_mertensConstant_mul_log hy
  have hkernel_nonneg :
      0 ≤ ∫ t in harperEulerTailSet M,
        1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) :=
    setIntegral_nonneg (measurableSet_harperEulerTailSet M)
      fun t ht ↦ by positivity
  have hkernel := integral_harperEulerTailSet_one_div_cauchyKernel_le hM
  rw [integral_harperEulerTailRemainder]
  calc
    (primeEnergyNormalizer y *
          (∫ t in harperEulerTailSet M,
            1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2))) /
        Real.log (y : ℝ) =
      (primeEnergyNormalizer y / Real.log (y : ℝ)) *
        (∫ t in harperEulerTailSet M,
          1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) := by ring
    _ ≤ harperExplicitMertensConstant *
        (∫ t in harperEulerTailSet M,
          1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) :=
      mul_le_mul_of_nonneg_right hnormalizer hkernel_nonneg
    _ ≤ harperExplicitMertensConstant * (2 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hkernel harperExplicitMertensConstant_pos.le
    _ = 2 * harperExplicitMertensConstant / (M : ℝ) := by ring

theorem integrable_harperEulerTailRemainder_twoThird
    {y : ℕ} (hy : 1 < y) (M : ℕ) :
    Integrable (fun omega ↦
      harperEulerTailRemainder y M omega ^ harperTwoThird) μ := by
  apply integrable_rpow_of_integrable_nonneg
    (integrable_harperEulerTailRemainder y M)
  · exact harperEulerTailRemainder_nonneg hy M
  · norm_num [harperTwoThird]
  · norm_num [harperTwoThird]



theorem integral_harperEulerTailRemainder_twoThird_le_rpow_integral
    {y : ℕ} (hy : 1 < y) (M : ℕ) :
    (∫ omega,
      harperEulerTailRemainder y M omega ^ harperTwoThird ∂μ) ≤
      (∫ omega, harperEulerTailRemainder y M omega ∂μ) ^
        harperTwoThird := by
  let g : ℝ → ℝ := fun x ↦ x ^ harperTwoThird
  let R : Omega → ℝ := harperEulerTailRemainder y M
  have hR : Integrable R μ := integrable_harperEulerTailRemainder y M
  have hRq : Integrable (g ∘ R) μ := by
    exact integrable_harperEulerTailRemainder_twoThird hy M
  have hJ :=
    (Real.concaveOn_rpow
      (by norm_num [harperTwoThird])
      (by norm_num [harperTwoThird])).le_map_integral
      (Real.continuous_rpow_const
        (by norm_num [harperTwoThird])).continuousOn
      isClosed_Ici
      (ae_of_all μ fun omega ↦
        harperEulerTailRemainder_nonneg hy M omega)
      hR hRq
  simpa only [g, R, Function.comp_apply] using hJ



theorem integral_harperEulerTailRemainder_twoThird_le
    {y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) :
    (∫ omega,
      harperEulerTailRemainder y M omega ^ harperTwoThird ∂μ) ≤
      (2 * harperExplicitMertensConstant / (M : ℝ)) ^
        harperTwoThird := by
  have hy1 : 1 < y := by omega
  have hJ :=
    integral_harperEulerTailRemainder_twoThird_le_rpow_integral hy1 M
  have hmean := integral_harperEulerTailRemainder_le hy hM
  have hmean_nonneg :
      0 ≤ ∫ omega, harperEulerTailRemainder y M omega ∂μ :=
    integral_nonneg fun omega ↦ harperEulerTailRemainder_nonneg hy1 M omega
  exact hJ.trans (Real.rpow_le_rpow hmean_nonneg hmean
    (by norm_num [harperTwoThird]))



theorem integrable_harperEulerDensity_prod_unitInterval
    (y : ℕ) (positive : Bool) (n : ℕ) :
    Integrable
      (fun w : ℝ × Omega ↦ harperEulerDensity y w.2 w.1)
      ((volume.restrict (harperEulerUnitInterval positive n)).prod μ) := by
  cases positive with
  | false =>
      simp only [harperEulerUnitInterval, Bool.false_eq_true, if_false]
      apply Integrable.of_bound
        (measurable_harperEulerDensity_joint y).aestronglyMeasurable
        (harperEulerDensityUniformBound y)
      exact ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (harperEulerDensity_nonneg y w.2 w.1)]
        exact harperEulerDensity_le_uniformBound y w.2 w.1
  | true =>
      simp only [harperEulerUnitInterval, if_true]
      apply Integrable.of_bound
        (measurable_harperEulerDensity_joint y).aestronglyMeasurable
        (harperEulerDensityUniformBound y)
      exact ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (harperEulerDensity_nonneg y w.2 w.1)]
        exact harperEulerDensity_le_uniformBound y w.2 w.1

theorem integrable_harperEulerLocalEnergy
    (y : ℕ) (positive : Bool) (n : ℕ) :
    Integrable (harperEulerLocalEnergy y positive n) μ := by
  let ν : Measure ℝ :=
    volume.restrict (harperEulerUnitInterval positive n)
  let F : ℝ × Omega → ℝ := fun w ↦ harperEulerDensity y w.2 w.1
  have hF : Integrable F (ν.prod μ) := by
    simpa only [ν, F] using
      integrable_harperEulerDensity_prod_unitInterval y positive n
  have hinner : Integrable (fun omega ↦ ∫ t, F (t, omega) ∂ν) μ :=
    hF.integral_prod_right
  exact hinner.div_const (Real.log (y : ℝ))

theorem integrable_harperEulerLocalEnergy_twoThird
    {y : ℕ} (hy : 1 < y) (positive : Bool) (n : ℕ) :
    Integrable (fun omega ↦
      harperEulerLocalEnergy y positive n omega ^ harperTwoThird) μ := by
  apply integrable_rpow_of_integrable_nonneg
    (integrable_harperEulerLocalEnergy y positive n)
  · exact harperEulerLocalEnergy_nonneg hy positive n
  · norm_num [harperTwoThird]
  · norm_num [harperTwoThird]



theorem integral_harperInitialNormalizedEnergy_twoThird_le_of_eulerLocalIntervals
    {A : ℝ} {y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M)
    (hmoment : ∀ d n, n < M →
      (∫ omega,
        harperEulerLocalEnergy y d n omega ^ harperTwoThird ∂μ) ≤
          A * harperLocalMomentLoss n) :
    (∫ omega,
      harperInitialNormalizedEnergy y omega ^ harperTwoThird ∂μ) ≤
      2 * A * 4 ^ harperTwoThird *
          ∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n +
        (2 * harperExplicitMertensConstant / (M : ℝ)) ^
          harperTwoThird := by
  have hy1 : 1 < y := by omega
  apply integral_harperInitialNormalizedEnergy_twoThird_le_of_localIntervals
    hy1 (harperEulerLocalEnergy y) (harperEulerTailRemainder y M)
  · intro d n hn omega
    exact harperEulerLocalEnergy_nonneg hy1 d n omega
  · intro d n hn
    exact (integrable_harperEulerLocalEnergy y d n).aestronglyMeasurable
  · intro d n hn
    exact integrable_harperEulerLocalEnergy_twoThird hy1 d n
  · exact hmoment
  · exact harperEulerTailRemainder_nonneg hy1 M
  · exact integrable_harperEulerTailRemainder_twoThird hy1 M
  · exact integral_harperEulerTailRemainder_twoThird_le hy hM
  · exact harperInitialNormalizedEnergy_le_eulerAssembly_add_tail hy1 M

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFractionalRecursion.lean.
section

open MeasureTheory Set

namespace Erdos
namespace Problem520













theorem integralOn_rpow_le_measure_rpow_mul_integral_rpow
    {alpha : Type*} [MeasurableSpace alpha] {nu : Measure alpha}
    [IsFiniteMeasure nu]
    {Z : alpha -> Real} {G : Set alpha} {q r : Real}
    (hG : MeasurableSet G) (hq : 0 < q) (hqr : q < r)
    (hZnonneg : forall omega, 0 <= Z omega)
    (hZq : MemLp (fun omega => Z omega ^ q)
      (ENNReal.ofReal (r / q)) nu) :
    (integral (nu.restrict G) (fun omega => Z omega ^ q)) <=
      (nu.real G) ^ (1 - q / r) *
        (integral nu (fun omega => Z omega ^ r)) ^ (q / r) := by
  let p : Real := r / (r - q)
  let s : Real := r / q
  let f : alpha -> Real := G.indicator (fun _ => (1 : Real))
  let g : alpha -> Real := fun omega => Z omega ^ q
  have hr : 0 < r := hq.trans hqr
  have hrq : 0 < r - q := sub_pos.mpr hqr
  have hp : 0 < p := by positivity
  have hs : 0 < s := by positivity
  have hp1 : 1 < p := by
    dsimp only [p]
    rw [one_lt_div hrq]
    linarith
  have hps : p.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact hp1
    · dsimp only [p, s]
      field_simp
      ring
  have hf_nonneg : 0 ≤ᵐ[nu] f := by
    exact Filter.Eventually.of_forall fun omega => Set.indicator_nonneg
      (fun _ _ => by positivity) omega
  have hg_nonneg : 0 ≤ᵐ[nu] g := by
    exact Filter.Eventually.of_forall fun omega =>
      Real.rpow_nonneg (hZnonneg omega) _
  have hf : MemLp f (ENNReal.ofReal p) nu := by
    exact memLp_indicator_const _ hG.nullMeasurableSet (1 : Real)
      (Or.inr (measure_ne_top nu _))
  have hg : MemLp g (ENNReal.ofReal s) nu := by
    simpa only [g, s] using hZq
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := nu) hps hf_nonneg hg_nonneg hf hg
  have hleft :
      (integral (nu.restrict G) (fun omega => Z omega ^ q)) =
        integral nu (fun omega => f omega * g omega) := by
    rw [<- integral_indicator hG]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun omega => by
      by_cases homega : omega ∈ G
      · simp [f, g, homega]
      · simp [f, g, homega]
  have hfint : (integral nu (fun omega => f omega ^ p)) =
      nu.real G := by
    rw [show (fun omega => f omega ^ p) =
        G.indicator (fun _ => (1 : Real)) by
      funext omega
      by_cases homega : omega ∈ G
      · simp [f, homega]
      · simp [f, homega, hp.ne'] ]
    simp [hG]
  have hgint : (integral nu (fun omega => g omega ^ s)) =
      integral nu (fun omega => Z omega ^ r) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun omega => by
      simp only [g]
      rw [<- Real.rpow_mul (hZnonneg omega)]
      congr 1
      dsimp only [s]
      field_simp
  have hpExp : 1 / p = 1 - q / r := by
    dsimp only [p]
    field_simp
  have hsExp : 1 / s = q / r := by
    dsimp only [s]
    field_simp
  rw [<- hleft, hfint, hgint, hpExp, hsExp] at hholder
  exact hholder



theorem integral_rpow_le_of_good_bad_at_larger_exponent
    {alpha : Type*} [MeasurableSpace alpha] {nu : Measure alpha}
    [IsFiniteMeasure nu]
    {Z : alpha -> Real} {G : Set alpha} {q r A epsilon : Real}
    (hG : MeasurableSet G) (hq : 0 < q) (hqr : q < r)
    (hZnonneg : forall omega, 0 <= Z omega)
    (hZq : Integrable (fun omega => Z omega ^ q) nu)
    (hZqLp : MemLp (fun omega => Z omega ^ q)
      (ENNReal.ofReal (r / q)) nu)
    (hgood : integral (nu.restrict G) (fun omega => Z omega ^ q) <= A)
    (hbad : nu.real Gᶜ <= epsilon) :
    integral nu (fun omega => Z omega ^ q) <=
      A + epsilon ^ (1 - q / r) *
        (integral nu (fun omega => Z omega ^ r)) ^ (q / r) := by
  have hsplit : integral nu (fun omega => Z omega ^ q) =
      integral (nu.restrict G) (fun omega => Z omega ^ q) +
        integral (nu.restrict Gᶜ) (fun omega => Z omega ^ q) := by
    have hmeasure : nu.restrict G + nu.restrict Gᶜ = nu :=
      Measure.restrict_add_restrict_compl hG
    calc
      integral nu (fun omega => Z omega ^ q) =
          integral (nu.restrict G + nu.restrict Gᶜ)
            (fun omega => Z omega ^ q) := by rw [hmeasure]
      _ = _ := integral_add_measure hZq.integrableOn hZq.integrableOn
  have hcompl := integralOn_rpow_le_measure_rpow_mul_integral_rpow
    hG.compl hq hqr hZnonneg hZqLp
  have hexp : 0 <= 1 - q / r := by
    have hr : 0 < r := hq.trans hqr
    have hdiv : q / r <= 1 := (div_le_one hr).mpr hqr.le
    linarith
  have hintNonneg : 0 ≤ integral nu (fun omega => Z omega ^ r) :=
    integral_nonneg fun omega => Real.rpow_nonneg (hZnonneg omega) r
  have hmoment : 0 ≤
      (integral nu (fun omega => Z omega ^ r)) ^ (q / r) :=
    Real.rpow_nonneg hintNonneg _
  rw [hsplit]
  apply add_le_add hgood
  exact hcompl.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow measureReal_nonneg hbad hexp)
    hmoment)


theorem rpow_le_one_add_self {x theta : Real}
    (hx : 0 <= x) (htheta0 : 0 <= theta) (htheta1 : theta <= 1) :
    x ^ theta <= 1 + x := by
  by_cases hx1 : x <= 1
  · exact (Real.rpow_le_one hx hx1 htheta0).trans (le_add_of_nonneg_right hx)
  · have h1x : 1 <= x := le_of_not_ge hx1
    exact (Real.rpow_le_self_of_one_le h1x htheta1).trans
      (le_add_of_nonneg_left (by norm_num : (0 : Real) <= 1))




noncomputable def harperDyadicMomentExponent (m : Nat) : Real :=
  1 - 1 / (3 * (2 : Real) ^ m)

@[simp] theorem harperDyadicMomentExponent_zero :
    harperDyadicMomentExponent 0 = harperTwoThird := by
  norm_num [harperDyadicMomentExponent, harperTwoThird]

theorem harperDyadicMomentExponent_succ (m : Nat) :
    harperDyadicMomentExponent (m + 1) =
      (1 + harperDyadicMomentExponent m) / 2 := by
  unfold harperDyadicMomentExponent
  rw [pow_succ]
  field_simp
  ring

theorem harperDyadicMomentExponent_pos (m : Nat) :
    0 < harperDyadicMomentExponent m := by
  have hpow : (1 : Real) <= (2 : Real) ^ m :=
    one_le_pow₀ (by norm_num)
  have hden : (3 : Real) <= 3 * (2 : Real) ^ m := by nlinarith
  have hdiv : 1 / (3 * (2 : Real) ^ m) <= 1 / 3 := by
    exact one_div_le_one_div_of_le (by positivity) hden
  unfold harperDyadicMomentExponent
  linarith

theorem harperDyadicMomentExponent_lt_one (m : Nat) :
    harperDyadicMomentExponent m < 1 := by
  unfold harperDyadicMomentExponent
  have hdiv : 0 < 1 / ((3 : Real) * (2 : Real) ^ m) := by positivity
  linarith

theorem harperDyadicMomentExponent_strictMono :
    StrictMono harperDyadicMomentExponent := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [harperDyadicMomentExponent_succ]
  have hm := harperDyadicMomentExponent_lt_one m
  linarith



theorem finite_half_contraction_recursion
    (M : Nat -> Real) {L : Nat} {A rho B : Real}
    (hA : 0 <= A) (hrho0 : 0 <= rho) (hrhoHalf : rho <= 1 / 2)
    (hrec : forall m, m < L -> M m <= A + rho * (1 + M (m + 1)))
    (hbase : M L <= B) (hB : 0 <= B) :
    M 0 <= 2 * (A + rho) + B := by
  let D : Real := 2 * (A + rho) + B
  have hD0 : 0 <= D := by dsimp [D]; positivity
  have hbaseD : M L <= D := by
    calc
      M L <= B := hbase
      _ <= D := by dsimp [D]; nlinarith
  have hstep {m : Nat} (hm : m < L) (hnext : M (m + 1) <= D) :
      M m <= D := by
    have hmrec := hrec m hm
    have hadd : 1 + M (m + 1) <= 1 + D := by linarith
    have hmul := mul_le_mul_of_nonneg_left
      hadd hrho0
    calc
      M m <= A + rho * (1 + M (m + 1)) := hmrec
      _ <= A + rho * (1 + D) := by
        simpa [add_comm] using add_le_add_left hmul A
      _ <= D := by
        dsimp only [D]
        nlinarith
  have hback : forall d : Nat, d <= L -> M (L - d) <= D := by
    intro d hd
    induction d with
    | zero => simpa using hbaseD
    | succ d ih =>
        have hdL : d < L := by omega
        have hindex : L - (d + 1) + 1 = L - d := by omega
        apply hstep (m := L - (d + 1)) (by omega)
        rw [hindex]
        exact ih (by omega)
  simpa using hback L le_rfl

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariance.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144


noncomputable def candidateWeightedGram
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (w : Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ v, w v * f i v * f j v ∂μ


theorem candidateWeightedGram_quadratic
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (w : Ω → ℝ)
    (hi : ∀ i j, Integrable (fun v => w v * f i v * f j v) μ)
    (x : ι → ℝ) :
    dotProduct (star x) (Matrix.mulVec (candidateWeightedGram μ f w) x) =
      ∫ v, w v * (∑ i, x i * f i v) ^ 2 ∂μ := by
  classical
  have heq : (fun v => w v * (∑ i, x i * f i v) ^ 2) =
      (fun v => ∑ i, ∑ j, x i * (w v * f i v * f j v) * x j) := by
    funext v
    simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hinner (i : ι) :
      (∫ v, ∑ j, x i * (w v * f i v * f j v) * x j ∂μ) =
        ∑ j, x i * (∫ v, w v * f i v * f j v ∂μ) * x j := by
    rw [integral_finsetSum Finset.univ
      (fun j _ => ((hi i j).const_mul (x i)).mul_const (x j))]
    simp only [integral_mul_const, integral_const_mul]
  rw [heq, integral_finsetSum]
  · simp_rw [hinner]
    simp [candidateWeightedGram, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  · intro i _
    exact integrable_finsetSum _ fun j _ => ((hi i j).const_mul _).mul_const _



theorem candidateWeightedGram_posSemidef
    {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (w : Ω → ℝ)
    (hi : ∀ i j, Integrable (fun v => w v * f i v * f j v) μ)
    (hw : ∀ᵐ v ∂μ, 0 ≤ w v ∨ ∀ i, f i v = 0) :
    (candidateWeightedGram μ f w).PosSemidef := by
  letI := Fintype.ofFinite ι
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, candidateWeightedGram]
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  · intro x
    rw [candidateWeightedGram_quadratic μ f w hi x]
    apply integral_nonneg_of_ae
    filter_upwards [hw] with v hv
    rcases hv with hv | hv
    · exact mul_nonneg hv (sq_nonneg _)
    · simp [hv]



theorem candidateWeightedGram_sub_posSemidef
    {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (w₀ w₁ : Ω → ℝ)
    (hi₀ : ∀ i j, Integrable (fun v => w₀ v * f i v * f j v) μ)
    (hi₁ : ∀ i j, Integrable (fun v => w₁ v * f i v * f j v) μ)
    (hw : ∀ᵐ v ∂μ, w₀ v ≤ w₁ v ∨ ∀ i, f i v = 0) :
    (candidateWeightedGram μ f w₁ - candidateWeightedGram μ f w₀).PosSemidef := by
  have heq : candidateWeightedGram μ f w₁ - candidateWeightedGram μ f w₀ =
      candidateWeightedGram μ f (fun v => w₁ v - w₀ v) := by
    ext i j
    simp only [candidateWeightedGram, Matrix.sub_apply]
    rw [← integral_sub (hi₁ i j) (hi₀ i j)]
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  rw [heq]
  apply candidateWeightedGram_posSemidef
  · intro i j
    simp only [sub_mul]
    exact (hi₁ i j).sub (hi₀ i j)
  · filter_upwards [hw] with v hv
    exact hv.imp sub_nonneg.mpr id



theorem candidateWeightedGram_restrict
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (w : Ω → ℝ) {S : Set Ω} (hS : MeasurableSet S) :
    candidateWeightedGram (μ.restrict S) f w =
      candidateWeightedGram μ f (S.indicator w) := by
  classical
  ext i j
  unfold candidateWeightedGram
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv : v ∈ S <;> simp [hv]


theorem candidateWeightedGram_const_mul
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (w : Ω → ℝ) (c : ℝ) :
    candidateWeightedGram μ f (fun v => c * w v) = c • candidateWeightedGram μ f w := by
  ext i j
  simp only [candidateWeightedGram, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring



noncomputable def candidateCovarianceDiagonal {ι : Type*}
    (r : ι → ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ := fun i j => r i * C i j * r j

theorem candidateWeightedGram_diagonal
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ι → Ω → ℝ) (w : Ω → ℝ) (r : ι → ℝ) :
    candidateCovarianceDiagonal r (candidateWeightedGram μ f w) =
      candidateWeightedGram μ (fun i v => r i * f i v) w := by
  ext i j
  simp only [candidateCovarianceDiagonal, candidateWeightedGram]
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with v
  ring


theorem candidateWeightedGram_exponential_shift
    {ι : Type*} (μ : Measure ℝ) (a : ℝ → ℝ) (u : ι → ℝ) (σ c L : ℝ) :
    candidateWeightedGram μ
      (fun i v => a (u i - v) * Real.exp (-σ * (u i - v))) (fun _ => 1 / L) =
    candidateWeightedGram μ
      (fun i v => Real.exp (-σ * (u i - c)) * a (u i - v))
      (fun v => Real.exp (2 * σ * (v - c)) / L) := by
  ext i j
  unfold candidateWeightedGram
  apply integral_congr_ae
  filter_upwards [] with v
  have hexp (i : ι) : Real.exp (-σ * (u i - v)) =
      Real.exp (-σ * (u i - c)) * Real.exp (σ * (v - c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : Real.exp (2 * σ * (v - c)) = Real.exp (σ * (v - c)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp i, hexp j, he]
  ring


noncomputable def candidateStationaryCovariance {ι : Type*}
    (a : ℝ → ℝ) (u : ι → ℝ) (σ L : ℝ) : Matrix ι ι ℝ :=
  candidateWeightedGram volume
    (fun i v => a (u i - v) * Real.exp (-σ * (u i - v))) (fun _ => 1 / L)


noncomputable def candidateWhiteCovariance {ι : Type*}
    (a : ℝ → ℝ) (u : ι → ℝ) (T : ℝ) : Matrix ι ι ℝ :=
  candidateWeightedGram (volume.restrict (Ici T)) (fun i v => a (u i - v))
    (fun v => 1 / v)




theorem candidate_stationary_squarefree_covariance_domination
    {ι : Type*} [Finite ι] (a : ℝ → ℝ) (u : ι → ℝ)
    {σ V : ℝ} (hσ : 0 ≤ σ) (hV : 0 < V)
    (hiQ : ∀ i j, Integrable (fun v =>
      Real.exp (2 * σ * (v - V)) / V *
        (Real.exp (-σ * (u i - V)) * a (u i - v)) *
        (Real.exp (-σ * (u j - V)) * a (u j - v))))
    (hiC : ∀ i j, IntegrableOn (fun v =>
      (1 / v) * (Real.exp (-σ * (u i - V)) * a (u i - v)) *
        (Real.exp (-σ * (u j - V)) * a (u j - v))) (Ici V)) :
    (candidateStationaryCovariance a u σ V -
      candidateCovarianceDiagonal (fun i => Real.exp (-σ * (u i - V)))
        (candidateWhiteCovariance a u V)).PosSemidef := by
  classical
  unfold candidateStationaryCovariance candidateWhiteCovariance
  rw [candidateWeightedGram_exponential_shift _ _ _ σ V V,
    candidateWeightedGram_diagonal, candidateWeightedGram_restrict _ _ _ measurableSet_Ici]
  apply candidateWeightedGram_sub_posSemidef
  · intro i j
    have hi := (integrable_indicator_iff measurableSet_Ici).mpr (hiC i j)
    convert hi using 1
    funext v
    by_cases hv : v ∈ Ici V <;> simp [hv]
  · exact hiQ
  · filter_upwards [] with v
    left
    by_cases hv : v ∈ Ici V
    · rw [indicator_of_mem hv]
      have hvpos : 0 < v := hV.trans_le hv
      have he : 1 ≤ Real.exp (2 * σ * (v - V)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hv))
      calc
        1 / v ≤ 1 / V := one_div_le_one_div_of_le hV hv
        _ ≤ Real.exp (2 * σ * (v - V)) / V := div_le_div_of_nonneg_right he hV.le
    · rw [indicator_of_notMem hv]
      positivity




theorem candidate_complete_white_covariance_domination
    {ι : Type*} [Finite ι] (a : ℝ → ℝ) (u : ι → ℝ)
    {T σ β t₀ D : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ)
    (huβ : ∀ i, u i ≤ β * T) (huD : ∀ i, u i ≤ t₀ + D)
    (hazero : ∀ x < 0, a x = 0)
    (hiQ : ∀ i j, IntegrableOn (fun v =>
      Real.exp (2 * σ * (v - t₀)) / T * a (u i - v) * a (u j - v)) (Ici T))
    (hiC : ∀ i j, IntegrableOn (fun v => (1 / v) * a (u i - v) * a (u j - v)) (Ici T)) :
    ((β * Real.exp (2 * σ * D)) • candidateWhiteCovariance a u T -
      candidateWeightedGram (volume.restrict (Ici T)) (fun i v => a (u i - v))
        (fun v => Real.exp (2 * σ * (v - t₀)) / T)).PosSemidef := by
  unfold candidateWhiteCovariance
  rw [← candidateWeightedGram_const_mul]
  apply candidateWeightedGram_sub_posSemidef
  · exact hiQ
  · intro i j
    convert (hiC i j).const_mul (β * Real.exp (2 * σ * D)) using 1
    funext v
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    by_cases hall : ∀ i, a (u i - v) = 0
    · exact Or.inr hall
    · left
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hvi : v ≤ u i := by
        by_contra hh
        exact hi (hazero _ (sub_neg.mpr (lt_of_not_ge hh)))
      have hvT : 0 < v := hT.trans_le hv
      have hE : Real.exp (2 * σ * (v - t₀)) ≤ Real.exp (2 * σ * D) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (by linarith [huD i]) (by positivity)
      have hrec : 1 / T ≤ β / v := by
        apply (div_le_div_iff₀ hT hvT).mpr
        simpa only [one_mul] using hvi.trans (huβ i)
      calc
        _ ≤ Real.exp (2 * σ * D) / T := div_le_div_of_nonneg_right hE hT.le
        _ ≤ Real.exp (2 * σ * D) * (β / v) := by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
        _ = _ := by ring




theorem candidate_truncated_covariance_rescale_eq
    {ι : Type*} (a : ℝ → ℝ) (u : ι → ℝ) (T σ t₀ : ℝ) :
    candidateCovarianceDiagonal (fun i => Real.exp (σ * (u i - t₀)))
      (candidateWeightedGram (volume.restrict (Ici T))
        (fun i v => a (u i - v) * Real.exp (-σ * (u i - v))) (fun _ => 1 / T)) =
      candidateWeightedGram (volume.restrict (Ici T)) (fun i v => a (u i - v))
        (fun v => Real.exp (2 * σ * (v - t₀)) / T) := by
  rw [candidateWeightedGram_diagonal]
  ext i j
  unfold candidateWeightedGram
  apply integral_congr_ae
  filter_upwards [] with v
  have he (i : ι) : Real.exp (σ * (u i - t₀)) *
      (a (u i - v) * Real.exp (-σ * (u i - v))) =
      a (u i - v) * Real.exp (σ * (v - t₀)) := by
    calc
      _ = a (u i - v) *
          (Real.exp (σ * (u i - t₀)) * Real.exp (-σ * (u i - v))) := by ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring
  have hexp : Real.exp (2 * σ * (v - t₀)) = Real.exp (σ * (v - t₀)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he i, he j, hexp]
  ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateOldTailGrid.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144











theorem candidateCylinderLaw_logOld_negative_le_twice_logProcess
    (s : Finset ℕ) (η : s → Bool) (X : ℕ)
    (hs : ∀ p ∈ s, p ≤ X) {t : ℝ} (ht : 0 ≤ t)
    (hcut : ⌊Real.exp t⌋₊ < X ^ 2) (b : ℝ) :
    (candidateCylinderLaw s η).real {ω | harperCandidateLogOld ω X t < -b} ≤
      2 * (candidateCylinderLaw s η).real {ω | harperCandidateLogProcess ω t < -b} := by
  let fresh := largePrimeInterval X ⌊Real.exp t⌋₊
  have habove : ∀ p ∈ fresh, X < p := fun p hp => (mem_largePrimeInterval.mp hp).2.1
  have hdisj : Disjoint s fresh := by
    apply Finset.disjoint_left.mpr
    intro p hp hf
    exact (not_lt_of_ge (hs p hp)) (habove p hf)
  have hflip := candidateCylinderLaw_freshSignFlip s fresh η hdisj
  have hA : ∀ ω, harperCandidateLogOld (freshSignFlip fresh ω) X t =
      harperCandidateLogOld ω X t := by
    intro ω
    unfold harperCandidateLogOld
    rw [smoothProcess_freshSignFlip_eq_of_above fresh ω X _ habove]
  have hZ : ∀ ω, harperCandidateLogFresh (freshSignFlip fresh ω) X t =
      -harperCandidateLogFresh ω X t := by
    intro ω
    unfold harperCandidateLogFresh
    rw [largePrimeProcess_freshSignFlip_superset_eq_neg fresh ω hcut habove (by rfl),
      neg_mul]
  have h := candidate_measureReal_old_negative_le_twice_full hflip
    (fun ω => harperCandidateLogOld ω X t) (fun ω => harperCandidateLogFresh ω X t)
    b hA hZ
  simpa only [harperCandidateLogProcess_eq_logOld_add_logFresh _ ht hcut] using h




theorem candidate_exists_log_grid_old_negative_average_le
    (M : ℕ) (s : Finset ℕ) (η : s → Bool) (X : ℕ)
    (hs : ∀ p ∈ s, p ≤ X)
    {T α β b h : ℝ} {m n : ℕ}
    (hT : 0 < T) (hα : 0 ≤ α) (hαβ : α ≤ β) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hcover : α * T + (n : ℝ) * ((m : ℝ) * h) ≤ β * T)
    (hcut : ∀ t ∈ Ioc (α * T) (β * T), ⌊Real.exp t⌋₊ < X ^ 2)
    (hpaths : ∀ᵐ ω ∂candidateCylinderLaw s η, ω ∈ candidateUpperEnvelope M →
      IntegrableOn (fun t => Real.exp (-t / T) * harperCandidateLogProcess ω t) (Ioi 0) ∧
      0 ≤ ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogProcess ω t) :
    ∃ k < n, ∃ shift ∈ Ioc (0 : ℝ) h,
      (∀ i < m, α * T + (k : ℝ) * ((m : ℝ) * h) + (i : ℝ) * h + shift ∈
        Ioc (α * T) (β * T)) ∧
      (∑ i ∈ Finset.range m, (candidateCylinderLaw s η).real
        {ω | harperCandidateLogOld ω X
          (α * T + (k : ℝ) * ((m : ℝ) * h) + (i : ℝ) * h + shift) < -b}) / (m : ℝ) ≤
        2 * ((1 - (candidateCylinderLaw s η).real (candidateUpperEnvelope M)) *
          (β - α) * T + Real.exp β * M * T / b) / ((n : ℝ) * (m : ℝ) * h) := by
  let Q := candidateCylinderLaw s η
  let F : ℝ → ℝ := fun t => Q.real {ω | harperCandidateLogOld ω X t < -b}
  let G : ℝ → ℝ := fun t => Q.real {ω | harperCandidateLogProcess ω t < -b}
  have hab : α * T ≤ β * T := mul_le_mul_of_nonneg_right hαβ hT.le
  have hFint : IntegrableOn F (Ioc (α * T) (β * T)) :=
    candidate_integrable_negativeTail_probability (Q := Q)
      (ν := volume.restrict (Ioc (α * T) (β * T)))
      (a := fun z => harperCandidateLogOld z.1 X z.2) (b := b)
      (measurable_harperCandidateLogOld_joint X)
  have hGint : IntegrableOn G (Ioc (α * T) (β * T)) :=
    candidate_integrable_negativeTail_probability (Q := Q)
      (ν := volume.restrict (Ioc (α * T) (β * T)))
      (a := fun z => harperCandidateLogProcess z.1 z.2) (b := b)
      measurable_harperCandidateLogProcess
  have hfull : (∫ t in Ioc (α * T) (β * T), G t) ≤
      (1 - Q.real (candidateUpperEnvelope M)) * (β - α) * T +
        Real.exp β * M * T / b := by
    have hpathFull : ∀ᵐ ω ∂Q, ω ∈ candidateUpperEnvelope M →
        IntegrableOn (fun t => Real.exp (-t / T) * harperCandidateLogProcess ω t) (Ioi 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 0), harperCandidateLogProcess ω t ≤ M) ∧
        0 ≤ ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogProcess ω t := by
      filter_upwards [hpaths] with ω hω
      intro hE
      exact ⟨(hω hE).1, ae_of_all _ (fun t =>
        harperCandidateLogProcess_le_of_normSum_le ω (Nat.cast_nonneg M) hE t),
        (hω hE).2⟩
    have ht := candidate_integral_negativeTail_exp_window_le_of_ae
      (Q := Q) (a := fun z => harperCandidateLogProcess z.1 z.2)
      measurable_harperCandidateLogProcess (measurableSet_candidateUpperEnvelope M)
      (Nat.cast_nonneg M) hb hT hα hαβ hpathFull
    simpa only [probReal_compl_eq_one_sub (measurableSet_candidateUpperEnvelope M)] using ht
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc (α * T) (β * T)), F t ≤ 2 * G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := (mul_nonneg hα hT.le).trans ht.1.le
    exact candidateCylinderLaw_logOld_negative_le_twice_logProcess s η X hs ht0 (hcut t ht) b
  have hfold : (∫ t in Ioc (α * T) (β * T), F t) ≤
      2 * ((1 - Q.real (candidateUpperEnvelope M)) * (β - α) * T +
        Real.exp β * M * T / b) := by
    calc
      _ ≤ ∫ t in Ioc (α * T) (β * T), 2 * G t :=
        integral_mono_ae hFint (hGint.const_mul 2) hpoint
      _ = 2 * ∫ t in Ioc (α * T) (β * T), G t := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hfull (by norm_num)
  obtain ⟨k, hk, shift, hshift, havg⟩ := candidate_exists_block_shift_grid_average_le
    (F := F)
    hh hn hm hcover ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hFint)
    (ae_of_all _ fun t => measureReal_nonneg)
  refine ⟨k, hk, shift, hshift, ?_, havg.trans ?_⟩
  · intro i hi
    exact candidate_grid_point_mem_window hh.le hcover hk hi hshift
  · rw [intervalIntegral.integral_of_le hab]
    exact div_le_div_of_nonneg_right hfold (by positivity)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianFiber.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144


def candidateFreshFlipSet {n : ℕ} (q : Fin n → ℕ) (b : Fin n → Bool) : Finset ℕ :=
  (Finset.univ.filter fun p => b p = true).image q

theorem candidateFreshFlipSet_subset {n : ℕ} (q : Fin n → ℕ) (b : Fin n → Bool) :
    candidateFreshFlipSet q b ⊆ Finset.univ.image q := by
  exact Finset.image_subset_image (Finset.filter_subset _ _)

private theorem candidateFreshFlipSet_mem {n : ℕ} (q : Fin n → ℕ)
    (hq : Function.Injective q) (b : Fin n → Bool) (p : Fin n) :
    q p ∈ candidateFreshFlipSet q b ↔ b p = true := by
  simp only [candidateFreshFlipSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj, hp⟩
    simpa only [hq hp] using hj
  · intro hp
    exact ⟨p, hp, rfl⟩

private theorem candidate_flipSign_coin_map (s : Bool) :
    coin.map (fun b : Bool => if b then -boolSign s else boolSign s) =
      candidateRademacherLaw := by
  ext E hE
  rw [Measure.map_apply (measurable_of_finite _) hE]
  cases s <;> by_cases hp : (1 : ℝ) ∈ E <;> by_cases hn : (-1 : ℝ) ∈ E <;>
    simp [coin, boolSign, candidateRademacherLaw, Set.indicator, Set.preimage,
      hp, hn, add_comm]



theorem candidate_freshFlip_eps_law {n : ℕ} (q : Fin n → ℕ)
    (hq : Function.Injective q) (omega : Omega) :
    (Measure.pi (fun _ : Fin n => coin)).map
        (fun b p => eps (freshSignFlip (candidateFreshFlipSet q b) omega) (q p)) =
      Measure.pi (fun _ : Fin n => candidateRademacherLaw) := by
  have he : (fun (b : Fin n → Bool) p =>
      eps (freshSignFlip (candidateFreshFlipSet q b) omega) (q p)) =
      (fun b p => if b p then -boolSign (omega (q p)) else boolSign (omega (q p))) := by
    funext b p
    by_cases hb : b p = true
    · rw [eps_freshSignFlip_of_mem _ _ ((candidateFreshFlipSet_mem q hq b p).mpr hb)]
      simp [hb, eps_eq_boolSign]
    · rw [eps_freshSignFlip_of_notMem _ _ (fun hp => hb
        ((candidateFreshFlipSet_mem q hq b p).mp hp))]
      simp [hb, eps_eq_boolSign]
  rw [he, Measure.pi_map_pi (μ := fun _ : Fin n => coin) (f := fun (p : Fin n) (b : Bool) =>
    if b then -boolSign (omega (q p)) else boolSign (omega (q p)))
    (fun _ => (measurable_of_finite _).aemeasurable)]
  congr 1
  funext p
  exact candidate_flipSign_coin_map (omega (q p))




theorem candidate_selected_freshFlip_fiber_eq {n m : ℕ}
    (q : Fin n → ℕ) (hq : Function.Injective q)
    (a : Omega → Fin n → Fin m → ℝ) (J : Omega → Finset (Fin m))
    (ha : ∀ omega b, a (freshSignFlip (candidateFreshFlipSet q b) omega) = a omega)
    (hJ : ∀ omega b, J (freshSignFlip (candidateFreshFlipSet q b) omega) = J omega)
    (omega : Omega) (K : ℝ) :
    (Measure.pi (fun _ : Fin n => candidateRademacherLaw)).real
        {v | ∃ i ∈ J omega, K < |∑ p, a omega p i * v p|} =
      (Measure.pi (fun _ : Fin n => coin)).real
        {b | ∃ i ∈ J (freshSignFlip (candidateFreshFlipSet q b) omega),
          K < |∑ p, a (freshSignFlip (candidateFreshFlipSet q b) omega) p i *
            eps (freshSignFlip (candidateFreshFlipSet q b) omega) (q p)|} := by
  have hE : MeasurableSet {v : Fin n → ℝ |
      ∃ i ∈ J omega, K < |∑ p, a omega p i * v p|} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i ∈ J omega
    · simp only [hi, true_and]
      exact measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p)).abs
    · simp [hi]
  rw [← candidate_freshFlip_eps_law q hq omega, measureReal_def,
    Measure.map_apply (measurable_of_finite _) hE]
  simp only [ha, hJ, measureReal_def, Set.preimage_setOf_eq]



theorem candidate_freshFlip_fiber_average {n : ℕ}
    (q : Fin n → ℕ) (P : Measure Omega) [IsProbabilityMeasure P]
    (hP : ∀ b, MeasurePreserving (freshSignFlip (candidateFreshFlipSet q b)) P P)
    {E : Set Omega} (hE : MeasurableSet E) :
    (∫ omega, (Measure.pi (fun _ : Fin n => coin)).real
      {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E} ∂P) = P.real E := by
  classical
  let B := Measure.pi (fun _ : Fin n => coin)
  have hpoint (omega : Omega) : B.real
      {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E} =
      ∑ b : Fin n → Bool, B.real {b} *
        (freshSignFlip (candidateFreshFlipSet q b) ⁻¹' E).indicator
          (fun _ => (1 : ℝ)) omega := by
    let D : Set (Fin n → Bool) :=
      {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E}
    have hD : MeasurableSet D := Set.toFinite D |>.measurableSet
    rw [← integral_indicator_one (μ := B) hD]
    change (∫ b, D.indicator (fun _ => (1 : ℝ)) b ∂B) = _
    rw [integral_fintype ((integrable_const (1 : ℝ)).indicator hD)]
    apply Finset.sum_congr rfl
    intro b _
    simp only [smul_eq_mul, D, Set.indicator, Set.mem_preimage, Set.mem_setOf_eq]
  change (∫ omega, B.real {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E} ∂P) = _
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm (b : Fin n → Bool) :
        (∫ omega, (freshSignFlip (candidateFreshFlipSet q b) ⁻¹' E).indicator
          (fun _ => (1 : ℝ)) omega ∂P) = P.real E := by
      calc
        _ = P.real (freshSignFlip (candidateFreshFlipSet q b) ⁻¹' E) := by
          exact integral_indicator_one (μ := P) (hE.preimage (hP b).measurable)
        _ = P.real E := (hP b).measureReal_preimage hE.nullMeasurableSet
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    simp [B]
  · intro b _
    exact ((integrable_const (1 : ℝ)).indicator
      (hE.preimage (hP b).measurable)).const_mul _




theorem candidate_selected_fresh_sign_fiber_average {n m : ℕ}
    (q : Fin n → ℕ) (hq : Function.Injective q)
    (a : Omega → Fin n → Fin m → ℝ) (J : Omega → Finset (Fin m))
    (ha : ∀ omega b, a (freshSignFlip (candidateFreshFlipSet q b) omega) = a omega)
    (hJ : ∀ omega b, J (freshSignFlip (candidateFreshFlipSet q b) omega) = J omega)
    (P : Measure Omega) [IsProbabilityMeasure P]
    (hP : ∀ b, MeasurePreserving (freshSignFlip (candidateFreshFlipSet q b)) P P)
    (K : ℝ) (hE : MeasurableSet {omega | ∃ i ∈ J omega,
      K < |∑ p, a omega p i * eps omega (q p)|}) :
    (∫ omega, (Measure.pi (fun _ : Fin n => candidateRademacherLaw)).real
      {v | ∃ i ∈ J omega, K < |∑ p, a omega p i * v p|} ∂P) =
      P.real {omega | ∃ i ∈ J omega, K < |∑ p, a omega p i * eps omega (q p)|} := by
  simp_rw [candidate_selected_freshFlip_fiber_eq q hq a J ha hJ]
  have havg := candidate_freshFlip_fiber_average q P hP hE
  exact havg



theorem candidateCylinderLaw_freshFlipSet {n : ℕ}
    (s : Finset ℕ) (eta : s → Bool) (q : Fin n → ℕ)
    (hq : ∀ p, q p ∉ s) (b : Fin n → Bool) :
    MeasurePreserving (freshSignFlip (candidateFreshFlipSet q b))
      (candidateCylinderLaw s eta) (candidateCylinderLaw s eta) := by
  apply candidateCylinderLaw_freshSignFlip
  apply Finset.disjoint_left.mpr
  intro p hp ht
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (candidateFreshFlipSet_subset q b ht)
  exact hq j hp



theorem candidate_log_fresh_coefficient_freshFlipSet {n m : ℕ}
    (q : Fin n → ℕ) (u : Fin m → ℝ) (X : ℕ)
    (hq : ∀ p, X < q p) (hu : ∀ i, ⌊Real.exp (u i)⌋₊ < X ^ 2)
    (omega : Omega) (b : Fin n → Bool) (p : Fin n) (i : Fin m) :
    S (freshSignFlip (candidateFreshFlipSet q b) omega) (⌊Real.exp (u i)⌋₊ / q p) /
        Real.exp (u i / 2) =
      S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2) := by
  have hsmall : ⌊Real.exp (u i)⌋₊ / q p < X :=
    quotient_lt_X_of_le_div_large (hu i) (hq p) le_rfl
  have hsmooth : ∀ k ∈ Finset.Icc 1 (⌊Real.exp (u i)⌋₊ / q p), IsXSmooth X k :=
    fun k hk => isXSmooth_of_lt ((Finset.mem_Icc.mp hk).2.trans_lt hsmall)
  rw [← smoothSum_eq_S_of_forall_smooth _ hsmooth,
    ← smoothSum_eq_S_of_forall_smooth omega hsmooth]
  rw [smoothSum_freshSignFlip_eq_of_above]
  intro r hr
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (candidateFreshFlipSet_subset q b hr)
  exact hq j



theorem candidate_log_retained_freshFlipSet {n m : ℕ}
    (q : Fin n → ℕ) (u : Fin m → ℝ) (X : ℕ)
    (hq : ∀ p, X < q p) (b ρ : ℝ) (omega : Omega) (v : Fin n → Bool) :
    candidateRetainedIndices (fun omega i => harperCandidateLogOld omega X (u i)) b ρ
        (freshSignFlip (candidateFreshFlipSet q v) omega) =
      candidateRetainedIndices (fun omega i => harperCandidateLogOld omega X (u i))
        b ρ omega := by
  apply candidateRetainedIndices_invariant
  intro omega i
  unfold harperCandidateLogOld
  rw [smoothProcess_freshSignFlip_eq_of_above]
  intro r hr
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (candidateFreshFlipSet_subset q v hr)
  exact hq j

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePositiveScreen.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144











theorem candidate_envelope_gap_of_approximate_screens_with_mass
    {q ρ p : ℝ} (hρ : ρ < 1)
    (h : ∀ ε : ℝ, 0 < ε →
      q ≤ 1 - (p - ε) / 2 + (2 * (1 - q) + ε) / (1 - ρ)) :
    q ≤ 1 - p * (1 - ρ) / (2 * (3 - ρ)) := by
  have hd : 0 < 1 - ρ := by linarith
  have he : 0 < 3 - ρ := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs := h (2 * ε) (by positivity)
  have hs' : (q - 1 + (p - 2 * ε) / 2) * (1 - ρ) ≤
      2 * (1 - q) + 2 * ε := by
    apply (le_div_iff₀ hd).mp
    linarith
  have ht : (1 - p * (1 - ρ) / (2 * (3 - ρ)) + ε) * (3 - ρ) =
      (3 - ρ) - p * (1 - ρ) / 2 + ε * (3 - ρ) := by
    field_simp
  apply (mul_le_mul_iff_left₀ he).mp
  rw [ht]
  nlinarith



def CandidateLogCylinderScreenStatementWithMass (ρ p : ℝ) : Prop :=
  ∀ (M : ℕ) (s : Finset ℕ) (η : s → Bool) (ε : ℝ), 0 < ε →
    ∃ (X m : ℕ) (t : Fin m → ℝ) (b : ℝ),
      0 < m ∧ (∀ q ∈ s, q ≤ X) ∧
      (∀ i, 0 ≤ t i ∧ ⌊Real.exp (t i)⌋₊ < X ^ 2) ∧
      (∑ i, (candidateCylinderLaw s η).real
          {ω | harperCandidateLogOld ω X (t i) < -b}) ≤
        (2 * (1 - (candidateCylinderLaw s η).real (candidateUpperEnvelope M)) + ε) * m ∧
      p - ε ≤ (candidateCylinderLaw s η).real
        {ω | ∃ i ∈ candidateRetainedIndices
            (fun ω i => harperCandidateLogOld ω X (t i)) b ρ ω,
          (M : ℝ) + b < |harperCandidateLogFresh ω X (t i)|}



theorem candidate_conditionalEnvelope_gap_of_logScreens_with_mass
    {ρ p : ℝ} (hρ : ρ < 1) (h : CandidateLogCylinderScreenStatementWithMass ρ p)
    (M : ℕ) (s : Finset ℕ) (η : s → Bool) :
    (candidateCylinderLaw s η).real (candidateUpperEnvelope M) ≤
      1 - p * (1 - ρ) / (2 * (3 - ρ)) := by
  apply candidate_envelope_gap_of_approximate_screens_with_mass hρ
  intro ε hε
  obtain ⟨X, m, t, b, hm, hs, ht, hbudget, hcross⟩ := h M s η ε hε
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact candidate_measureReal_log_envelope_le_of_absolute_crossing
    X t (fun i => (ht i).1) (fun i => (ht i).2)
    (candidateCylinderLaw_gridFreshFlip s η X (fun i => ⌊Real.exp (t i)⌋₊) hs)
    M b ρ (p - ε)
    (2 * (1 - (candidateCylinderLaw s η).real (candidateUpperEnvelope M)) + ε)
    hρ (by simpa only [Fintype.card_fin] using hbudget) hcross



theorem erdos1144_of_candidateLogCylinderScreenStatementWithMass
    {ρ p : ℝ} (hρ : ρ < 1) (hp : 0 < p)
    (h : CandidateLogCylinderScreenStatementWithMass ρ p) : Erdos1144 := by
  apply erdos1144_of_candidateConditionalEnvelopeGap
  intro M
  have hd : 0 < 1 - ρ := by linarith
  have he : 0 < 3 - ρ := by linarith
  let δ := p * (1 - ρ) / (2 * (3 - ρ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · intro s η
    have hg := candidate_conditionalEnvelope_gap_of_logScreens_with_mass hρ h M s η
    exact hg.trans (sub_le_sub_left (min_le_right _ _) 1)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationEnvelope.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144










theorem candidate_integral_finset_f_sq (s : Finset ℕ)
    (hs : ∀ n ∈ s, 1 ≤ n) :
    (∫ ω, (∑ n ∈ s, f ω n) ^ 2 ∂mu) =
      ∑ m ∈ s, ∑ n ∈ s, squareIndicator (m * n) := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      exact integral_f_mul_f_eq_squareIndicator (hs m hm) (hs n hn)
    · intro n _
      exact integrable_f_mul_f m n
  · intro m _
    exact integrable_finsetSum _ fun n _ ↦ integrable_f_mul_f m n

theorem candidate_integral_finset_f_sq_mono {s t : Finset ℕ}
    (hst : s ⊆ t) (ht : ∀ n ∈ t, 1 ≤ n) :
    (∫ ω, (∑ n ∈ s, f ω n) ^ 2 ∂mu) ≤
      ∫ ω, (∑ n ∈ t, f ω n) ^ 2 ∂mu := by
  rw [candidate_integral_finset_f_sq s (fun n hn ↦ ht n (hst hn)),
    candidate_integral_finset_f_sq t ht]
  calc
    _ ≤ ∑ m ∈ s, ∑ n ∈ t, squareIndicator (m * n) := by
      apply Finset.sum_le_sum
      intro m _
      exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun n _ _ ↦ squareIndicator_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hst
      (fun m _ _ ↦ Finset.sum_nonneg fun n _ ↦ squareIndicator_nonneg _)

theorem candidate_S_sub_eq_sum_Ioc (ω : Omega) {M N : ℕ} (hMN : M ≤ N) :
    S ω N - S ω M = ∑ n ∈ Finset.Ioc M N, f ω n := by
  have hd : Finset.Icc 1 N \ Finset.Icc 1 M = Finset.Ioc M N := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hs := Finset.sum_sdiff (s₁ := Finset.Icc 1 M) (f := f ω) (Finset.Icc_subset_Icc_right hMN)
  rw [hd] at hs
  unfold S
  linarith


theorem candidate_integral_S_sub_sq_mono {A M N B : ℕ}
    (hAM : A ≤ M) (hMN : M ≤ N) (hNB : N ≤ B) :
    (∫ ω, (S ω N - S ω M) ^ 2 ∂mu) ≤
      ∫ ω, (S ω B - S ω A) ^ 2 ∂mu := by
  simp_rw [candidate_S_sub_eq_sum_Ioc _ hMN,
    candidate_S_sub_eq_sum_Ioc _ (hAM.trans (hMN.trans hNB))]
  exact candidate_integral_finset_f_sq_mono (Finset.Ioc_subset_Ioc hAM hNB)
    (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega)


theorem candidateLogWindowSecondMoment_mono {a u v b : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    candidateLogWindowSecondMoment u v ≤ candidateLogWindowSecondMoment a b := by
  unfold candidateLogWindowSecondMoment
  simp_rw [div_pow, integral_div]
  have hmono := candidate_integral_S_sub_sq_mono
    (Nat.floor_mono (Real.exp_le_exp.mpr hau))
    (Nat.floor_mono (Real.exp_le_exp.mpr huv))
    (Nat.floor_mono (Real.exp_le_exp.mpr hvb))
  apply div_le_div₀ (integral_nonneg (fun _ ↦ sq_nonneg _)) hmono
    (sq_pos_of_pos (Real.exp_pos _))
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) 2

theorem candidate_integrable_S_sub_sq (M N : ℕ) :
    Integrable (fun ω ↦ (S ω N - S ω M) ^ 2) mu := by
  have hN := (memLp_two_iff_integrable_sq (measurable_S N).aestronglyMeasurable).mpr
    (integrable_S_sq N)
  have hM := (memLp_two_iff_integrable_sq (measurable_S M).aestronglyMeasurable).mpr
    (integrable_S_sq M)
  exact (hN.sub hM).integrable_sq



theorem candidate_logProcess_difference_sq_le_window {a u v b : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    (∫ ω, (harperCandidateLogProcess ω v - harperCandidateLogProcess ω u) ^ 2 ∂mu) ≤
      2 * candidateLogWindowSecondMoment a b + (b - a) ^ 2 / 2 * candidateLogSecondMoment u := by
  let r := Real.exp (-(v - u) / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrd : 1 - r ≤ (v - u) / 2 := by
    have he := Real.add_one_le_exp (-(v - u) / 2)
    dsimp only [r]
    linarith
  have hsq : (r - 1) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    have hlen : 0 ≤ b - a := by linarith
    have hsub : 0 ≤ 1 - r := by linarith
    have hmax : 1 - r ≤ (b - a) / 2 := by linarith
    nlinarith [sq_nonneg ((b - a) / 2 - (1 - r))]
  let J : Omega → ℝ := fun ω ↦
    (S ω ⌊Real.exp v⌋₊ - S ω ⌊Real.exp u⌋₊) / Real.exp (u / 2)
  have hid (ω : Omega) :
      harperCandidateLogProcess ω v - harperCandidateLogProcess ω u =
        r * J ω + (r - 1) * harperCandidateLogProcess ω u := by
    simp only [candidate_logProcess_eq_S_div_exp, J, r]
    have he : Real.exp (-(v - u) / 2) * Real.exp (v / 2) = Real.exp (u / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [neg_div] at he
    field_simp
    rw [← he]
    ring
  have hp (ω : Omega) :
      (harperCandidateLogProcess ω v - harperCandidateLogProcess ω u) ^ 2 ≤
        2 * J ω ^ 2 + (b - a) ^ 2 / 2 * harperCandidateLogProcess ω u ^ 2 := by
    rw [hid]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hJ := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (J ω))
    have hA := mul_le_mul_of_nonneg_right hsq (sq_nonneg (harperCandidateLogProcess ω u))
    nlinarith [sq_nonneg (r * J ω - (r - 1) * harperCandidateLogProcess ω u)]
  have hJi : Integrable (fun ω ↦ J ω ^ 2) mu := by
    simp only [J, div_pow]
    exact (candidate_integrable_S_sub_sq _ _).div_const _
  have hAi := candidate_integrable_logProcess_sq u
  have hDi : Integrable (fun ω ↦
      (harperCandidateLogProcess ω v - harperCandidateLogProcess ω u) ^ 2) mu := by
    simpa only [show u + (v - u) = v by ring] using
      candidate_integrable_logProcess_translation_sq (v - u) u
  have hi := integral_mono hDi ((hJi.const_mul 2).add (hAi.const_mul ((b - a) ^ 2 / 2))) hp
  change _ ≤ ∫ ω, 2 * J ω ^ 2 + (b - a) ^ 2 / 2 * harperCandidateLogProcess ω u ^ 2 ∂mu at hi
  rw [integral_add (hJi.const_mul 2) (hAi.const_mul ((b - a) ^ 2 / 2)),
    integral_const_mul, integral_const_mul] at hi
  have hwin := candidateLogWindowSecondMoment_mono hau huv hvb
  change (∫ ω, J ω ^ 2 ∂mu) ≤ candidateLogWindowSecondMoment a b at hwin
  change _ ≤ 2 * candidateLogWindowSecondMoment a b + (b - a) ^ 2 / 2 * (∫ ω, _ ∂mu)
  linarith


end Erdos.Problem1144

end
