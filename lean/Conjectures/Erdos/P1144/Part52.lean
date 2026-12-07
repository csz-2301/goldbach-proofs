import Conjectures.Erdos.P1144.Part51
import Conjectures.Erdos.P1144.Part35
import Mathlib.Data.Fin.Tuple.Sort
import Conjectures.Erdos.P1144.Part50
import Conjectures.Erdos.P1144.Part25
import Conjectures.Erdos.P1144.Part49
import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part41
import Conjectures.Erdos.P1144.Part43
import Conjectures.Erdos.P1144.Part42
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part45
import Conjectures.Erdos.P1144.Part19
import Conjectures.Erdos.P1144.Part14

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTerminalIntegral.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open Erdos.Problem520
open scoped BigOperators Topology

namespace Erdos.Problem1144




theorem candidate_exists_rankinLogBallot_nearDiagonal_integral_le_polynomial :
    ∃ C > 0, ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∀ start n gap y : ℕ,
      J ≤ start → 0 < n → harperBlockEndpoint (start + n + gap) ≤ y →
      y < harperBlockEndpoint (start + n + gap + 1) →
      (1 + 4 * V) * Real.log 4 ≤ Real.log y →
      (4 : ℝ) ^ gap ≤ (n : ℝ) ^ 3 →
      ∀ ha : 0 ≤ 4 * V / Real.log (y : ℝ),
      (∫ ts in harperTerminalNearDiagonalStrip n,
        harperRankinTwoHeightCorrelation y (4 * V / Real.log y) ts.1 ts.2 *
          (harperRankinTwoHeightCubeLaw y (4 * V / Real.log y) ha ts.1 ts.2).real
            (harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.1 ∩
              harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod (volume.restrict harperLowerVerticalBand)) ≤
          C * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
            (4 : ℝ) ^ start * (n : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀, J, hpoint⟩ := candidate_exists_rankinLogBallot_terminal_correlation_probability_le
  refine ⟨C₀ / 3, by positivity, J, ?_⟩
  intro V hV start n gap y hstart hn hlow hupp hsize hgap ha
  let R := candidateRankinNormalizerRatioConstant * (1 + 4 * V)
  have hR : 0 ≤ R := mul_nonneg candidateRankinNormalizerRatioConstant_pos.le (by linarith)
  let f : ℝ × ℝ → ℝ := fun ts =>
    harperRankinTwoHeightCorrelation y (4 * V / Real.log y) ts.1 ts.2 *
      (harperRankinTwoHeightCubeLaw y (4 * V / Real.log y) ha ts.1 ts.2).real
        (harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.1 ∩
          harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.2)
  have hC : 0 ≤ C₀ * R ^ 72 * (4 : ℝ) ^ start :=
    mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hR _)) (by positivity)
  have hf : ∀ ts, 0 ≤ f ts := fun ts => mul_nonneg
    (harperRankinTwoHeightCorrelation_pos y ha ts.1 ts.2).le measureReal_nonneg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfrac : (4 : ℝ) ^ gap / (n : ℝ) ^ 4 ≤ (n : ℝ)⁻¹ := by
    calc
      _ ≤ (n : ℝ) ^ 3 / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right hgap (by positivity)
      _ = _ := by field_simp
  have hb (ts : ℝ × ℝ) (ht : ts.1 ∈ harperLowerVerticalBand)
      (hs : ts.2 ∈ harperLowerVerticalBand) :
      f ts ≤ (C₀ * R ^ 72 * (4 : ℝ) ^ start) * (2 : ℝ) ^ n * (n : ℝ)⁻¹ := by
    have h := hpoint V hV start n gap y hstart hn hlow hupp hsize ts.1 ht ts.2 hs ha
    calc
      _ ≤ C₀ * R ^ 72 * (4 : ℝ) ^ (start + gap) * (2 : ℝ) ^ n / (n : ℝ) ^ 4 := h
      _ = (C₀ * R ^ 72 * (4 : ℝ) ^ start * (2 : ℝ) ^ n) *
        ((4 : ℝ) ^ gap / (n : ℝ) ^ 4) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hC (by positivity))
  have h := integral_harperTerminalNearDiagonalStrip_le_of_bound n hn f
    (C₀ * R ^ 72 * (4 : ℝ) ^ start) hC hf hb
  convert h using 1 <;> ring



theorem candidate_eventually_terminalGap_absorbed (gap : ℕ) :
    ∀ᶠ n : ℕ in atTop, (4 : ℝ) ^ gap ≤ (n : ℝ) ^ 3 := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact h.eventually_ge_atTop _

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceSymmetryReduction.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section

private theorem density_product_nonneg (Y : ℕ) (ω : Omega) {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  apply Finset.prod_nonneg
  intro i hi
  rw [candidate_eulerBandSquaredWeight_eq_norm_sq]
  positivity



theorem candidate_integrableOn_screened_euler_product (Y : ℕ) (ω : Omega) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    IntegrableOn (fun x : Fin n → ℝ => ∏ i, candidateEulerBandSquaredWeight Y ω (x i))
      (candidateCovarianceHeightCell start N W H s ω ε z δ) := by
  have hi : Integrable (candidateEulerBandSquaredWeight Y ω) (volume.restrict (Icc (-H) H)) := by
    rw [show candidateEulerBandSquaredWeight Y ω = (fun t => ‖candidateEulerAngularApprox Y 0 ω t‖ ^ 2)
      from funext (candidate_eulerBandSquaredWeight_eq_norm_sq Y ω)]
    exact ((candidate_continuous_criticalEulerAngularApprox Y ω).norm.pow 2).integrableOn_Icc
  have hp := Integrable.fintype_prod (fun _ : Fin n => hi)
  rw [← Measure.restrict_pi_pi] at hp
  have hp' : IntegrableOn (fun x : Fin n → ℝ => ∏ i, candidateEulerBandSquaredWeight Y ω (x i))
      (univ.pi fun _ => Icc (-H) H) := hp
  apply hp'.mono_set
  intro x hx i hi
  exact abs_le.mp (hx.1 i).1

private theorem finite_cover_integral_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} {f : X → ℝ} {A : Set X} (hA : MeasurableSet A)
    (hi : IntegrableOn f A μ) (hf : ∀ x, 0 ≤ f x)
    (E : I → Set X) (hE : ∀ i, MeasurableSet (E i)) (hc : ∀ x ∈ A, ∃ i, x ∈ E i) :
    (∫ x in A, f x ∂μ) ≤ ∑ i, ∫ x in A ∩ E i, f x ∂μ := by
  classical
  have hiE (i : I) : Integrable ((A ∩ E i).indicator f) μ :=
    (hi.mono_set inter_subset_left).integrable_indicator (hA.inter (hE i))
  have h := integral_mono_ae (hi.integrable_indicator hA)
    (integrable_finsetSum Finset.univ fun i _ => hiE i) (ae_of_all _ fun x => ?_)
  · rw [integral_indicator hA, integral_finsetSum Finset.univ fun i _ => hiE i] at h
    simpa only [integral_indicator (hA.inter (hE _))] using h
  · by_cases hx : x ∈ A
    · obtain ⟨i, hix⟩ := hc x hx
      rw [indicator_of_mem hx]
      calc
        f x = (A ∩ E i).indicator f x := (indicator_of_mem (show x ∈ A ∩ E i from ⟨hx, hix⟩) f).symm
        _ ≤ ∑ j, (A ∩ E j).indicator f x :=
          Finset.single_le_sum (fun j _ => show 0 ≤ (A ∩ E j).indicator f x from
            indicator_nonneg (fun y _ => hf y) x) (mem_univ i)
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => hf _) x


def candidateCovariancePositiveHeights (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}


def candidateCovarianceOrderedPositiveHeights (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ Monotone x}

private theorem measurable_positive (n : ℕ) : MeasurableSet (candidateCovariancePositiveHeights n) := by
  unfold candidateCovariancePositiveHeights
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

private theorem measurable_ordered (n : ℕ) : MeasurableSet (candidateCovarianceOrderedPositiveHeights n) := by
  change MeasurableSet ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x : Fin n → ℝ | Monotone x})
  refine (measurable_positive n).inter ?_
  change MeasurableSet {x : Fin n → ℝ | ∀ i j, i ≤ j → x i ≤ x j}
  simp_rw [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun hij => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)




theorem candidate_integral_screened_euler_le_reflected_positive (Y : ℕ) (ω : Omega) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    (∫ x in candidateCovarianceHeightCell start N W H s ω ε z δ,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i)) ≤
    ∑ b : Fin n → Bool,
      ∫ x in candidateCovarianceHeightCell start N W H s ω (candidateCovarianceReflectedSigns ε b) z δ ∩
          candidateCovariancePositiveHeights n,
        ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  classical
  have hc : ∀ x : Fin n → ℝ, ∃ b : Fin n → Bool,
      x ∈ candidateCovarianceReflect n b ⁻¹' candidateCovariancePositiveHeights n := by
    intro x
    refine ⟨fun i => decide (x i < 0), ?_⟩
    intro i
    by_cases hi : x i < 0
    · simpa [candidateCovarianceReflect, hi] using (neg_nonneg.mpr hi.le)
    · simpa [candidateCovarianceReflect, hi] using (le_of_not_gt hi)
  have h := finite_cover_integral_le
    (candidate_measurableSet_covarianceHeightCell start N W H s ω ε z δ)
    (candidate_integrableOn_screened_euler_product Y ω start N W H s ε z δ)
    (density_product_nonneg Y ω)
    (fun b : Fin n → Bool => candidateCovarianceReflect n b ⁻¹' candidateCovariancePositiveHeights n)
    (fun b => (measurable_positive n).preimage (candidateCovarianceReflect n b).measurable)
    (fun x hx => hc x)
  convert h using 1
  apply Finset.sum_congr rfl
  intro b hb
  exact (candidate_integral_screened_euler_reflect Y ω start N W H s ε z δ b (measurable_positive n)).symm

private theorem permute_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    candidateCovariancePermute p x i = x (p i) := by
  simp [candidateCovariancePermute, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]



theorem candidate_integral_positive_euler_le_ordered (Y : ℕ) (ω : Omega) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    (∫ x in candidateCovarianceHeightCell start N W H s ω ε z δ ∩
        candidateCovariancePositiveHeights n,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i)) ≤
    ∑ p : Equiv.Perm (Fin n),
      ∫ x in candidateCovarianceHeightCell start N W H s ω (fun i => ε (p i)) z δ ∩
          candidateCovarianceOrderedPositiveHeights n,
        ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  classical
  let O := candidateCovarianceOrderedPositiveHeights n
  have hO : MeasurableSet O := measurable_ordered n
  have hc : ∀ x ∈ candidateCovarianceHeightCell start N W H s ω ε z δ ∩
      candidateCovariancePositiveHeights n, ∃ p : Equiv.Perm (Fin n),
      x ∈ candidateCovariancePermute p ⁻¹' O := by
    intro x hx
    refine ⟨Tuple.sort x, ?_, ?_⟩
    · intro i
      rw [permute_apply]
      exact hx.2 _
    · intro i j hij
      simp only [permute_apply]
      exact Tuple.monotone_sort x hij
  have h := finite_cover_integral_le
    ((candidate_measurableSet_covarianceHeightCell start N W H s ω ε z δ).inter (measurable_positive n))
    ((candidate_integrableOn_screened_euler_product Y ω start N W H s ε z δ).mono_set inter_subset_left)
    (density_product_nonneg Y ω)
    (fun p : Equiv.Perm (Fin n) => candidateCovariancePermute p ⁻¹' O)
    (fun p => hO.preimage (candidateCovariancePermute p).measurable) hc
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro p hp
  have he := candidate_integral_screened_euler_permute Y ω start N W H s ε z δ p.symm
    ((measurable_positive n).inter (hO.preimage (candidateCovariancePermute p).measurable))
  have hpre : candidateCovariancePermute p.symm ⁻¹'
      (candidateCovariancePositiveHeights n ∩ candidateCovariancePermute p ⁻¹' O) = O := by
    ext x
    change ((∀ i, candidateCovariancePermute p.symm x i ≥ 0) ∧
      candidateCovariancePermute p (candidateCovariancePermute p.symm x) ∈ O) ↔ x ∈ O
    have hinv : candidateCovariancePermute p (candidateCovariancePermute p.symm x) = x := by
      funext i
      simp only [permute_apply, Equiv.symm_apply_apply]
    rw [hinv]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨?_, hx⟩
      intro i
      rw [permute_apply]
      exact hx.1 _
  rw [hpre] at he
  simpa only [Set.inter_assoc, Equiv.symm_symm] using he



theorem candidate_integral_screened_euler_le_reflected_ordered (Y : ℕ) (ω : Omega) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    (∫ x in candidateCovarianceHeightCell start N W H s ω ε z δ,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i)) ≤
    ∑ b : Fin n → Bool, ∑ p : Equiv.Perm (Fin n),
      ∫ x in candidateCovarianceHeightCell start N W H s ω
          (fun i => candidateCovarianceReflectedSigns ε b (p i)) z δ ∩
          candidateCovarianceOrderedPositiveHeights n,
        ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  apply (candidate_integral_screened_euler_le_reflected_positive Y ω start N W H s ε z δ).trans
  exact Finset.sum_le_sum fun b hb =>
    candidate_integral_positive_euler_le_ordered Y ω start N W H s (candidateCovarianceReflectedSigns ε b) z δ



theorem candidate_covariance_effectiveRowSigns_unit (k : ℕ) (b : Fin (k + k) → Bool)
    (p : Equiv.Perm (Fin (k + k))) (i : Fin (k + k)) :
    candidateCovarianceReflectedSigns (candidateCovarianceInitialSigns k) b (p i) = 1 ∨
      candidateCovarianceReflectedSigns (candidateCovarianceInitialSigns k) b (p i) = -1 :=
  candidate_covarianceReflectedSigns_unit (candidateCovarianceInitialSigns k) b
    (candidate_covarianceInitialSigns_unit k) (p i)



theorem candidate_restrict_window_screenedHeightSet (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) :
    (volume.restrict (Icc (-H) H)).restrict (candidateCovarianceScreenedHeightSet start N W H s ω) =
      volume.restrict (candidateCovarianceScreenedHeightSet start N W H s ω) := by
  rw [Measure.restrict_restrict (candidate_measurableSet_screenedHeightSet start N W H s ω)]
  congr 1
  exact inter_eq_left.mpr fun t ht => abs_le.mp ht.1



theorem candidate_integral_row_screenedSquaredDensity_le_reflected_ordered
    (Y : ℕ) (ω : Omega) (k : ℕ) (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (z δ : ℝ) :
    (∫ x in {x | |candidateRowPowerFrequency id x - z| ≤ δ},
      candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
      ∂candidateRowPowerMeasure ((volume.restrict (Icc (-H) H)).restrict
        (candidateCovarianceScreenedHeightSet start N W H s ω)) k) ≤
    ∑ b : Fin (k + k) → Bool, ∑ p : Equiv.Perm (Fin (k + k)),
      ∫ x in candidateCovarianceHeightCell start N W H s ω
          (fun i => candidateCovarianceReflectedSigns (candidateCovarianceInitialSigns k) b (p i)) z δ ∩
          candidateCovarianceOrderedPositiveHeights (k + k),
        ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  rw [candidate_restrict_window_screenedHeightSet, candidate_integral_row_screenedSquaredDensity_eq_cell]
  exact candidate_integral_screened_euler_le_reflected_ordered Y ω start N W H s
    (candidateCovarianceInitialSigns k) z δ

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRetainedComparison.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateRetainedEulerWhiteCrossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y start N d M : ℕ) (W : ℝ) (s : Finset ℕ) (u : ι → ℝ)
    (T B : ℝ) (J : Omega → Finset ι) (K : ℝ) (ω : Omega) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (candidateWeightedGram volume
      (fun i => candidateEulerScreenWhiteKernel y ω
        (candidateCovarianceRetainedFrequencySet start N d M W s ω) T B (u i))
      (fun _ => 1))).real {x | ∃ i ∈ J ω, K < |x i|}





theorem candidate_retainedEuler_band_selected_crossing_le
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (q : Finset ℕ) (η : q → Bool) (y start N d M : ℕ) (W : ℝ) (s : Finset ℕ)
    (u : ι → ℝ) {H T : ℝ} (hH : (M : ℝ) ≤ H) (hT : 0 < T) (B : ℝ)
    (J : Omega → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, candidateRetainedEulerWhiteCrossing y start N d M W s u T B J (K + ε) ω
      ∂candidateCylinderLaw q η) ≤
    (∫ ω, candidateEulerBandWhiteCrossing y u H T B J K ω ∂candidateCylinderLaw q η) +
      (candidateCylinderLaw q η).real (candidateCovarianceCommonMeshEvent start N M W)ᶜ +
      4 * Real.log (2 * Fintype.card ι) *
        (∫ ω, candidateCovarianceRetainedError y start N d M W T s ω ∂mu) /
          (mu.real (candidateCylinder q η) * ε ^ 2) + 1 / (2 * Fintype.card ι) := by
  let S := candidateCovarianceRetainedFrequencySet start N d M W s
  have hS := candidate_measurableSet_retainedFrequencyGraph start N d M W s
  have hc := candidateCylinderLaw_integral_nonneg_le q η
    (candidate_integrable_retainedError y start N d M W T s)
    (candidate_retainedError_nonneg y start N d M W hT.le s)
  have h := candidate_integral_gaussian_gram_selected_crossing_log_variance_on_le
    (candidateCylinderLaw q η) volume
    (fun i ω => candidateEulerBandWhiteKernel y ω H T B (u i))
    (fun i ω => candidateEulerScreenWhiteKernel y ω (S ω) T B (u i))
    (fun i => candidate_measurable_eulerBandWhiteKernel y H T B (u i))
    (fun i => candidate_measurable_eulerScreenWhiteKernel_joint y S hS T B (u i))
    (fun ω i => candidate_memLp_eulerBandWhiteKernel y ω H B (u i) hT)
    (fun ω i => candidate_memLp_eulerScreenWhiteKernel y ω
      (candidate_measurableSet_retainedFrequencySet start N d M W s ω) H
      (candidate_retainedFrequencySet_subset_band start N d M W s ω hH) B (u i) hT)
    J hJ (candidateCovarianceCommonMeshEvent start N M W)
    (candidate_measurableSet_covarianceCommonMesh start N M W)
    (candidateCovarianceRetainedError y start N d M W T s) hc.1
    (candidate_retainedError_nonneg y start N d M W hT.le s)
    (fun ω hω i => by simpa only [sub_sq_comm] using
      candidate_retainedWhiteKernel_distance_le y start N d M W s hω hH hT B (u i)) K hε
  have hlog : 0 ≤ Real.log (2 * Fintype.card ι) := Real.log_nonneg (by
    have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith)
  have he := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc.2 (by positivity : 0 ≤ 4 * Real.log (2 * Fintype.card ι)))
    (sq_nonneg ε)
  have he' : 4 * Real.log (2 * Fintype.card ι) *
      (∫ ω, candidateCovarianceRetainedError y start N d M W T s ω ∂candidateCylinderLaw q η) / ε ^ 2 ≤
      4 * Real.log (2 * Fintype.card ι) *
        (∫ ω, candidateCovarianceRetainedError y start N d M W T s ω ∂mu) /
          (mu.real (candidateCylinder q η) * ε ^ 2) := by
    simpa only [← mul_div_assoc, div_div] using he
  dsimp only [candidateRetainedEulerWhiteCrossing, candidateEulerBandWhiteCrossing]
  dsimp only [S] at h
  linarith




theorem candidate_retainedEuler_white_selected_crossing_le
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (q : Finset ℕ) (η : q → Bool) (y start N d M : ℕ) (W : ℝ) (s : Finset ℕ)
    (u : ι → ℝ) {H T : ℝ} (hH : (M : ℝ) ≤ H) (hH0 : 0 < H) (hT : 0 < T) (B : ℝ)
    (hu : ∀ i, u i ≤ B) (hy : ∀ i, ⌊Real.exp (u i - T)⌋₊ ≤ y)
    (J : Omega → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (K : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ ω, candidateRetainedEulerWhiteCrossing y start N d M W s u T B J (K + ε + δ) ω
      ∂candidateCylinderLaw q η) ≤
    (∫ ω, candidateComparisonWhiteCrossing true u T J K ω ∂candidateCylinderLaw q η) +
      (candidateCylinderLaw q η).real (candidateCovarianceCommonMeshEvent start N M W)ᶜ +
      4 * Real.log (2 * Fintype.card ι) *
        (∫ ω, candidateCovarianceRetainedError y start N d M W T s ω ∂mu) /
          (mu.real (candidateCylinder q η) * ε ^ 2) + 1 / (2 * Fintype.card ι) +
      (∫ ω, candidateEulerBandWhiteTotalError y u H T B ω ∂mu) /
        (mu.real (candidateCylinder q η) * δ ^ 2) := by
  have hr := candidate_retainedEuler_band_selected_crossing_le q η y start N d M W s u
    hH hT B J hJ (K + δ) hε
  have hp := candidate_eulerBand_white_selected_crossing_le q η y u hH0 hT B hu hy J hJ K hδ
  rw [show K + δ + ε = K + ε + δ by ring] at hr
  linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceDeletionScalar.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section

private theorem prefactor_bounds {C x r L θ : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hr : 0 ≤ r) (hL : 0 ≤ L) (hθ : 1 ≤ θ)
    (hxb : x ≤ L * θ) (hrb : r ≤ L * θ) :
    candidateEulerDeletionPrefactor C x r ≤
      (Real.exp 2 * 524288 * (L + 2 * C + 6) ^ 4) * θ ^ 4 ∧
    candidateEulerTerminalDeletionPrefactor C x r ≤
      (Real.exp 2 * 8192 * (L + 2 * C + 6) ^ 3) * θ ^ 3 := by
  have hθ0 : 0 ≤ θ := by linarith
  have hb₁ : x + C + 4 ≤ (L + 2 * C + 6) * θ := by nlinarith
  have hb₂ : r + 2 * C + 6 ≤ (L + 2 * C + 6) * θ := by nlinarith
  have hb₃ : r + 2 * C + 4 ≤ (L + 2 * C + 6) * θ := by nlinarith
  constructor
  · unfold candidateEulerDeletionPrefactor
    calc
      _ ≤ Real.exp 2 * 524288 * ((L + 2 * C + 6) * θ) *
          ((L + 2 * C + 6) * θ) ^ 2 * ((L + 2 * C + 6) * θ) := by gcongr
      _ = _ := by ring
  · unfold candidateEulerTerminalDeletionPrefactor
    calc
      _ ≤ Real.exp 2 * 8192 * ((L + 2 * C + 6) * θ) *
          ((L + 2 * C + 6) * θ) * ((L + 2 * C + 6) * θ) := by gcongr
      _ = _ := by ring



theorem candidate_midpoint_deletion_ratio_le {N : ℕ} (hN : 12 ≤ N) :
    2 * Real.sqrt (N : ℝ) / (Real.sqrt ((N / 2 / 3 : ℕ) : ℝ)) ^ 3 ≤
      128 / (N : ℝ) := by
  let a : ℕ := N / 2 / 3
  have ha : 0 < a := by dsimp only [a]; omega
  have hna : (N : ℝ) ≤ 16 * (a : ℝ) := by
    exact_mod_cast (show N ≤ 16 * a by dsimp only [a]; omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hsq := Real.sq_sqrt ha0.le
  have hs : Real.sqrt (N : ℝ) ≤ 4 * Real.sqrt (a : ℝ) := by
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt (16 : ℝ) = 4 by norm_num] using
      Real.sqrt_le_sqrt hna
  have hm := mul_le_mul_of_nonneg_left hna (Real.sqrt_nonneg (a : ℝ))
  change 2 * Real.sqrt (N : ℝ) / (Real.sqrt (a : ℝ)) ^ 3 ≤ 128 / (N : ℝ)
  apply (div_le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr ha0) _) hN0).mpr
  have hp := mul_le_mul_of_nonneg_right hs hN0.le
  have hcube : Real.sqrt (a : ℝ) ^ 3 = (a : ℝ) * Real.sqrt (a : ℝ) := by
    rw [pow_succ, hsq]
  rw [hcube]
  linarith



theorem candidate_terminal_deletion_ratio_le {N : ℕ} (hN : 12 ≤ N) :
    1 / (Real.sqrt ((N / 3 : ℕ) : ℝ)) ^ 3 ≤ 4 / (N : ℝ) := by
  let a : ℕ := N / 3
  have ha : 1 ≤ a := by dsimp only [a]; omega
  have hna : (N : ℝ) ≤ 4 * (a : ℝ) := by
    exact_mod_cast (show N ≤ 4 * a by dsimp only [a]; omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hsq := Real.sq_sqrt ha0.le
  have hs : 1 ≤ Real.sqrt (a : ℝ) := Real.one_le_sqrt.mpr ha1
  change 1 / (Real.sqrt (a : ℝ)) ^ 3 ≤ 4 / (N : ℝ)
  apply (div_le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr ha0) _) hN0).mpr
  have hm := mul_le_mul_of_nonneg_right hs ha0.le
  nlinarith [hsq]



theorem candidate_exists_scheduledDeletion_prefactor_bound (C : ℝ) (hC : 0 ≤ C)
    (J : ℕ) : ∃ K > 0, ∀ᶠ T : ℝ in atTop,
    let x := Real.log (Real.log (Problem520.harperBlockEndpoint
      (candidateCovarianceScheduleStart J T) : ℝ)) + 7 * Real.log (Real.log T)
    let r := Real.log (Real.log (Problem520.harperBlockEndpoint
      (candidateCovarianceScheduleStart J T) : ℝ)) + 1013 * Real.log (Real.log T)
    candidateEulerDeletionPrefactor C x r ≤ K * Real.log (Real.log T) ^ 4 ∧
      candidateEulerTerminalDeletionPrefactor C x r ≤ K * Real.log (Real.log T) ^ 4 := by
  let L := (J : ℝ) * Real.log 2 + 1015
  let K := Real.exp 2 * 524288 * (L + 2 * C + 6) ^ 4
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hq2 : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hq2.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ))]
    with T hθ hq hbase
  let θ := Real.log (Real.log T)
  change 1 ≤ θ at hθ
  let b := Real.log (Real.log (Problem520.harperBlockEndpoint
    (candidateCovarianceScheduleStart J T) : ℝ))
  have hb0 : 0 ≤ b := Real.log_nonneg (Problem520.one_le_log_harperBlockEndpoint _)
  have hb : b ≤ ((J : ℝ) * Real.log 2 + 2) * θ := by
    have hh := Real.log_le_log (lt_of_lt_of_le (by norm_num)
      (Problem520.one_le_log_harperBlockEndpoint _))
      (candidate_covarianceSchedule_start_log_bounds J hbase).2
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq.ne'),
      Real.log_pow, Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    change b ≤ (J : ℝ) * Real.log 2 + 2 * θ at hh
    have hn : 0 ≤ (J : ℝ) * Real.log 2 := by positivity
    change 1 ≤ θ at hθ
    nlinarith
  have hx : b + 7 * θ ≤ L * θ := by dsimp only [L]; nlinarith
  have hr : b + 1013 * θ ≤ L * θ := by dsimp only [L]; nlinarith
  obtain ⟨h₁, h₂⟩ := prefactor_bounds hC (by positivity : 0 ≤ b + 7 * θ)
    (by positivity : 0 ≤ b + 1013 * θ) hL hθ hx hr
  refine ⟨h₁, h₂.trans ?_⟩
  have hbase1 : 1 ≤ L + 2 * C + 6 := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have ht : θ ^ 3 ≤ θ ^ 4 := pow_le_pow_right₀ hθ (by omega)
  have hp : (L + 2 * C + 6) ^ 3 ≤ (L + 2 * C + 6) ^ 4 :=
    pow_le_pow_right₀ hbase1 (by omega)
  dsimp only [K]
  gcongr
  norm_num

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyRelativeSuffix.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144



theorem candidate_exists_gap_rankinPairedBarrier_le_gaussianRelaxed :
    ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat, ∀ shell start n y : Nat,
      J + (shell + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ lower upper R : Fin n → Real,
                (∀ x ∈ harperPairedPartialSumBarrierSet lower upper,
                  ∀ i, |(x i).1| ≤ R i ∧ |(x i).2| ≤ R i) →
                (∀ i, 2 * R i + 5 ≤
                  (1 / 16 : Real) *
                    Real.sqrt (((2 ^ (start + i.val) : Nat) : Real))) →
                (Measure.pi (fun i : Fin n ↦
                  harperRankinTwoHeightPrimeBlockVectorLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
                    (harperPairedPartialSumBarrierSet lower upper) ≤
                  4 * Real.exp 4 *
                    (Measure.pi (fun i : Fin n ↦
                      candidateRankinMatchedGaussianLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
                      (harperPairedRelaxedPartialSumBarrierSet lower upper) := by
  obtain ⟨Jpath, hpath⟩ :=
    candidate_exists_gap_rankinRelativeShiftedPath_le
  let J := max 6 Jpath
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hpath⟩ := hpath V hV
  refine ⟨gap, ?_⟩
  intro shell start n y hstart hy hσ t ht s hs hsep lower upper R
    hcoordinate hmoderate
  have hstartSix : 6 ≤ start := by
    dsimp only [J] at hstart
    omega
  have hstartPath : Jpath + (shell + 1) ≤ start := by
    dsimp only [J] at hstart
    omega
  let delta : Fin n → Real := fun i ↦
    Problem520.harperScheduledRelativeIntervalWidth (start + i.val)
  let h : Fin n → Real := fun i ↦
    harperScheduledBivariateExpansionRadius (start + i.val)
  let period : Fin n → Real := fun i ↦
    harperShiftedLatticePeriod (delta i) (h i)
  have hdelta (i : Fin n) : 0 ≤ delta i :=
    (Problem520.harperScheduledRelativeIntervalWidth_pos _).le
  have hh (i : Fin n) : 0 ≤ h i :=
    (harperScheduledBivariateExpansionRadius_pos _).le
  have hperiodPos (i : Fin n) : 0 < period i := by
    dsimp only [period, delta, h, harperShiftedLatticePeriod]
    exact add_pos_of_pos_of_nonneg
      (Problem520.harperScheduledRelativeIntervalWidth_pos _)
      (mul_nonneg (by norm_num)
        (harperScheduledBivariateExpansionRadius_pos _).le)
  have hbounded :
      ∀ x ∈ harperPairedPartialSumBarrierSet lower upper, ∀ i,
        (x i).1 ∈ Icc (-(R i)) (R i) ∧
          (x i).2 ∈ Icc (-(R i)) (R i) := by
    intro x hx i
    exact ⟨abs_le.mp (hcoordinate x hx i).1,
      abs_le.mp (hcoordinate x hx i).2⟩
  have hgeometry :
      ∀ phi : Fin n → UnitAddCircle × UnitAddCircle,
        ∃ active : Finset (Fin n → Int × Int),
          harperPairedPartialSumBarrierSet lower upper ∩
              harperShiftedPairPathCoreSet delta h phi ⊆
            ⋃ z ∈ active,
              harperShiftedPairPathCoreCell delta h phi z ∧
          (∀ z ∈ active, ∀ i,
            let j := start + i.val
            let delta :=
              Problem520.harperScheduledRelativeIntervalWidth j
            let h := harperScheduledBivariateExpansionRadius j
            let a := ((z i).1 : Real) +
              harperUnitPhaseRepresentative (phi i).1
            let b := ((z i).2 : Real) +
              harperUnitPhaseRepresentative (phi i).2
            |a * harperShiftedLatticePeriod delta h| +
                |b * harperShiftedLatticePeriod delta h| + 3 ≤
              (1 / 16 : Real) *
                Real.sqrt (((2 ^ j : Nat) : Real))) ∧
          (⋃ z ∈ active,
              harperShiftedPairPathFullCell delta h phi z) ⊆
            harperPairedRelaxedPartialSumBarrierSet lower upper := by
    intro phi
    obtain ⟨active, hcover, hmeets⟩ :=
      exists_finite_shiftedPairPathCoreCell_cover_of_bounded
        (harperPairedPartialSumBarrierSet lower upper)
        delta h R phi (fun i ↦ by
          simpa only [period] using hperiodPos i) hbounded
    refine ⟨active, hcover, ?_, ?_⟩
    · intro z hz i
      dsimp only
      obtain ⟨x, hxBarrier, hxCell⟩ := hmeets z hz
      have hxAll :
          (x i).1 ∈ harperShiftedCoreCell
              (delta i) (h i) (phi i).1 (z i).1 ∧
            (x i).2 ∈ harperShiftedCoreCell
              (delta i) (h i) (phi i).2 (z i).2 := by
        simpa only [harperShiftedPairPathCoreCell, Set.mem_pi,
          Set.mem_univ, forall_const, harperShiftedPairCoreCell,
          Set.mem_prod] using hxCell i
      have hdeltaOne : delta i ≤ 1 := by
        exact Problem520.harperScheduledRelativeIntervalWidth_le_one _
      have ha := abs_shiftedCoreCell_lower_le_abs_add_delta
        (hdelta i) hxAll.1
      have hb := abs_shiftedCoreCell_lower_le_abs_add_delta
        (hdelta i) hxAll.2
      have hxBound := hcoordinate x hxBarrier i
      have hmod := hmoderate i
      dsimp only [delta, h] at ha hb ⊢
      calc
        |(((z i).1 : Real) +
              harperUnitPhaseRepresentative (phi i).1) *
            harperShiftedLatticePeriod
              (Problem520.harperScheduledRelativeIntervalWidth
                (start + i.val))
              (harperScheduledBivariateExpansionRadius
                (start + i.val))| +
          |(((z i).2 : Real) +
              harperUnitPhaseRepresentative (phi i).2) *
            harperShiftedLatticePeriod
              (Problem520.harperScheduledRelativeIntervalWidth
                (start + i.val))
              (harperScheduledBivariateExpansionRadius
                (start + i.val))| + 3 ≤
            2 * R i + 5 := by
              nlinarith
        _ ≤ (1 / 16 : Real) *
            Real.sqrt (((2 ^ (start + i.val) : Nat) : Real)) := hmod
    · apply (iUnion_fullCells_subset_coordinateNeighborhood_of_meets
          (harperPairedPartialSumBarrierSet lower upper)
          delta h phi active hdelta hh hmeets).trans
      apply coordinateNeighborhood_pairedBarrier_subset_relaxed
        lower upper period
      · intro i
        exact (hperiodPos i).le
      · dsimp only [period, delta, h]
        exact sum_harperScheduled_shiftedLatticePeriod_le_one hstartSix
  have hraw := hpath shell start n y hstartPath hy hσ t ht s hs hsep
    (harperPairedPartialSumBarrierSet lower upper)
    (harperPairedRelaxedPartialSumBarrierSet lower upper)
    (measurableSet_harperPairedPartialSumBarrierSet lower upper)
    (by simpa only [delta, h] using hgeometry)
  apply le_four_mul_exp_four_of_harperScheduled_products
    (start := start) (n := n) hstartSix
    measureReal_nonneg measureReal_nonneg
  simpa only [harperPairedRelaxedPartialSumBarrierSet] using hraw



end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyGapSchedule.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144






theorem candidate_tendsto_energyGapPathLength_atTop (start gap : ℕ) :
    Tendsto (fun y : ℕ => Problem520.harperEconomicalPathLength y (start + gap) 0)
      atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop
    (Problem520.harperBlockEndpoint (start + gap + k))] with y hy
  have h := Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le hy
  simp only [Problem520.harperEconomicalPathLength, Problem520.harperEconomicalStart,
    Nat.add_zero]
  omega



theorem candidate_energyGapPathLength_inv_le_three_criticalScale_sq
    (start gap y : ℕ) (hy : 4 ≤ y)
    (hlarge : Problem520.harperBlockEndpoint (2 * (start + gap) + 20) ≤ y) :
    (1 : ℝ) / (Problem520.harperEconomicalPathLength y (start + gap) 0 : ℝ) ≤
      3 * harperInitialCriticalScale y ^ 2 := by
  let n := Problem520.harperEconomicalPathLength y (start + gap) 0
  have havail : 2 * (start + gap) + 24 ≤ Problem520.harperAvailableLogScale y := by
    have h := Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le hlarge
    omega
  have hn : 10 ≤ n := by
    dsimp only [n, Problem520.harperEconomicalPathLength, Problem520.harperEconomicalStart]
    omega
  have hscale := Problem520.one_add_logLogNat_le_two_mul_economicalPathLength_add_ten
    (y := y) (J := start + gap) (h := 0) (by omega) (by omega)
  change 1 + Problem520.logLogNat y ≤ 2 * (n : ℝ) + 10 at hscale
  have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hscaleThree : 1 + Problem520.logLogNat y ≤ 3 * (n : ℝ) := by linarith
  have hL := Problem520.one_add_logLogNat_pos_of_four_le hy
  have hrecip := one_div_le_one_div_of_le hL hscaleThree
  have hnNe : (n : ℝ) ≠ 0 := by linarith
  rw [harperInitialCriticalScale_sq_eq_inv hy]
  change (1 : ℝ) / (n : ℝ) ≤ 3 * (1 + Problem520.logLogNat y)⁻¹
  calc
    _ = 3 * (1 / (3 * (n : ℝ))) := by field_simp
    _ ≤ _ := by simpa only [one_div] using mul_le_mul_of_nonneg_left hrecip (by norm_num : (0 : ℝ) ≤ 3)




theorem candidate_eventually_energyGapSchedule_geometry
    (start gap : ℕ) (V : ℝ) (hV : 0 ≤ V) :
    ∀ᶠ y : ℕ in atTop,
      let n := Problem520.harperEconomicalPathLength y (start + gap) 0
      4 ≤ y ∧ 0 < n ∧
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y ∧
        y < Problem520.harperBlockEndpoint (start + n + gap + 1) ∧
        (4 : ℝ) ^ gap ≤ (n : ℝ) ^ 3 ∧
        (1 + 4 * V) * Real.log 4 ≤ Real.log (y : ℝ) ∧
        0 ≤ 4 * V / Real.log (y : ℝ) ∧
        4 * V / Real.log (y : ℝ) ≤ 1 ∧
        (1 : ℝ) / (n : ℝ) ≤ 3 * harperInitialCriticalScale y ^ 2 := by
  have hn := candidate_tendsto_energyGapPathLength_atTop start gap
  have hgap := hn.eventually (candidate_eventually_terminalGap_absorbed gap)
  have hlog : Tendsto (fun y : ℕ => Real.log (y : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
    eventually_ge_atTop (Problem520.harperBlockEndpoint (start + gap + 1)),
    eventually_ge_atTop (Problem520.harperBlockEndpoint (2 * (start + gap) + 20)),
    hgap, hlog.eventually_ge_atTop ((1 + 4 * V) * Real.log 4),
    hlog.eventually_ge_atTop (4 * V)] with y hy hroomY hlarge hg hl ha
  dsimp only
  have hroom : start + gap + 5 ≤ Problem520.harperAvailableLogScale y := by
    have h := Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le hroomY
    omega
  obtain ⟨hnpos, hlow, hupp⟩ := harperEconomicalPathLength_fixedStart_envelope hroom
  have hlogpos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  refine ⟨hy, hnpos, ?_, ?_, hg, hl, div_nonneg (by positivity) hlogpos.le,
    (div_le_one hlogpos).mpr ha,
    candidate_energyGapPathLength_inv_le_three_criticalScale_sq start gap y hy hlarge⟩
  · convert hlow using 1 <;> congr 1 <;> omega
  · convert hupp using 1 <;> congr 1 <;> omega

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapExpectation.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceHeightScreenEvent {n : ℕ} (start N : ℕ) (W : ℝ)
    (s : Finset ℕ) (t : Fin n → ℝ) : Set Problem520.Omega :=
  {ω | ∀ i, ω ∈ candidateCovarianceDStarEvent start N (t i) W ∩
    candidateCovarianceStrongScreenEvent start (t i) W s}



def candidateCovarianceOrderedResonanceRegion {n : ℕ} (H : ℝ)
    (ε : Fin n → ℤ) (z δ : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, |t i| ≤ H) ∧ |(∑ i, (ε i : ℝ) * t i) - z| ≤ δ} ∩
    candidateCovarianceOrderedPositiveHeights n


theorem candidate_measurableSet_heightScreen_joint {n : ℕ} (start N : ℕ) (W : ℝ)
    (s : Finset ℕ) : MeasurableSet {z : (Fin n → ℝ) × Problem520.Omega |
      z.2 ∈ candidateCovarianceHeightScreenEvent start N W s z.1} := by
  change MeasurableSet {z : (Fin n → ℝ) × Problem520.Omega | ∀ i : Fin n,
    z.2 ∈ candidateCovarianceDStarEvent start N (z.1 i) W ∩
      candidateCovarianceStrongScreenEvent start (z.1 i) W s}
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have hp : Measurable (fun z : (Fin n → ℝ) × Problem520.Omega => (z.1 i, z.2)) := by fun_prop
  have hd := (candidate_measurableSet_covarianceDStar_joint start N W).preimage hp
  have hs := (candidate_measurableSet_covarianceStrongScreen_joint start W s).preimage hp
  simp only [Set.preimage_setOf_eq] at hd hs
  exact hd.inter hs


theorem candidate_measurableSet_heightScreen {n : ℕ} (start N : ℕ) (W : ℝ)
    (s : Finset ℕ) (t : Fin n → ℝ) :
    MeasurableSet (candidateCovarianceHeightScreenEvent start N W s t) := by
  have h := (candidate_measurableSet_heightScreen_joint (n := n) start N W s).preimage
    (measurable_const.prodMk measurable_id : Measurable (fun ω : Problem520.Omega => (t, ω)))
  simp only [Set.preimage_setOf_eq, id_eq] at h
  exact h


theorem candidate_measurableSet_orderedResonanceRegion {n : ℕ} (H : ℝ)
    (ε : Fin n → ℤ) (z δ : ℝ) :
    MeasurableSet (candidateCovarianceOrderedResonanceRegion H ε z δ) := by
  change MeasurableSet (({t : Fin n → ℝ | ∀ i, |t i| ≤ H} ∩
    {t : Fin n → ℝ | |(∑ i, (ε i : ℝ) * t i) - z| ≤ δ}) ∩
    ({t : Fin n → ℝ | ∀ i, 0 ≤ t i} ∩ {t : Fin n → ℝ | Monotone t}))
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · change MeasurableSet {t : Fin n → ℝ | ∀ i, |t i| ≤ H}
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).abs measurable_const
    · exact measurableSet_le (by fun_prop) measurable_const
  · apply MeasurableSet.inter
    · change MeasurableSet {t : Fin n → ℝ | ∀ i, 0 ≤ t i}
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    · change MeasurableSet {x : Fin n → ℝ | ∀ i j, i ≤ j → x i ≤ x j}
      simp_rw [setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun hij => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)


def candidateCovarianceScreenedEulerProduct (Y start N : ℕ) (W : ℝ) (s : Finset ℕ) {n : ℕ}
    (z : (Fin n → ℝ) × Problem520.Omega) : ℝ :=
  {z : (Fin n → ℝ) × Problem520.Omega | z.2 ∈ candidateCovarianceHeightScreenEvent start N W s z.1}.indicator
    (fun z => ∏ i, candidateEulerBandSquaredWeight Y z.2 (z.1 i)) z





theorem candidate_integrable_screenedEulerProduct (Y start N : ℕ) (W : ℝ) (s : Finset ℕ)
    {n : ℕ} (I : Set (Fin n → ℝ)) :
    Integrable (candidateCovarianceScreenedEulerProduct Y start N W s (n := n))
      ((volume.restrict I).prod Problem520.μ) := by
  unfold candidateCovarianceScreenedEulerProduct
  apply Integrable.indicator _ (candidate_measurableSet_heightScreen_joint start N W s)
  have hm : Measurable (fun z : (Fin n → ℝ) × Problem520.Omega =>
      ∏ i, candidateEulerBandSquaredWeight Y z.2 (z.1 i)) := by
    apply Finset.measurable_fun_prod
    intro i hi
    have h := (Problem520.measurable_harperEulerDensity_div_cauchyKernel_joint Y).comp
      (by fun_prop : Measurable (fun z : (Fin n → ℝ) × Problem520.Omega => (z.1 i, z.2)))
    simpa only [Function.comp_def, candidateEulerBandSquaredWeight] using h
  have hbase := Problem520.integrable_one_div_harperCauchyKernel.const_mul
    (Problem520.harperEulerDensityUniformBound Y)
  change Integrable (fun t : ℝ => Problem520.harperEulerDensityUniformBound Y *
    (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2))) at hbase
  have hk := Integrable.fintype_prod (fun _ : Fin n => hbase)
  change Integrable (fun t : Fin n → ℝ =>
    ∏ i, Problem520.harperEulerDensityUniformBound Y *
      (1 / ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2))) at hk
  have hmajor := (hk.integrableOn (s := I)).mul_prod (integrable_const (1 : ℝ) (μ := Problem520.μ))
  apply hmajor.mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    dsimp only [candidateEulerBandSquaredWeight]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i hi =>
      div_nonneg (Problem520.harperEulerDensity_nonneg Y z.2 (z.1 i)) (by positivity))]
    simp only [mul_one]
    apply Finset.prod_le_prod₀
    · intro i hi
      exact div_nonneg (Problem520.harperEulerDensity_nonneg Y z.2 (z.1 i)) (by positivity)
    · intro i hi
      simpa only [candidateEulerBandSquaredWeight, mul_one_div] using
        div_le_div_of_nonneg_right (Problem520.harperEulerDensity_le_uniformBound Y z.2 (z.1 i))
          (by positivity : 0 ≤ (1 / 2 : ℝ) ^ 2 + (z.1 i) ^ 2)

private theorem integral_screenedProduct_eq (Y : ℕ) (ω : Problem520.Omega) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    (∫ t in candidateCovarianceOrderedResonanceRegion H ε z δ,
      candidateCovarianceScreenedEulerProduct Y start N W s (t, ω)) =
    ∫ t in candidateCovarianceHeightCell start N W H s ω ε z δ ∩
        candidateCovarianceOrderedPositiveHeights n,
      ∏ i, candidateEulerBandSquaredWeight Y ω (t i) := by
  have hR := candidate_measurableSet_orderedResonanceRegion H ε z δ
  have hG : MeasurableSet {t : Fin n → ℝ | ω ∈ candidateCovarianceHeightScreenEvent start N W s t} :=
    by
      have h := (candidate_measurableSet_heightScreen_joint (n := n) start N W s).preimage
        (measurable_id.prodMk measurable_const : Measurable (fun t : Fin n → ℝ => (t, ω)))
      simp only [Set.preimage_setOf_eq, id_eq] at h
      exact h
  have hcell : candidateCovarianceOrderedResonanceRegion H ε z δ ∩
      {t : Fin n → ℝ | ω ∈ candidateCovarianceHeightScreenEvent start N W s t} =
      candidateCovarianceHeightCell start N W H s ω ε z δ ∩ candidateCovarianceOrderedPositiveHeights n := by
    ext t
    simp only [candidateCovarianceOrderedResonanceRegion, candidateCovarianceHeightCell,
      candidateCovarianceScreenedHeightSet, candidateCovarianceHeightScreenEvent, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨⟨⟨hb, hr⟩, ho⟩, hs⟩
      exact ⟨⟨fun i => ⟨hb i, (hs i).1, (hs i).2⟩, hr⟩, ho⟩
    · rintro ⟨⟨hs, hr⟩, ho⟩
      exact ⟨⟨⟨fun i => (hs i).1, hr⟩, ho⟩, fun i => ⟨(hs i).2.1, (hs i).2.2⟩⟩
  have hf : (fun t => candidateCovarianceScreenedEulerProduct Y start N W s (t, ω)) =
      {t : Fin n → ℝ | ω ∈ candidateCovarianceHeightScreenEvent start N W s t}.indicator
        (fun t => ∏ i, candidateEulerBandSquaredWeight Y ω (t i)) := by
    funext t
    by_cases ht : ω ∈ candidateCovarianceHeightScreenEvent start N W s t <;>
      simp [candidateCovarianceScreenedEulerProduct, ht]
  rw [hf, integral_indicator hG, Measure.restrict_restrict hG,
    Set.inter_comm, hcell]


theorem candidate_integrable_ordered_screened_euler_integral (Y : ℕ) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    Integrable (fun ω => ∫ t in candidateCovarianceHeightCell start N W H s ω ε z δ ∩
      candidateCovarianceOrderedPositiveHeights n,
      ∏ i, candidateEulerBandSquaredWeight Y ω (t i)) Problem520.μ := by
  simpa only [integral_screenedProduct_eq] using
    (candidate_integrable_screenedEulerProduct Y start N W s
      (candidateCovarianceOrderedResonanceRegion H ε z δ)).integral_prod_right

private theorem integral_omega_screenedProduct_eq (Y start N : ℕ) (W : ℝ) (s : Finset ℕ)
    {n : ℕ} (t : Fin n → ℝ) :
    (∫ ω, candidateCovarianceScreenedEulerProduct Y start N W s (t, ω) ∂Problem520.μ) =
      (∫ ω in candidateCovarianceHeightScreenEvent start N W s t,
        ∏ i, Problem520.harperEulerDensity Y ω (t i) ∂Problem520.μ) /
        ∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2) := by
  have hs := candidate_measurableSet_heightScreen start N W s t
  rw [← integral_div, ← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    by_cases hω : ω ∈ candidateCovarianceHeightScreenEvent start N W s t
    · simp [candidateCovarianceScreenedEulerProduct, hω,
        candidateEulerBandSquaredWeight, Finset.prod_div_distrib]
    · simp [candidateCovarianceScreenedEulerProduct, hω]



theorem candidate_integrableOn_ordered_height_expectation (Y : ℕ) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    IntegrableOn (fun t =>
      (∫ ω in candidateCovarianceHeightScreenEvent start N W s t,
        ∏ i, Problem520.harperEulerDensity Y ω (t i) ∂Problem520.μ) /
        ∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2))
      (candidateCovarianceOrderedResonanceRegion H ε z δ) := by
  have hh := (candidate_integrable_screenedEulerProduct Y start N W s
    (candidateCovarianceOrderedResonanceRegion H ε z δ)).integral_prod_left
  simp only [integral_omega_screenedProduct_eq] at hh
  exact hh




theorem candidate_integral_ordered_screened_euler_eq_height_expectation (Y : ℕ) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ) :
    (∫ ω, (∫ t in candidateCovarianceHeightCell start N W H s ω ε z δ ∩
        candidateCovarianceOrderedPositiveHeights n,
      ∏ i, candidateEulerBandSquaredWeight Y ω (t i)) ∂Problem520.μ) =
    ∫ t in candidateCovarianceOrderedResonanceRegion H ε z δ,
      (∫ ω in candidateCovarianceHeightScreenEvent start N W s t,
        ∏ i, Problem520.harperEulerDensity Y ω (t i) ∂Problem520.μ) /
        ∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2) := by
  simp_rw [← integral_screenedProduct_eq Y _ start N W H s ε z δ]
  rw [← integral_integral_swap (f := fun t ω => candidateCovarianceScreenedEulerProduct Y start N W s (t, ω))
    (candidate_integrable_screenedEulerProduct Y start N W s
      (candidateCovarianceOrderedResonanceRegion H ε z δ))]
  apply integral_congr_ae
  exact ae_of_all _ fun t => integral_omega_screenedProduct_eq Y start N W s t




theorem candidate_exists_allScreened_gap_product_moment_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ n start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W →
    ∀ t : Fin (n + 1) → ℝ, Monotone t →
      (∀ i, 0 ≤ t i ∧ t i ≤ candidateCovarianceHeightWindow start / 2) →
    let y := Problem520.harperBlockEndpoint stop
    let g := fun i : Fin n => t i.succ - t i.castSucc
    (∫ ω in candidateCovarianceHeightScreenEvent start (stop - start) W
        (Finset.Icc (a - start) (stop - start)) t,
      ∏ i : Fin (n + 1), Problem520.harperEulerDensity y ω (t i) ∂Problem520.μ) ≤
      candidateCovarianceGapMomentFactor C D start (n + 1) *
        (Real.log (y : ℝ) / Real.log 3) *
        ∏ i : Fin n, Real.log (y : ℝ) * candidateCovarianceGapEnvelope start stop (g i) *
          candidateCovarianceGapSaving a W (g i) ^ 2 := by
  obtain ⟨C, D, hC, hD, J, hbound⟩ := candidate_exists_screened_gap_product_moment_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro n start stop a hstart hsa has W hW t hmono ht
  dsimp only
  let y := Problem520.harperBlockEndpoint stop
  let E := {ω | ∀ i : Fin n, ω ∈
      candidateCovarianceDStarEvent start (stop - start) (t i.castSucc) W ∩
      candidateCovarianceStrongScreenEvent start (t i.castSucc) W
        (Finset.Icc (a - start) (stop - start))}
  have hE : MeasurableSet E :=
    candidate_measurableSet_heightScreen start (stop - start) W
      (Finset.Icc (a - start) (stop - start)) (fun i : Fin n => t i.castSucc)
  have hi : Integrable (fun ω => ∏ i : Fin (n + 1), Problem520.harperEulerDensity y ω (t i))
      Problem520.μ := by
    have hm := Finset.measurable_prod univ (fun i _ =>
      (Problem520.stronglyMeasurable_harperEulerDensity y (t i)).measurable)
    apply Integrable.of_bound hm.aestronglyMeasurable
      (Problem520.harperEulerDensityUniformBound y ^ (n + 1))
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
        Problem520.harperEulerDensity_nonneg y ω (t i))]
      simpa using Finset.prod_le_prod₀ (s := univ)
        (g := fun _ : Fin (n + 1) => Problem520.harperEulerDensityUniformBound y)
        (fun i _ => Problem520.harperEulerDensity_nonneg y ω (t i))
        (fun i _ => Problem520.harperEulerDensity_le_uniformBound y ω (t i))
  apply le_trans _ (hbound n start stop a hstart hsa has W hW t hmono ht)
  rw [← integral_indicator (candidate_measurableSet_heightScreen _ _ _ _ _)]
  apply integral_mono_of_nonneg
    (ae_of_all _ fun ω => indicator_nonneg (fun ω _ => Finset.prod_nonneg fun i _ =>
      Problem520.harperEulerDensity_nonneg y ω (t i)) ω) (hi.indicator hE)
  have hsub : candidateCovarianceHeightScreenEvent start (stop - start) W
      (Finset.Icc (a - start) (stop - start)) t ⊆ E := fun ω hω i => hω i.castSucc
  exact ae_of_all _ fun ω => Set.indicator_le_indicator_of_subset
    hsub
    (fun ω => Finset.prod_nonneg fun i _ => Problem520.harperEulerDensity_nonneg y ω (t i)) ω

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledDeletionBudget.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceScheduleSelected (J : ℕ) (T : ℝ) : Finset ℕ :=
  Finset.Icc (candidateCovarianceScheduleLength J T / 2)
    (candidateCovarianceScheduleLength J T)



theorem candidate_exists_scheduledDeletionBudget_le (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (J : ℕ) : ∃ K > 0, ∀ᶠ T : ℝ in atTop,
    let N := candidateCovarianceScheduleLength J T
    candidateCovarianceFrequencyDeletionBudget C (Real.log T)
      (candidateCovarianceScheduleStart J T) N (N / 2)
      ((candidateCovarianceScheduleSelected J T).erase N) +
    candidateCovarianceTerminalDeletionBudget D (Real.log T)
      (candidateCovarianceScheduleStart J T) N ≤
        K * Real.log (Real.log T) ^ 4 / Real.log T := by
  obtain ⟨P, hP, hp⟩ := candidate_exists_scheduledDeletion_prefactor_bound C hC J
  obtain ⟨Q, hQ, hq⟩ := candidate_exists_scheduledDeletion_prefactor_bound D hD J
  let A := Real.exp (16 * (1 + (Real.log 4 + 4) / Real.log 2)) + 1
  let U := 1 / Real.log 2 + 1
  let V := 2 * Real.log 2
  let R := 2 * Real.log (Problem520.harperBlockEndpoint 0 : ℝ)
  let K := A * U + 128 * P * V + 64 * U * R + 4 * Q * V + 64 * R
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hR : 0 < R := by
    have := Problem520.one_le_log_harperBlockEndpoint 0
    dsimp only [R]; linarith
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  have hq2 : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [hp, hq, candidate_eventually_covarianceSchedule_length_log_bounds J,
    (candidate_covarianceSchedule_length_tendsto J).eventually_ge_atTop 12,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    hq2.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ))]
    with T hpT hqT hNlog hN hq1 hθ1 hbase
  let q := Real.log T
  let θ := Real.log q
  let N := candidateCovarianceScheduleLength J T
  let start := candidateCovarianceScheduleStart J T
  let s := (candidateCovarianceScheduleSelected J T).erase N
  let x := Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 7 * θ
  let r := Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 1013 * θ
  change 1 ≤ q at hq1
  change 1 ≤ θ at hθ1
  change 12 ≤ N at hN
  change q / 2 ≤ (N : ℝ) * Real.log 2 ∧ (N : ℝ) * Real.log 2 ≤ q at hNlog
  change candidateEulerDeletionPrefactor C x r ≤ P * θ ^ 4 ∧ _ at hpT
  change _ ∧ candidateEulerTerminalDeletionPrefactor D x r ≤ Q * θ ^ 4 at hqT
  have hq0 : 0 < q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hθ4 : 1 ≤ θ ^ 4 := one_le_pow₀ hθ1
  have hNp : (N + 1 : ℕ) ≤ U * q := by
    have hh := (le_div_iff₀ hlog2).mpr hNlog.2
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [U]
    simp only [div_eq_mul_inv, one_mul] at hh ⊢
    nlinarith
  have hNi : 1 / (N : ℝ) ≤ V / q := by
    apply (div_le_div_iff₀ hN0 hq0).mpr
    dsimp only [V]
    nlinarith [hNlog.1]
  have hdy : (1 / 2 : ℝ) ^ start ≤ R / q ^ 2 :=
    candidate_covarianceSchedule_dyadic_le J hq0 hbase
  have hcard : (s.card : ℝ) ≤ (N + 1 : ℕ) := by
    have hh : s ⊆ Finset.range (N + 1) := by
      intro j hj
      have hj' := (Finset.mem_erase.mp hj).2
      have hjN : j ≤ N := (Finset.mem_Icc.mp hj').2
      exact Finset.mem_range.mpr (by omega)
    exact_mod_cast (Finset.card_le_card hh).trans_eq (Finset.card_range _)
  have hmesh : A * (N + 1 : ℕ) / q ^ 2 ≤ (A * U) * θ ^ 4 / q := by
    calc
      _ ≤ A * (U * q) / q ^ 2 := by gcongr
      _ = A * U / q := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hθ4) hq0.le
  have hratio : 2 * Real.sqrt (N : ℝ) / Real.sqrt ((N / 2 / 3 : ℕ) : ℝ) ^ 3 ≤
      (128 * V) / q := by
    apply (candidate_midpoint_deletion_ratio_le hN).trans
    convert mul_le_mul_of_nonneg_left hNi (by norm_num : (0 : ℝ) ≤ 128) using 1 <;> ring
  have hint : candidateEulerDeletionPrefactor C x r *
      (2 * Real.sqrt (N : ℝ) / Real.sqrt ((N / 2 / 3 : ℕ) : ℝ) ^ 3) ≤
      (128 * P * V) * θ ^ 4 / q := by
    calc
      _ ≤ (P * θ ^ 4) * ((128 * V) / q) :=
        mul_le_mul hpT.1 hratio (by positivity) (by positivity)
      _ = _ := by ring
  have hcarddy : (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start) ≤
      (64 * U * R) * θ ^ 4 / q := by
    calc
      _ ≤ (U * q) * (64 * (R / q ^ 2)) := by
        apply mul_le_mul (hcard.trans hNp) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hdy (by norm_num)
      _ = 64 * U * R / q := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hθ4) hq0.le
  have htratio : 1 / Real.sqrt ((N / 3 : ℕ) : ℝ) ^ 3 ≤ (4 * V) / q := by
    apply (candidate_terminal_deletion_ratio_le hN).trans
    convert mul_le_mul_of_nonneg_left hNi (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> ring
  have hterm : candidateEulerTerminalDeletionPrefactor D x r /
      Real.sqrt ((N / 3 : ℕ) : ℝ) ^ 3 ≤ (4 * Q * V) * θ ^ 4 / q := by
    calc
      _ = candidateEulerTerminalDeletionPrefactor D x r *
        (1 / Real.sqrt ((N / 3 : ℕ) : ℝ) ^ 3) := by ring
      _ ≤ (Q * θ ^ 4) * ((4 * V) / q) :=
        mul_le_mul hqT.2 htratio (by positivity) (by positivity)
      _ = _ := by ring
  have hsmall : 64 * (1 / 2 : ℝ) ^ start ≤ (64 * R) * θ ^ 4 / q := by
    calc
      _ ≤ 64 * (R / q ^ 2) := mul_le_mul_of_nonneg_left hdy (by norm_num)
      _ ≤ 64 * (R / q) := by gcongr; nlinarith
      _ = 64 * R / q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hθ4) hq0.le
  change candidateCovarianceFrequencyDeletionBudget C q start N (N / 2) s +
    candidateCovarianceTerminalDeletionBudget D q start N ≤ K * θ ^ 4 / q
  unfold candidateCovarianceFrequencyDeletionBudget candidateCovarianceTerminalDeletionBudget
  change A * (N + 1 : ℕ) / q ^ 2 +
      (candidateEulerDeletionPrefactor C x r *
        (2 * Real.sqrt (N : ℝ) / Real.sqrt ((N / 2 / 3 : ℕ) : ℝ) ^ 3) +
        (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) +
      (candidateEulerTerminalDeletionPrefactor D x r /
        Real.sqrt ((N / 3 : ℕ) : ℝ) ^ 3 + 64 * (1 / 2 : ℝ) ^ start) ≤ _
  calc
    _ ≤ (A * U) * θ ^ 4 / q + ((128 * P * V) * θ ^ 4 / q +
        (64 * U * R) * θ ^ 4 / q) +
        ((4 * Q * V) * θ ^ 4 / q + (64 * R) * θ ^ 4 / q) := by linarith
    _ = _ := by dsimp only [K]; ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyRegressionBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144


theorem candidate_exists_rankinScheduledCovariance_geometric_suffix :
    ∃ K > 0, ∃ J : ℕ, ∀ shell start m y : ℕ,
      J + (shell + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + m) ≤ y →
        ∀ σ : ℝ, ∀ hσ : 0 ≤ σ, ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : ℝ) ^ (shell + 1) < |t - s| → ∀ i : Fin m,
              |harperRankinTwoHeightBlockCoordinateCovariance y
                (Problem520.harperScheduledPrimeBlock y (start + i.val)) σ hσ t s t s| ≤
                K * (1 / 2 : ℝ) ^ i.val := by
  obtain ⟨c, hc, C, hC, Jcov, hcov⟩ :=
    candidate_exists_rankinScheduledCovariance_postCoherence_geometric
  obtain ⟨c', hc', C', hC', Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1
    (eventually_harperScheduledThetaEnvelope_le_geometric hc hC.le)
  let K : ℝ := 395 + 7 * C
  refine ⟨K, by dsimp [K]; positivity, max Jcov (max Jerr Jtheta), ?_⟩
  intro shell start m y hstart hy σ hσ t ht s hs hsep i
  let j := start + i.val
  have hjEnd : j + 1 ≤ start + m := by dsimp [j]; omega
  have hyj : Problem520.harperBlockEndpoint (j + 1) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint hjEnd).trans hy
  have hjCov : Jcov + (shell + 1) ≤ j := by dsimp [j]; omega
  have hjErr : Jerr ≤ j := by dsimp [j]; omega
  have hjTheta : Jtheta ≤ j := by dsimp [j]; omega
  have hcovj := hcov shell j y hjCov hyj σ hσ t ht s hs hsep
  have hthetaJ := htheta j hjTheta
  have hsquareMass : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j := (herr j hjErr y hyj).2.2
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
      |harperRankinTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) σ hσ t s t s| ≤
        K * (1 / 2 : Real) ^ i.val := by
    calc
      |harperRankinTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) σ hσ t s t s| ≤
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
  exact hq


theorem candidate_rankinMatchedGaussian_relaxedSuffixGuard_probability_le
    {d m y : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s L : ℝ) (hL : 0 ≤ L)
    (hlambda : ∀ i, |candidateRankinRegressionCoefficient y (S i) σ hσ t s| ≤
      L * (1 / 2 : ℝ) ^ i.val)
    (hvarianceLower : ∀ i, (1 / 4 : ℝ) ≤
      (candidateRankinTwoHeightCoordinateVarianceNNReal y (S i) σ hσ t s t : ℝ))
    (hvarianceUpper : ∀ i,
      (candidateRankinTwoHeightCoordinateVarianceNNReal y (S i) σ hσ t s t : ℝ) ≤ 1 / 2)
    (hresidualLower : ∀ i, (1 / 4 : ℝ) ≤
      (candidateRankinRegressionResidualVariance y (S i) σ hσ t s : ℝ))
    (hresidualUpper : ∀ i,
      (candidateRankinRegressionResidualVariance y (S i) σ hσ t s : ℝ) ≤ 1 / 2) :
    (Measure.pi (fun i ↦ candidateRankinMatchedGaussianLaw y (S i) σ hσ t s)).real
      (harperPairedRelaxedSuffixGuardPathEvent d m) ≤
        (4096 * 68 * (536 * L + 68)) * ((d + 1 : ℕ) : ℝ)^2 * (m : ℝ)⁻¹ := by
  let variance : Fin m → ℝ≥0 := fun i ↦
    candidateRankinTwoHeightCoordinateVarianceNNReal y (S i) σ hσ t s t
  let residual : Fin m → ℝ≥0 := fun i ↦
    candidateRankinRegressionResidualVariance y (S i) σ hσ t s
  let lam : Fin m → ℝ := fun i ↦ candidateRankinRegressionCoefficient y (S i) σ hσ t s
  have hmap := map_harperPairPathZipCLM_regressedGaussian_eq_pi variance residual lam
  change (Measure.pi (fun i ↦ harperGaussianRegressionBlockLaw
    (variance i) (residual i) (lam i))).real _ ≤ _
  rw [← hmap, map_measureReal_apply (harperPairPathZipCLM m).measurable
    (measurableSet_harperPairedRelaxedSuffixGuardPathEvent d m)]
  exact harperRegressedGaussianTwoWalk_relaxedSuffixGuard_probability_le
    hm variance residual lam L hL hlambda
    (fun i ↦ by exact_mod_cast hvarianceLower i)
    (fun i ↦ by exact_mod_cast hvarianceUpper i)
    (fun i ↦ by exact_mod_cast hresidualLower i)
    (fun i ↦ by exact_mod_cast hresidualUpper i)



theorem candidate_exists_gap_rankinMatchedGaussian_relaxedSuffixGuard_le :
    ∃ L > 0, ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ,
      ∀ shell start d m y : ℕ, 0 < m → J + (shell + 1) ≤ start →
        Problem520.harperBlockEndpoint (start + m + gap) ≤ y →
          ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ),
            ∀ t ∈ harperLowerVerticalBand, ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : ℝ) ^ (shell + 1) < |t - s| →
                (Measure.pi (fun i : Fin m ↦ candidateRankinMatchedGaussianLaw y
                  (Problem520.harperScheduledPrimeBlock y (start + i.val))
                  (4 * V / Real.log (y : ℝ)) hσ t s)).real
                  (harperPairedRelaxedSuffixGuardPathEvent d m) ≤
                    (4096 * 68 * (536 * L + 68)) * ((d + 1 : ℕ) : ℝ)^2 * (m : ℝ)⁻¹ := by
  obtain ⟨K, hK, Jcov, hcov⟩ := candidate_exists_rankinScheduledCovariance_geometric_suffix
  obtain ⟨Jparams, hparams⟩ := candidate_exists_gap_rankinMatchedGaussian_parameters
  refine ⟨4 * K, by positivity, max Jcov Jparams, ?_⟩
  intro V hV
  obtain ⟨gap, hparams⟩ := hparams V hV
  refine ⟨gap, ?_⟩
  intro shell start d m y hm hstart hy hσ t ht s hs hsep
  have hnear : Problem520.harperBlockEndpoint (start + m) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hq := hcov shell start m y (by omega) hnear _ hσ t ht s hs hsep
  have hp (i : Fin m) := hparams shell (start + i.val) y (by omega)
    ((Problem520.monotone_harperBlockEndpoint (by omega)).trans hy) hσ t ht s hs hsep
  dsimp only at hp
  apply candidate_rankinMatchedGaussian_relaxedSuffixGuard_probability_le
    hm (fun i ↦ Problem520.harperScheduledPrimeBlock y (start + i.val)) _ hσ t s
    (4 * K) (by positivity)
  · intro i
    unfold candidateRankinRegressionCoefficient
    rw [abs_div, abs_of_pos (hp i).1, div_le_iff₀ (hp i).1]
    have hAi := (hp i).2.1
    change (1 / 4 : ℝ) ≤ harperRankinTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) _ hσ t s t t at hAi
    have hscale : 0 ≤ K * (1 / 2 : ℝ)^i.val := by positivity
    nlinarith [hq i, mul_le_mul_of_nonneg_left hAi hscale]
  · exact fun i ↦ (hp i).2.1
  · exact fun i ↦ (hp i).2.2.1
  · exact fun i ↦ (hp i).2.2.2.1
  · exact fun i ↦ (hp i).2.2.2.2.1

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapExpectedIntegral.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceGapProductProfile (start stop a : ℕ) (W : ℝ) (n : ℕ)
    (g : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i : Fin n, candidateCovarianceGapEnvelope start stop (g i.castSucc) *
    candidateCovarianceGapSaving a W (g i.castSucc) ^ 2


theorem candidate_measurable_gapSaving (a : ℕ) (W : ℝ) :
    Measurable (candidateCovarianceGapSaving a W) := by
  unfold candidateCovarianceGapSaving
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const


theorem candidate_measurable_gapProductProfile (start stop a : ℕ) (W : ℝ) (n : ℕ) :
    Measurable (candidateCovarianceGapProductProfile start stop a W n) := by
  apply Finset.measurable_fun_prod
  intro i hi
  exact (((candidate_continuous_gapEnvelope start stop).measurable.comp
    (measurable_pi_apply i.castSucc)).mul
    (((candidate_measurable_gapSaving a W).comp (measurable_pi_apply i.castSucc)).pow_const 2))


theorem candidate_gapProductProfile_nonneg (start stop a : ℕ) (W : ℝ) (n : ℕ)
    (g : Fin (n + 1) → ℝ) : 0 ≤ candidateCovarianceGapProductProfile start stop a W n g :=
  Finset.prod_nonneg fun i hi => mul_nonneg (candidate_gapEnvelope_nonneg start stop _) (sq_nonneg _)

private theorem saving_sq_bound (a : ℕ) (W g : ℝ) :
    candidateCovarianceGapSaving a W g ^ 2 ≤ max ((W ^ 1000)⁻¹ ^ 2) ((W ^ 6) ^ 2) := by
  unfold candidateCovarianceGapSaving
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _



theorem candidate_integrableOn_gapProductProfile (start stop a : ℕ) (W M : ℝ) (n : ℕ) :
    IntegrableOn (candidateCovarianceGapProductProfile start stop a W n)
      (Set.univ.pi fun _ : Fin (n + 1) => Icc (0 : ℝ) M) := by
  let K := Real.log (Problem520.harperBlockEndpoint stop : ℝ) *
    max ((W ^ 1000)⁻¹ ^ 2) ((W ^ 6) ^ 2)
  have hb (g : Fin (n + 1) → ℝ) : candidateCovarianceGapProductProfile start stop a W n g ≤ K ^ n := by
    calc
      _ ≤ ∏ _i : Fin n, K := Finset.prod_le_prod₀
        (fun i hi => mul_nonneg (candidate_gapEnvelope_nonneg start stop _) (sq_nonneg _))
        (fun i hi => mul_le_mul (candidate_gapEnvelope_le_top start stop _)
          (saving_sq_bound a W _) (sq_nonneg _)
          ((Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num)))
      _ = _ := by simp
  change Integrable _ ((Measure.pi fun _ : Fin (n + 1) => volume).restrict _)
  rw [Measure.restrict_pi_pi]
  apply (integrable_const (K ^ n)).mono'
    (candidate_measurable_gapProductProfile start stop a W n).aestronglyMeasurable
  exact ae_of_all _ fun g => by
    rw [Real.norm_eq_abs, abs_of_nonneg (candidate_gapProductProfile_nonneg start stop a W n g)]
    exact hb g


theorem candidate_inverse_product_cauchy_le (n : ℕ) (t : Fin n → ℝ) :
    1 / (∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2)) ≤ (4 : ℝ) ^ n := by
  calc
    _ = ∏ i, (1 / ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2)) := by simp [Finset.prod_div_distrib]
    _ ≤ ∏ _i : Fin n, (4 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        apply (div_le_iff₀ (by positivity : 0 < (1 / 2 : ℝ) ^ 2 + (t i) ^ 2)).mpr
        nlinarith [sq_nonneg (t i)]
    _ = _ := by simp

private theorem region_subset_orderedBox {n : ℕ} (M : ℝ) (σ : Fin n → ℤ) (z δ : ℝ) :
    candidateCovarianceOrderedResonanceRegion M σ z δ ⊆ candidateOrderedHeightBox n M := by
  intro t ht
  refine ⟨ht.2.2, fun i => ⟨ht.2.1 i, ?_⟩⟩
  exact (le_abs_self _).trans (ht.1.1 i)





theorem candidate_exists_ordered_screened_euler_le_gap_integral :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ n start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W → ∀ M : ℝ, M ≤ candidateCovarianceHeightWindow start / 2 →
    ∀ σ : Fin (n + 1) → ℤ, ∀ z δ : ℝ,
    let Y := Problem520.harperBlockEndpoint stop
    (∫ ω, (∫ t in candidateCovarianceHeightCell start (stop - start) W M
          (Finset.Icc (a - start) (stop - start)) ω σ z δ ∩
          candidateCovarianceOrderedPositiveHeights (n + 1),
        ∏ i, candidateEulerBandSquaredWeight Y ω (t i)) ∂Problem520.μ) ≤
      ((4 : ℝ) ^ (n + 1) * candidateCovarianceGapMomentFactor C D start (n + 1) *
        Real.log (Y : ℝ) ^ (n + 1) / Real.log 3) *
      ∫ g in Set.univ.pi (fun _ : Fin (n + 1) => Icc (0 : ℝ) M),
        {g : Fin (n + 1) → ℝ | |(∑ i, (candidateGapCoefficients n σ i : ℝ) * g i) - z| ≤ δ}.indicator
          (candidateCovarianceGapProductProfile start stop a W n) g := by
  obtain ⟨C, D, hC, hD, J, hmoment⟩ := candidate_exists_allScreened_gap_product_moment_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro n start stop a hstart hsa has W hW M hM σ z δ
  dsimp only
  let Y := Problem520.harperBlockEndpoint stop
  let L := Real.log (Y : ℝ)
  let B := candidateCovarianceGapMomentFactor C D start (n + 1) * L ^ (n + 1) / Real.log 3
  let K := (4 : ℝ) ^ (n + 1) * B
  let s := Finset.Icc (a - start) (stop - start)
  let R := candidateCovarianceOrderedResonanceRegion M σ z δ
  let A := {g : Fin (n + 1) → ℝ | |(∑ i, (candidateGapCoefficients n σ i : ℝ) * g i) - z| ≤ δ}
  let P := candidateCovarianceGapProductProfile start stop a W n
  let e := fun t : Fin (n + 1) → ℝ =>
    (∫ ω in candidateCovarianceHeightScreenEvent start (stop - start) W s t,
      ∏ i, Problem520.harperEulerDensity Y ω (t i) ∂Problem520.μ) /
      ∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2)
  have hL : 0 ≤ L := (Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (candidate_gapMomentFactor_nonneg C D start _) (pow_nonneg hL _)) (by positivity)
  have hK : 0 ≤ K := mul_nonneg (by positivity) hB
  have hR : MeasurableSet R := candidate_measurableSet_orderedResonanceRegion M σ z δ
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have he : IntegrableOn e R :=
    candidate_integrableOn_ordered_height_expectation Y start (stop - start) W M s σ z δ
  have hFi : IntegrableOn (fun g => K * A.indicator P g)
      (Set.univ.pi fun _ : Fin (n + 1) => Icc (0 : ℝ) M) :=
    ((candidate_integrableOn_gapProductProfile start stop a W M n).indicator hA).const_mul K
  have hFn (g : Fin (n + 1) → ℝ) : 0 ≤ K * A.indicator P g :=
    mul_nonneg hK (indicator_nonneg (fun g hg => candidate_gapProductProfile_nonneg start stop a W n g) _)
  have hpoint (t : Fin (n + 1) → ℝ) (ht : t ∈ candidateOrderedHeightBox (n + 1) M) :
      R.indicator e t ≤ K * A.indicator P (candidateGapCoordinates (n + 1) t) := by
    by_cases htr : t ∈ R
    · have hres : candidateGapCoordinates (n + 1) t ∈ A := by
        change |(∑ i, (candidateGapCoefficients n σ i : ℝ) * candidateGapCoordinates (n + 1) t i) - z| ≤ δ
        rw [← candidate_signedHeights_eq_gapCoefficients]
        exact htr.1.2
      rw [indicator_of_mem htr, indicator_of_mem hres]
      have hm := hmoment n start stop a hstart hsa has W hW t ht.1
        (fun i => ⟨(ht.2 i).1, (ht.2 i).2.trans hM⟩)
      dsimp only at hm
      have hprod : (∏ i : Fin n, L * candidateCovarianceGapEnvelope start stop (t i.succ - t i.castSucc) *
          candidateCovarianceGapSaving a W (t i.succ - t i.castSucc) ^ 2) =
          L ^ n * P (candidateGapCoordinates (n + 1) t) := by
        simp only [P, candidateCovarianceGapProductProfile, candidateGapCoordinates_apply_gap]
        simp_rw [mul_assoc, Finset.prod_mul_distrib]
        simp
      have hm' : (∫ ω in candidateCovarianceHeightScreenEvent start (stop - start) W s t,
          ∏ i, Problem520.harperEulerDensity Y ω (t i) ∂Problem520.μ) ≤
          B * P (candidateGapCoordinates (n + 1) t) := by
        change _ ≤ _ at hm
        change (∫ ω in candidateCovarianceHeightScreenEvent start (stop - start) W s t,
          ∏ i, Problem520.harperEulerDensity Y ω (t i) ∂Problem520.μ) ≤
          candidateCovarianceGapMomentFactor C D start (n + 1) * (L / Real.log 3) *
            (∏ i : Fin n, L * candidateCovarianceGapEnvelope start stop (t i.succ - t i.castSucc) *
              candidateCovarianceGapSaving a W (t i.succ - t i.castSucc) ^ 2) at hm
        rw [hprod] at hm
        convert hm using 1 <;> dsimp only [B] <;> rw [pow_succ] <;> ring
      have hden : 0 ≤ ∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2) := by positivity
      calc
        e t ≤ (B * P (candidateGapCoordinates (n + 1) t)) /
            (∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2)) := div_le_div_of_nonneg_right hm' hden
        _ = (B * P (candidateGapCoordinates (n + 1) t)) *
            (1 / (∏ i, ((1 / 2 : ℝ) ^ 2 + (t i) ^ 2))) := by ring
        _ ≤ (B * P (candidateGapCoordinates (n + 1) t)) * (4 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (candidate_inverse_product_cauchy_le (n + 1) t)
            (mul_nonneg hB (candidate_gapProductProfile_nonneg start stop a W n _))
        _ = _ := by dsimp only [K]; ring
    · rw [indicator_of_notMem htr]
      exact hFn _
  have hg := candidate_integral_orderedHeightBox_le_gap_box (n + 1) M (R.indicator e)
    (fun g => K * A.indicator P g) (he.integrable_indicator hR).integrableOn hFi
    (fun g hg => hFn g) hpoint
  have hsub : R ∩ candidateOrderedHeightBox (n + 1) M = R :=
    inter_eq_left.mpr (region_subset_orderedBox M σ z δ)
  rw [integral_indicator hR, Measure.restrict_restrict hR, hsub, integral_const_mul] at hg
  rw [candidate_integral_ordered_screened_euler_eq_height_expectation]
  convert hg using 1 <;> dsimp only [K, B, L, Y, R, e, A, P, s] <;> ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledRetainedError.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceScheduledRetainedError (J : ℕ) (T : ℝ) : Omega → ℝ :=
  candidateCovarianceRetainedError (candidateEulerTopCutoff T)
    (candidateCovarianceScheduleStart J T) (candidateCovarianceScheduleLength J T)
    (candidateCovarianceScheduleDepth T) (candidateCovarianceScheduleHeight T)
    (Real.log T) T (candidateCovarianceScheduleSelected J T)




theorem candidate_exists_scheduledRetainedError_integral_le :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∃ K > 0, ∀ᶠ T : ℝ in atTop,
      (∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu) ≤
        K * Real.log (Real.log T) ^ 4 / Real.log T := by
  obtain ⟨C, hC, D, hD, J₀, hb⟩ := candidate_exists_retainedError_integral_bound
  refine ⟨J₀, ?_⟩
  intro J hJ
  obtain ⟨P, hP, hdel⟩ := candidate_exists_scheduledDeletionBudget_le C D hC hD J
  let Z := Real.exp (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2)
  let R := 2 * Real.log (Problem520.harperBlockEndpoint 0 : ℝ)
  let K := (Z / (2 * Real.pi)) * (8 * R + 2 + 2 * Real.pi * P)
  have hZ : 0 < Z := Real.exp_pos _
  have hR : 0 < R := by
    have := Problem520.one_le_log_harperBlockEndpoint 0
    dsimp only [R]; linarith
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hq2 : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [hdel, candidate_eventually_covarianceSchedule_geometry J,
    eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    hq2.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ))]
    with T hdelT hg hTbase hθ hbase
  obtain ⟨hT1, hq1, hstart, hN6, hstrong, hstop, ha3, hk, hlo, hd, hM0, hwin⟩ := hg
  let q := Real.log T
  let θ := Real.log q
  let N := candidateCovarianceScheduleLength J T
  let start := candidateCovarianceScheduleStart J T
  let M := candidateCovarianceScheduleHeight T
  let y := candidateEulerTopCutoff T
  let s := candidateCovarianceScheduleSelected J T
  have hT : 0 < T := by linarith
  change 1 ≤ q at hq1
  change 1 ≤ θ at hθ
  have hq : 0 < q := by linarith
  have hθ4 : 1 ≤ θ ^ 4 := one_le_pow₀ hθ
  have hM : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMsq : q ^ 2 ≤ (M : ℝ) := (candidate_covarianceSchedule_height_bounds T).1
  have hy2 : 2 ≤ y := (by norm_num : 2 ≤ 16).trans
    (Problem520.harperBlockEndpoint_ge_sixteen _)
  have hY : Problem520.harperBlockEndpoint (start + N) ≤ y := by
    have hst : start ≤ candidateEulerTopIndex T := hstrong.le.trans hstop
    have he : start + N = candidateEulerTopIndex T := by
      dsimp only [N, candidateCovarianceScheduleLength, start] at *
      omega
    exact le_of_eq (congrArg Problem520.harperBlockEndpoint he)
  have hstart' : J₀ + candidateCovarianceScheduleDepth T ≤ start := by
    dsimp only [start, candidateCovarianceScheduleStart]; omega
  have ha : 3 ≤ N / 2 := by change 6 ≤ N at hN6; omega
  have hscreen : ∀ j ∈ s, N / 2 ≤ j ∧ j ≤ N := by
    intro j hj
    exact Finset.mem_Icc.mp hj
  have hnum := hb (candidateCovarianceScheduleDepth T) start M hstart'
    (by dsimp only [M]; omega) (by change 2 * (M : ℝ) ≤ _ at hwin; linarith)
    N (N / 2) (by change 6 ≤ N at hN6; omega) ha s hscreen y hY q T hq1 hT
  have hn : Problem520.primeEnergyNormalizer y / (2 * Real.pi * T) ≤ Z / (2 * Real.pi) := by
    have hm := (Problem520.primeEnergyNormalizer_le_mertensConstant_mul_log hy2).trans
      (mul_le_mul_of_nonneg_left (candidateEulerTopCutoff_log_bounds hTbase).2 hZ.le)
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * T)).mpr
    convert hm using 1 <;> dsimp only [Z] <;> field_simp
  have hlow : (1 / 2 : ℝ) ^ (candidateCovarianceScheduleDepth T + 1) ≤ R / q := by
    have hh := candidate_covarianceSchedule_dyadic_le 0 hq hbase
    simp only [candidateCovarianceScheduleStart, Nat.zero_add] at hh
    calc
      _ ≤ (1 / 2 : ℝ) ^ candidateCovarianceScheduleDepth T :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ R / q ^ 2 := hh
      _ ≤ R / q := by gcongr; nlinarith
  have hhigh : 2 / (M : ℝ) ≤ 2 / q := by gcongr; nlinarith
  have hbracket :
      8 * (1 / 2 : ℝ) ^ (candidateCovarianceScheduleDepth T + 1) + 2 / (M : ℝ) +
        2 * Real.pi * (candidateCovarianceFrequencyDeletionBudget C q start N (N / 2) (s.erase N) +
          candidateCovarianceTerminalDeletionBudget D q start N) ≤
        (8 * R + 2 + 2 * Real.pi * P) * θ ^ 4 / q := by
    change candidateCovarianceFrequencyDeletionBudget C q start N (N / 2) (s.erase N) +
      candidateCovarianceTerminalDeletionBudget D q start N ≤ P * θ ^ 4 / q at hdelT
    have hh := mul_le_mul_of_nonneg_left hdelT (by positivity : 0 ≤ 2 * Real.pi)
    have hl : 8 * (R / q) ≤ 8 * R * θ ^ 4 / q := by
      convert div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (show 0 ≤ 8 * R by positivity) hθ4) hq.le using 1 <;> ring
    have hu : 2 / q ≤ 2 * θ ^ 4 / q :=
      div_le_div_of_nonneg_right (by linarith) hq.le
    have hl' := mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 8)
    calc
      _ ≤ 8 * R * θ ^ 4 / q + 2 * θ ^ 4 / q +
          2 * Real.pi * (P * θ ^ 4 / q) := by linarith
      _ = _ := by ring
  change (∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu) ≤ _ at hnum
  apply hnum.trans
  calc
    _ ≤ (Z / (2 * Real.pi)) * ((8 * R + 2 + 2 * Real.pi * P) * θ ^ 4 / q) :=
      mul_le_mul hn hbracket (by
        have hdi := candidate_covarianceFrequencyDeletionBudget_nonneg hC hq1 start N (N / 2)
          (s.erase N)
        have hdt := candidate_covarianceTerminalDeletionBudget_nonneg hD hq1 start N
        positivity) (by positivity)
    _ = _ := by dsimp only [K]; ring


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyMatchedDrift.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144



theorem candidate_exists_rankinRelativeDrift_geometric_half :
    ∃ J : Nat, ∀ shell baseStart d m y : Nat,
      J ≤ baseStart → shell + 1 ≤ d →
      Problem520.harperBlockEndpoint (baseStart + d + m) ≤ y →
        ∀ σ : ℝ, ∀ hσ : 0 ≤ σ, ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ i : Fin m,
                |harperRankinTwoHeightCenteredBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (baseStart + d + i.val)) σ t s t| ≤
                    (1 / 2 : Real) * (1 / 2 : Real) ^ i.val ∧
                  |harperRankinTwoHeightCenteredBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (baseStart + d + i.val)) σ s t s| ≤
                    (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
  obtain ⟨c, hc, C, hC, Jcov, hcov⟩ :=
    candidate_exists_rankinScheduledCovariance_postCoherence_geometric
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
  intro shell baseStart d m y hstart hd hy σ hσ t ht s hs hsep i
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
      |harperRankinTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y j) σ a b a| ≤
        (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
    have hcovj := hcov shell j y hJcov hyj σ hσ a haBand b hbBand hsepAB
    have hq :
        |harperRankinTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| ≤
          K * (1 / 2 : Real) ^ (baseStart + i.val) := by
      calc
        |harperRankinTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| ≤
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
      candidate_rankinTwoHeightScheduledDrift_sub_two_covariance_le
        y j hσ a b
    have htri :
        |harperRankinTwoHeightCenteredBlockDrift y
            (Problem520.harperScheduledPrimeBlock y j) σ a b a| ≤
          576 * Problem520.harperScheduledSquareMass y j +
            2 * |harperRankinTwoHeightBlockCoordinateCovariance y
              (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| := by
      calc
        |harperRankinTwoHeightCenteredBlockDrift y
            (Problem520.harperScheduledPrimeBlock y j) σ a b a| =
          |(harperRankinTwoHeightCenteredBlockDrift y
              (Problem520.harperScheduledPrimeBlock y j) σ a b a -
                2 * harperRankinTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b) +
              2 * harperRankinTwoHeightBlockCoordinateCovariance y
                (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| := by
            congr 1
            ring
        _ ≤
          |harperRankinTwoHeightCenteredBlockDrift y
              (Problem520.harperScheduledPrimeBlock y j) σ a b a -
                2 * harperRankinTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| +
            |2 * harperRankinTwoHeightBlockCoordinateCovariance y
              (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| :=
          abs_add_le _ _
        _ ≤ 576 * Problem520.harperScheduledSquareMass y j +
            2 * |harperRankinTwoHeightBlockCoordinateCovariance y
              (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)]
          exact add_le_add hcompare le_rfl
    calc
      |harperRankinTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y j) σ a b a| ≤
        576 * Problem520.harperScheduledSquareMass y j +
          2 * |harperRankinTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| := htri
      _ ≤ A * (1 / 2 : Real) ^ (baseStart + i.val) := by
        calc
          576 * Problem520.harperScheduledSquareMass y j +
              2 * |harperRankinTwoHeightBlockCoordinateCovariance y
                (Problem520.harperScheduledPrimeBlock y j) σ hσ a b a b| ≤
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
    exact hraw



theorem candidate_cumulative_rankinRelativeDrift_le_one
    {baseStart d m y : Nat} {σ t s : Real}
    (hpoint : ∀ i : Fin m,
      |harperRankinTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) σ t s t| ≤
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val ∧
        |harperRankinTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) σ s t s| ≤
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val) :
    ∀ k : Fin m,
      |∑ i ∈ Finset.Iic k,
        (candidateRankinTwoHeightBallotBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) σ t s).1| ≤ 1 ∧
      |∑ i ∈ Finset.Iic k,
        (candidateRankinTwoHeightBallotBlockDrift y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) σ t s).2| ≤ 1 := by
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
          (candidateRankinTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) σ t s).1| ≤
        ∑ i ∈ Finset.Iic k,
          |(candidateRankinTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) σ t s).1| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
        gcongr with i hi
        exact (hpoint i).1
      _ ≤ 1 := hsum
  · calc
      |∑ i ∈ Finset.Iic k,
          (candidateRankinTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) σ t s).2| ≤
        ∑ i ∈ Finset.Iic k,
          |(candidateRankinTwoHeightBallotBlockDrift y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) σ t s).2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (1 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
        gcongr with i hi
        exact (hpoint i).2
      _ ≤ 1 := hsum


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceGapIntegralEnvelope.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144





theorem candidate_integral_screenedGapBox_resonance_le
    (start stop a : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (signs : Fin (n + 1) → ℤ) (hsigns : ∀ i, signs i = 1 ∨ signs i = -1)
    (k : ℕ) (hk : 2 * k ≤ n + 1)
    {M ε W : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hW : 1 ≤ W) (m : ℤ) :
    let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
    let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
    let δ := Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
    let U := A * M + 3 * Real.log (1 + L * M)
    (∫ g in Set.univ.pi (fun _ : Fin (n + 1) => Icc (0 : ℝ) M),
      {g : Fin (n + 1) → ℝ |
        |(∑ i, (candidateGapCoefficients n signs i : ℝ) * g i) - (m : ℝ)| ≤ ε}.indicator
        (candidateCovarianceGapProductProfile start stop a W n) g) ≤
      W ^ (12 * n) * M *
        (U ^ n / W ^ (2012 * k) + 2 * ε * n * (A + 2 / δ) * U ^ (n - 1)) := by
  let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
  let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
  let δ := Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
  let U := A * M + 3 * Real.log (1 + L * M)
  let G := candidateCovarianceGapEnvelope start stop
  have hA : 0 ≤ A := (Problem520.one_le_log_harperBlockEndpoint start).trans' (by norm_num)
  have hδ : 0 < δ := Problem520.invLog_harperBlockEndpoint_pos (a - 1)
  have hGn : ∀ x, 0 ≤ G x := candidate_gapEnvelope_nonneg start stop
  have hGU : (∫ x in Icc (0 : ℝ) M, G x) ≤ U := candidate_integral_gapEnvelope_le start stop hM
  have hU : 0 ≤ U := (integral_nonneg hGn).trans hGU
  have hK : 0 ≤ A + 2 / δ := add_nonneg hA (by positivity)
  have hGK (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) M) (hd : δ ≤ x) : G x ≤ A + 2 / δ := by
    exact (candidate_gapEnvelope_le_reciprocal start stop (hδ.trans_le hd)).trans
      (add_le_add (le_refl A) (div_le_div_of_nonneg_left (by norm_num) hδ hd))
  have h := candidate_integral_gapBox_resonance_le hn signs hsigns k hk hM hε hK hU hW m G
    (candidate_continuous_gapEnvelope start stop).measurable
    (candidate_continuous_gapEnvelope start stop).integrableOn_Icc hGn hGK hGU
  dsimp only
  change (∫ g, _ ∂(Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))).restrict
    (Set.univ.pi (fun _ : Fin (n + 1) => Icc (0 : ℝ) M))) ≤ _
  rw [Measure.restrict_pi_pi]
  exact h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledDeletionDecay.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section

private theorem rate_limits {f : ℝ → ℝ}
    (hn : ∀ᶠ T : ℝ in atTop, 0 ≤ f T)
    (hb : ∃ K > 0, ∀ᶠ T : ℝ in atTop,
      f T ≤ K * Real.log (Real.log T) ^ 4 / Real.log T) :
    Tendsto (fun T => f T * Real.log T ^ ((1 : ℝ) / 2)) atTop (𝓝 0) ∧
      Tendsto (fun T => Real.log T * f T / Real.log (Real.log T) ^ 6) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := hb
  constructor
  · have hl := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
      (s := (1 : ℝ) / 2) (by norm_num)).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop).const_mul K
    norm_num only [Real.rpow_ofNat, mul_zero, Function.comp_def] at hl
    apply squeeze_zero' _ _ hl
    · filter_upwards [hn, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hf hq
      exact mul_nonneg hf (Real.rpow_nonneg hq.le _)
    · filter_upwards [hbound, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hf hq
      have hh := mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hq.le ((1 : ℝ) / 2))
      apply hh.trans_eq
      have he : Real.log T ^ ((1 : ℝ) / 2) / Real.log T =
          1 / Real.log T ^ ((1 : ℝ) / 2) := by
        calc
          _ = Real.log T ^ ((1 : ℝ) / 2) / Real.log T ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = Real.log T ^ (-((1 : ℝ) / 2)) := by rw [← Real.rpow_sub hq]; norm_num
          _ = _ := by rw [Real.rpow_neg hq.le]; simp only [one_div]
      calc
        _ = (K * Real.log (Real.log T) ^ 4) *
          (Real.log T ^ ((1 : ℝ) / 2) / Real.log T) := by ring
        _ = _ := by rw [he]; ring
  · have hθ := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hl := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hθ)).const_mul K
    simp only [mul_zero, Function.comp_def] at hl
    apply squeeze_zero' _ _ hl
    · filter_upwards [hn, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hf hq
      exact div_nonneg (mul_nonneg hq.le hf) (by positivity)
    · filter_upwards [hbound, Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hf hq
      have hq0 : 0 < Real.log T := by linarith
      have hθ0 : 0 < Real.log (Real.log T) := Real.log_pos hq
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hq0.le)
        (pow_nonneg hθ0.le 6)
      apply hh.trans_eq
      field_simp



theorem candidate_exists_scheduledRetainedError_decay :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      Tendsto (fun T => (∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu) *
        Real.log T ^ ((1 : ℝ) / 2)) atTop (𝓝 0) ∧
      Tendsto (fun T => Real.log T *
        (∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu) /
          Real.log (Real.log T) ^ 6) atTop (𝓝 0) := by
  obtain ⟨J₀, hb⟩ := candidate_exists_scheduledRetainedError_integral_le
  refine ⟨J₀, ?_⟩
  intro J hJ
  apply rate_limits _ (hb J hJ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact integral_nonneg fun ω => candidate_retainedError_nonneg _ _ _ _ _ _ hT.le _ ω





end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledMeshDecay.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



theorem candidate_exists_scheduledCommonMesh_failure_le :
    ∃ K > 0, ∀ J : ℕ, ∀ᶠ T : ℝ in atTop,
      mu.real (candidateCovarianceCommonMeshEvent (candidateCovarianceScheduleStart J T)
        (candidateCovarianceScheduleLength J T) (candidateCovarianceScheduleHeight T)
        (Real.log T))ᶜ ≤ K / Real.log T ^ 7 := by
  obtain ⟨C, hC, hm⟩ := candidate_exists_covarianceCommonMesh_failure_le
  let U := 1 / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hU : 0 < U := by dsimp only [U]; positivity
  refine ⟨7 * C * U, by positivity, ?_⟩
  intro J
  filter_upwards [candidate_eventually_covarianceSchedule_length_log_bounds J,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hNlog hq1
  let q := Real.log T
  let N := candidateCovarianceScheduleLength J T
  let M := candidateCovarianceScheduleHeight T
  change 1 ≤ q at hq1
  have hq : 0 < q := by linarith
  have hNp : (N + 1 : ℕ) ≤ U * q := by
    have hh := (le_div_iff₀ hlog2).mpr hNlog.2
    change (N : ℝ) ≤ q / Real.log 2 at hh
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [U]
    simp only [div_eq_mul_inv, one_mul] at hh ⊢
    nlinarith
  have hM : 2 * (M : ℝ) + 3 ≤ 7 * q ^ 2 := by
    have hh := (candidate_covarianceSchedule_height_bounds T).2
    change (M : ℝ) < q ^ 2 + 1 at hh
    nlinarith
  have hb := hm (candidateCovarianceScheduleStart J T) N M q (Nat.cast_nonneg _) hq
  apply hb.trans
  calc
    _ ≤ C * (7 * q ^ 2) * (U * q) / q ^ 10 := by gcongr
    _ = (7 * C * U) / q ^ 7 := by field_simp <;> ring


theorem candidate_scheduledCommonMesh_failure_tendsto_zero (J : ℕ) :
    Tendsto (fun T : ℝ =>
      mu.real (candidateCovarianceCommonMeshEvent (candidateCovarianceScheduleStart J T)
        (candidateCovarianceScheduleLength J T) (candidateCovarianceScheduleHeight T)
        (Real.log T))ᶜ) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := candidate_exists_scheduledCommonMesh_failure_le
  have hl := (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by norm_num : (7 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop)).const_mul K
  simp only [mul_zero, Function.comp_def] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  filter_upwards [hb J] with T hT
  simpa only [div_eq_mul_inv] using hT



theorem candidate_cylinder_scheduledCommonMesh_failure_tendsto_zero (J : ℕ)
    (s : Finset ℕ) (η : s → Bool) :
    Tendsto (fun T : ℝ =>
      (candidateCylinderLaw s η).real
        (candidateCovarianceCommonMeshEvent (candidateCovarianceScheduleStart J T)
          (candidateCovarianceScheduleLength J T) (candidateCovarianceScheduleHeight T)
          (Real.log T))ᶜ) atTop (𝓝 0) := by
  have hl := (candidate_scheduledCommonMesh_failure_tendsto_zero J).div_const
    (mu.real (candidateCylinder s η))
  simp only [zero_div] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  apply Eventually.of_forall
  intro T
  rw [candidateCylinderLaw_real]
  exact div_le_div_of_nonneg_right (measureReal_mono inter_subset_right) measureReal_nonneg

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNaturalSuffix.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144



theorem candidate_exists_gap_rankinLogBallotSuffix_natural_le :
    ∃ L > 0, ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat,
      ∀ shell baseStart d m y : Nat, 0 < m →
        J ≤ baseStart → shell + 1 ≤ d →
        Problem520.harperBlockEndpoint (baseStart + d + m + gap) ≤ y →
          ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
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
                      candidateRankinTwoHeightBallotBlockLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
                        (harperPairedPartialSumBarrierSet lower upper) ≤
                      4 * Real.exp 4 *
                        ((4096 * 68 * (536 * L + 68)) *
                          (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                            (m : Real)⁻¹) := by
  obtain ⟨Jpath, hpath⟩ :=
    candidate_exists_gap_rankinPairedBarrier_le_gaussianRelaxed
  obtain ⟨L, hL, Jgauss, hgauss⟩ :=
    candidate_exists_gap_rankinMatchedGaussian_relaxedSuffixGuard_le
  obtain ⟨Jdrift, hdrift⟩ :=
    candidate_exists_rankinRelativeDrift_geometric_half
  let J := max 31 (max Jpath (max Jgauss Jdrift))
  refine ⟨L, hL, J, ?_⟩
  intro V hV
  obtain ⟨gapPath, hpath⟩ := hpath V hV
  obtain ⟨gapGauss, hgauss⟩ := hgauss V hV
  refine ⟨max gapPath gapGauss, ?_⟩
  intro shell baseStart d m y hm hstart hd hy hσ t ht s hs hsep u v hfull
  dsimp only
  have hyPath : Problem520.harperBlockEndpoint (baseStart + d + m + gapPath) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hyGauss : Problem520.harperBlockEndpoint (baseStart + d + m + gapGauss) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hyNear : Problem520.harperBlockEndpoint (baseStart + d + m) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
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
    harperRankinTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y
        (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s
  let drift : Fin m → Real × Real := fun i ↦
    candidateRankinTwoHeightBallotBlockDrift y
      (Problem520.harperScheduledPrimeBlock y
        (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) t s
  let Ggauss : Measure (Fin m → Real × Real) :=
    Measure.pi (fun i : Fin m ↦
      candidateRankinMatchedGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y
          (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)
  have hdriftPoint := hdrift shell baseStart d m y hJdrift hd hyNear
    _ hσ t ht s hs hsep
  have hdriftPrefix := candidate_cumulative_rankinRelativeDrift_le_one
    hdriftPoint
  have hremoveRaw := pi_translated_pairedBarrier_real_le_relaxed
    G drift lower upper 1
    (fun k ↦ (hdriftPrefix k).1) (fun k ↦ (hdriftPrefix k).2)
  have hlaw :
      (fun i : Fin m ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s) =
      fun i : Fin m ↦
        Measure.map (harperPairTranslate (drift i)) (G i) := by
    funext i
    dsimp only [drift, G]
    exact candidateRankinTwoHeightBallotBlockLaw_eq_translate y
      (Problem520.harperScheduledPrimeBlock y
        (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s
  have hremove :
      (Measure.pi (fun i : Fin m ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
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
    (by simpa only [add_assoc] using hyPath) hσ t ht s hs hsep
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
    (by simpa only [add_assoc] using hyGauss) hσ t ht s hs hsep
  dsimp only [G, Ggauss] at hremove hcenterCompare hmono ⊢
  calc
    (Measure.pi (fun i : Fin m ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi (fun i : Fin m ↦
        harperRankinTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y
            (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
        (harperPairedPartialSumBarrierSet lower₁ upper₁) := hremove
    _ ≤ 4 * Real.exp 4 *
        (Measure.pi (fun i : Fin m ↦
          candidateRankinMatchedGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
          (harperPairedRelaxedPartialSumBarrierSet lower₁ upper₁) :=
      hcenterCompare
    _ ≤ 4 * Real.exp 4 *
        (Measure.pi (fun i : Fin m ↦
          candidateRankinMatchedGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y
              (baseStart + d + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
          (harperPairedRelaxedSuffixGuardPathEvent d m) := by
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ 4 * Real.exp 4 *
        ((4096 * 68 * (536 * L + 68)) *
          (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
      exact mul_le_mul_of_nonneg_left hgaussBound (by positivity)



theorem candidate_exists_gap_rankinLogBallotProduct_natural_le_prefix_mul :
    ∃ L > 0, ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat,
      ∀ shell start d m y : Nat, 0 < m →
        J ≤ start → shell + 1 ≤ d →
        Problem520.harperBlockEndpoint (start + d + m + gap) ≤ y →
          ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (shell + 1) < |t - s| →
                (Measure.pi (fun i : Fin (d + m) ↦
                  candidateRankinTwoHeightBallotBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
                    (harperPairedPartialSumBarrierSet
                      (harper1144LogBallotLowerBarrier start (d + m))
                      (harper1144LogBallotUpperBarrier (d + m))) ≤
                  (Measure.pi (fun i : Fin d ↦
                    candidateRankinTwoHeightBallotBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
                      (harperPairedLogBallotPrefixSet start d m) *
                    (4 * Real.exp 4 *
                      ((4096 * 68 * (536 * L + 68)) *
                        (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                          (m : Real)⁻¹)) := by
  obtain ⟨L, hL, J, hsuffix⟩ :=
    candidate_exists_gap_rankinLogBallotSuffix_natural_le
  refine ⟨L, hL, J, ?_⟩
  intro V hV
  obtain ⟨gap, hsuffix⟩ := hsuffix V hV
  refine ⟨gap, ?_⟩
  intro shell start d m y hm hstart hd hy hσ t ht s hs hsep
  let M : Fin (d + m) → Measure (Real × Real) := fun i ↦
    candidateRankinTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s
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
        hσ t ht s hs hsep u v hv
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


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceOrderedMoment.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144





theorem candidate_exists_ordered_screened_euler_resonance_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ n start stop a : ℕ, J ≤ start → start < a → a ≤ stop → 1 ≤ n →
    ∀ W : ℝ, 1 ≤ W → ∀ M : ℝ, 0 ≤ M →
      M ≤ candidateCovarianceHeightWindow start / 2 →
    ∀ σ : Fin (n + 1) → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) →
    ∀ k : ℕ, 2 * k ≤ n + 1 → ∀ ε : ℝ, 0 ≤ ε → ∀ m : ℤ,
    let Y := Problem520.harperBlockEndpoint stop
    let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
    let L := Real.log (Y : ℝ)
    let δ := Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
    let U := A * M + 3 * Real.log (1 + L * M)
    (∫ ω, (∫ t in candidateCovarianceHeightCell start (stop - start) W M
          (Finset.Icc (a - start) (stop - start)) ω σ (m : ℝ) ε ∩
          candidateCovarianceOrderedPositiveHeights (n + 1),
        ∏ i, candidateEulerBandSquaredWeight Y ω (t i)) ∂Problem520.μ) ≤
      ((4 : ℝ) ^ (n + 1) * candidateCovarianceGapMomentFactor C D start (n + 1) *
        L ^ (n + 1) / Real.log 3) *
      (W ^ (12 * n) * M *
        (U ^ n / W ^ (2012 * k) + 2 * ε * n * (A + 2 / δ) * U ^ (n - 1))) := by
  obtain ⟨C, D, hC, hD, J, hordered⟩ :=
    candidate_exists_ordered_screened_euler_le_gap_integral
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro n start stop a hstart hsa has hn W hW M hM hwindow σ hσ k hk ε hε m
  have hfirst := hordered n start stop a hstart hsa has W hW M hwindow σ (m : ℝ) ε
  have hgap := candidate_integral_screenedGapBox_resonance_le
    start stop a hn σ hσ k hk hM hε hW m
  dsimp only at hfirst hgap ⊢
  have hL : 0 ≤ Real.log (Problem520.harperBlockEndpoint stop : ℝ) :=
    (Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num)
  exact hfirst.trans (mul_le_mul_of_nonneg_left hgap
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (candidate_gapMomentFactor_nonneg C D start _)) (pow_nonneg hL _)) (by positivity)))

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNaturalRooted.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144



theorem candidate_rankinCubeLaw_logBallotPrefixInter_eq_pi
    (y start d m : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    (harperRankinTwoHeightCubeLaw y σ hσ t s).real
        (harperRankinLogBallotCubeEvent y start d σ t ∩
          harperRankinLogBallotCubeEvent y start d σ s) =
      (Measure.pi (fun i : Fin d ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) σ hσ t s)).real
        (harperPairedLogBallotPrefixSet start d m) := by
  have hproduct :=
    candidate_rankinCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start d σ hσ t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start d)
        (harper1144LogBallotUpperBarrier d))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start d)
        (harper1144LogBallotUpperBarrier d))
  rw [candidate_preimage_rankinScheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hproduct
  rw [harperPairedLogBallotPrefixSet_eq]
  exact hproduct

theorem candidate_exists_gap_rankinLogBallot_rooted_naturalSuffix_le :
    ∃ B > 0, ∃ L > 0, ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat,
      ∀ start q d m y : Nat, J ≤ start → q + 1 ≤ d → 0 < m →
        Problem520.harperBlockEndpoint (start + d + m + gap) ≤ y →
          ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
                let P := Problem520.harperScheduledPrimeRangeFrom y start (q + 1)
                harperRankinTwoHeightCorrelation y (4 * V / Real.log (y : ℝ)) t s *
                    (harperRankinTwoHeightCubeLaw y (4 * V / Real.log (y : ℝ)) hσ t s).real
                      (harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log (y : ℝ)) t ∩
                        harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log (y : ℝ)) s) ≤
                  ((B * (2 : Real) ^ (q + 1) /
                      (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
                    candidateRankinSubsetCorrelation y Pᶜ (4 * V / Real.log (y : ℝ)) t s) *
                    (4 * Real.exp 4 *
                      ((4096 * 68 * (536 * L + 68)) *
                        (((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                          (m : Real)⁻¹)) := by
  obtain ⟨B, hB, Jroot, hroot⟩ :=
    candidate_exists_rankinLogBallot_correlation_probability_le_prefix_compl
  obtain ⟨L, hL, Jsuffix, hsuffix⟩ :=
    candidate_exists_gap_rankinLogBallotProduct_natural_le_prefix_mul
  let J := max (Jroot + 1) Jsuffix
  refine ⟨B, hB, L, hL, J, ?_⟩
  intro V hV
  obtain ⟨gap, hsuffix⟩ := hsuffix V hV
  refine ⟨gap, ?_⟩
  intro start q d m y hstart hqd hm hy hσ t ht s hs hsep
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
  have hprefixOne := hroot start d y hstartRoot hprefixY
    _ hσ s hs t commonLast
  have hprefixRoot := (mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := harperRankinTwoHeightCubeLaw y _ hσ t s)
      (show harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) t ∩
        harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) s ⊆
        harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) s from inter_subset_right))
    (harperRankinTwoHeightCorrelation_pos y hσ t s).le).trans hprefixOne
  rw [hcommonLastVal] at hprefixRoot
  have hprefixProduct := hsuffix q start d m y hm hstartSuffix hqd hy
    hσ t ht s hs hsep
  have hfullEq :=
    candidate_rankinCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start (d + m) _ hσ t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
  rw [candidate_preimage_rankinScheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hfullEq
  have hprefixEq :=
    candidate_rankinCubeLaw_logBallotPrefixInter_eq_pi
      y start d m _ hσ t s
  have hprob :
      (harperRankinTwoHeightCubeLaw y (4 * V / Real.log (y : ℝ)) hσ t s).real
          (harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log (y : ℝ)) t ∩
            harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log (y : ℝ)) s) ≤
        (harperRankinTwoHeightCubeLaw y (4 * V / Real.log (y : ℝ)) hσ t s).real
          (harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) t ∩
            harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) s) * C := by
    rw [hfullEq, hprefixEq]
    simpa only [C] using hprefixProduct
  have hcorrNonneg : 0 ≤ harperRankinTwoHeightCorrelation y (4 * V / Real.log (y : ℝ)) t s :=
    (harperRankinTwoHeightCorrelation_pos y hσ t s).le
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  calc
    harperRankinTwoHeightCorrelation y (4 * V / Real.log (y : ℝ)) t s *
        (harperRankinTwoHeightCubeLaw y (4 * V / Real.log (y : ℝ)) hσ t s).real
          (harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log (y : ℝ)) t ∩
            harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log (y : ℝ)) s) ≤
      harperRankinTwoHeightCorrelation y (4 * V / Real.log (y : ℝ)) t s *
        ((harperRankinTwoHeightCubeLaw y (4 * V / Real.log (y : ℝ)) hσ t s).real
          (harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) t ∩
            harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) s) * C) :=
        mul_le_mul_of_nonneg_left hprob hcorrNonneg
    _ = (harperRankinTwoHeightCorrelation y (4 * V / Real.log (y : ℝ)) t s *
        (harperRankinTwoHeightCubeLaw y (4 * V / Real.log (y : ℝ)) hσ t s).real
          (harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) t ∩
            harperRankinLogBallotCubeEvent y start d (4 * V / Real.log (y : ℝ)) s)) * C := by ring
    _ ≤ (M * candidateRankinSubsetCorrelation y
        (Problem520.harperScheduledPrimeRangeFrom y start (q + 1))ᶜ (4 * V / Real.log (y : ℝ)) t s) * C :=
      mul_le_mul_of_nonneg_right (by simpa only [M] using hprefixRoot)
        hCnonneg
    _ = _ := by rfl

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePairedCellIntegrability.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section

private theorem integrable_of_prime_agreement (Y : ℕ) (F : Problem520.Omega → ℝ)
    (hF : ∀ ω ω', (∀ p ∈ (Y + 1).primesBelow, ω p = ω' p) → F ω = F ω') :
    Integrable F Problem520.μ := by
  classical
  let extend (η : Problem520.HarperPrimeCube Y) : Problem520.Omega :=
    fun p => if hp : p ∈ (Y + 1).primesBelow then η ⟨p, hp⟩ else false
  have he : F = (fun η => F (extend η)) ∘ Problem520.harperPrimeRestriction Y := by
    funext ω
    apply hF
    intro p hp
    simp only [extend, dif_pos hp, Problem520.harperPrimeRestriction]
  rw [he]
  have hmp : MeasurePreserving (Problem520.harperPrimeRestriction Y) Problem520.μ
      (Problem520.harperFairCubeLaw Y) :=
    ⟨Problem520.measurable_harperPrimeRestriction Y, Problem520.map_harperPrimeRestriction_mu Y⟩
  exact hmp.integrable_comp_of_integrable Integrable.of_finite

private theorem density_eq_of_agreement {Y y : ℕ} (hy : y ≤ Y)
    {ω ω' : Problem520.Omega}
    (h : ∀ p ∈ (Y + 1).primesBelow, ω p = ω' p) (t : ℝ) :
    Problem520.harperEulerDensity y ω t = Problem520.harperEulerDensity y ω' t := by
  apply Problem520.harperEulerDensity_eq_of_eq_on_primesBelow
  intro p hp
  apply h p
  apply Nat.mem_primesBelow.mpr
  exact ⟨by have := Nat.lt_of_mem_primesBelow hp; omega,
    Nat.prime_of_mem_primesBelow hp⟩

private theorem screenedHeightSet_eq_of_agreement {start stop a : ℕ}
    (hst : start ≤ stop) (W M : ℝ) {ω ω' : Problem520.Omega}
    (h : ∀ p ∈ (Problem520.harperBlockEndpoint stop + 1).primesBelow, ω p = ω' p) :
    candidateCovarianceScreenedHeightSet start (stop - start) W M
        (Icc (a - start) (stop - start)) ω =
      candidateCovarianceScreenedHeightSet start (stop - start) W M
        (Icc (a - start) (stop - start)) ω' := by
  have he (j : ℕ) (hj : j ≤ stop - start) (t : ℝ) :
      Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start + j)) ω t =
        Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start + j)) ω' t :=
    density_eq_of_agreement (Problem520.monotone_harperBlockEndpoint (by omega)) h t
  have hd (t : ℝ) : ω ∈ candidateCovarianceDStarEvent start (stop - start) t W ↔
      ω' ∈ candidateCovarianceDStarEvent start (stop - start) t W := by
    simp only [candidateCovarianceDStarEvent, mem_setOf_eq]
    apply forall_congr'
    intro j
    rw [he j.val (by have := j.isLt; omega) t]
  have hs (t : ℝ) :
      ω ∈ candidateCovarianceStrongScreenEvent start t W (Icc (a - start) (stop - start)) ↔
      ω' ∈ candidateCovarianceStrongScreenEvent start t W (Icc (a - start) (stop - start)) := by
    simp only [candidateCovarianceStrongScreenEvent, mem_setOf_eq]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [he j (Finset.mem_Icc.mp hj).2 t]
  ext t
  simp only [candidateCovarianceScreenedHeightSet, mem_setOf_eq, hd, hs]

private theorem squaredWeight_eq_of_agreement {Y : ℕ} {ω ω' : Problem520.Omega}
    (h : ∀ p ∈ (Y + 1).primesBelow, ω p = ω' p) :
    candidateEulerBandSquaredWeight Y ω = candidateEulerBandSquaredWeight Y ω' := by
  funext t
  unfold candidateEulerBandSquaredWeight
  rw [density_eq_of_agreement le_rfl h t]

private theorem rowWeight_eq_of_agreement {Y : ℕ} {ω ω' : Problem520.Omega}
    (h : ∀ p ∈ (Y + 1).primesBelow, ω p = ω' p) (T B : ℝ) :
    candidateEulerBandRowWeight Y ω T B = candidateEulerBandRowWeight Y ω' T B := by
  have hn (t : ℝ) : ‖candidateEulerAngularApprox Y 0 ω t‖ =
      ‖candidateEulerAngularApprox Y 0 ω' t‖ := by
    have he := congrFun (squaredWeight_eq_of_agreement h) t
    rw [candidate_eulerBandSquaredWeight_eq_norm_sq,
      candidate_eulerBandSquaredWeight_eq_norm_sq] at he
    have h₁ := norm_nonneg (candidateEulerAngularApprox Y 0 ω t)
    have h₂ := norm_nonneg (candidateEulerAngularApprox Y 0 ω' t)
    nlinarith
  funext z
  simp only [candidateEulerBandRowWeight, hn]



theorem candidate_integrable_screened_squaredDensity_cell
    (start stop a : ℕ) (hst : start ≤ stop) (W M : ℝ) (k : ℕ) (m : ℤ) (ε : ℝ) :
    Integrable (fun ω =>
      ∫ x in {x | |candidateRowPowerFrequency id x - m| ≤ ε},
        candidateRowProduct (candidateEulerBandSquaredWeight
          (Problem520.harperBlockEndpoint stop) ω) x
        ∂candidateRowPowerMeasure ((volume.restrict (Icc (-M) M)).restrict
          (candidateCovarianceScreenedHeightSet start (stop - start) W M
            (Finset.Icc (a - start) (stop - start)) ω)) k) Problem520.μ := by
  apply integrable_of_prime_agreement (Problem520.harperBlockEndpoint stop)
  intro ω ω' h
  rw [screenedHeightSet_eq_of_agreement hst W M h, squaredWeight_eq_of_agreement h]



theorem candidate_integrable_screened_pairedEuler_cell
    (start stop a : ℕ) (hst : start ≤ stop) (W M T B d : ℝ)
    (k : ℕ) (m : ℤ) (ε : ℝ) :
    Integrable (fun ω =>
      ∫ z in {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε},
        candidateRowProduct (candidateEulerBandRowWeight
          (Problem520.harperBlockEndpoint stop) ω T B) z
        ∂candidateRowPowerMeasure
          (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
            (candidateRowPairDomain
              (candidateCovarianceScreenedHeightSet start (stop - start) W M
                (Finset.Icc (a - start) (stop - start)) ω) d)) k) Problem520.μ := by
  apply integrable_of_prime_agreement (Problem520.harperBlockEndpoint stop)
  intro ω ω' h
  rw [screenedHeightSet_eq_of_agreement hst W M h, rowWeight_eq_of_agreement h T B]




theorem candidate_integrable_screened_pairedEuler_frequency_weight
    (start stop a : ℕ) (hst : start ≤ stop) (W M T B d : ℝ)
    (k : ℕ) (F : ℝ → ℝ) :
    Integrable (fun ω =>
      ∫ z, candidateRowProduct (candidateEulerBandRowWeight
          (Problem520.harperBlockEndpoint stop) ω T B) z *
        F (candidateRowPowerFrequency Prod.snd z)
        ∂candidateRowPowerMeasure
          (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
            (candidateRowPairDomain
              (candidateCovarianceScreenedHeightSet start (stop - start) W M
                (Finset.Icc (a - start) (stop - start)) ω) d)) k) Problem520.μ := by
  apply integrable_of_prime_agreement (Problem520.harperBlockEndpoint stop)
  intro ω ω' h
  rw [screenedHeightSet_eq_of_agreement hst W M h, rowWeight_eq_of_agreement h T B]



theorem candidate_ae_screened_pairedEuler_frequency_abs_le
    (start N : ℕ) (W M : ℝ) (s : Finset ℕ) (ω : Problem520.Omega) (d : ℝ) (k : ℕ) :
    ∀ᵐ z ∂candidateRowPowerMeasure
      (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
        (candidateRowPairDomain
          (candidateCovarianceScreenedHeightSet start N W M s ω) d)) k,
      |candidateRowPowerFrequency Prod.snd z| ≤ (2 * k : ℝ) * M := by
  let S := candidateCovarianceScreenedHeightSet start N W M s ω
  let E := candidateRowPairDomain S d
  let ν := ((volume.restrict (Icc (-M) M)).prod
    (volume.restrict (Icc (-M) M))).restrict E
  have hS : MeasurableSet S := candidate_measurableSet_screenedHeightSet start N W M s ω
  have hν : ∀ᵐ x ∂ν, x ∈ E :=
    ae_restrict_mem (candidate_measurableSet_rowPairDomain hS d)
  have hπ : ∀ᵐ z : Fin k → ℝ × ℝ ∂Measure.pi (fun _ => ν), ∀ i, z i ∈ E :=
    Filter.eventually_all.mpr fun i => Measure.tendsto_eval_ae_ae.eventually hν
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hπ,
    Measure.quasiMeasurePreserving_snd.ae hπ] with z hz₁ hz₂
  have h₁ (i : Fin k) : |(z.1 i).2| ≤ M := (hz₁ i).2.1.1
  have h₂ (i : Fin k) : |(z.2 i).2| ≤ M := (hz₂ i).2.1.1
  change |(∑ i, (z.1 i).2) - ∑ i, (z.2 i).2| ≤ _
  calc
    _ ≤ |∑ i, (z.1 i).2| + |∑ i, (z.2 i).2| := abs_sub _ _
    _ ≤ (∑ i, |(z.1 i).2|) + ∑ i, |(z.2 i).2| :=
      (add_le_add) (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ ≤ (∑ _i : Fin k, M) + ∑ _i : Fin k, M :=
      (add_le_add) (Finset.sum_le_sum fun i _ => h₁ i) (Finset.sum_le_sum fun i _ => h₂ i)
    _ = (2 * k : ℝ) * M := by simp; ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNaturalShell.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144



theorem candidate_exists_rankinLogBallot_naturalShell_pointwise_le :
    ∃ C > 0, ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap₀ : Nat,
      ∀ start q d m gap y : Nat, J ≤ start → q + 1 ≤ d → 0 < m → gap₀ ≤ gap →
        Problem520.harperBlockEndpoint (start + d + m + gap) ≤ y →
        y < Problem520.harperBlockEndpoint (start + d + m + gap + 1) →
        (1 + 4 * V) * Real.log 4 ≤ Real.log y →
        ∀ ha : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
        ∀ s ∈ harperLowerVerticalBand, (1 / 2 : ℝ) ^ (q + 1) < |t - s| →
          harperRankinTwoHeightCorrelation y (4 * V / Real.log y) t s *
            (harperRankinTwoHeightCubeLaw y (4 * V / Real.log y) ha t s).real
              (harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log y) t ∩
                harperRankinLogBallotCubeEvent y start (d + m) (4 * V / Real.log y) s) ≤
          C * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
            (4 : ℝ) ^ start * (2 : ℝ) ^ (q + 1) / (q + 1 : Nat) ^ 4 *
              ((d + 1 : Nat) ^ 2 * (m : ℝ)⁻¹) := by
  obtain ⟨B, hB, L, hL, Jroot, hroot⟩ :=
    candidate_exists_gap_rankinLogBallot_rooted_naturalSuffix_le
  obtain ⟨D, hD, Jcorr, hcorr⟩ :=
    candidate_exists_rankinPrefixComplement_shell_le_polynomial
  let K : ℝ := 4 * Real.exp 4 * (4096 * 68 * (536 * L + 68))
  let C : ℝ := B * D * K
  refine ⟨C, by dsimp only [C, K]; positivity, max Jroot Jcorr, ?_⟩
  intro V hV
  obtain ⟨gap₀, hroot⟩ := hroot V hV
  refine ⟨gap₀, ?_⟩
  intro start q d m gap y hstart hqd hm hgap hy hyupper hsize ha t ht s hs hsep
  have hstartRoot : Jroot ≤ start := (le_max_left _ _).trans hstart
  have hstartCorr : Jcorr ≤ start := (le_max_right _ _).trans hstart
  have hyRoot : Problem520.harperBlockEndpoint (start + d + m + gap₀) ≤ y :=
    (Problem520.strictMono_harperBlockEndpoint.monotone (by omega)).trans hy
  have hrooted := hroot start q d m y hstartRoot hqd hm hyRoot ha t ht s hs hsep
  dsimp only at hrooted
  have hcomp := hcorr V hV q start (q + 1) (d + m + gap) y hstartCorr
    (by omega) (by omega) (by simpa only [add_assoc] using hy)
    (by simpa only [add_assoc] using hyupper) hsize t ht s hs hsep
  have hleft : 0 ≤ B * (2 : ℝ) ^ (q + 1) / (q + 1 : Nat) ^ 4 := by positivity
  have hsuffix : 0 ≤ 4 * Real.exp 4 *
      ((4096 * 68 * (536 * L + 68)) * (d + 1 : Nat) ^ 2 * (m : ℝ)⁻¹) := by positivity
  apply hrooted.trans
  calc
    _ ≤ ((B * (2 : ℝ) ^ (q + 1) / (q + 1 : Nat) ^ 4) *
        (D * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
          (4 : ℝ) ^ start)) *
        (4 * Real.exp 4 * ((4096 * 68 * (536 * L + 68)) *
          (d + 1 : Nat) ^ 2 * (m : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp hleft) hsuffix
    _ = _ := by dsimp only [C, K]; ring



theorem candidate_exists_rankinLogBallot_naturalShell_integral_le :
    ∃ C > 0, ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap₀ : Nat,
      ∀ start n q gap y : Nat, J ≤ start → q + 2 ≤ n → gap₀ ≤ gap →
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + gap + 1) →
        (1 + 4 * V) * Real.log 4 ≤ Real.log y →
        ∀ ha : 0 ≤ 4 * V / Real.log (y : ℝ),
        (∫ ts in harper1144OverlapShell q,
          harperRankinTwoHeightCorrelation y (4 * V / Real.log y) ts.1 ts.2 *
            (harperRankinTwoHeightCubeLaw y (4 * V / Real.log y) ha ts.1 ts.2).real
              (harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.1 ∩
                harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod (volume.restrict harperLowerVerticalBand)) ≤
        C * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
          (4 : ℝ) ^ start * harper1144OverlapShellWeight n q := by
  obtain ⟨C₀, hC₀, J, hpoint⟩ := candidate_exists_rankinLogBallot_naturalShell_pointwise_le
  refine ⟨8 * C₀, by positivity, J, ?_⟩
  intro V hV
  obtain ⟨gap₀, hpoint⟩ := hpoint V hV
  refine ⟨gap₀, ?_⟩
  intro start n q gap y hstart hq hgap hy hyupper hsize ha
  let d : Nat := q + 1
  let m : Nat := n - (q + 1)
  let R : ℝ := (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hm : 0 < m := by dsimp only [m]; omega
  have hsum : d + m = n := by dsimp only [d, m]; omega
  have hid : start + d + m = start + n := by omega
  let f : ℝ × ℝ → ℝ := fun ts =>
    harperRankinTwoHeightCorrelation y (4 * V / Real.log y) ts.1 ts.2 *
      (harperRankinTwoHeightCubeLaw y (4 * V / Real.log y) ha ts.1 ts.2).real
        (harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.1 ∩
          harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.2)
  have hf : ∀ ts, 0 ≤ f ts := fun ts =>
    mul_nonneg (harperRankinTwoHeightCorrelation_pos y ha ts.1 ts.2).le measureReal_nonneg
  have hb : ∀ ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q →
      f ts ≤ (C₀ * R) * (4 : ℝ) ^ start * (2 : ℝ) ^ (q + 1) /
        (q + 1 : Nat) ^ 4 * ((d + 1 : Nat) ^ 2 * (m : ℝ)⁻¹) := by
    intro ts hband hshell
    have hsep : (1 / 2 : ℝ) ^ (q + 1) < |ts.1 - ts.2| := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
      exact (mem_harper1144OverlapShell_iff.mp hshell).1
    have h := hpoint start q d m gap y hstart (by simp [d]) hm hgap
      (by simpa only [hid] using hy)
      (by simpa only [hid] using hyupper) hsize ha
      ts.1 hband.1 ts.2 hband.2 hsep
    simpa only [f, R, hsum] using h
  have hi := integral_harper1144OverlapShell_le_of_naturalRooted_bound
    q start d m (C₀ * R) (mul_nonneg hC₀.le hR) f hf hb
  have hn := mul_le_mul_of_nonneg_left
    (harper1144_naturalShell_numeric_le_weight hq)
    (show 0 ≤ C₀ * R * (4 : ℝ) ^ start by positivity)
  have heq : (q + 1 + 1 : Nat) = q + 2 := by omega
  dsimp only [d, m] at hi
  rw [heq] at hi
  convert hi.trans (by convert hn using 1 <;> ring) using 1 <;> dsimp only [f, R] <;> ring

end Erdos.Problem1144

end
