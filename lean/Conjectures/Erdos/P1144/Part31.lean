import Conjectures.Erdos.P1144.Part25
import Conjectures.Erdos.P1144.Part30
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part27
import Conjectures.Erdos.P1144.Part16
import Conjectures.Erdos.P1144.Part29
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part26

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperEconomicalLocalGeometry.lean.
section

open MeasureTheory Set

namespace Erdos
namespace Problem520









theorem shell_le_abs_of_mem_harperEulerUnitInterval
    (positive : Bool) (shell : ℕ) {t : ℝ}
    (ht : t ∈ harperEulerUnitInterval positive shell) :
    (shell : ℝ) ≤ |t| := by
  cases positive with
  | false =>
      simp only [harperEulerUnitInterval, Bool.false_eq_true, if_false,
        Set.mem_Ioc] at ht
      have hneg : (shell : ℝ) ≤ -t := by linarith
      exact hneg.trans (neg_le_abs t)
  | true =>
      simp only [harperEulerUnitInterval, if_true, Set.mem_Ico] at ht
      exact ht.1.trans (le_abs_self t)


theorem abs_le_succ_of_mem_harperEulerUnitInterval
    (positive : Bool) (shell : ℕ) {t : ℝ}
    (ht : t ∈ harperEulerUnitInterval positive shell) :
    |t| ≤ (shell + 1 : ℕ) := by
  cases positive with
  | false =>
      simp only [harperEulerUnitInterval, Bool.false_eq_true, if_false,
        Set.mem_Ioc] at ht
      rw [abs_of_nonpos (by linarith : t ≤ 0)]
      push_cast at ht ⊢
      linarith
  | true =>
      simp only [harperEulerUnitInterval, if_true, Set.mem_Ico] at ht
      rw [abs_of_nonneg (by linarith : 0 ≤ t)]
      push_cast at ht ⊢
      linarith



theorem one_le_abs_of_mem_harperEulerUnitInterval
    (positive : Bool) {shell : ℕ} (hshell : 1 ≤ shell) {t : ℝ}
    (ht : t ∈ harperEulerUnitInterval positive shell) :
    1 ≤ |t| := by
  have hshellR : (1 : ℝ) ≤ (shell : ℝ) := by exact_mod_cast hshell
  exact hshellR.trans
    (shell_le_abs_of_mem_harperEulerUnitInterval positive shell ht)



theorem abs_bounds_of_mem_harperSignedDyadicBand
    (positive : Bool) (depth : ℕ) {t : ℝ}
    (ht : t ∈ harperSignedDyadicBand positive depth) :
    (1 / 2 : ℝ) ^ ((depth + 1) + 1) < |t| ∧
      |t| ≤ (1 / 2 : ℝ) ^ (depth + 1) := by
  have hr0 : 0 < harperDyadicRadius (depth + 1) :=
    harperDyadicRadius_pos (depth + 1)
  cases positive with
  | false =>
      simp only [harperSignedDyadicBand, Bool.false_eq_true, if_false,
        Set.mem_Ico] at ht
      have htneg : t < 0 := ht.2.trans (by linarith)
      have hb : harperDyadicRadius (depth + 1) < |t| ∧
          |t| ≤ harperDyadicRadius depth := by
        rw [abs_of_neg htneg]
        exact ⟨by linarith, by linarith⟩
      simpa [harperDyadicRadius, one_div, Nat.add_assoc] using hb
  | true =>
      simp only [harperSignedDyadicBand, if_true, Set.mem_Ioc] at ht
      have htpos : 0 < t := hr0.trans ht.1
      have hb : harperDyadicRadius (depth + 1) < |t| ∧
          |t| ≤ harperDyadicRadius depth := by
        rwa [abs_of_pos htpos]
      simpa [harperDyadicRadius, one_div, Nat.add_assoc] using hb



theorem threshold_le_harperAvailableLogScale_of_endpoint
    (threshold : ℕ) {y : ℕ}
    (hy : harperBlockEndpoint threshold ≤ y) :
    threshold ≤ harperAvailableLogScale y := by
  have h :=
    (add_four_le_harperAvailableLogScale_of_blockEndpoint_le) hy
  omega

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperRankinBallotLowerComparison.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem1144

noncomputable section















theorem
    exists_gap_one_sub_width_mul_gaussian_le_harperRankinScheduledCentralBandIntervalProbability
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ gap J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      Problem520.harperBlockEndpoint (j + gap + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ b : ℝ,
              |b| + 1 ≤ (1 / 4 : ℝ) *
                Real.sqrt (((2 ^ j : ℕ) : ℝ)) →
              (1 - Problem520.harperScheduledRelativeIntervalWidth j) *
                  (harperRankinGaussianBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y j)
                    (4 * V / Real.log (y : ℝ)) t t).real
                      (Ioc b
                        (b + Problem520.harperScheduledRelativeIntervalWidth j)) ≤
                (harperRankinCenteredLinearBlockLaw y
                  (Problem520.harperScheduledPrimeBlock y j)
                  (4 * V / Real.log (y : ℝ)) t t).real
                    (Ioc b
                      (b + Problem520.harperScheduledRelativeIntervalWidth j)) := by
  obtain ⟨gap, Jvar, hvar⟩ :=
    exists_gap_harperRankinScheduledCentralBandVarianceWindow V hV
  obtain ⟨Jbudget, hbudget⟩ := eventually_atTop.1
    Problem520.eventually_harperScheduledStrongBudget_le_width_mul_relativeGaussianMass
  refine ⟨gap, max Jvar Jbudget, ?_⟩
  intro d j y hj hy t htLower htUpper b hb
  have hjvar : Jvar + d ≤ j := by omega
  have hjbudget : Jbudget ≤ j := by omega
  have hyOne : 1 < y := by
    have hbase := Problem520.harperBlockEndpoint_ge_sixteen (j + gap + 1)
    omega
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  have hvariance := hvar d j y hjvar hy t htLower htUpper
  let rho := harperRankinCenteredLinearBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j)
    (4 * V / Real.log (y : ℝ)) t t
  let nu := harperRankinGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j)
    (4 * V / Real.log (y : ℝ)) t t
  let delta := Problem520.harperScheduledRelativeIntervalWidth j
  have hdist : Problem520.harperCDFDistance rho nu ≤
      130 / Problem520.harperScheduledStrongComparisonFrequency j := by
    simpa only [rho, nu] using
      harperRankinScheduledBlockCDFDistance_le_strong y j ha t t hvariance.1
  have habs : |rho.real (Ioc b (b + delta)) -
      nu.real (Ioc b (b + delta))| ≤
        2 * Problem520.harperCDFDistance rho nu :=
    Problem520.abs_measureReal_Ioc_sub_le_two_mul_cdfDistance rho nu
      (by dsimp [delta]; linarith
        [Problem520.harperScheduledRelativeIntervalWidth_pos j])
  have hgaussian :
      (delta / 2) * Real.exp (-2 * (|b| + 1) ^ 2) ≤
        nu.real (Ioc b (b + delta)) := by
    dsimp only [nu, harperRankinGaussianBlockLaw]
    exact Problem520.gaussianReal_real_Ioc_ge_of_variance_quarter_half
      (v := harperRankinLinearBlockVarianceNNReal y
        (Problem520.harperScheduledPrimeBlock y j)
        (4 * V / Real.log (y : ℝ)) t t)
      (by simpa only [coe_harperRankinLinearBlockVarianceNNReal] using
        hvariance.1.le)
      (by
        simpa only [coe_harperRankinLinearBlockVarianceNNReal] using
          hvariance.2.le.trans (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2))
      (by simpa only [delta] using
        Problem520.harperScheduledRelativeIntervalWidth_pos j)
      (by simpa only [delta] using
        Problem520.harperScheduledRelativeIntervalWidth_le_one j)
  have hbudgetj := hbudget j hjbudget b hb
  have herr : nu.real (Ioc b (b + delta)) -
      rho.real (Ioc b (b + delta)) ≤
        delta * nu.real (Ioc b (b + delta)) := by
    calc
      nu.real (Ioc b (b + delta)) - rho.real (Ioc b (b + delta)) ≤
          |rho.real (Ioc b (b + delta)) -
            nu.real (Ioc b (b + delta))| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      _ ≤ 2 * Problem520.harperCDFDistance rho nu := habs
      _ ≤ 2 * (130 /
          Problem520.harperScheduledStrongComparisonFrequency j) := by gcongr
      _ = 260 /
          Problem520.harperScheduledStrongComparisonFrequency j := by ring
      _ ≤ delta * ((delta / 2) *
          Real.exp (-2 * (|b| + 1) ^ 2)) := by
        simpa only [delta] using hbudgetj
      _ ≤ delta * nu.real (Ioc b (b + delta)) := by
        gcongr
        exact (Problem520.harperScheduledRelativeIntervalWidth_pos j).le
  dsimp only [rho, nu, delta] at herr ⊢
  linarith



theorem
    exists_gap_three_fourths_mul_gaussian_le_harperRankinScheduledCentralBandModerateCoordinateCell
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ gap J : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ n y : ℕ,
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ z : Fin n → ℤ,
              (∀ i : Fin n,
                |(z i : ℝ) *
                    Problem520.harperScheduledRelativeIntervalWidth
                      (start + (i : ℕ))| + 1 ≤
                  (1 / 4 : ℝ) *
                    Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ))) →
              (3 / 4 : ℝ) *
                  (Measure.pi (fun i : Fin n =>
                    harperRankinGaussianBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + (i : ℕ)))
                      (4 * V / Real.log (y : ℝ)) t t)).real
                    (Problem520.harperLatticeIocCell
                      (fun i : Fin n =>
                        Problem520.harperScheduledRelativeIntervalWidth
                          (start + (i : ℕ))) z) ≤
                (Measure.pi (fun i : Fin n =>
                  harperRankinCenteredLinearBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : ℕ)))
                    (4 * V / Real.log (y : ℝ)) t t)).real
                  (Problem520.harperLatticeIocCell
                    (fun i : Fin n =>
                      Problem520.harperScheduledRelativeIntervalWidth
                        (start + (i : ℕ))) z) := by
  obtain ⟨gap, Jlocal, hlocal⟩ :=
    exists_gap_one_sub_width_mul_gaussian_le_harperRankinScheduledCentralBandIntervalProbability
      V hV
  refine ⟨gap, max Jlocal 4, ?_⟩
  intro d start hstart n y hy t htLower htUpper z hz
  have hstartLocal : Jlocal + d ≤ start := by omega
  have hstartFour : 4 ≤ start := by omega
  let rho : Fin n → Measure ℝ := fun i =>
    harperRankinCenteredLinearBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      (4 * V / Real.log (y : ℝ)) t t
  let nu : Fin n → Measure ℝ := fun i =>
    harperRankinGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      (4 * V / Real.log (y : ℝ)) t t
  let delta : Fin n → ℝ := fun i =>
    Problem520.harperScheduledRelativeIntervalWidth (start + (i : ℕ))
  have hendpoint (i : Fin n) :
      Problem520.harperBlockEndpoint
          (start + (i : ℕ) + gap + 1) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hcoord (i : Fin n) :
      (1 - delta i) *
          (nu i).real (Ioc ((z i : ℝ) * delta i)
            ((z i : ℝ) * delta i + delta i)) ≤
        (rho i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i)) := by
    exact hlocal d (start + (i : ℕ)) y (by omega) (hendpoint i)
      t htLower htUpper ((z i : ℝ) * delta i)
      (by simpa only [delta] using hz i)
  rw [Problem520.harperLatticeIocCell,
    Problem520.measureReal_pi_harperCoordinateIocCell,
    Problem520.measureReal_pi_harperCoordinateIocCell]
  have hprodCoord :
      (∏ i : Fin n, (1 - delta i) *
        (nu i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i))) ≤
        ∏ i : Fin n,
          (rho i).real (Ioc ((z i : ℝ) * delta i)
            ((z i : ℝ) * delta i + delta i)) := by
    exact Finset.prod_le_prod₀
      (fun i _hi => mul_nonneg
        (sub_nonneg.mpr
          (Problem520.harperScheduledRelativeIntervalWidth_le_one _))
        measureReal_nonneg)
      (fun i _hi => hcoord i)
  have hfactor : (3 / 4 : ℝ) ≤ ∏ i : Fin n, (1 - delta i) := by
    simpa only [delta] using
      three_fourths_le_prod_one_sub_harperScheduledRelativeIntervalWidth
        start n hstartFour
  have hnuNonneg : 0 ≤ ∏ i : Fin n,
      (nu i).real (Ioc ((z i : ℝ) * delta i)
        ((z i : ℝ) * delta i + delta i)) :=
    Finset.prod_nonneg fun i _hi => measureReal_nonneg
  calc
    (3 / 4 : ℝ) * ∏ i : Fin n,
        (nu i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i)) ≤
        (∏ i : Fin n, (1 - delta i)) *
          ∏ i : Fin n, (nu i).real
            (Ioc ((z i : ℝ) * delta i)
              ((z i : ℝ) * delta i + delta i)) :=
      mul_le_mul_of_nonneg_right hfactor hnuNonneg
    _ = ∏ i : Fin n, (1 - delta i) *
        (nu i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i)) := by
      rw [Finset.prod_mul_distrib]
    _ ≤ _ := hprodCoord


theorem
    exists_gap_three_fourths_mul_gaussian_contractedBarrier_le_harperRankinScheduledCentralBandBarrier
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ gap J : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ n y : ℕ,
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ lower upper : Fin n → ℝ,
              (3 / 4 : ℝ) *
                  (Measure.pi (fun i : Fin n =>
                    harperRankinGaussianBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + (i : ℕ)))
                      (4 * V / Real.log (y : ℝ)) t t)).real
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
                        (Problem520.harperScheduledModerateRadius start n)) ≤
                (Measure.pi (fun i : Fin n =>
                  harperRankinCenteredLinearBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : ℕ)))
                    (4 * V / Real.log (y : ℝ)) t t)).real
                  (Problem520.harperPartialSumBarrierSet lower upper) := by
  obtain ⟨gap, Jcell, hcell⟩ :=
    exists_gap_three_fourths_mul_gaussian_le_harperRankinScheduledCentralBandModerateCoordinateCell
      V hV
  refine ⟨gap, Jcell, ?_⟩
  intro d start hstart n y hy t htLower htUpper lower upper
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  let R := Problem520.harperScheduledModerateRadius start n
  let lower' : Fin n → ℝ := fun k =>
    lower k + Problem520.harperCumulativeCellWidth delta k
  let upper' : Fin n → ℝ := fun k =>
    upper k - Problem520.harperCumulativeCellWidth delta k
  apply const_mul_measureReal_inter_contractedBarrier_box_le_barrier
    (P := Measure.pi (fun i : Fin n =>
      harperRankinCenteredLinearBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        (4 * V / Real.log (y : ℝ)) t t))
    (Q := Measure.pi (fun i : Fin n =>
      harperRankinGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        (4 * V / Real.log (y : ℝ)) t t))
    (C := (3 / 4 : ℝ)) (delta := delta) (R := R)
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


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperExplicitPrefixWindows.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem520





















noncomputable def harperPrefixInverseEulerNormalizer
    (y start m : ℕ) (u : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, ∏ p ∈ harperScheduledPrimeBlock y (start + (i : ℕ)),
    harperInverseEulerPrimeMoment p.1 (u i)

theorem harperPrefixInverseEulerNormalizer_pos
    (y start m : ℕ) (u : Fin m → ℝ) :
    0 < harperPrefixInverseEulerNormalizer y start m u := by
  unfold harperPrefixInverseEulerNormalizer
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro p hp
  exact harperInverseEulerPrimeMoment_pos
    (Nat.prime_of_mem_primesBelow p.property) (u i)

theorem harperPrefixScheduledVaryingEulerReciprocal_eq_inverseProduct
    (y start m : ℕ) (u : Fin m → ℝ) (eta : HarperPrimeCube y) :
    harperPrefixScheduledVaryingEulerReciprocal y start m u eta =
      harperScheduledVaryingInverseEulerProduct y start m u eta := by
  unfold harperPrefixScheduledVaryingEulerReciprocal
    harperPrefixScheduledVaryingEulerEnergy
    harperScheduledVaryingEulerEnergy
    harperScheduledVaryingInverseEulerProduct
    harperInverseEulerBlockProduct
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.prod_inv_distrib]


theorem harperPrefixEulerReciprocalFirstMoment_eq_inverseNormalizer
    (y start m : ℕ) (u : Fin m → ℝ) :
    harperPrefixEulerReciprocalFirstMoment y start m u =
      harperPrefixInverseEulerNormalizer y start m u := by
  unfold harperPrefixEulerReciprocalFirstMoment
  calc
    (∫ eta, harperPrefixScheduledVaryingEulerReciprocal
          y start m u eta ∂harperFairCubeLaw y) =
        ∫ eta, harperScheduledVaryingInverseEulerProduct
          y start m u eta ∂harperFairCubeLaw y := by
      apply integral_congr_ae
      exact ae_of_all _ fun eta ↦
        harperPrefixScheduledVaryingEulerReciprocal_eq_inverseProduct
          y start m u eta
    _ = ∫ eta, harperVaryingInverseEulerProduct y
          (harperScheduledPrimeRangeFrom y start m)
          (harperScheduledPrimeHeight y start m u) eta
          ∂harperFairCubeLaw y := by
      apply integral_congr_ae
      exact ae_of_all _ fun eta ↦
        harperScheduledVaryingInverseEulerProduct_eq_rangeFrom
          y start m u eta
    _ = ∏ p ∈ harperScheduledPrimeRangeFrom y start m,
          harperInverseEulerPrimeMoment p.1
            (harperScheduledPrimeHeight y start m u p) :=
      integral_harperVaryingInverseEulerProduct y
        (harperScheduledPrimeRangeFrom y start m)
        (harperScheduledPrimeHeight y start m u)
    _ = harperPrefixInverseEulerNormalizer y start m u := by
      unfold harperScheduledPrimeRangeFrom
        harperPrefixInverseEulerNormalizer
      rw [Finset.prod_biUnion
        (pairwiseDisjoint_harperScheduledPrimeBlock_add y start m)]
      rw [Finset.prod_range]
      apply Finset.prod_congr rfl
      intro i hi
      apply Finset.prod_congr rfl
      intro p hp
      rw [harperScheduledPrimeHeight_eq y start m u i hp]


noncomputable def harperExplicitPrefixLowerWindow
    (y start : ℕ) (height : ℕ → ℝ)
    (m : ℕ) (u : Fin m → ℝ) : ℝ :=
  Real.exp (-2 * height m) /
    harperPrefixInverseEulerNormalizer y start m u


noncomputable def harperExplicitPrefixUpperWindow
    (y start : ℕ) (height : ℕ → ℝ)
    (m : ℕ) (_u : Fin m → ℝ) : ℝ :=
  harperPrefixEulerNormalizer y start m * Real.exp (2 * height m)

theorem harperExplicitPrefixLowerWindow_pos
    (y start : ℕ) (height : ℕ → ℝ)
    (m : ℕ) (u : Fin m → ℝ) :
    0 < harperExplicitPrefixLowerWindow y start height m u := by
  unfold harperExplicitPrefixLowerWindow
  exact div_pos (Real.exp_pos _)
    (harperPrefixInverseEulerNormalizer_pos y start m u)

theorem harperExplicitPrefixUpperWindow_pos
    (y start : ℕ) (height : ℕ → ℝ)
    (m : ℕ) (u : Fin m → ℝ) :
    0 < harperExplicitPrefixUpperWindow y start height m u := by
  unfold harperExplicitPrefixUpperWindow
  exact mul_pos (harperPrefixEulerNormalizer_pos y start m) (Real.exp_pos _)


theorem log_harperExplicitPrefixUpperWindow
    (y start : ℕ) (height : ℕ → ℝ)
    (m : ℕ) (u : Fin m → ℝ) :
    Real.log (harperExplicitPrefixUpperWindow y start height m u) =
      Real.log (harperPrefixEulerNormalizer y start m) + 2 * height m := by
  unfold harperExplicitPrefixUpperWindow
  rw [Real.log_mul (harperPrefixEulerNormalizer_pos y start m).ne'
    (Real.exp_ne_zero _), Real.log_exp]



theorem harper_explicitPrefixWindow_onePath_cost
    (y start : ℕ) (height : ℕ → ℝ)
    (m : ℕ) (u : Fin m → ℝ) :
    harperPrefixEulerNormalizer y start m /
          harperExplicitPrefixUpperWindow y start height m u +
        harperPrefixInverseEulerNormalizer y start m u *
          harperExplicitPrefixLowerWindow y start height m u =
      2 * Real.exp (-2 * height m) := by
  have hnormalizer := (harperPrefixEulerNormalizer_pos y start m).ne'
  have hinverse :=
    (harperPrefixInverseEulerNormalizer_pos y start m u).ne'
  have hexp := (Real.exp_pos (2 * height m)).ne'
  have hexpNeg : (Real.exp (2 * height m))⁻¹ =
      Real.exp (-2 * height m) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  unfold harperExplicitPrefixUpperWindow harperExplicitPrefixLowerWindow
  have hupper :
      harperPrefixEulerNormalizer y start m /
          (harperPrefixEulerNormalizer y start m * Real.exp (2 * height m)) =
        Real.exp (-2 * height m) := by
    rw [div_mul_eq_div_mul_one_div, div_self hnormalizer, one_mul,
      one_div]
    exact hexpNeg
  have hlower :
      harperPrefixInverseEulerNormalizer y start m u *
          (Real.exp (-2 * height m) /
            harperPrefixInverseEulerNormalizer y start m u) =
        Real.exp (-2 * height m) := by
    field_simp
  rw [hupper, hlower]
  ring



def harperExplicitPrefixEntropyCoefficient (M : ℕ) : ℕ :=
  4096 * M + 1




theorem harperScheduledVerticalMeshRefinement_le_four_mul_succ_sq
    (m : ℕ) :
    harperScheduledVerticalMeshRefinement m ≤ 4 * (m + 1) ^ 2 := by
  by_cases hm : m ≤ 1
  · unfold harperScheduledVerticalMeshRefinement
    rw [Nat.clog_of_right_le_one hm]
    norm_num
    exact (one_le_pow₀ (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  · have hm' : 1 < m := lt_of_not_ge hm
    have hclog : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) hm'
    have hpred : 2 ^ (Nat.clog 2 m).pred < m :=
      Nat.pow_pred_clog_lt_self 2 hm'
    have hpow : 2 ^ Nat.clog 2 m ≤ 2 * m := by
      rw [← Nat.succ_pred_eq_of_pos hclog, pow_succ]
      omega
    unfold harperScheduledVerticalMeshRefinement
    rw [show 2 * Nat.clog 2 m = Nat.clog 2 m * 2 by omega, pow_mul]
    calc
      (2 ^ Nat.clog 2 m) ^ 2 ≤ (2 * m) ^ 2 :=
        Nat.pow_le_pow_left hpow 2
      _ ≤ (2 * (m + 1)) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (m + 1) ^ 2 := by ring

theorem card_harperScheduledVerticalPrefixFamily_le_entropyCoefficient
    (start n m M : ℕ) :
    (harperScheduledVerticalPrefixFamily start n m M).card ≤
      harperExplicitPrefixEntropyCoefficient M *
        harperScheduledVerticalMeshRefinement m *
        2 ^ (start + m) := by
  have hcard :=
    card_harperScheduledVerticalPrefixFamily_le_explicit start n m M
  unfold harperExplicitPrefixEntropyCoefficient
  have hpow : 1 ≤ 2 ^ (start + m) := one_le_pow₀ (by omega)
  calc
    (harperScheduledVerticalPrefixFamily start n m M).card ≤
        2 * (M * (2048 * harperScheduledVerticalMeshRefinement m *
          2 ^ (start + m))) + 1 := hcard
    _ = 4096 * M * harperScheduledVerticalMeshRefinement m *
          2 ^ (start + m) + 1 := by ring
    _ ≤ 4096 * M * harperScheduledVerticalMeshRefinement m *
          2 ^ (start + m) +
        harperScheduledVerticalMeshRefinement m * 2 ^ (start + m) := by
      apply Nat.add_le_add_left
      exact Nat.mul_pos (harperScheduledVerticalMeshRefinement_pos m)
        (pow_pos (by omega) _)
    _ = (4096 * M + 1) * harperScheduledVerticalMeshRefinement m *
        2 ^ (start + m) := by ring



noncomputable def harperExplicitPrefixEntropyHeight
    (start M : ℕ) (B : ℝ) (m : ℕ) : ℝ :=
  Real.log
      (((4 * harperExplicitPrefixEntropyCoefficient M *
        harperScheduledVerticalMeshRefinement m *
        2 ^ (start + m) * (m + 1) ^ 2 : ℕ) : ℝ)) / 2 + B



noncomputable def harperExplicitPrefixEntropyBase
    (start M : ℕ) : ℝ :=
  Real.log 4 / 2 +
    Real.log (harperExplicitPrefixEntropyCoefficient M : ℝ) / 2 +
    Real.log 4 / 2 +
    (start : ℝ) * Real.log 2 / 2




theorem harperExplicitPrefixEntropyHeight_le
    (start M : ℕ) (B : ℝ) (m : ℕ) :
    harperExplicitPrefixEntropyHeight start M B m ≤
      (m : ℝ) * Real.log 2 / 2 +
        harperExplicitPrefixEntropyBase start M +
        8 * Real.log ((m + 1 : ℕ) : ℝ) + B := by
  have hcoef : 0 < (harperExplicitPrefixEntropyCoefficient M : ℝ) := by
    exact_mod_cast (show 0 < harperExplicitPrefixEntropyCoefficient M by
      unfold harperExplicitPrefixEntropyCoefficient
      omega)
  have href : 0 < (harperScheduledVerticalMeshRefinement m : ℝ) := by
    exact_mod_cast harperScheduledVerticalMeshRefinement_pos m
  have hsucc : 0 < (((m + 1 : ℕ) : ℝ)) := by positivity
  have hrefLe :
      (harperScheduledVerticalMeshRefinement m : ℝ) ≤
        4 * (((m + 1 : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast
      harperScheduledVerticalMeshRefinement_le_four_mul_succ_sq m
  have hlogRef :
      Real.log (harperScheduledVerticalMeshRefinement m : ℝ) ≤
        Real.log 4 + 2 * Real.log (((m + 1 : ℕ) : ℝ)) := by
    calc
      Real.log (harperScheduledVerticalMeshRefinement m : ℝ) ≤
          Real.log (4 * (((m + 1 : ℕ) : ℝ) ^ 2)) :=
        Real.strictMonoOn_log.monotoneOn href
          (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hsucc)) hrefLe
      _ = Real.log 4 + 2 * Real.log (((m + 1 : ℕ) : ℝ)) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hsucc.ne'),
          Real.log_pow]
        norm_num
  have hlogSucc : 0 ≤ Real.log (((m + 1 : ℕ) : ℝ)) := by
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  unfold harperExplicitPrefixEntropyHeight
    harperExplicitPrefixEntropyBase
  push_cast
  rw [Real.log_mul (by positivity)
    (pow_ne_zero 2 (by positivity : (m : ℝ) + 1 ≠ 0))]
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) href.ne']
  rw [Real.log_mul (by norm_num) hcoef.ne']
  rw [Real.log_pow, Real.log_pow]
  push_cast
  push_cast at hlogRef hlogSucc
  linarith

theorem exp_neg_two_mul_harperExplicitPrefixEntropyHeight
    (start M : ℕ) (B : ℝ) (m : ℕ) :
    Real.exp (-2 * harperExplicitPrefixEntropyHeight start M B m) =
      Real.exp (-2 * B) /
        ((4 * harperExplicitPrefixEntropyCoefficient M *
          harperScheduledVerticalMeshRefinement m *
          2 ^ (start + m) * (m + 1) ^ 2 : ℕ) : ℝ) := by
  let A : ℝ :=
    ((4 * harperExplicitPrefixEntropyCoefficient M *
      harperScheduledVerticalMeshRefinement m *
      2 ^ (start + m) * (m + 1) ^ 2 : ℕ) : ℝ)
  have hA : 0 < A := by
    dsimp only [A]
    exact_mod_cast (show
      0 < 4 * harperExplicitPrefixEntropyCoefficient M *
        harperScheduledVerticalMeshRefinement m * 2 ^ (start + m) *
          (m + 1) ^ 2 by
      have hcoef : 0 < harperExplicitPrefixEntropyCoefficient M := by
        unfold harperExplicitPrefixEntropyCoefficient
        omega
      exact Nat.mul_pos
        (Nat.mul_pos
          (Nat.mul_pos
            (Nat.mul_pos (by omega) hcoef)
            (harperScheduledVerticalMeshRefinement_pos m))
          (pow_pos (by omega) _))
        (pow_pos (by omega) _))
  unfold harperExplicitPrefixEntropyHeight
  change Real.exp (-2 * (Real.log A / 2 + B)) = Real.exp (-2 * B) / A
  rw [show -2 * (Real.log A / 2 + B) = -Real.log A + (-2 * B) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hA, div_eq_mul_inv]
  ring

theorem harperPrefixEnergyWindowFirstMomentBudget_entropyHeight_le
    (y start n M : ℕ) (B : ℝ) :
    harperPrefixEnergyWindowFirstMomentBudget start n M
        (harperExplicitPrefixLowerWindow y start
          (harperExplicitPrefixEntropyHeight start M B))
        (harperExplicitPrefixUpperWindow y start
          (harperExplicitPrefixEntropyHeight start M B))
        (harperPrefixEulerNormalizer y start)
        (harperPrefixInverseEulerNormalizer y start) ≤
      Real.exp (-2 * B) := by
  unfold harperPrefixEnergyWindowFirstMomentBudget
  calc
    (∑ m ∈ Finset.Icc 1 n,
        ∑ u ∈ harperScheduledVerticalPrefixFamily start n m M,
          (harperPrefixEulerNormalizer y start m /
              harperExplicitPrefixUpperWindow y start
                (harperExplicitPrefixEntropyHeight start M B) m u +
            harperPrefixInverseEulerNormalizer y start m u *
              harperExplicitPrefixLowerWindow y start
                (harperExplicitPrefixEntropyHeight start M B) m u)) =
        ∑ m ∈ Finset.Icc 1 n,
          ∑ _u ∈ harperScheduledVerticalPrefixFamily start n m M,
            2 * Real.exp
              (-2 * harperExplicitPrefixEntropyHeight start M B m) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro u hu
      exact harper_explicitPrefixWindow_onePath_cost y start
        (harperExplicitPrefixEntropyHeight start M B) m u
    _ ≤ ∑ _m ∈ Finset.Icc 1 n,
          Real.exp (-2 * B) /
            (2 * (((_m + 1 : ℕ) : ℝ) ^ 2)) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.sum_const, nsmul_eq_mul,
        exp_neg_two_mul_harperExplicitPrefixEntropyHeight]
      let C : ℝ :=
        ((harperScheduledVerticalPrefixFamily start n m M).card : ℝ)
      let Q : ℝ :=
        ((harperExplicitPrefixEntropyCoefficient M *
          harperScheduledVerticalMeshRefinement m *
          2 ^ (start + m) : ℕ) : ℝ)
      have hCQ : C ≤ Q := by
        dsimp [C, Q]
        exact_mod_cast
          card_harperScheduledVerticalPrefixFamily_le_entropyCoefficient
            start n m M
      have hQ : 0 < Q := by
        dsimp only [Q]
        exact_mod_cast (show
          0 < harperExplicitPrefixEntropyCoefficient M *
            harperScheduledVerticalMeshRefinement m * 2 ^ (start + m) by
          have hcoef : 0 < harperExplicitPrefixEntropyCoefficient M := by
            unfold harperExplicitPrefixEntropyCoefficient
            omega
          exact Nat.mul_pos
            (Nat.mul_pos hcoef
              (harperScheduledVerticalMeshRefinement_pos m))
            (pow_pos (by omega) _))
      have hE : 0 ≤ Real.exp (-2 * B) := (Real.exp_pos _).le
      have hden :
          ((4 * harperExplicitPrefixEntropyCoefficient M *
            harperScheduledVerticalMeshRefinement m *
            2 ^ (start + m) * (m + 1) ^ 2 : ℕ) : ℝ) =
            4 * Q * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp [Q]
        push_cast
        ring
      rw [hden]
      change C *
          (2 * (Real.exp (-2 * B) /
            (4 * Q * ((m + 1 : ℕ) : ℝ) ^ 2))) ≤
        Real.exp (-2 * B) / (2 * (((m + 1 : ℕ) : ℝ) ^ 2))
      have hratio : C / Q ≤ 1 := (div_le_one hQ).mpr hCQ
      calc
        C * (2 * (Real.exp (-2 * B) /
            (4 * Q * ((m + 1 : ℕ) : ℝ) ^ 2))) =
            (C / Q) *
              (Real.exp (-2 * B) /
                (2 * (((m + 1 : ℕ) : ℝ) ^ 2))) := by
          field_simp
          norm_num
        _ ≤ 1 * (Real.exp (-2 * B) /
              (2 * (((m + 1 : ℕ) : ℝ) ^ 2))) := by
          exact mul_le_mul_of_nonneg_right hratio
            (div_nonneg hE (by positivity))
        _ = _ := one_mul _
    _ ≤ Real.exp (-2 * B) := by
      have hE : 0 ≤ Real.exp (-2 * B) := (Real.exp_pos _).le
      have hsum :
          (∑ m ∈ Finset.Icc 1 n,
            ((((m : ℕ) : ℝ) ^ 2)⁻¹)) ≤ 2 := by
        have hset : Finset.Icc 1 n = Finset.Ioo 0 (n + 1) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_Ioo]
          omega
        rw [hset]
        have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
        norm_num at h
        exact h
      calc
        (∑ m ∈ Finset.Icc 1 n,
            Real.exp (-2 * B) /
              (2 * (((m + 1 : ℕ) : ℝ) ^ 2))) ≤
            ∑ m ∈ Finset.Icc 1 n,
              (Real.exp (-2 * B) / 2) *
                ((((m : ℕ) : ℝ) ^ 2)⁻¹) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by omega) hm1)
          have hsq : ((m : ℝ) ^ 2) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast
            nlinarith
          rw [show (Real.exp (-2 * B) / 2) *
              ((((m : ℕ) : ℝ) ^ 2)⁻¹) =
                Real.exp (-2 * B) / (2 * ((m : ℝ) ^ 2)) by
            field_simp]
          exact div_le_div_of_nonneg_left hE (by positivity)
            (mul_le_mul_of_nonneg_left hsq (by norm_num))
        _ = (Real.exp (-2 * B) / 2) *
              (∑ m ∈ Finset.Icc 1 n,
                ((((m : ℕ) : ℝ) ^ 2)⁻¹)) := by
          rw [Finset.mul_sum]
        _ ≤ (Real.exp (-2 * B) / 2) * 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = Real.exp (-2 * B) := by ring






theorem log_harperPrefixEulerNormalizer_le_reciprocalMass_sum
    (y start m : ℕ) :
    Real.log (harperPrefixEulerNormalizer y start m) ≤
      ∑ i : Fin m,
        harperScheduledReciprocalMass y (start + (i : ℕ)) := by
  unfold harperPrefixEulerNormalizer
  rw [Real.log_prod]
  · calc
      (∑ p ∈ harperScheduledPrimeRangeFrom y start m,
          Real.log (1 + (p.1 : ℝ)⁻¹)) ≤
          ∑ p ∈ harperScheduledPrimeRangeFrom y start m,
            (p.1 : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p.1 := by
          exact_mod_cast (Nat.prime_of_mem_primesBelow p.property).pos
        have hpos : 0 < 1 + (p.1 : ℝ)⁻¹ := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        simpa only [add_sub_cancel_left] using hlog
      _ = ∑ i : Fin m,
          harperScheduledReciprocalMass y (start + (i : ℕ)) := by
        unfold harperScheduledPrimeRangeFrom
          harperScheduledReciprocalMass
        rw [Finset.sum_biUnion
          (pairwiseDisjoint_harperScheduledPrimeBlock_add y start m)]
        exact (Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦
            ∑ p ∈ harperScheduledPrimeBlock y (start + i),
              (p.1 : ℝ)⁻¹) m).symm
  · intro p hp
    have hp0 : (0 : ℝ) < p.1 := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow p.property).pos
    positivity



theorem log_harperPrefixEulerNormalizer_le_of_reciprocal_error
    (y start m : ℕ) (E : ℝ)
    (herror :
      |∑ i : Fin m,
          harperScheduledReciprocalMass y (start + (i : ℕ)) -
        (m : ℝ) * Real.log 2| ≤ E) :
    Real.log (harperPrefixEulerNormalizer y start m) ≤
      (m : ℝ) * Real.log 2 + E := by
  exact (log_harperPrefixEulerNormalizer_le_reciprocalMass_sum
    y start m).trans (by linarith [le_of_abs_le herror])






noncomputable def harperExplicitPrefixLowerBarrier
    (y start n : ℕ) (t : ℝ) (height driftUpper : ℕ → ℝ)
    (k : Fin n) : ℝ :=
  Real.log
      (harperExplicitPrefixLowerWindow y start height (k.val + 1)
        (harperScheduledVerticalPrefixAt start n t k)) / 2 -
    driftUpper (k.val + 1) -
    harperScheduledLogTaylorAllowance start






theorem harperExplicitPrefixWindows_positiveLogBridge_comparisons
    (y start n M : ℕ) (t B E D : ℝ)
    (hproduct : ∀ k : Fin n,
      Real.log (harperPrefixEulerNormalizer y start (k.val + 1)) ≤
        ((k.val + 1 : ℕ) : ℝ) * Real.log 2 + E)
    (hdrift : ∀ k : Fin n,
      |harperScheduledVerticalCumulativeDrift y start n t k -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ D) :
    (∀ k : Fin n,
      harperExplicitPrefixLowerBarrier y start n t
          (harperExplicitPrefixEntropyHeight start M B)
          (fun m ↦ (m : ℝ) * Real.log 2 + D) k +
          harperScheduledVerticalCumulativeDrift y start n t k +
          harperScheduledLogTaylorAllowance start ≤
        Real.log
          (harperExplicitPrefixLowerWindow y start
            (harperExplicitPrefixEntropyHeight start M B) (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2) ∧
    (∀ k : Fin n,
      Real.log
          (harperExplicitPrefixUpperWindow y start
            (harperExplicitPrefixEntropyHeight start M B) (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2 ≤
        (harperExplicitPrefixEntropyBase start M + B + E / 2 + D +
            harperScheduledLogTaylorAllowance start +
          8 * Real.log ((k.val + 2 : ℕ) : ℝ)) +
          harperScheduledVerticalCumulativeDrift y start n t k -
          harperScheduledLogTaylorAllowance start) := by
  constructor
  · intro k
    unfold harperExplicitPrefixLowerBarrier
    have hd := le_of_abs_le (hdrift k)
    linarith
  · intro k
    rw [log_harperExplicitPrefixUpperWindow]
    have hp := hproduct k
    have hd := neg_le_of_abs_le (hdrift k)
    have hh := harperExplicitPrefixEntropyHeight_le
      start M B (k.val + 1)
    push_cast at hh hp hd ⊢
    ring_nf at hh hp hd ⊢
    linarith

end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperMovingHeightUniformConstants.lean.
section

open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520











theorem exists_harperScheduledMovingHeightOscillationTail_constant_bound
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∃ J : ℕ, ∀ M start : ℕ,
      J + Nat.clog 2 (M + 1) ≤ start →
        harperScheduledErrorTail
          (harperScheduledOscillationEnvelope M c C) start ≤ K := by
  obtain ⟨J, htheta⟩ := Filter.eventually_atTop.1
    (eventually_harperScheduledThetaEnvelope_le_invLog_sq hc hC)
  let A : ℝ := 1 + 5 * (C + 1)
  let K : ℝ := 2 * A * (1 / 2 : ℝ) ^ J
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨K, hK, J, ?_⟩
  intro M start hstart
  have hterm : ∀ k : ℕ,
      harperScheduledOscillationEnvelope M c C (k + start) ≤
        A * (1 / 2 : ℝ) ^ (J + k) := by
    intro k
    have hshiftK :
        (J + k) + Nat.clog 2 (M + 1) ≤ k + start := by omega
    have hthetaK : harperScheduledThetaEnvelope c C (k + start) ≤
        (C + 1) * invLog (harperBlockEndpoint (k + start)) ^ 2 :=
      htheta (k + start) (by omega)
    have henv := harperScheduledOscillationEnvelope_le_clog_shift
      hC hshiftK hthetaK
    have hpow : (1 / 2 : ℝ) ^ (2 * (J + k)) ≤
        (1 / 2 : ℝ) ^ (J + k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc
      harperScheduledOscillationEnvelope M c C (k + start) ≤
          (1 / 2 : ℝ) ^ (J + k) +
            5 * (C + 1) * (1 / 2 : ℝ) ^ (2 * (J + k)) := henv
      _ ≤ (1 / 2 : ℝ) ^ (J + k) +
            5 * (C + 1) * (1 / 2 : ℝ) ^ (J + k) := by
        gcongr
      _ = A * (1 / 2 : ℝ) ^ (J + k) := by
        dsimp [A]
        ring
  have hleft : Summable (fun k : ℕ ↦
      harperScheduledOscillationEnvelope M c C (k + start)) :=
    (summable_nat_add_iff start).2
      (summable_harperScheduledOscillationEnvelope M hc hC)
  have hright : Summable (fun k : ℕ ↦
      A * (1 / 2 : ℝ) ^ (J + k)) := by
    apply (summable_geometric_two.mul_left (A * (1 / 2 : ℝ) ^ J)).congr
    intro k
    rw [pow_add]
    ring
  calc
    harperScheduledErrorTail
        (harperScheduledOscillationEnvelope M c C) start =
        ∑' k : ℕ,
          harperScheduledOscillationEnvelope M c C (k + start) := rfl
    _ ≤ ∑' k : ℕ, A * (1 / 2 : ℝ) ^ (J + k) :=
      hleft.tsum_le_tsum hterm hright
    _ = ∑' k : ℕ,
        (A * (1 / 2 : ℝ) ^ J) * (1 / 2 : ℝ) ^ k := by
      congr 1
      funext k
      rw [pow_add]
      ring
    _ = (A * (1 / 2 : ℝ) ^ J) * 2 := by
      rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
    _ = K := by
      dsimp [K]
      ring



theorem
    exists_harperScheduledMovingHeightVerticalCumulativeUniformConstants :
    ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ M start n y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ start →
          harperBlockEndpoint (start + n) ≤ y →
            ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ k : Fin n,
              |(∑ i ∈ Finset.Iic k,
                  harperScheduledReciprocalMass y
                    (start + (i : ℕ))) -
                  ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ E ∧
                |harperScheduledVerticalCumulativeDrift y start n t k -
                    ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ D := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, Jclose, hclose⟩ :=
    exists_harperScheduledMovingHeightVerticalCumulativeDrift_close
  obtain ⟨Kosc, hKosc, Josc, hosc⟩ :=
    exists_harperScheduledMovingHeightOscillationTail_constant_bound
      hc hC.le
  let E : ℝ :=
    ∑' j : ℕ, harperScheduledReciprocalEnvelope c₀ C₀ j
  let D : ℝ := E + (1 / 2 : ℝ) * Kosc +
    2 * (∑' j : ℕ, harperScheduledSquareEnvelope j) +
    (9 / 64 : ℝ)
  let J := max Jclose Josc
  have hE : 0 ≤ E := by
    dsimp [E]
    exact tsum_nonneg (harperScheduledReciprocalEnvelope_nonneg hC₀.le)
  have hsquareTsum : 0 ≤
      ∑' j : ℕ, harperScheduledSquareEnvelope j :=
    tsum_nonneg harperScheduledSquareEnvelope_nonneg
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨E, hE, D, hD, J, ?_⟩
  intro M start n y hstart hy t htLower htUpper k
  have h := hclose M start n y (by omega) hy t htLower htUpper k
  have hrecTail :
      harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start ≤ E := by
    dsimp [E]
    exact harperScheduledErrorTail_le_tsum
      (harperScheduledReciprocalEnvelope_nonneg hC₀.le)
      (summable_harperScheduledReciprocalEnvelope hc₀ hC₀.le) start
  have hoscTail :
      harperScheduledErrorTail
          (harperScheduledOscillationEnvelope M c C) start ≤ Kosc :=
    hosc M start (by omega)
  have hsquareTail :
      harperScheduledErrorTail harperScheduledSquareEnvelope start ≤
        ∑' j : ℕ, harperScheduledSquareEnvelope j :=
    harperScheduledErrorTail_le_tsum
      harperScheduledSquareEnvelope_nonneg
      summable_harperScheduledSquareEnvelope start
  constructor
  · exact h.1.trans hrecTail
  · exact h.2.trans (by
      dsimp [D]
      nlinarith)



theorem
    exists_harperScheduledCentralBandVerticalCumulativeUniformConstants :
    ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ d start n y : ℕ, J + d ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| →
            |t| ≤ (1 / 2 : ℝ) ^ d → ∀ k : Fin n,
              |(∑ i ∈ Finset.Iic k,
                  harperScheduledReciprocalMass y
                    (start + (i : ℕ))) -
                  ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ E ∧
                |harperScheduledVerticalCumulativeDrift y start n t k -
                    ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ D := by
  obtain ⟨K, hK, J, hbound⟩ :=
    exists_harperScheduledCentralBandVerticalCumulativeDrift_constant_bound
  exact ⟨K, hK, K, hK, J, hbound⟩



theorem
    exists_harperScheduledMovingAndCentralVerticalCumulativeUniformConstants :
    ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      (∀ M start n y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ start →
          harperBlockEndpoint (start + n) ≤ y →
            ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ k : Fin n,
              |(∑ i ∈ Finset.Iic k,
                  harperScheduledReciprocalMass y
                    (start + (i : ℕ))) -
                  ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ E ∧
                |harperScheduledVerticalCumulativeDrift y start n t k -
                    ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ D) ∧
      (∀ d start n y : ℕ, J + d ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| →
            |t| ≤ (1 / 2 : ℝ) ^ d → ∀ k : Fin n,
              |(∑ i ∈ Finset.Iic k,
                  harperScheduledReciprocalMass y
                    (start + (i : ℕ))) -
                  ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ E ∧
                |harperScheduledVerticalCumulativeDrift y start n t k -
                    ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ D) := by
  obtain ⟨E₁, hE₁, D₁, hD₁, J₁, hnoncentral⟩ :=
    exists_harperScheduledMovingHeightVerticalCumulativeUniformConstants
  obtain ⟨E₂, hE₂, D₂, hD₂, J₂, hcentral⟩ :=
    exists_harperScheduledCentralBandVerticalCumulativeUniformConstants
  let E := max E₁ E₂
  let D := max D₁ D₂
  let J := max J₁ J₂
  have hE : 0 ≤ E := hE₁.trans (le_max_left E₁ E₂)
  have hD : 0 ≤ D := hD₁.trans (le_max_left D₁ D₂)
  refine ⟨E, hE, D, hD, J, ?_, ?_⟩
  · intro M start n y hstart hy t htLower htUpper k
    have h := hnoncentral M start n y (by omega) hy t htLower htUpper k
    exact ⟨h.1.trans (le_max_left E₁ E₂),
      h.2.trans (le_max_left D₁ D₂)⟩
  · intro d start n y hstart hy t htLower htUpper k
    have h := hcentral d start n y (by omega) hy t htLower htUpper k
    exact ⟨h.1.trans (le_max_right E₁ E₂),
      h.2.trans (le_max_right D₁ D₂)⟩

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceParameterBounds.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



theorem candidate_eventually_covarianceSchedule_scalar_bounds (J : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      let q := Real.log T
      let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
      let L := Real.log (candidateEulerTopCutoff T : ℝ)
      let M := (candidateCovarianceScheduleHeight T : ℝ)
      1 ≤ q ∧ 0 < T ∧ 0 ≤ A ∧ 0 ≤ L ∧ 0 ≤ M ∧
      A ≤ (2 : ℝ) ^ J * q ^ 2 ∧ L ≤ T ∧ M ≤ 2 * q ^ 2 ∧
      1 / candidateCovarianceScheduleLowerHeight T ≤ 2 * q ^ 2 ∧
      q ^ 2 ≤ T ^ ((3 : ℝ) / 4) ∧ 2 * M ≤ T ∧
      Real.log (1 + 2 * T * M) ≤ 3 * q ∧
      Real.log (1 + 2 * L * M) ≤ 3 * q ∧
      A * (2 * M) + 3 * Real.log (1 + L * (2 * M)) ≤
        (4 * (2 : ℝ) ^ J + 9) * q ^ 4 := by
  have hq : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  have hsmall := Real.isLittleO_pow_log_id_atTop (n := 2) |>.tendsto_div_nhds_zero
  have hsmallpow := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (3 : ℝ) / 4) (by norm_num)).tendsto_div_nhds_zero
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    hq.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    (tendsto_order.mp hsmall).2 (1 / 4) (by norm_num),
    (tendsto_order.mp hsmallpow).2 1 (by norm_num)] with T hlog hT2 hTbase hqbase hs hp
  let q := Real.log T
  let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
  let L := Real.log (candidateEulerTopCutoff T : ℝ)
  let M := (candidateCovarianceScheduleHeight T : ℝ)
  have hT : 0 < T := by linarith
  have hAn : 0 ≤ A := zero_le_one.trans (Problem520.one_le_log_harperBlockEndpoint _)
  have hLn : 0 ≤ L := zero_le_one.trans (Problem520.one_le_log_harperBlockEndpoint _)
  have hMn : 0 ≤ M := Nat.cast_nonneg _
  have hA : A ≤ (2 : ℝ) ^ J * q ^ 2 :=
    (candidate_covarianceSchedule_start_log_bounds J hqbase).2
  have hL : L ≤ T := (candidateEulerTopCutoff_log_bounds hTbase).2
  have hM : M ≤ 2 * q ^ 2 := by
    have hh := (candidate_covarianceSchedule_height_bounds T).2
    change M < q ^ 2 + 1 at hh
    change 1 ≤ q at hlog
    nlinarith
  have htime : 2 * M ≤ T := by
    change q ^ 2 / T < 1 / 4 at hs
    have hh := (div_lt_iff₀ hT).mp hs
    linarith
  have hpow : q ^ 2 ≤ T ^ ((3 : ℝ) / 4) := by
    norm_num only [Real.rpow_ofNat] at hp
    simpa only [one_mul] using ((div_lt_iff₀ (Real.rpow_pos_of_pos hT _)).mp hp).le
  have hlogBound (V : ℝ) (hVn : 0 ≤ V) (hVT : V ≤ T) :
      Real.log (1 + 2 * V * M) ≤ 3 * q := by
    have hm : 2 * V * M ≤ T ^ 2 := by
      have hv := mul_le_mul_of_nonneg_right hVT (show 0 ≤ 2 * M by positivity)
      have ht := mul_le_mul_of_nonneg_left htime hT.le
      nlinarith
    have hh : Real.log (1 + 2 * V * M) ≤ Real.log (2 * T ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hT.ne'), Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT2
    dsimp only [q]
    linarith
  have hlogT := hlogBound T hT.le le_rfl
  have hlogL := hlogBound L hLn hL
  have hU : A * (2 * M) + 3 * Real.log (1 + L * (2 * M)) ≤
      (4 * (2 : ℝ) ^ J + 9) * q ^ 4 := by
    have hpAM := mul_le_mul hA (show 2 * M ≤ 4 * q ^ 2 by linarith) (by positivity)
      (by positivity)
    have hq4 : q ≤ q ^ 4 := by
      change 1 ≤ q at hlog
      have hq2 : 1 ≤ q ^ 2 := by nlinarith
      nlinarith [sq_nonneg (q ^ 2 - 1)]
    rw [show L * (2 * M) = 2 * L * M by ring]
    nlinarith
  exact ⟨hlog, hT, hAn, hLn, hMn, hA, hL, hM,
    candidate_covarianceSchedule_lowerHeight_inv_le hqbase, hpow, htime, hlogT, hlogL, hU⟩

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMomentRates.lean.
section

open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section



theorem candidate_covarianceSchedule_variable_power_tendsto_zero
    (a b : ℝ) (hab : a + b / 4000 < 0) :
    Tendsto (fun T : ℝ => T ^ a *
      Real.log T ^ (b * (candidateCovarianceScheduleOrder T : ℝ))) atTop (𝓝 0) := by
  let r := (a + b / 4000) / 2
  have hr : r < 0 := by dsimp [r]; linarith
  have hl := candidate_covarianceSchedule_order_log_ratio_tendsto.const_mul b |>.const_add a
  have hlim : Tendsto (fun T : ℝ => T ^ r) atTop (𝓝 0) :=
    by simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  apply squeeze_zero' (g := fun T : ℝ => T ^ r)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_pos hT).le _)
  · have he := (tendsto_order.mp hl).2 r (by dsimp [r]; linarith)
    filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T he hT
    have hTp : 0 < T := by linarith
    have hq : 0 < Real.log T := Real.log_pos hT
    have hex : a * Real.log T + b * (candidateCovarianceScheduleOrder T : ℝ) *
        Real.log (Real.log T) ≤ r * Real.log T := by
      have hh := mul_le_mul_of_nonneg_right he.le hq.le
      field_simp at hh
      nlinarith
    rw [Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hTp,
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hex])
  · exact hlim



theorem candidate_covarianceSchedule_near_majorant_tendsto_zero :
    Tendsto (fun T : ℝ =>
      T ^ ((1 : ℝ) / 5) * Real.log T ^ (-1886 * (candidateCovarianceScheduleOrder T : ℝ)) +
      T ^ (-(1 : ℝ) / 20) * Real.log T ^ (131 * (candidateCovarianceScheduleOrder T : ℝ)) +
      T ^ (-(3 : ℝ) / 10) * Real.log T ^ (130 * (candidateCovarianceScheduleOrder T : ℝ)))
      atTop (𝓝 0) := by
  have h₁ := candidate_covarianceSchedule_variable_power_tendsto_zero (1 / 5) (-1886) (by norm_num)
  have h₂ := candidate_covarianceSchedule_variable_power_tendsto_zero (-1 / 20) 131 (by norm_num)
  have h₃ := candidate_covarianceSchedule_variable_power_tendsto_zero (-3 / 10) 130 (by norm_num)
  simpa only [add_zero] using (h₁.add h₂).add h₃

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyReverseUniform.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal

namespace Erdos.Problem1144
noncomputable section



theorem candidate_exists_uniform_start_rankinVarianceWindow
    :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      Problem520.harperBlockEndpoint (j + gap + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            (1 / 4 : ℝ) < harperRankinLinearBlockVariance y
                (Problem520.harperScheduledPrimeBlock y j)
                (4 * V / Real.log (y : ℝ)) t t ∧
              harperRankinLinearBlockVariance y
                (Problem520.harperScheduledPrimeBlock y j)
                (4 * V / Real.log (y : ℝ)) t t < 3 / 8 := by
  obtain ⟨J, hwindow⟩ := exists_harperRankinScheduledCentralBandVarianceWindow
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hgap⟩ := exists_harperRankinRadialGap V
  refine ⟨gap, ?_⟩
  intro d j y hj hy t htLower htUpper
  have hyNear : Problem520.harperBlockEndpoint (j + 1) ≤ y := by
    exact (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hyOne : 1 < y := by
    have hbase := Problem520.harperBlockEndpoint_ge_sixteen (j + gap + 1)
    omega
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by
    positivity
  exact hwindow d j y hj hyNear
    (4 * V / Real.log (y : ℝ)) t ha
    (fun p hpS ↦
      harperRankinScheduledPrime_radialWeight_of_gap hgap hy p hpS)
    htLower htUpper



theorem
    candidate_exists_uniform_start_rankinReverseInterval
    :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      Problem520.harperBlockEndpoint (j + gap + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ b : ℝ,
              |b| + 1 ≤ (1 / 4 : ℝ) *
                Real.sqrt (((2 ^ j : ℕ) : ℝ)) →
              (1 - Problem520.harperScheduledRelativeIntervalWidth j) *
                  (harperRankinGaussianBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y j)
                    (4 * V / Real.log (y : ℝ)) t t).real
                      (Ioc b
                        (b + Problem520.harperScheduledRelativeIntervalWidth j)) ≤
                (harperRankinCenteredLinearBlockLaw y
                  (Problem520.harperScheduledPrimeBlock y j)
                  (4 * V / Real.log (y : ℝ)) t t).real
                    (Ioc b
                      (b + Problem520.harperScheduledRelativeIntervalWidth j)) := by
  obtain ⟨Jvar, hvar⟩ := candidate_exists_uniform_start_rankinVarianceWindow
  obtain ⟨Jbudget, hbudget⟩ := eventually_atTop.1
    Problem520.eventually_harperScheduledStrongBudget_le_width_mul_relativeGaussianMass
  refine ⟨max Jvar Jbudget, ?_⟩
  intro V hV
  obtain ⟨gap, hvar⟩ := hvar V hV
  refine ⟨gap, ?_⟩
  intro d j y hj hy t htLower htUpper b hb
  have hjvar : Jvar + d ≤ j := by omega
  have hjbudget : Jbudget ≤ j := by omega
  have hyOne : 1 < y := by
    have hbase := Problem520.harperBlockEndpoint_ge_sixteen (j + gap + 1)
    omega
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  have hvariance := hvar d j y hjvar hy t htLower htUpper
  let rho := harperRankinCenteredLinearBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j)
    (4 * V / Real.log (y : ℝ)) t t
  let nu := harperRankinGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j)
    (4 * V / Real.log (y : ℝ)) t t
  let delta := Problem520.harperScheduledRelativeIntervalWidth j
  have hdist : Problem520.harperCDFDistance rho nu ≤
      130 / Problem520.harperScheduledStrongComparisonFrequency j := by
    simpa only [rho, nu] using
      harperRankinScheduledBlockCDFDistance_le_strong y j ha t t hvariance.1
  have habs : |rho.real (Ioc b (b + delta)) -
      nu.real (Ioc b (b + delta))| ≤
        2 * Problem520.harperCDFDistance rho nu :=
    Problem520.abs_measureReal_Ioc_sub_le_two_mul_cdfDistance rho nu
      (by dsimp [delta]; linarith
        [Problem520.harperScheduledRelativeIntervalWidth_pos j])
  have hgaussian :
      (delta / 2) * Real.exp (-2 * (|b| + 1) ^ 2) ≤
        nu.real (Ioc b (b + delta)) := by
    dsimp only [nu, harperRankinGaussianBlockLaw]
    exact Problem520.gaussianReal_real_Ioc_ge_of_variance_quarter_half
      (v := harperRankinLinearBlockVarianceNNReal y
        (Problem520.harperScheduledPrimeBlock y j)
        (4 * V / Real.log (y : ℝ)) t t)
      (by simpa only [coe_harperRankinLinearBlockVarianceNNReal] using
        hvariance.1.le)
      (by
        simpa only [coe_harperRankinLinearBlockVarianceNNReal] using
          hvariance.2.le.trans (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2))
      (by simpa only [delta] using
        Problem520.harperScheduledRelativeIntervalWidth_pos j)
      (by simpa only [delta] using
        Problem520.harperScheduledRelativeIntervalWidth_le_one j)
  have hbudgetj := hbudget j hjbudget b hb
  have herr : nu.real (Ioc b (b + delta)) -
      rho.real (Ioc b (b + delta)) ≤
        delta * nu.real (Ioc b (b + delta)) := by
    calc
      nu.real (Ioc b (b + delta)) - rho.real (Ioc b (b + delta)) ≤
          |rho.real (Ioc b (b + delta)) -
            nu.real (Ioc b (b + delta))| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      _ ≤ 2 * Problem520.harperCDFDistance rho nu := habs
      _ ≤ 2 * (130 /
          Problem520.harperScheduledStrongComparisonFrequency j) := by gcongr
      _ = 260 /
          Problem520.harperScheduledStrongComparisonFrequency j := by ring
      _ ≤ delta * ((delta / 2) *
          Real.exp (-2 * (|b| + 1) ^ 2)) := by
        simpa only [delta] using hbudgetj
      _ ≤ delta * nu.real (Ioc b (b + delta)) := by
        gcongr
        exact (Problem520.harperScheduledRelativeIntervalWidth_pos j).le
  dsimp only [rho, nu, delta] at herr ⊢
  linarith



theorem
    candidate_exists_uniform_start_rankinReverseCell
    :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ n y : ℕ,
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ z : Fin n → ℤ,
              (∀ i : Fin n,
                |(z i : ℝ) *
                    Problem520.harperScheduledRelativeIntervalWidth
                      (start + (i : ℕ))| + 1 ≤
                  (1 / 4 : ℝ) *
                    Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ))) →
              (3 / 4 : ℝ) *
                  (Measure.pi (fun i : Fin n =>
                    harperRankinGaussianBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + (i : ℕ)))
                      (4 * V / Real.log (y : ℝ)) t t)).real
                    (Problem520.harperLatticeIocCell
                      (fun i : Fin n =>
                        Problem520.harperScheduledRelativeIntervalWidth
                          (start + (i : ℕ))) z) ≤
                (Measure.pi (fun i : Fin n =>
                  harperRankinCenteredLinearBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : ℕ)))
                    (4 * V / Real.log (y : ℝ)) t t)).real
                  (Problem520.harperLatticeIocCell
                    (fun i : Fin n =>
                      Problem520.harperScheduledRelativeIntervalWidth
                        (start + (i : ℕ))) z) := by
  obtain ⟨Jlocal, hlocal⟩ := candidate_exists_uniform_start_rankinReverseInterval
  refine ⟨max Jlocal 4, ?_⟩
  intro V hV
  obtain ⟨gap, hlocal⟩ := hlocal V hV
  refine ⟨gap, ?_⟩
  intro d start hstart n y hy t htLower htUpper z hz
  have hstartLocal : Jlocal + d ≤ start := by omega
  have hstartFour : 4 ≤ start := by omega
  let rho : Fin n → Measure ℝ := fun i =>
    harperRankinCenteredLinearBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      (4 * V / Real.log (y : ℝ)) t t
  let nu : Fin n → Measure ℝ := fun i =>
    harperRankinGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      (4 * V / Real.log (y : ℝ)) t t
  let delta : Fin n → ℝ := fun i =>
    Problem520.harperScheduledRelativeIntervalWidth (start + (i : ℕ))
  have hendpoint (i : Fin n) :
      Problem520.harperBlockEndpoint
          (start + (i : ℕ) + gap + 1) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hcoord (i : Fin n) :
      (1 - delta i) *
          (nu i).real (Ioc ((z i : ℝ) * delta i)
            ((z i : ℝ) * delta i + delta i)) ≤
        (rho i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i)) := by
    exact hlocal d (start + (i : ℕ)) y (by omega) (hendpoint i)
      t htLower htUpper ((z i : ℝ) * delta i)
      (by simpa only [delta] using hz i)
  rw [Problem520.harperLatticeIocCell,
    Problem520.measureReal_pi_harperCoordinateIocCell,
    Problem520.measureReal_pi_harperCoordinateIocCell]
  have hprodCoord :
      (∏ i : Fin n, (1 - delta i) *
        (nu i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i))) ≤
        ∏ i : Fin n,
          (rho i).real (Ioc ((z i : ℝ) * delta i)
            ((z i : ℝ) * delta i + delta i)) := by
    exact Finset.prod_le_prod₀
      (fun i _hi => mul_nonneg
        (sub_nonneg.mpr
          (Problem520.harperScheduledRelativeIntervalWidth_le_one _))
        measureReal_nonneg)
      (fun i _hi => hcoord i)
  have hfactor : (3 / 4 : ℝ) ≤ ∏ i : Fin n, (1 - delta i) := by
    simpa only [delta] using
      three_fourths_le_prod_one_sub_harperScheduledRelativeIntervalWidth
        start n hstartFour
  have hnuNonneg : 0 ≤ ∏ i : Fin n,
      (nu i).real (Ioc ((z i : ℝ) * delta i)
        ((z i : ℝ) * delta i + delta i)) :=
    Finset.prod_nonneg fun i _hi => measureReal_nonneg
  calc
    (3 / 4 : ℝ) * ∏ i : Fin n,
        (nu i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i)) ≤
        (∏ i : Fin n, (1 - delta i)) *
          ∏ i : Fin n, (nu i).real
            (Ioc ((z i : ℝ) * delta i)
              ((z i : ℝ) * delta i + delta i)) :=
      mul_le_mul_of_nonneg_right hfactor hnuNonneg
    _ = ∏ i : Fin n, (1 - delta i) *
        (nu i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i)) := by
      rw [Finset.prod_mul_distrib]
    _ ≤ _ := hprodCoord



theorem
    candidate_exists_uniform_start_rankinReverseBarrier
    :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ n y : ℕ,
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ lower upper : Fin n → ℝ,
              (3 / 4 : ℝ) *
                  (Measure.pi (fun i : Fin n =>
                    harperRankinGaussianBlockLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + (i : ℕ)))
                      (4 * V / Real.log (y : ℝ)) t t)).real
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
                        (Problem520.harperScheduledModerateRadius start n)) ≤
                (Measure.pi (fun i : Fin n =>
                  harperRankinCenteredLinearBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : ℕ)))
                    (4 * V / Real.log (y : ℝ)) t t)).real
                  (Problem520.harperPartialSumBarrierSet lower upper) := by
  obtain ⟨Jcell, hcell⟩ := candidate_exists_uniform_start_rankinReverseCell
  refine ⟨Jcell, ?_⟩
  intro V hV
  obtain ⟨gap, hcell⟩ := hcell V hV
  refine ⟨gap, ?_⟩
  intro d start hstart n y hy t htLower htUpper lower upper
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  let R := Problem520.harperScheduledModerateRadius start n
  let lower' : Fin n → ℝ := fun k =>
    lower k + Problem520.harperCumulativeCellWidth delta k
  let upper' : Fin n → ℝ := fun k =>
    upper k - Problem520.harperCumulativeCellWidth delta k
  apply const_mul_measureReal_inter_contractedBarrier_box_le_barrier
    (P := Measure.pi (fun i : Fin n =>
      harperRankinCenteredLinearBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        (4 * V / Real.log (y : ℝ)) t t))
    (Q := Measure.pi (fun i : Fin n =>
      harperRankinGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        (4 * V / Real.log (y : ℝ)) t t))
    (C := (3 / 4 : ℝ)) (delta := delta) (R := R)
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

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperEntropyLossArithmetic.lean.
section

namespace Erdos
namespace Problem520




















noncomputable def harperShellEntropyLossConstant (J : ℕ) : ℝ :=
  Real.log 4 + Real.log 4097 / 2 +
    (J : ℝ) * Real.log 2 / 2 + Real.log 2 + 6


theorem harperShellEntropyLossConstant_nonneg (J : ℕ) :
    0 ≤ harperShellEntropyLossConstant J := by
  unfold harperShellEntropyLossConstant
  positivity



private theorem natCast_clog_two_mul_log_two_le (n : ℕ) (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) * Real.log 2 ≤
      Real.log 2 + Real.log (n : ℝ) := by
  have hclog : 0 < Nat.clog 2 n :=
    Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2 ^ (Nat.clog 2 n).pred < n :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpowNat : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    rw [← Nat.succ_pred_eq_of_pos hclog, pow_succ]
    omega
  have hpowReal :
      (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * (n : ℝ) := by
    exact_mod_cast hpowNat
  have hlog := Real.log_le_log
    (by positivity : 0 < (2 : ℝ) ^ Nat.clog 2 n) hpowReal
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
  exact hlog


private theorem harperExplicitPrefixEntropyCoefficient_shell_le
    (shell : ℕ) :
    harperExplicitPrefixEntropyCoefficient (shell + 1) ≤
      4097 * (shell + 1) := by
  unfold harperExplicitPrefixEntropyCoefficient
  omega



private theorem log_harperExplicitPrefixEntropyCoefficient_shell_le
    (shell : ℕ) :
    Real.log (harperExplicitPrefixEntropyCoefficient (shell + 1) : ℝ) ≤
      Real.log 4097 + Real.log ((shell + 1 : ℕ) : ℝ) := by
  have hcoefPos :
      0 < (harperExplicitPrefixEntropyCoefficient (shell + 1) : ℝ) := by
    exact_mod_cast (show 0 < harperExplicitPrefixEntropyCoefficient
      (shell + 1) by
        unfold harperExplicitPrefixEntropyCoefficient
        omega)
  have hcoef :
      (harperExplicitPrefixEntropyCoefficient (shell + 1) : ℝ) ≤
        4097 * (((shell + 1 : ℕ) : ℝ)) := by
    exact_mod_cast harperExplicitPrefixEntropyCoefficient_shell_le shell
  calc
    Real.log (harperExplicitPrefixEntropyCoefficient (shell + 1) : ℝ) ≤
        Real.log (4097 * (((shell + 1 : ℕ) : ℝ))) :=
      Real.log_le_log hcoefPos hcoef
    _ = Real.log 4097 + Real.log ((shell + 1 : ℕ) : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]



private theorem economicalShellStart_log_shift_le (shell : ℕ) :
    (Nat.clog 2 (shell + 2) : ℝ) * Real.log 2 ≤
      2 * Real.log 2 + Real.log ((shell + 1 : ℕ) : ℝ) := by
  have hclog := natCast_clog_two_mul_log_two_le (shell + 2) (by omega)
  have hcast :
      (((shell + 2 : ℕ) : ℝ)) ≤
        2 * (((shell + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (show shell + 2 ≤ 2 * (shell + 1) by omega)
  have hlog :
      Real.log (((shell + 2 : ℕ) : ℝ)) ≤
        Real.log (2 * (((shell + 1 : ℕ) : ℝ))) :=
    Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  linarith



private theorem log_shellScale_le_six_mul_localMomentLoss (shell : ℕ) :
    Real.log ((shell + 1 : ℕ) : ℝ) ≤
      6 * harperLocalMomentLoss shell := by
  have h := Real.log_natCast_le_rpow_div (shell + 1)
    (show (0 : ℝ) < 1 / 6 by norm_num)
  change Real.log ((shell + 1 : ℕ) : ℝ) ≤
    (((shell + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) / ((1 : ℝ) / 6) at h
  unfold harperLocalMomentLoss harperShellScale
  calc
    Real.log ((shell + 1 : ℕ) : ℝ) ≤
        (((shell + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) / ((1 : ℝ) / 6) := h
    _ = 6 * (((shell + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) := by ring


private theorem one_le_harperLocalMomentLoss (shell : ℕ) :
    1 ≤ harperLocalMomentLoss shell := by
  unfold harperLocalMomentLoss harperShellScale
  exact Real.one_le_rpow (by norm_num) (by norm_num)





theorem
    harperExplicitPrefixEntropyBase_economicalShellStart_le_localMomentLoss
    (J shell : ℕ) :
    harperExplicitPrefixEntropyBase
        (harperEconomicalShellStart J shell) (shell + 1) ≤
      harperShellEntropyLossConstant J * harperLocalMomentLoss shell := by
  have hcoef :=
    log_harperExplicitPrefixEntropyCoefficient_shell_le shell
  have hshift := economicalShellStart_log_shift_le shell
  have hlog := log_shellScale_le_six_mul_localMomentLoss shell
  have hloss := one_le_harperLocalMomentLoss shell
  push_cast at hcoef hshift hlog
  let A : ℝ := Real.log 4 + Real.log 4097 / 2 +
    (J : ℝ) * Real.log 2 / 2 + Real.log 2
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  calc
    harperExplicitPrefixEntropyBase
        (harperEconomicalShellStart J shell) (shell + 1) ≤
        A + Real.log ((shell : ℝ) + 1) := by
      unfold harperExplicitPrefixEntropyBase harperEconomicalShellStart
        harperEconomicalStart
      push_cast
      dsimp [A]
      linear_combination (1 / 2 : ℝ) * hcoef + (1 / 2 : ℝ) * hshift
    _ ≤ A + 6 * harperLocalMomentLoss shell := by
      linarith
    _ ≤ (A + 6) * harperLocalMomentLoss shell := by
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hloss)]
    _ = harperShellEntropyLossConstant J *
        harperLocalMomentLoss shell := by
      unfold harperShellEntropyLossConstant
      dsimp [A]


noncomputable def harperCentralEntropyLinearConstant (J : ℕ) : ℝ :=
  Real.log 4 + Real.log 4097 / 2 +
    (J : ℝ) * Real.log 2 / 2

theorem harperCentralEntropyLinearConstant_nonneg (J : ℕ) :
    0 ≤ harperCentralEntropyLinearConstant J := by
  unfold harperCentralEntropyLinearConstant
  positivity



theorem harperExplicitPrefixEntropyBase_economicalCentralStart_eq_linear
    (J depth : ℕ) :
    harperExplicitPrefixEntropyBase
        (harperEconomicalCentralStart J depth) 1 =
      harperCentralEntropyLinearConstant J +
        (depth : ℝ) * Real.log 2 / 2 := by
  unfold harperExplicitPrefixEntropyBase harperEconomicalCentralStart
    harperEconomicalStart harperCentralEntropyLinearConstant
    harperExplicitPrefixEntropyCoefficient
  push_cast
  ring



theorem harperExplicitPrefixEntropyBase_economicalCentralStart_le_depth
    (J depth : ℕ) :
    harperExplicitPrefixEntropyBase
        (harperEconomicalCentralStart J depth) 1 ≤
      (harperCentralEntropyLinearConstant J + Real.log 2 / 2) *
        ((depth : ℝ) + 1) := by
  rw [harperExplicitPrefixEntropyBase_economicalCentralStart_eq_linear]
  have hC := harperCentralEntropyLinearConstant_nonneg J
  have hlog : 0 ≤ Real.log 2 / 2 := by positivity
  have hdepth : 0 ≤ (depth : ℝ) := by positivity
  nlinarith [mul_nonneg hC hdepth]

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPositiveLogRestrictedRecursion.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem520














noncomputable def harperPrefixPositiveLogBarrier
    {n : ℕ} (x : ℝ) (k : Fin n) : ℝ :=
  x + 8 * Real.log ((k.val + 2 : ℕ) : ℝ)


noncomputable def harperPrefixGoodPositiveLogWitnessEvent
    (y start n : ℕ) (t x : ℝ) (lower : Fin n → ℝ) :
    Set (HarperPrimeCube y) :=
  (harperScheduledCenteredBlockVectorVarying y start n t
      (harperScheduledVerticalCheckpoint start n t)) ⁻¹'
    harperPartialSumBarrierSet lower (harperPrefixPositiveLogBarrier x)




theorem harperPrefixEnergyWindowGoodSet_subset_positiveLogWitnessEvent
    (y start n M : ℕ) (t x : ℝ)
    (lowerEnergy upperEnergy : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (lowerBarrier : Fin n → ℝ)
    (ht : |t| ≤ M)
    (hlowerPos : ∀ k : Fin n,
      0 < lowerEnergy (k.val + 1)
        (harperScheduledVerticalPrefixAt start n t k))
    (hlower : ∀ k : Fin n,
      lowerBarrier k +
          harperScheduledVerticalCumulativeDrift y start n t k +
          harperScheduledLogTaylorAllowance start ≤
        Real.log
          (lowerEnergy (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2)
    (hupper : ∀ k : Fin n,
      Real.log
          (upperEnergy (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2 ≤
        harperPrefixPositiveLogBarrier x k +
          harperScheduledVerticalCumulativeDrift y start n t k -
          harperScheduledLogTaylorAllowance start) :
    harperPrefixEnergyWindowGoodSet
        y start n M lowerEnergy upperEnergy ⊆
      harperPrefixGoodPositiveLogWitnessEvent
        y start n t x lowerBarrier := by
  intro eta heta
  have hrelaxed :=
    harperScheduledCenteredBlockVectorVarying_mem_prefixEnergyBarrier_of_good
      y start n M t eta lowerEnergy upperEnergy ht heta hlowerPos
  rw [mem_harperPartialSumBarrierSet] at hrelaxed
  unfold harperPrefixGoodPositiveLogWitnessEvent
  change harperScheduledCenteredBlockVectorVarying y start n t
      (harperScheduledVerticalCheckpoint start n t) eta ∈
    harperPartialSumBarrierSet lowerBarrier
      (harperPrefixPositiveLogBarrier x)
  rw [mem_harperPartialSumBarrierSet]
  intro k
  have hk := hrelaxed k
  constructor
  · unfold harperPrefixEnergyRelaxedLowerBarrier at hk
    linarith [hlower k]
  · unfold harperPrefixEnergyRelaxedUpperBarrier at hk
    linarith [hupper k]


theorem harperOmegaPrefixEnergyWindowGoodEvent_subset_preimage_positiveLogWitness
    (y start n M : ℕ) (t x : ℝ)
    (lowerEnergy upperEnergy : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (lowerBarrier : Fin n → ℝ)
    (ht : |t| ≤ M)
    (hlowerPos : ∀ k : Fin n,
      0 < lowerEnergy (k.val + 1)
        (harperScheduledVerticalPrefixAt start n t k))
    (hlower : ∀ k : Fin n,
      lowerBarrier k +
          harperScheduledVerticalCumulativeDrift y start n t k +
          harperScheduledLogTaylorAllowance start ≤
        Real.log
          (lowerEnergy (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2)
    (hupper : ∀ k : Fin n,
      Real.log
          (upperEnergy (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2 ≤
        harperPrefixPositiveLogBarrier x k +
          harperScheduledVerticalCumulativeDrift y start n t k -
          harperScheduledLogTaylorAllowance start) :
    harperOmegaPrefixEnergyWindowGoodEvent
        y start n M lowerEnergy upperEnergy ⊆
      harperPrimeRestriction y ⁻¹'
        harperPrefixGoodPositiveLogWitnessEvent
          y start n t x lowerBarrier := by
  intro omega homega
  exact harperPrefixEnergyWindowGoodSet_subset_positiveLogWitnessEvent
    y start n M t x lowerEnergy upperEnergy lowerBarrier ht
      hlowerPos hlower hupper homega






theorem integral_harperEulerSetEnergy_rpow_le_of_prefixGoodPositiveLogBridge
    {y : ℕ} (hy : 2 ≤ y)
    {I : Set ℝ} (hI : MeasurableSet I) (hIfinite : volume I ≠ ∞)
    (start n M : ℕ)
    (lowerEnergy upperEnergy : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (upperFirstMoment : ℕ → ℝ)
    (inverseFirstMoment : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (x : ℝ) (lowerBarrier : ℝ → Fin n → ℝ)
    (hlowerEnergyPos : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < lowerEnergy m u)
    (hupperEnergyPos : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < upperEnergy m u)
    (hupperMoment : ∀ m, m ∈ Finset.Icc 1 n →
      harperPrefixEulerNormalizer y start m ≤ upperFirstMoment m)
    (hinverseMoment : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        harperPrefixEulerReciprocalFirstMoment y start m u ≤
          inverseFirstMoment m u)
    (htiltUpper : ∀ t ∈ I, |t| ≤ M)
    (hlowerBridge : ∀ t ∈ I, ∀ k : Fin n,
      lowerBarrier t k +
          harperScheduledVerticalCumulativeDrift y start n t k +
          harperScheduledLogTaylorAllowance start ≤
        Real.log
          (lowerEnergy (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2)
    (hupperBridge : ∀ t ∈ I, ∀ k : Fin n,
      Real.log
          (upperEnergy (k.val + 1)
            (harperScheduledVerticalPrefixAt start n t k)) / 2 ≤
        harperPrefixPositiveLogBarrier x k +
          harperScheduledVerticalCumulativeDrift y start n t k -
          harperScheduledLogTaylorAllowance start)
    (H : ℝ) (hH : 0 ≤ H)
    (hprob : ∀ t ∈ I,
      (harperTiltedCubeLaw y t).real
          (harperPrefixGoodPositiveLogWitnessEvent
            y start n t x (lowerBarrier t)) ≤ H)
    {q r : ℝ} (hq : 0 < q) (hqr : q < r) (hr1 : r ≤ 1) :
    (∫ omega, harperEulerSetEnergy y I omega ^ q ∂μ) ≤
      (harperExplicitMertensConstant * (volume.real I * H)) ^ q +
        (harperPrefixEnergyWindowFirstMomentBudget start n M
            lowerEnergy upperEnergy upperFirstMoment inverseFirstMoment) ^
            (1 - q / r) *
          (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^
            (q / r) := by
  let A : ℝ → Set (HarperPrimeCube y) := fun t ↦
    harperPrefixGoodPositiveLogWitnessEvent
      y start n t x (lowerBarrier t)
  have hcontain : ∀ t ∈ I,
      harperOmegaPrefixEnergyWindowGoodEvent
          y start n M lowerEnergy upperEnergy ⊆
        harperPrimeRestriction y ⁻¹' A t := by
    intro t ht
    have hlowerActual : ∀ k : Fin n,
        0 < lowerEnergy (k.val + 1)
          (harperScheduledVerticalPrefixAt start n t k) := by
      intro k
      apply hlowerEnergyPos (k.val + 1)
      · simp only [Finset.mem_Icc]
        omega
      · exact harperScheduledVerticalPrefixAt_mem_family
          start n M (htiltUpper t ht) k
    exact
      harperOmegaPrefixEnergyWindowGoodEvent_subset_preimage_positiveLogWitness
        y start n M t x lowerEnergy upperEnergy (lowerBarrier t)
          (htiltUpper t ht) hlowerActual
          (hlowerBridge t ht) (hupperBridge t ht)
  have hprobA : ∀ t ∈ I,
      (harperTiltedCubeLaw y t).real (A t) ≤ H := by
    intro t ht
    exact hprob t ht
  exact integral_harperEulerSetEnergy_rpow_le_of_prefixGoodEvent
    hy hI hIfinite start n M lowerEnergy upperEnergy upperFirstMoment
      inverseFirstMoment hlowerEnergyPos hupperEnergyPos hupperMoment
      hinverseMoment A H hH hcontain hprobA hq hqr hr1





noncomputable def harperExplicitPrefixPositiveLogOffset
    (start M : ℕ) (B E D : ℝ) : ℝ :=
  harperExplicitPrefixEntropyBase start M + B + E / 2 + D +
    harperScheduledLogTaylorAllowance start



noncomputable def harperExplicitPrefixPositiveLogLowerBarrier
    (y start n M : ℕ) (B D t : ℝ) (k : Fin n) : ℝ :=
  harperExplicitPrefixLowerBarrier y start n t
    (harperExplicitPrefixEntropyHeight start M B)
    (fun m ↦ (m : ℝ) * Real.log 2 + D) k



theorem sum_fin_prefix_eq_sum_Iic
    {n : ℕ} (f : ℕ → ℝ) (k : Fin n) :
    (∑ i : Fin (k.val + 1), f i.val) =
      ∑ i ∈ Finset.Iic k, f i.val := by
  have h := harperPathPartialSum_eq_sum_prefix
    (v := fun i : Fin n ↦ f i.val) k
  simpa only [harperPathPartialSum, harperPathPrefix] using h.symm






theorem
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixPositiveLog
    : ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ M start n y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ start → 0 < n →
        harperBlockEndpoint (start + n) ≤ y → 2 ≤ y →
      ∀ I : Set ℝ, MeasurableSet I → volume I ≠ ∞ →
      (∀ t ∈ I, 1 ≤ |t|) → (∀ t ∈ I, |t| ≤ M) →
      ∀ B H : ℝ, 0 ≤ H →
      (∀ t ∈ I,
        (harperTiltedCubeLaw y t).real
            (harperPrefixGoodPositiveLogWitnessEvent y start n t
              (harperExplicitPrefixPositiveLogOffset start M B E D)
              (harperExplicitPrefixPositiveLogLowerBarrier
                y start n M B D t)) ≤ H) →
      ∀ q r : ℝ, 0 < q → q < r → r ≤ 1 →
        (∫ omega, harperEulerSetEnergy y I omega ^ q ∂μ) ≤
          (harperExplicitMertensConstant * (volume.real I * H)) ^ q +
            Real.exp (-2 * B) ^ (1 - q / r) *
              (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^
                (q / r) := by
  obtain ⟨E, hE, D, hD, J, harithmetic⟩ :=
    exists_harperScheduledMovingHeightVerticalCumulativeUniformConstants
  refine ⟨E, hE, D, hD, J, ?_⟩
  intro M start n y hstart hn hyEndpoint hy I hI hIfinite
    htiltLower htiltUpper B H hH hprob q r hq hqr hr1
  let height : ℕ → ℝ := harperExplicitPrefixEntropyHeight start M B
  let lowerEnergy : (m : ℕ) → (Fin m → ℝ) → ℝ :=
    harperExplicitPrefixLowerWindow y start height
  let upperEnergy : (m : ℕ) → (Fin m → ℝ) → ℝ :=
    harperExplicitPrefixUpperWindow y start height
  let lowerBarrier : ℝ → Fin n → ℝ :=
    harperExplicitPrefixPositiveLogLowerBarrier y start n M B D
  let x : ℝ :=
    harperExplicitPrefixPositiveLogOffset start M B E D
  have hbridges : ∀ t ∈ I,
      (∀ k : Fin n,
        lowerBarrier t k +
            harperScheduledVerticalCumulativeDrift y start n t k +
            harperScheduledLogTaylorAllowance start ≤
          Real.log
            (lowerEnergy (k.val + 1)
              (harperScheduledVerticalPrefixAt start n t k)) / 2) ∧
      (∀ k : Fin n,
        Real.log
            (upperEnergy (k.val + 1)
              (harperScheduledVerticalPrefixAt start n t k)) / 2 ≤
          harperPrefixPositiveLogBarrier x k +
            harperScheduledVerticalCumulativeDrift y start n t k -
            harperScheduledLogTaylorAllowance start) := by
    intro t ht
    have harith := harithmetic M start n y hstart hyEndpoint t
      (htiltLower t ht) (htiltUpper t ht)
    have hproduct : ∀ k : Fin n,
        Real.log (harperPrefixEulerNormalizer y start (k.val + 1)) ≤
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2 + E := by
      intro k
      apply log_harperPrefixEulerNormalizer_le_of_reciprocal_error
      rw [sum_fin_prefix_eq_sum_Iic
        (fun j ↦ harperScheduledReciprocalMass y (start + j)) k]
      exact (harith k).1
    have hbridge :=
      harperExplicitPrefixWindows_positiveLogBridge_comparisons
        y start n M t B E D hproduct (fun k ↦ (harith k).2)
    simpa only [height, lowerEnergy, upperEnergy, lowerBarrier, x,
      harperExplicitPrefixPositiveLogLowerBarrier,
      harperExplicitPrefixPositiveLogOffset,
      harperPrefixPositiveLogBarrier] using hbridge
  have hrec :=
    integral_harperEulerSetEnergy_rpow_le_of_prefixGoodPositiveLogBridge
      hy hI hIfinite start n M lowerEnergy upperEnergy
      (harperPrefixEulerNormalizer y start)
      (harperPrefixInverseEulerNormalizer y start) x lowerBarrier
      (fun m hm u hu ↦ harperExplicitPrefixLowerWindow_pos
        y start height m u)
      (fun m hm u hu ↦ harperExplicitPrefixUpperWindow_pos
        y start height m u)
      (fun m hm ↦ le_rfl)
      (fun m hm u hu ↦
        (harperPrefixEulerReciprocalFirstMoment_eq_inverseNormalizer
          y start m u).le)
      htiltUpper
      (fun t ht ↦ (hbridges t ht).1)
      (fun t ht ↦ (hbridges t ht).2)
      H hH (by simpa only [x, lowerBarrier] using hprob)
      hq hqr hr1
  have hbudget :
      harperPrefixEnergyWindowFirstMomentBudget start n M
          lowerEnergy upperEnergy
          (harperPrefixEulerNormalizer y start)
          (harperPrefixInverseEulerNormalizer y start) ≤
        Real.exp (-2 * B) := by
    simpa only [height, lowerEnergy, upperEnergy] using
      harperPrefixEnergyWindowFirstMomentBudget_entropyHeight_le
        y start n M B
  have hbudget0 : 0 ≤
      harperPrefixEnergyWindowFirstMomentBudget start n M
        lowerEnergy upperEnergy
        (harperPrefixEulerNormalizer y start)
        (harperPrefixInverseEulerNormalizer y start) := by
    unfold harperPrefixEnergyWindowFirstMomentBudget
    apply Finset.sum_nonneg
    intro m hm
    apply Finset.sum_nonneg
    intro u hu
    exact add_nonneg
      (div_nonneg (harperPrefixEulerNormalizer_pos y start m).le
        (harperExplicitPrefixUpperWindow_pos y start height m u).le)
      (mul_nonneg
        (harperPrefixInverseEulerNormalizer_pos y start m u).le
        (harperExplicitPrefixLowerWindow_pos y start height m u).le)
  have hr : 0 < r := hq.trans hqr
  have halpha : 0 ≤ 1 - q / r := by
    rw [sub_nonneg, div_le_one hr]
    exact hqr.le
  have hbudgetPow := Real.rpow_le_rpow hbudget0 hbudget halpha
  have hmoment0 : 0 ≤
      ∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ := by
    exact integral_nonneg fun omega ↦ Real.rpow_nonneg
      (harperEulerSetEnergy_nonneg (by omega) hI omega) r
  have hmomentPow0 : 0 ≤
      (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^ (q / r) :=
    Real.rpow_nonneg hmoment0 _
  exact hrec.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hbudgetPow hmomentPow0))





theorem
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixCentralPositiveLog
    : ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ d start n y : ℕ,
        J + d ≤ start → 0 < n →
        harperBlockEndpoint (start + n) ≤ y → 2 ≤ y →
      ∀ I : Set ℝ, MeasurableSet I → volume I ≠ ∞ →
      (∀ t ∈ I, (1 / 2 : ℝ) ^ (d + 1) < |t|) →
      (∀ t ∈ I, |t| ≤ (1 / 2 : ℝ) ^ d) →
      ∀ B H : ℝ, 0 ≤ H →
      (∀ t ∈ I,
        (harperTiltedCubeLaw y t).real
            (harperPrefixGoodPositiveLogWitnessEvent y start n t
              (harperExplicitPrefixPositiveLogOffset start 1 B E D)
              (harperExplicitPrefixPositiveLogLowerBarrier
                y start n 1 B D t)) ≤ H) →
      ∀ q r : ℝ, 0 < q → q < r → r ≤ 1 →
        (∫ omega, harperEulerSetEnergy y I omega ^ q ∂μ) ≤
          (harperExplicitMertensConstant * (volume.real I * H)) ^ q +
            Real.exp (-2 * B) ^ (1 - q / r) *
              (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^
                (q / r) := by
  obtain ⟨E, hE, D, hD, J, _hnoncentral, harithmetic⟩ :=
    exists_harperScheduledMovingAndCentralVerticalCumulativeUniformConstants
  refine ⟨E, hE, D, hD, J, ?_⟩
  intro d start n y hstart hn hyEndpoint hy I hI hIfinite
    htiltLower htiltUpper B H hH hprob q r hq hqr hr1
  let height : ℕ → ℝ := harperExplicitPrefixEntropyHeight start 1 B
  let lowerEnergy : (m : ℕ) → (Fin m → ℝ) → ℝ :=
    harperExplicitPrefixLowerWindow y start height
  let upperEnergy : (m : ℕ) → (Fin m → ℝ) → ℝ :=
    harperExplicitPrefixUpperWindow y start height
  let lowerBarrier : ℝ → Fin n → ℝ :=
    harperExplicitPrefixPositiveLogLowerBarrier y start n 1 B D
  let x : ℝ :=
    harperExplicitPrefixPositiveLogOffset start 1 B E D
  have htiltUpperOne : ∀ t ∈ I, |t| ≤ (1 : ℝ) := by
    intro t ht
    exact (htiltUpper t ht).trans
      (show (1 / 2 : ℝ) ^ d ≤ 1 from
        pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hbridges : ∀ t ∈ I,
      (∀ k : Fin n,
        lowerBarrier t k +
            harperScheduledVerticalCumulativeDrift y start n t k +
            harperScheduledLogTaylorAllowance start ≤
          Real.log
            (lowerEnergy (k.val + 1)
              (harperScheduledVerticalPrefixAt start n t k)) / 2) ∧
      (∀ k : Fin n,
        Real.log
            (upperEnergy (k.val + 1)
              (harperScheduledVerticalPrefixAt start n t k)) / 2 ≤
          harperPrefixPositiveLogBarrier x k +
            harperScheduledVerticalCumulativeDrift y start n t k -
            harperScheduledLogTaylorAllowance start) := by
    intro t ht
    have harith := harithmetic d start n y hstart hyEndpoint t
      (htiltLower t ht) (htiltUpper t ht)
    have hproduct : ∀ k : Fin n,
        Real.log (harperPrefixEulerNormalizer y start (k.val + 1)) ≤
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2 + E := by
      intro k
      apply log_harperPrefixEulerNormalizer_le_of_reciprocal_error
      rw [sum_fin_prefix_eq_sum_Iic
        (fun j ↦ harperScheduledReciprocalMass y (start + j)) k]
      exact (harith k).1
    have hbridge :=
      harperExplicitPrefixWindows_positiveLogBridge_comparisons
        y start n 1 t B E D hproduct (fun k ↦ (harith k).2)
    simpa only [height, lowerEnergy, upperEnergy, lowerBarrier, x,
      harperExplicitPrefixPositiveLogLowerBarrier,
      harperExplicitPrefixPositiveLogOffset,
      harperPrefixPositiveLogBarrier] using hbridge
  have hrec :=
    integral_harperEulerSetEnergy_rpow_le_of_prefixGoodPositiveLogBridge
      hy hI hIfinite start n 1 lowerEnergy upperEnergy
      (harperPrefixEulerNormalizer y start)
      (harperPrefixInverseEulerNormalizer y start) x lowerBarrier
      (fun m hm u hu ↦ harperExplicitPrefixLowerWindow_pos
        y start height m u)
      (fun m hm u hu ↦ harperExplicitPrefixUpperWindow_pos
        y start height m u)
      (fun m hm ↦ le_rfl)
      (fun m hm u hu ↦
        (harperPrefixEulerReciprocalFirstMoment_eq_inverseNormalizer
          y start m u).le)
      (fun t ht ↦ by
        simpa only [Nat.cast_one] using htiltUpperOne t ht)
      (fun t ht ↦ (hbridges t ht).1)
      (fun t ht ↦ (hbridges t ht).2)
      H hH (by simpa only [x, lowerBarrier] using hprob)
      hq hqr hr1
  have hbudget :
      harperPrefixEnergyWindowFirstMomentBudget start n 1
          lowerEnergy upperEnergy
          (harperPrefixEulerNormalizer y start)
          (harperPrefixInverseEulerNormalizer y start) ≤
        Real.exp (-2 * B) := by
    simpa only [height, lowerEnergy, upperEnergy] using
      harperPrefixEnergyWindowFirstMomentBudget_entropyHeight_le
        y start n 1 B
  have hbudget0 : 0 ≤
      harperPrefixEnergyWindowFirstMomentBudget start n 1
        lowerEnergy upperEnergy
        (harperPrefixEulerNormalizer y start)
        (harperPrefixInverseEulerNormalizer y start) := by
    unfold harperPrefixEnergyWindowFirstMomentBudget
    apply Finset.sum_nonneg
    intro m hm
    apply Finset.sum_nonneg
    intro u hu
    exact add_nonneg
      (div_nonneg (harperPrefixEulerNormalizer_pos y start m).le
        (harperExplicitPrefixUpperWindow_pos y start height m u).le)
      (mul_nonneg
        (harperPrefixInverseEulerNormalizer_pos y start m u).le
        (harperExplicitPrefixLowerWindow_pos y start height m u).le)
  have hr : 0 < r := hq.trans hqr
  have halpha : 0 ≤ 1 - q / r := by
    rw [sub_nonneg, div_le_one hr]
    exact hqr.le
  have hbudgetPow := Real.rpow_le_rpow hbudget0 hbudget halpha
  have hmoment0 : 0 ≤
      ∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ := by
    exact integral_nonneg fun omega ↦ Real.rpow_nonneg
      (harperEulerSetEnergy_nonneg (by omega) hI omega) r
  have hmomentPow0 : 0 ≤
      (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^ (q / r) :=
    Real.rpow_nonneg hmoment0 _
  exact hrec.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hbudgetPow hmomentPow0))

end Erdos.Problem520

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceDeletionScheduleGeometry.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section


theorem candidate_log_log_blockEndpoint (j : ℕ) :
    Real.log (Real.log (Problem520.harperBlockEndpoint j : ℝ)) =
      (j : ℝ) * Real.log 2 +
        Real.log (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)) := by
  have hb : 0 < Real.log (Problem520.harperBlockEndpoint 0 : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Problem520.one_le_log_harperBlockEndpoint 0)
  have he := candidate_schedule_log_block_add j 0
  simp only [Nat.add_zero] at he
  rw [he, Real.log_mul (pow_ne_zero _ (by norm_num)) hb.ne', Real.log_pow]



theorem candidate_eventually_covarianceSchedule_length_log_bounds (J : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      Real.log T / 2 ≤ (candidateCovarianceScheduleLength J T : ℝ) * Real.log 2 ∧
      (candidateCovarianceScheduleLength J T : ℝ) * Real.log 2 ≤ Real.log T := by
  let D := (J : ℝ) * Real.log 2 + Real.log 2
  have hs : Tendsto (fun q : ℝ => D / q + 2 * (Real.log q / q)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun q : ℝ => D / q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2
    simpa only [zero_add, mul_zero, id_eq] using h₁.add h₂
  have hq2 : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    hq2.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    candidate_eventually_covarianceSchedule_room J 0,
    Real.tendsto_log_atTop.eventually ((tendsto_order.mp hs).2 (1 / 2) (by norm_num))]
    with T hT hq hqbase hroom hsmall
  let q := Real.log T
  let start := candidateCovarianceScheduleStart J T
  let N := candidateCovarianceScheduleLength J T
  have hST : start ≤ candidateEulerTopIndex T := by simpa [start] using hroom
  have hsum : start + N = candidateEulerTopIndex T := by
    dsimp only [N, start, candidateCovarianceScheduleLength]
    omega
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hlo := (candidateEulerTopCutoff_log_bounds hT).1
  have hhi := (candidateEulerTopCutoff_log_bounds hT).2
  have hA := (candidate_covarianceSchedule_start_log_bounds J hqbase).2
  have hT0 : 0 < T :=
    (lt_of_lt_of_le (by norm_num) (Problem520.one_le_log_harperBlockEndpoint 0)).trans_le hT
  have hLo : q - Real.log 2 <
      Real.log (Real.log (candidateEulerTopCutoff T : ℝ)) := by
    have hh := Real.log_lt_log (by positivity : 0 < T / 2) hlo
    simpa only [Real.log_div hT0.ne' (by norm_num : (2 : ℝ) ≠ 0), q] using hh
  have hHi : Real.log (Real.log (candidateEulerTopCutoff T : ℝ)) ≤ q :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num)
      (Problem520.one_le_log_harperBlockEndpoint _)) hhi
  have hAi : Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) ≤
      (J : ℝ) * Real.log 2 + 2 * Real.log q := by
    have hh := Real.log_le_log (lt_of_lt_of_le (by norm_num)
      (Problem520.one_le_log_harperBlockEndpoint start)) hA
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0.ne'),
      Real.log_pow, Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hAn : 0 ≤ Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) :=
    Real.log_nonneg (Problem520.one_le_log_harperBlockEndpoint start)
  have he : Real.log (Real.log (candidateEulerTopCutoff T : ℝ)) =
      (N : ℝ) * Real.log 2 +
        Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) := by
    unfold candidateEulerTopCutoff
    rw [← hsum, candidate_log_log_blockEndpoint (start + N),
      candidate_log_log_blockEndpoint start, Nat.cast_add]
    ring
  have hs' : D + 2 * Real.log q < q / 2 := by
    change D / q + 2 * (Real.log q / q) < 1 / 2 at hsmall
    have hh := (div_lt_iff₀ hq0).mp (show (D + 2 * Real.log q) / q < 1 / 2 by
      convert hsmall using 1 <;> ring)
    linarith
  rw [he] at hLo hHi
  dsimp only [D] at hs'
  exact ⟨by change q / 2 ≤ (N : ℝ) * Real.log 2; linarith,
    by change (N : ℝ) * Real.log 2 ≤ q; linarith⟩



theorem candidate_covarianceSchedule_dyadic_le (J : ℕ) {T : ℝ}
    (hq : 0 < Real.log T)
    (hbase : Real.log (Problem520.harperBlockEndpoint 0 : ℝ) ≤ Real.log T ^ 2) :
    (1 / 2 : ℝ) ^ candidateCovarianceScheduleStart J T ≤
      (2 * Real.log (Problem520.harperBlockEndpoint 0 : ℝ)) / Real.log T ^ 2 := by
  have hd := (candidateEulerTopCutoff_log_bounds hbase).1
  have he := candidate_schedule_log_block_add (candidateCovarianceScheduleDepth T) 0
  simp only [Nat.add_zero] at he
  change Real.log T ^ 2 / 2 <
    Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleDepth T) : ℝ) at hd
  rw [he] at hd
  have hi : (1 / 2 : ℝ) ^ candidateCovarianceScheduleDepth T =
      1 / (2 : ℝ) ^ candidateCovarianceScheduleDepth T := by rw [div_pow, one_pow]
  have hmono : (1 / 2 : ℝ) ^ candidateCovarianceScheduleStart J T ≤
      (1 / 2 : ℝ) ^ candidateCovarianceScheduleDepth T :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
      unfold candidateCovarianceScheduleStart; omega)
  apply hmono.trans
  rw [hi]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hq)).mpr
  nlinarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperTiltedPositiveLogBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520















noncomputable def harperTiltedPositiveLogProbabilityBound
    (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp 4 *
    (44000000 * (x + 3) / Real.sqrt (n : ℝ))

theorem harperTiltedPositiveLogProbabilityBound_nonneg
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ harperTiltedPositiveLogProbabilityBound n x := by
  unfold harperTiltedPositiveLogProbabilityBound
  positivity



theorem harperExpandedPrefixPositiveLogBarrier_subset
    {n : ℕ} (start : ℕ) (x : ℝ) (lower : Fin n → ℝ) :
    harperExpandedPartialSumBarrierSet lower
        (harperPrefixPositiveLogBarrier x)
        (harperScheduledRelativeCellWidth start n) ⊆
      gaussianWalkTimeBarrierSet n 0
        (fun k ↦ x + 2 + 8 *
          Real.log ((k.val + 2 : ℕ) : ℝ)) := by
  have hh := harperExpandedLogBarrierSet_subset_gaussianWalkTimeBarrierSet
    lower (harperScheduledRelativeCellWidth start n) x 8 2
    (harperCumulativeScheduledRelativeCellWidth_le_two start n)
  simp only [add_assoc] at hh ⊢
  exact hh



theorem measureReal_pi_prefixPositiveLogBarrier_le_of_gaussianMixtureCell
    {n : ℕ} (start : ℕ) (hn : 0 < n)
    (rho : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (rho i)]
    (variance : Fin n → ℝ≥0)
    (hvariance : ∀ i,
      (1 / 4 : ℝ≥0) ≤ variance i ∧ variance i ≤ (1 / 2 : ℝ≥0))
    (hcoord : ∀ z : Fin n → ℤ, ∀ i : Fin n,
      (rho i).real
          (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
            ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
              harperScheduledRelativeCellWidth start n i)) ≤
        (1 + harperScheduledRelativeIntervalWidth
              (start + (i : ℕ))) *
            (gaussianReal 0 (variance i)).real
              (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
                ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
                  harperScheduledRelativeCellWidth start n i)) +
          harperScheduledRelativeIntervalWidth (start + (i : ℕ)) *
            (gaussianReal 0 1).real
              (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
                ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
                  harperScheduledRelativeCellWidth start n i)))
    (x : ℝ) (hx : 0 ≤ x) (lower : Fin n → ℝ) :
    (Measure.pi rho).real
        (harperPartialSumBarrierSet lower
          (harperPrefixPositiveLogBarrier x)) ≤
      harperTiltedPositiveLogProbabilityBound n x := by
  let widthNN : Fin n → ℝ≥0 := fun i ↦
    ⟨harperScheduledRelativeIntervalWidth (start + (i : ℕ)),
      (harperScheduledRelativeIntervalWidth_pos _).le⟩
  let delta : Fin n → ℝ := harperScheduledRelativeCellWidth start n
  let expanded : Set (Fin n → ℝ) :=
    harperExpandedPartialSumBarrierSet lower
      (harperPrefixPositiveLogBarrier x) delta
  have hcoord' (z : Fin n → ℤ) (i : Fin n) :
      (rho i).real
          (Ioc ((z i : ℝ) * delta i)
            ((z i : ℝ) * delta i + delta i)) ≤
        (1 + (widthNN i : ℝ)) *
            (gaussianReal 0 (variance i)).real
              (Ioc ((z i : ℝ) * delta i)
                ((z i : ℝ) * delta i + delta i)) +
          (widthNN i : ℝ) *
            (gaussianReal 0 1).real
              (Ioc ((z i : ℝ) * delta i)
                ((z i : ℝ) * delta i + delta i)) := by
    exact hcoord z i
  have hslice :
      (Measure.pi rho).real
          (harperPartialSumBarrierSet lower
            (harperPrefixPositiveLogBarrier x)) ≤
        (harperGaussianEnvelopeMixture variance widthNN).real expanded := by
    simpa only [expanded, delta] using
      measureReal_pi_barrier_le_expandedBarrier_gaussianEnvelope
        rho variance widthNN
        (delta := delta) (lower := lower)
        (upper := harperPrefixPositiveLogBarrier x)
        (fun i ↦ by
          simpa only [delta] using
            harperScheduledRelativeCellWidth_pos start n i)
        hcoord'
  let B : ℝ := 44000000 * (x + 3) / Real.sqrt (n : ℝ)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hcomponent (s : Finset (Fin n)) :
      (harperGaussianEnvelopeComponent variance s).real expanded ≤ B := by
    let selected : Fin n → ℝ≥0 :=
      harperGaussianEnvelopeVariance variance s
    have hselected (i : Fin n) :
        (1 / 4 : ℝ≥0) ≤ selected i ∧ selected i ≤ (1 : ℝ≥0) := by
      exact harperGaussianEnvelopeVariance_mem variance s
        (fun j ↦ (hvariance j).1)
        (fun j ↦ (hvariance j).2.trans (by norm_num)) i
    have hsubset : expanded ⊆
        gaussianWalkTimeBarrierSet n 0
          (fun k ↦ x + 2 + 8 *
            Real.log ((k.val + 2 : ℕ) : ℝ)) := by
      simpa only [expanded, delta] using
        harperExpandedPrefixPositiveLogBarrier_subset start x lower
    have hgaussian :=
      gaussianVarianceWalk_quarter_one_positiveLogBarrier_probability_le_fin
        n hn selected (x := x + 2) (by linarith)
        (fun i ↦ (hselected i).1) (fun i ↦ (hselected i).2)
    calc
      (harperGaussianEnvelopeComponent variance s).real expanded ≤
          (harperGaussianEnvelopeComponent variance s).real
            (gaussianWalkTimeBarrierSet n 0
              (fun k ↦ x + 2 + 8 *
                Real.log ((k.val + 2 : ℕ) : ℝ))) :=
        measureReal_mono hsubset
      _ ≤ B := by
        change (Measure.pi (fun i : Fin n ↦ gaussianReal 0
          (selected i))).real
            (gaussianWalkTimeBarrierSet n 0
              (fun k ↦ x + 2 + 8 *
                Real.log ((k.val + 2 : ℕ) : ℝ))) ≤ B
        dsimp only [B]
        convert hgaussian using 1 <;> ring
  have hmixture :
      (harperGaussianEnvelopeMixture variance widthNN).real expanded ≤
        Real.exp 4 * B := by
    simpa only [widthNN] using
      measureReal_harperScheduledGaussianEnvelopeMixture_le_exp_four_mul
        start variance expanded B hB hcomponent
  simpa only [B, harperTiltedPositiveLogProbabilityBound] using
    hslice.trans hmixture





theorem
    exists_harperScheduledMovingHeightPositiveLogBarrier_probability_le :
    ∃ J : ℕ, ∀ M start : ℕ,
      J + Nat.clog 2 (M + 1) ≤ start →
        ∀ n : ℕ, 0 < n → ∀ y : ℕ,
          harperBlockEndpoint (start + n) ≤ y →
            ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ u : Fin n → ℝ,
              (∀ i : Fin n,
                |u i - t| *
                    Real.log (harperBlockEndpoint
                      (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
                ∀ x : ℝ, 0 ≤ x → ∀ lower : Fin n → ℝ,
                  (Measure.pi (fun i : Fin n ↦
                    harperCenteredLinearBlockLaw y
                      (harperScheduledPrimeBlock y
                        (start + (i : ℕ))) t (u i))).real
                      (harperPartialSumBarrierSet lower
                        (harperPrefixPositiveLogBarrier x)) ≤
                    harperTiltedPositiveLogProbabilityBound n x := by
  obtain ⟨Jcell, hJcell⟩ :=
    exists_harperScheduledMovingHeightGlobalCellProbability_le_gaussianMixture
  obtain ⟨Jvar, hJvar⟩ :=
    exists_harperScheduledMovingHeightVarianceVector_quarter_half
  refine ⟨max Jcell Jvar, ?_⟩
  intro M start hstart n hn y hy t htLower htUpper u hscale x hx lower
  have hstartCell : Jcell + Nat.clog 2 (M + 1) ≤ start := by
    omega
  have hstartVar : Jvar + Nat.clog 2 (M + 1) ≤ start := by
    omega
  let rho : Fin n → Measure ℝ := fun i ↦
    harperCenteredLinearBlockLaw y
      (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)
  let variance : Fin n → ℝ≥0 :=
    harperScheduledOffDiagonalGaussianVariance y start n t u
  have hendpoint (i : Fin n) :
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    exact (monotone_harperBlockEndpoint (by omega)).trans hy
  have hcoord (z : Fin n → ℤ) (i : Fin n) :
      (rho i).real
          (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
            ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
              harperScheduledRelativeCellWidth start n i)) ≤
        (1 + harperScheduledRelativeIntervalWidth
              (start + (i : ℕ))) *
            (gaussianReal 0 (variance i)).real
              (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
                ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
                  harperScheduledRelativeCellWidth start n i)) +
          harperScheduledRelativeIntervalWidth (start + (i : ℕ)) *
            (gaussianReal 0 1).real
              (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
                ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
                  harperScheduledRelativeCellWidth start n i)) := by
    have h := hJcell M (start + (i : ℕ)) y (by omega)
      (hendpoint i) t htLower htUpper (u i) (hscale i)
      ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
    simpa only [rho, variance, harperScheduledRelativeCellWidth,
      harperScheduledOffDiagonalGaussianVariance,
      harperGaussianBlockLaw] using h
  have hvariance (i : Fin n) :
      (1 / 4 : ℝ≥0) ≤ variance i ∧
        variance i ≤ (1 / 2 : ℝ≥0) := by
    have hv := hJvar M start n y hstartVar hy t htLower htUpper u hscale i
    constructor
    · change (1 / 4 : ℝ≥0) ≤
        harperLinearBlockVarianceNNReal y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)
      exact_mod_cast hv.1.le
    · change harperLinearBlockVarianceNNReal y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) ≤
        (1 / 2 : ℝ≥0)
      exact_mod_cast hv.2.le
  simpa only [rho] using
    measureReal_pi_prefixPositiveLogBarrier_le_of_gaussianMixtureCell
      start hn rho variance hvariance hcoord x hx lower




theorem
    exists_harperScheduledCentralBandPositiveLogBarrier_probability_le :
    ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start →
      ∀ n : ℕ, 0 < n → ∀ y : ℕ,
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| →
            |t| ≤ (1 / 2 : ℝ) ^ d →
              ∀ u : Fin n → ℝ,
                (∀ i : Fin n,
                  |u i - t| *
                    Real.log (harperBlockEndpoint
                      (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
                  ∀ x : ℝ, 0 ≤ x → ∀ lower : Fin n → ℝ,
                    (Measure.pi (fun i : Fin n ↦
                      harperCenteredLinearBlockLaw y
                        (harperScheduledPrimeBlock y
                          (start + (i : ℕ))) t (u i))).real
                        (harperPartialSumBarrierSet lower
                          (harperPrefixPositiveLogBarrier x)) ≤
                      harperTiltedPositiveLogProbabilityBound n x := by
  obtain ⟨Jcell, hJcell⟩ :=
    exists_harperScheduledCentralBandGlobalCellProbability_le_gaussianMixture
  obtain ⟨Jvar, hJvar⟩ :=
    exists_harperScheduledCentralBandVarianceVector_quarter_half
  refine ⟨max Jcell Jvar, ?_⟩
  intro d start hstart n hn y hy t htLower htUpper u hscale x hx lower
  have hstartCell : Jcell + d ≤ start := by omega
  have hstartVar : Jvar + d ≤ start := by omega
  let rho : Fin n → Measure ℝ := fun i ↦
    harperCenteredLinearBlockLaw y
      (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)
  let variance : Fin n → ℝ≥0 :=
    harperScheduledOffDiagonalGaussianVariance y start n t u
  have hendpoint (i : Fin n) :
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    exact (monotone_harperBlockEndpoint (by omega)).trans hy
  have hcoord (z : Fin n → ℤ) (i : Fin n) :
      (rho i).real
          (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
            ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
              harperScheduledRelativeCellWidth start n i)) ≤
        (1 + harperScheduledRelativeIntervalWidth
              (start + (i : ℕ))) *
            (gaussianReal 0 (variance i)).real
              (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
                ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
                  harperScheduledRelativeCellWidth start n i)) +
          harperScheduledRelativeIntervalWidth (start + (i : ℕ)) *
            (gaussianReal 0 1).real
              (Ioc ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
                ((z i : ℝ) * harperScheduledRelativeCellWidth start n i +
                  harperScheduledRelativeCellWidth start n i)) := by
    have h := hJcell d (start + (i : ℕ)) y (by omega)
      (hendpoint i) t htLower htUpper (u i) (hscale i)
      ((z i : ℝ) * harperScheduledRelativeCellWidth start n i)
    simpa only [rho, variance, harperScheduledRelativeCellWidth,
      harperScheduledOffDiagonalGaussianVariance,
      harperGaussianBlockLaw] using h
  have hvariance (i : Fin n) :
      (1 / 4 : ℝ≥0) ≤ variance i ∧
        variance i ≤ (1 / 2 : ℝ≥0) := by
    have hv := hJvar d start hstartVar n y hy t htLower htUpper u hscale i
    constructor
    · change (1 / 4 : ℝ≥0) ≤
        harperLinearBlockVarianceNNReal y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)
      exact_mod_cast hv.1.le
    · change harperLinearBlockVarianceNNReal y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) ≤
        (1 / 2 : ℝ≥0)
      exact_mod_cast hv.2.le
  simpa only [rho] using
    measureReal_pi_prefixPositiveLogBarrier_le_of_gaussianMixtureCell
      start hn rho variance hvariance hcoord x hx lower




theorem exists_harperMovingHeightPrefixGoodPositiveLogWitness_probability_le :
    ∃ J : ℕ, ∀ M start : ℕ,
      J + Nat.clog 2 (M + 1) ≤ start →
        ∀ n : ℕ, 0 < n → ∀ y : ℕ,
          harperBlockEndpoint (start + n) ≤ y →
            ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ x : ℝ, 0 ≤ x →
              ∀ lower : Fin n → ℝ,
                (harperTiltedCubeLaw y t).real
                    (harperPrefixGoodPositiveLogWitnessEvent
                      y start n t x lower) ≤
                  harperTiltedPositiveLogProbabilityBound n x := by
  obtain ⟨J, hJ⟩ :=
    exists_harperScheduledMovingHeightPositiveLogBarrier_probability_le
  refine ⟨J, ?_⟩
  intro M start hstart n hn y hy t htLower htUpper x hx lower
  let u : Fin n → ℝ := harperScheduledVerticalCheckpoint start n t
  have hscale : ∀ i : Fin n,
      |u i - t| *
          Real.log (harperBlockEndpoint
            (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ) := by
    exact harperScheduledVerticalCheckpoint_offDiagonalCondition start n t
  have hproduct := hJ M start hstart n hn y hy t htLower htUpper
    u hscale x hx lower
  unfold harperPrefixGoodPositiveLogWitnessEvent
  rw [harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
    y start n t u
    (harperPartialSumBarrierSet lower
      (harperPrefixPositiveLogBarrier x))
    (measurableSet_harperPartialSumBarrierSet lower
      (harperPrefixPositiveLogBarrier x))]
  simpa only [u] using hproduct


theorem exists_harperCentralBandPrefixGoodPositiveLogWitness_probability_le :
    ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start →
      ∀ n : ℕ, 0 < n → ∀ y : ℕ,
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| →
            |t| ≤ (1 / 2 : ℝ) ^ d →
              ∀ x : ℝ, 0 ≤ x → ∀ lower : Fin n → ℝ,
                (harperTiltedCubeLaw y t).real
                    (harperPrefixGoodPositiveLogWitnessEvent
                      y start n t x lower) ≤
                  harperTiltedPositiveLogProbabilityBound n x := by
  obtain ⟨J, hJ⟩ :=
    exists_harperScheduledCentralBandPositiveLogBarrier_probability_le
  refine ⟨J, ?_⟩
  intro d start hstart n hn y hy t htLower htUpper x hx lower
  let u : Fin n → ℝ := harperScheduledVerticalCheckpoint start n t
  have hscale : ∀ i : Fin n,
      |u i - t| *
          Real.log (harperBlockEndpoint
            (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ) := by
    exact harperScheduledVerticalCheckpoint_offDiagonalCondition start n t
  have hproduct := hJ d start hstart n hn y hy t htLower htUpper
    u hscale x hx lower
  unfold harperPrefixGoodPositiveLogWitnessEvent
  rw [harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
    y start n t u
    (harperPartialSumBarrierSet lower
      (harperPrefixPositiveLogBarrier x))
    (measurableSet_harperPartialSumBarrierSet lower
      (harperPrefixPositiveLogBarrier x))]
  simpa only [u] using hproduct

theorem harperExplicitPrefixPositiveLogOffset_nonneg
    (start M : ℕ) {B E D : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    0 ≤ harperExplicitPrefixPositiveLogOffset start M B E D := by
  unfold harperExplicitPrefixPositiveLogOffset
    harperExplicitPrefixEntropyBase
    harperExplicitPrefixEntropyCoefficient
    harperScheduledLogTaylorAllowance
  have hcoef : (1 : ℝ) ≤ ((4096 * M + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 4096 * M + 1 by omega)
  positivity




theorem
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixPositiveLog_unconditional
    : ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ M start n y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ start → 0 < n →
        harperBlockEndpoint (start + n) ≤ y → 2 ≤ y →
      ∀ I : Set ℝ, MeasurableSet I → volume I ≠ ∞ →
      (∀ t ∈ I, 1 ≤ |t|) → (∀ t ∈ I, |t| ≤ M) →
      ∀ B : ℝ, 0 ≤ B → ∀ q r : ℝ, 0 < q → q < r → r ≤ 1 →
        (∫ omega, harperEulerSetEnergy y I omega ^ q ∂μ) ≤
          (harperExplicitMertensConstant *
            (volume.real I *
              harperTiltedPositiveLogProbabilityBound n
                (harperExplicitPrefixPositiveLogOffset start M B E D))) ^ q +
            Real.exp (-2 * B) ^ (1 - q / r) *
              (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^
                (q / r) := by
  obtain ⟨E, hE, D, hD, Jrec, hrec⟩ :=
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixPositiveLog
  obtain ⟨Jprob, hprob⟩ :=
    exists_harperMovingHeightPrefixGoodPositiveLogWitness_probability_le
  refine ⟨E, hE, D, hD, max Jrec Jprob, ?_⟩
  intro M
  intro start n y hstart hn hyEndpoint hy I hI hIfinite
    htLower htUpper B hB q r hq hqr hr1
  have hstartRec : Jrec + Nat.clog 2 (M + 1) ≤ start :=
    by omega
  have hstartProb : Jprob + Nat.clog 2 (M + 1) ≤ start :=
    by omega
  let x : ℝ := harperExplicitPrefixPositiveLogOffset start M B E D
  let H : ℝ := harperTiltedPositiveLogProbabilityBound n x
  have hx : 0 ≤ x := by
    exact harperExplicitPrefixPositiveLogOffset_nonneg
      start M hB hE hD
  have hH : 0 ≤ H := by
    exact harperTiltedPositiveLogProbabilityBound_nonneg n hx
  have hprobability : ∀ t ∈ I,
      (harperTiltedCubeLaw y t).real
          (harperPrefixGoodPositiveLogWitnessEvent y start n t x
            (harperExplicitPrefixPositiveLogLowerBarrier
              y start n M B D t)) ≤ H := by
    intro t ht
    exact hprob M start hstartProb n hn y hyEndpoint t
      (htLower t ht) (htUpper t ht) x hx
      (harperExplicitPrefixPositiveLogLowerBarrier
        y start n M B D t)
  have hmain := hrec M start n y hstartRec hn hyEndpoint hy
    I hI hIfinite htLower htUpper B H hH
    (by simpa only [x] using hprobability) q r hq hqr hr1
  simpa only [x, H] using hmain



theorem
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixCentralPositiveLog_unconditional
    : ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ d start n y : ℕ,
        J + d ≤ start → 0 < n →
        harperBlockEndpoint (start + n) ≤ y → 2 ≤ y →
      ∀ I : Set ℝ, MeasurableSet I → volume I ≠ ∞ →
      (∀ t ∈ I, (1 / 2 : ℝ) ^ (d + 1) < |t|) →
      (∀ t ∈ I, |t| ≤ (1 / 2 : ℝ) ^ d) →
      ∀ B : ℝ, 0 ≤ B → ∀ q r : ℝ, 0 < q → q < r → r ≤ 1 →
        (∫ omega, harperEulerSetEnergy y I omega ^ q ∂μ) ≤
          (harperExplicitMertensConstant *
            (volume.real I *
              harperTiltedPositiveLogProbabilityBound n
                (harperExplicitPrefixPositiveLogOffset start 1 B E D))) ^ q +
            Real.exp (-2 * B) ^ (1 - q / r) *
              (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^
                (q / r) := by
  obtain ⟨E, hE, D, hD, Jrec, hrec⟩ :=
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixCentralPositiveLog
  obtain ⟨Jprob, hprob⟩ :=
    exists_harperCentralBandPrefixGoodPositiveLogWitness_probability_le
  refine ⟨E, hE, D, hD, max Jrec Jprob, ?_⟩
  intro d start n y hstart hn hyEndpoint hy I hI hIfinite
    htLower htUpper B hB q r hq hqr hr1
  have hstartRec : Jrec + d ≤ start := by omega
  have hstartProb : Jprob + d ≤ start := by omega
  let x : ℝ := harperExplicitPrefixPositiveLogOffset start 1 B E D
  let H : ℝ := harperTiltedPositiveLogProbabilityBound n x
  have hx : 0 ≤ x := by
    exact harperExplicitPrefixPositiveLogOffset_nonneg
      start 1 hB hE hD
  have hH : 0 ≤ H := by
    exact harperTiltedPositiveLogProbabilityBound_nonneg n hx
  have hprobability : ∀ t ∈ I,
      (harperTiltedCubeLaw y t).real
          (harperPrefixGoodPositiveLogWitnessEvent y start n t x
            (harperExplicitPrefixPositiveLogLowerBarrier
              y start n 1 B D t)) ≤ H := by
    intro t ht
    exact hprob d start hstartProb n hn y hyEndpoint t
      (htLower t ht) (htUpper t ht) x hx
      (harperExplicitPrefixPositiveLogLowerBarrier
        y start n 1 B D t)
  have hmain := hrec d start n y hstartRec hn hyEndpoint hy
    I hI hIfinite htLower htUpper B H hH
    (by simpa only [x] using hprobability) q r hq hqr hr1
  simpa only [x, H] using hmain

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPositiveLogDyadicRecursion.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos.Problem520

















noncomputable def harperPositiveLogDyadicGoodConstant
    (V K X C : ℝ) : ℝ :=
  max 1 (harperExplicitMertensConstant * V * K * (X + C))




noncomputable def harperPositiveLogDyadicSmallGoodConstant
    (V K X C : ℝ) : ℝ :=
  let Q := harperExplicitMertensConstant * V * K * (X + C)
  Q ^ harperTwoThird + Q

theorem harperDyadicMomentGap_le_one (m : ℕ) :
    harperDyadicMomentGap m ≤ 1 := by
  unfold harperDyadicMomentGap
  linarith [harperDyadicMomentExponent_pos m]




theorem harper_positiveLogBallotNumerator_div_le
    {N K X C : ℝ} (hN : 0 < N) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (m : ℕ) :
    K * (X + C / harperDyadicMomentGap m) / N ≤
      K * (X + C) /
        (harperDyadicMomentGap m * N) := by
  let g := harperDyadicMomentGap m
  have hg : 0 < g := harperDyadicMomentGap_pos m
  have hg1 : g ≤ 1 := harperDyadicMomentGap_le_one m
  have hinside : X + C / g ≤ (X + C) / g := by
    apply (le_div_iff₀ hg).2
    calc
      (X + C / g) * g = X * g + C := by field_simp
      _ ≤ X + C := by
        exact add_le_add
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hg1 hX) le_rfl
  have hmul := mul_le_mul_of_nonneg_left hinside hK
  apply (div_le_div_iff₀ hN (mul_pos hg hN)).2
  calc
    K * (X + C / g) * (g * N) =
        (K * (X + C / g)) * g * N := by ring
    _ ≤ (K * ((X + C) / g)) * g * N := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul hg.le) hN.le
    _ = K * (X + C) * N := by field_simp
  


theorem harper_positiveLogGoodTerm_le_dyadicMomentWeight
    {V N K X C H q : ℝ} (m : ℕ)
    (hV : 0 ≤ V) (hN : 0 < N) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hH0 : 0 ≤ H)
    (hH : H ≤ K * (X + C / harperDyadicMomentGap m) / N)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (harperExplicitMertensConstant * (V * H)) ^ q ≤
      harperPositiveLogDyadicGoodConstant V K X C *
        ((((harperDyadicMomentGap m) * N)⁻¹) ^ q) := by
  let Q : ℝ := harperExplicitMertensConstant * V * K * (X + C)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg harperExplicitMertensConstant_pos.le hV) hK)
      (add_nonneg hX hC)
  have hH' := hH.trans
    (harper_positiveLogBallotNumerator_div_le hN hK hX m)
  have hbase :
      harperExplicitMertensConstant * (V * H) ≤
        Q * ((harperDyadicMomentGap m * N)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left hH'
      (mul_nonneg harperExplicitMertensConstant_pos.le hV)
    calc
      harperExplicitMertensConstant * (V * H) =
          harperExplicitMertensConstant * V * H := by ring
      _ ≤ harperExplicitMertensConstant * V *
          (K * (X + C) / (harperDyadicMomentGap m * N)) := hmul
      _ = Q * ((harperDyadicMomentGap m * N)⁻¹) := by
        dsimp [Q]
        rw [div_eq_mul_inv]
        ring
  have hbase0 : 0 ≤ harperExplicitMertensConstant * (V * H) := by
    exact mul_nonneg harperExplicitMertensConstant_pos.le
      (mul_nonneg hV hH0)
  have hscale0 : 0 ≤
      (harperDyadicMomentGap m * N)⁻¹ := by
    exact inv_nonneg.mpr (mul_nonneg
      (harperDyadicMomentGap_pos m).le hN.le)
  calc
    (harperExplicitMertensConstant * (V * H)) ^ q ≤
        (Q * (harperDyadicMomentGap m * N)⁻¹) ^ q :=
      Real.rpow_le_rpow hbase0 hbase hq0
    _ = Q ^ q * ((harperDyadicMomentGap m * N)⁻¹) ^ q := by
      rw [Real.mul_rpow hQ hscale0]
    _ ≤ max 1 Q * ((harperDyadicMomentGap m * N)⁻¹) ^ q :=
      mul_le_mul_of_nonneg_right
        (rpow_le_max_one_self hQ hq0 hq1)
        (Real.rpow_nonneg hscale0 q)
    _ = harperPositiveLogDyadicGoodConstant V K X C *
          ((harperDyadicMomentGap m * N)⁻¹) ^ q := by
      rfl




theorem harper_positiveLogGoodTerm_le_dyadicMomentWeight_preserving_small
    {V N K X C H : ℝ} (m : ℕ)
    (hV : 0 ≤ V) (hN : 0 < N) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hH0 : 0 ≤ H)
    (hH : H ≤ K * (X + C / harperDyadicMomentGap m) / N) :
    (harperExplicitMertensConstant * (V * H)) ^
        harperDyadicMomentExponent m ≤
      harperPositiveLogDyadicSmallGoodConstant V K X C *
        harperDyadicMomentWeight N m := by
  let Q : ℝ := harperExplicitMertensConstant * V * K * (X + C)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg harperExplicitMertensConstant_pos.le hV) hK)
      (add_nonneg hX hC)
  have hH' := hH.trans
    (harper_positiveLogBallotNumerator_div_le hN hK hX m)
  have hbase :
      harperExplicitMertensConstant * (V * H) ≤
        Q * ((harperDyadicMomentGap m * N)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left hH'
      (mul_nonneg harperExplicitMertensConstant_pos.le hV)
    calc
      harperExplicitMertensConstant * (V * H) =
          harperExplicitMertensConstant * V * H := by ring
      _ ≤ harperExplicitMertensConstant * V *
          (K * (X + C) / (harperDyadicMomentGap m * N)) := hmul
      _ = Q * ((harperDyadicMomentGap m * N)⁻¹) := by
        dsimp [Q]
        rw [div_eq_mul_inv]
        ring
  have hbase0 : 0 ≤ harperExplicitMertensConstant * (V * H) := by
    exact mul_nonneg harperExplicitMertensConstant_pos.le
      (mul_nonneg hV hH0)
  have hscale0 : 0 ≤
      (harperDyadicMomentGap m * N)⁻¹ := by
    exact inv_nonneg.mpr (mul_nonneg
      (harperDyadicMomentGap_pos m).le hN.le)
  have hqLower :
      harperTwoThird ≤ harperDyadicMomentExponent m := by
    rw [← harperDyadicMomentExponent_zero]
    exact harperDyadicMomentExponent_strictMono.monotone (Nat.zero_le m)
  have hQpow :
      Q ^ harperDyadicMomentExponent m ≤
        Q ^ harperTwoThird + Q :=
    rpow_le_harperTwoThird_add_self hQ hqLower
      (harperDyadicMomentExponent_lt_one m).le
  calc
    (harperExplicitMertensConstant * (V * H)) ^
          harperDyadicMomentExponent m ≤
        (Q * (harperDyadicMomentGap m * N)⁻¹) ^
          harperDyadicMomentExponent m :=
      Real.rpow_le_rpow hbase0 hbase
        (harperDyadicMomentExponent_pos m).le
    _ = Q ^ harperDyadicMomentExponent m *
        ((harperDyadicMomentGap m * N)⁻¹) ^
          harperDyadicMomentExponent m := by
      rw [Real.mul_rpow hQ hscale0]
    _ ≤ (Q ^ harperTwoThird + Q) *
        ((harperDyadicMomentGap m * N)⁻¹) ^
          harperDyadicMomentExponent m :=
      mul_le_mul_of_nonneg_right hQpow
        (Real.rpow_nonneg hscale0 _)
    _ = harperPositiveLogDyadicSmallGoodConstant V K X C *
        harperDyadicMomentWeight N m := by
      rfl



theorem harperDyadicRecurrence_of_explicitPositiveLogStep
    {V N K X C H Mq Mr : ℝ} (m : ℕ)
    (hV : 0 ≤ V) (hN : 0 < N) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hH0 : 0 ≤ H)
    (hH : H ≤ K * (X + C / harperDyadicMomentGap m) / N)
    (hstep : Mq ≤
      (harperExplicitMertensConstant * (V * H)) ^
          harperDyadicMomentExponent m +
        Real.exp (-2 * C / harperDyadicMomentGap m) ^
            harperDyadicBadHolderExponent m *
          Mr ^ (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1))) :
    Mq ≤
      harperPositiveLogDyadicGoodConstant V K X C *
          harperDyadicMomentWeight N m +
        Real.exp (-2 * C / harperDyadicMomentGap m) ^
            harperDyadicBadHolderExponent m *
          Mr ^ (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) := by
  have hgood := harper_positiveLogGoodTerm_le_dyadicMomentWeight
    m hV hN hK hX hC hH0 hH
      (harperDyadicMomentExponent_pos m).le
      (harperDyadicMomentExponent_lt_one m).le
  unfold harperDyadicMomentWeight
  exact hstep.trans (add_le_add hgood le_rfl)


theorem
    harperDyadicRecurrence_of_explicitPositiveLogStep_preserving_small
    {V N K X C H Mq Mr : ℝ} (m : ℕ)
    (hV : 0 ≤ V) (hN : 0 < N) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hH0 : 0 ≤ H)
    (hH : H ≤ K * (X + C / harperDyadicMomentGap m) / N)
    (hstep : Mq ≤
      (harperExplicitMertensConstant * (V * H)) ^
          harperDyadicMomentExponent m +
        Real.exp (-2 * C / harperDyadicMomentGap m) ^
            harperDyadicBadHolderExponent m *
          Mr ^ (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1))) :
    Mq ≤
      harperPositiveLogDyadicSmallGoodConstant V K X C *
          harperDyadicMomentWeight N m +
        Real.exp (-2 * C / harperDyadicMomentGap m) ^
            harperDyadicBadHolderExponent m *
          Mr ^ (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) := by
  have hgood :=
    harper_positiveLogGoodTerm_le_dyadicMomentWeight_preserving_small
      m hV hN hK hX hC hH0 hH
  exact hstep.trans (add_le_add hgood le_rfl)

end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperCentralMomentIteration.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520











noncomputable def harperTiltedPositiveLogSlope : ℝ :=
  Real.exp 4 * 44000000

theorem harperTiltedPositiveLogSlope_nonneg :
    0 ≤ harperTiltedPositiveLogSlope := by
  unfold harperTiltedPositiveLogSlope
  positivity



theorem exists_integral_harperCentralBand_twoThird_le_iterated :
    ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ d start n y : ℕ,
        J + d ≤ start → 0 < n →
        harperBlockEndpoint (start + n) ≤ y → 2 ≤ y →
      ∀ I : Set ℝ, MeasurableSet I → volume I ≠ ∞ →
      (∀ t ∈ I, (1 / 2 : ℝ) ^ (d + 1) < |t|) →
      (∀ t ∈ I, |t| ≤ (1 / 2 : ℝ) ^ d) →
      ∀ C : ℝ, Real.log 4 ≤ C → ∀ L : ℕ,
        harperDyadicMomentGap L * Real.sqrt (n : ℝ) ≤ 2 →
        (∫ omega, harperEulerSetEnergy y I omega ^ harperTwoThird ∂μ) ≤
          harperDyadicMomentWeight (Real.sqrt (n : ℝ)) 0 *
            (2 *
                (harperPositiveLogDyadicSmallGoodConstant
                    (volume.real I) harperTiltedPositiveLogSlope
                    (harperExplicitPrefixPositiveLogOffset
                      start 1 0 E D + 3) C +
                  2 * Real.exp (-C)) +
              2 *
                ((harperExplicitMertensConstant * volume.real I) ^
                    harperTwoThird +
                  harperExplicitMertensConstant * volume.real I)) := by
  obtain ⟨E, hE, D, hD, J, hstep⟩ :=
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixCentralPositiveLog_unconditional
  refine ⟨E, hE, D, hD, J, ?_⟩
  intro d start n y hstart hn hyEndpoint hy I hI hIfinite
    htLower htUpper C hC L hstop
  let Z : Omega → ℝ := harperEulerSetEnergy y I
  let N : ℝ := Real.sqrt (n : ℝ)
  let V : ℝ := volume.real I
  let K : ℝ := harperTiltedPositiveLogSlope
  let X : ℝ :=
    harperExplicitPrefixPositiveLogOffset start 1 0 E D + 3
  let T : ℝ := harperExplicitMertensConstant * V
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < N := by
    dsimp only [N]
    exact Real.sqrt_pos.2 hnR
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact measureReal_nonneg
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact harperTiltedPositiveLogSlope_nonneg
  have hC0 : 0 ≤ C := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hX : 0 ≤ X := by
    dsimp only [X]
    have hoffset := harperExplicitPrefixPositiveLogOffset_nonneg
      start 1 (B := 0) (E := E) (D := D) (by norm_num) hE hD
    linarith
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact mul_nonneg harperExplicitMertensConstant_pos.le hV
  have hA : 0 ≤
      harperPositiveLogDyadicSmallGoodConstant V K X C := by
    unfold harperPositiveLogDyadicSmallGoodConstant
    exact add_nonneg (Real.rpow_nonneg (by positivity) _)
      (by positivity)
  have hZ : Integrable Z μ := by
    dsimp only [Z]
    exact integrable_harperEulerSetEnergy y hI hIfinite
  have hZnonneg : ∀ omega, 0 ≤ Z omega := by
    dsimp only [Z]
    exact harperEulerSetEnergy_nonneg (by omega) hI
  have hrec : ∀ m, m < L →
      (∫ omega, Z omega ^ harperDyadicMomentExponent m ∂μ) ≤
        harperPositiveLogDyadicSmallGoodConstant V K X C *
            harperDyadicMomentWeight N m +
          (1 * Real.exp (-2 * C / harperDyadicMomentGap m)) ^
              harperDyadicBadHolderExponent m *
            (∫ omega,
                Z omega ^ harperDyadicMomentExponent (m + 1) ∂μ) ^
              (harperDyadicMomentExponent m /
                harperDyadicMomentExponent (m + 1)) := by
    intro m hm
    let B : ℝ := C / harperDyadicMomentGap m
    let x : ℝ := harperExplicitPrefixPositiveLogOffset start 1 B E D
    let H : ℝ := harperTiltedPositiveLogProbabilityBound n x
    have hB : 0 ≤ B := by
      dsimp only [B]
      exact div_nonneg hC0 (harperDyadicMomentGap_pos m).le
    have hx : 0 ≤ x := by
      dsimp only [x]
      exact harperExplicitPrefixPositiveLogOffset_nonneg
        start 1 hB hE hD
    have hH0 : 0 ≤ H := by
      dsimp only [H]
      exact harperTiltedPositiveLogProbabilityBound_nonneg n hx
    have hH : H ≤ K *
        (X + C / harperDyadicMomentGap m) / N := by
      apply le_of_eq
      unfold H harperTiltedPositiveLogProbabilityBound
      dsimp only [K, X, N, x, B, harperTiltedPositiveLogSlope]
      unfold harperExplicitPrefixPositiveLogOffset
      ring
    have hraw := hstep d start n y hstart hn hyEndpoint hy
      I hI hIfinite htLower htUpper B hB
      (harperDyadicMomentExponent m)
      (harperDyadicMomentExponent (m + 1))
      (harperDyadicMomentExponent_pos m)
      (harperDyadicMomentExponent_strictMono (Nat.lt_succ_self m))
      (harperDyadicMomentExponent_lt_one (m + 1)).le
    have hraw' :
        (∫ omega, Z omega ^ harperDyadicMomentExponent m ∂μ) ≤
          (harperExplicitMertensConstant * (V * H)) ^
              harperDyadicMomentExponent m +
            Real.exp (-2 * C / harperDyadicMomentGap m) ^
                harperDyadicBadHolderExponent m *
              (∫ omega,
                  Z omega ^ harperDyadicMomentExponent (m + 1) ∂μ) ^
                (harperDyadicMomentExponent m /
                  harperDyadicMomentExponent (m + 1)) := by
      simpa only [Z, V, H, x, B, harperDyadicBadHolderExponent,
        div_eq_mul_inv, mul_assoc] using hraw
    have hconverted :=
      harperDyadicRecurrence_of_explicitPositiveLogStep_preserving_small
        m hV hN hK hX hC0 hH0 hH hraw'
    simpa only [Z, V, K, X, N, H, x, B, one_mul] using hconverted
  have hfirst : (∫ omega, Z omega ∂μ) ≤ T := by
    dsimp only [Z, T, V]
    exact integral_harperEulerSetEnergy_le_explicitMertens_mul_volume
      hy hI hIfinite
  have hdirect :=
    integral_rpow_twoThird_le_of_harperDyadicRecurrences_preserving_first
      Z (N := N) (C := C) (Kbad := 1)
      (A := harperPositiveLogDyadicSmallGoodConstant V K X C)
      (T := T) (L := L)
      hN (by norm_num) (by simpa using hC) hA hT hZ hZnonneg
      hrec hfirst (by simpa only [N] using hstop)
  simpa only [Z, N, V, K, X, T, max_self, one_mul, mul_one] using hdirect

end Problem520
end Erdos

end
