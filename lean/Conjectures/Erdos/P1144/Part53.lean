import Conjectures.Erdos.P1144.Part52
import Conjectures.Erdos.P1144.Part43
import Conjectures.Erdos.P1144.Part47
import Conjectures.Erdos.P1144.Part48
import Conjectures.Erdos.P1144.Part46
import Conjectures.Erdos.P1144.Part32
import Conjectures.Erdos.P1144.Part45
import Conjectures.Erdos.P1144.Part44
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part51
import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part19
import Conjectures.Erdos.P1144.Part03
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.P1144.Part50

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePairedCellMoment.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceReflectedCellBound (C D : ℝ) (start stop a k : ℕ)
    (W M η : ℝ) : ℝ :=
  let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
  let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
  let δ := Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
  let U := A * M + 3 * Real.log (1 + L * M)
  ((2 : ℝ) ^ (2 * k) * (Nat.factorial (2 * k) : ℝ)) *
    (((4 : ℝ) ^ (2 * k) * candidateCovarianceGapMomentFactor C D start (2 * k) *
      L ^ (2 * k) / Real.log 3) *
      (W ^ (12 * (2 * k - 1)) * M *
        (U ^ (2 * k - 1) / W ^ (2012 * k) +
          2 * η * (2 * k - 1 : ℕ) * (A + 2 / δ) * U ^ (2 * k - 2))))




theorem candidate_exists_screened_squaredDensity_resonance_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ k : ℕ, 1 ≤ k → ∀ start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W → ∀ M : ℝ, 0 ≤ M →
      M ≤ candidateCovarianceHeightWindow start / 2 →
    ∀ η : ℝ, 0 ≤ η → ∀ m : ℤ,
    (∫ ω, (∫ x in {x | |candidateRowPowerFrequency id x - m| ≤ η},
      candidateRowProduct (candidateEulerBandSquaredWeight
        (Problem520.harperBlockEndpoint stop) ω) x
      ∂candidateRowPowerMeasure ((volume.restrict (Icc (-M) M)).restrict
        (candidateCovarianceScreenedHeightSet start (stop - start) W M
          (Finset.Icc (a - start) (stop - start)) ω)) k) ∂Problem520.μ) ≤
      candidateCovarianceReflectedCellBound C D start stop a k W M η := by
  classical
  obtain ⟨C, D, hC, hD, J, hordered⟩ :=
    candidate_exists_ordered_screened_euler_resonance_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro k hk start stop a hJ hsa has W hW M hM hwindow η hη m
  let Y := Problem520.harperBlockEndpoint stop
  let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
  let L := Real.log (Y : ℝ)
  let δ := Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
  let U := A * M + 3 * Real.log (1 + L * M)
  let Q := ((4 : ℝ) ^ (k + k) * candidateCovarianceGapMomentFactor C D start (k + k) *
      L ^ (k + k) / Real.log 3) *
      (W ^ (12 * (2 * k - 1)) * M *
        (U ^ (2 * k - 1) / W ^ (2012 * k) +
          2 * η * (2 * k - 1 : ℕ) * (A + 2 / δ) * U ^ (2 * k - 2)))
  let O (b : Fin (k + k) → Bool) (p : Equiv.Perm (Fin (k + k)))
      (ω : Problem520.Omega) : ℝ :=
    ∫ x in candidateCovarianceHeightCell start (stop - start) W M
        (Finset.Icc (a - start) (stop - start)) ω
        (fun i => candidateCovarianceReflectedSigns (candidateCovarianceInitialSigns k) b (p i))
        (m : ℝ) η ∩ candidateCovarianceOrderedPositiveHeights (k + k),
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i)
  have hOi (b : Fin (k + k) → Bool) (p : Equiv.Perm (Fin (k + k))) :
      Integrable (O b p) Problem520.μ :=
    candidate_integrable_ordered_screened_euler_integral Y start (stop - start) W M
      (Finset.Icc (a - start) (stop - start)) _ (m : ℝ) η
  have hO (b : Fin (k + k) → Bool) (p : Equiv.Perm (Fin (k + k))) :
      (∫ ω, O b p ω ∂Problem520.μ) ≤ Q := by
    have hn : (2 * k - 1) + 1 = k + k := by omega
    have he : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    let P (q : ℕ) : Prop := ∀ σ : Fin q → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) →
      (∫ ω, (∫ x in candidateCovarianceHeightCell start (stop - start) W M
          (Finset.Icc (a - start) (stop - start)) ω σ (m : ℝ) η ∩
          candidateCovarianceOrderedPositiveHeights q,
        ∏ i, candidateEulerBandSquaredWeight Y ω (x i)) ∂Problem520.μ) ≤ Q
    have hP : P ((2 * k - 1) + 1) := by
      intro σ hσ
      have hb := hordered (2 * k - 1) start stop a hJ hsa has (by omega)
        W hW M hM hwindow σ hσ k (by omega) η hη m
      apply hb.trans_eq
      dsimp only [Q, U, δ, A, L, Y]
      rw [hn, he]
    have hP' : P (k + k) := hn ▸ hP
    exact hP'
      (fun i => candidateCovarianceReflectedSigns (candidateCovarianceInitialSigns k) b (p i))
      (candidate_covariance_effectiveRowSigns_unit k b p)
  have hsum : Integrable (fun ω =>
      ∑ b : Fin (k + k) → Bool, ∑ p : Equiv.Perm (Fin (k + k)), O b p ω)
      Problem520.μ := by
    exact integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun p _ => hOi b p))
  have havg : (∫ ω, (∫ x in {x | |candidateRowPowerFrequency id x - m| ≤ η},
      candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
      ∂candidateRowPowerMeasure ((volume.restrict (Icc (-M) M)).restrict
        (candidateCovarianceScreenedHeightSet start (stop - start) W M
          (Finset.Icc (a - start) (stop - start)) ω)) k) ∂Problem520.μ) ≤
      ∫ ω, (∑ b : Fin (k + k) → Bool,
        ∑ p : Equiv.Perm (Fin (k + k)), O b p ω) ∂Problem520.μ := by
    apply integral_mono
      (candidate_integrable_screened_squaredDensity_cell start stop a (by omega) W M k m η)
      hsum
    intro ω
    exact candidate_integral_row_screenedSquaredDensity_le_reflected_ordered Y ω k
      start (stop - start) W M (Finset.Icc (a - start) (stop - start)) (m : ℝ) η
  apply havg.trans
  rw [integral_finsetSum _ (fun b _ =>
    integrable_finsetSum _ (fun p _ => hOi b p))]
  simp_rw [integral_finsetSum _ (fun p _ => hOi _ p)]
  calc
    _ ≤ ∑ _b : Fin (k + k) → Bool, ∑ _p : Equiv.Perm (Fin (k + k)), Q := by
      exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p _ => hO b p
    _ = candidateCovarianceReflectedCellBound C D start stop a k W M η := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_perm,
        Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [candidateCovarianceReflectedCellBound, Q, U, δ, A, L, Y]
      rw [show k + k = 2 * k by omega]
      ring




theorem candidate_exists_screened_pairedEuler_resonance_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ k : ℕ, 1 ≤ k → ∀ start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W → ∀ M : ℝ, 0 ≤ M →
      M ≤ candidateCovarianceHeightWindow start / 2 →
    ∀ T B d : ℝ, 0 < T → T ≤ B → 0 ≤ d →
    ∀ ε : ℝ, 0 ≤ ε → ∀ m : ℤ,
    (∫ ω, (∫ z in {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε},
      candidateRowProduct (candidateEulerBandRowWeight
        (Problem520.harperBlockEndpoint stop) ω T B) z
      ∂candidateRowPowerMeasure
        (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
          (candidateRowPairDomain
            (candidateCovarianceScreenedHeightSet start (stop - start) W M
              (Finset.Icc (a - start) (stop - start)) ω) d)) k) ∂Problem520.μ) ≤
      (2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T) ^ (2 * k) *
        candidateCovarianceReflectedCellBound C D start stop a k W M (ε + 2 * k * d) := by
  obtain ⟨C, D, hC, hD, J, hbound⟩ :=
    candidate_exists_screened_squaredDensity_resonance_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro k hk start stop a hJ hsa has W hW M hM hwindow T B d hT hTB hd ε hε m
  let R := 2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T
  have hR : 0 ≤ R := (candidateCovarianceLocalKernelMass_nonneg T B d).trans
    (candidate_local_whiteKernel_mass_le hT hTB hd)
  have hi := candidate_integrable_screened_squaredDensity_cell start stop a
    (by omega) W M k m (ε + 2 * k * d)
  have havg := integral_mono
    (candidate_integrable_screened_pairedEuler_cell start stop a (by omega) W M T B d k m ε)
    (hi.const_mul (R ^ (2 * k)))
    (fun ω => candidate_integral_resonant_paired_euler_contraction_log
      (Problem520.harperBlockEndpoint stop) ω M hT hTB hd
      (candidate_measurableSet_screenedHeightSet start (stop - start) W M
        (Finset.Icc (a - start) (stop - start)) ω) k m ε)
  rw [integral_const_mul] at havg
  exact havg.trans (mul_le_mul_of_nonneg_left
    (hbound k hk start stop a hJ hsa has W hW M hM hwindow
      (ε + 2 * k * d) (by positivity) m) (pow_nonneg hR _))

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergySecondMoment.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144

theorem candidate_integrable_rankinTwoHeightCubeMass_of_graph
    {y : Nat} {a : ℝ} {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : Real → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t) :
    Integrable (fun ts : Real × Real ↦
        harperRankinTwoHeightCubeMass y a ts.1 ts.2 (A ts.1 ∩ A ts.2))
      ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let F : Real × Problem520.Omega → Real := fun w ↦
    G.indicator
      (fun z : Real × Problem520.Omega ↦
        harperRankinEulerDensity y a z.2 z.1) w
  let H : (Real × Real) × Problem520.Omega → Real := fun w ↦
    F (w.1.1, w.2) * F (w.1.2, w.2)
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hfinite
  have hFmeas : Measurable F := by
    simpa only [F] using
      (measurable_harperRankinEulerDensity_joint y a).indicator hG
  have hHmeas : Measurable H := by
    apply Measurable.mul
    · exact hFmeas.comp (by fun_prop)
    · exact hFmeas.comp (by fun_prop)
  let U : Real := harperRankinEulerDensityUniformBound y a
  have hFbounds (w : Real × Problem520.Omega) :
      0 ≤ F w ∧ F w ≤ U := by
    by_cases hw : w ∈ G
    · simp only [F, Set.indicator_of_mem hw]
      exact ⟨harperRankinEulerDensity_nonneg y a w.2 w.1,
        harperRankinEulerDensity_le_uniformBound y a w.2 w.1⟩
    · simp [F, hw, U,
        harperRankinEulerDensityUniformBound_nonneg]
  have hH : Integrable H ((nu.prod nu).prod Problem520.μ) := by
    apply Integrable.of_bound hHmeas.aestronglyMeasurable (U ^ (2 : Nat))
    exact ae_of_all _ fun w ↦ by
      have hleft := hFbounds (w.1.1, w.2)
      have hright := hFbounds (w.1.2, w.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft.1 hright.1)]
      rw [pow_two]
      exact mul_le_mul hleft.2 hright.2 hright.1
        (harperRankinEulerDensityUniformBound_nonneg y a)
  have hinner (ts : Real × Real) :
      (∫ omega, H (ts, omega) ∂Problem520.μ) =
        harperRankinTwoHeightCubeMass y a ts.1 ts.2 (A ts.1 ∩ A ts.2) := by
    simpa only [H, F] using
      integral_graphIndicator_harperRankinEulerDensity_mul_eq_twoHeightCubeMass
        A hsection ts.1 ts.2
  have hint := hH.integral_prod_left
  have hmass : Integrable (fun ts : Real × Real ↦
      harperRankinTwoHeightCubeMass y a ts.1 ts.2 (A ts.1 ∩ A ts.2))
      (nu.prod nu) := hint.congr (ae_of_all (nu.prod nu) hinner)
  simpa only [nu] using hmass




theorem candidate_exists_rankinLogBallot_twoHeight_integral_le_polynomial :
    ∃ C > 0, ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap₀ : Nat,
      ∀ start n gap y : Nat, J ≤ start → 0 < n → gap₀ ≤ gap →
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + gap + 1) →
        (1 + 4 * V) * Real.log 4 ≤ Real.log y →
        (4 : ℝ) ^ gap ≤ (n : ℝ) ^ 3 →
        ∀ ha : 0 ≤ 4 * V / Real.log (y : ℝ),
        (∫ ts, harperRankinTwoHeightCorrelation y (4 * V / Real.log y) ts.1 ts.2 *
          (harperRankinTwoHeightCubeLaw y (4 * V / Real.log y) ha ts.1 ts.2).real
            (harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.1 ∩
              harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod (volume.restrict harperLowerVerticalBand)) ≤
        C * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
          (4 : ℝ) ^ start * (n : ℝ)⁻¹ := by
  obtain ⟨Cn, hCn, Jn, hnatural⟩ := candidate_exists_rankinLogBallot_naturalShell_integral_le
  obtain ⟨Ct, hCt, Jt, hterminal⟩ := candidate_exists_rankinLogBallot_nearDiagonal_integral_le_polynomial
  obtain ⟨Cp, hCp, Jp, hpoint⟩ := candidate_exists_rankinLogBallot_terminal_correlation_probability_le
  refine ⟨Ct + 4 * Cn + 2 * Cp / 3, by positivity, max Jn (max Jt Jp), ?_⟩
  intro V hV
  obtain ⟨gap₀, hnatural⟩ := hnatural V hV
  refine ⟨gap₀, ?_⟩
  intro start n gap y hstart hn hgap hy hyupper hsize habs ha
  have hsN : Jn ≤ start := (le_max_left _ _).trans hstart
  have hsT : Jt ≤ start := (le_max_left Jt Jp).trans ((le_max_right _ _).trans hstart)
  have hsP : Jp ≤ start := (le_max_right Jt Jp).trans ((le_max_right _ _).trans hstart)
  let R : ℝ := (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let f : ℝ × ℝ → ℝ := fun ts => harperRankinTwoHeightCorrelation y (4 * V / Real.log y) ts.1 ts.2 *
          (harperRankinTwoHeightCubeLaw y (4 * V / Real.log y) ha ts.1 ts.2).real
            (harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.1 ∩
              harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) ts.2)
  let μh := (volume.restrict harperLowerVerticalBand).prod (volume.restrict harperLowerVerticalBand)
  have hf : ∀ ts, 0 ≤ f ts := fun ts =>
    mul_nonneg (harperRankinTwoHeightCorrelation_pos y ha ts.1 ts.2).le measureReal_nonneg
  have hterminal' : (∫ ts in harperTerminalNearDiagonalStrip n, f ts ∂μh) ≤
      Ct * R * (4 : ℝ) ^ start * (n : ℝ)⁻¹ :=
    hterminal V hV start n gap y hsT hn hy hyupper hsize habs ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfrac : (4 : ℝ) ^ gap / (n : ℝ) ^ 4 ≤ (n : ℝ)⁻¹ := by
    calc
      _ ≤ (n : ℝ) ^ 3 / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right habs (by positivity)
      _ = _ := by field_simp
  have hp (ts : ℝ × ℝ) (hb : ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand) :
      f ts ≤ (Cp * R * (4 : ℝ) ^ start) * (2 : ℝ) ^ n * (n : ℝ)⁻¹ := by
    have h := hpoint V hV start n gap y hsP hn hy hyupper hsize ts.1 hb.1 ts.2 hb.2 ha
    calc
      _ ≤ Cp * R * (4 : ℝ) ^ (start + gap) * (2 : ℝ) ^ n / (n : ℝ) ^ 4 := h
      _ = (Cp * R * (4 : ℝ) ^ start * (2 : ℝ) ^ n) *
          ((4 : ℝ) ^ gap / (n : ℝ) ^ 4) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hlast : (∫ ts in harper1144OverlapShell (n - 1), f ts ∂μh) ≤
      (2 * Cp / 3) * R * (4 : ℝ) ^ start * (n : ℝ)⁻¹ := by
    have hi := integral_harper1144OverlapShell_le_of_bound (n - 1)
      ((Cp * R * (4 : ℝ) ^ start) * (2 : ℝ) ^ n * (n : ℝ)⁻¹)
      (by positivity) f hf (fun ts hb _ => hp ts hb)
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    apply hi.trans_eq
    rw [hpow]
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp
  have hnatSum : (∑ q ∈ Finset.range (n - 1), ∫ ts in harper1144OverlapShell q, f ts ∂μh) ≤
      4 * Cn * R * (4 : ℝ) ^ start * (n : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ q ∈ Finset.range (n - 1),
          (Cn * R * (4 : ℝ) ^ start) * harper1144OverlapShellWeight n q := by
        apply Finset.sum_le_sum
        intro q hq
        exact hnatural start n q gap y hsN (by have := Finset.mem_range.mp hq; omega)
          hgap hy hyupper hsize ha
      _ = (Cn * R * (4 : ℝ) ^ start) *
          ∑ q ∈ Finset.range (n - 1), harper1144OverlapShellWeight n q := by rw [Finset.mul_sum]
      _ ≤ (Cn * R * (4 : ℝ) ^ start) *
          ∑ q ∈ Finset.range n, harper1144OverlapShellWeight n q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro q _ _
        unfold harper1144OverlapShellWeight
        positivity
      _ ≤ (Cn * R * (4 : ℝ) ^ start) * (4 * (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_harper1144OverlapShellWeight_le n hn) (by positivity)
      _ = _ := by ring
  have hsum : (∑ q ∈ Finset.range n, ∫ ts in harper1144OverlapShell q, f ts ∂μh) ≤
      (4 * Cn + 2 * Cp / 3) * R * (4 : ℝ) ^ start * (n : ℝ)⁻¹ := by
    have hsumEq : (∑ q ∈ Finset.range n, ∫ ts in harper1144OverlapShell q, f ts ∂μh) =
        (∑ q ∈ Finset.range (n - 1), ∫ ts in harper1144OverlapShell q, f ts ∂μh) +
          ∫ ts in harper1144OverlapShell (n - 1), f ts ∂μh := by
      simpa only [show n - 1 + 1 = n by omega] using
        Finset.sum_range_succ (fun q => ∫ ts in harper1144OverlapShell q, f ts ∂μh) (n - 1)
    rw [hsumEq]
    convert add_le_add hnatSum hlast using 1 <;> ring
  let A : ℝ → Set (Problem520.HarperPrimeCube y) :=
    fun t => harperRankinLogBallotCubeEvent y start n (4 * V / Real.log y) t
  let mass : ℝ × ℝ → ℝ := fun ts =>
    harperRankinTwoHeightCubeMass y (4 * V / Real.log y) ts.1 ts.2 (A ts.1 ∩ A ts.2)
  let E := harperRankinPrimeEnergyNormalizer y (4 * V / Real.log y)
  have hE : 0 < E := harperRankinPrimeEnergyNormalizer_pos y _
  have hmass : Integrable mass μh := candidate_integrable_rankinTwoHeightCubeMass_of_graph
    (measurableSet_harperRankinLogBallotGraph y start n _) A (fun _ _ => Iff.rfl)
  have heq (ts : ℝ × ℝ) : mass ts = E ^ 2 * f ts := by
    dsimp only [mass, E, f, A]
    rw [harperRankinTwoHeightCubeMass_eq_normalizer_mul_probability y _ ha,
      harperRankinTwoHeightNormalizer_eq_energy_sq_mul_correlation]
    ring
  have hfi : Integrable f μh := by
    apply (hmass.const_mul (E ^ 2)⁻¹).congr
    exact ae_of_all _ fun ts => by
      change (E ^ 2)⁻¹ * mass ts = f ts
      rw [heq]
      field_simp [hE.ne']
  have hcover := integral_le_terminal_add_overlapShells n f hfi hf
  apply hcover.trans
  convert add_le_add hterminal' hsum using 1 <;> dsimp only [R] <;> ring



theorem candidate_exists_rankinLogBallotGraph_secondMoment_le_polynomial :
    ∃ C > 0, ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap₀ : Nat,
      ∀ start n gap y : Nat, J ≤ start → 0 < n → gap₀ ≤ gap →
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + gap + 1) →
        (1 + 4 * V) * Real.log 4 ≤ Real.log y →
        (4 : ℝ) ^ gap ≤ (n : ℝ) ^ 3 →
        (∫ omega, harperRankinRestrictedGraphEnergy y (4 * V / Real.log y)
          (harperRankinLogBallotGraph y start n (4 * V / Real.log y)) omega ^ 2
          ∂Problem520.μ) ≤
        C * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
          (4 : ℝ) ^ start * (n : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀, J, hmain⟩ := candidate_exists_rankinLogBallot_twoHeight_integral_le_polynomial
  let K : ℝ := Real.exp (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2)
  have hK : 0 < K := Real.exp_pos _
  refine ⟨(16 / 25 : ℝ) * K ^ 2 * C₀, by positivity, J, ?_⟩
  intro V hV
  obtain ⟨gap₀, hmain⟩ := hmain V hV
  refine ⟨gap₀, ?_⟩
  intro start n gap y hstart hn hgap hy hyupper hsize habs
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log (y : ℝ) :=
    (mul_pos (by linarith : 0 < 1 + 4 * V) hlog4).trans_le hsize
  have hy2 : 2 ≤ y := by
    by_contra h
    have hyle : y ≤ 1 := by omega
    interval_cases y <;> norm_num at hlog
  let a := 4 * V / Real.log (y : ℝ)
  have ha : 0 ≤ a := div_nonneg (by positivity) hlog.le
  let G := harperRankinLogBallotGraph y start n a
  let A : ℝ → Set (Problem520.HarperPrimeCube y) :=
    fun t => harperRankinLogBallotCubeEvent y start n a t
  let E := harperRankinPrimeEnergyNormalizer y a
  let R := (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72
  let f : ℝ × ℝ → ℝ := fun ts =>
    harperRankinTwoHeightCorrelation y a ts.1 ts.2 *
      (harperRankinTwoHeightCubeLaw y a ha ts.1 ts.2).real (A ts.1 ∩ A ts.2)
  let μh := (volume.restrict harperLowerVerticalBand).prod (volume.restrict harperLowerVerticalBand)
  have hbound : (∫ ts, f ts ∂μh) ≤ C₀ * R * (4 : ℝ) ^ start * (n : ℝ)⁻¹ :=
    hmain start n gap y hstart hn hgap hy hyupper hsize habs ha
  have hnormal : E ≤ K * Real.log (y : ℝ) := by
    apply (candidate_rankinNormalizer_antitone_shift y ha).trans
    have heq : harperRankinPrimeEnergyNormalizer y 0 = Problem520.primeEnergyNormalizer y := by
      unfold harperRankinPrimeEnergyNormalizer Problem520.primeEnergyNormalizer
      apply Finset.prod_congr rfl
      intro p hp
      exact harperRankinEulerNormalizer_zero (Nat.prime_of_mem_primesBelow hp).pos
    rw [heq]
    exact Problem520.primeEnergyNormalizer_le_mertensConstant_mul_log hy2
  have hE : 0 < E := harperRankinPrimeEnergyNormalizer_pos y a
  have hnormsq : E ^ 2 ≤ (K * Real.log (y : ℝ)) ^ 2 := by gcongr
  have hmass : (∫ ts, harperRankinTwoHeightCubeMass y a ts.1 ts.2 (A ts.1 ∩ A ts.2) ∂μh) =
      E ^ 2 * ∫ ts, f ts ∂μh := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ts => by
      dsimp only [f, E]
      rw [harperRankinTwoHeightCubeMass_eq_normalizer_mul_probability y a ha,
        harperRankinTwoHeightNormalizer_eq_energy_sq_mul_correlation]
      ring
  have hsq := integral_sq_harperRankinRestrictedGraphEnergy_eq_twoHeightCubeMass (a := a)
    (measurableSet_harperRankinLogBallotGraph y start n a) A (fun _ _ => Iff.rfl)
  change (∫ omega, harperRankinRestrictedGraphEnergy y a G omega ^ 2 ∂Problem520.μ) ≤ _
  rw [hsq, hmass]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  calc
    (16 / 25 : ℝ) * (E ^ 2 * ∫ ts, f ts ∂μh) / Real.log (y : ℝ) ^ 2 ≤
        (16 / 25 : ℝ) * (E ^ 2 * (C₀ * R * (4 : ℝ) ^ start * (n : ℝ)⁻¹)) /
          Real.log (y : ℝ) ^ 2 := by gcongr
    _ ≤ (16 / 25 : ℝ) * ((K * Real.log (y : ℝ)) ^ 2 *
        (C₀ * R * (4 : ℝ) ^ start * (n : ℝ)⁻¹)) / Real.log (y : ℝ) ^ 2 := by gcongr
    _ = _ := by dsimp only [R]; field_simp

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearSublevel.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



theorem candidate_reflectedCellBound_nonneg (C D : ℝ) (start stop a k : ℕ)
    {W M η : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M) (hη : 0 ≤ η) :
    0 ≤ candidateCovarianceReflectedCellBound C D start stop a k W M η := by
  have hlog (j : ℕ) : 0 ≤ Real.log (Problem520.harperBlockEndpoint j : ℝ) :=
    (Problem520.one_le_log_harperBlockEndpoint j).trans' (by norm_num)
  have hδ : 0 ≤ Problem520.invLog (Problem520.harperBlockEndpoint (a - 1)) :=
    inv_nonneg.mpr (hlog _)
  have hlogU : 0 ≤ Real.log (1 + Real.log
      (Problem520.harperBlockEndpoint stop : ℝ) * M) :=
    Real.log_nonneg (by have := mul_nonneg (hlog stop) hM; linarith)
  have hf := candidate_gapMomentFactor_nonneg C D start (2 * k)
  have hA := hlog start
  have hL := hlog stop
  dsimp only [candidateCovarianceReflectedCellBound]
  positivity



theorem candidate_integrable_screened_pairedEuler_rowProduct (Y : ℕ)
    (ω : Problem520.Omega) (start N : ℕ) (W M : ℝ) (s : Finset ℕ)
    (d : ℝ) (k : ℕ) {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) :
    Integrable (candidateRowProduct (candidateEulerBandRowWeight Y ω T B))
      (candidateRowPowerMeasure
        (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
          (candidateRowPairDomain
            (candidateCovarianceScreenedHeightSet start N W M s ω) d)) k) := by
  let ν := ((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
    (candidateRowPairDomain (candidateCovarianceScreenedHeightSet start N W M s ω) d)
  have hi : Integrable (candidateEulerBandRowWeight Y ω T B) ν := by
    simpa only [candidate_eulerBandRowAmplitude_norm] using
      (candidate_integrable_eulerBandRowAmplitude Y ω M 0 hT hTB
        (candidateRowPairDomain (candidateCovarianceScreenedHeightSet start N W M s ω) d)).norm
  have hp : Integrable (fun z : Fin k → ℝ × ℝ =>
      ∏ i, candidateEulerBandRowWeight Y ω T B (z i)) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod fun _ => hi
  exact hp.mul_prod hp



theorem candidate_integrable_screened_pairedEuler_nearInteger_mass
    (start stop a : ℕ) (hst : start ≤ stop) (W M T B d : ℝ) (k : ℕ) (e : ℝ) :
    Integrable (fun ω =>
      ∫ z in {z | candidateIntegerDistance (candidateRowPowerFrequency Prod.snd z) ≤ e},
        candidateRowProduct (candidateEulerBandRowWeight
          (Problem520.harperBlockEndpoint stop) ω T B) z
        ∂candidateRowPowerMeasure
          (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
            (candidateRowPairDomain
              (candidateCovarianceScreenedHeightSet start (stop - start) W M
                (Finset.Icc (a - start) (stop - start)) ω) d)) k) Problem520.μ := by
  let X := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) =>
    candidateRowPowerFrequency Prod.snd z
  have hX : Measurable X := by unfold X candidateRowPowerFrequency; fun_prop
  have hE : MeasurableSet {z | candidateIntegerDistance (X z) ≤ e} :=
    measurableSet_le (candidateIntegerDistance_lipschitz.continuous.measurable.comp hX)
      measurable_const
  have hi := candidate_integrable_screened_pairedEuler_frequency_weight
    start stop a hst W M T B d k (fun t => if candidateIntegerDistance t ≤ e then 1 else 0)
  convert hi using 1
  funext ω
  rw [← integral_indicator hE]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : candidateIntegerDistance (X z) ≤ e
    · rw [indicator_of_mem (show z ∈ {z | candidateIntegerDistance (X z) ≤ e} from hz)]
      simp only [X] at hz
      simp only [if_pos hz, mul_one]
    · rw [indicator_of_notMem (show z ∉ {z | candidateIntegerDistance (X z) ≤ e} from hz)]
      simp only [X] at hz
      simp only [if_neg hz, mul_zero]




theorem candidate_exists_screened_pairedEuler_nearInteger_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ k : ℕ, 1 ≤ k → ∀ start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W → ∀ M : ℝ, 0 ≤ M →
      M ≤ candidateCovarianceHeightWindow start / 2 →
    ∀ T B d : ℝ, 0 < T → T ≤ B → 0 ≤ d →
    ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 2 →
    (∫ ω, (∫ z in {z | candidateIntegerDistance
        (candidateRowPowerFrequency Prod.snd z) ≤ e},
      candidateRowProduct (candidateEulerBandRowWeight
        (Problem520.harperBlockEndpoint stop) ω T B) z
      ∂candidateRowPowerMeasure
        (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
          (candidateRowPairDomain
            (candidateCovarianceScreenedHeightSet start (stop - start) W M
              (Finset.Icc (a - start) (stop - start)) ω) d)) k) ∂Problem520.μ) ≤
      (4 * k * M + 2) *
        (2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T) ^ (2 * k) *
        candidateCovarianceReflectedCellBound C D start stop a k W M (e + 2 * k * d) := by
  classical
  obtain ⟨C, D, hC, hD, J, hcell⟩ := candidate_exists_screened_pairedEuler_resonance_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro k hk start stop a hJ hsa has W hW M hM hwindow T B d hT hTB hd e he hehalf
  let Y := Problem520.harperBlockEndpoint stop
  let s := Finset.Icc (a - start) (stop - start)
  let ν (ω : Problem520.Omega) := candidateRowPowerMeasure
    (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
      (candidateRowPairDomain (candidateCovarianceScreenedHeightSet
        start (stop - start) W M s ω) d)) k
  let f (ω : Problem520.Omega) := candidateRowProduct (k := k) (candidateEulerBandRowWeight Y ω T B)
  let X := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) =>
    candidateRowPowerFrequency Prod.snd z
  let labels := candidateCovarianceResonanceLabels 1 ((2 * k : ℝ) * M) e
  let cell (m : ℤ) (ω : Problem520.Omega) := ∫ z in {z | |X z - m| ≤ e}, f ω z ∂ν ω
  let R := 2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T
  let Q := R ^ (2 * k) *
    candidateCovarianceReflectedCellBound C D start stop a k W M (e + 2 * k * d)
  have hX : Measurable X := by unfold X candidateRowPowerFrequency; fun_prop
  have hfi (ω : Problem520.Omega) : Integrable (f ω) (ν ω) :=
    candidate_integrable_screened_pairedEuler_rowProduct Y ω start (stop - start) W M s d k hT hTB
  have hf0 (ω : Problem520.Omega) (z) : 0 ≤ f ω z := by
    dsimp only [f, candidateRowProduct, candidateEulerBandRowWeight]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hci (m : ℤ) : Integrable (cell m) Problem520.μ :=
    candidate_integrable_screened_pairedEuler_cell start stop a (by omega) W M T B d k m e
  have hpoint (ω : Problem520.Omega) :
      (∫ z in {z | candidateIntegerDistance (X z) ≤ e}, f ω z ∂ν ω) ≤
        ∑ m ∈ labels, cell m ω :=
    candidate_integral_ae_bounded_resonance_le_sum (ν ω) X hX ((2 * k : ℝ) * M) e
      (candidate_ae_screened_pairedEuler_frequency_abs_le
        start (stop - start) W M s ω d k) (f ω) (hfi ω) (hf0 ω)
  have havg := integral_mono
    (candidate_integrable_screened_pairedEuler_nearInteger_mass
      start stop a (by omega) W M T B d k e)
    (integrable_finsetSum labels fun m _ => hci m) hpoint
  have hbound (m : ℤ) : (∫ ω, cell m ω ∂Problem520.μ) ≤ Q :=
    hcell k hk start stop a hJ hsa has W hW M hM hwindow T B d hT hTB hd e he m
  have hR : 0 ≤ R := (candidateCovarianceLocalKernelMass_nonneg T B d).trans
    (candidate_local_whiteKernel_mass_le hT hTB hd)
  have hQ : 0 ≤ Q := mul_nonneg (pow_nonneg hR _)
    (candidate_reflectedCellBound_nonneg C D start stop a k
      (by linarith) hM (by positivity))
  have hcard : (labels.card : ℝ) ≤ 4 * k * M + 2 := by
    have h := candidate_card_resonanceLabels_le 1 ((2 * k : ℝ) * M) e (by positivity) he
    simp only [Nat.cast_one, one_mul] at h
    dsimp only [labels]
    nlinarith
  apply havg.trans
  rw [integral_finsetSum _ (fun m _ => hci m)]
  calc
    _ ≤ ∑ _m ∈ labels, Q := Finset.sum_le_sum fun m _ => hbound m
    _ = (labels.card : ℝ) * Q := by simp
    _ ≤ (4 * k * M + 2) * Q := mul_le_mul_of_nonneg_right hcard hQ
    _ = _ := by dsimp only [Q]; ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyHalfMoment.lean.
section

open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144

private theorem graph_halfMoment_lower
    {y : ℕ} (hy : 1 < y) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G)
    {c C K : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hmean : c * K ≤ ∫ omega, harperRankinRestrictedGraphEnergy y a G omega ∂Problem520.μ)
    (hsecond : (∫ omega, harperRankinRestrictedGraphEnergy y a G omega ^ (2 : ℕ) ∂Problem520.μ)
      ≤ (C * K) ^ (2 : ℕ)) :
    (c ^ ((3 : ℝ) / 2) / C) * K ^ ((1 : ℝ) / 2) ≤
      ∫ omega, harperSquarefreeShiftedNormalizedEnergy y a omega ^ ((1 : ℝ) / 2) ∂Problem520.μ := by
  let R := harperRankinRestrictedGraphEnergy y a G
  let Z := harperSquarefreeShiftedNormalizedEnergy y a
  let d : ℝ := c ^ ((3 : ℝ) / 2) / C
  have hd : 0 < d := div_pos (Real.rpow_pos_of_pos hc _) hC
  have hRnonneg : ∀ omega, 0 ≤ R omega := harperRankinRestrictedGraphEnergy_nonneg hy a G
  have hRle : ∀ omega, R omega ≤ Z omega :=
    harperRankinRestrictedGraphEnergy_le_shiftedNormalized hy ha ha1 hG
  have hRint := integrable_harperRankinRestrictedGraphEnergy (y := y) a hG
  have hRsqInt := candidate_integrable_sq_rankinRestrictedGraphEnergy hy a hG
  have hRhalfInt :
      Integrable (fun omega => R omega ^ ((1 : Real) / 2)) Problem520.μ :=
    Problem520.integrable_rpow_of_integrable_nonneg
      hRint hRnonneg (by norm_num) (by norm_num)
  have hZhalfInt := integrable_harperSquarefreeShiftedNormalizedEnergy_half a hy ha
  have hbase :=
    integral_sq_pos_and_rpow_half_lower_of_restricted_first_second
      (nu := Problem520.μ) (Z := Z) (R := R)
      hRnonneg hRle hRint hRhalfInt hRsqInt
      hZhalfInt
      (mul_pos hc hK |>.trans_le hmean)
  let B : Real :=
    integral Problem520.μ (fun omega => R omega ^ (2 : Nat))
  have hD : 0 < C * K := mul_pos hC hK
  have hsqrt : Real.sqrt B <= C * K := by
    rw [Real.sqrt_le_iff]
    exact ⟨hD.le, by simpa only [B] using hsecond⟩
  have hcoeff : 0 <= d * K ^ ((1 : Real) / 2) :=
    mul_nonneg hd.le (Real.rpow_nonneg hK.le _)
  have hscale :
      (d * K ^ ((1 : Real) / 2)) * (C * K) =
        (c * K) ^ ((3 : Real) / 2) := by
    calc
      (d * K ^ ((1 : Real) / 2)) * (C * K) =
          c ^ ((3 : Real) / 2) *
            (K ^ ((1 : Real) / 2) * K) := by
        dsimp only [d]
        field_simp [hC.ne']
      _ = c ^ ((3 : Real) / 2) * K ^ ((3 : Real) / 2) := by
        congr 1
        calc
          K ^ ((1 : Real) / 2) * K =
              K ^ ((1 : Real) / 2) * K ^ (1 : Real) := by rw [Real.rpow_one]
          _ = K ^ ((1 : Real) / 2 + 1) :=
            (Real.rpow_add_of_nonneg hK.le (by norm_num) (by norm_num)).symm
          _ = K ^ ((3 : Real) / 2) := by norm_num
      _ = (c * K) ^ ((3 : Real) / 2) := by
        rw [Real.mul_rpow hc.le hK.le]
  have hnum :
      (c * K) ^ ((3 : Real) / 2) <=
        (integral Problem520.μ R) ^ ((3 : Real) / 2) := by
    exact Real.rpow_le_rpow (mul_nonneg hc.le hK.le)
      hmean (by norm_num)
  have hratio :
      d * K ^ ((1 : Real) / 2) <=
        (integral Problem520.μ R) ^ ((3 : Real) / 2) /
          Real.sqrt B := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by simpa only [B] using hbase.1))]
    calc
      (d * K ^ ((1 : Real) / 2)) * Real.sqrt B <=
          (d * K ^ ((1 : Real) / 2)) * (C * K) :=
        mul_le_mul_of_nonneg_left hsqrt hcoeff
      _ = (c * K) ^ ((3 : Real) / 2) := hscale
      _ <= (integral Problem520.μ R) ^ ((3 : Real) / 2) := hnum
  exact hratio.trans (by simpa only [B, Z, d] using hbase.2)

private theorem polynomial_half_coefficient
    {b D L : ℝ} (hb : 0 < b) (hD : 0 < D) (hL : 1 ≤ L) :
    (b ^ ((3 : ℝ) / 2) / D) / L ^ (38 : ℕ) ≤
      (b / L) ^ ((3 : ℝ) / 2) / (D * L ^ (36 : ℕ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hpow : L ^ ((3 : ℝ) / 2) ≤ L ^ (2 : ℕ) := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 : ℝ) / 2 ≤ (2 : ℝ))
  rw [Real.div_rpow hb.le hL0.le]
  have h := div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hb ((3 : ℝ) / 2)).le
    (Real.rpow_pos_of_pos hL0 ((3 : ℝ) / 2)) hpow
  calc
    _ = (b ^ ((3 : ℝ) / 2) / L ^ (2 : ℕ)) / (D * L ^ (36 : ℕ)) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (mul_nonneg hD.le (pow_nonneg hL0.le _))

private theorem exists_exp_rankin_polynomial_absorption
    {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    ∃ V : ℝ, 0 ≤ V ∧ Real.exp (-V) * M ≤ (d / (1 + 4 * V) ^ (38 : ℕ)) / 2 := by
  have hdecay : Tendsto (fun V : ℝ => (1 + 4 * V) ^ (38 : ℕ) * Real.exp (-V))
      atTop (nhds 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 38).comp
      (tendsto_atTop_add_const_left atTop (1 / 4 : ℝ) tendsto_id)
    have hscaled := h.const_mul ((4 : ℝ) ^ (38 : ℕ) * Real.exp (1 / 4))
    simp only [mul_zero, Function.comp_def, id_eq] at hscaled
    convert hscaled using 1
    funext V
    have hexp : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 + V)) = Real.exp (-V) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hbase : (1 + 4 * V) = 4 * (1 / 4 + V) := by ring
    rw [hbase, mul_pow, ← hexp]
    ring
  have hev := hdecay.eventually (gt_mem_nhds (div_pos hd (mul_pos (by norm_num : (0 : ℝ) < 2) hM)))
  obtain ⟨V, hV, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists
  refine ⟨V, hV, ?_⟩
  have hL : 0 < (1 + 4 * V) ^ (38 : ℕ) := pow_pos (by linarith) _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hL]
  have hsmall' := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hM)).mp hsmall
  nlinarith




theorem candidate_exists_rankinShiftedHalfMoment_polynomial :
    ∃ d > 0, ∀ V : ℝ, 0 ≤ V → ∃ Y : ℕ,
      HarperRankinShiftedHalfMomentLowerBound V (d / (1 + 4 * V) ^ (38 : ℕ)) Y := by
  obtain ⟨Jone, hone⟩ := candidate_exists_uniform_start_rankinLogBallotGraph_firstMoment
  obtain ⟨C, hC, Jtwo, htwo⟩ := candidate_exists_rankinLogBallotGraph_secondMoment_le_polynomial
  let start := max Jone Jtwo
  let b := candidateRankinNormalizerConstant * candidateRankinBallotConstant / 15
  let D := Real.sqrt (3 * C * (4 : ℝ) ^ start) * candidateRankinNormalizerRatioConstant ^ 36
  let d := b ^ ((3 : ℝ) / 2) / D
  have hb : 0 < b := div_pos
    (mul_pos candidateRankinNormalizerConstant_pos candidateRankinBallotConstant_pos) (by norm_num)
  have hD : 0 < D := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (pow_pos candidateRankinNormalizerRatioConstant_pos _)
  have hd : 0 < d := div_pos (Real.rpow_pos_of_pos hb _) hD
  refine ⟨d, hd, ?_⟩
  intro V hV
  obtain ⟨gapOne, hone⟩ := hone V hV
  obtain ⟨gapTwo, htwo⟩ := htwo V hV
  let gap := max gapOne gapTwo
  have hevent : ∀ᶠ y : ℕ in atTop,
      (d / (1 + 4 * V) ^ (38 : ℕ)) * harperInitialCriticalScale y ^ ((1 : ℝ) / 2) ≤
        ∫ omega, harperSquarefreeShiftedNormalizedEnergy y (4 * V / Real.log y) omega ^
          ((1 : ℝ) / 2) ∂Problem520.μ := by
    filter_upwards [candidate_eventually_energyGapSchedule_geometry start gap V hV] with y hy
    dsimp only at hy
    rcases hy with ⟨hy4, hn, hlow, hupp, habs, hsize, ha, ha1, hscale⟩
    let n := Problem520.harperEconomicalPathLength y (start + gap) 0
    let a := 4 * V / Real.log (y : ℝ)
    let G := harperRankinLogBallotGraph y start n a
    let K := harperInitialCriticalScale y
    let L := 1 + 4 * V
    have hL : 1 ≤ L := by dsimp only [L]; linarith
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hK : 0 < K := harperInitialCriticalScale_pos hy4
    have hG : MeasurableSet G := measurableSet_harperRankinLogBallotGraph y start n a
    have hyOne : Problem520.harperBlockEndpoint (start + n + gapOne) ≤ y :=
      (Problem520.monotone_harperBlockEndpoint
        (Nat.add_le_add_left (show gapOne ≤ gap from le_max_left _ _) (start + n))).trans hlow
    have hfirst : (b / L) * K ≤
        ∫ omega, harperRankinRestrictedGraphEnergy y a G omega ∂Problem520.μ := by
      have h := hone start n y (le_max_left _ _) hn hy4 hyOne hsize
      convert h using 1 <;> dsimp only [b, L, K, a, G] <;> field_simp
    have hsecond := htwo start n gap y (le_max_right _ _) hn (le_max_right _ _)
      hlow hupp hsize habs
    have hDsq : D ^ 2 = 3 * C * (4 : ℝ) ^ start * candidateRankinNormalizerRatioConstant ^ 72 := by
      dsimp only [D]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hupper : (∫ omega, harperRankinRestrictedGraphEnergy y a G omega ^ (2 : ℕ)
        ∂Problem520.μ) ≤ ((D * L ^ (36 : ℕ)) * K) ^ (2 : ℕ) := by
      calc
        _ ≤ C * (candidateRankinNormalizerRatioConstant * L) ^ 72 *
            (4 : ℝ) ^ start * (n : ℝ)⁻¹ := hsecond
        _ ≤ C * (candidateRankinNormalizerRatioConstant * L) ^ 72 *
            (4 : ℝ) ^ start * (3 * K ^ 2) := by
          apply mul_le_mul_of_nonneg_left (by simpa only [one_div] using hscale)
          exact mul_nonneg (mul_nonneg hC.le (pow_nonneg
            (mul_nonneg candidateRankinNormalizerRatioConstant_pos.le hLpos.le) _)) (by positivity)
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, hDsq]; ring
    have hbase := graph_halfMoment_lower (by omega : 1 < y) ha ha1 hG
      (div_pos hb hLpos) (mul_pos hD (pow_pos hLpos _)) hK hfirst hupper
    have hpoly := polynomial_half_coefficient hb hD hL
    exact (mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hK.le _)).trans hbase
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hevent
  exact ⟨Y, fun y hy _ => hY y hy⟩



theorem candidate_rankinShiftedHalfMomentLowerStatement_unconditional :
    HarperRankinShiftedHalfMomentLowerStatement := by
  obtain ⟨d, hd, hlower⟩ := candidate_exists_rankinShiftedHalfMoment_polynomial
  intro C hC
  obtain ⟨V, hV, habs⟩ := exists_exp_rankin_polynomial_absorption hd
    (Real.rpow_pos_of_pos hC ((3 : ℝ) / 4))
  obtain ⟨Y, hY⟩ := hlower V hV
  refine ⟨V, d / (1 + 4 * V) ^ (38 : ℕ), hV,
    div_pos hd (pow_pos (by linarith) _), habs, Y, hY⟩





theorem candidate_exists_squarefreeCoefficientCriticalEnergy_fixedProbability :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y : ℕ,
      Y ≤ y → delta ≤ Problem520.μ.real
        (halfMomentLargeEvent (harperSquarefreeCoefficientNormalizedEnergy y)
          (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) :=
  exists_harperSquarefreeCoefficientCriticalEnergy_fixedProbability_of_rankinShifted
    candidate_rankinShiftedHalfMomentLowerStatement_unconditional

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearRowMoment.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateEulerBandNearRowEnvelope (start stop a : ℕ) (W M T B d : ℝ)
    (k N : ℕ) (ω : Problem520.Omega) : ℝ :=
  ∫ z, candidateRowProduct (candidateEulerBandRowWeight
      (Problem520.harperBlockEndpoint stop) ω T B) z *
      ‖candidateRowFourierSum N (-(2 * Real.pi)) (candidateRowPowerFrequency Prod.snd z)‖
    ∂candidateRowPowerMeasure
      (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
        (candidateRowPairDomain (candidateCovarianceScreenedHeightSet
          start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω) d)) k

theorem candidate_integrable_nearRowEnvelope (start stop a : ℕ) (hst : start ≤ stop)
    (W M T B d : ℝ) (k N : ℕ) :
    Integrable (candidateEulerBandNearRowEnvelope start stop a W M T B d k N) Problem520.μ :=
  candidate_integrable_screened_pairedEuler_frequency_weight start stop a hst W M T B d k
    (fun x => ‖candidateRowFourierSum N (-(2 * Real.pi)) x‖)

theorem candidate_nearRowEnvelope_nonneg (start stop a : ℕ) (W M T B d : ℝ)
    (k N : ℕ) (ω : Problem520.Omega) :
    0 ≤ candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω := by
  apply integral_nonneg
  intro z
  dsimp only [candidateRowProduct, candidateEulerBandRowWeight]
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun _ _ => by positivity)) (norm_nonneg _)


theorem candidate_reflectedCellBound_affine (C D : ℝ) (start stop a k : ℕ)
    (W M η e : ℝ) :
    candidateCovarianceReflectedCellBound C D start stop a k W M (e + η) =
      candidateCovarianceReflectedCellBound C D start stop a k W M η +
        e * (candidateCovarianceReflectedCellBound C D start stop a k W M 1 -
          candidateCovarianceReflectedCellBound C D start stop a k W M 0) := by
  dsimp only [candidateCovarianceReflectedCellBound]
  ring





theorem candidate_exists_nearRowEnvelope_moment_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ k : ℕ, 1 ≤ k → ∀ start stop a : ℕ, J ≤ start → start < a → a ≤ stop →
    ∀ W : ℝ, 1 ≤ W → ∀ M : ℝ, 0 ≤ M →
      M ≤ candidateCovarianceHeightWindow start / 2 →
    ∀ T B d : ℝ, 0 < T → T ≤ B → 0 ≤ d → ∀ N : ℕ,
    (∫ ω, candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω ∂Problem520.μ) ≤
      (4 * k * M + 2) *
        (2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T) ^ (2 * k) *
        (((N : ℝ) + 1) * candidateCovarianceReflectedCellBound C D start stop a k W M (2 * k * d) +
          ((1 + (harmonic N : ℝ)) / 2) *
            (candidateCovarianceReflectedCellBound C D start stop a k W M 1 -
              candidateCovarianceReflectedCellBound C D start stop a k W M 0)) := by
  obtain ⟨C, D, hC, hD, J, hmass⟩ := candidate_exists_screened_pairedEuler_nearInteger_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro k hk start stop a hJ hsa has W hW M hM hwindow T B d hT hTB hd N
  let Y := Problem520.harperBlockEndpoint stop
  let s := Finset.Icc (a - start) (stop - start)
  let ν (ω : Problem520.Omega) := candidateRowPowerMeasure
    (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
      (candidateRowPairDomain (candidateCovarianceScreenedHeightSet
        start (stop - start) W M s ω) d)) k
  let f (ω : Problem520.Omega) := candidateRowProduct (k := k) (candidateEulerBandRowWeight Y ω T B)
  let X := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) => candidateRowPowerFrequency Prod.snd z
  let mass (e : ℝ) (ω : Problem520.Omega) :=
    ∫ z in {z | candidateIntegerDistance (X z) ≤ e}, f ω z ∂ν ω
  let Q := (4 * k * M + 2) *
    (2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T) ^ (2 * k)
  let V := candidateCovarianceReflectedCellBound C D start stop a k W M
  let η := 2 * k * d
  let width := fun j : ℕ => 1 / (2 * ((j + 1 : ℕ) : ℝ))
  have hX : Measurable X := by unfold X candidateRowPowerFrequency; fun_prop
  have hfi (ω : Problem520.Omega) : Integrable (f ω) (ν ω) :=
    candidate_integrable_screened_pairedEuler_rowProduct Y ω start (stop - start) W M s d k hT hTB
  have hf0 (ω : Problem520.Omega) (z) : 0 ≤ f ω z := by
    dsimp only [f, candidateRowProduct, candidateEulerBandRowWeight]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hmi (e : ℝ) : Integrable (mass e) Problem520.μ :=
    candidate_integrable_screened_pairedEuler_nearInteger_mass start stop a (by omega) W M T B d k e
  have hfull (ω : Problem520.Omega) : (∫ z, f ω z ∂ν ω) = mass (1 / 2) ω := by
    have he : {z | candidateIntegerDistance (X z) ≤ 1 / 2} = Set.univ := by
      ext z
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact candidateIntegerDistance_le_half (X z)
    dsimp only [mass]
    rw [he, Measure.restrict_univ]
  have hpoint (ω : Problem520.Omega) :
      candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω ≤
        mass (1 / 2) ω + ∑ j ∈ range N, mass (width j) ω := by
    have h := candidate_integral_rowFourierSum_le_resonance_layers
      (ν ω) N X hX (f ω) (hfi ω) (hf0 ω)
    rw [hfull] at h
    exact h
  have havg := integral_mono
    (candidate_integrable_nearRowEnvelope start stop a (by omega) W M T B d k N)
    ((hmi (1 / 2)).add (integrable_finsetSum _ fun j _ => hmi (width j))) hpoint
  simp only [Pi.add_apply] at havg
  rw [integral_add (hmi (1 / 2)) (integrable_finsetSum _ fun j _ => hmi (width j)),
    integral_finsetSum _ (fun j _ => hmi (width j))] at havg
  have hb (e : ℝ) (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) :
      (∫ ω, mass e ω ∂Problem520.μ) ≤ Q * (V η + e * (V 1 - V 0)) := by
    have h := hmass k hk start stop a hJ hsa has W hW M hM hwindow T B d hT hTB hd e he hehalf
    rw [candidate_reflectedCellBound_affine] at h
    exact h
  have hwidth (j : ℕ) : 0 ≤ width j ∧ width j ≤ 1 / 2 := by
    dsimp only [width]
    constructor
    · positivity
    · apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      linarith
  have hs := Finset.sum_le_sum (s := range N) (fun j _ => hb (width j) (hwidth j).1 (hwidth j).2)
  apply havg.trans ((add_le_add (hb (1 / 2) (by norm_num) le_rfl) hs).trans_eq ?_)
  change Q * (V η + (1 / 2) * (V 1 - V 0)) +
    (∑ j ∈ range N, Q * (V η + width j * (V 1 - V 0))) =
      Q * (((N : ℝ) + 1) * V η + ((1 + (harmonic N : ℝ)) / 2) * (V 1 - V 0))
  have he (j : ℕ) : Q * (V η + width j * (V 1 - V 0)) =
      Q * V η + (Q * (V 1 - V 0) / 2) * (((j + 1 : ℕ) : ℝ)⁻¹) := by
    dsimp only [width]
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyLowerEvent.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144







theorem candidate_halfMomentLargeEvent_subset_prefixEnergy
    {y : ℕ} (hy : 4 ≤ y) {c : ℝ} (hc : 0 ≤ c) :
    halfMomentLargeEvent (harperSquarefreeCoefficientNormalizedEnergy y)
      (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2)) ⊆
        {ω | (c ^ 2 / (8 * Real.pi)) * Real.log (y : ℝ) *
          harperInitialCriticalScale y ≤ harperSquarefreeCoefficientPrefixEnergy y ω} := by
  intro ω hω
  let K := harperInitialCriticalScale y
  let E := harperSquarefreeCoefficientPrefixEnergy y ω
  let Z := harperSquarefreeCoefficientNormalizedEnergy y ω
  have hK : 0 ≤ K := (harperInitialCriticalScale_pos hy).le
  have hZ : 0 ≤ Z := harperSquarefreeCoefficientNormalizedEnergy_nonneg (by omega) ω
  change c * K ^ ((1 : ℝ) / 2) / 2 ≤ Z ^ ((1 : ℝ) / 2) at hω
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hω
  have hs : (c * Real.sqrt K / 2) ^ 2 ≤ (Real.sqrt Z) ^ 2 :=
    (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg Z)).mpr hω
  rw [div_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hZ] at hs
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  change c ^ 2 * K / (2 : ℝ) ^ 2 ≤ (2 * Real.pi) * E / Real.log (y : ℝ) at hs
  have hm := (le_div_iff₀ hlog).mp hs
  have hraw : (c ^ 2 * K / (2 : ℝ) ^ 2 * Real.log (y : ℝ)) / (2 * Real.pi) ≤ E :=
    (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)).mpr
      (by simpa only [mul_comm E] using hm)
  change (c ^ 2 / (8 * Real.pi)) * Real.log (y : ℝ) * K ≤ E
  convert hraw using 1 <;> ring



theorem candidate_exists_squarefree_prefix_energy_lower_probability :
    ∃ delta : ℝ, 0 < delta ∧ ∃ d : ℝ, 0 < d ∧ ∃ Y : ℕ, 4 ≤ Y ∧
      ∀ y : ℕ, Y ≤ y → delta ≤ mu.real
        {ω | d * Real.log (y : ℝ) * harperInitialCriticalScale y ≤
          harperSquarefreeCoefficientPrefixEnergy y ω} := by
  obtain ⟨delta, hdelta, c, hc, Y, hY⟩ :=
    candidate_exists_squarefreeCoefficientCriticalEnergy_fixedProbability
  refine ⟨delta, hdelta, c ^ 2 / (8 * Real.pi),
    div_pos (sq_pos_of_pos hc) (mul_pos (by norm_num) Real.pi_pos),
    max Y 4, le_max_right _ _, ?_⟩
  intro y hy
  have hy4 : 4 ≤ y := (le_max_right Y 4).trans hy
  have hbase := hY y ((le_max_left Y 4).trans hy)
  change delta ≤ mu.real
    (halfMomentLargeEvent (harperSquarefreeCoefficientNormalizedEnergy y)
      (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) at hbase
  exact hbase.trans (measureReal_mono
    (candidate_halfMomentLargeEvent_subset_prefixEnergy hy4 hc.le))




theorem candidate_exists_squarefree_prefix_energy_lower_probability_cylinder :
    ∃ delta : ℝ, 0 < delta ∧ ∃ d : ℝ, 0 < d ∧ ∃ Y : ℕ, 4 ≤ Y ∧
      ∀ (s : Finset ℕ) (η : s → Bool) (y : ℕ), Y ≤ y →
        delta ≤ (candidateCylinderLaw s η).real
          {ω | (d * Real.log (y : ℝ) * harperInitialCriticalScale y) /
            (49 : ℝ) ^ s.card ≤ harperSquarefreeCoefficientPrefixEnergy y ω} := by
  obtain ⟨delta, hdelta, d, hd, Y, hY4, hY⟩ :=
    candidate_exists_squarefree_prefix_energy_lower_probability
  refine ⟨delta, hdelta, d, hd, Y, hY4, ?_⟩
  intro s η y hy
  exact (hY y hy).trans
    (candidate_squarefree_prefix_energy_cylinder_probability_ge s η
      (by omega : 1 ≤ y) (d * Real.log (y : ℝ) * harperInitialCriticalScale y))

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearNumerical.lean.
section

open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceScheduledNearBudget (C D : ℝ) (J : ℕ) (β T : ℝ) (N : ℕ) : ℝ :=
  let k := candidateCovarianceScheduleOrder T
  let M := (candidateCovarianceScheduleHeight T : ℝ)
  let d := candidateCovarianceScheduleWidth T
  let V := candidateCovarianceReflectedCellBound C D
    (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
    (candidateCovarianceScheduleStrong J T) k (Real.log T) M
  (4 * k * M + 2) *
    (2 * (Real.log ((β * T) / T) + 2) * Real.log (1 + T * d) / T) ^ (2 * k) *
    (((N : ℝ) + 1) * V (2 * k * d) + ((1 + (harmonic N : ℝ)) / 2) * (V 1 - V 0))



theorem candidate_eventually_covarianceSchedule_near_scalars (J : ℕ) (β G : ℝ)
    (hβ : 1 ≤ β) (hG : 0 < G) :
    ∀ᶠ T : ℝ in atTop,
      let q := Real.log T
      let k := candidateCovarianceScheduleOrder T
      let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
      let L := Real.log (candidateEulerTopCutoff T : ℝ)
      let M := (candidateCovarianceScheduleHeight T : ℝ)
      let δ := Problem520.invLog (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStrong J T - 1))
      let U := A * M + 3 * Real.log (1 + L * M)
      let R := 2 * (Real.log ((β * T) / T) + 2) *
        Real.log (1 + T * candidateCovarianceScheduleWidth T) / T
      2 ≤ q ∧ 1 ≤ T ∧ 1 ≤ k ∧ 2 * (k : ℝ) ≤ q ∧
      0 ≤ U ∧ U ≤ q ^ 5 ∧ 0 ≤ R ∧ R * L ≤ q ^ 2 ∧
      4 * k * M + 2 ≤ q ^ 4 ∧ M ≤ q ^ 3 ∧
      0 ≤ 2 * (2 * k - 1 : ℕ) * (A + 2 / δ) ∧
      2 * (2 * k - 1 : ℕ) * (A + 2 / δ) ≤ q ^ 3 * Real.sqrt T ∧
      2 * k * candidateCovarianceScheduleWidth T ≤ q ^ 2 * T ^ (-(3 : ℝ) / 4) ∧
      ∀ N : ℕ, (N : ℝ) ≤ G * T →
        (N : ℝ) + 1 ≤ q * T ∧ (1 + (harmonic N : ℝ)) / 2 ≤ q ^ 2 := by
  let P : ℝ := 2 ^ J
  have hP : 0 < P := by positivity
  filter_upwards [candidate_eventually_covarianceSchedule_scalar_bounds J,
    candidate_eventually_covarianceSchedule_small_order,
    candidate_eventually_covarianceSchedule_strong_scale J,
    Real.tendsto_log_atTop.eventually_ge_atTop 10,
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * P + 9),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * (Real.log β + 2)),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (P + 2 * Real.sqrt P)),
    Real.tendsto_log_atTop.eventually_ge_atTop (G + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 + Real.log G),
    eventually_ge_atTop (2 : ℝ)] with T hs hk hδ hq10 hqP hqβ hqδ hqG hqlogG hT2
  dsimp only at hs ⊢
  let q := Real.log T
  let k := candidateCovarianceScheduleOrder T
  let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
  let L := Real.log (candidateEulerTopCutoff T : ℝ)
  let M := (candidateCovarianceScheduleHeight T : ℝ)
  let δ := Problem520.invLog (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStrong J T - 1))
  let U := A * M + 3 * Real.log (1 + L * M)
  let R := 2 * (Real.log ((β * T) / T) + 2) * Real.log (1 + T * candidateCovarianceScheduleWidth T) / T
  rcases hs with ⟨hq1, hT, hA0, hL0, hM0, hA, hL, hM, hh, hpow, hMT, hlogT, hlogL, hU⟩
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hq1' : 1 ≤ q := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk2 : 2 * (k : ℝ) ≤ q := by dsimp [k, q]; linarith [hk.2.1]
  have hMn : 0 ≤ M := hM0
  have hAn : 0 ≤ A := hA0
  have hLn : 0 ≤ L := hL0
  have hUn : 0 ≤ U := by
    dsimp [U]; exact add_nonneg (mul_nonneg hAn hMn)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith)))
  have hUU : U ≤ q ^ 5 := by
    have hu' : U ≤ (4 * P + 9) * q ^ 4 := by
      apply le_trans (b := A * (2 * M) + 3 * Real.log (1 + L * (2 * M))) _ hU
      dsimp only [U]
      gcongr <;> linarith
    exact hu'.trans (by nlinarith [mul_le_mul_of_nonneg_right hqP (pow_nonneg hq0.le 4)])
  have hM3 : M ≤ q ^ 3 := by nlinarith only [hM, hq, mul_nonneg (sq_nonneg q) (show 0 ≤ q - 2 by linarith)]
  have hlabel : 4 * k * M + 2 ≤ q ^ 4 := by
    have hm := mul_le_mul hk.2.1 hM hMn (show 0 ≤ q by positivity)
    change 4 * (k : ℝ) * M ≤ q * (2 * q ^ 2) at hm
    have hq3 : 3 ≤ q := by dsimp [q]; linarith only [hq10]
    have hc : 2 ≤ q ^ 3 := hq.trans (by simpa using pow_le_pow_right₀ hq1' (by norm_num : 1 ≤ 3))
    nlinarith only [hm, hc, mul_nonneg (pow_nonneg hq0.le 3) (show 0 ≤ q - 3 by linarith only [hq3])]
  have hqT : q ≤ Real.sqrt T := by
    apply (Real.le_sqrt hq0.le hT.le).mpr
    have hm : q ^ 2 ≤ M := (candidate_covarianceSchedule_height_bounds T).1
    linarith
  have hAs : A + 2 / δ ≤ (P + 2 * Real.sqrt P) * q * Real.sqrt T := by
    have ha' : A ≤ P * q * Real.sqrt T :=
      hA.trans (by nlinarith only [mul_le_mul_of_nonneg_left hqT (show 0 ≤ P * q by positivity)])
    change 1 / δ ≤ Real.sqrt P * q * Real.sqrt T at hδ
    calc
      A + 2 / δ = A + 2 * (1 / δ) := by ring
      _ ≤ P * q * Real.sqrt T + 2 * (Real.sqrt P * q * Real.sqrt T) :=
        (add_le_add) ha' (mul_le_mul_of_nonneg_left hδ (by norm_num))
      _ = _ := by ring
  have hδ0 : 0 < δ := by
    dsimp only [δ, Problem520.invLog]
    exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint _))
  have hslope0 : 0 ≤ 2 * (2 * k - 1 : ℕ) * (A + 2 / δ) := by positivity
  have hslope : 2 * (2 * k - 1 : ℕ) * (A + 2 / δ) ≤ q ^ 3 * Real.sqrt T := by
    have hn : ((2 * k - 1 : ℕ) : ℝ) ≤ q := by
      exact (Nat.cast_le.mpr (Nat.sub_le (2 * k) 1)).trans (by simpa using hk2)
    calc
      _ ≤ 2 * q * ((P + 2 * Real.sqrt P) * q * Real.sqrt T) := by gcongr
      _ ≤ q ^ 3 * Real.sqrt T := by
        have h := mul_le_mul_of_nonneg_right hqδ (show 0 ≤ q ^ 2 * Real.sqrt T by positivity)
        nlinarith only [h]
  have hd0 : 0 ≤ candidateCovarianceScheduleWidth T := (Real.rpow_pos_of_pos hT _).le
  have hd1 : candidateCovarianceScheduleWidth T ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hlogR0 : 0 ≤ Real.log (1 + T * candidateCovarianceScheduleWidth T) :=
    Real.log_nonneg (by nlinarith only [mul_nonneg hT.le hd0])
  have hlogR : Real.log (1 + T * candidateCovarianceScheduleWidth T) ≤ 2 * q := by
    have hb : Real.log (1 + T * candidateCovarianceScheduleWidth T) ≤ Real.log (2 * T) :=
      Real.log_le_log (by positivity) (by nlinarith only [hd1, hT2, mul_le_mul_of_nonneg_left hd1 hT.le])
    rw [Real.log_mul (by norm_num) hT.ne'] at hb
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT2
    dsimp [q]; linarith
  have hβ0 : 0 ≤ Real.log β + 2 := by have := Real.log_nonneg hβ; linarith
  have he : (β * T) / T = β := mul_div_cancel_right₀ β hT.ne'
  have hR0 : 0 ≤ R := by dsimp [R]; rw [he]; positivity
  have hRL : R * L ≤ q ^ 2 := by
    calc
      _ ≤ R * T := mul_le_mul_of_nonneg_left hL hR0
      _ = 2 * (Real.log β + 2) * Real.log (1 + T * candidateCovarianceScheduleWidth T) := by
        dsimp only [R]; rw [he]; field_simp
      _ ≤ 4 * (Real.log β + 2) * q := by nlinarith only [mul_le_mul_of_nonneg_left hlogR hβ0]
      _ ≤ q ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hqβ hq0.le]
  refine ⟨hq, by linarith, hk.1, hk2, hUn, hUU, hR0, hRL, hlabel, hM3,
    hslope0, hslope, ?_, ?_⟩
  · change 2 * (k : ℝ) * T ^ (-(3 : ℝ) / 4) ≤ q ^ 2 * T ^ (-(3 : ℝ) / 4)
    have hkk : 2 * (k : ℝ) ≤ q ^ 2 := by nlinarith only [hk2, hq, sq_nonneg (q - 1)]
    exact mul_le_mul_of_nonneg_right hkk (Real.rpow_nonneg hT.le _)
  · intro N hN
    have hN1 : (N : ℝ) + 1 ≤ q * T := by
      have hg := mul_le_mul_of_nonneg_right hqG hT.le
      nlinarith only [hg, hN, hT2]
    refine ⟨hN1, ?_⟩
    by_cases hN0 : N = 0
    · simp only [hN0, harmonic_zero, Rat.cast_zero, add_zero]
      nlinarith only [hq, sq_nonneg (q - 1)]
    have hlogN : Real.log (N : ℝ) ≤ Real.log G + q := by
      have he := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)) hN
      rw [Real.log_mul hG.ne' hT.ne'] at he
      exact he
    have hhar := harmonic_le_one_add_log N
    have hb : (harmonic N : ℝ) ≤ 1 + Real.log G + q := by linarith only [hhar, hlogN]
    nlinarith only [hb, hqlogG, hq, sq_nonneg (q - 1)]

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearRowControl.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section




theorem candidate_retained_near_row_power_sum_le
    (start stop a : ℕ) (ω : Problem520.Omega) (W M d u v : ℝ)
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (N k : ℕ)
    (S : Set ℝ) (hS : S ⊆ candidateCovarianceScreenedHeightSet
      start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω) :
    (∑ j ∈ range N, ‖∫ z, candidateEulerAngularApprox
        (Problem520.harperBlockEndpoint stop) 0 ω z.1 *
      starRingEnd ℂ (candidateEulerAngularApprox (Problem520.harperBlockEndpoint stop) 0 ω z.2) *
      candidateCovariancePhase (u * z.1 - (v + j * (2 * Real.pi)) * z.2) *
      candidateCovarianceWhiteKernel T B (z.1 - z.2)
      ∂(((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
        (candidateRowPairDomain S d))‖ ^ (2 * k)) ≤
      candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω := by
  let Y := Problem520.harperBlockEndpoint stop
  let Sf := candidateCovarianceScreenedHeightSet start (stop - start) W M
    (Finset.Icc (a - start) (stop - start)) ω
  let ν₀ := (volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))
  let ν := candidateRowPowerMeasure (ν₀.restrict (candidateRowPairDomain S d)) k
  let νf := candidateRowPowerMeasure (ν₀.restrict (candidateRowPairDomain Sf d)) k
  let f := candidateRowProduct (k := k) (candidateEulerBandRowWeight Y ω T B)
  let X := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) =>
    candidateRowPowerFrequency Prod.snd z
  have hmeasure : ν ≤ νf := by
    dsimp only [ν, νf]
    rw [candidate_rowPowerMeasure_restrict, candidate_rowPowerMeasure_restrict]
    apply Measure.restrict_mono _ le_rfl
    intro z hz
    constructor
    · intro i hi
      exact ⟨hS (hz.1 i hi).1, hS (hz.1 i hi).2.1, (hz.1 i hi).2.2⟩
    · intro i hi
      exact ⟨hS (hz.2 i hi).1, hS (hz.2 i hi).2.1, (hz.2 i hi).2.2⟩
  have hX : Measurable X := by unfold X candidateRowPowerFrequency; fun_prop
  have hfi : Integrable f νf :=
    candidate_integrable_screened_pairedEuler_rowProduct Y ω start (stop - start) W M
      (Finset.Icc (a - start) (stop - start)) d k hT hTB
  have hwi := candidate_integrable_mul_rowFourierSum_norm νf N X hX f hfi
  have hn (z) : 0 ≤ f z * ‖candidateRowFourierSum N (-(2 * Real.pi)) (X z)‖ := by
    dsimp only [f, candidateRowProduct, candidateEulerBandRowWeight]
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)) (norm_nonneg _)
  have h := candidate_eulerBand_restricted_row_power_sum_le Y ω M u v
    (2 * Real.pi) hT hTB (candidateRowPairDomain S d) N k
  exact h.trans (integral_mono_measure hmeasure (ae_of_all _ hn) hwi)




theorem candidate_nearRowEnvelope_cylinder_markov_le (s : Finset ℕ) (η : s → Bool)
    (start stop a : ℕ) (hst : start ≤ stop) (W M T B d : ℝ) (k N : ℕ) (R : ℝ) :
    R * (candidateCylinderLaw s η).real
      {ω | R ≤ candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω} ≤
        (∫ ω, candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω ∂Problem520.μ) /
          Problem520.μ.real (candidateCylinder s η) := by
  have hi := candidateCylinderLaw_integral_nonneg_le s η
    (candidate_integrable_nearRowEnvelope start stop a hst W M T B d k N)
    (candidate_nearRowEnvelope_nonneg start stop a W M T B d k N)
  exact (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (candidate_nearRowEnvelope_nonneg start stop a W M T B d k N)) hi.1 R).trans hi.2

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianVarianceLower.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144



theorem candidate_eventually_exponential_prefix_geometry
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ T : ℝ in atTop,
      let y := ⌊Real.exp (c * T)⌋₊
      4 ≤ y ∧ c * T / 2 ≤ Real.log (y : ℝ) ∧ Real.log (y : ℝ) ≤ c * T ∧
        (1 + Real.log T) ^ (-(1 : ℝ) / 2) ≤ harperInitialCriticalScale y := by
  have hexp := tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc))
  filter_upwards [hexp.eventually_ge_atTop 4,
    (tendsto_id.const_mul_atTop hc).eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℝ)] with T hy hcT hT
  dsimp only
  dsimp only [Function.comp_def, id_eq] at hy hcT
  have hround := candidate_log_floor_exp_error (by linarith : 0 ≤ c * T)
  have hyR : (1 : ℝ) ≤ (⌊Real.exp (c * T)⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊Real.exp (c * T)⌋₊)
  have hinv : (⌊Real.exp (c * T)⌋₊ : ℝ)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one hyR
  have hlow : c * T / 2 ≤ Real.log (⌊Real.exp (c * T)⌋₊ : ℝ) := by linarith [hround.2]
  have hupp : Real.log (⌊Real.exp (c * T)⌋₊ : ℝ) ≤ c * T := by linarith [hround.1]
  refine ⟨hy, hlow, hupp, ?_⟩
  have hlogpos : 0 < Real.log (⌊Real.exp (c * T)⌋₊ : ℝ) := by linarith
  have hlogle : Real.log (Real.log (⌊Real.exp (c * T)⌋₊ : ℝ)) ≤ Real.log T := by
    exact Real.log_le_log hlogpos (hupp.trans (by nlinarith))
  unfold harperInitialCriticalScale Problem520.logLogNat
  exact Real.rpow_le_rpow_of_nonpos
    (Problem520.one_add_logLogNat_pos_of_four_le hy) (by linarith) (by norm_num)




theorem candidate_squarefree_white_variance_ge_log_scale
    {N y : ℕ} (ω : Omega) (u : Fin N → ℝ) {T α β d : ℝ} (s : Finset ℕ)
    (hT1 : 1 ≤ T) (hα : 1 < α) (hαβ : α ≤ β) (hd : 0 ≤ d) (hy : 1 ≤ y)
    (hlow : (α - 1) * T / 2 ≤ Real.log (y : ℝ))
    (hupp : Real.log (y : ℝ) ≤ (α - 1) * T)
    (hscale : (1 + Real.log T) ^ (-(1 : ℝ) / 2) ≤ harperInitialCriticalScale y)
    (hpoints : ∀ i, u i ∈ Icc (α * T) (β * T))
    (henergy : d * Real.log (y : ℝ) * harperInitialCriticalScale y / (49 : ℝ) ^ s.card ≤
      harperSquarefreeCoefficientPrefixEnergy y ω) (i : Fin N) :
    (d * (α - 1) / (2 * β * (49 : ℝ) ^ s.card)) *
      (1 + Real.log T) ^ (-(1 : ℝ) / 2) ≤
        candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u T i i := by
  have hβ : 0 < β := by linarith
  have hT : 0 < T := by linarith
  have hg : 0 ≤ (1 + Real.log T) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg
    (by linarith [Real.log_nonneg hT1]) _
  have hnum : (d * ((α - 1) * T / 2) *
      (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / (49 : ℝ) ^ s.card ≤
      harperSquarefreeCoefficientPrefixEnergy y ω := by
    apply le_trans _ henergy
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlow hd) hscale hg
      (mul_nonneg hd (Real.log_nonneg (by exact_mod_cast hy)))
  have hv := candidate_squarefree_white_variance_ge_coefficient_energy ω u hT hy
    (fun j => by have := (hpoints j).1; linarith) (fun j => (hpoints j).2) i
  calc
    _ = ((d * ((α - 1) * T / 2) *
        (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / (49 : ℝ) ^ s.card) / (β * T) := by
      field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right hnum (mul_pos hβ hT).le).trans hv



theorem candidate_exists_squarefree_white_variance_lower_probability :
    ∃ delta : ℝ, 0 < delta ∧ ∀ α β : ℝ, 1 < α → α ≤ 2 → α ≤ β →
      ∀ (s : Finset ℕ) (η : s → Bool), ∃ v > 0,
        ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, ∀ u : Fin N → ℝ,
          (∀ i, u i ∈ Icc (α * T) (β * T)) →
          delta ≤ (candidateCylinderLaw s η).real
            {ω | ∀ i, v * (1 + Real.log T) ^ (-(1 : ℝ) / 2) ≤
              candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u T i i} := by
  obtain ⟨delta, hdelta, d, hd, Y, hY4, henergy⟩ :=
    candidate_exists_squarefree_prefix_energy_lower_probability_cylinder
  refine ⟨delta, hdelta, ?_⟩
  intro α β hα hα2 hαβ s η
  have hβ : 0 < β := by linarith
  refine ⟨d * (α - 1) / (2 * β * (49 : ℝ) ^ s.card),
    div_pos (mul_pos hd (by linarith)) (by positivity), ?_⟩
  have hc : 0 < α - 1 := by linarith
  have hcut := tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc))
  filter_upwards [hcut.eventually_ge_atTop Y,
    candidate_eventually_exponential_prefix_geometry hc (by linarith),
    eventually_ge_atTop (1 : ℝ)] with T hY hgeom hT
  dsimp only [Function.comp_def, id_eq] at hY
  rcases hgeom with ⟨hy, hlow, hupp, hscale⟩
  intro N u hpoints
  apply (henergy s η _ hY).trans
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω i
  exact candidate_squarefree_white_variance_ge_log_scale ω u s hT hα hαβ hd.le
    (by omega) hlow hupp hscale hpoints hω i

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearBudget.lean.
section

open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section

private theorem pow_scale {q : ℝ} (hq : 1 ≤ q) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    q ^ n ≤ q ^ (n * k) := pow_le_pow_right₀ hq (by simpa using Nat.mul_le_mul_left n hk)




theorem candidate_eventually_scheduledNearBudget_le (C D : ℝ) (hC : 0 ≤ C)
    (J : ℕ) (β G : ℝ) (hβ : 1 ≤ β) (hG : 0 < G) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * T →
      let q := Real.log T
      let k := candidateCovarianceScheduleOrder T
      candidateCovarianceScheduledNearBudget C D J β T N ≤
        T * q ^ (122 * k) / q ^ (2012 * k) +
        T * candidateCovarianceScheduleWidth T * Real.sqrt T * q ^ (127 * k) +
        Real.sqrt T * q ^ (126 * k) := by
  filter_upwards [candidate_eventually_covarianceSchedule_near_scalars J β G hβ hG,
    candidate_eventually_covarianceSchedule_gapMomentFactor_le C D hC J,
    Real.tendsto_log_atTop.eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / Real.log 3)] with T hs hgap hq4 hqlog
  intro N hN
  let q := Real.log T
  let k := candidateCovarianceScheduleOrder T
  let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
  let L := Real.log (candidateEulerTopCutoff T : ℝ)
  let M := (candidateCovarianceScheduleHeight T : ℝ)
  let δ := Problem520.invLog (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStrong J T - 1))
  let U := A * M + 3 * Real.log (1 + L * M)
  let R := 2 * (Real.log ((β * T) / T) + 2) * Real.log (1 + T * candidateCovarianceScheduleWidth T) / T
  let S := 2 * (2 * k - 1 : ℕ) * (A + 2 / δ)
  let P := (4 * k * M + 2) * (R * L) ^ (2 * k) *
    (2 : ℝ) ^ (2 * k) * (Nat.factorial (2 * k) : ℝ) * (4 : ℝ) ^ (2 * k) *
    candidateCovarianceGapMomentFactor C D (candidateCovarianceScheduleStart J T) (2 * k) *
    (1 / Real.log 3) * q ^ (12 * (2 * k - 1)) * M
  rcases hs with ⟨hq2, hT1, hk1, hk2, hU0, hU, hR0, hRL, hlabel, hM, hS0, hS, hη, hNs⟩
  rcases hNs N hN with ⟨hNN, hhar⟩
  have hq1 : 1 ≤ q := by dsimp [q]; linarith only [hq2]
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hLn : 0 ≤ L := zero_le_one.trans (Problem520.one_le_log_harperBlockEndpoint _)
  have hMn : 0 ≤ M := Nat.cast_nonneg _
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd : 0 ≤ candidateCovarianceScheduleWidth T := (Real.rpow_pos_of_pos hT _).le
  have hGP : 0 ≤ candidateCovarianceGapMomentFactor C D
      (candidateCovarianceScheduleStart J T) (2 * k) := by
    unfold candidateCovarianceGapMomentFactor
    positivity
  have hP0 : 0 ≤ P := by dsimp only [P]; positivity
  have hRLp : (R * L) ^ (2 * k) ≤ q ^ (4 * k) := by
    calc
      _ ≤ (q ^ 2) ^ (2 * k) := pow_le_pow_left₀ (mul_nonneg hR0 hLn) hRL _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hfac : (Nat.factorial (2 * k) : ℝ) ≤ q ^ (2 * k) := by
    calc
      _ ≤ (((2 * k : ℕ) : ℝ)) ^ (2 * k) := by exact_mod_cast Nat.factorial_le_pow (2 * k)
      _ ≤ q ^ (2 * k) := pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa using hk2) _
  have htwo : (2 : ℝ) ^ (2 * k) ≤ q ^ (2 * k) := pow_le_pow_left₀ (by norm_num) hq2 _
  have hfour : (4 : ℝ) ^ (2 * k) ≤ q ^ (2 * k) := pow_le_pow_left₀ (by norm_num) hq4 _
  have hlog : 1 / Real.log 3 ≤ q ^ k := hqlog.trans (by simpa using pow_scale hq1 hk1 1)
  have hW : q ^ (12 * (2 * k - 1)) ≤ q ^ (24 * k) :=
    pow_le_pow_right₀ hq1 (by omega)
  have hlabel' : 4 * k * M + 2 ≤ q ^ (4 * k) := hlabel.trans (pow_scale hq1 hk1 4)
  have hM' : M ≤ q ^ (3 * k) := hM.trans (pow_scale hq1 hk1 3)
  have hPP : P ≤ q ^ (111 * k) := by
    calc
      _ ≤ q ^ (4 * k) * q ^ (4 * k) * q ^ (2 * k) * q ^ (2 * k) * q ^ (2 * k) *
          q ^ (69 * k) * q ^ k * q ^ (24 * k) * q ^ (3 * k) := by
        dsimp only [P]
        gcongr
      _ = _ := by simp only [← pow_add]; congr 1; omega
  have hUp (n : ℕ) (hn : n ≤ 2 * k) : U ^ n ≤ q ^ (10 * k) := by
    calc
      _ ≤ (q ^ 5) ^ n := pow_le_pow_left₀ hU0 hU _
      _ ≤ (q ^ 5) ^ (2 * k) := pow_le_pow_right₀ (one_le_pow₀ hq1) hn
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hU₁ := hUp (2 * k - 1) (Nat.sub_le _ _)
  have hU₂ := hUp (2 * k - 2) (Nat.sub_le _ _)
  have hSS : S ≤ q ^ (3 * k) * Real.sqrt T :=
    hS.trans (mul_le_mul_of_nonneg_right (pow_scale hq1 hk1 3) (Real.sqrt_nonneg _))
  have hηη : 2 * k * candidateCovarianceScheduleWidth T ≤
      q ^ (2 * k) * candidateCovarianceScheduleWidth T := by
    exact hη.trans (mul_le_mul_of_nonneg_right (pow_scale hq1 hk1 2) hd)
  have hNN' : (N : ℝ) + 1 ≤ q ^ k * T :=
    hNN.trans (mul_le_mul_of_nonneg_right (by simpa using pow_scale hq1 hk1 1) hT.le)
  have hhar' : (1 + (harmonic N : ℝ)) / 2 ≤ q ^ (2 * k) := hhar.trans (pow_scale hq1 hk1 2)
  have hhar0 : 0 ≤ (1 + (harmonic N : ℝ)) / 2 := by
    have hh : (0 : ℝ) ≤ harmonic N := by exact_mod_cast (show (0 : ℚ) ≤ harmonic N by unfold harmonic; positivity)
    positivity
  have heq : candidateCovarianceScheduledNearBudget C D J β T N =
      P * (((N : ℝ) + 1) * (U ^ (2 * k - 1) / q ^ (2012 * k) +
        (2 * k * candidateCovarianceScheduleWidth T) * S * U ^ (2 * k - 2)) +
        ((1 + (harmonic N : ℝ)) / 2) * (S * U ^ (2 * k - 2))) := by
    dsimp only [candidateCovarianceScheduledNearBudget, candidateCovarianceReflectedCellBound,
      P, R, U, S, A, L, M, δ, q, k, candidateEulerTopCutoff]
    rw [mul_pow]
    ring
  rw [heq]
  calc
    _ ≤ q ^ (111 * k) * ((q ^ k * T) *
        (q ^ (10 * k) / q ^ (2012 * k) +
          (q ^ (2 * k) * candidateCovarianceScheduleWidth T) *
            (q ^ (3 * k) * Real.sqrt T) * q ^ (10 * k)) +
        q ^ (2 * k) * ((q ^ (3 * k) * Real.sqrt T) * q ^ (10 * k))) := by
      gcongr
    _ = T * q ^ (122 * k) / q ^ (2012 * k) +
        T * candidateCovarianceScheduleWidth T * Real.sqrt T * q ^ (127 * k) +
        Real.sqrt T * q ^ (126 * k) := by
      rw [mul_add, mul_add, mul_add]
      simp only [mul_div_assoc]
      ring_nf

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRawDegree.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateEulerBandCovarianceIntegrand (Y : ℕ) (ω : Problem520.Omega)
    (T B u v : ℝ) (z : ℝ × ℝ) : ℂ :=
  candidateEulerAngularApprox Y 0 ω z.1 *
    starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
    candidateCovariancePhase (u * z.1 - v * z.2) *
    candidateCovarianceWhiteKernel T B (z.1 - z.2)


def candidateEulerBandRawCovariance (Y : ℕ) (ω : Problem520.Omega)
    (T B u v : ℝ) (S : Set ℝ) : ℂ :=
  ∫ z in S ×ˢ S, candidateEulerBandCovarianceIntegrand Y ω T B u v z ∂volume.prod volume

theorem candidate_covarianceIntegrand_norm (Y : ℕ) (ω : Problem520.Omega)
    (T B u v : ℝ) (z : ℝ × ℝ) :
    ‖candidateEulerBandCovarianceIntegrand Y ω T B u v z‖ =
      candidateEulerBandRowWeight Y ω T B z := by
  simp only [candidateEulerBandCovarianceIntegrand, norm_mul, Complex.norm_conj,
    candidateCovariancePhase, Complex.norm_exp_ofReal_mul_I, mul_one, candidateEulerBandRowWeight]



theorem candidate_restrict_pair_window_eq (M : ℝ) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (hbox : E ⊆ Icc (-M) M ×ˢ Icc (-M) M) :
    (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict E) =
      (volume.prod volume).restrict E := by
  rw [Measure.prod_restrict, Measure.restrict_restrict hE, inter_eq_left.mpr hbox]

private theorem integrand_integrable (Y : ℕ) (ω : Problem520.Omega) (M u v : ℝ)
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (hbox : E ⊆ Icc (-M) M ×ˢ Icc (-M) M) :
    IntegrableOn (candidateEulerBandCovarianceIntegrand Y ω T B u v) E
      (volume.prod volume) := by
  have hw := (candidate_integrable_eulerBandRowAmplitude Y ω M 0 hT hTB E).norm
  simp only [candidate_eulerBandRowAmplitude_norm,
    candidate_restrict_pair_window_eq M hE hbox] at hw
  have hm : Measurable (candidateEulerBandCovarianceIntegrand Y ω T B u v) := by
    have hA := (candidate_continuous_criticalEulerAngularApprox Y ω).measurable
    have hK := candidate_measurable_whiteKernel T B
    unfold candidateEulerBandCovarianceIntegrand candidateCovariancePhase
    fun_prop
  exact hw.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [candidate_covarianceIntegrand_norm])



theorem candidate_rawCovariance_eq_near_add_far (Y : ℕ) (ω : Problem520.Omega)
    (M d u v : ℝ) {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    {S : Set ℝ} (hS : MeasurableSet S) (hSM : ∀ t ∈ S, |t| ≤ M) :
    candidateEulerBandRawCovariance Y ω T B u v S =
      (∫ z in candidateRowPairDomain S d,
        candidateEulerBandCovarianceIntegrand Y ω T B u v z ∂volume.prod volume) +
      (∫ z in (S ×ˢ S) \ candidateRowPairDomain S d,
        candidateEulerBandCovarianceIntegrand Y ω T B u v z ∂volume.prod volume) := by
  have hE := candidate_measurableSet_rowPairDomain hS d
  have hsub : candidateRowPairDomain S d ⊆ S ×ˢ S := fun z hz => ⟨hz.1, hz.2.1⟩
  have hbox : S ×ˢ S ⊆ Icc (-M) M ×ˢ Icc (-M) M :=
    fun z hz => ⟨abs_le.mp (hSM _ hz.1), abs_le.mp (hSM _ hz.2)⟩
  have hi := integrand_integrable Y ω M u v hT hTB (hS.prod hS) hbox
  have h := integral_inter_add_diff hE hi
  rw [inter_eq_right.mpr hsub] at h
  exact h.symm



theorem candidate_rawCovariance_norm_le_near_add_farMass (Y : ℕ) (ω : Problem520.Omega)
    (h M d u v : ℝ) {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hSM : ∀ t ∈ S, h ≤ |t| ∧ |t| ≤ M) :
    ‖candidateEulerBandRawCovariance Y ω T B u v S‖ ≤
      ‖∫ z in candidateRowPairDomain S d,
        candidateEulerBandCovarianceIntegrand Y ω T B u v z ∂volume.prod volume‖ +
      candidateEulerBandFarMass Y T B h M d ω := by
  rw [candidate_rawCovariance_eq_near_add_far Y ω M d u v hT hTB hS
    (fun t ht => (hSM t ht).2)]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply candidate_restricted_far_covariance_norm_le Y ω hT hTB h M d u v
    ((S ×ˢ S) \ candidateRowPairDomain S d)
    ((hS.prod hS).diff (candidate_measurableSet_rowPairDomain hS d))
  intro z hz
  have hgap : d < |z.1 - z.2| := by
    by_contra hg
    exact hz.2 ⟨hz.1.1, hz.1.2, le_of_not_gt hg⟩
  exact ⟨(hSM _ hz.1.1).1, (hSM _ hz.1.1).2,
    (hSM _ hz.1.2).1, (hSM _ hz.1.2).2, hgap.le⟩




theorem candidate_rawCovariance_bad_degree_le
    (start stop a : ℕ) (ω : Problem520.Omega) (W h M d u v : ℝ)
    {T B τ : ℝ} (hT : 0 < T) (hTB : T ≤ B) (hτ : 0 < τ) (N k : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hret : S ⊆ candidateCovarianceScreenedHeightSet
      start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω)
    (hann : ∀ t ∈ S, h ≤ |t|)
    (hfar : candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop) T B h M d ω ≤ τ / 2) :
    (((range N).filter fun j : ℕ => τ ≤ ‖candidateEulerBandRawCovariance
      (Problem520.harperBlockEndpoint stop) ω T B u (v + j * (2 * Real.pi)) S‖).card : ℝ) ≤
      candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω / (τ / 2) ^ (2 * k) := by
  classical
  let Y := Problem520.harperBlockEndpoint stop
  let near (j : ℕ) := ∫ z in candidateRowPairDomain S d,
    candidateEulerBandCovarianceIntegrand Y ω T B u (v + j * (2 * Real.pi)) z
      ∂volume.prod volume
  let bad := (range N).filter fun j : ℕ => τ ≤
    ‖candidateEulerBandRawCovariance Y ω T B u (v + j * (2 * Real.pi)) S‖
  have hSM (t : ℝ) (ht : t ∈ S) : h ≤ |t| ∧ |t| ≤ M :=
    ⟨hann t ht, (hret ht).1⟩
  have hpoint (j : ℕ) (hj : j ∈ bad) : (τ / 2) ^ (2 * k) ≤ ‖near j‖ ^ (2 * k) := by
    have hb := (Finset.mem_filter.mp hj).2
    have hr := candidate_rawCovariance_norm_le_near_add_farMass Y ω h M d u
      (v + j * (2 * Real.pi)) hT hTB hS hSM
    have hn : τ / 2 ≤ ‖near j‖ := by dsimp only [near]; linarith
    exact pow_le_pow_left₀ (by positivity) hn _
  have hsum : (∑ j ∈ range N, ‖near j‖ ^ (2 * k)) ≤
      candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω := by
    have hbox : candidateRowPairDomain S d ⊆ Icc (-M) M ×ˢ Icc (-M) M :=
      fun z hz => ⟨abs_le.mp (hSM _ hz.1).2, abs_le.mp (hSM _ hz.2.1).2⟩
    have hc := candidate_retained_near_row_power_sum_le start stop a ω W M d u v
      hT hTB N k S hret
    rw [candidate_restrict_pair_window_eq M (candidate_measurableSet_rowPairDomain hS d) hbox] at hc
    exact hc
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < τ / 2) _)).mpr
  calc
    (bad.card : ℝ) * (τ / 2) ^ (2 * k) = ∑ _j ∈ bad, (τ / 2) ^ (2 * k) := by simp
    _ ≤ ∑ j ∈ bad, ‖near j‖ ^ (2 * k) := Finset.sum_le_sum fun j hj => hpoint j hj
    _ ≤ ∑ j ∈ range N, ‖near j‖ ^ (2 * k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => by positivity)
    _ ≤ _ := hsum

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianWhiteGeometry.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

local instance candidateWhiteGeometryMatrixMeasurableSpace {ι : Type*} :
    MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → ι → ℝ))



theorem candidate_squarefreeWhiteKernel_gram_eq_whiteCovariance
    {ι : Type*} (ω : Omega) (u : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    candidateWeightedGram volume (fun i => candidateSquarefreeWhiteKernel ω (u i) T)
      (fun _ => 1) =
      candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u T := by
  ext i j
  unfold candidateWhiteCovariance candidateWeightedGram
  rw [integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : T < x
    · simp only [candidateSquarefreeWhiteKernel,
        indicator_of_mem (show x ∈ Ioi T from hx), one_mul]
      calc
        _ = (harperCandidateSquarefreeLogProcess ω (u i - x) *
            harperCandidateSquarefreeLogProcess ω (u j - x)) / (Real.sqrt x) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hT.trans hx).le]; ring
    · simp [candidateSquarefreeWhiteKernel, hx]




end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearScheduledRate.lean.
section

open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section

private theorem eventually_threshold_inverse (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop,
      1 / (c * Real.log T ^ (-(3 : ℝ) / 5) / 2) ≤ Real.log T ^ 2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 / c)] with T hq hcq
  have hq0 : 0 < Real.log T := zero_lt_one.trans_le hq
  have hp : Real.log T ^ ((3 : ℝ) / 5) ≤ Real.log T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (3 : ℝ) / 5 ≤ 1)
  calc
    _ = (2 / c) * Real.log T ^ ((3 : ℝ) / 5) := by
      rw [show -(3 : ℝ) / 5 = -(3 / 5 : ℝ) by ring, Real.rpow_neg hq0.le]
      field_simp
    _ ≤ Real.log T * Real.log T := mul_le_mul hcq hp
      (Real.rpow_nonneg hq0.le _) hq0.le
    _ = _ := by ring

private theorem numerical_majorant_identity (T q : ℝ) (hT : 0 < T) (hq : 0 < q) (k : ℕ) :
    (T * q ^ (122 * k) / q ^ (2012 * k) +
        T * T ^ (-(3 : ℝ) / 4) * Real.sqrt T * q ^ (127 * k) +
        Real.sqrt T * q ^ (126 * k)) * q ^ (4 * k) / T ^ ((4 : ℝ) / 5) =
      T ^ ((1 : ℝ) / 5) * q ^ (-1886 * (k : ℝ)) +
      T ^ (-(1 : ℝ) / 20) * q ^ (131 * (k : ℝ)) +
      T ^ (-(3 : ℝ) / 10) * q ^ (130 * (k : ℝ)) := by
  have hp (a b : ℕ) : q ^ a * q ^ b = q ^ ((a : ℝ) + b) := by
    rw [Real.rpow_add hq, Real.rpow_natCast, Real.rpow_natCast]
  have hp' (a b d : ℕ) : q ^ a * q ^ b / q ^ d = q ^ ((a : ℝ) + b - d) := by
    rw [Real.rpow_sub hq, Real.rpow_add hq]
    simp only [Real.rpow_natCast]
  have h₁ : T / T ^ ((4 : ℝ) / 5) = T ^ ((1 : ℝ) / 5) := by
    rw [show (1 : ℝ) / 5 = 1 - 4 / 5 by norm_num, Real.rpow_sub hT, Real.rpow_one]
  have h₂ : T * T ^ (-(3 : ℝ) / 4) * Real.sqrt T / T ^ ((4 : ℝ) / 5) =
      T ^ (-(1 : ℝ) / 20) := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one T]
    rw [← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_sub hT]
    norm_num
  have h₃ : Real.sqrt T / T ^ ((4 : ℝ) / 5) = T ^ (-(3 : ℝ) / 10) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT]
    norm_num
  calc
    _ = (T / T ^ ((4 : ℝ) / 5)) * (q ^ (122 * k) * q ^ (4 * k) / q ^ (2012 * k)) +
        (T * T ^ (-(3 : ℝ) / 4) * Real.sqrt T / T ^ ((4 : ℝ) / 5)) *
          (q ^ (127 * k) * q ^ (4 * k)) +
        (Real.sqrt T / T ^ ((4 : ℝ) / 5)) * (q ^ (126 * k) * q ^ (4 * k)) := by ring
    _ = _ := by
      rw [h₁, h₂, h₃, hp', hp, hp]
      have he₁ : ((122 * k : ℕ) : ℝ) + (4 * k : ℕ) - (2012 * k : ℕ) =
          -1886 * (k : ℝ) := by push_cast; ring
      have he₂ : ((127 * k : ℕ) : ℝ) + (4 * k : ℕ) = 131 * (k : ℝ) := by push_cast; ring
      have he₃ : ((126 * k : ℕ) : ℝ) + (4 * k : ℕ) = 130 * (k : ℝ) := by push_cast; ring
      rw [he₁, he₂, he₃]




theorem candidate_scheduledNearBudget_threshold_tendsto_zero
    (C D : ℝ) (hC : 0 ≤ C) (J : ℕ) (β c G : ℝ)
    (hβ : 1 ≤ β) (hc : 0 < c) (hG : 0 < G) (N : ℝ → ℕ)
    (hN : ∀ᶠ T : ℝ in atTop, (N T : ℝ) ≤ G * T) :
    Tendsto (fun T : ℝ => candidateCovarianceScheduledNearBudget C D J β T (N T) /
      (T ^ ((4 : ℝ) / 5) * (c * Real.log T ^ (-(3 : ℝ) / 5) / 2) ^
        (2 * candidateCovarianceScheduleOrder T))) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun T : ℝ =>
      T ^ ((1 : ℝ) / 5) * Real.log T ^ (-1886 * (candidateCovarianceScheduleOrder T : ℝ)) +
      T ^ (-(1 : ℝ) / 20) * Real.log T ^ (131 * (candidateCovarianceScheduleOrder T : ℝ)) +
      T ^ (-(3 : ℝ) / 10) * Real.log T ^ (130 * (candidateCovarianceScheduleOrder T : ℝ)))
  · filter_upwards [candidate_eventually_covarianceSchedule_near_scalars J β G hβ hG] with T hs
    rcases hs with ⟨hq, hT, hk, _, hU, _, hR, _, _, _, hS, _, _, _⟩
    apply div_nonneg
    · let k := candidateCovarianceScheduleOrder T
      let q := Real.log T
      let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
      let L := Real.log (candidateEulerTopCutoff T : ℝ)
      let M := (candidateCovarianceScheduleHeight T : ℝ)
      let δ := Problem520.invLog (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStrong J T - 1))
      let U := A * M + 3 * Real.log (1 + L * M)
      let S := 2 * (2 * k - 1 : ℕ) * (A + 2 / δ)
      let F := ((2 : ℝ) ^ (2 * k) * (Nat.factorial (2 * k) : ℝ)) *
        (((4 : ℝ) ^ (2 * k) * candidateCovarianceGapMomentFactor C D
          (candidateCovarianceScheduleStart J T) (2 * k) * L ^ (2 * k) / Real.log 3) *
          (q ^ (12 * (2 * k - 1)) * M))
      let V := candidateCovarianceReflectedCellBound C D (candidateCovarianceScheduleStart J T)
        (candidateEulerTopIndex T) (candidateCovarianceScheduleStrong J T) k q M
      have hV (e : ℝ) : V e = F * (U ^ (2 * k - 1) / q ^ (2012 * k) +
          e * S * U ^ (2 * k - 2)) := by
        dsimp only [V, F, U, S, A, L, M, δ, q, k, candidateCovarianceReflectedCellBound,
          candidateEulerTopCutoff]
        ring
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hgap : 0 ≤ candidateCovarianceGapMomentFactor C D (candidateCovarianceScheduleStart J T)
          (2 * k) := by unfold candidateCovarianceGapMomentFactor; positivity
      have hM : 0 ≤ M := Nat.cast_nonneg _
      have hL : 0 ≤ L := zero_le_one.trans (Problem520.one_le_log_harperBlockEndpoint _)
      have hF : 0 ≤ F := by dsimp only [F]; positivity
      have hh : (0 : ℝ) ≤ harmonic (N T) := by
        exact_mod_cast (show (0 : ℚ) ≤ harmonic (N T) by unfold harmonic; positivity)
      have hdiff : V 1 - V 0 = F * S * U ^ (2 * k - 2) := by rw [hV, hV]; ring
      change 0 ≤ (4 * k * M + 2) *
        (2 * (Real.log ((β * T) / T) + 2) * Real.log (1 + T * candidateCovarianceScheduleWidth T) / T) ^
          (2 * k) * (((N T : ℝ) + 1) * V (2 * k * candidateCovarianceScheduleWidth T) +
            ((1 + (harmonic (N T) : ℝ)) / 2) * (V 1 - V 0))
      rw [hdiff, hV]
      have hUn : 0 ≤ U := hU
      have hSn : 0 ≤ S := hS
      have hwidth : 0 ≤ candidateCovarianceScheduleWidth T := by
        unfold candidateCovarianceScheduleWidth
        positivity
      positivity
    · positivity
  · filter_upwards [candidate_eventually_scheduledNearBudget_le C D hC J β G hβ hG,
      eventually_threshold_inverse c hc, hN, eventually_gt_atTop (1 : ℝ)] with T hB hinv hNT hT1
    let q := Real.log T
    let k := candidateCovarianceScheduleOrder T
    let Z := T * q ^ (122 * k) / q ^ (2012 * k) +
      T * candidateCovarianceScheduleWidth T * Real.sqrt T * q ^ (127 * k) +
      Real.sqrt T * q ^ (126 * k)
    let τ := c * q ^ (-(3 : ℝ) / 5) / 2
    have hT : 0 < T := by linarith
    have hq : 0 < q := Real.log_pos hT1
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hZ : 0 ≤ Z := by dsimp [Z, candidateCovarianceScheduleWidth]; positivity
    have hi : 1 / τ ^ (2 * k) ≤ q ^ (4 * k) := by
      calc
        _ = (1 / τ) ^ (2 * k) := by simp only [one_div, inv_pow]
        _ ≤ (q ^ 2) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hinv _
        _ = _ := by rw [← pow_mul]; congr 1; omega
    calc
      _ ≤ Z / (T ^ ((4 : ℝ) / 5) * τ ^ (2 * k)) :=
        div_le_div_of_nonneg_right (hB (N T) hNT) (by positivity)
      _ = Z * (1 / τ ^ (2 * k)) / T ^ ((4 : ℝ) / 5) := by ring
      _ ≤ Z * q ^ (4 * k) / T ^ ((4 : ℝ) / 5) := by gcongr
      _ = _ := numerical_majorant_identity T q hT hq k
  · exact candidate_covarianceSchedule_near_majorant_tendsto_zero

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceDegreeControl.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceDegreeControlEvent (start stop a : ℕ) (W h M T B d : ℝ)
    (k N : ℕ) (τ b : ℝ) : Set Problem520.Omega :=
  {ω | candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop) T B h M d ω ≤ τ / 2 ∧
    candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω ≤ b * (τ / 2) ^ (2 * k)}



theorem candidate_rawCovariance_bad_degree_le_of_control
    (start stop a : ℕ) (W h M d : ℝ) {T B τ b : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hτ : 0 < τ) (N k : ℕ)
    {ω : Problem520.Omega}
    (hω : ω ∈ candidateCovarianceDegreeControlEvent start stop a W h M T B d k N τ b)
    (u v : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hret : S ⊆ candidateCovarianceScreenedHeightSet
      start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω)
    (hann : ∀ t ∈ S, h ≤ |t|) :
    (((range N).filter fun j : ℕ => τ ≤ ‖candidateEulerBandRawCovariance
      (Problem520.harperBlockEndpoint stop) ω T B u (v + j * (2 * Real.pi)) S‖).card : ℝ) ≤ b := by
  exact (candidate_rawCovariance_bad_degree_le start stop a ω W h M d u v hT hTB hτ
    N k hS hret hann hω.1).trans
      ((div_le_iff₀ (pow_pos (by positivity : 0 < τ / 2) _)).mpr hω.2)



theorem candidate_degreeControl_cylinder_failure_le (s : Finset ℕ) (η : s → Bool)
    (start stop a : ℕ) (hst : start ≤ stop) (W h M d : ℝ)
    {T B τ b : ℝ} (hT : 0 < T) (hTB : T ≤ B) (hτ : 0 < τ) (hb : 0 < b)
    (k N : ℕ) :
    (candidateCylinderLaw s η).real
      (candidateCovarianceDegreeControlEvent start stop a W h M T B d k N τ b)ᶜ ≤
      ((∫ ω, candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω ∂Problem520.μ) /
          (b * (τ / 2) ^ (2 * k)) +
        (∫ ω, candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop)
          T B h M d ω ∂Problem520.μ) / (τ / 2)) /
        Problem520.μ.real (candidateCylinder s η) := by
  let nearBad := {ω | b * (τ / 2) ^ (2 * k) ≤
    candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω}
  let farBad := {ω | τ / 2 ≤
    candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop) T B h M d ω}
  have hsub : (candidateCovarianceDegreeControlEvent
      start stop a W h M T B d k N τ b)ᶜ ⊆ nearBad ∪ farBad := by
    intro ω hω
    change ¬ (_ ∧ _) at hω
    by_cases hf : candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop)
        T B h M d ω ≤ τ / 2
    · exact Or.inl (le_of_lt (lt_of_not_ge fun hn => hω ⟨hf, hn⟩))
    · exact Or.inr (le_of_lt (lt_of_not_ge hf))
  have hN := candidate_nearRowEnvelope_cylinder_markov_le s η start stop a hst
    W M T B d k N (b * (τ / 2) ^ (2 * k))
  have hF := candidate_farMass_cylinder_markov_le s η
    (Problem520.harperBlockEndpoint stop) hT hTB h M d (τ / 2)
  have hNp : 0 < b * (τ / 2) ^ (2 * k) := by positivity
  have hFp : 0 < τ / 2 := by positivity
  have hN' := (le_div_iff₀' hNp).mpr hN
  have hF' := (le_div_iff₀' hFp).mpr hF
  change (candidateCylinderLaw s η).real farBad ≤
    (∫ ω, candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop)
      T B h M d ω ∂Problem520.μ) / Problem520.μ.real (candidateCylinder s η) / (τ / 2) at hF'
  apply (measureReal_mono hsub).trans ((measureReal_union_le nearBad farBad).trans
    ((add_le_add hN' hF').trans_eq ?_))
  ring


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRetainedVariance.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144
noncomputable section


def candidateRetainedWhiteVarianceFloor {ι : Type*} (y start N depth M : ℕ)
    (W : ℝ) (s : Finset ℕ) (u : ι → ℝ) (T B v : ℝ) : Set Omega :=
  {ω | ∀ i, v ≤ candidateWeightedGram volume
    (fun i => candidateEulerScreenWhiteKernel y ω
      (candidateCovarianceRetainedFrequencySet start N depth M W s ω) T B (u i))
    (fun _ => 1) i i}

theorem candidate_measurableSet_retainedWhiteVarianceFloor
    {ι : Type*} [Fintype ι] [DecidableEq ι] (y start N depth M : ℕ)
    (W : ℝ) (s : Finset ℕ) (u : ι → ℝ) (T B v : ℝ) :
    MeasurableSet (candidateRetainedWhiteVarianceFloor y start N depth M W s u T B v) := by
  have hm := candidate_measurable_random_gram volume
    (fun i ω => candidateEulerScreenWhiteKernel y ω
      (candidateCovarianceRetainedFrequencySet start N depth M W s ω) T B (u i))
    (fun i => candidate_measurable_eulerScreenWhiteKernel_joint y _
      (candidate_measurableSet_retainedFrequencyGraph start N depth M W s) T B (u i))
  simp only [candidateRetainedWhiteVarianceFloor, setOf_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le measurable_const
    ((measurable_pi_apply i).comp ((measurable_pi_apply i).comp hm))



theorem candidate_retainedWhiteKernel_squarefree_distance_le
    {ι : Type*} [Fintype ι] (y start N depth M : ℕ) (W : ℝ) (s : Finset ℕ)
    (u : ι → ℝ) {ω : Omega} (hω : ω ∈ candidateCovarianceCommonMeshEvent start N M W)
    {H T : ℝ} (hH : (M : ℝ) ≤ H) (hT : 0 < T) (B : ℝ) (i : ι) :
    (∫ r, (candidateEulerScreenWhiteKernel y ω
      (candidateCovarianceRetainedFrequencySet start N depth M W s ω) T B (u i) r -
      candidateSquarefreeWhiteKernel ω (u i) T r) ^ 2) ≤
      2 * candidateCovarianceRetainedError y start N depth M W T s ω +
        2 * candidateEulerBandWhiteTotalError y u H T B ω := by
  classical
  let f := candidateEulerScreenWhiteKernel y ω
    (candidateCovarianceRetainedFrequencySet start N depth M W s ω) T B (u i)
  let g := candidateEulerBandWhiteKernel y ω H T B (u i)
  let w := candidateSquarefreeWhiteKernel ω (u i) T
  have hf : MemLp f 2 := candidate_memLp_eulerScreenWhiteKernel y ω
    (candidate_measurableSet_retainedFrequencySet start N depth M W s ω) H
    (candidate_retainedFrequencySet_subset_band start N depth M W s ω hH) B (u i) hT
  have hg : MemLp g 2 := candidate_memLp_eulerBandWhiteKernel y ω H B (u i) hT
  have hw : MemLp w 2 := candidate_memLp_squarefreeWhiteKernel ω (u i) hT
  have hi := integral_mono (hf.sub hw).integrable_sq
    (((hf.sub hg).integrable_sq.const_mul 2).add ((hg.sub hw).integrable_sq.const_mul 2))
    (fun r => by
      change (f r - w r) ^ 2 ≤ 2 * (f r - g r) ^ 2 + 2 * (g r - w r) ^ 2
      nlinarith [sq_nonneg (f r - 2 * g r + w r)])
  simp only [Pi.add_apply] at hi
  rw [integral_add ((hf.sub hg).integrable_sq.const_mul 2)
    ((hg.sub hw).integrable_sq.const_mul 2)] at hi
  simp only [integral_const_mul] at hi
  have hret := candidate_retainedWhiteKernel_distance_le y start N depth M W s hω hH hT B (u i)
  have htotal : (∫ r, (g r - w r) ^ 2) ≤ candidateEulerBandWhiteTotalError y u H T B ω := by
    dsimp only [candidateEulerBandWhiteTotalError, g, w]
    exact Finset.single_le_sum
      (f := fun j : ι => ∫ r, (candidateEulerBandWhiteKernel y ω H T B (u j) r -
        candidateSquarefreeWhiteKernel ω (u j) T r) ^ 2)
      (fun j _ => integral_nonneg fun r => sq_nonneg _) (Finset.mem_univ i)
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hret (by norm_num))
    (mul_le_mul_of_nonneg_left htotal (by norm_num)))



theorem candidate_mem_retainedWhiteVarianceFloor_of_white_floor
    {n : ℕ} (y start N depth M : ℕ) (W : ℝ) (s : Finset ℕ) (u : Fin n → ℝ)
    {ω : Omega} (hω : ω ∈ candidateCovarianceCommonMeshEvent start N M W)
    {H T : ℝ} (hH : (M : ℝ) ≤ H) (hT : 0 < T) (B : ℝ) (v : ℝ)
    (hv : ∀ i, v ≤ candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u T i i)
    (he : candidateCovarianceRetainedError y start N depth M W T s ω +
      candidateEulerBandWhiteTotalError y u H T B ω ≤ v / 8) :
    ω ∈ candidateRetainedWhiteVarianceFloor y start N depth M W s u T B (v / 4) := by
  intro i
  apply candidate_gram_diagonal_ge_quarter_of_squared_distance volume
    (fun i => candidateEulerScreenWhiteKernel y ω
      (candidateCovarianceRetainedFrequencySet start N depth M W s ω) T B (u i))
    (fun i => candidateSquarefreeWhiteKernel ω (u i) T) i
    (candidate_memLp_eulerScreenWhiteKernel y ω
      (candidate_measurableSet_retainedFrequencySet start N depth M W s ω) H
      (candidate_retainedFrequencySet_subset_band start N depth M W s ω hH) B (u i) hT)
    (candidate_memLp_squarefreeWhiteKernel ω (u i) hT)
  · simpa only [candidate_squarefreeWhiteKernel_gram_eq_whiteCovariance ω u hT] using hv i
  · exact candidate_retainedWhiteKernel_squarefree_distance_le y start N depth M W s u hω hH hT B i
  · linarith



theorem candidate_retainedWhiteVariance_probability_ge
    {n : ℕ} (q : Finset ℕ) (η : q → Bool) (y start N depth M : ℕ)
    (W : ℝ) (s : Finset ℕ) (u : Fin n → ℝ) {H T : ℝ}
    (hH : (M : ℝ) ≤ H) (hH0 : 0 < H) (hT : 0 < T) (B : ℝ)
    (hu : ∀ i, u i ≤ B) (hy : ∀ i, ⌊Real.exp (u i - T)⌋₊ ≤ y)
    {v : ℝ} (hv : 0 < v) :
    (candidateCylinderLaw q η).real
      {ω | ∀ i, v ≤ candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u T i i} -
      (candidateCylinderLaw q η).real (candidateCovarianceCommonMeshEvent start N M W)ᶜ -
      (8 / v) *
        ((∫ ω, candidateCovarianceRetainedError y start N depth M W T s ω ∂mu) +
          ∫ ω, candidateEulerBandWhiteTotalError y u H T B ω ∂mu) /
        mu.real (candidateCylinder q η) ≤
      (candidateCylinderLaw q η).real
        (candidateRetainedWhiteVarianceFloor y start N depth M W s u T B (v / 4)) := by
  let Q := candidateCylinderLaw q η
  let E := {ω | ∀ i, v ≤ candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u T i i}
  let R := candidateRetainedWhiteVarianceFloor y start N depth M W s u T B (v / 4)
  let A := candidateCovarianceCommonMeshEvent start N M W
  let F := fun ω => candidateCovarianceRetainedError y start N depth M W T s ω +
    candidateEulerBandWhiteTotalError y u H T B ω
  let D := {ω | v / 8 ≤ F ω}
  have hiR := candidate_integrable_retainedError y start N depth M W T s
  have hiP := candidate_integrable_eulerBandWhiteTotalError y u hH0 hT B hu hy
  have hF : ∀ ω, 0 ≤ F ω := fun ω => add_nonneg
    (candidate_retainedError_nonneg y start N depth M W hT.le s ω)
    (candidate_eulerBandWhiteTotalError_nonneg y u H T B ω)
  have hc := candidateCylinderLaw_integral_nonneg_le q η (hiR.add hiP) hF
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF) hc.1 (v / 8)
  have hmarkov := (le_div_iff₀' (by positivity : 0 < v / 8)).mpr (hm.trans hc.2)
  have hmarkov' : Q.real D ≤ (8 / v) *
      ((∫ ω, candidateCovarianceRetainedError y start N depth M W T s ω ∂mu) +
        ∫ ω, candidateEulerBandWhiteTotalError y u H T B ω ∂mu) /
        mu.real (candidateCylinder q η) := by
    have he : (∫ ω, F ω ∂mu) =
        (∫ ω, candidateCovarianceRetainedError y start N depth M W T s ω ∂mu) +
          ∫ ω, candidateEulerBandWhiteTotalError y u H T B ω ∂mu := integral_add hiR hiP
    change Q.real D ≤ (∫ ω, F ω ∂mu) / mu.real (candidateCylinder q η) / (v / 8) at hmarkov
    rw [he] at hmarkov
    exact hmarkov.trans_eq (by ring)
  have hsub : E ⊆ R ∪ (Aᶜ ∪ D) := by
    intro ω hω
    by_cases ha : ω ∈ A
    · by_cases hd : ω ∈ D
      · exact Or.inr (Or.inr hd)
      · apply Or.inl
        exact candidate_mem_retainedWhiteVarianceFloor_of_white_floor y start N depth M W s u
          ha hH hT B v hω (le_of_lt (lt_of_not_ge hd))
    · exact Or.inr (Or.inl ha)
  have hmE := (measureReal_mono (μ := Q) hsub).trans
    ((measureReal_union_le R (Aᶜ ∪ D)).trans
      (add_le_add le_rfl (measureReal_union_le Aᶜ D)))
  change Q.real E - Q.real Aᶜ - _ ≤ Q.real R
  linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianVarianceAsymptotics.lean.
section

open Filter Asymptotics ProbabilityTheory
open scoped Topology

namespace Erdos.Problem1144




theorem candidate_tendsto_polynomialSize_gaussianPDF_loglog_threshold
    {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) (A : ℝ) (k : ℕ) :
    Tendsto (fun T : ℝ => T ^ γ * gaussianPDFReal 0 1
      (Real.sqrt 2 * ((A * Real.log (1 + Real.log T) ^ k) /
        Real.sqrt (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2))) + 1)) atTop atTop := by
  let x : ℝ → ℝ := fun T => 1 + Real.log T
  let K : ℝ → ℝ := fun T => (A * Real.log (x T) ^ k) /
    Real.sqrt (v * x T ^ (-(1 : ℝ) / 2))
  have hx : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 Real.tendsto_log_atTop
  have hf : Tendsto (fun T : ℝ => Real.log (x T) ^ (2 * k) / Real.sqrt (x T))
      atTop (nhds 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (2 * k : ℕ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp hx
    simpa only [Function.comp_def, Real.rpow_natCast, Real.sqrt_eq_rpow] using h
  have hg : Tendsto (fun T : ℝ => x T / Real.log T) atTop (nhds 1) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).add_const 1
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
    dsimp only [x, Function.comp_def]
    field_simp
  have hratio : Tendsto (fun T : ℝ => K T ^ 2 / Real.log (T ^ γ))
      atTop (nhds 0) := by
    have h := (hf.mul hg).const_mul (A ^ 2 / (v * γ))
    simp only [zero_mul, mul_zero] at h
    apply h.congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with T hlog hT
    have hxpos : 0 < x T := by dsimp only [x]; linarith
    have hvar : 0 ≤ v * x T ^ (-(1 : ℝ) / 2) :=
      mul_nonneg hv.le (Real.rpow_nonneg hxpos.le _)
    have hroot : Real.sqrt (x T) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
    have hinv : x T ^ (-(1 : ℝ) / 2) = (Real.sqrt (x T))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hxpos.le]
      congr 1
      ring
    dsimp only [K]
    rw [div_pow, Real.sq_sqrt hvar, Real.log_rpow hT γ, hinv]
    have hpower : (Real.log (x T) ^ k) ^ 2 = Real.log (x T) ^ (2 * k) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [mul_pow, hpower]
    field_simp
    rw [Real.sq_sqrt hxpos.le]
  have hzero : ∀ᶠ T : ℝ in atTop, Real.log (T ^ γ) = 0 → K T ^ 2 = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT hzero
    rw [Real.log_rpow (by linarith : 0 < T) γ] at hzero
    exact False.elim ((mul_pos hγ (Real.log_pos hT)).ne' hzero)
  have hsmall : (fun T : ℝ => K T ^ 2) =o[atTop] (fun T => Real.log (T ^ γ)) :=
    (isLittleO_iff_tendsto' hzero).mpr hratio
  exact candidate_tendsto_mul_gaussianPDFReal_atTop (tendsto_rpow_atTop hγ) hsmall

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearExpectationRate.lean.
section

open Filter MeasureTheory
open scoped Topology
namespace Erdos.Problem1144
noncomputable section




theorem candidate_exists_scheduledNearRow_threshold_tendsto_zero :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ β c G : ℝ,
      1 ≤ β → 0 < c → 0 < G → ∀ N : ℝ → ℕ,
      (∀ᶠ T : ℝ in atTop, (N T : ℝ) ≤ G * T) →
      Tendsto (fun T : ℝ =>
        (∫ ω, candidateEulerBandNearRowEnvelope
          (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
          (candidateCovarianceScheduleStrong J T) (Real.log T)
          (candidateCovarianceScheduleHeight T) T (β * T)
          (candidateCovarianceScheduleWidth T) (candidateCovarianceScheduleOrder T) (N T) ω ∂Problem520.μ) /
          (T ^ ((4 : ℝ) / 5) * (c * Real.log T ^ (-(3 : ℝ) / 5) / 2) ^
            (2 * candidateCovarianceScheduleOrder T))) atTop (𝓝 0) := by
  obtain ⟨C, D, hC, hD, J₀, hm⟩ := candidate_exists_nearRowEnvelope_moment_bound
  refine ⟨J₀, ?_⟩
  intro J hJ β c G hβ hc hG N hN
  apply squeeze_zero' (g := fun T : ℝ =>
    candidateCovarianceScheduledNearBudget C D J β T (N T) /
      (T ^ ((4 : ℝ) / 5) * (c * Real.log T ^ (-(3 : ℝ) / 5) / 2) ^
        (2 * candidateCovarianceScheduleOrder T)))
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hTp : 0 < T := by linarith
    have hq : 0 < Real.log T := Real.log_pos hT
    apply div_nonneg
    · exact integral_nonneg fun ω => candidate_nearRowEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ ω
    · positivity
  · filter_upwards [candidate_eventually_covarianceSchedule_geometry J] with T hg
    rcases hg with ⟨hT, hq, hstart, hlength, hsa, has, hstrong, hk, hh, hd, hM, hwin⟩
    have hTp : 0 < T := by linarith
    have hstartJ : J₀ ≤ candidateCovarianceScheduleStart J T := by
      rw [← hstart]; omega
    have hTB : T ≤ β * T := by nlinarith only [mul_le_mul_of_nonneg_right hβ hTp.le]
    have hwindow : (candidateCovarianceScheduleHeight T : ℝ) ≤
        candidateCovarianceHeightWindow (candidateCovarianceScheduleStart J T) / 2 := by linarith
    have hbound := hm (candidateCovarianceScheduleOrder T) hk
      (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
      (candidateCovarianceScheduleStrong J T) hstartJ hsa has (Real.log T) hq
      (candidateCovarianceScheduleHeight T) (Nat.cast_nonneg _) hwindow T (β * T)
      (candidateCovarianceScheduleWidth T) hTp hTB hd.le (N T)
    exact div_le_div_of_nonneg_right hbound (by positivity)
  · exact candidate_scheduledNearBudget_threshold_tendsto_zero C D hC.le J β c G hβ hc hG N hN


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceDegreeMeasurability.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section

private theorem measurable_of_prime_agreement (Y : ℕ) (F : Problem520.Omega → ℝ)
    (hF : ∀ ω ω', (∀ p ∈ (Y + 1).primesBelow, ω p = ω' p) → F ω = F ω') :
    Measurable F := by
  classical
  let extend (η : Problem520.HarperPrimeCube Y) : Problem520.Omega :=
    fun p => if hp : p ∈ (Y + 1).primesBelow then η ⟨p, hp⟩ else false
  have he : F = (fun η => F (extend η)) ∘ Problem520.harperPrimeRestriction Y := by
    funext ω
    apply hF
    intro p hp
    simp only [extend, dif_pos hp, Problem520.harperPrimeRestriction]
  rw [he]
  exact (measurable_of_finite _).comp (Problem520.measurable_harperPrimeRestriction Y)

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



theorem candidate_measurable_screened_pairedEuler_frequency_weight
    (start stop a : ℕ) (hst : start ≤ stop) (W M T B d : ℝ)
    (k : ℕ) (F : ℝ → ℝ) :
    Measurable (fun ω =>
      ∫ z, candidateRowProduct (candidateEulerBandRowWeight
          (Problem520.harperBlockEndpoint stop) ω T B) z *
        F (candidateRowPowerFrequency Prod.snd z)
        ∂candidateRowPowerMeasure
          (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
            (candidateRowPairDomain
              (candidateCovarianceScreenedHeightSet start (stop - start) W M
                (Finset.Icc (a - start) (stop - start)) ω) d)) k) := by
  apply measurable_of_prime_agreement (Problem520.harperBlockEndpoint stop)
  intro ω ω' h
  rw [screenedHeightSet_eq_of_agreement hst W M h, rowWeight_eq_of_agreement h T B]



theorem candidate_measurable_nearRowEnvelope (start stop a : ℕ) (hst : start ≤ stop)
    (W M T B d : ℝ) (k N : ℕ) :
    Measurable (candidateEulerBandNearRowEnvelope start stop a W M T B d k N) :=
  candidate_measurable_screened_pairedEuler_frequency_weight start stop a hst W M T B d k
    (fun x => ‖candidateRowFourierSum N (-(2 * Real.pi)) x‖)



theorem candidate_measurableSet_degreeControlEvent (start stop a : ℕ) (hst : start ≤ stop)
    (W h M T B d : ℝ) (k N : ℕ) (τ b : ℝ) :
    MeasurableSet (candidateCovarianceDegreeControlEvent start stop a W h M T B d k N τ b) :=
  (measurableSet_le (candidate_measurable_farMass (Problem520.harperBlockEndpoint stop)
    T B h M d) measurable_const).inter
      (measurableSet_le (candidate_measurable_nearRowEnvelope start stop a hst W M T B d k N)
        measurable_const)

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNormalizedDegree.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144




theorem candidate_normalized_rawCovariance_bad_degree_le_of_control
    (start stop a : ℕ) (W h M d : ℝ) {T B θ b : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hθ : 0 < θ) (N k : ℕ)
    {ω : Problem520.Omega}
    (hω : ω ∈ candidateCovarianceDegreeControlEvent start stop a W h M T B d k N
      ((2 * Real.pi) ^ 2 * θ) b)
    (u v : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hret : S ⊆ candidateCovarianceScreenedHeightSet
      start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω)
    (hann : ∀ t ∈ S, h ≤ |t|) :
    (((range N).filter fun j : ℕ => θ ≤ |(2 * Real.pi)⁻¹ ^ 2 *
      (candidateEulerBandRawCovariance (Problem520.harperBlockEndpoint stop) ω
        T B u (v + j * (2 * Real.pi)) S).re|).card : ℝ) ≤ b := by
  classical
  have hs : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hb := candidate_rawCovariance_bad_degree_le_of_control start stop a W h M d
    hT hTB (by positivity : 0 < (2 * Real.pi) ^ 2 * θ) N k hω u v hS hret hann
  apply le_trans _ hb
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, ?_⟩
  have hp := (Finset.mem_filter.mp hj).2
  let z := candidateEulerBandRawCovariance (Problem520.harperBlockEndpoint stop) ω
    T B u (v + j * (2 * Real.pi)) S
  have hc : |(2 * Real.pi)⁻¹ ^ 2 * z.re| ≤ ‖z‖ / (2 * Real.pi) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 2)]
    have h := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z)
      (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 2)
    simpa only [inv_pow, div_eq_mul_inv, mul_comm] using h
  have ht := (le_div_iff₀ hs).mp (hp.trans hc)
  simpa only [z, mul_comm] using ht

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRetainedVarianceLower.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144




theorem candidate_exists_retainedWhite_variance_lower_probability :
    ∃ delta : ℝ, 0 < delta ∧ ∀ α β : ℝ, 1 < α → α ≤ 2 → α ≤ β →
      ∀ (q : Finset ℕ) (η : q → Bool), ∃ v > 0,
        ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, ∀ u : Fin n → ℝ,
          (∀ i, u i ∈ Icc (α * T) (β * T)) →
          ∀ y start N depth M : ℕ, ∀ W : ℝ, ∀ s : Finset ℕ,
          ∀ H B : ℝ, (M : ℝ) ≤ H → 0 < H →
          (∀ i, u i ≤ B) → (∀ i, ⌊Real.exp (u i - T)⌋₊ ≤ y) →
          let vT := v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)
          delta - (candidateCylinderLaw q η).real
              (candidateCovarianceCommonMeshEvent start N M W)ᶜ -
            (8 / vT) *
              ((∫ ω, candidateCovarianceRetainedError y start N depth M W T s ω ∂mu) +
                ∫ ω, candidateEulerBandWhiteTotalError y u H T B ω ∂mu) /
                mu.real (candidateCylinder q η) ≤
            (candidateCylinderLaw q η).real
              (candidateRetainedWhiteVarianceFloor y start N depth M W s u T B (vT / 4)) := by
  obtain ⟨delta, hdelta, hvar⟩ := candidate_exists_squarefree_white_variance_lower_probability
  refine ⟨delta, hdelta, ?_⟩
  intro α β hα hα2 hαβ q η
  obtain ⟨v, hv, hvar⟩ := hvar α β hα hα2 hαβ q η
  refine ⟨v, hv, ?_⟩
  filter_upwards [hvar, eventually_ge_atTop (1 : ℝ)] with T hvar hT
  intro n u hpoints y start N depth M W s H B hH hH0 hu hy
  have hvT : 0 < v * (1 + Real.log T) ^ (-(1 : ℝ) / 2) :=
    mul_pos hv (Real.rpow_pos_of_pos (by linarith [Real.log_nonneg hT]) _)
  have h := candidate_retainedWhiteVariance_probability_ge q η y start N depth M W s u
    hH hH0 (by linarith : 0 < T) B hu hy hvT
  have hp := hvar n u hpoints
  dsimp only
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceCrossingThreshold.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144



theorem candidate_eventually_covarianceThreshold_le_retained_half_variance
    {v : ℝ} (hv : 0 < v) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ (-(3 : ℝ) / 5) ≤
      (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / 8 := by
  have hz : Tendsto (fun T : ℝ => (2 : ℝ) ^ ((1 : ℝ) / 2) *
      Real.log T ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      Real.tendsto_log_atTop).const_mul ((2 : ℝ) ^ ((1 : ℝ) / 2))
    convert h using 1 <;> norm_num
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_order.mp hz).2 (v / 8) (by positivity)] with T hq hsmall
  let q := Real.log T
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hx : 0 < 1 + q := by linarith
  have hb : q ^ (-(3 : ℝ) / 5) * (1 + q) ^ ((1 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2) * q ^ (-(1 : ℝ) / 10) := by
    calc
      _ ≤ q ^ (-(3 : ℝ) / 5) * (2 * q) ^ ((1 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq0.le _)
        exact Real.rpow_le_rpow hx.le (by dsimp [q]; linarith) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq0.le]
        rw [show q ^ (-(3 : ℝ) / 5) *
          ((2 : ℝ) ^ ((1 : ℝ) / 2) * q ^ ((1 : ℝ) / 2)) =
          (2 : ℝ) ^ ((1 : ℝ) / 2) *
            (q ^ (-(3 : ℝ) / 5) * q ^ ((1 : ℝ) / 2)) by ring,
          ← Real.rpow_add hq0]
        norm_num
  have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hx ((1 : ℝ) / 2))).mpr
    (hb.trans hsmall.le)
  have he : (v / 8) / (1 + q) ^ ((1 : ℝ) / 2) =
      v * (1 + q) ^ (-(1 : ℝ) / 2) / 8 := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hx.le]
    ring
  exact hdiv.trans_eq he

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianScheduledSize.lean.
section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Erdos.Problem1144




theorem candidate_eventually_loglog_threshold_add_comparison_margins_le
    {A : ℝ} (hA : 0 ≤ A) (ℓ : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      A * Real.log (1 + Real.log T) ^ ℓ + Real.log (Real.log T) ^ 3 +
        T ^ (-(1 : ℝ) / 2) ≤ (A + 2) * Real.log (1 + Real.log T) ^ (max ℓ 3) := by
  have hL : Tendsto (fun T : ℝ => Real.log (1 + Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 Real.tendsto_log_atTop)
  filter_upwards [hL.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with T hL hq hT
  have hq0 : 0 < Real.log T := by linarith
  have hlog : Real.log (Real.log T) ≤ Real.log (1 + Real.log T) :=
    Real.log_le_log hq0 (by linarith)
  have hp := pow_le_pow_right₀ hL (le_max_left ℓ 3)
  have hp3 := pow_le_pow_right₀ hL (le_max_right ℓ 3)
  have hmargin : Real.log (Real.log T) ^ 3 ≤ Real.log (1 + Real.log T) ^ (max ℓ 3) :=
    (pow_le_pow_left₀ (Real.log_nonneg hq) hlog 3).trans hp3
  have hsmall : T ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hone : 1 ≤ Real.log (1 + Real.log T) ^ (max ℓ 3) := one_le_pow₀ hL
  nlinarith [mul_le_mul_of_nonneg_left hp hA]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledDegree.lean.
section

open Filter MeasureTheory
open scoped Topology

namespace Erdos.Problem1144
noncomputable section




def candidateCovarianceScheduledDegreeControl (J : ℕ) (β κ T : ℝ) : Set Problem520.Omega :=
  candidateCovarianceDegreeControlEvent
    (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
    (candidateCovarianceScheduleStrong J T) (Real.log T)
    (candidateCovarianceScheduleLowerHeight T) (candidateCovarianceScheduleHeight T)
    T (β * T) (candidateCovarianceScheduleWidth T) (candidateCovarianceScheduleOrder T)
    (candidateScheduleM κ T) ((2 * Real.pi) ^ 2 * Real.log T ^ (-(3 : ℝ) / 5))
    (T ^ ((4 : ℝ) / 5) / 2)






theorem candidate_eventually_covarianceSchedule_degreeBudget_le_floor :
    ∀ᶠ T : ℝ in atTop,
      T ^ ((4 : ℝ) / 5) / 2 ≤ (⌊T ^ ((4 : ℝ) / 5)⌋₊ : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : 0 < (4 : ℝ) / 5)).eventually_ge_atTop 2]
    with T hT
  have hf := Nat.lt_floor_add_one (T ^ ((4 : ℝ) / 5))
  linarith


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScreenDegree.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144



theorem candidate_screenWhiteKernel_covariance_eq_normalized_raw
    (Y : ℕ) (ω : Problem520.Omega) {S : Set ℝ} (hS : MeasurableSet S)
    (hSym : ∀ t, t ∈ S ↔ -t ∈ S) (M : ℝ) (hsub : S ⊆ Icc (-M) M)
    (B u v : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ r, candidateEulerScreenWhiteKernel Y ω S T B u r *
      candidateEulerScreenWhiteKernel Y ω S T B v r) =
      (2 * Real.pi)⁻¹ ^ 2 * (candidateEulerBandRawCovariance Y ω T B u v S).re := by
  have h := candidate_eulerScreenWhiteKernel_covariance_eq Y ω hS hSym M hsub B u v hT
  change ((_ : ℝ) : ℂ) =
    (2 * Real.pi : ℂ)⁻¹ ^ 2 * candidateEulerBandRawCovariance Y ω T B u v S at h
  have hc : (2 * Real.pi : ℂ)⁻¹ ^ 2 = (((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc] at h
  have hr := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using hr




theorem candidate_screenWhiteKernel_bad_degree_le_of_control
    (start stop a : ℕ) (W h M d : ℝ) {T B θ b : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hθ : 0 < θ) (N k : ℕ)
    {ω : Problem520.Omega}
    (hω : ω ∈ candidateCovarianceDegreeControlEvent start stop a W h M T B d k N
      ((2 * Real.pi) ^ 2 * θ) b)
    (u v : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hSym : ∀ t, t ∈ S ↔ -t ∈ S)
    (hret : S ⊆ candidateCovarianceScreenedHeightSet
      start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω)
    (hann : ∀ t ∈ S, h ≤ |t|) :
    (((range N).filter fun j : ℕ => θ ≤ |∫ r,
      candidateEulerScreenWhiteKernel (Problem520.harperBlockEndpoint stop) ω S T B u r *
        candidateEulerScreenWhiteKernel (Problem520.harperBlockEndpoint stop) ω S T B
          (v + j * (2 * Real.pi)) r|).card : ℝ) ≤ b := by
  have hsub : S ⊆ Icc (-M) M := fun t ht => abs_le.mp (hret ht).1
  simp_rw [candidate_screenWhiteKernel_covariance_eq_normalized_raw
    (Problem520.harperBlockEndpoint stop) ω hS hSym M hsub B u _ hT]
  exact candidate_normalized_rawCovariance_bad_degree_le_of_control start stop a W h M d
    hT hTB hθ N k hω u v hS hret hann

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledRetained.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceScheduledRetainedCrossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ) (β : ℝ) (u : ι → ℝ) (T : ℝ) (selector : Omega → Finset ι)
    (K : ℝ) (ω : Omega) : ℝ :=
  candidateRetainedEulerWhiteCrossing (candidateEulerTopCutoff T)
    (candidateCovarianceScheduleStart J T) (candidateCovarianceScheduleLength J T)
    (candidateCovarianceScheduleDepth T) (candidateCovarianceScheduleHeight T)
    (Real.log T) (candidateCovarianceScheduleSelected J T) u T (β * T) selector K ω



def candidateCovarianceScheduledRetainedVarianceFloor {ι : Type*}
    (J : ℕ) (β : ℝ) (u : ι → ℝ) (T v : ℝ) : Set Omega :=
  candidateRetainedWhiteVarianceFloor (candidateEulerTopCutoff T)
    (candidateCovarianceScheduleStart J T) (candidateCovarianceScheduleLength J T)
    (candidateCovarianceScheduleDepth T) (candidateCovarianceScheduleHeight T)
    (Real.log T) (candidateCovarianceScheduleSelected J T) u T (β * T) v


theorem candidate_eventually_covarianceSchedule_height_le_cubic (J : ℕ) :
    ∀ᶠ T : ℝ in atTop, (candidateCovarianceScheduleHeight T : ℝ) ≤ T ^ 3 := by
  filter_upwards [candidate_eventually_covarianceSchedule_scalar_bounds J,
    eventually_ge_atTop (1 : ℝ)] with T h hT
  dsimp only at h
  obtain ⟨hq, hT0, hAn, hLn, hMn, hA, hL, hM, hh, hpow, htime, hlogT, hlogL, hU⟩ := h
  have hT3 : T ≤ T ^ 3 := by nlinarith [sq_nonneg (T - 1)]
  linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledGridDegree.lean.
section

open Filter MeasureTheory
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceScheduledGridDegreeControl (J : ℕ) (β T : ℝ) (n : ℕ) :
    Set Omega :=
  candidateCovarianceDegreeControlEvent
    (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
    (candidateCovarianceScheduleStrong J T) (Real.log T)
    (candidateCovarianceScheduleLowerHeight T) (candidateCovarianceScheduleHeight T)
    T (β * T) (candidateCovarianceScheduleWidth T) (candidateCovarianceScheduleOrder T)
    n ((2 * Real.pi) ^ 2 * Real.log T ^ (-(3 : ℝ) / 5)) (T ^ ((4 : ℝ) / 5) / 2)

theorem candidate_measurableSet_scheduledGridDegreeControl (J : ℕ) (β T : ℝ) (n : ℕ)
    (horder : candidateCovarianceScheduleStart J T ≤ candidateEulerTopIndex T) :
    MeasurableSet (candidateCovarianceScheduledGridDegreeControl J β T n) :=
  candidate_measurableSet_degreeControlEvent _ _ _ horder _ _ _ _ _ _ _ _ _ _

private theorem grid_degree_selection_rate :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ β : ℝ, 1 ≤ β →
      ∀ N : ℝ → ℕ, (∀ᶠ T : ℝ in atTop, (N T : ℝ) ≤ T) →
      ∀ s : Finset ℕ, ∀ η : s → Bool,
      Tendsto (fun T : ℝ => (candidateCylinderLaw s η).real
        (candidateCovarianceScheduledGridDegreeControl J β T (N T))ᶜ) atTop (𝓝 0) := by
  obtain ⟨JN, hnear⟩ := candidate_exists_scheduledNearRow_threshold_tendsto_zero
  obtain ⟨JF, hfar⟩ := candidate_exists_scheduledFarMass_threshold_tendsto_zero
  refine ⟨max JN JF, ?_⟩
  intro J hJ β hβ N hN s η
  let c : ℝ := (2 * Real.pi) ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity
  let near (T : ℝ) := ∫ ω, candidateEulerBandNearRowEnvelope
    (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
    (candidateCovarianceScheduleStrong J T) (Real.log T)
    (candidateCovarianceScheduleHeight T) T (β * T)
    (candidateCovarianceScheduleWidth T) (candidateCovarianceScheduleOrder T)
    (N T) ω ∂Problem520.μ
  let far (T : ℝ) := ∫ ω, candidateEulerBandFarMass (candidateEulerTopCutoff T) T (β * T)
    (candidateCovarianceScheduleLowerHeight T) (candidateCovarianceScheduleHeight T)
    (candidateCovarianceScheduleWidth T) ω ∂Problem520.μ
  let raw (T : ℝ) := c * Real.log T ^ (-(3 : ℝ) / 5)
  let budget (T : ℝ) := T ^ ((4 : ℝ) / 5) / 2
  have hn := hnear J ((le_max_left _ _).trans hJ) β c 1 hβ hc (by norm_num) N (by simpa using hN)
  have hf := hfar J ((le_max_right _ _).trans hJ) β hβ
  have hn' : Tendsto (fun T : ℝ => near T /
      (budget T * (raw T / 2) ^ (2 * candidateCovarianceScheduleOrder T))) atTop (𝓝 0) := by
    convert hn.const_mul (2 : ℝ) using 1
    · ext T
      dsimp only [near, budget, raw]
      ring
    · simp
  have hf' : Tendsto (fun T : ℝ => far T / (raw T / 2)) atTop (𝓝 0) := by
    have hh := hf.const_mul (2 / c)
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hq : 0 < Real.log T := Real.log_pos hT
    change (2 / c) * (far T * Real.log T ^ ((3 : ℝ) / 5)) = far T / (raw T / 2)
    dsimp only [raw]
    rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hq.le]
    field_simp
  have hsum := (hn'.add hf').div_const (Problem520.μ.real (candidateCylinder s η))
  simp only [zero_add, zero_div] at hsum
  apply squeeze_zero' (g := fun T : ℝ =>
    (near T / (budget T * (raw T / 2) ^ (2 * candidateCovarianceScheduleOrder T)) +
      far T / (raw T / 2)) / Problem520.μ.real (candidateCylinder s η))
  · exact Filter.Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [candidate_eventually_covarianceSchedule_room J 0,
      eventually_gt_atTop (1 : ℝ)] with T horder hT
    have hTp : 0 < T := by linarith
    have hq : 0 < Real.log T := Real.log_pos hT
    have hTB : T ≤ β * T := by nlinarith only [mul_le_mul_of_nonneg_right hβ hTp.le]
    exact candidate_degreeControl_cylinder_failure_le s η
      (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
      (candidateCovarianceScheduleStrong J T) (by simpa using horder) (Real.log T)
      (candidateCovarianceScheduleLowerHeight T) (candidateCovarianceScheduleHeight T)
      (candidateCovarianceScheduleWidth T) hTp hTB (by positivity)
      (by positivity) (candidateCovarianceScheduleOrder T) (N T)
  · exact hsum



theorem candidate_exists_scheduledGridDegreeControl_uniform_failure :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ β : ℝ, 1 ≤ β →
      ∀ (s : Finset ℕ) (η : s → Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ T →
        (candidateCylinderLaw s η).real
          (candidateCovarianceScheduledGridDegreeControl J β T n)ᶜ ≤ ε := by
  classical
  obtain ⟨J₀, hrate⟩ := grid_degree_selection_rate
  refine ⟨J₀, ?_⟩
  intro J hJ β hβ s η ε hε
  let bad (T : ℝ) (n : ℕ) : Prop := (n : ℝ) ≤ T ∧
    ¬(candidateCylinderLaw s η).real
      (candidateCovarianceScheduledGridDegreeControl J β T n)ᶜ ≤ ε
  let N (T : ℝ) : ℕ := if h : ∃ n, bad T n then h.choose else 0
  have hN : ∀ᶠ T : ℝ in atTop, (N T : ℝ) ≤ T := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    dsimp only [N]
    split_ifs with h
    · exact h.choose_spec.1
    · simpa using hT
  have hh := (hrate J hJ β hβ N hN s η).eventually (gt_mem_nhds hε)
  filter_upwards [hh] with T hT
  intro n hn
  by_contra hbad
  have hex : ∃ n, bad T n := ⟨n, hn, hbad⟩
  have hchosen : ¬(candidateCylinderLaw s η).real
      (candidateCovarianceScheduledGridDegreeControl J β T (N T))ᶜ ≤ ε := by
    simpa only [N, dif_pos hex] using hex.choose_spec.2
  exact hchosen hT.le

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRetainedDegree.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144




theorem candidate_retainedWhiteKernel_bad_degree_le_of_control
    (start stop a depth M : ℕ) (W d : ℝ) {T B θ b : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hθ : 0 < θ) (Ngrid k : ℕ)
    {ω : Problem520.Omega}
    (hω : ω ∈ candidateCovarianceDegreeControlEvent start stop a W
      ((1 / 2 : ℝ) ^ (depth + 1)) M T B d k Ngrid ((2 * Real.pi) ^ 2 * θ) b)
    (u v : ℝ) :
    (((range Ngrid).filter fun j : ℕ => θ ≤ |∫ r,
      candidateEulerScreenWhiteKernel (Problem520.harperBlockEndpoint stop) ω
        (candidateCovarianceRetainedFrequencySet start (stop - start) depth M W
          (Finset.Icc (a - start) (stop - start)) ω) T B u r *
      candidateEulerScreenWhiteKernel (Problem520.harperBlockEndpoint stop) ω
        (candidateCovarianceRetainedFrequencySet start (stop - start) depth M W
          (Finset.Icc (a - start) (stop - start)) ω) T B
        (v + j * (2 * Real.pi)) r|).card : ℝ) ≤ b := by
  apply candidate_screenWhiteKernel_bad_degree_le_of_control
    start stop a W ((1 / 2 : ℝ) ^ (depth + 1)) M d hT hTB hθ Ngrid k hω u v
    (candidate_measurableSet_retainedFrequencySet start (stop - start) depth M W
      (Finset.Icc (a - start) (stop - start)) ω)
  · intro t
    exact (candidate_mem_retainedFrequencySet_neg start (stop - start) depth M W
      (Finset.Icc (a - start) (stop - start)) ω t).symm
  · intro t ht
    exact ht.2
  · intro t ht
    exact ht.1.1.le

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledRetainedVariance.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section

private theorem variance_loss_tendsto_zero {E : ℝ → ℝ}
    (hE : Tendsto (fun T => E T * Real.log T ^ ((1 : ℝ) / 2)) atTop (𝓝 0))
    (hn : ∀ᶠ T : ℝ in atTop, 0 ≤ E T)
    {C v d : ℝ} (hC : 0 ≤ C) (hv : 0 < v) (hd : 0 < d) :
    Tendsto (fun T : ℝ =>
      (8 / (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2))) *
        (E T + C / T ^ 2) / d)
      atTop (𝓝 0) := by
  have hct : Tendsto (fun T : ℝ => C / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := (hE.add hct).const_mul (16 / (v * d))
  simp only [add_zero, mul_zero] at hl
  apply squeeze_zero' _ _ hl
  · filter_upwards [hn, eventually_ge_atTop (1 : ℝ)] with T hET hT
    have hs : 0 < 1 + Real.log T := by linarith [Real.log_nonneg hT]
    positivity
  · filter_upwards [hn,
      eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T hET hT1 hq1
    have hT : 0 < T := by linarith
    have hq : 0 < Real.log T := by linarith
    have hs : 0 < 1 + Real.log T := by linarith
    have hscale : (1 + Real.log T) ^ ((1 : ℝ) / 2) ≤
        2 * Real.log T ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hh := Real.sqrt_le_sqrt (show 1 + Real.log T ≤ 4 * Real.log T by linarith)
      simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by norm_num] using hh
    have htime : Real.log T ^ ((1 : ℝ) / 2) ≤ T := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_iff.mpr
      refine ⟨hT.le, ?_⟩
      have hh := Real.log_le_self hT.le
      nlinarith
    have hp : (C / T ^ 2) *
        Real.log T ^ ((1 : ℝ) / 2) ≤ C / T := by
      calc
        _ = C * Real.log T ^ ((1 : ℝ) / 2) / T ^ 2 := by ring
        _ ≤ C * T / T ^ 2 := by gcongr
        _ = C / T := by field_simp
    have hp0 : 0 ≤ E T + C / T ^ 2 := by positivity
    have he :
        (8 / (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2))) *
          (E T + C / T ^ 2) / d =
        (8 / (v * d)) * (E T + C / T ^ 2) *
          (1 + Real.log T) ^ ((1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hs.le]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    rw [he]
    calc
      _ ≤ (8 / (v * d)) * (E T + C / T ^ 2) *
          (2 * Real.log T ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (16 / (v * d)) * (E T * Real.log T ^ ((1 : ℝ) / 2) +
          (C / T ^ 2) * Real.log T ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hp) (by positivity)




theorem candidate_exists_scheduledRetainedVariance_probability_linear_grid :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ α β : ℝ, 1 < α → α ≤ β → β < 4 / 3 →
      ∀ (s : Finset ℕ) (η : s → Bool), ∃ v > 0,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        ∀ n : ℕ, (n : ℝ) ≤ T → ∀ u : Fin n → ℝ,
        (∀ i, u i ∈ Icc (α * T) (β * T)) →
        δ - ε ≤ (candidateCylinderLaw s η).real
          (candidateCovarianceScheduledRetainedVarianceFloor J β u T
            ((v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / 4)) := by
  obtain ⟨δ, hδ, hvar⟩ := candidate_exists_retainedWhite_variance_lower_probability
  obtain ⟨J₀, herr⟩ := candidate_exists_scheduledRetainedError_decay
  obtain ⟨C, hC, hperron⟩ := candidate_exists_topEulerBandWhiteTotalError_bound
  refine ⟨δ, hδ, J₀, ?_⟩
  intro J hJ α β hα hαβ hβ s η
  obtain ⟨v, hv, hvar⟩ := hvar α β hα (by linarith) hαβ s η
  refine ⟨v, hv, ?_⟩
  intro ε hε
  let E := fun T => ∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu
  let d := mu.real (candidateCylinder s η)
  let mesh := fun T => (candidateCylinderLaw s η).real
    (candidateCovarianceCommonMeshEvent (candidateCovarianceScheduleStart J T)
      (candidateCovarianceScheduleLength J T) (candidateCovarianceScheduleHeight T)
      (Real.log T))ᶜ
  have hd : 0 < d := ENNReal.toReal_pos (mu_candidateCylinder_ne_zero s η) (measure_ne_top _ _)
  have hEn : ∀ᶠ T : ℝ in atTop, 0 ≤ E T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact integral_nonneg fun ω => candidate_retainedError_nonneg _ _ _ _ _ _ hT.le _ ω
  have he := variance_loss_tendsto_zero (herr J hJ).1 hEn hC.le hv hd
  have hmesh : Tendsto mesh atTop (𝓝 0) :=
    candidate_cylinder_scheduledCommonMesh_failure_tendsto_zero J s η
  have hl := hmesh.add he
  simp only [add_zero] at hl
  filter_upwards [hvar, hl.eventually (gt_mem_nhds hε),
    candidate_eventually_covarianceSchedule_height_le_cubic J,
    eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with T hvT hsmall hH hTbase hT1
  intro n hn u hpoints
  have hT : 0 < T := by linarith
  have hu (i : Fin n) : u i ≤ β * T := (hpoints i).2
  have hu2 (i : Fin n) : u i ≤ 3 / 2 * T :=
    (hu i).trans (mul_le_mul_of_nonneg_right (by linarith : β ≤ 3 / 2) hT.le)
  have hy (i : Fin n) : ⌊Real.exp (u i - T)⌋₊ ≤ candidateEulerTopCutoff T :=
    candidateEulerTopCutoff_covers_prefix hTbase (hu2 i)
  have hp := hperron u T (T ^ 3) (β * T) hTbase (pow_pos hT _) hu2 hu
  simp only [Fintype.card_fin] at hp
  have hp' : (∫ ω, candidateEulerBandWhiteTotalError (candidateEulerTopCutoff T)
      u (T ^ 3) T (β * T) ω ∂mu) ≤ C / T ^ 2 := by
    apply hp.trans
    calc
      _ ≤ C * T / T ^ 3 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn hC.le) (by positivity)
      _ = _ := by field_simp
  have hs : 0 < 1 + Real.log T := by linarith [Real.log_nonneg hT1]
  have hvscale : 0 < v * (1 + Real.log T) ^ (-(1 : ℝ) / 2) :=
    mul_pos hv (Real.rpow_pos_of_pos hs _)
  have hb := hvT n u hpoints
    (candidateEulerTopCutoff T) (candidateCovarianceScheduleStart J T)
    (candidateCovarianceScheduleLength J T) (candidateCovarianceScheduleDepth T)
    (candidateCovarianceScheduleHeight T) (Real.log T) (candidateCovarianceScheduleSelected J T)
    (T ^ 3) (β * T) hH (pow_pos hT _) hu hy
  have hcost := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (E T)) hp')
      (show 0 ≤ 8 / (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) by positivity)) hd.le
  change mesh T + (8 / (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2))) *
    (E T + C / T ^ 2) / d < ε at hsmall
  change δ - mesh T - (8 / (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2))) *
    (E T + ∫ ω, candidateEulerBandWhiteTotalError (candidateEulerTopCutoff T) u
      (T ^ 3) T (β * T) ω ∂mu) / d ≤
      (candidateCylinderLaw s η).real (candidateCovarianceScheduledRetainedVarianceFloor
        J β u T ((v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / 4)) at hb
  change δ - ε ≤ (candidateCylinderLaw s η).real
    (candidateCovarianceScheduledRetainedVarianceFloor J β u T
      ((v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / 4))
  linarith


end
end Erdos.Problem1144

end
