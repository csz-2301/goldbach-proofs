import Conjectures.Erdos.P1144.Part49
import Conjectures.Erdos.P1144.Part08
import Conjectures.Erdos.P1144.Part47
import Conjectures.Erdos.P1144.Part38
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.P1144.Part39
import Conjectures.Erdos.P1144.Part48
import Conjectures.Erdos.P1144.Part37
import Conjectures.Erdos.P1144.Part40
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part45
import Conjectures.Erdos.P1144.Part27

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTwoHeightScheduled.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open Erdos.Problem520
open scoped BigOperators Topology

namespace Erdos.Problem1144


noncomputable def candidateRankinScheduledOscillation (y j : ℕ) (a τ : ℝ) : ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    Real.cos (τ * Real.log (p.1 : ℝ)) / p.1 * (p.1 : ℝ) ^ (-a)

private theorem candidate_rankinScheduledOscillation_eq
    {y j : ℕ} (hy : harperBlockEndpoint (j + 1) ≤ y) (a τ : ℝ) :
    candidateRankinScheduledOscillation y j a τ =
      ∑ p ∈ (Finset.Ioc (harperBlockEndpoint j) (harperBlockEndpoint (j + 1))).filter Nat.Prime,
        Real.cos (τ * Real.log (p : ℝ)) / p * (p : ℝ) ^ (-a) := by
  unfold candidateRankinScheduledOscillation
  let e : HarperPrimeIndex y ↪ ℕ := Function.Embedding.subtype _
  calc
    _ = ∑ p ∈ (harperScheduledPrimeBlock y j).map e,
        Real.cos (τ * Real.log (p : ℝ)) / p * (p : ℝ) ^ (-a) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by
      rw [map_harperScheduledPrimeBlock_eq_freshPrimes hy,
        freshPrimes_eq_Ioc_filter_prime]


theorem candidate_exists_rankinScheduledOscillation_rawPNT_bound :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ j : ℕ, J ≤ j → ∀ y : ℕ, harperBlockEndpoint (j + 1) ≤ y →
        ∀ a τ : ℝ, 0 ≤ a → τ ≠ 0 →
          |candidateRankinScheduledOscillation y j a τ| ≤
            harperScheduledRawOscillationEnvelope c C j τ := by
  obtain ⟨c, hc, C, hC, X₀, hX₀two, hosc⟩ :=
    candidate_exists_mediumPNT_rankinPrimeOscillation_bound
  obtain ⟨NX, hNX⟩ := exists_nat_ge X₀
  have hend : Tendsto harperBlockEndpoint atTop atTop :=
    strictMono_harperBlockEndpoint.tendsto_atTop
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hend.eventually_ge_atTop NX)
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro j hJj y hy a tau ha htau
  have hNXj : NX ≤ harperBlockEndpoint j := hJ j hJj
  have hXj : X₀ ≤ (harperBlockEndpoint j : ℝ) :=
    hNX.trans (by exact_mod_cast hNXj)
  have hA2 : 2 ≤ harperBlockEndpoint j :=
    (by have := harperBlockEndpoint_ge_sixteen j; omega)
  have hAB : harperBlockEndpoint j ≤ harperBlockEndpoint (j + 1) :=
    monotone_harperBlockEndpoint (by omega)
  rw [candidate_rankinScheduledOscillation_eq hy a tau]
  exact hosc _ _ hXj hA2 hAB a tau ha htau


theorem candidate_exists_rankinScheduledDyadicOscillationBounds :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ d j y : ℕ, J + d ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ a : ℝ, 0 ≤ a → ∀ t u : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ 1 →
              |u - t| *
                  Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤ 1 →
                |candidateRankinScheduledOscillation y j a (2 * u)| ≤
                  harperScheduledDyadicOscillationEnvelope d c C j := by
  obtain ⟨c, hc, C, hC, Jraw, hraw⟩ :=
    candidate_exists_rankinScheduledOscillation_rawPNT_bound
  let J := max Jraw 3
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro d j y hj hy a ha t u htLower htUpper hmesh
  have hjRaw : Jraw ≤ j := by
    have : Jraw ≤ J := le_max_left _ _
    omega
  have hjd : d + 3 ≤ j := by
    have : 3 ≤ J := le_max_right _ _
    omega
  let delta : ℝ := harperScheduledThetaEnvelope c C j
  let ell : ℝ := invLog (harperBlockEndpoint j)
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    exact harperScheduledThetaEnvelope_nonneg hC.le j
  have hell0 : 0 ≤ ell := (invLog_harperBlockEndpoint_pos j).le
  have hell1 : ell ≤ 1 := invLog_harperBlockEndpoint_le_one j
  have hlogSucc : 0 < Real.log (harperBlockEndpoint (j + 1) : ℝ) :=
    Real.log_pos (by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
        (harperBlockEndpoint_ge_sixteen (j + 1)))
  have hdisp : |u - t| ≤
      invLog (harperBlockEndpoint (j + 1)) := by
    unfold invLog
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hlogSucc).2 (by simpa using hmesh)
  have hscale := invLog_harperBlockEndpoint_succ_le_dyadic hjd
  have hdispDyadic : |u - t| ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ d := hdisp.trans hscale
  have hqpos : 0 < (1 / 2 : ℝ) ^ d := by positivity
  have hreverse := abs_sub_abs_le_abs_sub t u
  rw [abs_sub_comm t u] at hreverse
  have htLower' : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d < |t| := by
    rw [pow_succ] at htLower
    simpa [mul_comm] using htLower
  have huLower : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d < |u| := by
    linarith
  have huPos : 0 < |u| := lt_of_lt_of_le (mul_pos (by norm_num) hqpos) huLower.le
  have hquarterInv :
      ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d)⁻¹ =
        4 * (2 : ℝ) ^ d := by
    rw [one_div_pow]
    field_simp
  have huInv : |u|⁻¹ ≤ 4 * (2 : ℝ) ^ d := by
    calc
      |u|⁻¹ ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d)⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) hqpos) huLower.le
      _ = 4 * (2 : ℝ) ^ d := hquarterInv
  have hboundary : 2 / |2 * u| ≤ 4 * (2 : ℝ) ^ d := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 / (2 * |u|) = |u|⁻¹ := by field_simp
      _ ≤ 4 * (2 : ℝ) ^ d := huInv
  have hqle : (1 / 2 : ℝ) ^ d ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have huUpper : |u| ≤ 2 := by
    have hutriangle : |u| ≤ |u - t| + |t| := by
      calc
        |u| = |(u - t) + t| := by ring_nf
        _ ≤ |u - t| + |t| := abs_add_le _ _
    linarith
  have htauUpper : |2 * u| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have htau : 2 * u ≠ 0 := by
    intro hzero
    have : u = 0 := by linarith
    rw [this, abs_zero] at huPos
    exact lt_irrefl 0 huPos
  have hbase := hraw j hjRaw y hy a (2 * u) ha htau
  have hratio :
      ((harperBlockEndpoint (j + 1) : ℝ) /
          harperBlockEndpoint j) = (harperBlockEndpoint j : ℝ) := by
    rw [harperBlockEndpoint_succ]
    push_cast
    have hAne : (harperBlockEndpoint j : ℝ) ≠ 0 := by
      exact_mod_cast (harperBlockEndpoint_pos j).ne'
    field_simp
  have hlogCancel :
      Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
          harperBlockEndpoint j) * ell = 1 := by
    rw [hratio]
    dsimp [ell, invLog]
    exact mul_inv_cancel₀
      (Real.log_pos (by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
          (harperBlockEndpoint_ge_sixteen j))).ne'
  change |candidateRankinScheduledOscillation y j a (2 * u)| ≤ _
  calc
    |candidateRankinScheduledOscillation y j a (2 * u)| ≤
        (2 / |2 * u| + 2 * delta +
          delta * (1 + |2 * u|) *
            Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
              harperBlockEndpoint j)) * ell := by
      simpa only [harperScheduledRawOscillationEnvelope, delta, ell,
        harperScheduledThetaEnvelope] using hbase
    _ = (2 / |2 * u|) * ell + 2 * delta * ell +
        delta * (1 + |2 * u|) *
          (Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
            harperBlockEndpoint j) * ell) := by ring
    _ = (2 / |2 * u|) * ell + 2 * delta * ell +
        delta * (1 + |2 * u|) := by rw [hlogCancel, mul_one]
    _ ≤ (4 * (2 : ℝ) ^ d) * ell + 2 * delta + 5 * delta := by
      have hfirst := mul_le_mul_of_nonneg_right hboundary hell0
      have hsecond : 2 * delta * ell ≤ 2 * delta := by nlinarith
      have hthird : delta * (1 + |2 * u|) ≤ 5 * delta := by
        nlinarith
      linarith
    _ = harperScheduledDyadicOscillationEnvelope d c C j := by
      dsimp [ell, delta, harperScheduledDyadicOscillationEnvelope]
      ring




theorem candidate_rankinScheduledCovariance_le_of_oscillation
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t s u v Bdiff Bsum : ℝ)
    (hdiff : |candidateRankinScheduledOscillation y j a (u - v)| ≤ Bdiff)
    (hsum : |candidateRankinScheduledOscillation y j a (u + v)| ≤ Bsum) :
    |harperRankinTwoHeightBlockCoordinateCovariance y
      (harperScheduledPrimeBlock y j) a ha t s u v| ≤
      (1 / 2 : ℝ) * (Bdiff + Bsum) + 256 * harperScheduledSquareMass y j := by
  let C := ∑ p ∈ harperScheduledPrimeBlock y j,
    Real.cos (u * Real.log (p.1 : ℝ)) * Real.cos (v * Real.log (p.1 : ℝ)) *
      (p.1 : ℝ)⁻¹ * (p.1 : ℝ) ^ (-a)
  have happrox : |harperRankinTwoHeightBlockCoordinateCovariance y
      (harperScheduledPrimeBlock y j) a ha t s u v - C| ≤
      256 * harperScheduledSquareMass y j := by
    unfold harperRankinTwoHeightBlockCoordinateCovariance
    dsimp only [C, harperScheduledSquareMass]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p hp
    exact abs_harperRankinTwoHeightPrimeCoordinateCovariance_sub_weightedCosine_le
      (Nat.prime_of_mem_primesBelow p.property)
      (sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp) ha t s u v
  have hCeq : C = (1 / 2 : ℝ) *
      (candidateRankinScheduledOscillation y j a (u - v) +
        candidateRankinScheduledOscillation y j a (u + v)) := by
    dsimp only [C, candidateRankinScheduledOscillation]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [cosine_mul_cosine_eq_half_difference_add_sum]
    ring
  have hC : |C| ≤ (1 / 2 : ℝ) * (Bdiff + Bsum) := by
    rw [hCeq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hdiff hsum))
      (by norm_num)
  have htri := abs_sub_le
    (harperRankinTwoHeightBlockCoordinateCovariance y
      (harperScheduledPrimeBlock y j) a ha t s u v) C 0
  rw [sub_zero, sub_zero] at htri
  linarith

theorem candidate_exists_rankinScheduledCovariance_dyadicShell_bound :
    ∃ c > 0, ∃ C > 0, ∃ J : Nat,
      ∀ r j y : Nat, J + (r + 1) ≤ j →
        Problem520.harperBlockEndpoint (j + 1) ≤ y →
          ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (r + 1) < |t - s| →
                |harperRankinTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) a ha t s t s| ≤
                  (1 / 2 : Real) *
                    (Problem520.harperScheduledDyadicOscillationEnvelope
                        (r + 1) c C j +
                      Problem520.harperScheduledDyadicOscillationEnvelope
                        1 c C j) +
                    256 * Problem520.harperScheduledSquareMass y j := by
  obtain ⟨c, hc, C, hC, J, hosc⟩ :=
    candidate_exists_rankinScheduledDyadicOscillationBounds
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro r j y hj hy a ha t ht s hs hsep
  have htBand : (1 / 3 : Real) ≤ t ∧ t ≤ 1 / 2 := ht
  have hsBand : (1 / 3 : Real) ≤ s ∧ s ≤ 1 / 2 := hs
  let udiff : Real := (t - s) / 2
  let usum : Real := (t + s) / 2
  have hudiffLower :
      (1 / 2 : Real) ^ ((r + 1) + 1) < |udiff| := by
    calc
      (1 / 2 : Real) ^ ((r + 1) + 1) =
          (1 / 2 : Real) ^ (r + 1) / 2 := by
        rw [pow_succ]
        ring
      _ < |t - s| / 2 := div_lt_div_of_pos_right hsep (by norm_num)
      _ = |udiff| := by
        dsimp only [udiff]
        rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
  have hdiffAbs : |t - s| ≤ (1 / 6 : Real) := by
    rw [abs_le]
    constructor <;> linarith
  have hudiffUpper : |udiff| ≤ 1 := by
    dsimp only [udiff]
    rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
    linarith
  have husumPos : 0 < usum := by
    dsimp only [usum]
    linarith
  have husumLower : (1 / 2 : Real) ^ (1 + 1) < |usum| := by
    rw [abs_of_pos husumPos]
    dsimp only [usum]
    norm_num
    linarith
  have husumUpper : |usum| ≤ 1 := by
    rw [abs_of_pos husumPos]
    dsimp only [usum]
    linarith
  have hjSum : J + 1 ≤ j := by omega
  have hdiffBound := hosc (r + 1) j y hj hy a ha udiff udiff
    hudiffLower hudiffUpper (by simp)
  have hsumBound := hosc 1 j y hjSum hy a ha usum usum
    husumLower husumUpper (by simp)
  apply candidate_rankinScheduledCovariance_le_of_oscillation
    y j ha t s t s
  · simpa only [udiff, show 2 * ((t - s) / 2) = t - s by ring] using
      hdiffBound
  · simpa only [usum, show 2 * ((t + s) / 2) = t + s by ring] using
      hsumBound


private theorem rankinGeometricCovarianceBudget {a b e s u v r : ℝ}
    (hraw : r ≤ (1 / 2 : ℝ) * (u + v) + 256 * s)
    (hu : u ≤ 4 * a + 7 * e) (hv : v ≤ 4 * b + 7 * e) :
    r ≤ 2 * a + 2 * b + 7 * e + 256 * s := by
  linarith

theorem candidate_exists_rankinScheduledCovariance_postCoherence_geometric :
    ∃ c > 0, ∃ C > 0, ∃ J : Nat,
      ∀ r j y : Nat, J + (r + 1) ≤ j →
        Problem520.harperBlockEndpoint (j + 1) ≤ y →
          ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (r + 1) < |t - s| →
                |harperRankinTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) a ha t s t s| ≤
                  2 * (1 / 2 : Real) ^ (j - (r + 1)) +
                    2 * (1 / 2 : Real) ^ (j - 1) +
                    7 * Problem520.harperScheduledThetaEnvelope c C j +
                    256 * Problem520.harperScheduledSquareMass y j := by
  obtain ⟨c, hc, C, hC, J, hcov⟩ :=
    candidate_exists_rankinScheduledCovariance_dyadicShell_bound
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro r j y hj hy a ha t ht s hs hsep
  have hrj : r + 1 ≤ j := by omega
  have h1j : 1 ≤ j := by omega
  have hraw := hcov r j y hj hy a ha t ht s hs hsep
  have hdiff := harperScheduledDyadicOscillationEnvelope_le_geometric
    (c := c) (C := C) hrj
  have hsum := harperScheduledDyadicOscillationEnvelope_le_geometric
    (c := c) (C := C) h1j
  exact rankinGeometricCovarianceBudget hraw hdiff hsum




theorem candidate_exists_rankinScheduledCovariance_postCoherence_small
    {ε : Real} (hε : 0 < ε) :
    ∃ J : Nat, ∀ r j y : Nat, J + (r + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              |harperRankinTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) a ha t s t s| < ε := by
  obtain ⟨c, hc, C, hC, Jcov, hcov⟩ :=
    candidate_exists_rankinScheduledCovariance_postCoherence_geometric
  obtain ⟨c', hc', C', hC', Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  have hgeomTendsto : Tendsto
      (fun k : Nat ↦ 2 * (1 / 2 : Real) ^ k) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : Real) ≤ 1 / 2)
        (by norm_num : (1 / 2 : Real) < 1))
  have hthetaTendsto : Tendsto
      (Problem520.harperScheduledThetaEnvelope c C) atTop (nhds 0) :=
    (Problem520.summable_harperScheduledThetaEnvelope hc hC.le).tendsto_atTop_zero
  have hsquareTendsto : Tendsto Problem520.harperScheduledSquareEnvelope
      atTop (nhds 0) :=
    Problem520.summable_harperScheduledSquareEnvelope.tendsto_atTop_zero
  have hgeomEventually : ∀ᶠ k : Nat in atTop,
      2 * (1 / 2 : Real) ^ k < ε / 4 :=
    (tendsto_order.mp hgeomTendsto).2 _ (by linarith)
  have hthetaEventually : ∀ᶠ k : Nat in atTop,
      Problem520.harperScheduledThetaEnvelope c C k < ε / 28 :=
    (tendsto_order.mp hthetaTendsto).2 _ (by linarith)
  have hsquareEventually : ∀ᶠ k : Nat in atTop,
      Problem520.harperScheduledSquareEnvelope k < ε / 1024 :=
    (tendsto_order.mp hsquareTendsto).2 _ (by linarith)
  obtain ⟨Jgeom, hgeom⟩ := Filter.eventually_atTop.1 hgeomEventually
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1 hthetaEventually
  obtain ⟨Jsquare, hsquare⟩ := Filter.eventually_atTop.1 hsquareEventually
  let J := max Jcov (max Jerr (max Jgeom (max Jtheta Jsquare)))
  refine ⟨J, ?_⟩
  intro r j y hj hy a ha t ht s hs hsep
  have hJcov : Jcov + (r + 1) ≤ j := by
    have : Jcov ≤ J := le_max_left _ _
    omega
  have hJerr : Jerr ≤ j := by
    have : Jerr ≤ J := (le_max_left Jerr _).trans (le_max_right Jcov _)
    omega
  have hJgeomDiff : Jgeom ≤ j - (r + 1) := by
    have : Jgeom ≤ J :=
      (le_max_left Jgeom _).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hJgeomSum : Jgeom ≤ j - 1 := by
    have : Jgeom ≤ J :=
      (le_max_left Jgeom _).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hJtheta : Jtheta ≤ j := by
    have : Jtheta ≤ J :=
      ((le_max_left Jtheta Jsquare).trans (le_max_right Jgeom _)).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hJsquare : Jsquare ≤ j := by
    have : Jsquare ≤ J :=
      ((le_max_right Jtheta Jsquare).trans (le_max_right Jgeom _)).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hraw := hcov r j y hJcov hy a ha t ht s hs hsep
  have hgeomDiff := hgeom (j - (r + 1)) hJgeomDiff
  have hgeomSum := hgeom (j - 1) hJgeomSum
  have hthetaSmall := htheta j hJtheta
  have hsquareBound : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j :=
    (herr j hJerr y hy).2.2
  have hsquareSmall := hsquare j hJsquare
  nlinarith






end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRowPairing.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateRowProduct {X : Type*} {k : ℕ} (f : X → ℝ)
    (z : (Fin k → X) × (Fin k → X)) : ℝ :=
  (∏ i, f (z.1 i)) * ∏ i, f (z.2 i)



def candidateEulerBandSquaredWeight (Y : ℕ) (ω : Omega) (t : ℝ) : ℝ :=
  Problem520.harperEulerDensity Y ω t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)


theorem candidate_critical_rankinDensity_eq (Y : ℕ) (ω : Omega) (t : ℝ) :
    harperRankinEulerDensity Y 0 ω t = Problem520.harperEulerDensity Y ω t := by
  unfold harperRankinEulerDensity Problem520.harperEulerDensity
  apply Finset.prod_congr rfl
  intro p hp
  simp only [harperRankinEulerFactor, Problem520.harperEulerFactor,
    harperRankinEulerRadius_zero, div_eq_mul_inv]
  ring

theorem candidate_eulerBandSquaredWeight_eq_norm_sq (Y : ℕ) (ω : Omega) (t : ℝ) :
    candidateEulerBandSquaredWeight Y ω t = ‖candidateEulerAngularApprox Y 0 ω t‖ ^ 2 := by
  rw [candidate_criticalEuler_norm_sq_eq_density, candidate_shifted_euler_density_neg,
    candidate_critical_rankinDensity_eq]
  rfl


def candidateRowPairDomain (S : Set ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ S ∧ z.2 ∈ S ∧ |z.1 - z.2| ≤ d}

theorem candidate_measurableSet_rowPairDomain {S : Set ℝ} (hS : MeasurableSet S) (d : ℝ) :
    MeasurableSet (candidateRowPairDomain S d) := by
  exact (hS.preimage measurable_fst).inter ((hS.preimage measurable_snd).inter
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.1 - z.2|) by fun_prop)
      measurable_const))

private theorem rowProduct_nonneg {X : Type*} {k : ℕ} {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (z : (Fin k → X) × (Fin k → X)) : 0 ≤ candidateRowProduct f z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hf _) (Finset.prod_nonneg fun _ _ => hf _)

private theorem rowProduct_mul {X : Type*} {k : ℕ} (f g : X → ℝ)
    (z : (Fin k → X) × (Fin k → X)) :
    candidateRowProduct (fun x => f x * g x) z = candidateRowProduct f z * candidateRowProduct g z := by
  simp only [candidateRowProduct, Finset.prod_mul_distrib]
  ring

private theorem rowProduct_sq {X : Type*} {k : ℕ} (f : X → ℝ)
    (z : (Fin k → X) × (Fin k → X)) :
    candidateRowProduct (fun x => f x ^ 2) z = candidateRowProduct f z ^ 2 := by
  simp only [candidateRowProduct, Finset.prod_pow, mul_pow]

private theorem rowProduct_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SigmaFinite ν] {f : X → ℝ} (hf : Integrable f ν) (k : ℕ) :
    Integrable (candidateRowProduct f) (candidateRowPowerMeasure ν k) := by
  have hp : Integrable (fun z : Fin k → X => ∏ i, f (z i)) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod fun _ => hf
  exact hp.mul_prod hp




theorem candidate_eulerBand_paired_product_le {k : ℕ} (Y : ℕ) (ω : Omega) (T B : ℝ)
    (z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) :
    candidateRowProduct (candidateEulerBandRowWeight Y ω T B) z ≤
      ((candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.1) z +
        candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.2) z) / 2) *
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z := by
  change candidateRowProduct (fun x : ℝ × ℝ =>
    ‖candidateEulerAngularApprox Y 0 ω x.1‖ * ‖candidateEulerAngularApprox Y 0 ω x.2‖ *
      ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z ≤ _
  simp_rw [candidate_eulerBandSquaredWeight_eq_norm_sq]
  simp only [rowProduct_mul, rowProduct_sq]
  apply mul_le_mul_of_nonneg_right _ (rowProduct_nonneg (fun _ => norm_nonneg _) z)
  nlinarith [sq_nonneg (candidateRowProduct
    (fun x : ℝ × ℝ => ‖candidateEulerAngularApprox Y 0 ω x.1‖) z -
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateEulerAngularApprox Y 0 ω x.2‖) z)]

private theorem squared_kernel_integrable (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (E : Set (ℝ × ℝ)) (side : Bool) :
    Integrable (fun x : ℝ × ℝ =>
      candidateEulerBandSquaredWeight Y ω (if side then x.1 else x.2) *
        ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖)
      (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict E) := by
  have hA : Integrable (fun t => ‖candidateEulerAngularApprox Y 0 ω t‖ ^ 2)
      (volume.restrict (Icc (-H) H)) :=
    ((candidate_continuous_criticalEulerAngularApprox Y ω).norm.pow 2).integrableOn_Icc
  have hK := candidate_measurable_whiteKernel T B
  have hAm := (candidate_continuous_criticalEulerAngularApprox Y ω).measurable
  have hOne : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc (-H) H)) := integrable_const _
  have hmajor : Integrable (fun x : ℝ × ℝ =>
      ‖candidateEulerAngularApprox Y 0 ω (if side then x.1 else x.2)‖ ^ 2 * Real.log (B / T))
      ((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))) := by
    cases side
    · simpa using (hOne.mul_prod hA).mul_const (Real.log (B / T))
    · simpa using (hA.mul_prod hOne).mul_const (Real.log (B / T))
  simp_rw [candidate_eulerBandSquaredWeight_eq_norm_sq]
  apply (hmajor.mono' ?_ ?_).mono_measure Measure.restrict_le_self
  · apply Measurable.aestronglyMeasurable
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  · exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (candidate_whiteKernel_norm_le_log hT hTB _) (sq_nonneg _)

private theorem paired_integrable (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (E : Set (ℝ × ℝ)) (k : ℕ) :
    Integrable (candidateRowProduct (candidateEulerBandRowWeight Y ω T B))
      (candidateRowPowerMeasure
        (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict E) k) := by
  apply rowProduct_integrable
  have h := (candidate_integrable_eulerBandRowAmplitude Y ω H 0 hT hTB E).norm
  simpa only [candidate_eulerBandRowAmplitude_norm] using h

private theorem density_kernel_product_integrable (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (E : Set (ℝ × ℝ)) (k : ℕ) (side : Bool) :
    Integrable (fun z => candidateRowProduct
      (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω (if side then x.1 else x.2)) z *
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z)
      (candidateRowPowerMeasure
        (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict E) k) := by
  convert rowProduct_integrable (squared_kernel_integrable Y ω H hT hTB E side) k using 1
  funext z
  exact (rowProduct_mul _ _ z).symm




theorem candidate_integral_resonant_paired_euler_le (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B d : ℝ} (hT : 0 < T) (hTB : T ≤ B) (hd : 0 ≤ d)
    {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) (m : ℤ) (ε : ℝ) :
    let ν := ((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
      (candidateRowPairDomain S d)
    let Q := candidateRowPowerMeasure ν k
    (∫ z in {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε},
      candidateRowProduct (candidateEulerBandRowWeight Y ω T B) z ∂Q) ≤
    ((∫ z in {z | |candidateRowPowerFrequency Prod.fst z - m| ≤ ε + 2 * k * d},
        candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.1) z *
          candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z ∂Q) +
      (∫ z in {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε + 2 * k * d},
        candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.2) z *
          candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z ∂Q)) / 2 := by
  let E := candidateRowPairDomain S d
  let ν := ((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict E
  let Q := candidateRowPowerMeasure ν k
  let A : Set ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) :=
    {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε}
  let A₁ : Set ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) :=
    {z | |candidateRowPowerFrequency Prod.fst z - m| ≤ ε + 2 * k * d}
  let A₂ : Set ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) :=
    {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε + 2 * k * d}
  let f₀ := candidateRowProduct (candidateEulerBandRowWeight Y ω T B) (k := k)
  let f₁ := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) => candidateRowProduct
    (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.1) z *
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z
  let f₂ := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) => candidateRowProduct
    (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.2) z *
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z
  have hA : MeasurableSet A := by
    unfold A candidateRowPowerFrequency
    exact measurableSet_le (by fun_prop) measurable_const
  have hA₁ : MeasurableSet A₁ := by
    unfold A₁ candidateRowPowerFrequency
    exact measurableSet_le (by fun_prop) measurable_const
  have hA₂ : MeasurableSet A₂ := by
    unfold A₂ candidateRowPowerFrequency
    exact measurableSet_le (by fun_prop) measurable_const
  have hi₀ : Integrable (A.indicator f₀) Q :=
    (paired_integrable Y ω H hT hTB E k).indicator hA
  have hi₁ : Integrable (A₁.indicator f₁) Q :=
    (density_kernel_product_integrable Y ω H hT hTB E k true).indicator hA₁
  have hi₂ : Integrable (A₂.indicator f₂) Q :=
    (density_kernel_product_integrable Y ω H hT hTB E k false).indicator hA₂
  have hn (side : Bool) (z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) :
      0 ≤ candidateRowProduct (fun x : ℝ × ℝ =>
        candidateEulerBandSquaredWeight Y ω (if side then x.1 else x.2)) z *
        candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z := by
    simp_rw [candidate_eulerBandSquaredWeight_eq_norm_sq]
    exact mul_nonneg (rowProduct_nonneg (fun _ => sq_nonneg _) z)
      (rowProduct_nonneg (fun _ => norm_nonneg _) z)
  have hν : ∀ᵐ x ∂ν, x ∈ E := ae_restrict_mem (candidate_measurableSet_rowPairDomain hS d)
  have hπ : ∀ᵐ z : Fin k → ℝ × ℝ ∂Measure.pi (fun _ => ν), ∀ i, z i ∈ E :=
    Filter.eventually_all.mpr fun i => Measure.tendsto_eval_ae_ae.eventually hν
  have hpoint : ∀ᵐ z ∂Q, A.indicator f₀ z ≤ (A₁.indicator f₁ z + A₂.indicator f₂ z) / 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hπ,
      Measure.quasiMeasurePreserving_snd.ae hπ] with z hz₁ hz₂
    by_cases hz : z ∈ A
    · have hzA₁ : z ∈ A₁ := candidate_rowPowerFrequency_resonance_transfer
        Prod.fst Prod.snd z m (fun i => (hz₁ i).2.2) (fun i => (hz₂ i).2.2) hz
      have hzA₂ : z ∈ A₂ := hz.trans (show ε ≤ ε + 2 * (k : ℝ) * d from
        le_add_of_nonneg_right (by positivity))
      simp only [indicator_of_mem hz, indicator_of_mem hzA₁, indicator_of_mem hzA₂]
      have hp := candidate_eulerBand_paired_product_le Y ω T B z
      convert hp using 1 <;> dsimp [f₀, f₁, f₂] <;> ring
    · rw [indicator_of_notMem hz]
      exact div_nonneg (add_nonneg
        (indicator_nonneg (fun z _ => hn true z) _) (indicator_nonneg (fun z _ => hn false z) _)) (by norm_num)
  have hi := integral_mono_ae hi₀ ((hi₁.add hi₂).div_const 2) hpoint
  rw [integral_div] at hi
  dsimp only [Pi.add_apply] at hi
  rw [integral_add hi₁ hi₂, integral_indicator hA,
    integral_indicator hA₁, integral_indicator hA₂] at hi
  exact hi

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScreenWhiteKernel.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144
noncomputable section



def candidateEulerScreenWhiteKernel (Y : ℕ) (ω : Omega) (S : Set ℝ) (T B u : ℝ) : ℝ → ℝ :=
  (Ioc T B).indicator (fun r =>
    (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (u - r)).re / Real.sqrt r)


theorem candidate_eulerScreenInverse_ofReal_re (Y : ℕ) (ω : Omega) {S : Set ℝ}
    (hS : MeasurableSet S) (hSym : ∀ τ, τ ∈ S ↔ -τ ∈ S) (u : ℝ) :
    ((candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S u).re : ℂ) =
      candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S u := by
  have hc := candidate_screenInverse_conj (candidate_criticalEuler_conj Y ω) hS hSym u
  have hi := congrArg Complex.im hc
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    simp only [Complex.conj_im] at hi
    linarith

private theorem real_white_sq_le (f : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (B u r : ℝ) :
    ((Ioc T B).indicator (fun r => (f (u - r)).re / Real.sqrt r) r) ^ 2 ≤
      (Ioc T B).indicator (fun r => (1 / r) * ‖f (u - r)‖ ^ 2) r := by
  by_cases hr : r ∈ Ioc T B
  · have hr0 : 0 < r := hT.trans hr.1
    rw [indicator_of_mem hr, indicator_of_mem hr, div_pow, Real.sq_sqrt hr0.le]
    have he : (f (u - r)).re ^ 2 ≤ ‖f (u - r)‖ ^ 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg (f (u - r)).re) (Complex.abs_re_le_norm _) 2
      simpa only [sq_abs] using hh
    exact (div_le_div_of_nonneg_right he hr0.le).trans_eq (by ring)
  · simp [hr]


theorem candidate_measurable_eulerScreenWhiteKernel (Y : ℕ) (ω : Omega)
    (S : Set ℝ) (T B u : ℝ) : Measurable (candidateEulerScreenWhiteKernel Y ω S T B u) := by
  have hi := candidate_measurable_screenInverse
    (candidate_continuous_criticalEulerAngularApprox Y ω).measurable S
  apply Measurable.indicator _ measurableSet_Ioc
  exact ((hi.comp (measurable_const.sub measurable_id)).re).div Real.continuous_sqrt.measurable



theorem candidate_memLp_eulerScreenWhiteKernel (Y : ℕ) (ω : Omega) {S : Set ℝ}
    (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) (B u : ℝ)
    {T : ℝ} (hT : 0 < T) : MemLp (candidateEulerScreenWhiteKernel Y ω S T B u) 2 := by
  have hf := candidate_memLp_two_screenInverse (candidate_continuous_criticalEulerAngularApprox Y ω)
    hS H hsub
  have hi := (candidate_reciprocal_translate_integral_le
    (hf.integrable_norm_pow (by decide : 2 ≠ 0)) (fun _ => sq_nonneg _) hT B u).1
  have hj := (hi.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hm := candidate_measurable_eulerScreenWhiteKernel Y ω S T B u
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply hj.mono' (hm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact real_white_sq_le _ hT B u r




theorem candidate_eulerScreenWhiteKernel_distance_le (Y : ℕ) (ω : Omega) {S : Set ℝ}
    (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) (B u : ℝ)
    {T : ℝ} (hT : 0 < T) :
    (∫ r, (candidateEulerScreenWhiteKernel Y ω S T B u r -
      candidateEulerBandWhiteKernel Y ω H T B u r) ^ 2) ≤
        (1 / (2 * Real.pi * T)) * ∫ τ in Icc (-H) H \ S,
          ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2 := by
  let A := candidateEulerAngularApprox Y 0 ω
  let f : ℝ → ℂ := fun x => candidateCovarianceBandInverse A H x - candidateCovarianceScreenInverse A S x
  have hf := (candidate_memLp_two_finiteEuler_bandInverse Y ω H).sub
    (candidate_memLp_two_screenInverse (candidate_continuous_criticalEulerAngularApprox Y ω) hS H hsub)
  change MemLp f 2 at hf
  have hrec := candidate_reciprocal_translate_integral_le
    (hf.integrable_norm_pow (by decide : 2 ≠ 0)) (fun _ => sq_nonneg _) hT B u
  have hj := (hrec.1.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hleft := ((candidate_memLp_eulerScreenWhiteKernel Y ω hS H hsub B u hT).sub
    (candidate_memLp_eulerBandWhiteKernel Y ω H B u hT)).integrable_sq
  change Integrable (fun r => (candidateEulerScreenWhiteKernel Y ω S T B u r -
    candidateEulerBandWhiteKernel Y ω H T B u r) ^ 2) at hleft
  have he (r : ℝ) : (candidateEulerScreenWhiteKernel Y ω S T B u r -
      candidateEulerBandWhiteKernel Y ω H T B u r) ^ 2 =
        ((Ioc T B).indicator (fun r => (f (u - r)).re / Real.sqrt r) r) ^ 2 := by
    by_cases hr : r ∈ Ioc T B
    · simp only [candidateEulerScreenWhiteKernel, candidateEulerBandWhiteKernel,
        indicator_of_mem hr, f, Complex.sub_re, sub_div, A]
      ring
    · simp [candidateEulerScreenWhiteKernel, candidateEulerBandWhiteKernel, hr]
  have hmono := integral_mono hleft hj (fun r => by
    rw [he]
    exact real_white_sq_le f hT B u r)
  rw [integral_indicator measurableSet_Ioc, ← integral_Icc_eq_integral_Ioc] at hmono
  have hstep := hmono.trans hrec.2
  have henergy := candidate_screenInverse_deletion_energy_eq
    (candidate_continuous_criticalEulerAngularApprox Y ω) hS H hsub
  change (∫ x, ‖f x‖ ^ 2) = (2 * Real.pi)⁻¹ *
    ∫ τ in Icc (-H) H \ S, ‖A τ‖ ^ 2 at henergy
  rw [henergy] at hstep
  have hcoef (z : ℝ) : (1 / T) * ((2 * Real.pi)⁻¹ * z) =
      (1 / (2 * Real.pi * T)) * z := by
    field_simp <;> ring
  rw [hcoef] at hstep
  exact hstep

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronScheduled.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144





end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFrequencyRemainder.lean.
section

open Finset MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144

private theorem cauchy_central_le {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ t in {t : ℝ | |t| ≤ δ}, 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ≤ 8 * δ := by
  have hset : {t : ℝ | |t| ≤ δ} = Icc (-δ) δ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]
  rw [hset]
  calc
    _ ≤ ∫ _t in Icc (-δ) δ, (4 : ℝ) := by
      apply integral_mono_ae Problem520.integrable_one_div_harperCauchyKernel.integrableOn
        (integrable_const _)
      exact ae_of_all _ fun t => by
        apply (div_le_iff₀ (by positivity : 0 < (1 / 2 : ℝ) ^ 2 + t ^ 2)).mpr
        nlinarith [sq_nonneg t]
    _ = 8 * δ := by simp [integral_const, Real.volume_Icc, hδ, smul_eq_mul]; ring



theorem candidate_integral_cauchyFrequencyRemainder_le (d M : ℕ) (hM : 1 ≤ M) :
    (∫ t in (candidateCovarianceFrequencyWindow d M)ᶜ,
      1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ≤
        8 * (1 / 2 : ℝ) ^ (d + 1) + 2 / (M : ℝ) := by
  let δ : ℝ := (1 / 2 : ℝ) ^ (d + 1)
  let A : Set ℝ := {t | |t| ≤ δ}
  let B := Problem520.harperEulerTailSet M
  have hA : MeasurableSet A := measurableSet_le measurable_id.abs measurable_const
  have hB : MeasurableSet B := Problem520.measurableSet_harperEulerTailSet M
  have hI := (candidate_measurableSet_covarianceFrequencyWindow d M).compl
  let f : ℝ → ℝ := fun t => 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)
  have hi : Integrable f := Problem520.integrable_one_div_harperCauchyKernel
  have hpoint (t : ℝ) :
      (candidateCovarianceFrequencyWindow d M)ᶜ.indicator f t ≤ A.indicator f t + B.indicator f t := by
    have hn : 0 ≤ f t := by dsimp [f]; positivity
    by_cases ht : t ∈ (candidateCovarianceFrequencyWindow d M)ᶜ
    · rw [Set.indicator_of_mem ht]
      have hAB : t ∈ A ∨ t ∈ B := by
        by_cases hcentral : |t| ≤ δ
        · exact Or.inl hcentral
        · have hlarge : (M : ℝ) < |t| := by
            have ht' : ¬ (δ < |t| ∧ |t| ≤ (M : ℝ)) := ht
            exact lt_of_not_ge (fun h => ht' ⟨lt_of_not_ge hcentral, h⟩)
          right
          rcases lt_abs.mp hlarge with h | h
          · exact Or.inr h.le
          · exact Or.inl (show t ≤ -(M : ℝ) by linarith)
      rcases hAB with ha | hb
      · rw [Set.indicator_of_mem ha]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by dsimp [f]; positivity) t)
      · rw [Set.indicator_of_mem hb]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => by dsimp [f]; positivity) t)
    · rw [Set.indicator_of_notMem ht]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => by dsimp [f]; positivity) t)
        (Set.indicator_nonneg (fun _ _ => by dsimp [f]; positivity) t)
  have h := integral_mono (hi.indicator hI) ((hi.indicator hA).add (hi.indicator hB)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.indicator hA) (hi.indicator hB), integral_indicator hI,
    integral_indicator hA, integral_indicator hB] at h
  exact h.trans (add_le_add (cauchy_central_le (by positivity))
    (Problem520.integral_harperEulerTailSet_one_div_cauchyKernel_le hM))



theorem candidate_integral_angularFrequencyRemainder_le (y d M : ℕ) (hM : 1 ≤ M) :
    (∫ ω, (∫ t in (candidateCovarianceFrequencyWindow d M)ᶜ,
      ‖candidateEulerAngularApprox y 0 ω t‖ ^ 2) ∂mu) ≤
      Problem520.primeEnergyNormalizer y *
        (8 * (1 / 2 : ℝ) ^ (d + 1) + 2 / (M : ℝ)) := by
  have heq : (∫ ω, (∫ t in (candidateCovarianceFrequencyWindow d M)ᶜ,
      ‖candidateEulerAngularApprox y 0 ω t‖ ^ 2) ∂mu) =
      Problem520.primeEnergyNormalizer y *
        ∫ t in (candidateCovarianceFrequencyWindow d M)ᶜ,
          1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
    have h := candidate_integral_eulerFrequencyMass_eq y
      (candidateCovarianceFrequencyWindow d M)ᶜ (G := Set.univ) MeasurableSet.univ
    simp only [candidateEulerFrequencyMass, Set.indicator_univ, Set.mem_univ,
      Set.setOf_true, Measure.restrict_univ, Problem520.integral_harperEulerDensity] at h
    simp_rw [candidate_criticalEuler_norm_sq_eq_cauchyDensity]
    change (∫ ω, (∫ t in (candidateCovarianceFrequencyWindow d M)ᶜ,
      Problem520.harperEulerDensity y ω t / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) ∂Problem520.μ) = _
    rw [h, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (candidate_integral_cauchyFrequencyRemainder_le d M hM)
    (Problem520.primeEnergyNormalizer_pos y).le

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceTerminalFrequency.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

private theorem dyadic_cover (d : ℕ) {x : ℝ}
    (hx : (1 / 2 : ℝ) ^ (d + 1) < x) (hx1 : x ≤ 1) :
    ∃ j ≤ d, (1 / 2 : ℝ) ^ (j + 1) < x ∧ x ≤ (1 / 2 : ℝ) ^ j := by
  induction d with
  | zero => exact ⟨0, le_refl _, hx, by simpa using hx1⟩
  | succ d ih =>
    by_cases h : (1 / 2 : ℝ) ^ (d + 1) < x
    · obtain ⟨j, hj, hlow, hhigh⟩ := ih h
      exact ⟨j, by omega, hlow, hhigh⟩
    · exact ⟨d + 1, le_refl _, hx, le_of_not_gt h⟩



theorem candidate_exists_DStar_terminal_frequency_section_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ d start M : ℕ, J + d ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start → ∀ N : ℕ, 3 ≤ N →
      ∀ y : ℕ, Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ W : ℝ, 1 ≤ W → ∀ t ∈ candidateCovarianceFrequencyWindow d M,
      (∫ ω in candidateCovarianceDStarEvent start N t W \
        candidateCovarianceStrongScreenEvent start t W {N},
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y * candidateCovarianceTerminalDeletionBudget C W start N := by
  obtain ⟨Cg, hCg, Jg, hG⟩ := candidate_exists_growingHeight_DStar_terminal_deletion_le
  obtain ⟨Cc, hCc, Jc, hK⟩ := candidate_exists_centralBand_DStar_terminal_deletion_le
  refine ⟨Cg + Cc, by positivity, max Jg Jc, ?_⟩
  intro d start M hstart hM N hN y hy W hW t ht
  by_cases ht1 : 1 ≤ |t|
  · exact (hG start M (by omega) hM N hN y hy t ht1 ht.2 W hW).trans
      (mul_le_mul_of_nonneg_left
        (candidate_covarianceTerminalDeletionBudget_mono hCg (by linarith) hW start N)
        (Problem520.primeEnergyNormalizer_pos y).le)
  · obtain ⟨j, hj, hjlo, hjhi⟩ := dyadic_cover d ht.1 (le_of_not_ge ht1)
    exact (hK j start (by omega) N hN y hy t hjlo hjhi W hW).trans
      (mul_le_mul_of_nonneg_left
        (candidate_covarianceTerminalDeletionBudget_mono hCc (by linarith) hW start N)
        (Problem520.primeEnergyNormalizer_pos y).le)

private theorem setIntegral_le_add_of_subset_union (y : ℕ) (t : ℝ)
    {D A B : Set Problem520.Omega} (hD : MeasurableSet D)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hsub : D ⊆ A ∪ B) :
    (∫ ω in D, Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      (∫ ω in A, Problem520.harperEulerDensity y ω t ∂Problem520.μ) +
      (∫ ω in B, Problem520.harperEulerDensity y ω t ∂Problem520.μ) := by
  have hi := Problem520.integrable_harperEulerDensity y t
  rw [← integral_indicator hD, ← integral_indicator hA, ← integral_indicator hB,
    ← integral_add (hi.indicator hA) (hi.indicator hB)]
  apply integral_mono (hi.indicator hD) ((hi.indicator hA).add (hi.indicator hB))
  intro ω
  have hn := Problem520.harperEulerDensity_nonneg y ω t
  by_cases hωD : ω ∈ D <;> by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;>
    simp [hωD, hωA, hωB, hn]
  exact False.elim (by simpa [hωA, hωB] using hsub hωD)





theorem candidate_exists_covarianceCommonFrequencyDeletion_terminal_integral_le :
    ∃ C ≥ 0, ∃ D ≥ 0, ∃ J : ℕ, ∀ d start M : ℕ, J + d ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      ∀ N a : ℕ, 3 ≤ N → 3 ≤ a → ∀ s : Finset ℕ,
      (∀ j ∈ s, a ≤ j ∧ j ≤ N) → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ W : ℝ, 1 ≤ W →
      (∫ ω, candidateEulerFrequencyMass y (candidateCovarianceFrequencyWindow d M)
        (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) ω ∂Problem520.μ) ≤
      2 * Real.pi * Problem520.primeEnergyNormalizer y *
        (candidateCovarianceFrequencyDeletionBudget C W start N a (s.erase N) +
          candidateCovarianceTerminalDeletionBudget D W start N) := by
  classical
  obtain ⟨C, hC, Ji, hI⟩ := candidate_exists_covarianceFrequencyDeletion_section_le
  obtain ⟨D, hD, Jt, hT⟩ := candidate_exists_DStar_terminal_frequency_section_le
  refine ⟨C, hC, D, hD, max Ji Jt, ?_⟩
  intro d start M hstart hM N a hN ha s hs y hy W hW
  have hs' (j : ℕ) (hj : j ∈ s.erase N) : a ≤ j ∧ j < N := by
    have hjN := (Finset.mem_erase.mp hj).1
    have hjS := hs j (Finset.mem_erase.mp hj).2
    exact ⟨hjS.1, by omega⟩
  have hsection (t : ℝ) (ht : t ∈ candidateCovarianceFrequencyWindow d M) :
      (∫ ω in {ω | (t, ω) ∈ candidateCovarianceCommonFrequencyDeletionGraph start N M W s},
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        (candidateCovarianceFrequencyDeletionBudget C W start N a (s.erase N) +
          candidateCovarianceTerminalDeletionBudget D W start N) := by
    have hp : Measurable (fun ω : Problem520.Omega => (t, ω)) :=
      measurable_const.prodMk measurable_id
    have hm := (candidate_measurableSet_covarianceCommonFrequencyDeletion start N M W s).preimage hp
    have hi := (candidate_measurableSet_covarianceFrequencyDeletion start N W (s.erase N)).preimage hp
    have hd := (candidate_measurableSet_covarianceDStar_joint start N W).preimage hp
    have hn := (candidate_measurableSet_covarianceStrongScreen_joint start W {N}).preimage hp
    have hsub : {ω | (t, ω) ∈ candidateCovarianceCommonFrequencyDeletionGraph start N M W s} ⊆
        {ω | (t, ω) ∈ candidateCovarianceFrequencyDeletionGraph start N W (s.erase N)} ∪
          (candidateCovarianceDStarEvent start N t W \ candidateCovarianceStrongScreenEvent start t W {N}) := by
      intro ω hω
      have hmesh := candidate_covarianceCommonMesh_subset start N M W t ht.2 hω.1
      by_cases hret : ω ∈ candidateCovarianceDStarEvent start N t W ∩
          candidateCovarianceStrongScreenEvent start t W (s.erase N)
      · right
        refine ⟨hret.1, ?_⟩
        intro hterminal
        apply hω.2
        refine ⟨hret.1, ?_⟩
        intro j hj
        by_cases hjN : j = N
        · subst j
          exact hterminal N (Finset.mem_singleton_self N)
        · exact hret.2 j (Finset.mem_erase.mpr ⟨hjN, hj⟩)
      · exact Or.inl ⟨hmesh, hret⟩
    have hb := setIntegral_le_add_of_subset_union y t hm hi (hd.diff hn) hsub
    have hiB := hI d start M (by omega) hM N a ha (s.erase N) hs' y hy W hW t ht
    have htB := hT d start M (by omega) hM N hN y hy W hW t ht
    have h := hb.trans (add_le_add hiB htB)
    convert h using 1 <;> first | rfl | ring
  have h := candidate_integral_eulerFrequencyMass_le y
    (candidate_measurableSet_covarianceFrequencyWindow d M)
    (candidate_measurableSet_covarianceCommonFrequencyDeletion start N M W s)
    (mul_nonneg (Problem520.primeEnergyNormalizer_pos y).le
      (add_nonneg (candidate_covarianceFrequencyDeletionBudget_nonneg hC hW start N a (s.erase N))
        (candidate_covarianceTerminalDeletionBudget_nonneg hD hW start N))) hsection
  convert h using 1 <;> ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyFatouUniform.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144





theorem candidate_exists_dampedCompleteEnergy_uniform_eighth_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 8),
      Integrable (fun ω => candidateDampedCompleteEnergy σ ω ^ (1 / 8 : ℝ)) mu ∧
      (∫ ω, candidateDampedCompleteEnergy σ ω ^ (1 / 8 : ℝ) ∂mu) ≤ C := by
  obtain ⟨C, hC, hb⟩ := candidate_exists_finiteSpectralEnergy_uniform_eighth_moment
  refine ⟨C, hC, fun σ hσ => ?_⟩
  exact candidate_dampedEnergy_moment_le_of_finiteSpectral
    ⟨hσ.1, hσ.2.trans (by norm_num)⟩ (by norm_num) (hb σ hσ)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTwoHeightRectangle.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144


theorem candidate_rankinTwoHeightCoordinateVariance_nonneg
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u : ℝ) :
    0 ≤ harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u := by
  unfold harperRankinTwoHeightBlockCoordinateCovariance
  apply Finset.sum_nonneg
  intro p hp
  rw [mul_assoc, ← pow_two]
  apply mul_nonneg _ (sq_nonneg _)
  exact integral_nonneg fun b => sq_nonneg _

noncomputable def candidateRankinTwoHeightCoordinateVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u : Real) : NNReal :=
  ⟨harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u,
    candidate_rankinTwoHeightCoordinateVariance_nonneg y S a ha t s u⟩

@[simp] theorem coe_candidateRankinTwoHeightCoordinateVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u : Real) :
    (candidateRankinTwoHeightCoordinateVarianceNNReal y S a ha t s u : Real) =
      harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u := rfl


noncomputable def candidateRankinTwoHeightIndependentGaussianBlockLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s : Real) : Measure (Real × Real) :=
  (gaussianReal 0
      (candidateRankinTwoHeightCoordinateVarianceNNReal y S a ha t s t)).prod
    (gaussianReal 0
      (candidateRankinTwoHeightCoordinateVarianceNNReal y S a ha t s s))

instance candidateRankinTwoHeightIndependentGaussianBlockLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s : Real) :
    IsProbabilityMeasure
      (candidateRankinTwoHeightIndependentGaussianBlockLaw y S a ha t s) := by
  unfold candidateRankinTwoHeightIndependentGaussianBlockLaw
  infer_instance

theorem candidate_rankinBivariateCharacteristic_independentGaussianBlockLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : Real) :
    harperBivariateCharacteristic
        (candidateRankinTwoHeightIndependentGaussianBlockLaw y S a ha t s) (v, w) =
      Complex.exp
        (-(((v ^ (2 : Nat) *
              harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t t +
            w ^ (2 : Nat) *
              harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s s s) / 2 :
                Real) : Complex)) := by
  rw [harperBivariateCharacteristic]
  unfold candidateRankinTwoHeightIndependentGaussianBlockLaw
  rw [charFunDual_prod]
  have hvcomp :
      (harperTwoHeightProjection v w).comp
          (ContinuousLinearMap.inl Real Real Real) =
        InnerProductSpace.toDualMap Real Real v := by
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      harperTwoHeightProjection_apply, mul_zero, add_zero,
      InnerProductSpace.toDualMap_apply_apply]
    rw [real_inner_eq_re_inner Real]
    simp [RCLike.inner_apply]
  have hwcomp :
      (harperTwoHeightProjection v w).comp
          (ContinuousLinearMap.inr Real Real Real) =
        InnerProductSpace.toDualMap Real Real w := by
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      harperTwoHeightProjection_apply, InnerProductSpace.toDualMap_apply_apply]
    rw [real_inner_eq_re_inner Real]
    simp [RCLike.inner_apply]
  rw [hvcomp, hwcomp, ← charFun_eq_charFunDual_toDualMap,
    ← charFun_eq_charFunDual_toDualMap]
  change
    charFun (gaussianReal 0
        (candidateRankinTwoHeightCoordinateVarianceNNReal y S a ha t s t)) v *
      charFun (gaussianReal 0
        (candidateRankinTwoHeightCoordinateVarianceNNReal y S a ha t s s)) w = _
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  simp only [coe_candidateRankinTwoHeightCoordinateVarianceNNReal]
  congr 1
  push_cast
  ring




theorem candidate_norm_rankinGaussianCharacteristic_sub_independent_le
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) :
    ‖Complex.exp (-((harperRankinTwoHeightProjectedBlockVariance y S a ha t s v w / 2 : ℝ) : ℂ)) -
      harperBivariateCharacteristic
        (candidateRankinTwoHeightIndependentGaussianBlockLaw y S a ha t s) (v, w)‖ ≤
      |harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t s| * |v| * |w| := by
  let U := harperRankinTwoHeightProjectedBlockVariance y S a ha t s v w / 2
  let D := (v ^ 2 * harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t t +
    w ^ 2 * harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s s s) / 2
  have hU : 0 ≤ U := div_nonneg
    (harperRankinTwoHeightProjectedBlockVariance_nonneg y S a ha t s v w) (by norm_num)
  have hD : 0 ≤ D := div_nonneg
    (add_nonneg (mul_nonneg (sq_nonneg _) (candidate_rankinTwoHeightCoordinateVariance_nonneg y S a ha t s t))
      (mul_nonneg (sq_nonneg _) (candidate_rankinTwoHeightCoordinateVariance_nonneg y S a ha t s s)))
    (by norm_num)
  rw [candidate_rankinBivariateCharacteristic_independentGaussianBlockLaw]
  change ‖Complex.exp (-(U : ℂ)) - Complex.exp (-(D : ℂ))‖ ≤ _
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_exp_neg_sub_exp_neg_le_abs_sub hU hD).trans_eq ?_
  have heq : U - D = v * w * harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t s := by
    dsimp only [U, D]
    rw [harperRankinTwoHeightProjectedBlockVariance_eq_coordinateCovariance]
    ring
  rw [heq, abs_mul, abs_mul]
  ring



theorem candidate_rankinScheduledCharacteristic_sub_independent_le
    (y j : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ)
    (hfrequency : 2 * (|v| + |w|) ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    ‖harperBivariateCharacteristic (harperRankinTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y j) a ha t s) (v, w) -
      harperBivariateCharacteristic (candidateRankinTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y j) a ha t s) (v, w)‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * (|v| + |w|) ^ 3 + 2 * (|v| + |w|) ^ 4) +
      |harperRankinTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) a ha t s t s| * |v| * |w| := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (norm_charFunDual_harperRankinTwoHeightScheduledVectorLaw_sub_gaussian_le
      y j a ha t s v w hfrequency)
    (candidate_norm_rankinGaussianCharacteristic_sub_independent_le y
      (Problem520.harperScheduledPrimeBlock y j) a ha t s v w))



theorem candidate_rankinScheduledSmoothRectangle_sub_independent_le
    (y j : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s T l r b d : ℝ) (hT : 0 < T)
    (hfrequency : 4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    |harperBivariateSmoothRectangle (Problem520.harperFejerMeasureScaled T)
      (harperRankinTwoHeightPrimeBlockVectorLaw y (Problem520.harperScheduledPrimeBlock y j)
        a ha t s) l r b d -
      harperBivariateSmoothRectangle (Problem520.harperFejerMeasureScaled T)
        (candidateRankinTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) a ha t s) l r b d| ≤
      (2 * Real.pi)⁻¹ ^ 2 * |r - l| * |d - b| *
        (16 * |harperRankinTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) a ha t s t s| * T ^ 4 +
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ * (512 * T ^ 5 + 128 * T ^ 6)) := by
  let q := (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹
  let c := |harperRankinTwoHeightBlockCoordinateCovariance y
    (Problem520.harperScheduledPrimeBlock y j) a ha t s t s|
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hc : 0 ≤ c := abs_nonneg _
  have hbound := abs_harperBivariateSmoothRectangle_sub_le_of_identity_quadratic
    (harperRankinTwoHeightPrimeBlockVectorLaw y (Problem520.harperScheduledPrimeBlock y j) a ha t s)
    (candidateRankinTwoHeightIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y j) a ha t s)
    T (c + q * (32 * T + 8 * T ^ 2)) l r b d hT.le (by positivity)
    (harperBivariateFejerRectangleIdentity_of_pos _ _ hT) ?_
  · convert hbound using 1 <;> dsimp only [c, q] <;> ring
  · intro z hz
    have hz1 : |z.1| ≤ T := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
    have hz2 : |z.2| ≤ T := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
    have hf : 2 * (|z.1| + |z.2|) ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) := by linarith
    have hbase := candidate_rankinScheduledCharacteristic_sub_independent_le y j a ha t s z.1 z.2 hf
    change _ ≤ q * (16 * (|z.1| + |z.2|) ^ 3 + 2 * (|z.1| + |z.2|) ^ 4) +
      c * |z.1| * |z.2| at hbase
    refine hbase.trans ?_
    let L := |z.1| + |z.2|
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hLT : L ≤ 2 * T := by dsimp [L]; linarith
    have hL3 : L ^ 3 ≤ (2 * T) * L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hLT (sq_nonneg L)]
    have hL4 : L ^ 4 ≤ (4 * T ^ 2) * L ^ 2 := by
      have hL2 : L ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg L)]
    have hprod : |z.1| * |z.2| ≤ L ^ 2 := by
      dsimp [L]
      nlinarith [abs_nonneg z.1, abs_nonneg z.2, sq_nonneg (|z.1| - |z.2|)]
    have hpoly := add_le_add (mul_le_mul_of_nonneg_left hL3 (by norm_num : (0 : ℝ) ≤ 16))
      (mul_le_mul_of_nonneg_left hL4 (by norm_num : (0 : ℝ) ≤ 2))
    have h1 := mul_le_mul_of_nonneg_left hpoly hq
    have h2 := mul_le_mul_of_nonneg_left hprod hc
    change q * (16 * L ^ 3 + 2 * L ^ 4) + c * |z.1| * |z.2| ≤
      (c + q * (32 * T + 8 * T ^ 2)) * L ^ 2
    nlinarith



theorem candidate_rankinScheduledRectangleMass_le_independent_explicit
    (y j : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) (t s T R : ℝ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hT : 0 < T) (hR : 2 ≤ R)
    (hfrequency : 4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    (1 - 2 / R) ^ 2 * (harperRankinTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real (Ioc a b ×ˢ Ioc c d) ≤
      (candidateRankinTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real
        (Ioc (a - 2 * (R / T)) (b + 2 * (R / T)) ×ˢ
          Ioc (c - 2 * (R / T)) (d + 2 * (R / T))) + 2 / R +
        (2 * Real.pi)⁻¹ ^ 2 * |(b + R / T) - (a - R / T)| *
          |(d + R / T) - (c - R / T)| *
          (16 * |harperRankinTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) σ hσ t s t s| * T ^ 4 +
            (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ * (512 * T ^ 5 + 128 * T ^ 6)) := by
  let P := harperRankinTwoHeightPrimeBlockVectorLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  let Q := candidateRankinTwoHeightIndependentGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  let κ := Problem520.harperFejerMeasureScaled T
  have hδ : 0 ≤ R / T := div_nonneg (by linarith) hT.le
  have hα : 2 / R ≤ 1 := (div_le_one (by linarith)).mpr hR
  have htail := harperFejerMeasureScaled_tail_le_two_div hT hR
  have hlo := one_sub_sq_mul_rectangleMass_le_smoothExpanded κ P hab hcd hδ hα htail
  have hmid := candidate_rankinScheduledSmoothRectangle_sub_independent_le y j σ hσ t s T
    (a - R / T) (b + R / T) (c - R / T) (d + R / T) hT hfrequency
  have hup := smoothRectangle_le_expandedRectangleMass_add_tail κ Q
    (a := a - R / T) (b := b + R / T) (c := c - R / T) (d := d + R / T)
    (delta := R / T) (alpha := 2 / R)
    (by linarith) (by linarith) hδ (by positivity) htail
  have heq :
      (Ioc ((a - R / T) - R / T) ((b + R / T) + R / T) ×ˢ
        Ioc ((c - R / T) - R / T) ((d + R / T) + R / T)) =
      (Ioc (a - 2 * (R / T)) (b + 2 * (R / T)) ×ˢ
        Ioc (c - 2 * (R / T)) (d + 2 * (R / T))) := by ring_nf
  rw [heq] at hup
  have hmidOne := le_of_abs_le hmid
  change (1 - 2 / R) ^ 2 * P.real (Ioc a b ×ˢ Ioc c d) ≤ _
  dsimp only [P, Q, κ] at hlo hup ⊢
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyPrefixPinch.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open Erdos.Problem520
open scoped BigOperators

namespace Erdos.Problem1144


noncomputable def candidateRankinSubsetNormalizedDensity
    (y : ℕ) (P : Finset (HarperPrimeIndex y)) (a t : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∏ p ∈ P, harperRankinCoordinateFactor p.1 a t (eta p) /
    harperRankinEulerNormalizer p.1 a

theorem candidate_rankinSubsetNormalizedDensity_pos
    (y : ℕ) (P : Finset (HarperPrimeIndex y)) {a : ℝ} (ha : 0 ≤ a)
    (t : ℝ) (eta : HarperPrimeCube y) :
    0 < candidateRankinSubsetNormalizedDensity y P a t eta := by
  apply Finset.prod_pos
  intro p hp
  exact div_pos (harperRankinCoordinateFactor_pos
    (Nat.prime_of_mem_primesBelow p.property) ha t (eta p))
    (harperRankinEulerNormalizer_pos p.1 a)


theorem candidate_rankinCenteredRangeFrom_le_forwardLog
    (y start n : ℕ) (a t : ℝ) (eta : HarperPrimeCube y)
    (heta : eta ∈ harperRankinLogBallotCubeEvent y start n a t) (k : Fin n) :
    harperRankinCenteredLinearPrimeBlockSum y
      (harperScheduledPrimeRangeFrom y start (k.val + 1)) a t t eta ≤
      1 - 2 * Real.log ((k.val + 1 : ℕ) : ℝ) := by
  have hsum : harperRankinCenteredLinearPrimeBlockSum y
      (harperScheduledPrimeRangeFrom y start (k.val + 1)) a t t eta =
      harperPathPartialSum (harperRankinScheduledCenteredBlockVector y start n a t eta) k := by
    unfold harperRankinCenteredLinearPrimeBlockSum harperScheduledPrimeRangeFrom
    rw [Finset.sum_biUnion (pairwiseDisjoint_harperScheduledPrimeBlock_add y start _)]
    rw [harperPathPartialSum_eq_sum_prefix]
    change (∑ x ∈ Finset.range (k.val + 1),
      harperRankinCenteredLinearPrimeBlockSum y
        (harperScheduledPrimeBlock y (start + x)) a t t eta) =
      ∑ i : Fin (k.val + 1), harperRankinCenteredLinearPrimeBlockSum y
        (harperScheduledPrimeBlock y (start + i.val)) a t t eta
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  rw [hsum]
  exact (mem_harperPartialSumBarrierSet.mp heta k).2

private theorem candidate_rankinPrefix_oscillation_bound :
    ∃ K ≥ 0, ∃ J : ℕ, ∀ start n y : ℕ, J + 1 ≤ start →
      harperBlockEndpoint (start + n) ≤ y → ∀ a : ℝ, 0 ≤ a →
        ∀ t ∈ harperLowerVerticalBand,
          |∑ p ∈ harperScheduledPrimeRangeFrom y start n,
            harperRankinEulerRadius p.1 a ^ 2 *
              Real.cos (2 * t * Real.log (p.1 : ℝ))| ≤ K := by
  obtain ⟨c, hc, C, hC, J, hosc⟩ := candidate_exists_rankinScheduledDyadicOscillationBounds
  let E := harperScheduledDyadicOscillationEnvelope 1 c C
  have hE : Summable E := summable_harperScheduledDyadicOscillationEnvelope 1 hc hC.le
  have hE0 : ∀ j, 0 ≤ E j := fun j =>
    harperScheduledDyadicOscillationEnvelope_nonneg 1 hC.le j
  refine ⟨∑' j, E j, tsum_nonneg hE0, J, ?_⟩
  intro start n y hstart hy a ha t ht
  have hsum : (∑ p ∈ harperScheduledPrimeRangeFrom y start n,
      harperRankinEulerRadius p.1 a ^ 2 * Real.cos (2 * t * Real.log (p.1 : ℝ))) =
      ∑ j ∈ Finset.range n, candidateRankinScheduledOscillation y (start + j) a (2 * t) := by
    unfold harperScheduledPrimeRangeFrom
    rw [Finset.sum_biUnion (pairwiseDisjoint_harperScheduledPrimeBlock_add y start n)]
    apply Finset.sum_congr rfl
    intro j hj
    unfold candidateRankinScheduledOscillation
    apply Finset.sum_congr rfl
    intro p hp
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg
      (Nat.prime_of_mem_primesBelow p.property).pos]
    ring
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |candidateRankinScheduledOscillation y (start + j) a (2 * t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, E (start + j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      apply hosc 1 (start + j) y (by omega)
        ((monotone_harperBlockEndpoint (by omega)).trans hy) a ha t t
      · rw [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])]
        norm_num
        linarith [ht.1]
      · rw [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])]
        linarith [ht.2]
      · simp
    _ = ∑ j ∈ (Finset.range n).image (fun j => start + j), E j := by
      rw [Finset.sum_image]
      intro i hi j hj h
      exact Nat.add_left_cancel h
    _ ≤ ∑' j, E j := hE.sum_le_tsum _ (fun j hj => hE0 j)


private theorem candidate_rankinPrefix_log_upper
    (y start m : ℕ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (eta : HarperPrimeCube y) :
    Real.log (candidateRankinSubsetNormalizedDensity y
      (harperScheduledPrimeRangeFrom y start m) a t eta) ≤
      2 * harperRankinCenteredLinearPrimeBlockSum y
        (harperScheduledPrimeRangeFrom y start m) a t t eta +
      (∑ p ∈ harperScheduledPrimeRangeFrom y start m, (p.1 : ℝ)⁻¹) +
      (∑ p ∈ harperScheduledPrimeRangeFrom y start m,
        harperRankinEulerRadius p.1 a ^ 2 * Real.cos (2 * t * Real.log (p.1 : ℝ))) +
      1 + 8 / 3 := by
  let P := harperScheduledPrimeRangeFrom y start m
  have hrad (p : HarperPrimeIndex y) : harperRankinEulerRadius p.1 a ^ 2 ≤ (p.1 : ℝ)⁻¹ := by
    have h := pow_le_pow_left₀ (harperRankinEulerRadius_nonneg p.1 a)
      (harperRankinEulerRadius_le_inv_sqrt
        (Nat.prime_of_mem_primesBelow p.property).one_le ha) 2
    simpa [inv_pow, Real.sq_sqrt (Nat.cast_nonneg p.1)] using h
  have hfour : (∑ p ∈ P, harperRankinEulerRadius p.1 a ^ 4) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ P, (p.1 : ℝ)⁻¹ ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        simpa only [← pow_mul, Nat.reduceMul] using pow_le_pow_left₀ (sq_nonneg _) (hrad p) 2
      _ ≤ harperPrimeSquareBudget y := Finset.sum_le_sum_of_subset_of_nonneg
        P.subset_univ (fun p hp hnp => by positivity)
      _ ≤ 1 := harperPrimeSquareBudget_le_one y
  have hcubic : (∑ p ∈ P, (4 / 3 : ℝ) * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) ≤ 8 / 3 := by
    calc
      _ = 2 * harperBlockCubicRemainder y P := by
        unfold harperBlockCubicRemainder
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ 2 * ((4 / 3 : ℝ) * (Real.sqrt (harperBlockEndpoint start : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (harperBlockCubicRemainder_rangeFrom_le y start m) (by norm_num)
      _ ≤ 8 / 3 := by
        have h := harperScheduledLogTaylorAllowance_le_four_thirds start
        change (4 / 3 : ℝ) * (Real.sqrt (harperBlockEndpoint start : ℝ))⁻¹ ≤ 4 / 3 at h
        linarith
  have hlog : Real.log (candidateRankinSubsetNormalizedDensity y P a t eta) ≤
      ∑ p ∈ P, (2 * harperRankinCenteredLinearPrimeIncrement p.1 a t t (eta p) +
        harperRankinEulerRadius p.1 a ^ 2 +
        harperRankinEulerRadius p.1 a ^ 2 * Real.cos (2 * t * Real.log (p.1 : ℝ)) +
        harperRankinEulerRadius p.1 a ^ 4 +
        (4 / 3 : ℝ) * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) := by
    unfold candidateRankinSubsetNormalizedDensity
    rw [Real.log_prod (fun p hp => (div_pos
      (harperRankinCoordinateFactor_pos (Nat.prime_of_mem_primesBelow p.property) ha t (eta p))
      (harperRankinEulerNormalizer_pos p.1 a)).ne')]
    apply Finset.sum_le_sum
    intro p hp
    apply candidate_rankin_log_normalized_factor_le
      (Nat.prime_of_mem_primesBelow p.property) _ ha
    have hmem := (mem_harperScheduledPrimeRangeFrom p).mp hp
    have := harperBlockEndpoint_ge_sixteen start
    omega
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hlog
  rw [← Finset.mul_sum] at hcubic
  have hradSum := Finset.sum_le_sum (s := P) (fun p hp => hrad p)
  change _ ≤ 2 * (∑ p ∈ P, harperRankinCenteredLinearPrimeIncrement p.1 a t t (eta p)) +
    (∑ p ∈ P, (p.1 : ℝ)⁻¹) +
    (∑ p ∈ P, harperRankinEulerRadius p.1 a ^ 2 * Real.cos (2 * t * Real.log (p.1 : ℝ))) + 1 + 8 / 3
  linarith



theorem candidate_exists_rankinLogBallot_prefixDensity_le_powTwo_div_fourth :
    ∃ B > 0, ∃ J : ℕ, ∀ start n y : ℕ, J + 1 ≤ start →
      harperBlockEndpoint (start + n) ≤ y → ∀ a : ℝ, 0 ≤ a →
        ∀ t ∈ harperLowerVerticalBand, ∀ eta ∈ harperRankinLogBallotCubeEvent y start n a t,
          ∀ k : Fin n, candidateRankinSubsetNormalizedDensity y
            (harperScheduledPrimeRangeFrom y start (k.val + 1)) a t eta ≤
              B * (2 : ℝ) ^ (k.val + 1) / (((k.val + 1 : ℕ) : ℝ) ^ 4) := by
  obtain ⟨K, hK, Jo, ho⟩ := candidate_rankinPrefix_oscillation_bound
  obtain ⟨L, hL, Jr, hr⟩ := exists_harperScheduledCentralBandVerticalCumulativeDrift_constant_bound
  let C := 2 + L + K + 1 + 8 / 3
  refine ⟨Real.exp C, Real.exp_pos C, max Jo Jr, ?_⟩
  intro start n y hstart hy a ha t ht eta heta k
  let m := k.val + 1
  have hm : m ≤ n := by dsimp [m]; omega
  have hym : harperBlockEndpoint (start + m) ≤ y :=
    (monotone_harperBlockEndpoint (by omega)).trans hy
  have hosc := ho start m y (by omega) hym a ha t ht
  have hrecip := (hr 1 start n y (by omega) hy t
    (by rw [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])]; norm_num; linarith [ht.1])
    (by rw [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])]; simpa using ht.2) k).1
  have hsum : (∑ p ∈ harperScheduledPrimeRangeFrom y start m, (p.1 : ℝ)⁻¹) ≤
      (m : ℝ) * Real.log 2 + L := by
    rw [sum_inv_harperScheduledPrimeRangeFrom_eq,
      ← sum_Iic_eq_sum_fin_prefix (fun q => harperScheduledReciprocalMass y (start + q)) k]
    linarith [le_of_abs_le hrecip]
  have hpinch := candidate_rankinCenteredRangeFrom_le_forwardLog y start n a t eta heta k
  have hlog := candidate_rankinPrefix_log_upper y start m ha t eta
  have hexp : Real.log (candidateRankinSubsetNormalizedDensity y
      (harperScheduledPrimeRangeFrom y start m) a t eta) ≤
        (m : ℝ) * Real.log 2 + C - 4 * Real.log (m : ℝ) := by
    dsimp [C, m] at *
    linarith [le_of_abs_le hosc]
  have hpos := candidate_rankinSubsetNormalizedDensity_pos y
    (harperScheduledPrimeRangeFrom y start m) ha t eta
  have hmpos : (0 : ℝ) < m := by dsimp [m]; positivity
  calc
    _ ≤ Real.exp ((m : ℝ) * Real.log 2 + C - 4 * Real.log (m : ℝ)) :=
      (Real.log_le_iff_le_exp hpos).mp hexp
    _ = Real.exp C * (2 : ℝ) ^ m / (m : ℝ) ^ 4 := by
      rw [show (m : ℝ) * Real.log 2 + C - 4 * Real.log (m : ℝ) =
        C + (m : ℝ) * Real.log 2 - 4 * Real.log (m : ℝ) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [show (4 : ℝ) * Real.log (m : ℝ) = ((4 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hmpos]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRowContraction.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateRowRearrange (k : ℕ) :
    ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) ≃ᵐ
      (((Fin k → ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) where
  toFun z := ((fun i => (z.1 i).1, fun i => (z.2 i).1),
    (fun i => (z.1 i).2, fun i => (z.2 i).2))
  invFun z := (fun i => (z.1.1 i, z.2.1 i), fun i => (z.1.2 i, z.2.2 i))
  left_inv z := by ext <;> rfl
  right_inv z := by ext <;> rfl
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private theorem preserving_interchange {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] [SigmaFinite σ] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ρ.prod σ)
  have h₂ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν ρ σ).symm
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν σ)
  have h₅ := (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))


theorem candidate_measurePreserving_rowRearrange (μ ν : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ν] (k : ℕ) :
    MeasurePreserving (candidateRowRearrange k)
      (candidateRowPowerMeasure (μ.prod ν) k)
      ((candidateRowPowerMeasure μ k).prod (candidateRowPowerMeasure ν k)) := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k) (fun _ => μ) (fun _ => ν)
  exact (preserving_interchange (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => ν)
    (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => ν)).comp (h.prod h)



theorem candidate_rowPowerMeasure_restrict (ν : Measure (ℝ × ℝ)) [SigmaFinite ν]
    (E : Set (ℝ × ℝ)) (k : ℕ) :
    candidateRowPowerMeasure (ν.restrict E) k =
      (candidateRowPowerMeasure ν k).restrict
        ((univ.pi fun _ : Fin k => E) ×ˢ (univ.pi fun _ : Fin k => E)) := by
  unfold candidateRowPowerMeasure
  rw [← Measure.restrict_pi_pi, Measure.prod_restrict]





theorem candidate_integral_row_kernel_contraction (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : ℕ)
    {F : ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ}
    (hFm : Measurable F) (hFi : Integrable F (candidateRowPowerMeasure μ k))
    (hF : ∀ x, 0 ≤ F x) {w : ℝ × ℝ → ℝ} (hwm : Measurable w)
    (hw : ∀ z, 0 ≤ w z) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hwC : ∀ z, w z ≤ C) (hrow : ∀ x, (∫ y, w (x, y) ∂ν) ≤ M) :
    Integrable (fun z => F ((candidateRowRearrange k z).1) * candidateRowProduct w z)
      (candidateRowPowerMeasure (μ.prod ν) k) ∧
    (∫ z, F ((candidateRowRearrange k z).1) * candidateRowProduct w z
      ∂candidateRowPowerMeasure (μ.prod ν) k) ≤
      M ^ (2 * k) * ∫ x, F x ∂candidateRowPowerMeasure μ k := by
  letI : IsFiniteMeasure (candidateRowPowerMeasure μ k) := by
    unfold candidateRowPowerMeasure
    infer_instance
  letI : IsFiniteMeasure (candidateRowPowerMeasure ν k) := by
    unfold candidateRowPowerMeasure
    infer_instance
  let G := fun z : (((Fin k → ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) =>
    F z.1 * ((∏ i, w (z.1.1 i, z.2.1 i)) * ∏ i, w (z.1.2 i, z.2.2 i))
  have hbound (z : (((Fin k → ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)))) :
      ‖((∏ i, w (z.1.1 i, z.2.1 i)) * ∏ i, w (z.1.2 i, z.2.2 i))‖ ≤ C ^ (2 * k) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Finset.prod_nonneg fun _ _ => hw _) (Finset.prod_nonneg fun _ _ => hw _))]
    calc
      _ ≤ (∏ _ : Fin k, C) * ∏ _ : Fin k, C := mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => hw _) (fun _ _ => hwC _))
        (Finset.prod_le_prod₀ (fun _ _ => hw _) (fun _ _ => hwC _))
        (Finset.prod_nonneg fun _ _ => hw _) (Finset.prod_nonneg fun _ _ => hC)
      _ = _ := by simp [← pow_add]; congr 1; omega
  have hGi : Integrable G ((candidateRowPowerMeasure μ k).prod (candidateRowPowerMeasure ν k)) := by
    have hi := hFi.mul_prod (integrable_const (1 : ℝ) (μ := candidateRowPowerMeasure ν k))
    simp only [mul_one] at hi
    exact hi.mul_bdd (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ hbound)
  have hinner (x : (Fin k → ℝ) × (Fin k → ℝ)) :
      (∫ y, ((∏ i, w (x.1 i, y.1 i)) * ∏ i, w (x.2 i, y.2 i))
        ∂candidateRowPowerMeasure ν k) ≤ M ^ (2 * k) := by
    calc
      _ = (∫ y : Fin k → ℝ, ∏ i, w (x.1 i, y i) ∂Measure.pi (fun _ => ν)) *
          (∫ y : Fin k → ℝ, ∏ i, w (x.2 i, y i) ∂Measure.pi (fun _ => ν)) :=
        integral_prod_mul _ _
      _ = (∏ i, ∫ y, w (x.1 i, y) ∂ν) * ∏ i, ∫ y, w (x.2 i, y) ∂ν := by
        exact congrArg₂ (fun a b : ℝ => a * b)
          (integral_fintype_prod_eq_prod (μ := fun _ => ν) (fun i y => w (x.1 i, y)))
          (integral_fintype_prod_eq_prod (μ := fun _ => ν) (fun i y => w (x.2 i, y)))
      _ ≤ (∏ _ : Fin k, M) * ∏ _ : Fin k, M := mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => hw _) (fun _ _ => hrow _))
        (Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => hw _) (fun _ _ => hrow _))
        (Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => hw _)
        (Finset.prod_nonneg fun _ _ => hM)
      _ = _ := by simp [← pow_add]; congr 1; omega
  refine ⟨?_, ?_⟩
  · exact ((candidate_measurePreserving_rowRearrange μ ν k).integrable_comp_emb
      (candidateRowRearrange k).measurableEmbedding).mpr hGi
  calc
    _ = ∫ z, G z ∂(candidateRowPowerMeasure μ k).prod (candidateRowPowerMeasure ν k) := by
      exact (candidate_measurePreserving_rowRearrange μ ν k).integral_comp' G
    _ = ∫ x, ∫ y, G (x, y) ∂candidateRowPowerMeasure ν k ∂candidateRowPowerMeasure μ k :=
      integral_prod _ hGi
    _ ≤ ∫ x, F x * M ^ (2 * k) ∂candidateRowPowerMeasure μ k := by
      apply integral_mono hGi.integral_prod_left (hFi.mul_const _)
      intro x
      dsimp only [G]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hinner x) (hF x)
    _ = _ := by rw [integral_mul_const]; ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFarMass.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceFarAnnulus (h M d : ℝ) : Set (ℝ × ℝ) :=
  {z | h ≤ |z.1| ∧ |z.1| ≤ M ∧ h ≤ |z.2| ∧ |z.2| ≤ M ∧ d ≤ |z.1 - z.2|}



def candidateEulerBandFarMass (Y : ℕ) (T B h M d : ℝ) (ω : Omega) : ℝ :=
  ∫ z in candidateCovarianceFarAnnulus h M d,
    candidateEulerBandRowWeight Y ω T B z ∂volume.prod volume

theorem candidate_measurableSet_farAnnulus (h M d : ℝ) :
    MeasurableSet (candidateCovarianceFarAnnulus h M d) := by
  unfold candidateCovarianceFarAnnulus
  exact (measurableSet_le measurable_const measurable_fst.abs).inter
    ((measurableSet_le measurable_fst.abs measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd.abs).inter
        ((measurableSet_le measurable_snd.abs measurable_const).inter
          (measurableSet_le measurable_const (measurable_fst.sub measurable_snd).abs))))

private theorem far_subset_box (h M d : ℝ) : candidateCovarianceFarAnnulus h M d ⊆
    Icc (-M) M ×ˢ Icc (-M) M := by
  intro z hz
  exact ⟨abs_le.mp hz.2.1, abs_le.mp hz.2.2.2.1⟩

private theorem finite_far_measure (h M d : ℝ) :
    IsFiniteMeasure ((volume.prod volume).restrict (candidateCovarianceFarAnnulus h M d)) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (far_subset_box h M d)).trans_lt
    ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := volume.prod volume))).ne



theorem candidate_criticalEuler_norm_le_two_sqrt_density (Y : ℕ) (ω : Omega) (t : ℝ) :
    ‖candidateEulerAngularApprox Y 0 ω t‖ ≤ 2 * Real.sqrt (Problem520.harperEulerDensity Y ω t) := by
  have hd := Problem520.harperEulerDensity_nonneg Y ω t
  have he := candidate_eulerBandSquaredWeight_eq_norm_sq Y ω t
  have hs : ‖candidateEulerAngularApprox Y 0 ω t‖ ^ 2 ≤ 4 * Problem520.harperEulerDensity Y ω t := by
    rw [← he, candidateEulerBandSquaredWeight]
    apply (div_le_iff₀ (by positivity : 0 < (1 / 2 : ℝ) ^ 2 + t ^ 2)).mpr
    nlinarith [mul_nonneg hd (sq_nonneg t)]
  nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg (Problem520.harperEulerDensity Y ω t),
    norm_nonneg (candidateEulerAngularApprox Y 0 ω t)]



theorem candidate_eulerBandRowWeight_le_halfDensityPair (Y : ℕ) (ω : Omega)
    (T B : ℝ) (z : ℝ × ℝ) :
    candidateEulerBandRowWeight Y ω T B z ≤
      4 * (Real.sqrt (Problem520.harperEulerDensity Y ω z.1) *
        Real.sqrt (Problem520.harperEulerDensity Y ω z.2)) *
          ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ := by
  unfold candidateEulerBandRowWeight
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul (candidate_criticalEuler_norm_le_two_sqrt_density Y ω z.1)
    (candidate_criticalEuler_norm_le_two_sqrt_density Y ω z.2) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private theorem rowWeight_nonneg (Y : ℕ) (ω : Omega) (T B : ℝ) (z : ℝ × ℝ) :
    0 ≤ candidateEulerBandRowWeight Y ω T B z := by unfold candidateEulerBandRowWeight; positivity

private theorem rowWeight_uniform (Y : ℕ) {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    (ω : Omega) (z : ℝ × ℝ) :
    candidateEulerBandRowWeight Y ω T B z ≤
      4 * Problem520.harperEulerDensityUniformBound Y * Real.log (B / T) := by
  have hpair : Real.sqrt (Problem520.harperEulerDensity Y ω z.1) *
      Real.sqrt (Problem520.harperEulerDensity Y ω z.2) ≤
        Problem520.harperEulerDensityUniformBound Y := by
    have hh := mul_le_mul
      (Real.sqrt_le_sqrt (Problem520.harperEulerDensity_le_uniformBound Y ω z.1))
      (Real.sqrt_le_sqrt (Problem520.harperEulerDensity_le_uniformBound Y ω z.2))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simpa only [← pow_two, Real.sq_sqrt (Problem520.harperEulerDensityUniformBound_nonneg Y)] using hh
  exact (candidate_eulerBandRowWeight_le_halfDensityPair Y ω T B z).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpair (by norm_num))
      (candidate_whiteKernel_norm_le_log hT hTB _) (norm_nonneg _)
      (mul_nonneg (by norm_num) (Problem520.harperEulerDensityUniformBound_nonneg Y)))



theorem candidate_measurable_eulerBandRowWeight_joint (Y : ℕ) (T B : ℝ) :
    Measurable (fun z : (ℝ × ℝ) × Omega => candidateEulerBandRowWeight Y z.2 T B z.1) := by
  have hA := measurable_candidateEulerAngularApprox Y 0
  have hK := candidate_measurable_whiteKernel T B
  unfold candidateEulerBandRowWeight
  fun_prop



theorem candidate_integrable_farRowWeight_joint (Y : ℕ) {T B : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (h M d : ℝ) :
    Integrable (fun z : (ℝ × ℝ) × Omega => candidateEulerBandRowWeight Y z.2 T B z.1)
      (((volume.prod volume).restrict (candidateCovarianceFarAnnulus h M d)).prod mu) := by
  letI := finite_far_measure h M d
  apply (integrable_const (4 * Problem520.harperEulerDensityUniformBound Y * Real.log (B / T))).mono'
    (candidate_measurable_eulerBandRowWeight_joint Y T B).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rowWeight_nonneg Y z.2 T B z.1)]
    exact rowWeight_uniform Y hT hTB z.2 z.1

private theorem rowWeight_integrable_fixed (Y : ℕ) (ω : Omega) {T B : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (h M d : ℝ) :
    IntegrableOn (candidateEulerBandRowWeight Y ω T B) (candidateCovarianceFarAnnulus h M d)
      (volume.prod volume) := by
  letI := finite_far_measure h M d
  apply (integrable_const (4 * Problem520.harperEulerDensityUniformBound Y * Real.log (B / T))).mono'
    (((candidate_measurable_eulerBandRowWeight_joint Y T B).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    change ‖candidateEulerBandRowWeight Y ω T B z‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (rowWeight_nonneg Y ω T B z)]
    exact rowWeight_uniform Y hT hTB ω z


theorem candidate_measurable_farMass (Y : ℕ) (T B h M d : ℝ) :
    Measurable (candidateEulerBandFarMass Y T B h M d) := by
  have hs : Measurable (fun z : Omega × (ℝ × ℝ) => (z.2, z.1)) :=
    measurable_snd.prodMk measurable_fst
  have hm0 := (candidate_measurable_eulerBandRowWeight_joint Y T B).comp hs
  have hm : Measurable (fun z : Omega × (ℝ × ℝ) => candidateEulerBandRowWeight Y z.1 T B z.2) := by
    simpa only [Function.comp_def] using hm0
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := (volume.prod volume).restrict (candidateCovarianceFarAnnulus h M d))).measurable

theorem candidate_integrable_farMass (Y : ℕ) {T B : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (h M d : ℝ) :
    Integrable (candidateEulerBandFarMass Y T B h M d) mu :=
  (candidate_integrable_farRowWeight_joint Y hT hTB h M d).integral_prod_right

theorem candidate_farMass_nonneg (Y : ℕ) (T B h M d : ℝ) (ω : Omega) :
    0 ≤ candidateEulerBandFarMass Y T B h M d ω :=
  integral_nonneg (rowWeight_nonneg Y ω T B)


theorem candidate_integral_farMass_eq (Y : ℕ) {T B : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (h M d : ℝ) :
    (∫ ω, candidateEulerBandFarMass Y T B h M d ω ∂mu) =
      ∫ z in candidateCovarianceFarAnnulus h M d,
        (∫ ω, candidateEulerBandRowWeight Y ω T B z ∂mu) ∂volume.prod volume := by
  exact (integral_integral_swap (f := fun z ω => candidateEulerBandRowWeight Y ω T B z)
    (candidate_integrable_farRowWeight_joint Y hT hTB h M d)).symm




theorem candidate_restricted_far_covariance_norm_le (Y : ℕ) (ω : Omega)
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (h M d u v : ℝ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hsub : S ⊆ candidateCovarianceFarAnnulus h M d) :
    ‖∫ z in S, candidateEulerAngularApprox Y 0 ω z.1 *
      starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
      candidateCovariancePhase (u * z.1 - v * z.2) *
      candidateCovarianceWhiteKernel T B (z.1 - z.2) ∂volume.prod volume‖ ≤
        candidateEulerBandFarMass Y T B h M d ω := by
  have he (z : ℝ × ℝ) :
      ‖candidateEulerAngularApprox Y 0 ω z.1 *
        starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
        candidateCovariancePhase (u * z.1 - v * z.2) *
        candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ = candidateEulerBandRowWeight Y ω T B z := by
    simp only [norm_mul, Complex.norm_conj, candidateCovariancePhase,
      Complex.norm_exp_ofReal_mul_I, mul_one, candidateEulerBandRowWeight]
  calc
    _ ≤ ∫ z in S, ‖candidateEulerAngularApprox Y 0 ω z.1 *
        starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
        candidateCovariancePhase (u * z.1 - v * z.2) *
        candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ ∂volume.prod volume :=
      norm_integral_le_integral_norm _
    _ = ∫ z in S, candidateEulerBandRowWeight Y ω T B z ∂volume.prod volume := by simp_rw [he]
    _ ≤ _ := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (ae_of_all _ (rowWeight_nonneg Y ω T B)) (rowWeight_integrable_fixed Y ω hT hTB h M d)



theorem candidate_farMass_cylinder_markov_le (s : Finset ℕ) (η : s → Bool)
    (Y : ℕ) {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (h M d R : ℝ) :
    R * (candidateCylinderLaw s η).real
      {ω | R ≤ candidateEulerBandFarMass Y T B h M d ω} ≤
        (∫ ω, candidateEulerBandFarMass Y T B h M d ω ∂mu) /
          mu.real (candidateCylinder s η) := by
  have hi := candidateCylinderLaw_integral_nonneg_le s η
    (candidate_integrable_farMass Y hT hTB h M d) (candidate_farMass_nonneg Y T B h M d)
  exact (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (candidate_farMass_nonneg Y T B h M d)) hi.1 R).trans hi.2

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScreenMeasurability.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144
noncomputable section


theorem candidate_measurableSet_randomScreen_section (S : Omega → Set ℝ)
    (hS : MeasurableSet {z : Omega × ℝ | z.2 ∈ S z.1}) (ω : Omega) :
    MeasurableSet (S ω) := by
  exact hS.preimage (measurable_const.prodMk measurable_id)

private theorem measurable_screenInverse_joint (A : Omega → ℝ → ℂ)
    (hAm : Measurable (Function.uncurry A)) (S : Omega → Set ℝ)
    (hS : MeasurableSet {z : Omega × ℝ | z.2 ∈ S z.1}) :
    Measurable (fun z : Omega × ℝ => candidateCovarianceScreenInverse (A z.1) (S z.1) z.2) := by
  have hm : Measurable (fun z : (Omega × ℝ) × ℝ => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hE : MeasurableSet {z : (Omega × ℝ) × ℝ | z.2 ∈ S z.1.1} := hS.preimage hm
  have hA : Measurable (fun z : (Omega × ℝ) × ℝ => A z.1.1 z.2) := hAm.comp hm
  have hp : Measurable (fun z : (Omega × ℝ) × ℝ =>
      candidateCovariancePhase (z.1.2 * z.2)) := by
    unfold candidateCovariancePhase
    fun_prop
  let f : (Omega × ℝ) × ℝ → ℂ := fun z =>
    (S z.1.1).indicator (fun τ => A z.1.1 τ * candidateCovariancePhase (z.1.2 * τ)) z.2
  have hf : Measurable f := by
    exact (hA.mul hp).indicator hE
  have hi := StronglyMeasurable.integral_prod_right
    (f := fun (z : Omega × ℝ) τ => f (z, τ)) (ν := volume) hf.stronglyMeasurable
  have hc := hi.measurable.const_mul (2 * Real.pi : ℂ)⁻¹
  have he (z : Omega × ℝ) : (∫ τ, f (z, τ)) =
      ∫ τ in S z.1, A z.1 τ * candidateCovariancePhase (z.2 * τ) := by
    dsimp only [f]
    rw [integral_indicator (candidate_measurableSet_randomScreen_section S hS z.1)]
  simpa only [he, candidateCovarianceScreenInverse] using hc




theorem candidate_measurable_eulerScreenInverse_joint (Y : ℕ) (S : Omega → Set ℝ)
    (hS : MeasurableSet {z : Omega × ℝ | z.2 ∈ S z.1}) :
    Measurable (fun z : Omega × ℝ =>
      candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 z.1) (S z.1) z.2) :=
  measurable_screenInverse_joint (candidateEulerAngularApprox Y 0)
    (measurable_candidateEulerAngularApprox Y 0) S hS



theorem candidate_measurable_eulerScreenWhiteKernel_joint (Y : ℕ) (S : Omega → Set ℝ)
    (hS : MeasurableSet {z : Omega × ℝ | z.2 ∈ S z.1}) (T B u : ℝ) :
    Measurable (fun z : Omega × ℝ => candidateEulerScreenWhiteKernel Y z.1 (S z.1) T B u z.2) := by
  have hm : Measurable (fun z : Omega × ℝ => (z.1, u - z.2)) :=
    measurable_fst.prodMk (measurable_const.sub measurable_snd)
  have hi := (candidate_measurable_eulerScreenInverse_joint Y S hS).comp hm
  have hv : Measurable (fun z : Omega × ℝ =>
      (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 z.1)
        (S z.1) (u - z.2)).re / Real.sqrt z.2) :=
    hi.re.div (Real.continuous_sqrt.measurable.comp measurable_snd)
  have he : MeasurableSet {z : Omega × ℝ | z.2 ∈ Ioc T B} :=
    measurableSet_Ioc.preimage measurable_snd
  exact hv.indicator he

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScreenGram.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144
noncomputable section



theorem candidate_finiteEuler_white_screen_covariance_eq
    (Y : ℕ) (ω : Omega) {S : Set ℝ} (hS : MeasurableSet S)
    (H : ℝ) (hsub : S ⊆ Icc (-H) H) (u v B : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ r in Icc T B, ((1 / r : ℝ) : ℂ) *
      candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (u - r) *
      starRingEnd ℂ
        (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (v - r))) =
    (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ z in S ×ˢ S,
      candidateEulerAngularApprox Y 0 ω z.1 *
        starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
        candidateCovariancePhase (u * z.1 - v * z.2) *
        candidateCovarianceWhiteKernel T B (z.1 - z.2) ∂volume.prod volume := by
  let A := candidateEulerAngularApprox Y 0 ω
  let ν : Measure ℝ := volume.restrict (Icc (-H) H)
  have hw : IntegrableOn (fun r : ℝ => ((1 / r : ℝ) : ℂ)) (Icc T B) := by
    apply ContinuousOn.integrableOn_Icc
    apply Complex.continuous_ofReal.comp_continuousOn
    exact continuousOn_const.div continuousOn_id (fun r hr => (hT.trans_le hr.1).ne')
  have hAc := candidate_continuous_criticalEulerAngularApprox Y ω
  have hAi : IntegrableOn (S.indicator A) (Icc (-H) H) :=
    hAc.integrableOn_Icc.indicator hS
  simp_rw [candidate_screenInverse_eq_bandInverse (candidateEulerAngularApprox Y 0 ω) hS H hsub]
  rw [candidate_band_covariance_eq_measureKernel _ _ _ _ _ _ (by fun_prop) hw
    (hAc.measurable.indicator hS) hAi]
  apply congrArg (fun z : ℂ => (2 * Real.pi : ℂ)⁻¹ ^ 2 * z)
  let F : ℝ × ℝ → ℂ := fun z => A z.1 * starRingEnd ℂ (A z.2) *
    candidateCovariancePhase (u * z.1 - v * z.2) *
      candidateCovarianceWhiteKernel T B (z.1 - z.2)
  have he (z : ℝ × ℝ) :
      S.indicator A z.1 * starRingEnd ℂ (S.indicator A z.2) *
        candidateCovariancePhase (u * z.1 - v * z.2) *
        candidateCovarianceWhiteKernel T B (z.1 - z.2) =
      (S ×ˢ S).indicator F z := by
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ S <;> simp [F, h₁, h₂]
  change (∫ z, S.indicator A z.1 * starRingEnd ℂ (S.indicator A z.2) *
    candidateCovariancePhase (u * z.1 - v * z.2) *
    candidateCovarianceWhiteKernel T B (z.1 - z.2) ∂ν.prod ν) =
      ∫ z in S ×ˢ S, F z ∂volume.prod volume
  simp_rw [he]
  rw [integral_indicator (hS.prod hS), ← Measure.prod_restrict]
  have hν : ν.restrict S = volume.restrict S := by
    dsimp only [ν]
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr hsub]
  rw [hν, Measure.prod_restrict]



theorem candidate_eulerScreenWhiteKernel_covariance_eq (Y : ℕ) (ω : Omega)
    {S : Set ℝ} (hS : MeasurableSet S) (hSym : ∀ τ, τ ∈ S ↔ -τ ∈ S)
    (H : ℝ) (hsub : S ⊆ Icc (-H) H) (B u v : ℝ) {T : ℝ} (hT : 0 < T) :
    ((∫ r, candidateEulerScreenWhiteKernel Y ω S T B u r *
      candidateEulerScreenWhiteKernel Y ω S T B v r : ℝ) : ℂ) =
    (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ z in S ×ˢ S,
      candidateEulerAngularApprox Y 0 ω z.1 *
        starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
        candidateCovariancePhase (u * z.1 - v * z.2) *
        candidateCovarianceWhiteKernel T B (z.1 - z.2) ∂volume.prod volume := by
  have he : ((∫ r, candidateEulerScreenWhiteKernel Y ω S T B u r *
      candidateEulerScreenWhiteKernel Y ω S T B v r : ℝ) : ℂ) =
      ∫ r in Icc T B, ((1 / r : ℝ) : ℂ) *
        candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (u - r) *
        starRingEnd ℂ
          (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (v - r)) := by
    rw [← integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      by_cases hr : r ∈ Ioc T B
      · have hr0 : 0 ≤ r := (hT.trans hr.1).le
        simp only [candidateEulerScreenWhiteKernel, indicator_of_mem hr]
        have ha :
            (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (u - r)).re /
              Real.sqrt r *
              ((candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (v - r)).re /
                Real.sqrt r) =
            (1 / r) *
              (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (u - r)).re *
              (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (v - r)).re := by
          rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hr0]
          ring
        rw [ha]
        simp only [Complex.ofReal_mul, candidate_eulerScreenInverse_ofReal_re Y ω hS hSym,
          candidate_screenInverse_conj (candidate_criticalEuler_conj Y ω) hS hSym]
      · simp [candidateEulerScreenWhiteKernel, hr]
  exact he.trans (candidate_finiteEuler_white_screen_covariance_eq Y ω hS H hsub u v B hT)

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceTopComparison.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144
open Erdos.Problem520



theorem candidate_exists_topEulerBandWhiteTotalError_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (u : ι → ℝ) (T H B : ℝ),
      Real.log (harperBlockEndpoint 0 : ℝ) ≤ T → 0 < H →
      (∀ i, u i ≤ 3 / 2 * T) → (∀ i, u i ≤ B) →
      (∫ ω, candidateEulerBandWhiteTotalError (candidateEulerTopCutoff T) u H T B ω ∂mu) ≤
        C * Fintype.card ι / H := by
  obtain ⟨C, hC, hb⟩ := candidate_exists_whiteEulerCutoffError_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro ι _ u T H B hTlog hH hu huB
  have hT : 0 < T := (Real.log_pos (by
    exact_mod_cast (harperBlockEndpoint_ge_sixteen 0).trans_lt'
      (by norm_num : 1 < 16))).trans_le hTlog
  have hY (i : ι) := candidateEulerTopCutoff_covers_prefix hTlog (hu i)
  have hY2 : 2 ≤ candidateEulerTopCutoff T :=
    (by norm_num : 2 ≤ 16).trans (harperBlockEndpoint_ge_sixteen _)
  unfold candidateEulerBandWhiteTotalError
  rw [integral_finsetSum _ (fun i _ =>
    candidate_integrable_eulerBandWhiteKernel_error _ hH hT B (u i) (huB i) (hY i))]
  calc
    _ ≤ ∑ i : ι, C / H := by
      apply Finset.sum_le_sum
      intro i _
      simp_rw [candidate_eulerBandWhiteKernel_error_eq _ _ H B (u i) hT (huB i)]
      exact hb _ H T B (u i) hY2 hH hT (candidateEulerTopCutoff_log_bounds hTlog).2 (hY i)
    _ = _ := by simp; ring




end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailUnconditional.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Erdos.Problem1144


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyRegression.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144

theorem candidate_rankinRegressionResidualVariance_nonneg
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real)
    (ha : 0 < harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t) :
    0 ≤ harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s s s -
      harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s ^ (2 : Nat) /
        harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t := by
  let a := harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t
  let b := harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s s s
  let q := harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s
  have hproj := harperRankinTwoHeightProjectedBlockVariance_nonneg
    y S σ hσ t s q (-a)
  rw [harperRankinTwoHeightProjectedBlockVariance_eq_coordinateCovariance] at hproj
  have hdet : 0 ≤ a * b - q ^ (2 : Nat) := by
    have hmul : 0 ≤ a * (a * b - q ^ (2 : Nat)) := by
      dsimp only [a, b, q] at hproj ⊢
      nlinarith
    nlinarith [hmul, show 0 < a by simpa only [a] using ha]
  have ha0 : harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t ≠ 0 :=
    ne_of_gt ha
  have heq :
      harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s s s -
          harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s ^ (2 : Nat) /
            harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t =
        (harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t *
              harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s s s -
            harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s ^ (2 : Nat)) /
          harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t := by
    field_simp [ha0]
  rw [heq]
  exact div_nonneg hdet ha.le


noncomputable def candidateRankinRegressionCoefficient
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : ℝ) : ℝ :=
  harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s /
    harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t




noncomputable def candidateRankinRegressionResidualVariance
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : ℝ) : ℝ≥0 :=
  (harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s s s -
    harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s ^ 2 /
      harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t).toNNReal

theorem candidate_coe_rankinRegressionResidualVariance
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : ℝ)
    (hA : 0 < harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t) :
    (candidateRankinRegressionResidualVariance y S σ hσ t s : ℝ) =
      harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s s s -
        harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s ^ 2 /
          harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t := by
  exact Real.coe_toNNReal _
    (candidate_rankinRegressionResidualVariance_nonneg y S σ hσ t s hA)


noncomputable def candidateRankinMatchedGaussianLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : ℝ) : Measure (ℝ × ℝ) :=
  harperGaussianRegressionBlockLaw
    (candidateRankinTwoHeightCoordinateVarianceNNReal y S σ hσ t s t)
    (candidateRankinRegressionResidualVariance y S σ hσ t s)
    (candidateRankinRegressionCoefficient y S σ hσ t s)

instance candidateRankinMatchedGaussianLaw_isProbabilityMeasure
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : ℝ) :
    IsProbabilityMeasure (candidateRankinMatchedGaussianLaw y S σ hσ t s) := by
  unfold candidateRankinMatchedGaussianLaw
  infer_instance


theorem candidate_rankinBivariateCharacteristic_matchedGaussianLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s v w : ℝ)
    (hA : 0 < harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t) :
    harperBivariateCharacteristic (candidateRankinMatchedGaussianLaw y S σ hσ t s) (v, w) =
      Complex.exp (-((harperRankinTwoHeightProjectedBlockVariance y S σ hσ t s v w / 2 : ℝ) : ℂ)) := by
  unfold candidateRankinMatchedGaussianLaw
  rw [harperBivariateCharacteristic_gaussianRegressionBlockLaw,
    coe_candidateRankinTwoHeightCoordinateVarianceNNReal,
    candidate_coe_rankinRegressionResidualVariance y S σ hσ t s hA,
    harperRankinTwoHeightProjectedBlockVariance_eq_coordinateCovariance]
  congr 3
  unfold candidateRankinRegressionCoefficient
  field_simp
  <;> ring



theorem candidate_regression_parameters_of_shifted_window
    {A B C : ℝ} (hA : 13 / 48 ≤ A) (hA' : A ≤ 7 / 16)
    (hB : 13 / 48 ≤ B) (hB' : B ≤ 7 / 16) (hC : |C| ≤ 1 / 16) :
    0 < A ∧ 1 / 4 ≤ A ∧ A ≤ 1 / 2 ∧
      1 / 4 ≤ B - C ^ 2 / A ∧ B - C ^ 2 / A ≤ 1 / 2 ∧ |C / A| ≤ 3 / 8 := by
  have hA0 : 0 < A := by linarith
  have hCsq : C ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [sq_le_sq]
    simpa using hC
  have hdiv0 : 0 ≤ C ^ 2 / A := div_nonneg (sq_nonneg _) hA0.le
  have hdiv : C ^ 2 / A ≤ 3 / 208 := by
    rw [div_le_iff₀ hA0]
    nlinarith
  refine ⟨hA0, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
  linarith


theorem candidate_exists_uniformStart_rankinCovariance_close :
    ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V →
      ∃ gap : ℕ, ∀ j y : ℕ, J ≤ j →
        Problem520.harperBlockEndpoint (j + gap + 1) ≤ y →
          ∀ ha : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t s u v : ℝ,
            |harperRankinTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j)
                  (4 * V / Real.log (y : ℝ))
                  ha
                  t s u v -
                harperTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) t s u v| <
              (1 / 16 : ℝ) := by
  obtain ⟨Jmass, hmass⟩ :=
    Problem520.exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
      (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨c, hc, C, hC, Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  have hsquareTendsto : Tendsto Problem520.harperScheduledSquareEnvelope
      atTop (nhds 0) :=
    Problem520.summable_harperScheduledSquareEnvelope.tendsto_atTop_zero
  have hsquareEventually : ∀ᶠ j : ℕ in atTop,
      Problem520.harperScheduledSquareEnvelope j <
        (1 / 32768 : ℝ) :=
    (tendsto_order.mp hsquareTendsto).2 _ (by norm_num)
  obtain ⟨Jsquare, hsquare⟩ := eventually_atTop.1 hsquareEventually
  refine ⟨max Jmass (max Jerr Jsquare), ?_⟩
  intro V hV
  obtain ⟨gap, hgap⟩ := exists_harperRankinStrongRadialGap V
  refine ⟨gap, ?_⟩
  intro j y hj hy ha t s u v
  have hjmass : Jmass ≤ j := by omega
  have hjerr : Jerr ≤ j := by omega
  have hjsquare : Jsquare ≤ j := by omega
  have hyNear : Problem520.harperBlockEndpoint (j + 1) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hyOne : (1 : ℕ) < y := by
    have hbase :=
      Problem520.harperBlockEndpoint_ge_sixteen (j + gap + 1)
    omega
  have hclose :=
    abs_harperRankinTwoHeightBlockCoordinateCovariance_sub_critical_le
      y (Problem520.harperScheduledPrimeBlock y j) ha
      (fun p hpS ↦ by
        have :=
          Problem520.sixtyFour_le_prime_of_mem_harperScheduledPrimeBlock hpS
        omega)
      (fun p hpS ↦
        harperRankinScheduledPrime_radialWeight_of_strongGap
          hgap hy p hpS)
      t s u v
  have hmassj := hmass j hjmass y hyNear
  change |Problem520.harperScheduledReciprocalMass y j - Real.log 2| <
    (1 / 1000 : ℝ) at hmassj
  have hmassUpper :
      Problem520.harperScheduledReciprocalMass y j <
        (901 / 1000 : ℝ) := by
    have := lt_of_abs_lt hmassj
    nlinarith [Real.log_two_lt_d9]
  have hsquareBound :
      Problem520.harperScheduledSquareMass y j ≤
        Problem520.harperScheduledSquareEnvelope j :=
    (herr j hjerr y hyNear).2.2
  have hsquareSmall := hsquare j hjsquare
  change |harperRankinTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j)
        (4 * V / Real.log (y : ℝ)) ha t s u v -
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s u v| ≤
    (1 / 20 : ℝ) * Problem520.harperScheduledReciprocalMass y j +
      512 * Problem520.harperScheduledSquareMass y j at hclose
  nlinarith




theorem candidate_exists_gap_rankinMatchedGaussian_parameters
    : ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∃ gap : ℕ, ∀ shell j y : ℕ, J + (shell + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + gap + 1) ≤ y →
        ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ),
          ∀ t ∈ harperLowerVerticalBand, ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : ℝ) ^ (shell + 1) < |t - s| →
              let σ := 4 * V / Real.log (y : ℝ)
              let S := Problem520.harperScheduledPrimeBlock y j
              0 < harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t ∧
                1 / 4 ≤ (candidateRankinTwoHeightCoordinateVarianceNNReal y S σ hσ t s t : ℝ) ∧
                (candidateRankinTwoHeightCoordinateVarianceNNReal y S σ hσ t s t : ℝ) ≤ 1 / 2 ∧
                1 / 4 ≤ (candidateRankinRegressionResidualVariance y S σ hσ t s : ℝ) ∧
                (candidateRankinRegressionResidualVariance y S σ hσ t s : ℝ) ≤ 1 / 2 ∧
                |candidateRankinRegressionCoefficient y S σ hσ t s| ≤ 3 / 8 := by
  obtain ⟨Jclose, hclose⟩ := candidate_exists_uniformStart_rankinCovariance_close
  obtain ⟨Jvar, hvar⟩ := exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths
  obtain ⟨Jcov, hcov⟩ := candidate_exists_rankinScheduledCovariance_postCoherence_small
    (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨max Jclose (max Jvar Jcov), ?_⟩
  intro V hV
  obtain ⟨gap, hclose⟩ := hclose V hV
  refine ⟨gap, ?_⟩
  intro shell j y hj hy hσ t ht s hs hsep
  have hnear : Problem520.harperBlockEndpoint (j + 1) ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hct := hclose j y (by omega) hy hσ t s t t
  have hcs := hclose j y (by omega) hy hσ t s s s
  have hvt := hvar j (by omega) y hnear t ht s hs t ht
  have hvs := hvar j (by omega) y hnear t ht s hs s hs
  have hc := hcov shell j y (by omega) hnear _ hσ t ht s hs hsep
  have hp := candidate_regression_parameters_of_shifted_window
    (A := harperRankinTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) _ hσ t s t t)
    (B := harperRankinTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) _ hσ t s s s)
    (C := harperRankinTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) _ hσ t s t s)
    (by linarith [(abs_lt.mp hct).1]) (by linarith [(abs_lt.mp hct).2])
    (by linarith [(abs_lt.mp hcs).1]) (by linarith [(abs_lt.mp hcs).2]) hc.le
  dsimp only
  rw [candidate_coe_rankinRegressionResidualVariance _ _ _ _ _ _ hp.1]
  exact hp

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTwoHeightCorridor.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

set_option maxHeartbeats 800000 in




theorem candidate_rankinScheduledCorridorRectangleMass_le_independent_cutoff
    (y j n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) {a b c d : Real}
    (hn : 4 ≤ n)
    (hab : a ≤ b) (hcd : c ≤ d)
    (habWidth : b - a ≤ 65 * (n : Real))
    (hcdWidth : d - c ≤ 65 * (n : Real))
    (hfrequency :
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hendpoint :
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hcovariance :
      |harperRankinTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) σ hσ t s t s| ≤
        1 / (n : Real) ^ (40 : Nat)) :
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat) *
        (harperRankinTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real
            (Set.Ioc a b ×ˢ Set.Ioc c d) ≤
      (candidateRankinTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real
          (Set.Ioc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
            Set.Ioc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (d + 4 * (1 / (n : Real) ^ (2 : Nat)))) +
        6 / (n : Real) ^ (4 : Nat) := by
  let N : Real := n
  have hN : 4 ≤ N := by
    dsimp only [N]
    exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN2pos : 0 < N ^ (2 : Nat) := pow_pos hNpos _
  have hN4pos : 0 < N ^ (4 : Nat) := pow_pos hNpos _
  have hN8pos : 0 < N ^ (8 : Nat) := pow_pos hNpos _
  have hN40pos : 0 < N ^ (40 : Nat) := pow_pos hNpos _
  have hN48pos : 0 < N ^ (48 : Nat) := pow_pos hNpos _
  have hratio : N ^ (4 : Nat) / N ^ (6 : Nat) = 1 / N ^ (2 : Nat) := by
    field_simp
  have hdelta : 1 / N ^ (2 : Nat) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hN2pos (by norm_num : (0 : Real) < 16)]
    nlinarith [sq_nonneg (N - 4)]
  have hpiInv : (2 * Real.pi)⁻¹ ≤ (1 : Real) := by
    apply inv_le_one_of_one_le₀
    linarith [Real.pi_gt_three]
  have hpiInv0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hpiFactor : (2 * Real.pi)⁻¹ ^ (2 : Nat) ≤ (1 : Real) := by
    nlinarith [sq_nonneg ((2 * Real.pi)⁻¹ - 1)]
  have hfactorG1 :
      |(b + 1 / N ^ (2 : Nat)) -
          (a - 1 / N ^ (2 : Nat))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  have hfactorG2 :
      |(d + 1 / N ^ (2 : Nat)) -
          (c - 1 / N ^ (2 : Nat))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  have hfactorR1 :
      |(b + 1 / N ^ (2 : Nat)) -
          (a - 1 / N ^ (2 : Nat))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  have hfactorR2 :
      |(d + 1 / N ^ (2 : Nat)) -
          (c - 1 / N ^ (2 : Nat))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  let covariance : Real :=
    |harperRankinTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) σ hσ t s t s|
  let EG : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + 1 / N ^ (2 : Nat)) -
        (a - 1 / N ^ (2 : Nat))| *
      |(d + 1 / N ^ (2 : Nat)) -
        (c - 1 / N ^ (2 : Nat))| *
      (16 * covariance * (N ^ (6 : Nat)) ^ (4 : Nat))
  have hEG : EG ≤ 1 / N ^ (4 : Nat) := by
    have hcov : covariance ≤ 1 / N ^ (40 : Nat) := by
      simpa only [covariance, N] using hcovariance
    calc
      EG ≤ 1 * (66 * N) * (66 * N) *
          (16 * (1 / N ^ (40 : Nat)) *
            (N ^ (6 : Nat)) ^ (4 : Nat)) := by
        dsimp only [EG]
        gcongr
      _ = 69696 / N ^ (14 : Nat) := by
        field_simp
        ring
      _ ≤ 1 / N ^ (4 : Nat) := by
        have hN14pos : 0 < N ^ (14 : Nat) := pow_pos hNpos _
        have hN10 : (69696 : Real) ≤ N ^ (10 : Nat) := by
          calc
            (69696 : Real) ≤ 4 ^ (10 : Nat) := by norm_num
            _ ≤ N ^ (10 : Nat) := by gcongr
        rw [div_le_div_iff₀ hN14pos hN4pos]
        calc
          (69696 : Real) * N ^ (4 : Nat) ≤
              N ^ (10 : Nat) * N ^ (4 : Nat) := by gcongr
          _ = 1 * N ^ (14 : Nat) := by ring
  have hbasePos : 0 < 1048576 * N ^ (48 : Nat) := by positivity
  have hsqrtPos :
      0 < Real.sqrt (Problem520.harperBlockEndpoint j : Real) :=
    hbasePos.trans_le (by simpa only [N] using hendpoint)
  have hinvEndpoint :
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ ≤
        (1048576 * N ^ (48 : Nat))⁻¹ := by
    rw [inv_le_inv₀ hsqrtPos hbasePos]
    simpa only [N] using hendpoint
  have hpow30 : N ^ (30 : Nat) ≤ N ^ (36 : Nat) := by
    calc
      N ^ (30 : Nat) = N ^ (30 : Nat) * 1 := by ring
      _ ≤ N ^ (30 : Nat) * N ^ (6 : Nat) := by
        gcongr
        exact one_le_pow₀ hN1
      _ = N ^ (36 : Nat) := by ring
  have hpoly :
      512 * (N ^ (6 : Nat)) ^ (5 : Nat) +
          128 * (N ^ (6 : Nat)) ^ (6 : Nat) ≤
        640 * N ^ (36 : Nat) := by
    calc
      _ = 512 * N ^ (30 : Nat) + 128 * N ^ (36 : Nat) := by ring
      _ ≤ 512 * N ^ (36 : Nat) + 128 * N ^ (36 : Nat) := by gcongr
      _ = 640 * N ^ (36 : Nat) := by ring
  let ER : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + 1 / N ^ (2 : Nat)) - (a - 1 / N ^ (2 : Nat))| *
      |(d + 1 / N ^ (2 : Nat)) - (c - 1 / N ^ (2 : Nat))| *
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (512 * (N ^ (6 : Nat)) ^ (5 : Nat) +
          128 * (N ^ (6 : Nat)) ^ (6 : Nat))
  have hER : ER ≤ 1 / N ^ (4 : Nat) := by
    calc
      ER ≤ 1 * (66 * N) * (66 * N) *
          (1048576 * N ^ (48 : Nat))⁻¹ *
          (640 * N ^ (36 : Nat)) := by
        dsimp only [ER]
        gcongr
      _ = (5445 / 2048 : Real) / N ^ (10 : Nat) := by
        field_simp
        ring
      _ ≤ 1 / N ^ (4 : Nat) := by
        have hN10pos : 0 < N ^ (10 : Nat) := pow_pos hNpos _
        rw [div_le_div_iff₀ hN10pos hN4pos]
        have hsmall : (5445 / 2048 : Real) ≤ N ^ (6 : Nat) := by
          calc
            (5445 / 2048 : Real) ≤ 4 ^ (6 : Nat) := by norm_num
            _ ≤ N ^ (6 : Nat) := by gcongr
        calc
          (5445 / 2048 : Real) * N ^ (4 : Nat) ≤
              N ^ (6 : Nat) * N ^ (4 : Nat) :=
            mul_le_mul_of_nonneg_right hsmall hN4pos.le
          _ = 1 * N ^ (10 : Nat) := by ring
  let beta : Real := (1 - 2 / N ^ (4 : Nat)) ^ (2 : Nat)
  have hN4geTwo : (2 : Real) ≤ N ^ (4 : Nat) := by
    calc
      (2 : Real) ≤ 4 := by norm_num
      _ ≤ N := hN
      _ = N * 1 := by ring
      _ ≤ N * N ^ (3 : Nat) := by
        gcongr
        exact one_le_pow₀ hN1
      _ = N ^ (4 : Nat) := by ring
  have hTwoDiv : 2 / N ^ (4 : Nat) ≤ 1 := by
    rw [div_le_one hN4pos]
    exact hN4geTwo
  have hbeta0 : 0 ≤ beta := by dsimp only [beta]; positivity
  have hbeta1 : beta ≤ 1 := by
    dsimp only [beta]
    apply pow_le_one₀
    · exact sub_nonneg.mpr hTwoDiv
    · exact sub_le_self 1 (by positivity)
  have hlocal := candidate_rankinScheduledRectangleMass_le_independent_explicit
    y j σ hσ t s (N ^ 6) (N ^ 4) hab hcd (pow_pos hNpos _) hN4geTwo
      (by simpa only [N] using hfrequency)
  rw [hratio] at hlocal
  let P := harperRankinTwoHeightPrimeBlockVectorLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  let Q := candidateRankinTwoHeightIndependentGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  have hstart : beta ^ 2 * P.real (Set.Ioc a b ×ˢ Set.Ioc c d) ≤
      beta * P.real (Set.Ioc a b ×ˢ Set.Ioc c d) := by
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    nlinarith
  have hcompare : beta * P.real (Set.Ioc a b ×ˢ Set.Ioc c d) ≤
      Q.real (Set.Ioc (a - 2 * (1 / N ^ 2)) (b + 2 * (1 / N ^ 2)) ×ˢ
        Set.Ioc (c - 2 * (1 / N ^ 2)) (d + 2 * (1 / N ^ 2))) +
        2 / N ^ 4 + EG + ER := by
    convert hlocal using 1 <;> dsimp only [P, Q, beta, EG, ER, covariance] <;> ring
  have hmono : Q.real (Set.Ioc (a - 2 * (1 / N ^ 2)) (b + 2 * (1 / N ^ 2)) ×ˢ
        Set.Ioc (c - 2 * (1 / N ^ 2)) (d + 2 * (1 / N ^ 2))) ≤
      Q.real (Set.Ioc (a - 4 * (1 / N ^ 2)) (b + 4 * (1 / N ^ 2)) ×ˢ
        Set.Ioc (c - 4 * (1 / N ^ 2)) (d + 4 * (1 / N ^ 2))) := by
    apply measureReal_mono _ (measure_ne_top Q _)
    intro z hz
    have hnonneg : 0 ≤ 1 / N ^ 2 := by positivity
    constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  change beta ^ 2 * P.real (Set.Ioc a b ×ˢ Set.Ioc c d) ≤
    Q.real (Set.Ioc (a - 4 * (1 / N ^ 2)) (b + 4 * (1 / N ^ 2)) ×ˢ
      Set.Ioc (c - 4 * (1 / N ^ 2)) (d + 4 * (1 / N ^ 2))) + 6 / N ^ 4
  apply hstart.trans (hcompare.trans _)
  calc
    _ ≤ Q.real (Set.Ioc (a - 4 * (1 / N ^ 2)) (b + 4 * (1 / N ^ 2)) ×ˢ
        Set.Ioc (c - 4 * (1 / N ^ 2)) (d + 4 * (1 / N ^ 2))) +
        2 / N ^ 4 + 1 / N ^ 4 + 1 / N ^ 4 :=
      (add_le_add) (add_le_add (add_le_add hmono le_rfl) hEG) hER
    _ = Q.real (Set.Ioc (a - 4 * (1 / N ^ 2)) (b + 4 * (1 / N ^ 2)) ×ˢ
        Set.Ioc (c - 4 * (1 / N ^ 2)) (d + 4 * (1 / N ^ 2))) + 4 / N ^ 4 := by ring
    _ ≤ _ := by gcongr <;> norm_num



theorem candidate_rankinScheduledClosedRectangleMass_le_independent_cutoff
    (y j n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) {a b c d : Real}
    (hn : 4 ≤ n)
    (hab : a ≤ b) (hcd : c ≤ d)
    (habWidth : b - a ≤ 65 * (n : Real) - 1)
    (hcdWidth : d - c ≤ 65 * (n : Real) - 1)
    (hfrequency :
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hendpoint :
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hcovariance :
      |harperRankinTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) σ hσ t s t s| ≤
        1 / (n : Real) ^ (40 : Nat)) :
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat) *
        (harperRankinTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real
            (Set.Icc a b ×ˢ Set.Icc c d) ≤
      (candidateRankinTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real
          (Set.Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
            Set.Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (d + 4 * (1 / (n : Real) ^ (2 : Nat)))) +
        6 / (n : Real) ^ (4 : Nat) := by
  let P := harperRankinTwoHeightPrimeBlockVectorLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  let Q := candidateRankinTwoHeightIndependentGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let err : Real := 6 / (n : Real) ^ (4 : Nat)
  let e : Nat → Real := fun m ↦ (((m + 1 : Nat) : Real))⁻¹
  let A : Nat → Set (Real × Real) := fun m ↦
    Set.Ioc (a - e m) b ×ˢ Set.Ioc (c - e m) d
  let G : Nat → Set (Real × Real) := fun m ↦
    Set.Ioc ((a - e m) - 4 * (1 / (n : Real) ^ (2 : Nat)))
        (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
      Set.Ioc ((c - e m) - 4 * (1 / (n : Real) ^ (2 : Nat)))
        (d + 4 * (1 / (n : Real) ^ (2 : Nat)))
  have hePos (m : Nat) : 0 < e m := by
    dsimp only [e]
    positivity
  have heOne (m : Nat) : e m ≤ 1 := by
    dsimp only [e]
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hAanti : Antitone A := by
    intro m k hmk x hx
    have hmkCast : ((m + 1 : Nat) : Real) ≤ (k + 1 : Nat) := by
      exact_mod_cast (show m + 1 ≤ k + 1 by omega)
    have he : e k ≤ e m := by
      dsimp only [e]
      exact inv_anti₀ (by positivity) hmkCast
    rcases hx with ⟨⟨hxa, hxb⟩, hxc, hxd⟩
    exact ⟨⟨by dsimp only [e] at he ⊢; linarith, hxb⟩,
      by dsimp only [e] at he ⊢; linarith, hxd⟩
  have hGanti : Antitone G := by
    intro m k hmk x hx
    have hmkCast : ((m + 1 : Nat) : Real) ≤ (k + 1 : Nat) := by
      exact_mod_cast (show m + 1 ≤ k + 1 by omega)
    have he : e k ≤ e m := by
      dsimp only [e]
      exact inv_anti₀ (by positivity) hmkCast
    rcases hx with ⟨⟨hxa, hxb⟩, hxc, hxd⟩
    exact ⟨⟨by dsimp only [e] at he ⊢; linarith, hxb⟩,
      by dsimp only [e] at he ⊢; linarith, hxd⟩
  have hAmeas (m : Nat) : MeasurableSet (A m) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hGmeas (m : Nat) : MeasurableSet (G m) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hAinter : (⋂ m, A m) = Set.Icc a b ×ˢ Set.Icc c d := by
    simpa only [A, e] using
      iInter_prod_Ioc_sub_inv_succ_eq_prod_Icc a b c d
  have hGinter : (⋂ m, G m) =
      Set.Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
        Set.Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (d + 4 * (1 / (n : Real) ^ (2 : Nat))) := by
    have hGeq (m : Nat) : G m =
        Set.Ioc ((a - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
            (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
          Set.Ioc ((c - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
            (d + 4 * (1 / (n : Real) ^ (2 : Nat))) := by
      dsimp only [G]
      congr 1 <;> ring
    calc
      (⋂ m, G m) =
          ⋂ m,
            Set.Ioc ((a - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
                (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
              Set.Ioc ((c - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
                (d + 4 * (1 / (n : Real) ^ (2 : Nat))) := by
            congr 1
            funext m
            exact hGeq m
      _ = _ := by
        simpa only [e] using
          iInter_prod_Ioc_sub_inv_succ_eq_prod_Icc
            (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (b + 4 * (1 / (n : Real) ^ (2 : Nat)))
            (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (d + 4 * (1 / (n : Real) ^ (2 : Nat)))
  have hlocal (m : Nat) : beta * P.real (A m) ≤ Q.real (G m) + err := by
    have habm : a - e m ≤ b := by linarith [hab, hePos m]
    have hcdm : c - e m ≤ d := by linarith [hcd, hePos m]
    have hwidthA : b - (a - e m) ≤ 65 * (n : Real) := by
      have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
      nlinarith [habWidth, heOne m]
    have hwidthC : d - (c - e m) ≤ 65 * (n : Real) := by
      have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
      nlinarith [hcdWidth, heOne m]
    simpa only [P, Q, beta, err, A, G, e] using
      candidate_rankinScheduledCorridorRectangleMass_le_independent_cutoff
        y j n σ hσ t s hn habm hcdm hwidthA hwidthC hfrequency hendpoint
          hcovariance
  have hPmeasure : Tendsto (fun m ↦ P (A m)) atTop
      (nhds (P (Set.Icc a b ×ˢ Set.Icc c d))) := by
    have hh := tendsto_measure_iInter_atTop (μ := P)
      (fun m ↦ (hAmeas m).nullMeasurableSet) hAanti ⟨0, measure_ne_top P _⟩
    rw [hAinter] at hh
    exact hh
  have hQmeasure : Tendsto (fun m ↦ Q (G m)) atTop
      (nhds (Q
        (Set.Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
          Set.Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (d + 4 * (1 / (n : Real) ^ (2 : Nat)))))) := by
    have hh := tendsto_measure_iInter_atTop (μ := Q)
      (fun m ↦ (hGmeas m).nullMeasurableSet) hGanti ⟨0, measure_ne_top Q _⟩
    rw [hGinter] at hh
    exact hh
  have hPreal : Tendsto (fun m ↦ P.real (A m)) atTop
      (nhds (P.real (Set.Icc a b ×ˢ Set.Icc c d))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hPmeasure
  have hQreal : Tendsto (fun m ↦ Q.real (G m)) atTop
      (nhds (Q.real
        (Set.Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
          Set.Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (d + 4 * (1 / (n : Real) ^ (2 : Nat)))))) :=
    (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp hQmeasure
  change beta * P.real (Set.Icc a b ×ˢ Set.Icc c d) ≤
    Q.real
      (Set.Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
        Set.Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (d + 4 * (1 / (n : Real) ^ (2 : Nat)))) + err
  exact le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.mul hPreal)
    (hQreal.add tendsto_const_nhds)
    hlocal


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyPrefixLikelihood.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open Erdos.Problem520
open scoped BigOperators

namespace Erdos.Problem1144


noncomputable def candidateRankinSubsetCorrelation
    (y : ℕ) (P : Finset (HarperPrimeIndex y)) (a t s : ℝ) : ℝ :=
  ∏ p ∈ P, harperRankinTwoHeightPrimeCorrelation p.1 a t s

theorem candidate_rankinSubsetCorrelation_pos
    (y : ℕ) (P : Finset (HarperPrimeIndex y)) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    0 < candidateRankinSubsetCorrelation y P a t s := by
  exact Finset.prod_pos fun p hp => harperRankinTwoHeightPrimeCorrelation_pos
    (Nat.prime_of_mem_primesBelow p.property) ha t s

private theorem candidate_integral_normalizedRankinCoordinate
    (p : ℕ) (a t s : ℝ) :
    (∫ b, harperRankinCoordinateFactor p a s b / harperRankinEulerNormalizer p a
      ∂harperRankinTiltedCoin p a t) = harperRankinTwoHeightPrimeCorrelation p a t s := by
  rw [integral_harperRankinTiltedCoin]
  unfold harperRankinTwoHeightPrimeCorrelation
  rw [harperRankinTwoHeightPrimeNormalizer_eq]
  unfold harperRankinTiltedCoinWeight
  ring


theorem candidate_integral_rankinSubsetNormalizedDensity
    (y : ℕ) (P : Finset (HarperPrimeIndex y)) (a t s : ℝ) :
    (∫ eta, candidateRankinSubsetNormalizedDensity y P a s eta
      ∂harperRankinTiltedCubeLaw y a t) = candidateRankinSubsetCorrelation y P a t s := by
  classical
  let g : HarperPrimeIndex y → Bool → ℝ := fun p b =>
    if p ∈ P then harperRankinCoordinateFactor p.1 a s b / harperRankinEulerNormalizer p.1 a else 1
  have hfactor := integral_prod_harperRankinTiltedCubeLaw y a t g
  have hleft : (fun eta => ∏ p : HarperPrimeIndex y, g p (eta p)) =
      candidateRankinSubsetNormalizedDensity y P a s := by
    funext eta
    simp only [g, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have hright : (∏ p : HarperPrimeIndex y, ∫ b, g p b ∂harperRankinTiltedCoin p.1 a t) =
      candidateRankinSubsetCorrelation y P a t s := by
    change _ = ∏ p ∈ P, harperRankinTwoHeightPrimeCorrelation p.1 a t s
    rw [← Fintype.prod_ite_mem P]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hpP : p ∈ P
    · simp only [g, if_pos hpP]
      exact candidate_integral_normalizedRankinCoordinate p.1 a t s
    · simp only [g, if_neg hpP, integral_const, probReal_univ, one_smul]
  rw [hleft, hright] at hfactor
  exact hfactor

private theorem candidate_rankinCorrelation_mul_singleton
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) (eta : HarperPrimeCube y) :
    harperRankinTwoHeightCorrelation y a t s *
      (harperRankinTwoHeightCubeLaw y a ha t s).real {eta} =
      candidateRankinSubsetNormalizedDensity y Finset.univ a s eta *
        (harperRankinTiltedCubeLaw y a t).real {eta} := by
  rw [harperRankinTwoHeightCubeLaw_real_singleton,
    harperRankinTiltedCubeLaw_real_singleton]
  unfold harperRankinTwoHeightCorrelation candidateRankinSubsetNormalizedDensity
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  unfold harperRankinTwoHeightPrimeCorrelation harperRankinTwoHeightCoinWeight
    harperRankinTiltedCoinWeight
  field_simp [(harperRankinTwoHeightPrimeNormalizer_pos
    (Nat.prime_of_mem_primesBelow p.property) ha t s).ne',
    (harperRankinEulerNormalizer_pos p.1 a).ne']


theorem candidate_rankinTwoHeightCorrelation_mul_probability_eq_oneHeight_restrict
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) (A : Set (HarperPrimeCube y)) :
    harperRankinTwoHeightCorrelation y a t s *
      (harperRankinTwoHeightCubeLaw y a ha t s).real A =
      ∫ eta in A, candidateRankinSubsetNormalizedDensity y Finset.univ a s eta
        ∂harperRankinTiltedCubeLaw y a t := by
  classical
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← integral_indicator_one (μ := harperRankinTwoHeightCubeLaw y a ha t s) hA,
    ← integral_indicator hA, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro eta heta
  by_cases hmem : eta ∈ A
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [candidate_rankinCorrelation_mul_singleton]
    ring
  · simp [hmem]



theorem candidate_rankinTwoHeightCorrelation_mul_probability_le_of_prefixCap
    (y : ℕ) (P : Finset (HarperPrimeIndex y)) {a : ℝ} (ha : 0 ≤ a)
    (t s M : ℝ) (A : Set (HarperPrimeCube y)) (hM : 0 ≤ M)
    (hcap : ∀ eta ∈ A, candidateRankinSubsetNormalizedDensity y P a s eta ≤ M) :
    harperRankinTwoHeightCorrelation y a t s *
      (harperRankinTwoHeightCubeLaw y a ha t s).real A ≤
      M * candidateRankinSubsetCorrelation y Pᶜ a t s := by
  classical
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [candidate_rankinTwoHeightCorrelation_mul_probability_eq_oneHeight_restrict,
    ← integral_indicator hA]
  have hsplit (eta : HarperPrimeCube y) :
      candidateRankinSubsetNormalizedDensity y Finset.univ a s eta =
      candidateRankinSubsetNormalizedDensity y P a s eta *
        candidateRankinSubsetNormalizedDensity y Pᶜ a s eta := by
    exact (Finset.prod_mul_prod_compl P _).symm
  calc
    _ ≤ ∫ eta, M * candidateRankinSubsetNormalizedDensity y Pᶜ a s eta
      ∂harperRankinTiltedCubeLaw y a t := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro eta
      have hnonneg := (candidate_rankinSubsetNormalizedDensity_pos y Pᶜ ha s eta).le
      by_cases hmem : eta ∈ A
      · rw [Set.indicator_of_mem hmem, hsplit]
        exact mul_le_mul_of_nonneg_right (hcap eta hmem) hnonneg
      · rw [Set.indicator_of_notMem hmem]
        exact mul_nonneg hM hnonneg
    _ = _ := by rw [integral_const_mul, candidate_integral_rankinSubsetNormalizedDensity]


theorem candidate_exists_rankinLogBallot_correlation_probability_le_prefix_compl :
    ∃ B > 0, ∃ J : ℕ, ∀ start n y : ℕ, J + 1 ≤ start →
      harperBlockEndpoint (start + n) ≤ y → ∀ a : ℝ, ∀ ha : 0 ≤ a,
        ∀ s ∈ harperLowerVerticalBand, ∀ t : ℝ, ∀ k : Fin n,
          harperRankinTwoHeightCorrelation y a t s *
            (harperRankinTwoHeightCubeLaw y a ha t s).real
              (harperRankinLogBallotCubeEvent y start n a s) ≤
            (B * (2 : ℝ) ^ (k.val + 1) / (((k.val + 1 : ℕ) : ℝ) ^ 4)) *
              candidateRankinSubsetCorrelation y
                (harperScheduledPrimeRangeFrom y start (k.val + 1))ᶜ a t s := by
  obtain ⟨B, hB, J, hcap⟩ := candidate_exists_rankinLogBallot_prefixDensity_le_powTwo_div_fourth
  refine ⟨B, hB, J, ?_⟩
  intro start n y hstart hy a ha s hs t k
  apply candidate_rankinTwoHeightCorrelation_mul_probability_le_of_prefixCap
    y _ ha t s _ _ (by positivity)
  intro eta heta
  exact hcap start n y hstart hy a ha s hs eta heta k

end Erdos.Problem1144

end
