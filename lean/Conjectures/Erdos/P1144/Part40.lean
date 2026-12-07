import Conjectures.Erdos.P1144.Part39
import Conjectures.Erdos.P1144.Part37
import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part28

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTwoHeightDriftControl.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section












theorem abs_harperTwoHeightCenteredPrimeDrift_sub_two_cosine_le
    {p : Nat} (hp : p.Prime) (hp16 : 16 ≤ p) (t s : Real) :
    |harperTwoHeightCenteredPrimeDrift p t s t -
        2 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹| ≤
      64 * (p : Real)⁻¹ ^ (2 : Nat) := by
  let x : Real := (p : Real)⁻¹
  let A : Real := 1 + x
  let qt : Real := harperTwoHeightPrimeCoefficient p t
  let qs : Real := harperTwoHeightPrimeCoefficient p s
  let M : Real := harperTwoHeightPrimeNormalizer p t s
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  have hxPos : 0 < x := by dsimp only [x]; positivity
  have hxSmall : x ≤ 1 / 16 := by
    dsimp only [x]
    rw [show (1 / 16 : Real) = (16 : Real)⁻¹ by norm_num]
    rw [inv_le_inv₀ hpR (by norm_num : (0 : Real) < 16)]
    exact_mod_cast hp16
  have hAone : (1 : Real) ≤ A := by dsimp only [A]; linarith
  have hAleTwo : A ≤ 2 := by dsimp only [A]; linarith
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAone
  have hprodFormula : qt * qs =
      Real.cos (t * Real.log (p : Real)) *
        Real.cos (s * Real.log (p : Real)) * x := by
    simpa only [qt, qs, x] using
      harperTwoHeightPrimeCoefficient_mul hp.pos t s
  have hprodAbs : |qt * qs| ≤ x := by
    rw [hprodFormula, abs_mul, abs_mul, abs_of_pos hxPos]
    calc
      |Real.cos (t * Real.log (p : Real))| *
            |Real.cos (s * Real.log (p : Real))| * x ≤
          1 * 1 * x := by
            gcongr <;> exact Real.abs_cos_le_one _
      _ = x := by ring
  have hqtSq : qt ^ (2 : Nat) ≤ x := by
    have hformula := harperTwoHeightPrimeCoefficient_mul hp.pos t t
    have hcosSq : Real.cos (t * Real.log (p : Real)) ^ (2 : Nat) ≤ 1 := by
      nlinarith [Real.neg_one_le_cos (t * Real.log (p : Real)),
        Real.cos_le_one (t * Real.log (p : Real))]
    have heq : qt ^ (2 : Nat) =
        Real.cos (t * Real.log (p : Real)) ^ (2 : Nat) * x := by
      simpa only [qt, x, pow_two] using hformula
    rw [heq]
    simpa using mul_le_mul_of_nonneg_right hcosSq hxPos.le
  have hMformula : M = A ^ (2 : Nat) + 4 * qt * qs := by
    dsimp only [M]
    rw [harperTwoHeightPrimeNormalizer_eq,
      harperCoordinateFactor_false_eq_base_sub hp,
      harperCoordinateFactor_false_eq_base_sub hp,
      harperCoordinateFactor_true_eq_base_add hp,
      harperCoordinateFactor_true_eq_base_add hp]
    dsimp only [A, x, qt, qs, harperTwoHeightPrimeCoefficient]
    ring
  have hA_sq_one : (1 : Real) ≤ A ^ (2 : Nat) := by
    nlinarith [sq_nonneg (A - 1)]
  have hMlower : (3 / 4 : Real) ≤ M := by
    have hprodLower := neg_le_of_abs_le hprodAbs
    rw [hMformula]
    nlinarith
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hMlower
  have hDlower : (3 / 4 : Real) ≤ A * M := by
    calc
      (3 / 4 : Real) = 1 * (3 / 4 : Real) := by ring
      _ ≤ A * (3 / 4 : Real) :=
        mul_le_mul_of_nonneg_right hAone (by norm_num)
      _ ≤ A * M := mul_le_mul_of_nonneg_left hMlower hApos.le
  have hA_sq_four : A ^ (2 : Nat) ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAleTwo)
      (show 0 ≤ 2 + A by linarith)]
  let N : Real := A ^ (2 : Nat) - (2 * qt) ^ (2 : Nat)
  let D : Real := A * M
  have hND : N - D =
      A ^ (2 : Nat) * (1 - A) - 4 * qt ^ (2 : Nat) -
        4 * A * (qt * qs) := by
    dsimp only [N, D]
    rw [hMformula]
    ring
  have hOneSubA : |1 - A| = x := by
    have : 1 - A = -x := by dsimp only [A]; ring
    rw [this, abs_neg, abs_of_pos hxPos]
  have htermOne : |A ^ (2 : Nat) * (1 - A)| ≤ 4 * x := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg A), hOneSubA]
    exact mul_le_mul_of_nonneg_right hA_sq_four hxPos.le
  have htermTwo : |4 * qt ^ (2 : Nat)| ≤ 4 * x := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 4),
      abs_of_nonneg (sq_nonneg qt)]
    gcongr
  have htermThree : |4 * A * (qt * qs)| ≤ 8 * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 4),
      abs_of_pos hApos]
    calc
      4 * A * |qt * qs| ≤ 4 * 2 * x := by gcongr
      _ = 8 * x := by ring
  have hNDabs : |N - D| ≤ 16 * x := by
    rw [hND]
    calc
      |A ^ (2 : Nat) * (1 - A) - 4 * qt ^ (2 : Nat) -
          4 * A * (qt * qs)| ≤
        |A ^ (2 : Nat) * (1 - A)| + |4 * qt ^ (2 : Nat)| +
          |4 * A * (qt * qs)| := by
            exact (abs_sub _ _).trans
              (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 4 * x + 4 * x + 8 * x := by gcongr
      _ = 16 * x := by ring
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hdrift := harperTwoHeightCenteredPrimeDrift_eq_product hp t s
  have hlead :
      2 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ =
        2 * qt * qs := by
    calc
      2 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ =
        2 * (Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * x) := by
            dsimp only [x]
            ring
      _ = 2 * (qt * qs) := by rw [← hprodFormula]
      _ = 2 * qt * qs := by ring
  rw [hlead]
  change |harperTwoHeightCenteredPrimeDrift p t s t -
      2 * qt * qs| ≤ 64 * x ^ (2 : Nat)
  rw [hdrift]
  change |2 * qt * qs * N / D - 2 * qt * qs| ≤
    64 * x ^ (2 : Nat)
  have hidentity :
      2 * qt * qs * N / D - 2 * qt * qs =
        (2 * (qt * qs) * (N - D)) / D := by
    field_simp [hDpos.ne']
  rw [hidentity, abs_div, abs_mul, abs_mul, abs_of_pos hDpos,
    abs_of_pos (by norm_num : (0 : Real) < 2)]
  have hnum : 2 * |qt * qs| * |N - D| ≤ 32 * x ^ (2 : Nat) := by
    calc
      2 * |qt * qs| * |N - D| ≤ 2 * x * (16 * x) := by gcongr
      _ = 32 * x ^ (2 : Nat) := by ring
  rw [div_le_iff₀ hDpos]
  calc
    2 * |qt * qs| * |N - D| ≤ 32 * x ^ (2 : Nat) := hnum
    _ ≤ (64 * x ^ (2 : Nat)) * D := by
      have hxSq : 0 ≤ x ^ (2 : Nat) := sq_nonneg x
      have : (1 / 2 : Real) ≤ D := (by norm_num : (1 / 2 : Real) ≤ 3 / 4).trans
        (by simpa only [D] using hDlower)
      nlinarith


theorem abs_harperTwoHeightCenteredBlockDrift_sub_two_cosineSum_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (h16 : ∀ p ∈ S, 16 ≤ p.1) (t s : Real) :
    |harperTwoHeightCenteredBlockDrift y S t s t -
        2 * ∑ p ∈ S,
          Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹| ≤
      64 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
  unfold harperTwoHeightCenteredBlockDrift
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperTwoHeightCenteredPrimeDrift p.1 t s t -
          2 * (Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹))| ≤
      ∑ p ∈ S,
        |harperTwoHeightCenteredPrimeDrift p.1 t s t -
          2 * (Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) *
              (p.1 : Real)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 64 * (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      apply Finset.sum_le_sum
      intro p hpS
      convert
        abs_harperTwoHeightCenteredPrimeDrift_sub_two_cosine_le
          (Nat.prime_of_mem_primesBelow p.property) (h16 p hpS) t s using 1 <;>
        ring
    _ = 64 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      rw [Finset.mul_sum]



theorem abs_harperTwoHeightScheduledCenteredBlockDrift_sub_two_covariance_le
    (y j : Nat) (t s : Real) :
    |harperTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y j) t s t -
        2 * harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
      576 * Problem520.harperScheduledSquareMass y j := by
  let S := Problem520.harperScheduledPrimeBlock y j
  let C := ∑ p ∈ S,
    Real.cos (t * Real.log (p.1 : Real)) *
      Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹
  let V := harperTwoHeightBlockCoordinateCovariance y S t s t s
  let E := Problem520.harperScheduledSquareMass y j
  have hdrift :
      |harperTwoHeightCenteredBlockDrift y S t s t - 2 * C| ≤ 64 * E := by
    simpa only [S, C, E, Problem520.harperScheduledSquareMass] using
      abs_harperTwoHeightCenteredBlockDrift_sub_two_cosineSum_le y S
        (fun p hpS ↦
          Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpS)
        t s
  have hcov : |V - C| ≤ 256 * E := by
    simpa only [S, C, V, E, Problem520.harperScheduledSquareMass] using
      abs_harperTwoHeightBlockCoordinateCovariance_sub_cosineSum_le y S
        (fun p hpS ↦
          Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpS)
        t s t s
  have hidentity :
      harperTwoHeightCenteredBlockDrift y S t s t - 2 * V =
        (harperTwoHeightCenteredBlockDrift y S t s t - 2 * C) -
          2 * (V - C) := by ring
  rw [hidentity]
  calc
    |(harperTwoHeightCenteredBlockDrift y S t s t - 2 * C) -
        2 * (V - C)| ≤
      |harperTwoHeightCenteredBlockDrift y S t s t - 2 * C| +
        |2 * (V - C)| := abs_sub _ _
    _ ≤ 64 * E + 2 * (256 * E) := by
      gcongr
      rw [abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)]
      gcongr
    _ = 576 * E := by ring


theorem harperTwoHeightTiltBias_comm (p : Nat) (t s : Real) :
    harperTwoHeightTiltBias p t s = harperTwoHeightTiltBias p s t := by
  unfold harperTwoHeightTiltBias harperTwoHeightCoinWeight
    harperTwoHeightPrimeNormalizer
  have hnormalizer :
      (∫ b,
          Problem520.harperCoordinateFactor p t b *
            Problem520.harperCoordinateFactor p s b ∂Problem520.coin) =
        ∫ b,
          Problem520.harperCoordinateFactor p s b *
            Problem520.harperCoordinateFactor p t b ∂Problem520.coin := by
    apply integral_congr_ae
    exact ae_of_all _ fun b ↦ by ring
  rw [hnormalizer]
  ring

theorem harperTwoHeightRelativeBlockDrift_first
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    harperTwoHeightRelativeBlockDrift y S t s t t =
      harperTwoHeightCenteredBlockDrift y S t s t := by
  rfl

theorem harperTwoHeightRelativeBlockDrift_second
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    harperTwoHeightRelativeBlockDrift y S t s s s =
      harperTwoHeightCenteredBlockDrift y S s t s := by
  unfold harperTwoHeightRelativeBlockDrift
    harperTwoHeightCenteredBlockDrift harperTwoHeightCenteredPrimeDrift
  apply Finset.sum_congr rfl
  intro p hpS
  rw [harperTwoHeightTiltBias_comm p.1 t s]




theorem exists_eventually_harperTwoHeightScheduledRelativeDrifts_small
    {ε : Real} (hε : 0 < ε) :
    ∃ J : Nat, ∀ r j y : Nat, J + (r + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              |harperTwoHeightRelativeBlockDrift y
                  (Problem520.harperScheduledPrimeBlock y j) t s t t| < ε ∧
                |harperTwoHeightRelativeBlockDrift y
                  (Problem520.harperScheduledPrimeBlock y j) t s s s| < ε := by
  obtain ⟨Jcov, hcov⟩ :=
    exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
      (show 0 < ε / 4 by linarith)
  obtain ⟨c, hc, C, hC, Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  have hsquareTendsto : Tendsto Problem520.harperScheduledSquareEnvelope
      atTop (nhds 0) :=
    Problem520.summable_harperScheduledSquareEnvelope.tendsto_atTop_zero
  have hsquareEventually : ∀ᶠ j : Nat in atTop,
      Problem520.harperScheduledSquareEnvelope j < ε / 2304 :=
    (tendsto_order.mp hsquareTendsto).2 _ (by linarith)
  obtain ⟨Jsquare, hsquare⟩ := Filter.eventually_atTop.1 hsquareEventually
  let J := max Jcov (max Jerr Jsquare)
  refine ⟨J, ?_⟩
  intro r j y hj hy t ht s hs hsep
  have hjCov : Jcov + (r + 1) ≤ j := by
    have : Jcov ≤ J := le_max_left _ _
    omega
  have hjErr : Jerr ≤ j := by
    have : Jerr ≤ J :=
      (le_max_left Jerr Jsquare).trans (le_max_right Jcov _)
    omega
  have hjSquare : Jsquare ≤ j := by
    have : Jsquare ≤ J :=
      (le_max_right Jerr Jsquare).trans (le_max_right Jcov _)
    omega
  have hsquareMass : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j :=
    (herr j hjErr y hy).2.2
  have hsquareSmall := hsquare j hjSquare
  have herror : 576 * Problem520.harperScheduledSquareMass y j < ε / 4 := by
    nlinarith
  have hcovFirst := hcov r j y hjCov hy t ht s hs hsep
  have hsepSwap : (1 / 2 : Real) ^ (r + 1) < |s - t| := by
    simpa only [abs_sub_comm] using hsep
  have hcovSecond := hcov r j y hjCov hy s hs t ht hsepSwap
  have hcompareFirst :=
    abs_harperTwoHeightScheduledCenteredBlockDrift_sub_two_covariance_le
      y j t s
  have hcompareSecond :=
    abs_harperTwoHeightScheduledCenteredBlockDrift_sub_two_covariance_le
      y j s t
  have hfirst :
      |harperTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y j) t s t| < ε := by
    let D := harperTwoHeightCenteredBlockDrift y
      (Problem520.harperScheduledPrimeBlock y j) t s t
    let V := harperTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) t s t s
    have htri : |D| ≤ |D - 2 * V| + 2 * |V| := by
      calc
        |D| = |(D - 2 * V) + 2 * V| := by ring_nf
        _ ≤ |D - 2 * V| + |2 * V| := abs_add_le _ _
        _ = |D - 2 * V| + 2 * |V| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)]
    dsimp only [D, V] at htri
    nlinarith
  have hsecond :
      |harperTwoHeightCenteredBlockDrift y
          (Problem520.harperScheduledPrimeBlock y j) s t s| < ε := by
    let D := harperTwoHeightCenteredBlockDrift y
      (Problem520.harperScheduledPrimeBlock y j) s t s
    let V := harperTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) s t s t
    have htri : |D| ≤ |D - 2 * V| + 2 * |V| := by
      calc
        |D| = |(D - 2 * V) + 2 * V| := by ring_nf
        _ ≤ |D - 2 * V| + |2 * V| := abs_add_le _ _
        _ = |D - 2 * V| + 2 * |V| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)]
    dsimp only [D, V] at htri
    nlinarith
  rw [harperTwoHeightRelativeBlockDrift_first,
    harperTwoHeightRelativeBlockDrift_second]
  exact ⟨hfirst, hsecond⟩



theorem exists_harperTwoHeightCorridorCutoffBlockHypotheses_with_drift
    {n : Nat} (hn : 4 ≤ n) :
    ∃ J : Nat, ∀ r j y : Nat, J + (r + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              4 * (n : Real) ^ (6 : Nat) ≤
                  Real.sqrt (Problem520.harperBlockEndpoint j : Real) ∧
                1048576 * (n : Real) ^ (48 : Nat) ≤
                  Real.sqrt (Problem520.harperBlockEndpoint j : Real) ∧
                |harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
                  1 / (n : Real) ^ (40 : Nat) ∧
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y j) t s t t| ≤
                  1 / (n : Real) ^ (2 : Nat) ∧
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y j) t s s s| ≤
                  1 / (n : Real) ^ (2 : Nat) := by
  obtain ⟨Jcut, hcut⟩ :=
    exists_harperTwoHeightCorridorCutoffBlockHypotheses hn
  have hnPos : (0 : Real) < n := by exact_mod_cast (show 0 < n by omega)
  have heps : 0 < 1 / (n : Real) ^ (2 : Nat) := by positivity
  obtain ⟨Jdrift, hdrift⟩ :=
    exists_eventually_harperTwoHeightScheduledRelativeDrifts_small heps
  refine ⟨max Jcut Jdrift, ?_⟩
  intro r j y hj hy t ht s hs hsep
  have hjCut : Jcut + (r + 1) ≤ j := by
    have : Jcut ≤ max Jcut Jdrift := le_max_left _ _
    omega
  have hjDrift : Jdrift + (r + 1) ≤ j := by
    have : Jdrift ≤ max Jcut Jdrift := le_max_right _ _
    omega
  have hc := hcut r j y hjCut hy t ht s hs hsep
  have hd := hdrift r j y hjDrift hy t ht s hs hsep
  exact ⟨hc.1, hc.2.1, hc.2.2, hd.1.le, hd.2.le⟩


theorem abs_sum_le_inv_of_abs_le_inv_sq
    {m n : Nat} (hn : 1 ≤ n) (hm : m ≤ n) (d : Fin m → Real)
    (hd : ∀ i, |d i| ≤ 1 / (n : Real) ^ (2 : Nat)) :
    |∑ i, d i| ≤ 1 / (n : Real) := by
  have hnPos : (0 : Real) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    |∑ i, d i| ≤ ∑ i, |d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, 1 / (n : Real) ^ (2 : Nat) := by
      exact Finset.sum_le_sum fun i _hi ↦ hd i
    _ = (m : Real) * (1 / (n : Real) ^ (2 : Nat)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (n : Real) * (1 / (n : Real) ^ (2 : Nat)) := by
      gcongr
    _ = 1 / (n : Real) := by field_simp


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMixedSurvivors.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144

noncomputable section

private theorem integrable_mixed_density {ι : Type*} [Fintype ι]
    (y : ℕ) (t : ι → ℝ) :
    Integrable (fun ω => ∏ i, Problem520.harperEulerDensity y ω (t i)) Problem520.μ := by
  have hm := Finset.measurable_prod univ (fun i _ =>
    (Problem520.stronglyMeasurable_harperEulerDensity y (t i)).measurable)
  apply Integrable.of_bound hm.aestronglyMeasurable
    (Problem520.harperEulerDensityUniformBound y ^ Fintype.card ι)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ =>
    Problem520.harperEulerDensity_nonneg y ω (t i))]
  simpa using Finset.prod_le_prod₀ (s := univ)
    (g := fun _ : ι => Problem520.harperEulerDensityUniformBound y)
    (fun i _ => Problem520.harperEulerDensity_nonneg y ω (t i))
    (fun i _ => Problem520.harperEulerDensity_le_uniformBound y ω (t i))

private theorem prod_option_split {ι : Type*} [Fintype ι]
    (s : Finset ι) (f : Option ι → ℝ) :
    (∏ i : Option ι, f i) =
      (∏ i ∈ sᶜ, f (some i)) *
        ∏ i : Option s, f (i.map Subtype.val) := by
  classical
  rw [Fintype.prod_option, Fintype.prod_option]
  simp only [Option.map_none, Option.map_some]
  rw [Finset.prod_coe_sort s (fun i => f (some i))]
  rw [← Finset.prod_mul_prod_compl s (fun i => f (some i))]
  ring




theorem candidate_integral_rooted_prefixBarrier_drop_fullPrefixes
    {ι : Type*} [Fintype ι] (y : ℕ) (c : ι → ℕ) (hc : ∀ i, c i ≤ y)
    (t : Option ι → ℝ) (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) :
    let s := Finset.univ.filter (fun i => c i < y)
    (∫ ω, {ω | ∀ i : ι, Problem520.harperEulerDensity (c i) ω (t (some i)) ≤ A i}.indicator
      (fun ω => ∏ i : Option ι, Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      (∏ i ∈ sᶜ, A i) *
      ∫ ω, {ω | ∀ i : s, Problem520.harperEulerDensity (c i) ω (t (some i)) ≤ A i}.indicator
        (fun ω => ∏ i : Option s,
          Problem520.harperEulerDensity y ω (t (i.map Subtype.val))) ω ∂Problem520.μ := by
  classical
  dsimp only
  let s := Finset.univ.filter (fun i => c i < y)
  let E := {ω | ∀ i : s, Problem520.harperEulerDensity (c i) ω (t (some i)) ≤ A i}
  let F := fun ω : Problem520.Omega => ∏ i : Option s,
    Problem520.harperEulerDensity y ω (t (i.map Subtype.val))
  have hE : MeasurableSet E := by
    rw [show E = ⋂ i : s, {ω | Problem520.harperEulerDensity (c i) ω (t (some i)) ≤ A i} by
      ext ω; simp [E]]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (Problem520.stronglyMeasurable_harperEulerDensity (c i) (t (some i))).measurable
      measurable_const
  have hcap0 : 0 ≤ ∏ i ∈ sᶜ, A i := Finset.prod_nonneg fun i _ => hA i
  have hF0 (ω) : 0 ≤ F ω := Finset.prod_nonneg fun i _ =>
    Problem520.harperEulerDensity_nonneg y ω _
  have hInt : Integrable (E.indicator F) Problem520.μ :=
    (integrable_mixed_density y (fun i : Option s => t (i.map Subtype.val))).indicator hE
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg
      (fun ω _ => Finset.prod_nonneg fun i _ => Problem520.harperEulerDensity_nonneg y ω (t i)) ω)
    (hInt.const_mul (∏ i ∈ sᶜ, A i)) ?_
  filter_upwards [] with ω
  by_cases hg : ω ∈ {ω | ∀ i : ι,
    Problem520.harperEulerDensity (c i) ω (t (some i)) ≤ A i}
  · have hgs : ω ∈ E := fun i => hg i
    rw [Set.indicator_of_mem hg, Set.indicator_of_mem hgs,
      prod_option_split s (fun i => Problem520.harperEulerDensity y ω (t i))]
    apply mul_le_mul_of_nonneg_right _ (hF0 ω)
    apply Finset.prod_le_prod₀
    · intro i _
      exact Problem520.harperEulerDensity_nonneg y ω _
    · intro i hi
      have hci : c i = y := by
        have hnot : ¬c i < y := by simpa [s] using Finset.mem_compl.mp hi
        have := hc i
        omega
      simpa only [hci] using hg i
  · rw [Set.indicator_of_notMem hg]
    exact mul_nonneg hcap0 (Set.indicator_nonneg (fun ω _ => hF0 ω) ω)



theorem candidate_blockEndpoint_survivors_eq {ι : Type*} [Fintype ι]
    (stop : ℕ) (j : ι → ℕ) :
    Finset.univ.filter (fun i => Problem520.harperBlockEndpoint (j i) <
      Problem520.harperBlockEndpoint stop) = Finset.univ.filter (fun i => j i < stop) := by
  classical
  ext i
  simp [Problem520.strictMono_harperBlockEndpoint.lt_iff_lt]

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinGaussianFixedStart.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section














theorem exists_gap_harperRankinLogBallotFixedStart_product_lower
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ gap J : ℕ, ∀ start : ℕ, J ≤ start → ∀ n : ℕ, 0 < n →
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
  obtain ⟨gapTransfer, Jtransfer, htransfer⟩ :=
    exists_gap_three_fourths_mul_gaussian_contractedBarrier_le_harperRankinScheduledCentralBandBarrier
      V hV
  obtain ⟨gapVar, Jvar, hvar⟩ :=
    exists_gap_harperRankinScheduledCentralBandVarianceWindow V hV
  let gap := max gapTransfer gapVar
  let J : ℕ := max 30 (max (Jtransfer + 1) (Jvar + 1))
  refine ⟨gap, J, ?_⟩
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


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperFiniteCoordinateReplacement.lean.
section

open Finset MeasureTheory ProbabilityTheory Set

namespace Erdos
namespace Problem1144

noncomputable section













theorem harperPathPartialSum_update
    {n : Nat} (v : Fin n → Real) (i k : Fin n) (x : Real) :
    Problem520.harperPathPartialSum (Function.update v i x) k =
      if i ≤ k then
        Problem520.harperPathPartialSum v k - v i + x
      else Problem520.harperPathPartialSum v k := by
  unfold Problem520.harperPathPartialSum
  split_ifs with hik
  · rw [Finset.sum_update_of_mem (Finset.mem_Iic.mpr hik)]
    have hsum := (Finset.Iic k).sum_erase_add v
      (Finset.mem_Iic.mpr hik)
    rw [Finset.sdiff_singleton_eq_erase]
    linarith
  · rw [Finset.sum_update_of_notMem]
    simpa only [Finset.mem_Iic] using hik



def harperBarrierCoordinateSection
    {n : Nat} (lower upper v : Fin n → Real) (i : Fin n) : Set Real :=
  {x | Function.update v i x ∈
    Problem520.harperPartialSumBarrierSet lower upper}




theorem harperBarrierCoordinateSection_eq_empty_or_Icc
    {n : Nat} (lower upper v : Fin n → Real) (i : Fin n) :
    harperBarrierCoordinateSection lower upper v i = ∅ ∨
      ∃ a b : Real,
        a ≤ b ∧ b - a ≤ upper i - lower i ∧
          harperBarrierCoordinateSection lower upper v i = Icc a b := by
  classical
  let K : Finset (Fin n) := Finset.Ici i
  have hK : K.Nonempty := by
    refine ⟨i, ?_⟩
    simp [K]
  let L : Finset Real := K.image fun k ↦
    lower k - (Problem520.harperPathPartialSum v k - v i)
  let U : Finset Real := K.image fun k ↦
    upper k - (Problem520.harperPathPartialSum v k - v i)
  have hL : L.Nonempty := hK.image _
  have hU : U.Nonempty := hK.image _
  let a : Real := L.max' hL
  let b : Real := U.min' hU
  by_cases hsection :
      (harperBarrierCoordinateSection lower upper v i).Nonempty
  · right
    rcases hsection with ⟨x0, hx0⟩
    have hmem (x : Real) :
        x ∈ harperBarrierCoordinateSection lower upper v i ↔
          a ≤ x ∧ x ≤ b := by
      constructor
      · intro hx
        have hall :=
          Problem520.mem_harperPartialSumBarrierSet.mp hx
        constructor
        · dsimp only [a]
          apply Finset.max'_le
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
          have hik : i ≤ k := by
            simpa only [K, Finset.mem_Ici] using hk
          have hlow := (hall k).1
          rw [harperPathPartialSum_update v i k x, if_pos hik] at hlow
          linarith
        · dsimp only [b]
          apply Finset.le_min'
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
          have hik : i ≤ k := by
            simpa only [K, Finset.mem_Ici] using hk
          have hupp := (hall k).2
          rw [harperPathPartialSum_update v i k x, if_pos hik] at hupp
          linarith
      · rintro ⟨hax, hxb⟩
        apply Problem520.mem_harperPartialSumBarrierSet.mpr
        intro k
        by_cases hik : i ≤ k
        · have hqL :
              lower k - (Problem520.harperPathPartialSum v k - v i) ∈ L := by
            apply Finset.mem_image.mpr
            exact ⟨k, by simpa only [K, Finset.mem_Ici], rfl⟩
          have hqU :
              upper k - (Problem520.harperPathPartialSum v k - v i) ∈ U := by
            apply Finset.mem_image.mpr
            exact ⟨k, by simpa only [K, Finset.mem_Ici], rfl⟩
          have hlowMax :
              lower k - (Problem520.harperPathPartialSum v k - v i) ≤ a := by
            exact Finset.le_max' L _ hqL
          have huppMin :
              b ≤ upper k - (Problem520.harperPathPartialSum v k - v i) := by
            exact Finset.min'_le U _ hqU
          rw [harperPathPartialSum_update v i k x, if_pos hik]
          constructor <;> linarith
        · have hall0 :=
            Problem520.mem_harperPartialSumBarrierSet.mp hx0 k
          rw [harperPathPartialSum_update v i k x, if_neg hik]
          rw [harperPathPartialSum_update v i k x0, if_neg hik] at hall0
          exact hall0
    have hx0Bounds := (hmem x0).mp hx0
    have hai :
        lower i - (Problem520.harperPathPartialSum v i - v i) ≤ a := by
      exact Finset.le_max' L _ (by
        apply Finset.mem_image.mpr
        exact ⟨i, by simp [K], rfl⟩)
    have hbi :
        b ≤ upper i - (Problem520.harperPathPartialSum v i - v i) := by
      exact Finset.min'_le U _ (by
        apply Finset.mem_image.mpr
        exact ⟨i, by simp [K], rfl⟩)
    refine ⟨a, b, hx0Bounds.1.trans hx0Bounds.2,
      ?_, ?_⟩
    · linarith
    · ext x
      simpa only [Set.mem_Icc] using hmem x
  · left
    exact not_nonempty_iff_eq_empty.mp hsection


def harperPairFirstPath {n : Nat} (v : Fin n → Real × Real) :
    Fin n → Real := fun k ↦ (v k).1


def harperPairSecondPath {n : Nat} (v : Fin n → Real × Real) :
    Fin n → Real := fun k ↦ (v k).2



def harperPairedPartialSumBarrierSet
    {n : Nat} (lower upper : Fin n → Real) :
    Set (Fin n → Real × Real) :=
  harperPairFirstPath ⁻¹'
      Problem520.harperPartialSumBarrierSet lower upper ∩
    harperPairSecondPath ⁻¹'
      Problem520.harperPartialSumBarrierSet lower upper

theorem measurable_harperPairFirstPath {n : Nat} :
    Measurable (harperPairFirstPath (n := n)) := by
  unfold harperPairFirstPath
  fun_prop

theorem measurable_harperPairSecondPath {n : Nat} :
    Measurable (harperPairSecondPath (n := n)) := by
  unfold harperPairSecondPath
  fun_prop

theorem measurableSet_harperPairedPartialSumBarrierSet
    {n : Nat} (lower upper : Fin n → Real) :
    MeasurableSet (harperPairedPartialSumBarrierSet lower upper) := by
  exact
    ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).preimage
      measurable_harperPairFirstPath).inter
    ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).preimage
      measurable_harperPairSecondPath)



def harperPairedBarrierCoordinateSection
    {n : Nat} (lower upper : Fin n → Real)
    (v : Fin n → Real × Real) (i : Fin n) : Set (Real × Real) :=
  {z | Function.update v i z ∈
    harperPairedPartialSumBarrierSet lower upper}



def harperPiCoordinateEquiv {n : Nat} (i : Fin (n + 1)) :
    (Fin (n + 1) → Real × Real) ≃ᵐ
      (Fin n → Real × Real) × (Real × Real) :=
  (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ Real × Real) i).trans
    (MeasurableEquiv.prodComm :
      ((Real × Real) × (Fin n → Real × Real)) ≃ᵐ
        ((Fin n → Real × Real) × (Real × Real)))

theorem harperPiCoordinateEquiv_symm_apply
    {n : Nat} (i : Fin (n + 1))
    (w : Fin n → Real × Real) (z : Real × Real) :
    (harperPiCoordinateEquiv i).symm (w, z) =
      @Fin.insertNth n (fun _ ↦ Real × Real) i z w := by
  rfl



theorem update_insertNth
    {n : Nat} (i : Fin (n + 1))
    (w : Fin n → Real × Real) (z0 z : Real × Real) :
    Function.update (@Fin.insertNth n (fun _ ↦ Real × Real) i z0 w) i z =
      @Fin.insertNth n (fun _ ↦ Real × Real) i z w := by
  apply funext
  exact i.forall_iff_succAbove.mpr ⟨by simp, fun j ↦ by simp⟩



theorem pi_real_eq_coordinate_prod_real_preimage_symm
    {n : Nat} (M : Fin (n + 1) → Measure (Real × Real))
    [∀ j, IsProbabilityMeasure (M j)]
    (i : Fin (n + 1)) (E : Set (Fin (n + 1) → Real × Real))
    (hE : MeasurableSet E) :
    (Measure.pi M).real E =
      ((Measure.pi fun j : Fin n ↦ M (i.succAbove j)).prod (M i)).real
        ((harperPiCoordinateEquiv i).symm ⁻¹' E) := by
  let e := harperPiCoordinateEquiv i
  have hsplit : MeasurePreserving e (Measure.pi M)
      ((Measure.pi fun j : Fin n ↦ M (i.succAbove j)).prod (M i)) := by
    exact (measurePreserving_piFinSuccAbove M i).trans
      Measure.measurePreserving_swap
  rw [← hsplit.map_eq,
    map_measureReal_apply e.measurable (hE.preimage e.symm.measurable)]
  congr 1
  ext v
  simp only [Set.mem_preimage]
  rw [e.symm_apply_apply]

theorem harperPairFirstPath_update
    {n : Nat} (v : Fin n → Real × Real) (i : Fin n) (z : Real × Real) :
    harperPairFirstPath (Function.update v i z) =
      Function.update (harperPairFirstPath v) i z.1 := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [harperPairFirstPath]
  · simp [harperPairFirstPath, hki]

theorem harperPairSecondPath_update
    {n : Nat} (v : Fin n → Real × Real) (i : Fin n) (z : Real × Real) :
    harperPairSecondPath (Function.update v i z) =
      Function.update (harperPairSecondPath v) i z.2 := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [harperPairSecondPath]
  · simp [harperPairSecondPath, hki]



theorem harperPairedBarrierCoordinateSection_eq_prod
    {n : Nat} (lower upper : Fin n → Real)
    (v : Fin n → Real × Real) (i : Fin n) :
    harperPairedBarrierCoordinateSection lower upper v i =
      harperBarrierCoordinateSection lower upper
          (harperPairFirstPath v) i ×ˢ
        harperBarrierCoordinateSection lower upper
          (harperPairSecondPath v) i := by
  ext z
  simp only [harperPairedBarrierCoordinateSection,
    harperPairedPartialSumBarrierSet, Set.mem_setOf_eq, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_prod]
  rw [harperPairFirstPath_update, harperPairSecondPath_update]
  rfl




theorem harperPairedBarrierCoordinateSection_eq_empty_or_prod_Icc
    {n : Nat} (lower upper : Fin n → Real)
    (v : Fin n → Real × Real) (i : Fin n) :
    harperPairedBarrierCoordinateSection lower upper v i = ∅ ∨
      ∃ a b c d : Real,
        a ≤ b ∧ c ≤ d ∧
        b - a ≤ upper i - lower i ∧
        d - c ≤ upper i - lower i ∧
        harperPairedBarrierCoordinateSection lower upper v i =
          Icc a b ×ˢ Icc c d := by
  rw [harperPairedBarrierCoordinateSection_eq_prod]
  rcases harperBarrierCoordinateSection_eq_empty_or_Icc
    lower upper (harperPairFirstPath v) i with hfirst | hfirst
  · left
    rw [hfirst]
    exact Set.empty_prod
  rcases harperBarrierCoordinateSection_eq_empty_or_Icc
      lower upper (harperPairSecondPath v) i with hsecond | hsecond
  · left
    rw [hsecond]
    exact Set.prod_empty
  · right
    rcases hfirst with ⟨a, b, hab, habWidth, hfirst⟩
    rcases hsecond with ⟨c, d, hcd, hcdWidth, hsecond⟩
    exact ⟨a, b, c, d, hab, hcd, habWidth, hcdWidth, by rw [hfirst, hsecond]⟩




theorem mem_relaxed_harperBarrierCoordinateSection_of_close
    {n : Nat} (lower upper v : Fin n → Real) (i : Fin n)
    {x0 x e : Real} (he : 0 ≤ e)
    (hx0 : x0 ∈ harperBarrierCoordinateSection lower upper v i)
    (hlower : x0 - e ≤ x) (hupper : x ≤ x0 + e) :
    x ∈ harperBarrierCoordinateSection
      (fun k ↦ lower k - e) (fun k ↦ upper k + e) v i := by
  have hall0 := Problem520.mem_harperPartialSumBarrierSet.mp hx0
  apply Problem520.mem_harperPartialSumBarrierSet.mpr
  intro k
  by_cases hik : i ≤ k
  · have hk0 := hall0 k
    rw [harperPathPartialSum_update v i k x0, if_pos hik] at hk0
    rw [harperPathPartialSum_update v i k x, if_pos hik]
    constructor <;> linarith
  · have hk0 := hall0 k
    rw [harperPathPartialSum_update v i k x0, if_neg hik] at hk0
    rw [harperPathPartialSum_update v i k x, if_neg hik]
    constructor <;> linarith



theorem expanded_prod_Icc_subset_relaxed_harperPairedBarrierCoordinateSection
    {n : Nat} (lower upper : Fin n → Real)
    (v : Fin n → Real × Real) (i : Fin n)
    {a b c d e : Real} (hab : a ≤ b) (hcd : c ≤ d) (he : 0 ≤ e)
    (hsection : harperPairedBarrierCoordinateSection lower upper v i =
      Icc a b ×ˢ Icc c d) :
    Icc (a - e) (b + e) ×ˢ Icc (c - e) (d + e) ⊆
      harperPairedBarrierCoordinateSection
        (fun k ↦ lower k - e) (fun k ↦ upper k + e) v i := by
  intro z hz
  let x0 : Real := max a (min b z.1)
  let y0 : Real := max c (min d z.2)
  have hx0lower : a ≤ x0 := le_max_left _ _
  have hx0upper : x0 ≤ b := max_le hab (min_le_left _ _)
  have hy0lower : c ≤ y0 := le_max_left _ _
  have hy0upper : y0 ≤ d := max_le hcd (min_le_left _ _)
  have hxLower : x0 - e ≤ z.1 := by
    have ha : a ≤ z.1 + e := by linarith [hz.1.1]
    have hmin : min b z.1 ≤ z.1 + e :=
      (min_le_right _ _).trans (by linarith)
    have hx0 : x0 ≤ z.1 + e := max_le ha hmin
    linarith
  have hxUpper : z.1 ≤ x0 + e := by
    by_cases hzb : z.1 ≤ b
    · have hmin : min b z.1 = z.1 := min_eq_right hzb
      have hzx0 : z.1 ≤ x0 := by
        dsimp only [x0]
        rw [hmin]
        exact le_max_right _ _
      linarith
    · have hbz : b ≤ z.1 := le_of_not_ge hzb
      have hmin : min b z.1 = b := min_eq_left hbz
      have hbx0 : b ≤ x0 := by
        dsimp only [x0]
        rw [hmin]
        exact le_max_right _ _
      linarith [hz.1.2]
  have hyLower : y0 - e ≤ z.2 := by
    have hc : c ≤ z.2 + e := by linarith [hz.2.1]
    have hmin : min d z.2 ≤ z.2 + e :=
      (min_le_right _ _).trans (by linarith)
    have hy0 : y0 ≤ z.2 + e := max_le hc hmin
    linarith
  have hyUpper : z.2 ≤ y0 + e := by
    by_cases hzd : z.2 ≤ d
    · have hmin : min d z.2 = z.2 := min_eq_right hzd
      have hzy0 : z.2 ≤ y0 := by
        dsimp only [y0]
        rw [hmin]
        exact le_max_right _ _
      linarith
    · have hdz : d ≤ z.2 := le_of_not_ge hzd
      have hmin : min d z.2 = d := min_eq_left hdz
      have hdy0 : d ≤ y0 := by
        dsimp only [y0]
        rw [hmin]
        exact le_max_right _ _
      linarith [hz.2.2]
  have hz0 : (x0, y0) ∈
      harperPairedBarrierCoordinateSection lower upper v i := by
    rw [hsection]
    exact ⟨⟨hx0lower, hx0upper⟩, hy0lower, hy0upper⟩
  rw [harperPairedBarrierCoordinateSection_eq_prod] at hz0 ⊢
  exact ⟨
    mem_relaxed_harperBarrierCoordinateSection_of_close
      lower upper (harperPairFirstPath v) i he hz0.1 hxLower hxUpper,
    mem_relaxed_harperBarrierCoordinateSection_of_close
      lower upper (harperPairSecondPath v) i he hz0.2 hyLower hyUpper⟩




theorem probability_prod_real_le_of_fiberwise
    {Omega X : Type*} [MeasurableSpace Omega] [MeasurableSpace X]
    (R : Measure Omega) (mu nu : Measure X)
    [IsProbabilityMeasure R] [IsProbabilityMeasure mu]
    [IsProbabilityMeasure nu]
    {A B : Set (Omega × X)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (beta err : Real)
    (hfiber : ∀ omega,
      beta * mu.real (Prod.mk omega ⁻¹' A) ≤
        nu.real (Prod.mk omega ⁻¹' B) + err) :
    beta * (R.prod mu).real A ≤ (R.prod nu).real B + err := by
  have hAint : Integrable (A.indicator (1 : Omega × X → Real))
      (R.prod mu) :=
    (integrable_const (1 : Real)).indicator hA
  have hBint : Integrable (B.indicator (1 : Omega × X → Real))
      (R.prod nu) :=
    (integrable_const (1 : Real)).indicator hB
  have hArepr : (R.prod mu).real A =
      ∫ omega, (mu.real (Prod.mk omega ⁻¹' A)) ∂ R := by
    rw [← integral_indicator_one (μ := R.prod mu) hA,
      integral_prod _ hAint]
    apply integral_congr_ae
    exact ae_of_all R fun omega ↦ by
      change (∫ x, A.indicator (1 : Omega × X → Real) (omega, x) ∂mu) =
        mu.real (Prod.mk omega ⁻¹' A)
      rw [← integral_indicator_one (μ := mu) (measurable_prodMk_left hA)]
      rfl
  have hBrepr : (R.prod nu).real B =
      ∫ omega, (nu.real (Prod.mk omega ⁻¹' B)) ∂ R := by
    rw [← integral_indicator_one (μ := R.prod nu) hB,
      integral_prod _ hBint]
    apply integral_congr_ae
    exact ae_of_all R fun omega ↦ by
      change (∫ x, B.indicator (1 : Omega × X → Real) (omega, x) ∂nu) =
        nu.real (Prod.mk omega ⁻¹' B)
      rw [← integral_indicator_one (μ := nu) (measurable_prodMk_left hB)]
      rfl
  rw [hArepr, hBrepr, ← integral_const_mul]
  calc
    (∫ omega, beta * mu.real (Prod.mk omega ⁻¹' A) ∂ R) ≤
        ∫ omega, (nu.real (Prod.mk omega ⁻¹' B) + err) ∂ R := by
      apply integral_mono
      · exact (Measure.integrable_measure_prodMk_left hA
          (measure_ne_top (R.prod mu) A)).const_mul beta
      · exact (Measure.integrable_measure_prodMk_left hB
          (measure_ne_top (R.prod nu) B)).add (integrable_const err)
      · exact hfiber
    _ = (∫ omega, nu.real (Prod.mk omega ⁻¹' B) ∂ R) + err := by
      rw [integral_add
        (Measure.integrable_measure_prodMk_left hB
          (measure_ne_top (R.prod nu) B)) (integrable_const err),
        integral_const]
      simp





theorem probability_prod_real_le_of_rectangle_sections
    {Omega : Type*} [MeasurableSpace Omega]
    (R : Measure Omega) (mu nu : Measure (Real × Real))
    [IsProbabilityMeasure R] [IsProbabilityMeasure mu]
    [IsProbabilityMeasure nu]
    {A B : Set (Omega × (Real × Real))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (beta err expand width : Real)
    (herr : 0 ≤ err)
    (hrectangle : ∀ {a b c d : Real},
      a ≤ b → c ≤ d → b - a ≤ width → d - c ≤ width →
      beta * mu.real (Icc a b ×ˢ Icc c d) ≤
        nu.real
          (Icc (a - expand) (b + expand) ×ˢ
            Icc (c - expand) (d + expand)) + err)
    (hsection : ∀ omega,
      Prod.mk omega ⁻¹' A = ∅ ∨
        ∃ a b c d : Real,
          a ≤ b ∧ c ≤ d ∧ b - a ≤ width ∧ d - c ≤ width ∧
          Prod.mk omega ⁻¹' A = Icc a b ×ˢ Icc c d ∧
          Icc (a - expand) (b + expand) ×ˢ
              Icc (c - expand) (d + expand) ⊆
            Prod.mk omega ⁻¹' B) :
    beta * (R.prod mu).real A ≤ (R.prod nu).real B + err := by
  apply probability_prod_real_le_of_fiberwise R mu nu hA hB beta err
  intro omega
  rcases hsection omega with hempty | hrect
  · rw [hempty, measureReal_empty, mul_zero]
    exact add_nonneg (measureReal_nonneg) herr
  · rcases hrect with
      ⟨a, b, c, d, hab, hcd, habWidth, hcdWidth, hsource, htarget⟩
    rw [hsource]
    exact (hrectangle hab hcd habWidth hcdWidth).trans
      (add_le_add (measureReal_mono htarget (measure_ne_top nu _)) le_rfl)




theorem probability_prod_harperPairedBarrier_coordinate_replacement
    {Omega : Type*} [MeasurableSpace Omega]
    {n : Nat} (R : Measure Omega)
    (mu nu : Measure (Real × Real))
    [IsProbabilityMeasure R] [IsProbabilityMeasure mu]
    [IsProbabilityMeasure nu]
    (lower upper : Fin n → Real)
    (v : Omega → Fin n → Real × Real) (i : Fin n)
    (beta err expand width : Real)
    (herr : 0 ≤ err) (hexpand : 0 ≤ expand)
    (hwidth : upper i - lower i ≤ width)
    (hsourceMeas : MeasurableSet
      {w : Omega × (Real × Real) |
        Function.update (v w.1) i w.2 ∈
          harperPairedPartialSumBarrierSet lower upper})
    (htargetMeas : MeasurableSet
      {w : Omega × (Real × Real) |
        Function.update (v w.1) i w.2 ∈
          harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - expand) (fun k ↦ upper k + expand)})
    (hrectangle : ∀ {a b c d : Real},
      a ≤ b → c ≤ d → b - a ≤ width → d - c ≤ width →
      beta * mu.real (Icc a b ×ˢ Icc c d) ≤
        nu.real
          (Icc (a - expand) (b + expand) ×ˢ
            Icc (c - expand) (d + expand)) + err) :
    beta * (R.prod mu).real
        {w : Omega × (Real × Real) |
          Function.update (v w.1) i w.2 ∈
            harperPairedPartialSumBarrierSet lower upper} ≤
      (R.prod nu).real
          {w : Omega × (Real × Real) |
            Function.update (v w.1) i w.2 ∈
              harperPairedPartialSumBarrierSet
                (fun k ↦ lower k - expand) (fun k ↦ upper k + expand)} +
        err := by
  apply probability_prod_real_le_of_rectangle_sections
    R mu nu hsourceMeas htargetMeas beta err expand width herr hrectangle
  intro omega
  rcases harperPairedBarrierCoordinateSection_eq_empty_or_prod_Icc
      lower upper (v omega) i with hempty | hrect
  · left
    exact hempty
  · right
    rcases hrect with
      ⟨a, b, c, d, hab, hcd, habWidth, hcdWidth, hsection⟩
    refine ⟨a, b, c, d, hab, hcd, habWidth.trans hwidth,
      hcdWidth.trans hwidth, hsection, ?_⟩
    exact
      expanded_prod_Icc_subset_relaxed_harperPairedBarrierCoordinateSection
        lower upper (v omega) i hab hcd hexpand hsection




theorem pi_harperPairedBarrier_coordinate_replacement
    {n : Nat} (M : Fin (n + 1) → Measure (Real × Real))
    [∀ j, IsProbabilityMeasure (M j)]
    (nu : Measure (Real × Real)) [IsProbabilityMeasure nu]
    (lower upper : Fin (n + 1) → Real) (i : Fin (n + 1))
    (beta err expand width : Real)
    (herr : 0 ≤ err) (hexpand : 0 ≤ expand)
    (hwidth : upper i - lower i ≤ width)
    (hrectangle : ∀ {a b c d : Real},
      a ≤ b → c ≤ d → b - a ≤ width → d - c ≤ width →
      beta * (M i).real (Icc a b ×ˢ Icc c d) ≤
        nu.real
          (Icc (a - expand) (b + expand) ×ˢ
            Icc (c - expand) (d + expand)) + err) :
    beta * (Measure.pi M).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi (Function.update M i nu)).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - expand) (fun k ↦ upper k + expand)) +
        err := by
  classical
  let M' : Fin (n + 1) → Measure (Real × Real) :=
    Function.update M i nu
  let R : Measure (Fin n → Real × Real) :=
    Measure.pi fun j : Fin n ↦ M (i.succAbove j)
  let v : (Fin n → Real × Real) → Fin (n + 1) → Real × Real :=
    fun w ↦ @Fin.insertNth n (fun _ ↦ Real × Real) i (0, 0) w
  let A : Set ((Fin n → Real × Real) × (Real × Real)) :=
    {w | Function.update (v w.1) i w.2 ∈
      harperPairedPartialSumBarrierSet lower upper}
  let B : Set ((Fin n → Real × Real) × (Real × Real)) :=
    {w | Function.update (v w.1) i w.2 ∈
      harperPairedPartialSumBarrierSet
        (fun k ↦ lower k - expand) (fun k ↦ upper k + expand)}
  haveI hM' : ∀ j, IsProbabilityMeasure (M' j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [M', Function.update_self]
    · simpa [M', hji] using
        (inferInstance : IsProbabilityMeasure (M j))
  have houter :
      Measure.pi (fun j : Fin n ↦ M' (i.succAbove j)) = R := by
    congr 1
    funext j
    simp [M', i.succAbove_ne j]
  have hassemble (w : Fin n → Real × Real) (z : Real × Real) :
      Function.update (v w) i z = (harperPiCoordinateEquiv i).symm (w, z) := by
    rw [harperPiCoordinateEquiv_symm_apply]
    exact update_insertNth i w (0, 0) z
  have hAeq : A = (harperPiCoordinateEquiv i).symm ⁻¹'
      harperPairedPartialSumBarrierSet lower upper := by
    ext w
    simp only [A, Set.mem_setOf_eq, Set.mem_preimage]
    rw [hassemble]
  have hBeq : B = (harperPiCoordinateEquiv i).symm ⁻¹'
      harperPairedPartialSumBarrierSet
        (fun k ↦ lower k - expand) (fun k ↦ upper k + expand) := by
    ext w
    simp only [B, Set.mem_setOf_eq, Set.mem_preimage]
    rw [hassemble]
  have hAmeas : MeasurableSet A := by
    rw [hAeq]
    exact
      (measurableSet_harperPairedPartialSumBarrierSet lower upper).preimage
        (harperPiCoordinateEquiv i).symm.measurable
  have hBmeas : MeasurableSet B := by
    rw [hBeq]
    exact
      (measurableSet_harperPairedPartialSumBarrierSet
        (fun k ↦ lower k - expand)
        (fun k ↦ upper k + expand)).preimage
          (harperPiCoordinateEquiv i).symm.measurable
  have hsource := pi_real_eq_coordinate_prod_real_preimage_symm
    M i (harperPairedPartialSumBarrierSet lower upper)
      (measurableSet_harperPairedPartialSumBarrierSet lower upper)
  have htarget := pi_real_eq_coordinate_prod_real_preimage_symm
    M' i
      (harperPairedPartialSumBarrierSet
        (fun k ↦ lower k - expand) (fun k ↦ upper k + expand))
      (measurableSet_harperPairedPartialSumBarrierSet
        (fun k ↦ lower k - expand) (fun k ↦ upper k + expand))
  have hlift : beta * (R.prod (M i)).real A ≤
      (R.prod nu).real B + err := by
    apply probability_prod_harperPairedBarrier_coordinate_replacement
      R (M i) nu lower upper v i beta err expand width herr hexpand hwidth
    · exact hAmeas
    · exact hBmeas
    · exact hrectangle
  rw [hAeq, hBeq] at hlift
  rw [houter] at htarget
  simpa only [M', Function.update_self, R, hsource, htarget] using hlift



def harperHybridMarginal
    {n : Nat} (P Q : Fin n → Measure (Real × Real))
    (r : Nat) (j : Fin n) : Measure (Real × Real) :=
  if j.val < r then Q j else P j

instance harperHybridMarginal_isProbabilityMeasure
    {n : Nat} (P Q : Fin n → Measure (Real × Real))
    [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (Q j)]
    (r : Nat) (j : Fin n) :
    IsProbabilityMeasure (harperHybridMarginal P Q r j) := by
  unfold harperHybridMarginal
  split_ifs
  · infer_instance
  · infer_instance

theorem harperHybridMarginal_zero
    {n : Nat} (P Q : Fin n → Measure (Real × Real)) :
    harperHybridMarginal P Q 0 = P := by
  funext j
  simp [harperHybridMarginal]

theorem harperHybridMarginal_eq_right
    {n : Nat} (P Q : Fin n → Measure (Real × Real)) :
    harperHybridMarginal P Q n = Q := by
  funext j
  simp [harperHybridMarginal, j.isLt]



theorem harperHybridMarginal_succ_eq_update
    {n : Nat} (P Q : Fin n → Measure (Real × Real))
    {r : Nat} (hr : r < n) :
    harperHybridMarginal P Q (r + 1) =
      Function.update (harperHybridMarginal P Q r)
        (⟨r, hr⟩ : Fin n) (Q ⟨r, hr⟩) := by
  classical
  funext j
  let i : Fin n := ⟨r, hr⟩
  by_cases hji : j = i
  · subst j
    simp [harperHybridMarginal, i]
  · have hjne : j.val ≠ r := by
      intro hval
      apply hji
      exact Fin.ext hval
    by_cases hjr : j.val < r
    · have hjr1 : j.val < r + 1 := by omega
      simp [harperHybridMarginal, i, hji, hjr, hjr1]
    · have hjr1 : ¬j.val < r + 1 := by omega
      simp [harperHybridMarginal, i, hji, hjr, hjr1]




theorem pow_mul_le_of_step_mul_le_add
    (q : Nat → Real) (beta err : Real) (n : Nat)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (herr : 0 ≤ err)
    (hstep : ∀ r < n, beta * q r ≤ q (r + 1) + err) :
    beta ^ n * q 0 ≤ q n + (n : Real) * err := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hfirst : beta ^ n * q 0 ≤ q n + (n : Real) * err := by
        apply ih
        intro r hr
        exact hstep r (by omega)
      have hscale :
          beta * (beta ^ n * q 0) ≤
            beta * (q n + (n : Real) * err) :=
        mul_le_mul_of_nonneg_left hfirst hbeta0
      have herrScale :
          beta * ((n : Real) * err) ≤ (n : Real) * err := by
        apply mul_le_of_le_one_left
        · positivity
        · exact hbeta1
      calc
        beta ^ (n + 1) * q 0 = beta * (beta ^ n * q 0) := by ring
        _ ≤ beta * (q n + (n : Real) * err) := hscale
        _ = beta * q n + beta * ((n : Real) * err) := by ring
        _ ≤ (q (n + 1) + err) + (n : Real) * err :=
          (add_le_add) (hstep n (by omega)) herrScale
        _ = q (n + 1) + ((n + 1 : Nat) : Real) * err := by
          push_cast
          ring





theorem pi_harperPairedBarrier_finite_replacement
    {n : Nat} (P Q : Fin n → Measure (Real × Real))
    [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (Q j)]
    (lower upper : Fin n → Real)
    (beta err expand width : Real)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (herr : 0 ≤ err) (hexpand : 0 ≤ expand)
    (hwidth : ∀ (r : Nat) (hr : r < n),
      upper (⟨r, hr⟩ : Fin n) - lower ⟨r, hr⟩ +
          2 * (r : Real) * expand ≤ width)
    (hrectangle : ∀ (i : Fin n) {a b c d : Real},
      a ≤ b → c ≤ d → b - a ≤ width → d - c ≤ width →
      beta * (P i).real (Icc a b ×ˢ Icc c d) ≤
        (Q i).real
          (Icc (a - expand) (b + expand) ×ˢ
            Icc (c - expand) (d + expand)) + err) :
    beta ^ n * (Measure.pi P).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi Q).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - (n : Real) * expand)
            (fun k ↦ upper k + (n : Real) * expand)) +
        (n : Real) * err := by
  cases n with
  | zero =>
      have hPQ : P = Q := by
        funext i
        exact Fin.elim0 i
      subst Q
      simp
  | succ m =>
      let q : Nat → Real := fun r ↦
        (Measure.pi (harperHybridMarginal P Q r)).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - (r : Real) * expand)
            (fun k ↦ upper k + (r : Real) * expand))
      have hstep : ∀ r < m + 1, beta * q r ≤ q (r + 1) + err := by
        intro r hr
        let i : Fin (m + 1) := ⟨r, hr⟩
        have hMi : harperHybridMarginal P Q r i = P i := by
          simp [harperHybridMarginal, i]
        have hwidthr :
            (upper i + (r : Real) * expand) -
                (lower i - (r : Real) * expand) ≤ width := by
          have hw := hwidth r hr
          change upper i - lower i + 2 * (r : Real) * expand ≤ width at hw
          linarith
        have hlocal :=
          pi_harperPairedBarrier_coordinate_replacement
            (harperHybridMarginal P Q r) (Q i)
            (fun k ↦ lower k - (r : Real) * expand)
            (fun k ↦ upper k + (r : Real) * expand)
            i beta err expand width herr hexpand hwidthr
            (by
              intro a b c d hab hcd habWidth hcdWidth
              rw [hMi]
              exact hrectangle i hab hcd habWidth hcdWidth)
        have hMstep := harperHybridMarginal_succ_eq_update P Q hr
        have hlower :
            (fun k : Fin (m + 1) ↦
              (lower k - (r : Real) * expand) - expand) =
              fun k ↦ lower k - ((r + 1 : Nat) : Real) * expand := by
          funext k
          push_cast
          ring
        have hupper :
            (fun k : Fin (m + 1) ↦
              (upper k + (r : Real) * expand) + expand) =
              fun k ↦ upper k + ((r + 1 : Nat) : Real) * expand := by
          funext k
          push_cast
          ring
        rw [← hMstep, hlower, hupper] at hlocal
        simpa only [q] using hlocal
      have hiter := pow_mul_le_of_step_mul_le_add
        q beta err (m + 1) hbeta0 hbeta1 herr hstep
      simpa [q, harperHybridMarginal_zero,
        harperHybridMarginal_eq_right] using hiter





theorem harperScheduledTwoHeightArbitraryBarrier_finiteReplacement
    (y start n : Nat) (t s : Real)
    (lower upper : Fin n → Real)
    (hn : 4 ≤ n)
    (hcorridor : ∀ i, upper i - lower i ≤ 64 * (n : Real) + 1)
    (hfrequency : ∀ i : Fin n,
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin n,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin n,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (n : Real) ^ (40 : Nat)) :
    let beta : Real :=
      ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
    let expand : Real := 4 * (1 / (n : Real) ^ (2 : Nat))
    let err : Real := 6 / (n : Real) ^ (4 : Nat)
    let P : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    let Q : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightDriftedIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    beta ^ n * (Measure.pi P).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi Q).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - (n : Real) * expand)
            (fun k ↦ upper k + (n : Real) * expand)) +
        (n : Real) * err := by
  dsimp only
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let expand : Real := 4 * (1 / (n : Real) ^ (2 : Nat))
  let err : Real := 6 / (n : Real) ^ (4 : Nat)
  let P : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let Q : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightDriftedIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hfracNonneg : 0 ≤ 2 / (n : Real) ^ (4 : Nat) := by positivity
  have hnPow : (2 : Real) ≤ (n : Real) ^ (4 : Nat) := by
    have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : Real) ^ (2 : Nat) - 1)]
  have hfracOne : 2 / (n : Real) ^ (4 : Nat) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr hnPow
  have huLower : -1 ≤ 1 - 2 / (n : Real) ^ (4 : Nat) := by
    linarith
  have huUpper : 1 - 2 / (n : Real) ^ (4 : Nat) ≤ 1 := by
    linarith
  have huSq :
      (1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat) ≤ 1 := by
    nlinarith [sq_nonneg
      (1 - 2 / (n : Real) ^ (4 : Nat) - 1),
      sq_nonneg
      (1 - 2 / (n : Real) ^ (4 : Nat) + 1)]
  have hbeta0 : 0 ≤ beta := by
    dsimp only [beta]
    positivity
  have hbeta1 : beta ≤ 1 := by
    dsimp only [beta]
    nlinarith [sq_nonneg
      ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat))]
  have herr : 0 ≤ err := by
    dsimp only [err]
    positivity
  have hexpand : 0 ≤ expand := by
    dsimp only [expand]
    positivity
  apply pi_harperPairedBarrier_finite_replacement
    P Q lower upper beta err expand (65 * (n : Real) - 1)
    hbeta0 hbeta1 herr hexpand
  · intro r hr
    let i : Fin n := ⟨r, hr⟩
    have hbase := hcorridor i
    have hrn : (r : Real) ≤ n := by
      exact_mod_cast (show r ≤ n by omega)
    have hsmall : 2 * (r : Real) * expand ≤ 2 := by
      dsimp only [expand]
      have hden : 0 < (n : Real) ^ (2 : Nat) := by positivity
      rw [show 2 * (r : Real) * (4 * (1 / (n : Real) ^ (2 : Nat))) =
        (8 * (r : Real)) / (n : Real) ^ (2 : Nat) by
          field_simp
          ring]
      apply (div_le_iff₀ hden).mpr
      have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
      nlinarith
    have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
    change upper i - lower i + 2 * (r : Real) * expand ≤
      65 * (n : Real) - 1
    nlinarith
  · intro i a b c d hab hcd habWidth hcdWidth
    dsimp only [P, Q, beta, expand, err]
    exact
      harperScheduledTwoHeightBallotClosedRectangleMass_le_driftedGaussian_cutoff
        y (start + i.val) n t s hn hab hcd habWidth hcdWidth
          (hfrequency i) (hendpoint i) (hcovariance i)




theorem harperScheduledTwoHeightBallotPath_finiteReplacement
    (y start n : Nat) (t s : Real)
    (hn : 4 ≤ n)
    (hfrequency : ∀ i : Fin n,
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin n,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin n,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (n : Real) ^ (40 : Nat)) :
    let beta : Real :=
      ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
    let expand : Real := 4 * (1 / (n : Real) ^ (2 : Nat))
    let err : Real := 6 / (n : Real) ^ (4 : Nat)
    let P : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    let Q : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightDriftedIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    beta ^ n * (Measure.pi P).real
        (harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n)) ≤
      (Measure.pi Q).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ harper1144LogBallotLowerBarrier start n k -
              (n : Real) * expand)
            (fun k ↦ harper1144LogBallotUpperBarrier n k +
              (n : Real) * expand)) +
        (n : Real) * err := by
  dsimp only
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let expand : Real := 4 * (1 / (n : Real) ^ (2 : Nat))
  let err : Real := 6 / (n : Real) ^ (4 : Nat)
  let P : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let Q : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightDriftedIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hnPos : (0 : Real) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hfracNonneg : 0 ≤ 2 / (n : Real) ^ (4 : Nat) := by positivity
  have hnPow : (2 : Real) ≤ (n : Real) ^ (4 : Nat) := by
    have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : Real) ^ (2 : Nat) - 1)]
  have hfracOne : 2 / (n : Real) ^ (4 : Nat) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr hnPow
  have huLower :
      -1 ≤ 1 - 2 / (n : Real) ^ (4 : Nat) := by linarith
  have huUpper :
      1 - 2 / (n : Real) ^ (4 : Nat) ≤ 1 := by linarith
  have huSq :
      (1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat) ≤ 1 := by
    nlinarith [sq_nonneg
      (1 - 2 / (n : Real) ^ (4 : Nat) - 1),
      sq_nonneg
      (1 - 2 / (n : Real) ^ (4 : Nat) + 1)]
  have hbeta0 : 0 ≤ beta := by
    dsimp only [beta]
    positivity
  have hbeta1 : beta ≤ 1 := by
    dsimp only [beta]
    nlinarith [sq_nonneg
      ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat))]
  have herr : 0 ≤ err := by
    dsimp only [err]
    positivity
  have hexpand : 0 ≤ expand := by
    dsimp only [expand]
    positivity
  apply pi_harperPairedBarrier_finite_replacement
    P Q
    (harper1144LogBallotLowerBarrier start n)
    (harper1144LogBallotUpperBarrier n)
    beta err expand (65 * (n : Real) - 1)
    hbeta0 hbeta1 herr hexpand
  · intro r hr
    let i : Fin n := ⟨r, hr⟩
    have hcorridor :=
      harper1144LogBallot_corridorWidth_le_add_one start n i
    have hrn : (r : Real) ≤ n := by
      exact_mod_cast (show r ≤ n by omega)
    have hsmall : 2 * (r : Real) * expand ≤ 2 := by
      dsimp only [expand]
      have hden : 0 < (n : Real) ^ (2 : Nat) := by positivity
      rw [show 2 * (r : Real) * (4 * (1 / (n : Real) ^ (2 : Nat))) =
        (8 * (r : Real)) / (n : Real) ^ (2 : Nat) by
          field_simp
          ring]
      apply (div_le_iff₀ hden).mpr
      have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
      nlinarith
    have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
    change
      harper1144LogBallotUpperBarrier n i -
          harper1144LogBallotLowerBarrier start n i +
        2 * (r : Real) * expand ≤ 65 * (n : Real) - 1
    nlinarith
  · intro i a b c d hab hcd habWidth hcdWidth
    dsimp only [P, Q, beta, expand, err]
    exact
      harperScheduledTwoHeightBallotClosedRectangleMass_le_driftedGaussian_cutoff
        y (start + i.val) n t s hn hab hcd habWidth hcdWidth
          (hfrequency i) (hendpoint i) (hcovariance i)



theorem iIndepFun_harperTwoHeightScheduledBallotBlockVectors
    (y start n : Nat) (t s : Real) :
    iIndepFun
      (fun j : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        harperTwoHeightBallotBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta)
      (harperTwoHeightCubeLaw y t s) := by
  let F : (j : Fin n) → Problem520.HarperPrimeCube y → Real × Real :=
    fun j eta ↦ harperTwoHeightPrimeBlockVector y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta
  let g : (j : Fin n) → Real × Real → Real × Real := fun j ↦
    harperPairTranslate
      (harperTwoHeightBallotBlockDrift y
        (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s)
  have hjoint : iIndepFun F (harperTwoHeightCubeLaw y t s) := by
    exact iIndepFun_harperTwoHeightScheduledBlockVectors y start n t s
  have htranslated := hjoint.comp g fun j ↦
    measurable_harperPairTranslate _
  apply htranslated.congr
  intro j
  exact ae_of_all (harperTwoHeightCubeLaw y t s) fun eta ↦ by
    exact (harperTwoHeightBallotBlockVector_eq_translate y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta).symm



theorem map_harperTwoHeightScheduledBallotBlockVectors_eq_pi
    (y start n : Nat) (t s : Real) :
    Measure.map
        (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          harperTwoHeightBallotBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta)
        (harperTwoHeightCubeLaw y t s) =
      Measure.pi (fun j : Fin n ↦
        harperTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s) := by
  have hmeas : ∀ j : Fin n, Measurable
      (fun eta : Problem520.HarperPrimeCube y ↦
        harperTwoHeightBallotBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta) :=
    fun _j ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (hmeas j).aemeasurable)).mp
      (iIndepFun_harperTwoHeightScheduledBallotBlockVectors y start n t s)
  simpa only [harperTwoHeightBallotBlockLaw] using h




theorem harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
    (y start n : Nat) (t s : Real)
    (A : Set (Fin n → Real × Real)) (hA : MeasurableSet A) :
    (harperTwoHeightCubeLaw y t s).real
        ((fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          harperTwoHeightBallotBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val))
              t s eta) ⁻¹' A) =
      (Measure.pi (fun j : Fin n ↦
        harperTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s)).real
        A := by
  let F : Problem520.HarperPrimeCube y → Fin n → Real × Real :=
    fun eta j ↦ harperTwoHeightBallotBlockVector y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun _j ↦ measurable_of_finite _
  have hmap := map_measureReal_apply
    (μ := harperTwoHeightCubeLaw y t s) hF hA
  rw [map_harperTwoHeightScheduledBallotBlockVectors_eq_pi] at hmap
  simpa only [F] using hmap.symm


def harperPairPathTranslate
    {n : Nat} (d z : Fin n → Real × Real) : Fin n → Real × Real :=
  fun i ↦ harperPairTranslate (d i) (z i)

theorem measurable_harperPairPathTranslate
    {n : Nat} (d : Fin n → Real × Real) :
    Measurable (harperPairPathTranslate d) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_harperPairTranslate (d i)).comp
    (measurable_pi_apply i)



theorem map_pi_harperPairPathTranslate
    {n : Nat} (G : Fin n → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (G i)]
    (d : Fin n → Real × Real) :
    Measure.map (harperPairPathTranslate d) (Measure.pi G) =
      Measure.pi (fun i ↦ Measure.map (harperPairTranslate (d i)) (G i)) := by
  exact (Measure.pi_map_pi
      (μ := G)
      (f := fun i ↦ harperPairTranslate (d i))
      (fun i ↦ (measurable_harperPairTranslate (d i)).aemeasurable))

theorem harperPathPartialSum_pairPathTranslate_first
    {n : Nat} (d z : Fin n → Real × Real) (k : Fin n) :
    Problem520.harperPathPartialSum
        (harperPairFirstPath (harperPairPathTranslate d z)) k =
      Problem520.harperPathPartialSum (harperPairFirstPath z) k +
        ∑ i ∈ Finset.Iic k, (d i).1 := by
  unfold Problem520.harperPathPartialSum harperPairFirstPath
    harperPairPathTranslate harperPairTranslate
  rw [← Finset.sum_add_distrib]

theorem harperPathPartialSum_pairPathTranslate_second
    {n : Nat} (d z : Fin n → Real × Real) (k : Fin n) :
    Problem520.harperPathPartialSum
        (harperPairSecondPath (harperPairPathTranslate d z)) k =
      Problem520.harperPathPartialSum (harperPairSecondPath z) k +
        ∑ i ∈ Finset.Iic k, (d i).2 := by
  unfold Problem520.harperPathPartialSum harperPairSecondPath
    harperPairPathTranslate harperPairTranslate
  rw [← Finset.sum_add_distrib]



theorem preimage_harperPairPathTranslate_pairedBarrier_subset_relaxed
    {n : Nat} (lower upper : Fin n → Real)
    (d : Fin n → Real × Real) (D : Real)
    (hfirst : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).1| ≤ D)
    (hsecond : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).2| ≤ D) :
    harperPairPathTranslate d ⁻¹'
        harperPairedPartialSumBarrierSet lower upper ⊆
      harperPairedPartialSumBarrierSet
        (fun k ↦ lower k - D) (fun k ↦ upper k + D) := by
  intro z hz
  rcases hz with ⟨hzfirst, hzsecond⟩
  constructor
  · apply Problem520.mem_harperPartialSumBarrierSet.mpr
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hzfirst k
    rw [harperPathPartialSum_pairPathTranslate_first] at hk
    have habs := abs_le.mp (hfirst k)
    constructor <;> linarith
  · apply Problem520.mem_harperPartialSumBarrierSet.mpr
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hzsecond k
    rw [harperPathPartialSum_pairPathTranslate_second] at hk
    have habs := abs_le.mp (hsecond k)
    constructor <;> linarith



theorem pi_translated_pairedBarrier_real_le_relaxed
    {n : Nat} (G : Fin n → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (G i)]
    (d : Fin n → Real × Real)
    (lower upper : Fin n → Real) (D : Real)
    (hfirst : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).1| ≤ D)
    (hsecond : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).2| ≤ D) :
    (Measure.pi (fun i ↦
        Measure.map (harperPairTranslate (d i)) (G i))).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi G).real
        (harperPairedPartialSumBarrierSet
          (fun k ↦ lower k - D) (fun k ↦ upper k + D)) := by
  have hE := measurableSet_harperPairedPartialSumBarrierSet lower upper
  have hmap := map_measureReal_apply
    (μ := Measure.pi G) (measurable_harperPairPathTranslate d) hE
  rw [map_pi_harperPairPathTranslate] at hmap
  rw [hmap]
  exact measureReal_mono
    (preimage_harperPairPathTranslate_pairedBarrier_subset_relaxed
      lower upper d D hfirst hsecond)
    (measure_ne_top (Measure.pi G) _)






theorem harperScheduledDriftedGaussianPath_real_le_independent_relaxed
    (y start n : Nat) (t s : Real) (hn : 1 ≤ n)
    (lower upper : Fin n → Real)
    (hdriftFirst : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (n : Real) ^ (2 : Nat)) :
    (Measure.pi (fun i : Fin n ↦
      harperTwoHeightDriftedIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi (fun i : Fin n ↦
        harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet
          (fun k ↦ lower k - 1 / (n : Real))
          (fun k ↦ upper k + 1 / (n : Real))) := by
  let G : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let d : Fin n → Real × Real := fun i ↦
    harperTwoHeightBallotBlockDrift y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hnPos : (0 : Real) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hprefix
      (coord : (Real × Real) → Real)
      (hcoord : ∀ i : Fin n, |coord (d i)| ≤
        1 / (n : Real) ^ (2 : Nat))
      (k : Fin n) :
      |∑ i ∈ Finset.Iic k, coord (d i)| ≤ 1 / (n : Real) := by
    calc
      |∑ i ∈ Finset.Iic k, coord (d i)| ≤
          ∑ i ∈ Finset.Iic k, |coord (d i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Iic k,
          1 / (n : Real) ^ (2 : Nat) := by
        exact Finset.sum_le_sum fun i _hi ↦ hcoord i
      _ = ((k.val + 1 : Nat) : Real) *
          (1 / (n : Real) ^ (2 : Nat)) := by
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
      _ ≤ (n : Real) * (1 / (n : Real) ^ (2 : Nat)) := by
        gcongr
        exact_mod_cast (show k.val + 1 ≤ n by omega)
      _ = 1 / (n : Real) := by field_simp
  have hfirst : ∀ k : Fin n,
      |∑ i ∈ Finset.Iic k, (d i).1| ≤ 1 / (n : Real) := by
    apply hprefix Prod.fst
    intro i
    exact hdriftFirst i
  have hsecond : ∀ k : Fin n,
      |∑ i ∈ Finset.Iic k, (d i).2| ≤ 1 / (n : Real) := by
    apply hprefix Prod.snd
    intro i
    exact hdriftSecond i
  have hmass := pi_translated_pairedBarrier_real_le_relaxed
    G d lower upper (1 / (n : Real)) hfirst hsecond
  simpa only [G, d, harperTwoHeightBallotBlockDrift,
    harperTwoHeightDriftedIndependentGaussianBlockLaw] using hmass




theorem harperScheduledTwoHeightArbitraryBarrierPath_le_independentGaussian
    (y start n : Nat) (t s : Real)
    (lower upper : Fin n → Real)
    (hn : 4 ≤ n)
    (hcorridor : ∀ i, upper i - lower i ≤ 64 * (n : Real) + 1)
    (hfrequency : ∀ i : Fin n,
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin n,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin n,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (n : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (n : Real) ^ (2 : Nat)) :
    let beta : Real :=
      ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
    let P : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    let G : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    beta ^ n * (Measure.pi P).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi G).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - 5 / (n : Real))
            (fun k ↦ upper k + 5 / (n : Real))) +
        6 / (n : Real) ^ (3 : Nat) := by
  dsimp only
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let expand : Real := 4 * (1 / (n : Real) ^ (2 : Nat))
  let err : Real := 6 / (n : Real) ^ (4 : Nat)
  let P : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let Q : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightDriftedIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let G : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hreplace :=
    harperScheduledTwoHeightArbitraryBarrier_finiteReplacement
      y start n t s lower upper hn hcorridor hfrequency hendpoint hcovariance
  dsimp only at hreplace
  have hremove :=
    harperScheduledDriftedGaussianPath_real_le_independent_relaxed
      y start n t s (by omega)
      (fun k ↦ lower k - (n : Real) * expand)
      (fun k ↦ upper k + (n : Real) * expand)
      hdriftFirst hdriftSecond
  have htotalExpand : (n : Real) * expand + 1 / (n : Real) =
      5 / (n : Real) := by
    dsimp only [expand]
    field_simp
    ring
  have htotalErr : (n : Real) * err =
      6 / (n : Real) ^ (3 : Nat) := by
    dsimp only [err]
    field_simp
  have hlowerEq :
      (fun k : Fin n ↦
        (lower k - (n : Real) * expand) - 1 / (n : Real)) =
        fun k ↦ lower k - 5 / (n : Real) := by
    funext k
    rw [← htotalExpand]
    ring
  have hupperEq :
      (fun k : Fin n ↦
        (upper k + (n : Real) * expand) + 1 / (n : Real)) =
        fun k ↦ upper k + 5 / (n : Real) := by
    funext k
    rw [← htotalExpand]
    ring
  have hremove' :
      (Measure.pi Q).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - (n : Real) * expand)
            (fun k ↦ upper k + (n : Real) * expand)) ≤
        (Measure.pi G).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - 5 / (n : Real))
            (fun k ↦ upper k + 5 / (n : Real))) := by
    rw [hlowerEq, hupperEq] at hremove
    simpa only [Q, G] using hremove
  dsimp only [P, Q, G, beta, expand, err] at hreplace hremove' ⊢
  rw [htotalErr] at hreplace
  exact hreplace.trans (add_le_add hremove' le_rfl)





theorem harperScheduledTwoHeightBallotPath_le_independentGaussian
    (y start n : Nat) (t s : Real)
    (hn : 4 ≤ n)
    (hfrequency : ∀ i : Fin n,
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin n,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin n,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (n : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (n : Real) ^ (2 : Nat)) :
    let beta : Real :=
      ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
    let P : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    let G : Fin n → Measure (Real × Real) := fun i ↦
      harperTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    beta ^ n * (Measure.pi P).real
        (harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n)) ≤
      (Measure.pi G).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ harper1144LogBallotLowerBarrier start n k -
              5 / (n : Real))
            (fun k ↦ harper1144LogBallotUpperBarrier n k +
              5 / (n : Real))) +
        6 / (n : Real) ^ (3 : Nat) := by
  dsimp only
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let expand : Real := 4 * (1 / (n : Real) ^ (2 : Nat))
  let err : Real := 6 / (n : Real) ^ (4 : Nat)
  let P : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let Q : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightDriftedIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let G : Fin n → Measure (Real × Real) := fun i ↦
    harperTwoHeightIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hnPos : (0 : Real) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hreplace := harperScheduledTwoHeightBallotPath_finiteReplacement
    y start n t s hn hfrequency hendpoint hcovariance
  dsimp only at hreplace
  have hremove :=
    harperScheduledDriftedGaussianPath_real_le_independent_relaxed
      y start n t s (by omega)
      (fun k ↦ harper1144LogBallotLowerBarrier start n k -
        (n : Real) * expand)
      (fun k ↦ harper1144LogBallotUpperBarrier n k +
        (n : Real) * expand)
      hdriftFirst hdriftSecond
  have htotalExpand : (n : Real) * expand + 1 / (n : Real) =
      5 / (n : Real) := by
    dsimp only [expand]
    field_simp
    ring
  have htotalErr : (n : Real) * err =
      6 / (n : Real) ^ (3 : Nat) := by
    dsimp only [err]
    field_simp
  have hlowerEq :
      (fun k : Fin n ↦
        (harper1144LogBallotLowerBarrier start n k -
          (n : Real) * expand) - 1 / (n : Real)) =
        fun k ↦ harper1144LogBallotLowerBarrier start n k -
          5 / (n : Real) := by
    funext k
    rw [← htotalExpand]
    ring
  have hupperEq :
      (fun k : Fin n ↦
        (harper1144LogBallotUpperBarrier n k +
          (n : Real) * expand) + 1 / (n : Real)) =
        fun k ↦ harper1144LogBallotUpperBarrier n k +
          5 / (n : Real) := by
    funext k
    rw [← htotalExpand]
    ring
  have hremove' :
      (Measure.pi Q).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ harper1144LogBallotLowerBarrier start n k -
              (n : Real) * expand)
            (fun k ↦ harper1144LogBallotUpperBarrier n k +
              (n : Real) * expand)) ≤
        (Measure.pi G).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ harper1144LogBallotLowerBarrier start n k -
              5 / (n : Real))
            (fun k ↦ harper1144LogBallotUpperBarrier n k +
              5 / (n : Real))) := by
    rw [hlowerEq, hupperEq] at hremove
    simpa only [Q, G] using hremove
  dsimp only [P, Q, G, beta, expand, err] at hreplace hremove' ⊢
  rw [htotalErr] at hreplace
  exact hreplace.trans (add_le_add hremove' le_rfl)




theorem exists_harperTwoHeightCorridorCutoffPathHypotheses_with_drift
    {n : Nat} (hn : 4 ≤ n) :
    ∃ J : Nat, ∀ r start y : Nat, J + (r + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              (∀ i : Fin n,
                4 * (n : Real) ^ (6 : Nat) ≤
                  Real.sqrt
                    (Problem520.harperBlockEndpoint
                      (start + i.val) : Real)) ∧
              (∀ i : Fin n,
                1048576 * (n : Real) ^ (48 : Nat) ≤
                  Real.sqrt
                    (Problem520.harperBlockEndpoint
                      (start + i.val) : Real)) ∧
              (∀ i : Fin n,
                |harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) t s t s| ≤
                  1 / (n : Real) ^ (40 : Nat)) ∧
              (∀ i : Fin n,
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) t s t t| ≤
                  1 / (n : Real) ^ (2 : Nat)) ∧
              (∀ i : Fin n,
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) t s s s| ≤
                  1 / (n : Real) ^ (2 : Nat)) := by
  obtain ⟨J, hJ⟩ :=
    exists_harperTwoHeightCorridorCutoffBlockHypotheses_with_drift hn
  refine ⟨J, ?_⟩
  intro r start y hstart hy t ht s hs hsep
  have hblock (i : Fin n) :
      4 * (n : Real) ^ (6 : Nat) ≤
          Real.sqrt
            (Problem520.harperBlockEndpoint (start + i.val) : Real) ∧
        1048576 * (n : Real) ^ (48 : Nat) ≤
          Real.sqrt
            (Problem520.harperBlockEndpoint (start + i.val) : Real) ∧
        |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t s| ≤ 1 / (n : Real) ^ (40 : Nat) ∧
        |harperTwoHeightRelativeBlockDrift y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t| ≤ 1 / (n : Real) ^ (2 : Nat) ∧
        |harperTwoHeightRelativeBlockDrift y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s| ≤ 1 / (n : Real) ^ (2 : Nat) := by
    have hindex : J + (r + 1) ≤ start + i.val := by omega
    have hendIndex : start + i.val + 1 ≤ start + n := by omega
    have hendpoint :
        Problem520.harperBlockEndpoint (start + i.val + 1) ≤ y :=
      (Problem520.strictMono_harperBlockEndpoint.monotone hendIndex).trans hy
    exact hJ r (start + i.val) y hindex hendpoint t ht s hs hsep
  exact ⟨fun i ↦ (hblock i).1,
    fun i ↦ (hblock i).2.1,
    fun i ↦ (hblock i).2.2.1,
    fun i ↦ (hblock i).2.2.2.1,
    fun i ↦ (hblock i).2.2.2.2⟩



theorem preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter
    (y start n : Nat) (t s : Real) :
    (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
      harperTwoHeightBallotBlockVector y
        (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta) ⁻¹'
        harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n) =
      harper1144LogBallotCubeEvent y start n t ∩
        harper1144LogBallotCubeEvent y start n s := by
  ext eta
  rfl





theorem independentGaussianPairedBarrier_real_le
    (n : Nat) (hn : 0 < n)
    (variance₁ variance₂ : Fin n → NNReal)
    (lower upper : Fin n → Real)
    (a : Real) (ha : 0 ≤ a)
    (hupperBarrier : ∀ k, upper k ≤ a)
    (hlower₁ : ∀ i, (1 / 3 : NNReal) ≤ variance₁ i)
    (hupper₁ : ∀ i, variance₁ i ≤ (3 / 8 : NNReal))
    (hlower₂ : ∀ i, (1 / 3 : NNReal) ≤ variance₂ i)
    (hupper₂ : ∀ i, variance₂ i ≤ (3 / 8 : NNReal)) :
    (Measure.pi (fun i : Fin n ↦
      (gaussianReal 0 (variance₁ i)).prod
        (gaussianReal 0 (variance₂ i)))).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      4096 * (a + 2) ^ (2 : Nat) * (n : Real)⁻¹ := by
  let E : Set (Fin n → Real) :=
    Problem520.harperPartialSumBarrierSet lower upper
  let Q₁ : Measure (Fin n → Real) :=
    Measure.pi fun i : Fin n ↦ gaussianReal 0 (variance₁ i)
  let Q₂ : Measure (Fin n → Real) :=
    Measure.pi fun i : Fin n ↦ gaussianReal 0 (variance₂ i)
  let e := MeasurableEquiv.arrowProdEquivProdArrow Real Real (Fin n)
  have hmp : MeasurePreserving e
      (Measure.pi (fun i : Fin n ↦
        (gaussianReal 0 (variance₁ i)).prod
          (gaussianReal 0 (variance₂ i))))
      (Q₁.prod Q₂) := by
    exact measurePreserving_arrowProdEquivProdArrow Real Real (Fin n)
      (fun i ↦ gaussianReal 0 (variance₁ i))
      (fun i ↦ gaussianReal 0 (variance₂ i))
  have hpre : e ⁻¹' (E ×ˢ E) =
      harperPairedPartialSumBarrierSet lower upper := by
    ext z
    rfl
  have hmass :
      (Measure.pi (fun i : Fin n ↦
        (gaussianReal 0 (variance₁ i)).prod
          (gaussianReal 0 (variance₂ i)))).real
          (harperPairedPartialSumBarrierSet lower upper) =
        (Q₁.prod Q₂).real (E ×ˢ E) := by
    rw [← hmp.map_eq,
      map_measureReal_apply e.measurable
        ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).prod
          (Problem520.measurableSet_harperPartialSumBarrierSet lower upper)),
      hpre]
  have hsubset : E ⊆ Problem520.gaussianWalkSurvivalSet n a := by
    intro omega homega
    apply (gaussianWalkSurvives_iff_harperPathPartialSum_le
      n a omega).mpr
    intro k
    exact (Problem520.mem_harperPartialSumBarrierSet.mp homega k).2.trans
      (hupperBarrier k)
  have hQ₁ : Q₁.real E ≤
      64 * (a + 2) / Real.sqrt (n : Real) := by
    have hflat := Problem520.gaussianVarianceWalk_third_threeEighths_probability_le_fin
      n hn variance₁ (x := a) ha hlower₁ hupper₁
    exact (measureReal_mono hsubset).trans (by
      simpa only [Q₁] using hflat)
  have hQ₂ : Q₂.real E ≤
      64 * (a + 2) / Real.sqrt (n : Real) := by
    have hflat := Problem520.gaussianVarianceWalk_third_threeEighths_probability_le_fin
      n hn variance₂ (x := a) ha hlower₂ hupper₂
    exact (measureReal_mono hsubset).trans (by
      simpa only [Q₂] using hflat)
  have hproduct : (Q₁.prod Q₂).real (E ×ˢ E) =
      Q₁.real E * Q₂.real E := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  rw [hmass, hproduct]
  calc
    Q₁.real E * Q₂.real E ≤
        (64 * (a + 2) / Real.sqrt (n : Real)) *
          (64 * (a + 2) / Real.sqrt (n : Real)) :=
      mul_le_mul hQ₁ hQ₂ measureReal_nonneg (by positivity)
    _ = 4096 * (a + 2) ^ (2 : Nat) * (n : Real)⁻¹ := by
      rw [div_mul_div_comm, ← pow_two (Real.sqrt (n : Real)),
        Real.sq_sqrt hnR.le]
      field_simp
      ring





theorem harperScheduledTwoHeightArbitraryBarrier_real_le
    (y start n : Nat) (t s : Real)
    (lower upper : Fin n → Real) (a : Real)
    (hn : 4 ≤ n) (ha : 0 ≤ a)
    (hupperBarrier : ∀ k, upper k ≤ a)
    (hcorridor : ∀ i, upper i - lower i ≤ 64 * (n : Real) + 1)
    (hfrequency : ∀ i : Fin n,
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin n,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin n,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (n : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hvarianceFirst : ∀ i : Fin n,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin n,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s < (3 / 8 : Real)) :
    (Measure.pi (fun i : Fin n ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      5000 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ := by
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let p : Real :=
    (Measure.pi (fun i : Fin n ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower upper)
  have hpath :=
    harperScheduledTwoHeightArbitraryBarrierPath_le_independentGaussian
      y start n t s lower upper hn hcorridor hfrequency hendpoint hcovariance
        hdriftFirst hdriftSecond
  dsimp only at hpath
  let variance₁ : Fin n → NNReal := fun i ↦
    harperTwoHeightCoordinateVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t
  let variance₂ : Fin n → NNReal := fun i ↦
    harperTwoHeightCoordinateVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s
  have hnPos : 0 < n := by omega
  have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
  have hfive : 5 / (n : Real) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : Real) < n)).mpr
    nlinarith
  have hupperRelax (k : Fin n) : upper k + 5 / (n : Real) ≤ a + 2 := by
    linarith [hupperBarrier k]
  have hlower₁ (i : Fin n) : (1 / 3 : NNReal) ≤ variance₁ i := by
    apply NNReal.coe_le_coe.mp
    change (1 / 3 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t t
    exact (hvarianceFirst i).1.le
  have hupper₁ (i : Fin n) : variance₁ i ≤ (3 / 8 : NNReal) := by
    apply NNReal.coe_le_coe.mp
    change harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t t ≤
      (3 / 8 : Real)
    exact (hvarianceFirst i).2.le
  have hlower₂ (i : Fin n) : (1 / 3 : NNReal) ≤ variance₂ i := by
    apply NNReal.coe_le_coe.mp
    change (1 / 3 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s s
    exact (hvarianceSecond i).1.le
  have hupper₂ (i : Fin n) : variance₂ i ≤ (3 / 8 : NNReal) := by
    apply NNReal.coe_le_coe.mp
    change harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s s ≤
      (3 / 8 : Real)
    exact (hvarianceSecond i).2.le
  have hgaussian := independentGaussianPairedBarrier_real_le
    n hnPos variance₁ variance₂
    (fun k ↦ lower k - 5 / (n : Real))
    (fun k ↦ upper k + 5 / (n : Real))
    (a + 2) (by linarith) hupperRelax
    hlower₁ hupper₁ hlower₂ hupper₂
  have hsum : a + 2 + 2 = a + 4 := by ring
  have hgaussian' :
      (Measure.pi (fun i : Fin n ↦
        harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - 5 / (n : Real))
            (fun k ↦ upper k + 5 / (n : Real))) ≤
        4096 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ := by
    rw [hsum] at hgaussian
    simpa only [variance₁, variance₂,
      harperTwoHeightIndependentGaussianBlockLaw] using hgaussian
  have hweighted : beta ^ n * p ≤
      4096 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ +
        6 / (n : Real) ^ (3 : Nat) := by
    dsimp only [beta, p]
    exact hpath.trans (add_le_add hgaussian' le_rfl)
  have hnPosR : (0 : Real) < n := by positivity
  have hnSq : (16 : Real) ≤ (n : Real) ^ (2 : Nat) := by
    nlinarith [sq_nonneg ((n : Real) - 4)]
  have hnLeCube : (n : Real) ≤ (n : Real) ^ (3 : Nat) := by
    have h1 : (1 : Real) ≤ (n : Real) ^ (2 : Nat) := by linarith
    calc
      (n : Real) = (n : Real) * 1 := by ring
      _ ≤ (n : Real) * (n : Real) ^ (2 : Nat) := by gcongr
      _ = (n : Real) ^ (3 : Nat) := by ring
  have herrSmall : 6 / (n : Real) ^ (3 : Nat) ≤ 6 / (n : Real) :=
    div_le_div_of_nonneg_left (by norm_num) hnPosR hnLeCube
  have haSq : (16 : Real) ≤ (a + 4) ^ (2 : Nat) := by
    nlinarith [sq_nonneg a]
  have hright :
      4096 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ +
          6 / (n : Real) ^ (3 : Nat) ≤
        4375 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ := by
    calc
      _ ≤ 4096 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ +
          6 / (n : Real) := add_le_add le_rfl herrSmall
      _ = (4096 * (a + 4) ^ (2 : Nat) + 6) *
          (n : Real)⁻¹ := by ring
      _ ≤ (4375 * (a + 4) ^ (2 : Nat)) * (n : Real)⁻¹ := by
        gcongr
        nlinarith
      _ = _ := by ring
  have hretBase : (7 / 8 : Real) ≤
      1 - 8 / (n : Real) ^ (3 : Nat) := by
    have hden : 0 < (n : Real) ^ (3 : Nat) := by positivity
    have hnCube : (64 : Real) ≤ (n : Real) ^ (3 : Nat) := by
      calc
        (64 : Real) = (4 : Real) ^ (3 : Nat) := by norm_num
        _ ≤ (n : Real) ^ (3 : Nat) := by gcongr
    have hinv : 8 / (n : Real) ^ (3 : Nat) ≤ 1 / 8 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith
    linarith
  have hret : (7 / 8 : Real) ≤ beta ^ n :=
    hretBase.trans (by
      dsimp only [beta]
      exact one_sub_eight_div_cube_le_harperTwoHeightCutoff_retention
        (m := n) (n := n) (by omega) le_rfl)
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    exact measureReal_nonneg
  have hweightedLower : (7 / 8 : Real) * p ≤ beta ^ n * p :=
    mul_le_mul_of_nonneg_right hret hp0
  have hpScaled : (7 / 8 : Real) * p ≤
      4375 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ :=
    hweightedLower.trans (hweighted.trans hright)
  change p ≤ 5000 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹
  have hscaledTarget :
      (7 / 8 : Real) *
          (5000 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹) =
        4375 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ := by
    ring
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : Real) < 7 / 8)).mp (by
    rw [hscaledTarget]
    exact hpScaled)




theorem exists_eventually_harperScheduledTwoHeightArbitraryBarrier_real_le
    {n : Nat} (hn : 4 ≤ n) :
    ∃ J : Nat, ∀ r start y : Nat, J + (r + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              ∀ (lower upper : Fin n → Real) (a : Real),
                0 ≤ a →
                (∀ k, upper k ≤ a) →
                (∀ i, upper i - lower i ≤ 64 * (n : Real) + 1) →
                (Measure.pi (fun i : Fin n ↦
                  harperTwoHeightBallotBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) t s)).real
                    (harperPairedPartialSumBarrierSet lower upper) ≤
                  5000 * (a + 4) ^ (2 : Nat) * (n : Real)⁻¹ := by
  obtain ⟨Jcut, hcut⟩ :=
    exists_harperTwoHeightCorridorCutoffPathHypotheses_with_drift hn
  obtain ⟨Jvar, hvar⟩ :=
    exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths
  refine ⟨max Jcut Jvar, ?_⟩
  intro r start y hstart hy t ht s hs hsep lower upper a ha hupper hcorridor
  have hcutStart : Jcut + (r + 1) ≤ start := by
    have : Jcut ≤ max Jcut Jvar := le_max_left _ _
    omega
  obtain ⟨hfrequency, hendpoint, hcovariance,
      hdriftFirst, hdriftSecond⟩ :=
    hcut r start y hcutStart hy t ht s hs hsep
  have hvariance (i : Fin n) (u : Real) (hu : u ∈ harperLowerVerticalBand) :
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s u u ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s u u < (3 / 8 : Real) := by
    have hvarIndex : Jvar ≤ start + i.val := by
      have : Jvar ≤ max Jcut Jvar := le_max_right _ _
      omega
    have hendIndex : start + i.val + 1 ≤ start + n := by omega
    have hyBlock :
        Problem520.harperBlockEndpoint (start + i.val + 1) ≤ y :=
      (Problem520.strictMono_harperBlockEndpoint.monotone hendIndex).trans hy
    exact hvar (start + i.val) hvarIndex y hyBlock t ht s hs u hu
  exact harperScheduledTwoHeightArbitraryBarrier_real_le
    y start n t s lower upper a hn ha hupper hcorridor
      hfrequency hendpoint hcovariance hdriftFirst hdriftSecond
      (fun i ↦ hvariance i t ht) (fun i ↦ hvariance i s hs)




theorem harperTwoHeightIndependentGaussianLogBarrier_relaxed_le
    (y start n : Nat) (t s : Real) (hn : 4 ≤ n)
    (hvarianceFirst : ∀ i : Fin n,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin n,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s < (3 / 8 : Real)) :
    (Measure.pi (fun i : Fin n ↦
      harperTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet
          (fun k ↦ harper1144LogBallotLowerBarrier start n k -
            5 / (n : Real))
          (fun k ↦ harper1144LogBallotUpperBarrier n k +
            5 / (n : Real))) ≤
      (102400 : Real) * (n : Real)⁻¹ := by
  let variance₁ : Fin n → NNReal := fun i ↦
    harperTwoHeightCoordinateVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t
  let variance₂ : Fin n → NNReal := fun i ↦
    harperTwoHeightCoordinateVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s
  have hnPos : 0 < n := by omega
  have hupperBarrier (k : Fin n) :
      harper1144LogBallotUpperBarrier n k + 5 / (n : Real) ≤ 3 := by
    have hlog := harper1144LogBallotUpperBarrier_le_one n k
    have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
    have hfrac : 5 / (n : Real) ≤ 5 / 4 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    linarith
  have hlower₁ (i : Fin n) : (1 / 3 : NNReal) ≤ variance₁ i := by
    apply NNReal.coe_le_coe.mp
    change (1 / 3 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t t
    exact (hvarianceFirst i).1.le
  have hupper₁ (i : Fin n) : variance₁ i ≤ (3 / 8 : NNReal) := by
    apply NNReal.coe_le_coe.mp
    change harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t t ≤
      (3 / 8 : Real)
    exact (hvarianceFirst i).2.le
  have hlower₂ (i : Fin n) : (1 / 3 : NNReal) ≤ variance₂ i := by
    apply NNReal.coe_le_coe.mp
    change (1 / 3 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s s
    exact (hvarianceSecond i).1.le
  have hupper₂ (i : Fin n) : variance₂ i ≤ (3 / 8 : NNReal) := by
    apply NNReal.coe_le_coe.mp
    change harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s s ≤
      (3 / 8 : Real)
    exact (hvarianceSecond i).2.le
  have h := independentGaussianPairedBarrier_real_le
    n hnPos variance₁ variance₂
    (fun k ↦ harper1144LogBallotLowerBarrier start n k -
      5 / (n : Real))
    (fun k ↦ harper1144LogBallotUpperBarrier n k +
      5 / (n : Real))
    3 (by norm_num) hupperBarrier hlower₁ hupper₁ hlower₂ hupper₂
  norm_num at h
  simpa only [variance₁, variance₂,
    harperTwoHeightIndependentGaussianBlockLaw] using h



theorem harperTwoHeightLogBallotInter_le_inv
    (y start n : Nat) (t s : Real)
    (hn : 4 ≤ n)
    (hfrequency : ∀ i : Fin n,
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin n,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin n,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (n : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hvarianceFirst : ∀ i : Fin n,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin n,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s < (3 / 8 : Real)) :
    (harperTwoHeightCubeLaw y t s).real
        (harper1144LogBallotCubeEvent y start n t ∩
          harper1144LogBallotCubeEvent y start n s) ≤
      (120000 : Real) * (n : Real)⁻¹ := by
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let p : Real := (harperTwoHeightCubeLaw y t s).real
    (harper1144LogBallotCubeEvent y start n t ∩
      harper1144LogBallotCubeEvent y start n s)
  have hpath := harperScheduledTwoHeightBallotPath_le_independentGaussian
    y start n t s hn hfrequency hendpoint hcovariance
      hdriftFirst hdriftSecond
  dsimp only at hpath
  have hproduct :=
    harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start n t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start n)
        (harper1144LogBallotUpperBarrier n))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start n)
        (harper1144LogBallotUpperBarrier n))
  rw [preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hproduct
  have hgaussian := harperTwoHeightIndependentGaussianLogBarrier_relaxed_le
    y start n t s hn hvarianceFirst hvarianceSecond
  have hweighted : beta ^ n * p ≤
      (102400 : Real) * (n : Real)⁻¹ +
        6 / (n : Real) ^ (3 : Nat) := by
    dsimp only [beta, p]
    rw [hproduct]
    exact hpath.trans (add_le_add hgaussian le_rfl)
  have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : Real) < n := by linarith
  have hnSq : (16 : Real) ≤ (n : Real) ^ (2 : Nat) := by
    nlinarith [sq_nonneg ((n : Real) - 4)]
  have hnCube : (64 : Real) ≤ (n : Real) ^ (3 : Nat) := by
    calc
      (64 : Real) = 4 * 16 := by norm_num
      _ ≤ (n : Real) * (n : Real) ^ (2 : Nat) :=
        mul_le_mul hnR hnSq (by norm_num) hnPos.le
      _ = (n : Real) ^ (3 : Nat) := by ring
  have hretBase : (7 / 8 : Real) ≤
      1 - 8 / (n : Real) ^ (3 : Nat) := by
    have hden : 0 < (n : Real) ^ (3 : Nat) := by positivity
    have hinv : 8 / (n : Real) ^ (3 : Nat) ≤ 1 / 8 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith
    linarith
  have hret : (7 / 8 : Real) ≤ beta ^ n :=
    hretBase.trans (by
      dsimp only [beta]
      exact one_sub_eight_div_cube_le_harperTwoHeightCutoff_retention
        (m := n) (n := n) (by omega) le_rfl)
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    exact measureReal_nonneg
  have hweightedLower : (7 / 8 : Real) * p ≤ beta ^ n * p :=
    mul_le_mul_of_nonneg_right hret hp0
  have hnLeCube : (n : Real) ≤ (n : Real) ^ (3 : Nat) := by
    have h1 : (1 : Real) ≤ (n : Real) ^ (2 : Nat) := by linarith
    calc
      (n : Real) = (n : Real) * 1 := by ring
      _ ≤ (n : Real) * (n : Real) ^ (2 : Nat) := by gcongr
      _ = (n : Real) ^ (3 : Nat) := by ring
  have herrSmall : 6 / (n : Real) ^ (3 : Nat) ≤ 6 / (n : Real) :=
    div_le_div_of_nonneg_left (by norm_num) hnPos hnLeCube
  have hright :
      (102400 : Real) * (n : Real)⁻¹ +
          6 / (n : Real) ^ (3 : Nat) ≤
        (105000 : Real) / (n : Real) := by
    rw [show (102400 : Real) * (n : Real)⁻¹ = 102400 / (n : Real) by
      rfl]
    calc
      102400 / (n : Real) + 6 / (n : Real) ^ (3 : Nat) ≤
          102400 / (n : Real) + 6 / (n : Real) :=
        (add_le_add) le_rfl herrSmall
      _ ≤ 105000 / (n : Real) := by
        rw [← add_div]
        gcongr
        norm_num
  have hpScaled : (7 / 8 : Real) * p ≤ 105000 / (n : Real) :=
    hweightedLower.trans (hweighted.trans hright)
  change p ≤ (120000 : Real) * (n : Real)⁻¹
  have hscaledTarget :
      (7 / 8 : Real) * (120000 * (n : Real)⁻¹) =
        105000 / (n : Real) := by
    ring
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : Real) < 7 / 8)).mp (by
    rw [hscaledTarget]
    exact hpScaled)




theorem harperTwoHeightLogBallotInter_le_independentGaussian
    (y start n : Nat) (t s : Real)
    (hn : 4 ≤ n)
    (hfrequency : ∀ i : Fin n,
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin n,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin n,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (n : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (n : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin n,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (n : Real) ^ (2 : Nat)) :
    let beta : Real :=
      ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
    beta ^ n * (harperTwoHeightCubeLaw y t s).real
        (harper1144LogBallotCubeEvent y start n t ∩
          harper1144LogBallotCubeEvent y start n s) ≤
      (Measure.pi (fun i : Fin n ↦
        harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s)).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ harper1144LogBallotLowerBarrier start n k -
              5 / (n : Real))
            (fun k ↦ harper1144LogBallotUpperBarrier n k +
              5 / (n : Real))) +
        6 / (n : Real) ^ (3 : Nat) := by
  dsimp only
  have hproduct :=
    harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start n t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start n)
        (harper1144LogBallotUpperBarrier n))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start n)
        (harper1144LogBallotUpperBarrier n))
  rw [preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hproduct
  rw [hproduct]
  exact harperScheduledTwoHeightBallotPath_le_independentGaussian
    y start n t s hn hfrequency hendpoint hcovariance
      hdriftFirst hdriftSecond





theorem exists_eventually_harperTwoHeightLogBallotInter_le_inv
    {n : Nat} (hn : 4 ≤ n) :
    ∃ J : Nat, ∀ r start y : Nat, J + (r + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              (harperTwoHeightCubeLaw y t s).real
                  (harper1144LogBallotCubeEvent y start n t ∩
                    harper1144LogBallotCubeEvent y start n s) ≤
                (120000 : Real) * (n : Real)⁻¹ := by
  obtain ⟨Jcut, hcut⟩ :=
    exists_harperTwoHeightCorridorCutoffPathHypotheses_with_drift hn
  obtain ⟨Jvar, hvar⟩ :=
    exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths
  refine ⟨max Jcut Jvar, ?_⟩
  intro r start y hstart hy t ht s hs hsep
  have hcutStart : Jcut + (r + 1) ≤ start := by
    have : Jcut ≤ max Jcut Jvar := le_max_left _ _
    omega
  obtain ⟨hfrequency, hendpoint, hcovariance,
      hdriftFirst, hdriftSecond⟩ :=
    hcut r start y hcutStart hy t ht s hs hsep
  have hvariance (i : Fin n) (u : Real) (hu : u ∈ harperLowerVerticalBand) :
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s u u ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s u u < (3 / 8 : Real) := by
    have hvarIndex : Jvar ≤ start + i.val := by
      have : Jvar ≤ max Jcut Jvar := le_max_right _ _
      omega
    have hendIndex : start + i.val + 1 ≤ start + n := by
      omega
    have hyBlock :
        Problem520.harperBlockEndpoint (start + i.val + 1) ≤ y :=
      (Problem520.strictMono_harperBlockEndpoint.monotone hendIndex).trans hy
    exact hvar (start + i.val) hvarIndex y hyBlock t ht s hs u hu
  exact harperTwoHeightLogBallotInter_le_inv y start n t s hn
    hfrequency hendpoint hcovariance hdriftFirst hdriftSecond
    (fun i ↦ hvariance i t ht) (fun i ↦ hvariance i s hs)


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMixedSurvivorMoment.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144

noncomputable section

private theorem rootedScale_pos {ι : Type*} (j : ι → ℕ) (i : Option ι) :
    0 < candidateMixedRootedScale j i := by
  cases i with
  | none => norm_num [candidateMixedRootedScale]
  | some i => exact Problem520.invLog_harperBlockEndpoint_pos (j i)





theorem candidate_exists_rooted_ordered_prefixBarrier_mixedEuler_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ {ι : Type} [Fintype ι], ∀ y start : ℕ, 3 ≤ y → J ≤ start →
    ∀ j : ι → ℕ, (∀ i, start ≤ j i) →
      (∀ i, Problem520.harperBlockEndpoint (j i) ≤ y) →
    ∀ t : Option ι → ℝ, Function.Injective t →
      (∀ i, 0 ≤ t i ∧ t i ≤ candidateCovarianceHeightWindow start / 2) →
      (∀ a b, t a < t b → candidateMixedRootedScale j a ≤ t b - t a) →
    ∀ A : ι → ℝ, (∀ i, 0 ≤ A i) →
    let m := Fintype.card (Option ι)
    (∫ ω, {ω | ∀ i : ι, Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (j i)) ω (t (some i)) ≤ A i}.indicator
        (fun ω => ∏ i : Option ι, Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      (∏ i, A i) * (D ^ m * (Real.log (y : ℝ) / Real.log 3) *
      (∏ i, Real.log (y : ℝ) / Real.log (Problem520.harperBlockEndpoint (j i) : ℝ)) *
      Real.exp ((4 * Real.log 4 + 8 / 3) * m + 32 * m * Real.log ((m : ℝ) + 1) +
        2 * C * (m : ℝ) ^ 2 * Problem520.invLog (Problem520.harperBlockEndpoint start) ^ 2)) := by
  classical
  obtain ⟨C, D, hC, hD, J, hres⟩ := candidate_exists_rooted_prefixBarrier_mixedEuler_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro ι _ y start hy hstart j hj hjy t hinj ht hgap A hA
  dsimp only
  have hfreq : ∀ a b, a ≠ b → t a - t b ≠ 0 ∧ t a + t b ≠ 0 ∧
      |t a - t b| ≤ candidateCovarianceHeightWindow start ∧
      |t a + t b| ≤ candidateCovarianceHeightWindow start := by
    intro a b hab
    have ha := ht a
    have hb := ht b
    have hne : t a ≠ t b := fun h => hab (hinj h)
    refine ⟨sub_ne_zero.mpr hne, ?_, ?_, ?_⟩
    · intro h
      exact hne (by linarith)
    · apply abs_le.mpr
      constructor <;> linarith
    · rw [abs_of_nonneg (add_nonneg ha.1 hb.1)]
      linarith
  have hraw := hres y start hy hstart j hj hjy t hfreq A hA
  dsimp only at hraw
  apply hraw.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hA i)
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    have hpair := candidate_sum_fintype_rademacher_interactions_le
      (candidateMixedRootedScale j) t (rootedScale_pos j) (fun i => (ht i).1) hinj hgap
    have herr := candidate_sum_rooted_pair_square_scales_le start j hj
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * C)]
  · have hlogy : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
    have hlogs (i : ι) : 0 ≤ Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) :=
      (Problem520.one_le_log_harperBlockEndpoint (j i)).trans' (by norm_num)
    exact mul_nonneg (mul_nonneg (pow_nonneg hD.le _) (div_nonneg hlogy (by positivity)))
      (Finset.prod_nonneg fun i _ => div_nonneg hlogy (hlogs i))





theorem candidate_exists_fullPrefix_survivor_mixedEuler_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J : ℕ,
    ∀ {ι : Type} [Fintype ι], ∀ start stop : ℕ, J ≤ start →
    ∀ j : ι → ℕ, (∀ i, start ≤ j i) → (∀ i, j i ≤ stop) →
    ∀ t : Option ι → ℝ, ∀ A : ι → ℝ, (∀ i, 0 ≤ A i) →
    let y := Problem520.harperBlockEndpoint stop
    let s := Finset.univ.filter (fun i => j i < stop)
    let t' : Option s → ℝ := fun i => t (i.map Subtype.val)
    let j' : s → ℕ := fun i => j i
    let m := Fintype.card (Option s)
    Function.Injective t' →
      (∀ i, 0 ≤ t' i ∧ t' i ≤ candidateCovarianceHeightWindow start / 2) →
      (∀ a b, t' a < t' b → candidateMixedRootedScale j' a ≤ t' b - t' a) →
    (∫ ω, {ω | ∀ i : ι, Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (j i)) ω (t (some i)) ≤ A i}.indicator
        (fun ω => ∏ i : Option ι, Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      (∏ i, A i) * (D ^ m * (Real.log (y : ℝ) / Real.log 3) *
      (∏ i : s, Real.log (y : ℝ) / Real.log (Problem520.harperBlockEndpoint (j i) : ℝ)) *
      Real.exp ((4 * Real.log 4 + 8 / 3) * m + 32 * m * Real.log ((m : ℝ) + 1) +
        2 * C * (m : ℝ) ^ 2 * Problem520.invLog (Problem520.harperBlockEndpoint start) ^ 2)) := by
  classical
  obtain ⟨C, D, hC, hD, J, hbound⟩ :=
    candidate_exists_rooted_ordered_prefixBarrier_mixedEuler_bound
  refine ⟨C, D, hC, hD, J, ?_⟩
  intro ι _ start stop hstart j hj hjstop t A hA
  dsimp only
  let y := Problem520.harperBlockEndpoint stop
  let s := Finset.univ.filter (fun i => j i < stop)
  let t' : Option s → ℝ := fun i => t (i.map Subtype.val)
  let j' : s → ℕ := fun i => j i
  intro hinj ht hgap
  have hcy : ∀ i, Problem520.harperBlockEndpoint (j i) ≤ y := fun i =>
    Problem520.monotone_harperBlockEndpoint (hjstop i)
  have hdrop := candidate_integral_rooted_prefixBarrier_drop_fullPrefixes y
    (fun i => Problem520.harperBlockEndpoint (j i)) hcy t A hA
  dsimp only at hdrop
  rw [candidate_blockEndpoint_survivors_eq stop j] at hdrop
  have hsurv := hbound y start
    (by have := Problem520.harperBlockEndpoint_ge_sixteen stop; dsimp [y]; omega)
    hstart j' (fun i => hj i) (fun i => hcy i) t' hinj ht hgap
    (fun i : s => A i) (fun i => hA i)
  dsimp only at hsurv
  have hprodA : (∏ i ∈ sᶜ, A i) * (∏ i : s, A i) = ∏ i : ι, A i := by
    rw [Finset.prod_coe_sort s A, mul_comm]
    exact Finset.prod_mul_prod_compl s A
  apply hdrop.trans
  have h := mul_le_mul_of_nonneg_left hsurv
    (Finset.prod_nonneg (s := sᶜ) (fun i _ => hA i))
  rw [← mul_assoc, hprodA] at h
  exact h

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinBlockIndependence.lean.
section

open Finset MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section










noncomputable def harperRankinScheduledCenteredBlockVector
    (y start n : ℕ) (a t : ℝ) :
    Problem520.HarperPrimeCube y → (Fin n → ℝ) :=
  fun eta i =>
    harperRankinCenteredLinearPrimeBlockSum y
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      a t t eta



theorem iIndepFun_harperRankinScheduledCenteredBlockSums
    (y start n : ℕ) (a t : ℝ) :
    iIndepFun
      (fun i : Fin n ↦
        harperRankinCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
          a t t)
      (harperRankinTiltedCubeLaw y a t) := by
  let κ : Fin n → Type := fun i ↦
    {p : Problem520.HarperPrimeIndex y //
      p ∈ Problem520.harperScheduledPrimeBlock y (start + (i : ℕ))}
  let embed : (p : (i : Fin n) × κ i) → Problem520.HarperPrimeIndex y :=
    fun p ↦ p.2.1
  have hblocks : Pairwise fun i j : Fin n ↦
      Disjoint
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        (Problem520.harperScheduledPrimeBlock y (start + (j : ℕ))) := by
    intro i j hij
    apply Problem520.disjoint_harperScheduledPrimeBlock y
    intro hs
    apply hij
    apply Fin.ext
    omega
  have hembed : Function.Injective embed := by
    rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    change p.1 = q.1 at hpq
    by_cases hij : i = j
    · subst j
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hpq))
    · exfalso
      apply (Finset.disjoint_left.mp (hblocks hij)) p.2
      rw [hpq]
      exact q.2
  have hflat : iIndepFun
      (fun p : (i : Fin n) × κ i ↦
        fun eta : Problem520.HarperPrimeCube y ↦ eta (embed p))
      (harperRankinTiltedCubeLaw y a t) :=
    iIndepFun.precomp hembed
      (iIndepFun_harperRankinTiltedCube_coordinates y a t)
  have hgroup : iIndepFun
      (fun i : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        fun p : κ i ↦ eta p.1)
      (harperRankinTiltedCubeLaw y a t) := by
    simpa only [embed] using
      Problem520.iIndepFun_piCurry_of_iIndepFun
        (fun p : (i : Fin n) × κ i ↦
          fun eta : Problem520.HarperPrimeCube y ↦ eta (embed p))
        (fun _p ↦ measurable_of_finite _) hflat
  let blockSum : (i : Fin n) → (κ i → Bool) → ℝ :=
    fun i z ↦ ∑ p : κ i,
      harperRankinCenteredLinearPrimeIncrement p.1.1 a t t (z p)
  have hsum := hgroup.comp blockSum
    (fun _i ↦ measurable_of_finite _)
  apply hsum.congr
  intro i
  exact ae_of_all (harperRankinTiltedCubeLaw y a t) fun eta ↦ by
    change blockSum i (fun p : κ i ↦ eta p.1) =
      harperRankinCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        a t t eta
    unfold blockSum harperRankinCenteredLinearPrimeBlockSum
    exact Finset.sum_coe_sort
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      (fun p ↦ harperRankinCenteredLinearPrimeIncrement p.1 a t t (eta p))


theorem map_harperRankinScheduledCenteredBlockVector_eq_pi
    (y start n : ℕ) (a t : ℝ) :
    Measure.map
        (harperRankinScheduledCenteredBlockVector y start n a t)
        (harperRankinTiltedCubeLaw y a t) =
      Measure.pi (fun i : Fin n ↦
        harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
          a t t) := by
  have hmeas : ∀ i : Fin n, Measurable
      (harperRankinCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        a t t) := fun _i ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (hmeas i).aemeasurable)).mp
      (iIndepFun_harperRankinScheduledCenteredBlockSums y start n a t)
  exact h

theorem measurable_harperRankinScheduledCenteredBlockVector
    (y start n : ℕ) (a t : ℝ) :
    Measurable (harperRankinScheduledCenteredBlockVector y start n a t) := by
  exact measurable_of_finite _



theorem harperRankinTiltedCubeLaw_real_preimage_centeredBlockVector_eq_pi
    (y start n : ℕ) (a t : ℝ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    (harperRankinTiltedCubeLaw y a t).real
        ((harperRankinScheduledCenteredBlockVector y start n a t) ⁻¹' A) =
      (Measure.pi (fun i : Fin n ↦
        harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
          a t t)).real A := by
  have hmap := map_measureReal_apply
    (μ := harperRankinTiltedCubeLaw y a t)
    (measurable_harperRankinScheduledCenteredBlockVector y start n a t) hA
  rw [map_harperRankinScheduledCenteredBlockVector_eq_pi] at hmap
  exact hmap.symm


def harperRankinLogBallotCubeEvent
    (y start n : ℕ) (a t : ℝ) :
    Set (Problem520.HarperPrimeCube y) :=
  (harperRankinScheduledCenteredBlockVector y start n a t) ⁻¹'
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start n)
      (harper1144LogBallotUpperBarrier n)



theorem exists_gap_harperRankinLogBallotFixedStart_cube_lower
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ gap J : ℕ, ∀ start : ℕ, J ≤ start → ∀ n : ℕ, 0 < n →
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
  obtain ⟨gap, J, hproduct⟩ :=
    exists_gap_harperRankinLogBallotFixedStart_product_lower V hV
  refine ⟨gap, J, ?_⟩
  intro start hstart n hn y hy t ht
  rw [harperRankinLogBallotCubeEvent,
    harperRankinTiltedCubeLaw_real_preimage_centeredBlockVector_eq_pi
      y start n (4 * V / Real.log (y : ℝ)) t
      (Problem520.harperPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start n)
        (harper1144LogBallotUpperBarrier n))
      (Problem520.measurableSet_harperPartialSumBarrierSet _ _)]
  exact hproduct start hstart n hn y hy t ht




theorem exists_gap_harperRankinLogBallotFixedStart_cube_ge_criticalScale
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ gap J : ℕ,
      ∀ start : ℕ, J ≤ start → ∀ n y : ℕ, 0 < n → 4 ≤ y →
        Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            delta * harperInitialCriticalScale y ≤
              (harperRankinTiltedCubeLaw y
                (4 * V / Real.log (y : ℝ)) t).real
                (harperRankinLogBallotCubeEvent y start n
                  (4 * V / Real.log (y : ℝ)) t) := by
  obtain ⟨gap, J, hone⟩ :=
    exists_gap_harperRankinLogBallotFixedStart_cube_lower V hV
  let c : ℝ := (3 / 16 : ℝ) *
    Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget)
  let delta : ℝ := c / 2
  refine ⟨delta, by dsimp only [delta, c]; positivity, gap, J, ?_⟩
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
    delta * harperInitialCriticalScale y =
        c * (harperInitialCriticalScale y / 2) := by
      dsimp only [delta]
      ring
    _ ≤ c * (Real.sqrt (n : ℝ))⁻¹ := by
      gcongr
    _ = (3 / 16 : ℝ) *
          Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget) /
            Real.sqrt (n : ℝ) := by
      dsimp only [c]
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := hraw


end

end Problem1144
end Erdos

end
