import Conjectures.Erdos.P1144.Part34
import Conjectures.Erdos.P1144.Part29
import Conjectures.Erdos.P1144.Part30
import Conjectures.Erdos.P1144.Part01
import Mathlib.Probability.Independence.Integration
import Conjectures.Erdos.P1144.MathlibCompat

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTerminalComplementCorrelation.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section















theorem log_harperSubsetCorrelation_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    Real.log (harperSubsetCorrelation y S t s) <=
      ∑ p ∈ S,
        (4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
  rw [harperSubsetCorrelation, Real.log_prod]
  · exact Finset.sum_le_sum fun p _hp =>
      log_harperTwoHeightPrimeCorrelation_le
        (Nat.prime_of_mem_primesBelow p.property) t s
  · intro p _hp
    exact (harperTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) t s).ne'




theorem log_harperSubsetCorrelation_le_diagonalCosineSq
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    Real.log (harperSubsetCorrelation y S t s) <=
      2 * (∑ p ∈ S,
        Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
          (p.1 : Real)) +
      2 * (∑ p ∈ S,
        Real.cos (s * Real.log (p.1 : Real)) ^ (2 : Nat) /
          (p.1 : Real)) +
      12 * (∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
  refine (log_harperSubsetCorrelation_le y S t s).trans ?_
  calc
    (∑ p ∈ S,
        (4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat))) <=
      ∑ p ∈ S,
        (2 * (Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
              (p.1 : Real)) +
          2 * (Real.cos (s * Real.log (p.1 : Real)) ^ (2 : Nat) /
              (p.1 : Real)) +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp0 : (0 : Real) <= (p.1 : Real)⁻¹ := by positivity
            have hsq := sq_nonneg
              (Real.cos (t * Real.log (p.1 : Real)) -
                Real.cos (s * Real.log (p.1 : Real)))
            have hmul : 0 <=
                (Real.cos (t * Real.log (p.1 : Real)) -
                    Real.cos (s * Real.log (p.1 : Real))) ^ (2 : Nat) *
                  (p.1 : Real)⁻¹ := mul_nonneg hsq hp0
            rw [div_eq_mul_inv, div_eq_mul_inv]
            nlinarith
    _ = 2 * (∑ p ∈ S,
          Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
            (p.1 : Real)) +
        2 * (∑ p ∈ S,
          Real.cos (s * Real.log (p.1 : Real)) ^ (2 : Nat) /
            (p.1 : Real)) +
        12 * (∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]



theorem sum_harperSubset_cos_sq_div
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y)) (t : Real) :
    (∑ p ∈ S,
        Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
          (p.1 : Real)) =
      (1 / 2 : Real) *
        ((∑ p ∈ S, (p.1 : Real)⁻¹) +
          ∑ p ∈ S,
            Real.cos ((2 * t) * Real.log (p.1 : Real)) /
              (p.1 : Real)) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show (2 * t) * Real.log (p.1 : Real) =
      2 * (t * Real.log (p.1 : Real)) by ring,
    Real.cos_two_mul]
  ring


theorem sum_harperScheduledOscillationMass_eq_rangeFrom
    (y start n : Nat) (tau : Real) :
    (∑ i : Fin n,
        Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) tau) =
      ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
        Real.cos (tau * Real.log (p.1 : Real)) / (p.1 : Real) := by
  unfold Problem520.harperScheduledPrimeRangeFrom
    Problem520.harperScheduledOscillationMass
  rw [Finset.sum_biUnion
    (Problem520.pairwiseDisjoint_harperScheduledPrimeBlock_add
      y start n)]
  exact Fin.sum_univ_eq_sum_range
    (fun i : Nat =>
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + i),
        Real.cos (tau * Real.log (p.1 : Real)) / (p.1 : Real)) n


theorem sum_harperScheduledSquareMass_eq_rangeFrom
    (y start n : Nat) :
    (∑ i : Fin n,
        Problem520.harperScheduledSquareMass y (start + (i : Nat))) =
      ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
        (p.1 : Real)⁻¹ ^ (2 : Nat) := by
  unfold Problem520.harperScheduledPrimeRangeFrom
    Problem520.harperScheduledSquareMass
  rw [Finset.sum_biUnion
    (Problem520.pairwiseDisjoint_harperScheduledPrimeBlock_add
      y start n)]
  exact Fin.sum_univ_eq_sum_range
    (fun i : Nat =>
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + i),
        (p.1 : Real)⁻¹ ^ (2 : Nat)) n



theorem sum_harperScheduled_cross_eq_oscillation
    (y start n : Nat) (t s : Real) :
    (∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
        4 * Real.cos (t * Real.log (p.1 : Real)) *
          Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹) =
      2 * (∑ i : Fin n,
        Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (t - s)) +
      2 * (∑ i : Fin n,
        Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (t + s)) := by
  rw [sum_harperScheduledOscillationMass_eq_rangeFrom,
    sum_harperScheduledOscillationMass_eq_rangeFrom,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [show (t - s) * Real.log (p.1 : Real) =
      t * Real.log (p.1 : Real) - s * Real.log (p.1 : Real) by ring,
    show (t + s) * Real.log (p.1 : Real) =
      t * Real.log (p.1 : Real) + s * Real.log (p.1 : Real) by ring,
    Real.cos_sub, Real.cos_add]
  ring




theorem exists_harperScheduledPostCommonRange_correlation_le_constant :
    ∃ D > 0, ∃ J : Nat,
      ∀ q start n y : Nat, J + (q + 1) ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
                harperSubsetCorrelation y
                    (Problem520.harperScheduledPrimeRangeFrom y start n)
                    t s ≤ D := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, hcum⟩ :=
    Problem520.exists_harperScheduledDyadicCumulativeErrorBounds
  let Ttheta : Real :=
    ∑' j : Nat, Problem520.harperScheduledThetaEnvelope c C j
  let Tsquare : Real :=
    ∑' j : Nat, Problem520.harperScheduledSquareEnvelope j
  let K : Real := 4 * (8 + 7 * Ttheta) + 12 * Tsquare
  refine ⟨Real.exp K, Real.exp_pos K, J, ?_⟩
  intro q start n y hstart hy t ht s hs hsep
  let udiff : Real := (t - s) / 2
  let usum : Real := (t + s) / 2
  have hdiffLower : (1 / 2 : Real) ^ ((q + 1) + 1) < |udiff| := by
    calc
      (1 / 2 : Real) ^ ((q + 1) + 1) =
          (1 / 2 : Real) ^ (q + 1) / 2 := by
            rw [pow_succ]
            ring
      _ < |t - s| / 2 := div_lt_div_of_pos_right hsep (by norm_num)
      _ = |udiff| := by
        dsimp only [udiff]
        rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
  have hdiffUpper : |udiff| ≤ 1 := by
    rcases ht with ⟨htl, htu⟩
    rcases hs with ⟨hsl, hsu⟩
    have habs : |t - s| ≤ 1 / 6 := by
      rw [abs_le]
      constructor <;> linarith
    dsimp only [udiff]
    rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
    linarith
  have hsumLower : (1 / 2 : Real) ^ (1 + 1) < |usum| := by
    have husumPos : 0 < usum := by
      dsimp only [usum]
      rcases ht with ⟨htl, _htu⟩
      rcases hs with ⟨hsl, _hsu⟩
      linarith
    rw [abs_of_pos husumPos]
    dsimp only [usum]
    norm_num
    rcases ht with ⟨htl, _htu⟩
    rcases hs with ⟨hsl, _hsu⟩
    linarith
  have hsumUpper : |usum| ≤ 1 := by
    have husumNonneg : 0 ≤ usum := by
      dsimp only [usum]
      rcases ht with ⟨htl, _htu⟩
      rcases hs with ⟨hsl, _hsu⟩
      linarith
    rw [abs_of_nonneg husumNonneg]
    dsimp only [usum]
    rcases ht with ⟨_htl, htu⟩
    rcases hs with ⟨_hsl, hsu⟩
    linarith
  have hdiff := hcum (q + 1) start n y hstart hy
    (fun _ : Fin n ↦ udiff) (fun _ : Fin n ↦ udiff)
    (fun _ ↦ hdiffLower) (fun _ ↦ hdiffUpper) (fun _ ↦ by simp)
  have hstartSum : J + 1 ≤ start := by omega
  have hsum := hcum 1 start n y hstartSum hy
    (fun _ : Fin n ↦ usum) (fun _ : Fin n ↦ usum)
    (fun _ ↦ hsumLower) (fun _ ↦ hsumUpper) (fun _ ↦ by simp)
  have hdiffTail :=
    Problem520.harperScheduledDyadicOscillationTail_le hc hC.le
      (show q + 1 ≤ start by omega)
  have hsumTail :=
    Problem520.harperScheduledDyadicOscillationTail_le hc hC.le
      (show 1 ≤ start by omega)
  have hsquareTail := Problem520.harperScheduledErrorTail_le_tsum
    Problem520.harperScheduledSquareEnvelope_nonneg
    Problem520.summable_harperScheduledSquareEnvelope start
  have hOd :
      ∑ i : Fin n,
          Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t - s) ≤ 8 + 7 * Ttheta := by
    calc
      _ ≤ ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t - s)| :=
        Finset.sum_le_sum fun i _hi ↦ le_abs_self _
      _ = ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (2 * udiff)| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show t - s = 2 * udiff by dsimp only [udiff]; ring]
      _ ≤ Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledDyadicOscillationEnvelope
            (q + 1) c C) start := hdiff.2.1
      _ ≤ 8 + 7 * Ttheta := by simpa only [Ttheta] using hdiffTail
  have hOs :
      ∑ i : Fin n,
          Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t + s) ≤ 8 + 7 * Ttheta := by
    calc
      _ ≤ ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t + s)| :=
        Finset.sum_le_sum fun i _hi ↦ le_abs_self _
      _ = ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (2 * usum)| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show t + s = 2 * usum by dsimp only [usum]; ring]
      _ ≤ Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledDyadicOscillationEnvelope 1 c C)
            start := hsum.2.1
      _ ≤ 8 + 7 * Ttheta := by simpa only [Ttheta] using hsumTail
  have hQ :
      (∑ i : Fin n,
        Problem520.harperScheduledSquareMass y (start + (i : Nat))) ≤
          Tsquare := hdiff.2.2.trans (by
            simpa only [Tsquare] using hsquareTail)
  have hlog := log_harperSubsetCorrelation_le y
    (Problem520.harperScheduledPrimeRangeFrom y start n) t s
  rw [Finset.sum_add_distrib,
    sum_harperScheduled_cross_eq_oscillation] at hlog
  have hQset :
      (∑ x ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
          12 * (x.1 : Real)⁻¹ ^ (2 : Nat)) =
        12 * ∑ i : Fin n,
          Problem520.harperScheduledSquareMass y (start + (i : Nat)) := by
    calc
      _ = 12 * (∑ x ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
          (x.1 : Real)⁻¹ ^ (2 : Nat)) := by rw [Finset.mul_sum]
      _ = _ := by rw [sum_harperScheduledSquareMass_eq_rangeFrom]
  rw [hQset] at hlog
  have hlogK : Real.log (harperSubsetCorrelation y
      (Problem520.harperScheduledPrimeRangeFrom y start n) t s) ≤ K := by
    dsimp only [K]
    nlinarith
  rw [← Real.exp_log (harperSubsetCorrelation_pos y
    (Problem520.harperScheduledPrimeRangeFrom y start n) t s)]
  exact Real.exp_le_exp.mpr hlogK




theorem exists_harperScheduledRange_correlation_le_four_pow :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 <= start ->
        Problem520.harperBlockEndpoint (start + n) <= y ->
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              harperSubsetCorrelation y
                  (Problem520.harperScheduledPrimeRangeFrom y start n)
                  t s <=
                B * (4 : Real) ^ n := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, hbound⟩ :=
    Problem520.exists_harperScheduledDyadicCumulativeErrorBounds
  let Erec : Real :=
    ∑' j : Nat, Problem520.harperScheduledReciprocalEnvelope c₀ C₀ j
  let Eosc : Real :=
    ∑' j : Nat,
      Problem520.harperScheduledDyadicOscillationEnvelope 1 c C j
  let Esq : Real :=
    ∑' j : Nat, Problem520.harperScheduledSquareEnvelope j
  let K : Real := 2 * Erec + 2 * Eosc + 12 * Esq
  refine ⟨Real.exp K, Real.exp_pos K, J, ?_⟩
  intro start n y hstart hy t ht s hs
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let T : Real := ∑ i : Fin n,
    Problem520.harperScheduledReciprocalMass y (start + (i : Nat))
  let Ot : Real := ∑ i : Fin n,
    Problem520.harperScheduledOscillationMass y (start + (i : Nat)) (2 * t)
  let Os : Real := ∑ i : Fin n,
    Problem520.harperScheduledOscillationMass y (start + (i : Nat)) (2 * s)
  let Q : Real := ∑ i : Fin n,
    Problem520.harperScheduledSquareMass y (start + (i : Nat))
  have htBounds : (1 / 4 : Real) < |t| ∧ |t| <= 1 := by
    change (1 / 3 : Real) <= t ∧ t <= 1 / 2 at ht
    have ht0 : 0 <= t := by linarith
    rw [abs_of_nonneg ht0]
    constructor <;> linarith
  have hsBounds : (1 / 4 : Real) < |s| ∧ |s| <= 1 := by
    change (1 / 3 : Real) <= s ∧ s <= 1 / 2 at hs
    have hs0 : 0 <= s := by linarith
    rw [abs_of_nonneg hs0]
    constructor <;> linarith
  have htRaw := hbound 1 start n y hstart hy
    (fun _i : Fin n => t) (fun _i : Fin n => t)
    (fun _i => by norm_num; exact htBounds.1)
    (fun _i => htBounds.2) (fun _i => by simp)
  have hsRaw := hbound 1 start n y hstart hy
    (fun _i : Fin n => s) (fun _i : Fin n => s)
    (fun _i => by norm_num; exact hsBounds.1)
    (fun _i => hsBounds.2) (fun _i => by simp)
  have hrecTail :
      Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledReciprocalEnvelope c₀ C₀) start <=
        Erec := by
    exact Problem520.harperScheduledErrorTail_le_tsum
      (Problem520.harperScheduledReciprocalEnvelope_nonneg hC₀.le)
      (Problem520.summable_harperScheduledReciprocalEnvelope hc₀ hC₀.le)
      start
  have hoscTail :
      Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledDyadicOscillationEnvelope 1 c C) start <=
        Eosc := by
    exact Problem520.harperScheduledErrorTail_le_tsum
      (Problem520.harperScheduledDyadicOscillationEnvelope_nonneg 1 hC.le)
      (Problem520.summable_harperScheduledDyadicOscillationEnvelope
        1 hc hC.le) start
  have hsqTail :
      Problem520.harperScheduledErrorTail
          Problem520.harperScheduledSquareEnvelope start <= Esq := by
    exact Problem520.harperScheduledErrorTail_le_tsum
      Problem520.harperScheduledSquareEnvelope_nonneg
      Problem520.summable_harperScheduledSquareEnvelope start
  have hT : T <= (n : Real) * Real.log 2 + Erec := by
    have h := le_of_abs_le htRaw.1
    dsimp only [T]
    linarith
  have hOt : Ot <= Eosc := by
    have habsSum : |Ot| <= ∑ i : Fin n,
        |Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (2 * t)| := by
      dsimp only [Ot]
      exact Finset.abs_sum_le_sum_abs _ _
    exact (le_abs_self Ot).trans
      (habsSum.trans (htRaw.2.1.trans hoscTail))
  have hOs : Os <= Eosc := by
    have habsSum : |Os| <= ∑ i : Fin n,
        |Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (2 * s)| := by
      dsimp only [Os]
      exact Finset.abs_sum_le_sum_abs _ _
    exact (le_abs_self Os).trans
      (habsSum.trans (hsRaw.2.1.trans hoscTail))
  have hQ : Q <= Esq := by
    exact htRaw.2.2.trans hsqTail
  have hlog : Real.log (harperSubsetCorrelation y S t s) <=
      2 * (n : Real) * Real.log 2 + K := by
    have hbase := log_harperSubsetCorrelation_le_diagonalCosineSq
      y S t s
    rw [sum_harperSubset_cos_sq_div y S t,
      sum_harperSubset_cos_sq_div y S s] at hbase
    have hTset : (∑ p ∈ S, (p.1 : Real)⁻¹) = T := by
      simpa only [S, T] using
        sum_inv_harperScheduledPrimeRangeFrom_eq y start n
    have hOtset :
        (∑ p ∈ S,
          Real.cos ((2 * t) * Real.log (p.1 : Real)) /
            (p.1 : Real)) = Ot := by
      symm
      simpa only [S, Ot] using
        sum_harperScheduledOscillationMass_eq_rangeFrom y start n (2 * t)
    have hOsset :
        (∑ p ∈ S,
          Real.cos ((2 * s) * Real.log (p.1 : Real)) /
            (p.1 : Real)) = Os := by
      symm
      simpa only [S, Os] using
        sum_harperScheduledOscillationMass_eq_rangeFrom y start n (2 * s)
    have hQset : (∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat)) = Q := by
      symm
      simpa only [S, Q] using
        sum_harperScheduledSquareMass_eq_rangeFrom y start n
    rw [hTset, hOtset, hOsset, hQset] at hbase
    dsimp only [K]
    linarith
  rw [← Real.exp_log (harperSubsetCorrelation_pos y S t s)]
  calc
    Real.exp (Real.log (harperSubsetCorrelation y S t s)) <=
        Real.exp (2 * (n : Real) * Real.log 2 + K) :=
      Real.exp_le_exp.mpr hlog
    _ = Real.exp K * (4 : Real) ^ n := by
      rw [show 2 * (n : Real) * Real.log 2 =
          (n : Real) * (2 * Real.log 2) by ring,
        Real.exp_add, Real.exp_nat_mul,
        show Real.exp (2 * Real.log 2) = (4 : Real) by
          rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring,
            Real.exp_add, Real.exp_log (by norm_num : (0 : Real) < 2)]
          norm_num]
      ring




def harperScheduledPrimePrefix (y start : Nat) :
    Finset (Problem520.HarperPrimeIndex y) :=
  Problem520.harperPrimeCoordinates y
    (fun p => p <= Problem520.harperBlockEndpoint start)

@[simp] theorem mem_harperScheduledPrimePrefix
    {y start : Nat} (p : Problem520.HarperPrimeIndex y) :
    p ∈ harperScheduledPrimePrefix y start ↔
      p.1 <= Problem520.harperBlockEndpoint start := by
  simp [harperScheduledPrimePrefix]



theorem harperScheduledPrimeRangeFrom_compl_eq_prefix_of_endpoint_eq
    {y start n : Nat}
    (hy : Problem520.harperBlockEndpoint (start + n) = y) :
    (Problem520.harperScheduledPrimeRangeFrom y start n)ᶜ =
      harperScheduledPrimePrefix y start := by
  ext p
  have hpY : p.1 <= y := by
    have hp := Nat.mem_primesBelow.mp p.property
    omega
  simp only [Finset.mem_compl,
    Problem520.mem_harperScheduledPrimeRangeFrom,
    mem_harperScheduledPrimePrefix]
  rw [hy]
  omega



theorem harperScheduledPrimeRangeFrom_compl_eq_prefix_union_tail
    {y start r n : Nat} (hrn : r ≤ n)
    (hy : Problem520.harperBlockEndpoint (start + n) = y) :
    (Problem520.harperScheduledPrimeRangeFrom y start r)ᶜ =
      harperScheduledPrimePrefix y start ∪
        Problem520.harperScheduledPrimeRangeFrom y (start + r) (n - r) := by
  ext p
  have hpY : p.1 ≤ y := by
    have hp := Nat.mem_primesBelow.mp p.property
    omega
  simp only [Finset.mem_compl, Finset.mem_union,
    Problem520.mem_harperScheduledPrimeRangeFrom,
    mem_harperScheduledPrimePrefix]
  rw [show start + r + (n - r) = start + n by omega, hy]
  omega



theorem harperScheduledPrimePrefix_eq_union_rangeFrom
    {y J start : Nat} (hJ : J <= start) :
    harperScheduledPrimePrefix y start =
      harperScheduledPrimePrefix y J ∪
        Problem520.harperScheduledPrimeRangeFrom y J (start - J) := by
  have hendpoint : Problem520.harperBlockEndpoint J <=
      Problem520.harperBlockEndpoint start :=
    Problem520.monotone_harperBlockEndpoint hJ
  ext p
  simp only [mem_harperScheduledPrimePrefix, Finset.mem_union,
    Problem520.mem_harperScheduledPrimeRangeFrom]
  rw [show J + (start - J) = start by omega]
  omega

theorem disjoint_harperScheduledPrimePrefix_rangeFrom
    (y J n : Nat) :
    Disjoint (harperScheduledPrimePrefix y J)
      (Problem520.harperScheduledPrimeRangeFrom y J n) := by
  rw [Finset.disjoint_left]
  intro p hpPrefix hpRange
  have hpUpper := (mem_harperScheduledPrimePrefix p).mp hpPrefix
  have hpLower :=
    (Problem520.mem_harperScheduledPrimeRangeFrom p).mp hpRange |>.1
  omega


theorem harperSubsetCorrelation_union
    (y : Nat) {S T : Finset (Problem520.HarperPrimeIndex y)}
    (hdis : Disjoint S T) (t s : Real) :
    harperSubsetCorrelation y (S ∪ T) t s =
      harperSubsetCorrelation y S t s *
        harperSubsetCorrelation y T t s := by
  unfold harperSubsetCorrelation
  exact Finset.prod_union hdis



theorem harperScheduledPrimePrefix_correlation_le_exp_card
    (y start : Nat) (t s : Real) :
    harperSubsetCorrelation y (harperScheduledPrimePrefix y start) t s <=
      Real.exp
        (16 * ((Problem520.harperBlockEndpoint start + 1 : Nat) : Real)) := by
  let P := harperScheduledPrimePrefix y start
  let e : Problem520.HarperPrimeIndex y ↪ Nat :=
    ⟨fun p => p.1, fun _ _ h => Subtype.ext h⟩
  have hcard : P.card <= Problem520.harperBlockEndpoint start + 1 := by
    have hsubset : P.map e ⊆
        Finset.range (Problem520.harperBlockEndpoint start + 1) := by
      intro q hq
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_map.mp hq
      have hp := (mem_harperScheduledPrimePrefix p).mp hpP
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
    have := Finset.card_le_card hsubset
    simpa only [Finset.card_map, Finset.card_range] using this
  have hterm : ∀ p ∈ P,
      4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat) <= 16 := by
    intro p hpP
    have hpPrime := Nat.prime_of_mem_primesBelow p.property
    have hpTwo : (2 : Real) <= p.1 := by exact_mod_cast hpPrime.two_le
    have hinv0 : (0 : Real) <= (p.1 : Real)⁻¹ := by positivity
    have hinv1 : (p.1 : Real)⁻¹ <= 1 := by
      exact (inv_le_one₀ (by positivity)).2 (by linarith)
    have hct : |Real.cos (t * Real.log (p.1 : Real))| <= 1 :=
      Real.abs_cos_le_one _
    have hcs : |Real.cos (s * Real.log (p.1 : Real))| <= 1 :=
      Real.abs_cos_le_one _
    have hprod : Real.cos (t * Real.log (p.1 : Real)) *
        Real.cos (s * Real.log (p.1 : Real)) <= 1 := by
      calc
        Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) <=
          |Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real))| := le_abs_self _
        _ = |Real.cos (t * Real.log (p.1 : Real))| *
            |Real.cos (s * Real.log (p.1 : Real))| := abs_mul _ _
        _ <= 1 * 1 := mul_le_mul hct hcs (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hlinear : 4 *
        (Real.cos (t * Real.log (p.1 : Real)) *
          Real.cos (s * Real.log (p.1 : Real))) *
          (p.1 : Real)⁻¹ <= 4 := by
      calc
        4 * (Real.cos (t * Real.log (p.1 : Real)) *
              Real.cos (s * Real.log (p.1 : Real))) *
            (p.1 : Real)⁻¹ <=
          4 * 1 * (p.1 : Real)⁻¹ := by gcongr
        _ <= 4 * 1 * 1 := by gcongr
        _ = 4 := by norm_num
    have hsquare : 12 * (p.1 : Real)⁻¹ ^ (2 : Nat) <= 12 := by
      nlinarith [sq_nonneg ((p.1 : Real)⁻¹),
        mul_self_le_mul_self (by positivity : (0 : Real) <= (p.1 : Real)⁻¹)
          hinv1]
    nlinarith
  have hlog : Real.log (harperSubsetCorrelation y P t s) <=
      16 * ((Problem520.harperBlockEndpoint start + 1 : Nat) : Real) := by
    calc
      Real.log (harperSubsetCorrelation y P t s) <=
          ∑ p ∈ P,
            (4 * Real.cos (t * Real.log (p.1 : Real)) *
                Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
              12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) :=
        log_harperSubsetCorrelation_le y P t s
      _ <= ∑ _p ∈ P, (16 : Real) := Finset.sum_le_sum hterm
      _ = 16 * (P.card : Real) := by simp [mul_comm]
      _ <= 16 * ((Problem520.harperBlockEndpoint start + 1 : Nat) : Real) := by
        gcongr
  rw [← Real.exp_log (harperSubsetCorrelation_pos y P t s)]
  exact Real.exp_le_exp.mpr hlog




theorem exists_harperScheduledPrimePrefix_correlation_le_four_pow :
    ∃ D > 0, ∃ J₀ : Nat, ∀ start y : Nat, J₀ <= start ->
      Problem520.harperBlockEndpoint start <= y ->
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            harperSubsetCorrelation y
                (harperScheduledPrimePrefix y start) t s <=
              D * (4 : Real) ^ start := by
  obtain ⟨B, hB, J, hrange⟩ :=
    exists_harperScheduledRange_correlation_le_four_pow
  let J₀ : Nat := J + 1
  let D : Real :=
    Real.exp
      (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) * B
  refine ⟨D, mul_pos (Real.exp_pos _) hB, J₀, ?_⟩
  intro start y hstart hy t ht s hs
  let P₀ := harperScheduledPrimePrefix y J₀
  let R := Problem520.harperScheduledPrimeRangeFrom y J₀ (start - J₀)
  have hsplit : harperScheduledPrimePrefix y start = P₀ ∪ R := by
    simpa only [P₀, R] using
      harperScheduledPrimePrefix_eq_union_rangeFrom (y := y) hstart
  have hdis : Disjoint P₀ R := by
    simpa only [P₀, R] using
      disjoint_harperScheduledPrimePrefix_rangeFrom y J₀ (start - J₀)
  have hendpoint : Problem520.harperBlockEndpoint (J₀ + (start - J₀)) <= y := by
    simpa only [show J₀ + (start - J₀) = start by omega] using hy
  have hinitial : harperSubsetCorrelation y P₀ t s <=
      Real.exp
        (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) := by
    simpa only [P₀] using
      harperScheduledPrimePrefix_correlation_le_exp_card y J₀ t s
  have hlate : harperSubsetCorrelation y R t s <=
      B * (4 : Real) ^ (start - J₀) := by
    simpa only [R] using
      hrange J₀ (start - J₀) y (by simp [J₀]) hendpoint t ht s hs
  rw [hsplit, harperSubsetCorrelation_union y hdis]
  calc
    harperSubsetCorrelation y P₀ t s *
        harperSubsetCorrelation y R t s <=
      Real.exp
          (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
        (B * (4 : Real) ^ (start - J₀)) := by
          exact mul_le_mul hinitial hlate
            (harperSubsetCorrelation_pos y R t s).le (by positivity)
    _ <= D * (4 : Real) ^ start := by
      dsimp only [D]
      have hpow : (4 : Real) ^ (start - J₀) <= (4 : Real) ^ start := by
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le start J₀)
      calc
        Real.exp
              (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
            (B * (4 : Real) ^ (start - J₀)) =
          (Real.exp
              (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
            B) * (4 : Real) ^ (start - J₀) := by ring
        _ <= (Real.exp
              (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
            B) * (4 : Real) ^ start :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.exp_pos _).le hB.le)





theorem exists_harperScheduledPrefixComplement_shell_le_four_pow_start :
    ∃ D > 0, ∃ J : Nat,
      ∀ q start r n y : Nat, J ≤ start → r ≤ n →
        J + (q + 1) ≤ start + r →
        Problem520.harperBlockEndpoint (start + n) = y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
                harperSubsetCorrelation y
                    (Problem520.harperScheduledPrimeRangeFrom y start r)ᶜ
                    t s ≤ D * (4 : Real) ^ start := by
  obtain ⟨D₀, hD₀, J₀, hprefix⟩ :=
    exists_harperScheduledPrimePrefix_correlation_le_four_pow
  obtain ⟨D₁, hD₁, J₁, htail⟩ :=
    exists_harperScheduledPostCommonRange_correlation_le_constant
  let D : Real := D₀ * D₁
  let J : Nat := max J₀ J₁
  refine ⟨D, mul_pos hD₀ hD₁, J, ?_⟩
  intro q start r n y hstart hrn hcoh hy t ht s hs hsep
  have hstart₀ : J₀ ≤ start := (le_max_left J₀ J₁).trans hstart
  have hstart₁ : J₁ + (q + 1) ≤ start + r := by
    have hJ₁ : J₁ ≤ J := le_max_right J₀ J₁
    omega
  have hstartEndpoint : Problem520.harperBlockEndpoint start ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (show start ≤ start + n by omega)).trans_eq hy
  have htailEndpoint :
      Problem520.harperBlockEndpoint (start + r + (n - r)) ≤ y := by
    simpa only [show start + r + (n - r) = start + n by omega] using hy.le
  have hpref := hprefix start y hstart₀ hstartEndpoint t ht s hs
  have hlate := htail q (start + r) (n - r) y hstart₁
    htailEndpoint t ht s hs hsep
  have hdis : Disjoint (harperScheduledPrimePrefix y start)
      (Problem520.harperScheduledPrimeRangeFrom y (start + r) (n - r)) := by
    rw [Finset.disjoint_left]
    intro p hpPrefix hpTail
    have hpUpper := (mem_harperScheduledPrimePrefix p).mp hpPrefix
    have hpLower :=
      (Problem520.mem_harperScheduledPrimeRangeFrom p).mp hpTail |>.1
    have hendpointMono : Problem520.harperBlockEndpoint start ≤
        Problem520.harperBlockEndpoint (start + r) :=
      Problem520.monotone_harperBlockEndpoint (by omega)
    omega
  rw [harperScheduledPrimeRangeFrom_compl_eq_prefix_union_tail hrn hy,
    harperSubsetCorrelation_union y hdis]
  calc
    harperSubsetCorrelation y (harperScheduledPrimePrefix y start) t s *
        harperSubsetCorrelation y
          (Problem520.harperScheduledPrimeRangeFrom y (start + r) (n - r))
          t s ≤
      (D₀ * (4 : Real) ^ start) * D₁ :=
        mul_le_mul hpref hlate
          (harperSubsetCorrelation_pos y _ t s).le (by positivity)
    _ = D * (4 : Real) ^ start := by
      dsimp only [D]
      ring



theorem exists_harperTerminal_complementCorrelation_le_four_pow :
    ∃ D > 0, ∃ J₀ : Nat, ∀ start n y : Nat, J₀ <= start ->
      Problem520.harperBlockEndpoint (start + n) = y ->
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            harperSubsetCorrelation y
                (Problem520.harperScheduledPrimeRangeFrom y start n)ᶜ t s <=
              D * (4 : Real) ^ start := by
  obtain ⟨D, hD, J₀, hprefix⟩ :=
    exists_harperScheduledPrimePrefix_correlation_le_four_pow
  refine ⟨D, hD, J₀, ?_⟩
  intro start n y hstart hy t ht s hs
  rw [harperScheduledPrimeRangeFrom_compl_eq_prefix_of_endpoint_eq hy]
  have hendpoint : Problem520.harperBlockEndpoint start <= y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans_eq hy
  exact hprefix start y hstart hendpoint t ht s hs



theorem
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq :
    ∃ C > 0, ∃ J₀ : Nat, ∀ start n y : Nat, J₀ <= start ->
      0 < n -> Problem520.harperBlockEndpoint (start + n) = y ->
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            harperTwoHeightCorrelation y t s *
                (harperTwoHeightCubeLaw y t s).real
                  (harperTerminalCappedCentralLowerBallotCubeEvent
                      y start n t ∩
                    harperTerminalCappedCentralLowerBallotCubeEvent
                      y start n s) <=
              C * (2 : Real) ^ n * (n : Real)⁻¹ *
                (n : Real)⁻¹ * (n : Real)⁻¹ *
                (n : Real)⁻¹ * (4 : Real) ^ start := by
  obtain ⟨B, hB, Jballot, hballot⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_div_compl
  obtain ⟨D, hD, Jcorr, hcorr⟩ :=
    exists_harperTerminal_complementCorrelation_le_four_pow
  let C : Real := B * D
  let J₀ : Nat := max (Jballot + 1) Jcorr
  refine ⟨C, mul_pos hB hD, J₀, ?_⟩
  intro start n y hstart hn hy t ht s hs
  have hstartBallot : Jballot + 1 <= start :=
    (le_max_left _ _).trans hstart
  have hstartCorr : Jcorr <= start :=
    (le_max_right _ _).trans hstart
  have hloc := hballot start n y hstartBallot hn hy.le t ht s hs
  have hcomp := hcorr start n y hstartCorr hy t ht s hs
  calc
    harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harperTerminalCappedCentralLowerBallotCubeEvent y start n t ∩
              harperTerminalCappedCentralLowerBallotCubeEvent y start n s) <=
        B * (2 : Real) ^ n * (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          harperSubsetCorrelation y
            (Problem520.harperScheduledPrimeRangeFrom y start n)ᶜ t s := hloc
    _ <= B * (2 : Real) ^ n * (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          (D * (4 : Real) ^ start) := by
      exact mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = C * (2 : Real) ^ n * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (4 : Real) ^ start := by
      dsimp only [C]
      ring




theorem
    exists_harperTerminalCapped_correlation_probability_le_powTwo_div_of_guard :
    ∃ C > 0, ∃ J₀ : Nat, ∀ start n y : Nat, J₀ <= start ->
      0 < n -> Problem520.harperBlockEndpoint (start + n) = y ->
        ∀ G : Real, 0 <= G -> (4 : Real) ^ start <= G * (n : Real) ->
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              harperTwoHeightCorrelation y t s *
                  (harperTwoHeightCubeLaw y t s).real
                    (harperTerminalCappedCentralLowerBallotCubeEvent
                        y start n t ∩
                      harperTerminalCappedCentralLowerBallotCubeEvent
                        y start n s) <=
                (C * G) * (2 : Real) ^ n * (n : Real)⁻¹ := by
  obtain ⟨C, hC, J₀, hmain⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq
  refine ⟨C, hC, J₀, ?_⟩
  intro start n y hstart hn hy G hG hguard t ht s hs
  have hbase := hmain start n y hstart hn hy t ht s hs
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  calc
    harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harperTerminalCappedCentralLowerBallotCubeEvent y start n t ∩
              harperTerminalCappedCentralLowerBallotCubeEvent y start n s) <=
        C * (2 : Real) ^ n * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (4 : Real) ^ start := hbase
    _ <= C * (2 : Real) ^ n * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (G * (n : Real)) := by
      exact mul_le_mul_of_nonneg_left hguard (by positivity)
    _ = (C * G) * (2 : Real) ^ n * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ := by
      field_simp
    _ <= (C * G) * (2 : Real) ^ n * (n : Real)⁻¹ := by
      have hnOne : (1 : Real) <= (n : Real) := by exact_mod_cast hn
      have hinvLe : (n : Real)⁻¹ <= 1 :=
        (inv_le_one₀ hnR).2 hnOne
      calc
        (C * G) * (2 : Real) ^ n * (n : Real)⁻¹ *
              (n : Real)⁻¹ * (n : Real)⁻¹ <=
            (C * G) * (2 : Real) ^ n * (n : Real)⁻¹ * 1 * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hinvLe (by positivity))
            hinvLe (inv_nonneg.mpr hnR.le) (by positivity)
        _ = (C * G) * (2 : Real) ^ n * (n : Real)⁻¹ := by ring





def harperTerminalGuardStart (J n : Nat) : Nat :=
  J + Nat.clog 4 n


theorem pow_clog_four_le_four_mul
    {n : Nat} (hn : 0 < n) :
    4 ^ Nat.clog 4 n <= 4 * n := by
  by_cases hnOne : n <= 1
  · have hnEq : n = 1 := by omega
    subst n
    norm_num
  · have hnTwo : 1 < n := lt_of_not_ge hnOne
    have hclog : 0 < Nat.clog 4 n :=
      Nat.clog_pos (by norm_num) hnTwo
    have hpred : 4 ^ (Nat.clog 4 n).pred < n :=
      Nat.pow_pred_clog_lt_self 4 hnTwo
    rw [← Nat.succ_pred_eq_of_pos hclog, pow_succ]
    omega



theorem four_pow_harperTerminalGuardStart_le
    (J : Nat) {n : Nat} (hn : 0 < n) :
    (4 : Real) ^ harperTerminalGuardStart J n <=
      (4 : Real) ^ (J + 1) * (n : Real) := by
  have hclogNat := pow_clog_four_le_four_mul hn
  have hclogReal : (4 : Real) ^ Nat.clog 4 n <= 4 * (n : Real) := by
    exact_mod_cast hclogNat
  unfold harperTerminalGuardStart
  rw [pow_add, pow_succ]
  nlinarith [show 0 <= (4 : Real) ^ J by positivity]




theorem harperTerminalGuardStart_gaussian_box_budget
    {J n : Nat} (hJ : 12 <= J) (hn : 0 < n) :
    64 * (1 / 2 : Real) ^ harperTerminalGuardStart J n <=
      (1 / 4 : Real) *
        (Real.exp (-2) / Real.sqrt (n : Real)) := by
  let k := Nat.clog 4 n
  have hnpowNat : n <= 4 ^ k := by
    dsimp only [k]
    exact Nat.le_pow_clog (by norm_num) n
  have hnpowReal : (n : Real) <= (4 : Real) ^ k := by
    exact_mod_cast hnpowNat
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hsqrtPos : 0 < Real.sqrt (n : Real) := Real.sqrt_pos.2 hnR
  have htwoPowPos : 0 < (2 : Real) ^ k := by positivity
  have hsq : ((2 : Real) ^ k) ^ (2 : Nat) = (4 : Real) ^ k := by
    calc
      ((2 : Real) ^ k) ^ (2 : Nat) =
          (2 : Real) ^ (k * 2) := (pow_mul _ k 2).symm
      _ = (2 : Real) ^ (2 * k) := by rw [Nat.mul_comm]
      _ = ((2 : Real) ^ (2 : Nat)) ^ k := pow_mul _ 2 k
      _ = (4 : Real) ^ k := by norm_num
  have hsqrt : Real.sqrt (n : Real) <= (2 : Real) ^ k := by
    rw [Real.sqrt_le_iff]
    exact ⟨htwoPowPos.le, by simpa only [hsq] using hnpowReal⟩
  have hinv : (1 / 2 : Real) ^ k <=
      1 / Real.sqrt (n : Real) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hsqrtPos hsqrt
  have hfixed : (1 / 2 : Real) ^ J <= (1 / 2 : Real) ^ 12 := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
  have hcoeff : 64 * (1 / 2 : Real) ^ J <= 1 / 64 := by
    calc
      64 * (1 / 2 : Real) ^ J <= 64 * (1 / 2 : Real) ^ 12 := by gcongr
      _ = 1 / 64 := by norm_num
  have hexpCoeff : (1 / 64 : Real) <=
      (1 / 4 : Real) * Real.exp (-2) := by
    have h := one_ninth_le_exp_neg_two
    nlinarith
  unfold harperTerminalGuardStart
  rw [pow_add]
  calc
    64 * ((1 / 2 : Real) ^ J * (1 / 2 : Real) ^ k) =
        (64 * (1 / 2 : Real) ^ J) * (1 / 2 : Real) ^ k := by ring
    _ <= (1 / 64 : Real) * (1 / Real.sqrt (n : Real)) := by
      exact mul_le_mul hcoeff hinv (by positivity) (by positivity)
    _ <= ((1 / 4 : Real) * Real.exp (-2)) *
        (1 / Real.sqrt (n : Real)) := by
      exact mul_le_mul_of_nonneg_right hexpCoeff (by positivity)
    _ = (1 / 4 : Real) *
        (Real.exp (-2) / Real.sqrt (n : Real)) := by ring





theorem
    exists_harperTerminalGuarded_oneHeight_lower :
    ∃ J m₀ : Nat, ∀ m : Nat, m₀ <= m ->
      let n := m + m
      let start := harperTerminalGuardStart J n
      let y := Problem520.harperBlockEndpoint (start + n)
      ∀ t ∈ harperLowerVerticalBand,
        (3 / 16 : Real) *
            (Real.exp (-2) / Real.sqrt (n : Real)) <=
          (Problem520.harperTiltedCubeLaw y t).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
              y start n t) := by
  obtain ⟨Jballot, m₀, hballot⟩ :=
    exists_eventually_three_sixteenths_mul_exp_neg_two_div_sqrt_le_harperTiltedCubeLaw_terminalCappedBallot
  let J : Nat := max 12 (Jballot + 1)
  refine ⟨J, max 1 m₀, ?_⟩
  intro m hm
  dsimp only
  let n : Nat := m + m
  let start : Nat := harperTerminalGuardStart J n
  let y : Nat := Problem520.harperBlockEndpoint (start + n)
  have hm₀ : m₀ <= m := (le_max_right 1 m₀).trans hm
  have hmpos : 0 < m := by
    have : 1 <= m := (le_max_left 1 m₀).trans hm
    omega
  have hnpos : 0 < n := by dsimp only [n]; omega
  have hJ12 : 12 <= J := le_max_left _ _
  have hJballot : Jballot + 1 <= J := le_max_right _ _
  have hstart : Jballot + 1 <= start := by
    exact hJballot.trans (Nat.le_add_right J (Nat.clog 4 n))
  have hbudget : 64 * (1 / 2 : Real) ^ start <=
      (1 / 4 : Real) *
        (Real.exp (-2) / Real.sqrt (n : Real)) := by
    simpa only [start] using
      harperTerminalGuardStart_gaussian_box_budget hJ12 hnpos
  intro t ht
  have ht' : (1 / 3 : Real) <= t ∧ t <= 1 / 2 := ht
  have ht0 : 0 <= t := by linarith
  have htLower : (1 / 2 : Real) ^ (1 + 1) < |t| := by
    rw [abs_of_nonneg ht0]
    norm_num
    linarith
  have htUpper : |t| <= (1 / 2 : Real) ^ 1 := by
    rw [abs_of_nonneg ht0]
    norm_num
    exact ht'.2
  have h := hballot 1 start hstart m hm₀ y (by rfl) t
    htLower htUpper
  simpa only [n, start, y] using h hbudget



theorem
    exists_harperTerminalGuarded_twoHeight_upper :
    ∃ C > 0, ∃ J : Nat, ∀ n : Nat, 0 < n ->
      let start := harperTerminalGuardStart J n
      let y := Problem520.harperBlockEndpoint (start + n)
      ∀ t ∈ harperLowerVerticalBand,
        ∀ s ∈ harperLowerVerticalBand,
          harperTwoHeightCorrelation y t s *
              (harperTwoHeightCubeLaw y t s).real
                (harperTerminalCappedCentralLowerBallotCubeEvent
                    y start n t ∩
                  harperTerminalCappedCentralLowerBallotCubeEvent
                    y start n s) <=
            C * (2 : Real) ^ n * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, J₀, hmain⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_div_of_guard
  let J : Nat := J₀
  let G : Real := (4 : Real) ^ (J + 1)
  let C : Real := C₀ * G
  refine ⟨C, mul_pos hC₀ (by positivity), J, ?_⟩
  intro n hn
  dsimp only
  let start := harperTerminalGuardStart J n
  let y := Problem520.harperBlockEndpoint (start + n)
  have hstart : J₀ <= start := by
    exact Nat.le_add_right J₀ (Nat.clog 4 n)
  have hguard : (4 : Real) ^ start <= G * (n : Real) := by
    simpa only [start, G] using
      four_pow_harperTerminalGuardStart_le J hn
  intro t ht s hs
  have h := hmain start n y hstart hn (by rfl) G (by positivity)
    hguard t ht s hs
  simpa only [C, start, y] using h

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperNearDiagonalStrip.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section











def harperNearDiagonalStrip (delta : Real) : Set (Real × Real) :=
  {ts | |ts.1 - ts.2| <= delta}

theorem measurableSet_harperNearDiagonalStrip (delta : Real) :
    MeasurableSet (harperNearDiagonalStrip delta) := by
  exact measurableSet_le
    ((measurable_fst.sub measurable_snd).abs) measurable_const



theorem measureReal_restrict_prod_harperNearDiagonalStrip_le
    (I : Set Real) (hI : volume I ≠ ∞)
    {delta : Real} (hdelta : 0 ≤ delta) :
    ((volume.restrict I).prod (volume.restrict I)).real
        (harperNearDiagonalStrip delta) ≤
      2 * delta * (volume.restrict I).real Set.univ := by
  let nu : Measure Real := volume.restrict I
  let strip := harperNearDiagonalStrip delta
  have hstrip : MeasurableSet strip :=
    measurableSet_harperNearDiagonalStrip delta
  have hsection (t : Real) :
      Prod.mk t ⁻¹' strip = Set.Icc (t - delta) (t + delta) := by
    ext s
    simp only [strip, harperNearDiagonalStrip, Set.mem_preimage,
      Set.mem_setOf_eq, Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨l, r⟩
      constructor <;> linarith
    · rintro ⟨l, r⟩
      constructor <;> linarith
  have hsectionMeasure (t : Real) :
      nu (Prod.mk t ⁻¹' strip) ≤ ENNReal.ofReal (2 * delta) := by
    rw [hsection]
    calc
      nu (Set.Icc (t - delta) (t + delta)) ≤
          volume (Set.Icc (t - delta) (t + delta)) :=
        Measure.restrict_le_self
          (Set.Icc (t - delta) (t + delta))
      _ = ENNReal.ofReal (2 * delta) := by
        rw [Real.volume_Icc]
        congr 1
        ring
  have hmeasure :
      nu.prod nu strip ≤ ENNReal.ofReal (2 * delta) * nu Set.univ := by
    rw [Measure.prod_apply hstrip]
    calc
      (∫⁻ t, nu (Prod.mk t ⁻¹' strip) ∂nu) ≤
          ∫⁻ _t, ENNReal.ofReal (2 * delta) ∂nu := by
        exact lintegral_mono fun t => hsectionMeasure t
      _ = ENNReal.ofReal (2 * delta) * nu Set.univ :=
        lintegral_const _
  have hnuFinite : nu Set.univ ≠ ∞ := by
    have hle : nu Set.univ ≤ volume I := by
      simp only [nu, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      exact le_rfl
    exact ne_top_of_le_ne_top hI hle
  have hrightFinite :
      ENNReal.ofReal (2 * delta) * nu Set.univ ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnuFinite
  have hleftFinite : nu.prod nu strip ≠ ∞ :=
    ne_top_of_le_ne_top hrightFinite hmeasure
  have hreal := ENNReal.toReal_le_toReal hleftFinite hrightFinite |>.mpr hmeasure
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hdelta)] at hreal
  simpa only [Measure.real, nu, strip] using hreal


def harperTerminalNearDiagonalStrip (n : Nat) : Set (Real × Real) :=
  harperNearDiagonalStrip (((2 : Real) ^ n)⁻¹)

theorem measurableSet_harperTerminalNearDiagonalStrip (n : Nat) :
    MeasurableSet (harperTerminalNearDiagonalStrip n) :=
  measurableSet_harperNearDiagonalStrip _



theorem measureReal_harperTerminalNearDiagonalStrip_le (n : Nat) :
    ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)).real
          (harperTerminalNearDiagonalStrip n) ≤
      (1 / 3 : Real) * (((2 : Real) ^ n)⁻¹) := by
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  have hbase := measureReal_restrict_prod_harperNearDiagonalStrip_le
    harperLowerVerticalBand hbandFinite
      (show 0 ≤ (((2 : Real) ^ n)⁻¹) by positivity)
  have hbandReal :
      (volume.restrict harperLowerVerticalBand).real Set.univ =
        (1 / 6 : Real) := by
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
    simp [harperLowerVerticalBand, Measure.real, Real.volume_Icc]
    norm_num
  rw [hbandReal] at hbase
  change
    ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)).real
          (harperNearDiagonalStrip (((2 : Real) ^ n)⁻¹)) ≤
      (1 / 3 : Real) * (((2 : Real) ^ n)⁻¹)
  calc
    _ ≤ 2 * (((2 : Real) ^ n)⁻¹) * (1 / 6 : Real) := hbase
    _ = (1 / 3 : Real) * (((2 : Real) ^ n)⁻¹) := by ring







theorem integral_harperTerminalNearDiagonalStrip_le_of_bound
    (n : Nat) (hn : 0 < n) (f : Real × Real → Real)
    (C : Real) (hC : 0 ≤ C)
    (hfNonneg : ∀ ts, 0 ≤ f ts)
    (hfBound : ∀ ts,
      ts.1 ∈ harperLowerVerticalBand →
      ts.2 ∈ harperLowerVerticalBand →
        f ts ≤ C * (2 : Real) ^ n * (n : Real)⁻¹) :
    (∫ ts in harperTerminalNearDiagonalStrip n, f ts
      ∂( volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)) ≤
      (C / 3) * (n : Real)⁻¹ := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let mu : Measure (Real × Real) := nu.prod nu
  let strip := harperTerminalNearDiagonalStrip n
  let M : Real := C * (2 : Real) ^ n * (n : Real)⁻¹
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hstripFinite : mu strip < ∞ := measure_lt_top mu strip
  have hnorm :
      ‖∫ ts in strip, f ts ∂mu‖ ≤ M * mu.real strip := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hstripFinite
    filter_upwards [hband] with ts hts
    intro _hstrip
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg ts)]
    exact hfBound ts hts.1 hts.2
  have hstripMeasure :
      mu.real strip ≤ (1 / 3 : Real) * (((2 : Real) ^ n)⁻¹) := by
    simpa only [mu, nu, strip] using
      measureReal_harperTerminalNearDiagonalStrip_le n
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  change (∫ ts in strip, f ts ∂mu) ≤ (C / 3) * (n : Real)⁻¹
  calc
    (∫ ts in strip, f ts ∂mu) ≤
        ‖∫ ts in strip, f ts ∂mu‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ M * mu.real strip := hnorm
    _ ≤ M * ((1 / 3 : Real) * (((2 : Real) ^ n)⁻¹)) :=
      mul_le_mul_of_nonneg_left hstripMeasure hM
    _ = (C / 3) * (n : Real)⁻¹ := by
      dsimp only [M]
      have hpow : (2 : Real) ^ n ≠ 0 := by positivity
      rw [mul_assoc C, mul_assoc C,
        show (2 : Real) ^ n * (n : Real)⁻¹ *
            ((1 / 3 : Real) * ((2 : Real) ^ n)⁻¹) =
          (1 / 3 : Real) * (n : Real)⁻¹ by
            field_simp]
      ring







theorem exists_harperTerminalGuarded_nearDiagonal_integral_le :
    ∃ C > 0, ∃ J : Nat, ∀ n : Nat, 0 < n →
      let start := harperTerminalGuardStart J n
      let y := Problem520.harperBlockEndpoint (start + n)
      (∫ ts in harperTerminalNearDiagonalStrip n,
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harperTerminalCappedCentralLowerBallotCubeEvent
                    y start n ts.1 ∩
                harperTerminalCappedCentralLowerBallotCubeEvent
                    y start n ts.2)
        ∂( volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
        C * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, J, hupper⟩ :=
    exists_harperTerminalGuarded_twoHeight_upper
  refine ⟨C₀ / 3, div_pos hC₀ (by norm_num), J, ?_⟩
  intro n hn
  dsimp only
  let start := harperTerminalGuardStart J n
  let y := Problem520.harperBlockEndpoint (start + n)
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let mu : Measure (Real × Real) := nu.prod nu
  let strip := harperTerminalNearDiagonalStrip n
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harperTerminalCappedCentralLowerBallotCubeEvent y start n ts.1 ∩
          harperTerminalCappedCentralLowerBallotCubeEvent y start n ts.2)
  let M : Real := C₀ * (2 : Real) ^ n * (n : Real)⁻¹
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hfNonneg (ts : Real × Real) : 0 ≤ f ts := by
    exact mul_nonneg (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      measureReal_nonneg
  have hfBound (ts : Real × Real)
      (ht : ts.1 ∈ harperLowerVerticalBand)
      (hs : ts.2 ∈ harperLowerVerticalBand) :
      f ts ≤ M := by
    simpa only [f, M, start, y] using
      hupper n hn ts.1 ht ts.2 hs
  have hstripFinite : mu strip < ∞ := measure_lt_top mu strip
  have hnorm :
      ‖∫ ts in strip, f ts ∂mu‖ ≤ M * mu.real strip := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hstripFinite
    filter_upwards [hband] with ts hts
    intro _hstrip
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg ts)]
    exact hfBound ts hts.1 hts.2
  have hstripMeasure :
      mu.real strip ≤ (1 / 3 : Real) * (((2 : Real) ^ n)⁻¹) := by
    simpa only [mu, nu, strip] using
      measureReal_harperTerminalNearDiagonalStrip_le n
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  change (∫ ts in strip, f ts ∂mu) ≤ (C₀ / 3) * (n : Real)⁻¹
  calc
    (∫ ts in strip, f ts ∂mu) ≤
        ‖∫ ts in strip, f ts ∂mu‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ M * mu.real strip := hnorm
    _ ≤ M * ((1 / 3 : Real) * (((2 : Real) ^ n)⁻¹)) :=
      mul_le_mul_of_nonneg_left hstripMeasure hM
    _ = (C₀ / 3) * (n : Real)⁻¹ := by
      dsimp only [M]
      have hpow : (2 : Real) ^ n ≠ 0 := by positivity
      rw [mul_assoc C₀, mul_assoc C₀,
        show (2 : Real) ^ n * (n : Real)⁻¹ *
            ((1 / 3 : Real) * ((2 : Real) ^ n)⁻¹) =
          (1 / 3 : Real) * (n : Real)⁻¹ by
            field_simp]
      ring

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperPartialBlockScreen.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section














theorem exists_eventually_harperScheduledPrimeBlock_partial_inv_upper :
    ∃ J : Nat, ∀ j : Nat, J ≤ j → ∀ y : Nat,
      (∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
          (p.1 : Real)⁻¹) ≤ 3 / 2 := by
  obtain ⟨J, hJ⟩ :=
    Problem520.exists_eventually_harperScheduledPrimeBlock_inv_bounds
  refine ⟨J, ?_⟩
  intro j hj y
  let Y : Nat := Problem520.harperBlockEndpoint (j + 1)
  let ey : Problem520.HarperPrimeIndex y ↪ Nat :=
    Function.Embedding.subtype _
  let eY : Problem520.HarperPrimeIndex Y ↪ Nat :=
    Function.Embedding.subtype _
  have hsubset :
      (Problem520.harperScheduledPrimeBlock y j).map ey ⊆
        Problem520.freshPrimes (Problem520.harperBlockEndpoint j) Y := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    have hqInterval :=
      (Problem520.mem_harperScheduledPrimeBlock q).mp hq
    have hqPrime := Nat.prime_of_mem_primesBelow q.property
    exact Problem520.mem_freshPrimes.mpr
      ⟨hqPrime, hqInterval.1, hqInterval.2⟩
  calc
    (∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
        (p.1 : Real)⁻¹) =
        ∑ p ∈ (Problem520.harperScheduledPrimeBlock y j).map ey,
          (p : Real)⁻¹ := by
            rw [Finset.sum_map]
            rfl
    _ ≤ ∑ p ∈ Problem520.freshPrimes
          (Problem520.harperBlockEndpoint j) Y, (p : Real)⁻¹ := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
              (fun _ _ _ => by positivity)
    _ = ∑ p ∈ Problem520.harperScheduledPrimeBlock Y j,
          (p.1 : Real)⁻¹ := by
            symm
            exact Problem520.sum_harperScheduledPrimeBlock_inv_eq_freshReciprocalSum
              (y := Y) (j := j) (by simp [Y])
    _ ≤ 3 / 2 := (hJ j hj Y (by simp [Y])).2



theorem exists_eventually_harperScheduledPrimeBlock_partial_correlation_le :
    ∃ D > 0, ∃ J : Nat, ∀ j : Nat, J ≤ j → ∀ y : Nat,
      ∀ t s : Real,
        harperSubsetCorrelation y
            (Problem520.harperScheduledPrimeBlock y j) t s ≤ D := by
  obtain ⟨J, hmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_partial_inv_upper
  refine ⟨Real.exp 24, Real.exp_pos 24, J, ?_⟩
  intro j hj y t s
  let S := Problem520.harperScheduledPrimeBlock y j
  have hterm : ∀ p ∈ S,
      4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat) ≤
        16 * (p.1 : Real)⁻¹ := by
    intro p hp
    have hpPrime := Nat.prime_of_mem_primesBelow p.property
    have hpOne : (1 : Real) ≤ p.1 := by exact_mod_cast hpPrime.one_le
    have hinv0 : (0 : Real) ≤ (p.1 : Real)⁻¹ := by positivity
    have hinv1 : (p.1 : Real)⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).2 hpOne
    have hct : |Real.cos (t * Real.log (p.1 : Real))| ≤ 1 :=
      Real.abs_cos_le_one _
    have hcs : |Real.cos (s * Real.log (p.1 : Real))| ≤ 1 :=
      Real.abs_cos_le_one _
    have hprod : Real.cos (t * Real.log (p.1 : Real)) *
        Real.cos (s * Real.log (p.1 : Real)) ≤ 1 := by
      calc
        Real.cos (t * Real.log (p.1 : Real)) *
              Real.cos (s * Real.log (p.1 : Real)) ≤
            |Real.cos (t * Real.log (p.1 : Real)) *
              Real.cos (s * Real.log (p.1 : Real))| := le_abs_self _
        _ = |Real.cos (t * Real.log (p.1 : Real))| *
              |Real.cos (s * Real.log (p.1 : Real))| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hct hcs (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hlinear : 4 *
          (Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real))) * (p.1 : Real)⁻¹ ≤
        4 * (p.1 : Real)⁻¹ := by
      calc
        (4 : Real) *
              (Real.cos (t * Real.log (p.1 : Real)) *
                Real.cos (s * Real.log (p.1 : Real))) * (p.1 : Real)⁻¹ ≤
            4 * 1 * (p.1 : Real)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : Real) ≤ 4))
            hinv0
        _ = 4 * (p.1 : Real)⁻¹ := by ring
    have hsquare : (p.1 : Real)⁻¹ ^ (2 : Nat) ≤ (p.1 : Real)⁻¹ := by
      simpa only [pow_two] using
        mul_le_of_le_one_right hinv0 hinv1
    nlinarith
  have hlog :
      Real.log (harperSubsetCorrelation y S t s) ≤ 24 := by
    calc
      Real.log (harperSubsetCorrelation y S t s) ≤
          ∑ p ∈ S,
            (4 * Real.cos (t * Real.log (p.1 : Real)) *
                Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
              12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) :=
        log_harperSubsetCorrelation_le y S t s
      _ ≤ ∑ p ∈ S, 16 * (p.1 : Real)⁻¹ :=
        Finset.sum_le_sum hterm
      _ = 16 * (∑ p ∈ S, (p.1 : Real)⁻¹) := by
        rw [Finset.mul_sum]
      _ ≤ 16 * (3 / 2 : Real) := by
        gcongr
        exact hmass j hj y
      _ = 24 := by norm_num
  rw [← Real.exp_log (harperSubsetCorrelation_pos y S t s)]
  exact Real.exp_le_exp.mpr hlog




theorem harperScheduledPrimeRangeFrom_compl_eq_prefix_union_tail_union_partial
    {y start r n : Nat} (hrn : r ≤ n)
    (hlower : Problem520.harperBlockEndpoint (start + n) ≤ y)
    (hupper : y < Problem520.harperBlockEndpoint (start + n + 1)) :
    (Problem520.harperScheduledPrimeRangeFrom y start r)ᶜ =
      (harperScheduledPrimePrefix y start ∪
        Problem520.harperScheduledPrimeRangeFrom y (start + r) (n - r)) ∪
          Problem520.harperScheduledPrimeBlock y (start + n) := by
  ext p
  have hpY : p.1 ≤ y := by
    have hp := Nat.mem_primesBelow.mp p.property
    omega
  simp only [Finset.mem_compl, Finset.mem_union,
    Problem520.mem_harperScheduledPrimeRangeFrom,
    mem_harperScheduledPrimePrefix,
    Problem520.mem_harperScheduledPrimeBlock]
  rw [show start + r + (n - r) = start + n by omega]
  have hendpointMono : Problem520.harperBlockEndpoint (start + r) ≤
      Problem520.harperBlockEndpoint (start + n) :=
    Problem520.monotone_harperBlockEndpoint (by omega)
  omega



theorem disjoint_harperPrefix_union_tail_partialBlock
    (y start r n : Nat) (hrn : r ≤ n) :
    Disjoint
      (harperScheduledPrimePrefix y start ∪
        Problem520.harperScheduledPrimeRangeFrom y (start + r) (n - r))
      (Problem520.harperScheduledPrimeBlock y (start + n)) := by
  rw [Finset.disjoint_left]
  intro p hp hpartial
  rcases Finset.mem_union.mp hp with hpPrefix | hpTail
  · have hpUpper := (mem_harperScheduledPrimePrefix p).mp hpPrefix
    have hpLower :=
      (Problem520.mem_harperScheduledPrimeBlock p).mp hpartial |>.1
    have hmono : Problem520.harperBlockEndpoint start ≤
        Problem520.harperBlockEndpoint (start + n) :=
      Problem520.monotone_harperBlockEndpoint (by omega)
    omega
  · have hpUpper :=
      (Problem520.mem_harperScheduledPrimeRangeFrom p).mp hpTail |>.2
    have hpLower :=
      (Problem520.mem_harperScheduledPrimeBlock p).mp hpartial |>.1
    rw [show start + r + (n - r) = start + n by omega] at hpUpper
    omega




theorem exists_harperScheduledPrefixComplement_shell_le_four_pow_start_envelope :
    ∃ D > 0, ∃ J : Nat,
      ∀ q start r n y : Nat, J ≤ start → r ≤ n →
        J + (q + 1) ≤ start + r →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + 1) →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
                harperSubsetCorrelation y
                    (Problem520.harperScheduledPrimeRangeFrom y start r)ᶜ
                    t s ≤ D * (4 : Real) ^ start := by
  obtain ⟨D₀, hD₀, J₀, hprefix⟩ :=
    exists_harperScheduledPrimePrefix_correlation_le_four_pow
  obtain ⟨D₁, hD₁, J₁, htail⟩ :=
    exists_harperScheduledPostCommonRange_correlation_le_constant
  obtain ⟨D₂, hD₂, J₂, hpartial⟩ :=
    exists_eventually_harperScheduledPrimeBlock_partial_correlation_le
  let D : Real := D₀ * D₁ * D₂
  let J : Nat := max (max J₀ J₁) J₂
  refine ⟨D, mul_pos (mul_pos hD₀ hD₁) hD₂, J, ?_⟩
  intro q start r n y hstart hrn hcoh hlower hupper t ht s hs hsep
  have hstart₀ : J₀ ≤ start :=
    (le_max_left J₀ J₁).trans
      ((le_max_left (max J₀ J₁) J₂).trans hstart)
  have hstart₁ : J₁ + (q + 1) ≤ start + r := by
    have hJ₁ : J₁ ≤ J :=
      (le_max_right J₀ J₁).trans (le_max_left _ _)
    omega
  have hstart₂ : J₂ ≤ start + n := by
    have hJ₂ : J₂ ≤ J := le_max_right _ _
    omega
  have hstartEndpoint : Problem520.harperBlockEndpoint start ≤ y :=
    (Problem520.monotone_harperBlockEndpoint
      (show start ≤ start + n by omega)).trans hlower
  have htailEndpoint :
      Problem520.harperBlockEndpoint (start + r + (n - r)) ≤ y := by
    simpa only [show start + r + (n - r) = start + n by omega] using hlower
  have hpref := hprefix start y hstart₀ hstartEndpoint t ht s hs
  have hlate := htail q (start + r) (n - r) y hstart₁
    htailEndpoint t ht s hs hsep
  have hpart := hpartial (start + n) hstart₂ y t s
  have hdisPrefixTail : Disjoint (harperScheduledPrimePrefix y start)
      (Problem520.harperScheduledPrimeRangeFrom y (start + r) (n - r)) := by
    rw [Finset.disjoint_left]
    intro p hpPrefix hpTail
    have hpUpper := (mem_harperScheduledPrimePrefix p).mp hpPrefix
    have hpLower :=
      (Problem520.mem_harperScheduledPrimeRangeFrom p).mp hpTail |>.1
    have hmono : Problem520.harperBlockEndpoint start ≤
        Problem520.harperBlockEndpoint (start + r) :=
      Problem520.monotone_harperBlockEndpoint (by omega)
    omega
  have hdisPartial :=
    disjoint_harperPrefix_union_tail_partialBlock y start r n hrn
  rw [harperScheduledPrimeRangeFrom_compl_eq_prefix_union_tail_union_partial
        hrn hlower hupper,
    harperSubsetCorrelation_union y hdisPartial,
    harperSubsetCorrelation_union y hdisPrefixTail]
  calc
    (harperSubsetCorrelation y (harperScheduledPrimePrefix y start) t s *
          harperSubsetCorrelation y
            (Problem520.harperScheduledPrimeRangeFrom y (start + r) (n - r))
            t s) *
        harperSubsetCorrelation y
          (Problem520.harperScheduledPrimeBlock y (start + n)) t s ≤
      ((D₀ * (4 : Real) ^ start) * D₁) * D₂ := by
        exact mul_le_mul (mul_le_mul hpref hlate
            (harperSubsetCorrelation_pos y _ t s).le (by positivity))
          hpart (harperSubsetCorrelation_pos y _ t s).le (by positivity)
    _ = D * (4 : Real) ^ start := by
      dsimp only [D]
      ring



theorem harperScheduledPrimeRangeFrom_compl_eq_prefix_union_partial
    {y start n : Nat}
    (hlower : Problem520.harperBlockEndpoint (start + n) ≤ y)
    (hupper : y < Problem520.harperBlockEndpoint (start + n + 1)) :
    (Problem520.harperScheduledPrimeRangeFrom y start n)ᶜ =
      harperScheduledPrimePrefix y start ∪
        Problem520.harperScheduledPrimeBlock y (start + n) := by
  simpa [Problem520.harperScheduledPrimeRangeFrom] using
    harperScheduledPrimeRangeFrom_compl_eq_prefix_union_tail_union_partial
      (y := y) (start := start) (r := n) (n := n) (le_rfl)
        hlower hupper


theorem exists_harperTerminal_complementCorrelation_le_four_pow_envelope :
    ∃ D > 0, ∃ J : Nat, ∀ start n y : Nat, J ≤ start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      y < Problem520.harperBlockEndpoint (start + n + 1) →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            harperSubsetCorrelation y
                (Problem520.harperScheduledPrimeRangeFrom y start n)ᶜ t s ≤
              D * (4 : Real) ^ start := by
  obtain ⟨D₀, hD₀, J₀, hprefix⟩ :=
    exists_harperScheduledPrimePrefix_correlation_le_four_pow
  obtain ⟨D₁, hD₁, J₁, hpartial⟩ :=
    exists_eventually_harperScheduledPrimeBlock_partial_correlation_le
  let D : Real := D₀ * D₁
  let J : Nat := max J₀ J₁
  refine ⟨D, mul_pos hD₀ hD₁, J, ?_⟩
  intro start n y hstart hlower hupper t ht s hs
  have hstart₀ : J₀ ≤ start := (le_max_left _ _).trans hstart
  have hstart₁ : J₁ ≤ start + n := by
    have : J₁ ≤ start := (le_max_right _ _).trans hstart
    omega
  have hendpoint : Problem520.harperBlockEndpoint start ≤ y :=
    (Problem520.monotone_harperBlockEndpoint (by omega)).trans hlower
  have hpref := hprefix start y hstart₀ hendpoint t ht s hs
  have hpart := hpartial (start + n) hstart₁ y t s
  have hdis : Disjoint (harperScheduledPrimePrefix y start)
      (Problem520.harperScheduledPrimeBlock y (start + n)) := by
    have h :=
      disjoint_harperPrefix_union_tail_partialBlock y start n n le_rfl
    rw [Finset.disjoint_left] at ⊢
    intro p hpPrefix hpPartial
    exact (Finset.disjoint_left.mp h)
      (Finset.mem_union_left _ hpPrefix) hpPartial
  rw [harperScheduledPrimeRangeFrom_compl_eq_prefix_union_partial hlower hupper,
    harperSubsetCorrelation_union y hdis]
  calc
    harperSubsetCorrelation y (harperScheduledPrimePrefix y start) t s *
        harperSubsetCorrelation y
          (Problem520.harperScheduledPrimeBlock y (start + n)) t s ≤
      (D₀ * (4 : Real) ^ start) * D₁ :=
        mul_le_mul hpref hpart
          (harperSubsetCorrelation_pos y _ t s).le (by positivity)
    _ = D * (4 : Real) ^ start := by
      dsimp only [D]
      ring




theorem
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq_envelope :
    ∃ C > 0, ∃ J : Nat, ∀ start n y : Nat, J ≤ start →
      0 < n →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      y < Problem520.harperBlockEndpoint (start + n + 1) →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            harperTwoHeightCorrelation y t s *
                (harperTwoHeightCubeLaw y t s).real
                  (harperTerminalCappedCentralLowerBallotCubeEvent
                      y start n t ∩
                    harperTerminalCappedCentralLowerBallotCubeEvent
                      y start n s) ≤
              C * (2 : Real) ^ n * (n : Real)⁻¹ *
                (n : Real)⁻¹ * (n : Real)⁻¹ *
                (n : Real)⁻¹ * (4 : Real) ^ start := by
  obtain ⟨B, hB, Jballot, hballot⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_div_compl
  obtain ⟨D, hD, Jcorr, hcorr⟩ :=
    exists_harperTerminal_complementCorrelation_le_four_pow_envelope
  let C : Real := B * D
  let J : Nat := max (Jballot + 1) Jcorr
  refine ⟨C, mul_pos hB hD, J, ?_⟩
  intro start n y hstart hn hlower hupper t ht s hs
  have hstartBallot : Jballot + 1 ≤ start :=
    (le_max_left _ _).trans hstart
  have hstartCorr : Jcorr ≤ start :=
    (le_max_right _ _).trans hstart
  have hloc := hballot start n y hstartBallot hn hlower t ht s hs
  have hcomp := hcorr start n y hstartCorr hlower hupper t ht s hs
  calc
    harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harperTerminalCappedCentralLowerBallotCubeEvent y start n t ∩
              harperTerminalCappedCentralLowerBallotCubeEvent y start n s) ≤
        B * (2 : Real) ^ n * (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          harperSubsetCorrelation y
            (Problem520.harperScheduledPrimeRangeFrom y start n)ᶜ t s := hloc
    _ ≤ B * (2 : Real) ^ n * (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          (D * (4 : Real) ^ start) := by
      exact mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = C * (2 : Real) ^ n * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (4 : Real) ^ start := by
      dsimp only [C]
      ring

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperLogBarrierBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section


















noncomputable def harper1144LogBallotUpperBarrier
    (n : Nat) (k : Fin n) : Real :=
  1 - 2 * Real.log ((k.val + 1 : Nat) : Real)



noncomputable def harper1144LogBallotLowerBarrier
    (start n : Nat) (k : Fin n) : Real :=
  max (harperScheduledAutomaticLowerBarrier start n k)
    (-64 * ((k.val + 1 : Nat) : Real))

theorem harper1144LogBallotUpperBarrier_le_one
    (n : Nat) (k : Fin n) :
    harper1144LogBallotUpperBarrier n k ≤ 1 := by
  have hk : (1 : Real) ≤ ((k.val + 1 : Nat) : Real) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega : k.val + 1 ≠ 0))
  have hlog := Real.log_nonneg hk
  unfold harper1144LogBallotUpperBarrier
  linarith

theorem harperScheduledAutomaticLowerBarrier_le_logBallotLower
    (start n : Nat) (k : Fin n) :
    harperScheduledAutomaticLowerBarrier start n k ≤
      harper1144LogBallotLowerBarrier start n k := by
  exact le_max_left _ _


theorem harper1144LogBallot_corridorWidth_le_add_one
    (start n : Nat) (k : Fin n) :
    harper1144LogBallotUpperBarrier n k -
        harper1144LogBallotLowerBarrier start n k ≤
      64 * (n : Real) + 1 := by
  have hupper := harper1144LogBallotUpperBarrier_le_one n k
  have hlower :
      -64 * ((k.val + 1 : Nat) : Real) ≤
        harper1144LogBallotLowerBarrier start n k :=
    le_max_right _ _
  have hk : (k.val + 1 : Real) ≤ n := by
    exact_mod_cast (show k.val + 1 ≤ n by omega)
  push_cast at hk hlower
  linarith




theorem harper1144LogBallotUpperBarrier_last_le_terminalCap
    {n : Nat} (hn : 0 < n) :
    let k : Fin n := ⟨n - 1, by omega⟩
    harper1144LogBallotUpperBarrier n k ≤
      harperTerminalCappedEventLevel n := by
  dsimp only
  let k : Fin n := ⟨n - 1, by omega⟩
  unfold harper1144LogBallotUpperBarrier
    harperTerminalCappedEventLevel harperTerminalCenteredCap
  have hk : n - 1 + 1 = n := by omega
  change 1 - 2 * Real.log (((n - 1 + 1 : Nat) : Real)) ≤
    -2 * Real.log (n : Real) + 2
  rw [hk]
  linarith


def harper1144LogBallotCubeEvent
    (y start n : Nat) (t : Real) :
    Set (Problem520.HarperPrimeCube y) :=
  (Problem520.harperScheduledCenteredBlockVectorVarying
      y start n t (fun _i : Fin n ↦ t)) ⁻¹'
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start n)
      (harper1144LogBallotUpperBarrier n)



theorem harper1144LogBallotCubeEvent_dependsOn_rangeFrom
    (y start n : Nat) (t : Real) :
    HarperEventDependsOn y
      (Problem520.harperScheduledPrimeRangeFrom y start n)
      (harper1144LogBallotCubeEvent y start n t) := by
  intro eta xi heq
  unfold harper1144LogBallotCubeEvent
  change
    Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n ↦ t) eta ∈
        Problem520.harperPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n) ↔
      Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n ↦ t) xi ∈
        Problem520.harperPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n)
  rw [harperScheduledCenteredBlockVectorVarying_eq_of_eqOn_rangeFrom
    y start n t (fun _i : Fin n ↦ t) eta xi heq]



theorem harper1144_centeredRangeFrom_eq_pathPartialSum
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y) (k : Fin n) :
    Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
        t t eta =
      Problem520.harperPathPartialSum
        (Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n ↦ t) eta) k := by
  let v := Problem520.harperScheduledCenteredBlockVectorVarying
    y start n t (fun _i : Fin n ↦ t) eta
  calc
    Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
        t t eta =
      ∑ i ∈ Finset.range (k.val + 1),
        Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeBlock y (start + i))
          t t eta := by
            symm
            exact Problem520.sum_harperCenteredLinearPrimeBlockSum_eq_rangeFrom
              y start (k.val + 1) t t eta
    _ = ∑ i : Fin (k.val + 1),
        Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t t eta := by
            exact (Fin.sum_univ_eq_sum_range
              (fun i : Nat =>
                Problem520.harperCenteredLinearPrimeBlockSum y
                  (Problem520.harperScheduledPrimeBlock y (start + i))
                  t t eta) (k.val + 1)).symm
    _ = ∑ i : Fin (k.val + 1),
        Problem520.harperPathPrefix (show k.val + 1 ≤ n by omega) v i := by
          rfl
    _ = Problem520.harperPathPartialSum v k :=
      (Problem520.harperPathPartialSum_eq_sum_prefix v k).symm



theorem harperCenteredRangeFrom_le_forwardLog_of_mem_harper1144LogBallot
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y)
    (heta : eta ∈ harper1144LogBallotCubeEvent y start n t)
    (k : Fin n) :
    Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
        t t eta ≤
      1 - 2 * Real.log ((k.val + 1 : Nat) : Real) := by
  have hpath :=
    (Problem520.mem_harperPartialSumBarrierSet.mp heta k).2
  rw [harper1144_centeredRangeFrom_eq_pathPartialSum y start n t eta k]
  simpa only [harper1144LogBallotUpperBarrier] using hpath


theorem harperSubsetNormalizedDensity_prefix_le_exp_of_mem_harper1144LogBallot
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y)
    (heta : eta ∈ harper1144LogBallotCubeEvent y start n t)
    (k : Fin n) :
    let S := Problem520.harperScheduledPrimeRangeFrom
      y start (k.val + 1)
    let R := (4 / 3 : Real) *
      (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
    let Q := ∑ p ∈ S,
      let x : Real := (p.1 : Real)⁻¹
      x - x ^ (2 : Nat)
    harperSubsetNormalizedDensity y S t eta ≤
      Real.exp
        (2 * (1 - 2 * Real.log ((k.val + 1 : Nat) : Real) +
          Problem520.harperLogMainBlockMean y S t t + R) - Q) := by
  dsimp only
  let S := Problem520.harperScheduledPrimeRangeFrom
    y start (k.val + 1)
  let R := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
  let Q := ∑ p ∈ S,
    let x : Real := (p.1 : Real)⁻¹
    x - x ^ (2 : Nat)
  have hpos : 0 < harperSubsetNormalizedDensity y S t eta :=
    harperSubsetNormalizedDensity_pos y S t eta
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [log_harperSubsetNormalizedDensity]
  have hTaylor :=
    Problem520.abs_harperLogRangeFrom_sub_centered_add_mean_le
      y start (k.val + 1) t t eta
  have hTaylorUpper := le_of_abs_le hTaylor
  have hcenter :=
    harperCenteredRangeFrom_le_forwardLog_of_mem_harper1144LogBallot
      y start n t eta heta k
  have hnormalizer : Q ≤
      Real.log (harperSubsetOneHeightNormalizer y S) := by
    exact sum_inv_sub_sq_le_log_harperSubsetOneHeightNormalizer y S
  change
    2 * Problem520.harperLogBlockSum y S t eta -
          Real.log (harperSubsetOneHeightNormalizer y S) ≤
      2 * (1 - 2 * Real.log ((k.val + 1 : Nat) : Real) +
        Problem520.harperLogMainBlockMean y S t t + R) - Q
  change
    Problem520.harperLogBlockSum y S t eta -
        (Problem520.harperCenteredLinearPrimeBlockSum y S t t eta +
          Problem520.harperLogMainBlockMean y S t t) ≤ R at hTaylorUpper
  change Problem520.harperCenteredLinearPrimeBlockSum y S t t eta ≤
    1 - 2 * Real.log ((k.val + 1 : Nat) : Real) at hcenter
  nlinarith


theorem exists_harper1144LogBallot_prefixDensity_le_powTwo_div_fourth :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ s ∈ harperLowerVerticalBand,
            ∀ eta ∈ harper1144LogBallotCubeEvent y start n s,
              ∀ k : Fin n,
                let P := Problem520.harperScheduledPrimeRangeFrom
                  y start (k.val + 1)
                harperSubsetNormalizedDensity y P s eta ≤
                  B * (2 : Real) ^ (k.val + 1) /
                    (((k.val + 1 : Nat) : Real) ^ (4 : Nat)) := by
  obtain ⟨C, hC, J, hflat⟩ :=
    exists_harperCentralPrefixLikelihoodExponent_le
  refine ⟨Real.exp C, Real.exp_pos C, J, ?_⟩
  intro start n y hstart hy s hs eta heta k
  dsimp only
  let m : Nat := k.val + 1
  let P := Problem520.harperScheduledPrimeRangeFrom y start m
  let R : Real := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
  let Q : Real := ∑ p ∈ P,
    let x : Real := (p.1 : Real)⁻¹
    x - x ^ (2 : Nat)
  have hcap :=
    harperSubsetNormalizedDensity_prefix_le_exp_of_mem_harper1144LogBallot
      y start n s eta heta k
  have hbase := hflat start n y hstart hy s hs k
  dsimp only at hcap hbase
  have hmpos : (0 : Real) < m := by
    dsimp only [m]
    positivity
  have hexponent :
      2 * (1 - 2 * Real.log (m : Real) +
          Problem520.harperLogMainBlockMean y P s s + R) - Q ≤
        (m : Real) * Real.log 2 + C - 4 * Real.log (m : Real) := by
    dsimp only [P, R, Q, m] at hbase ⊢
    nlinarith
  apply hcap.trans
  calc
    Real.exp
        (2 * (1 - 2 * Real.log (m : Real) +
          Problem520.harperLogMainBlockMean y P s s + R) - Q) ≤
      Real.exp ((m : Real) * Real.log 2 + C -
        4 * Real.log (m : Real)) := Real.exp_le_exp.mpr hexponent
    _ = Real.exp C * (2 : Real) ^ m / (m : Real) ^ (4 : Nat) := by
      rw [show (m : Real) * Real.log 2 + C - 4 * Real.log (m : Real) =
          C + (m : Real) * Real.log 2 - 4 * Real.log (m : Real) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : Real) < 2)]
      have hm4 : Real.exp (4 * Real.log (m : Real)) =
          (m : Real) ^ (4 : Nat) := by
        rw [show (4 : Real) * Real.log (m : Real) =
            ((4 : Nat) : Real) * Real.log (m : Real) by norm_num,
          Real.exp_nat_mul, Real.exp_log hmpos]
      rw [hm4]
    _ = _ := by rfl



theorem
    exists_harper1144LogBallot_correlation_probability_le_powTwo_div_fourth_compl :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand, ∀ k : Fin n,
              let P := Problem520.harperScheduledPrimeRangeFrom
                y start (k.val + 1)
              harperTwoHeightCorrelation y t s *
                  (harperTwoHeightCubeLaw y t s).real
                    (harper1144LogBallotCubeEvent y start n t ∩
                      harper1144LogBallotCubeEvent y start n s) ≤
                (B * (2 : Real) ^ (k.val + 1) /
                    (((k.val + 1 : Nat) : Real) ^ (4 : Nat))) *
                  harperSubsetCorrelation y Pᶜ t s := by
  obtain ⟨B, hB, J, hbudget⟩ :=
    exists_harper1144LogBallot_prefixDensity_le_powTwo_div_fourth
  refine ⟨B, hB, J, ?_⟩
  intro start n y hstart hy t ht s hs k
  dsimp only
  let P := Problem520.harperScheduledPrimeRangeFrom
    y start (k.val + 1)
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let M : Real := B * (2 : Real) ^ (k.val + 1) /
    (((k.val + 1 : Nat) : Real) ^ (4 : Nat))
  have hPS : P ⊆ S := by
    intro p hp
    have hp' := (Problem520.mem_harperScheduledPrimeRangeFrom p).mp hp
    apply (Problem520.mem_harperScheduledPrimeRangeFrom p).mpr
    refine ⟨hp'.1, hp'.2.trans ?_⟩
    apply Problem520.monotone_harperBlockEndpoint
    omega
  apply harperTwoHeightCorrelation_mul_probability_le_of_prefixCap
    y hPS t s M
  · exact (harper1144LogBallotCubeEvent_dependsOn_rangeFrom
        y start n t).inter
      (harper1144LogBallotCubeEvent_dependsOn_rangeFrom
        y start n s)
  · dsimp only [M]
    positivity
  · intro eta heta
    simpa only [P, M] using
      hbudget start n y hstart hy s hs eta heta.2 k



theorem harper1144LogBallotCubeEvent_subset_central
    (y start n : Nat) (t : Real) :
    harper1144LogBallotCubeEvent y start n t ⊆
      harperCentralLowerBallotCubeEvent y start n t := by
  intro eta heta
  unfold harper1144LogBallotCubeEvent at heta
  change
    Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n ↦ t) eta ∈
        Problem520.harperPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n) at heta
  rw [Problem520.mem_harperPartialSumBarrierSet] at heta
  unfold harperCentralLowerBallotCubeEvent
  change
    Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n ↦ t) eta ∈
        Problem520.harperPartialSumBarrierSet
          (harperScheduledAutomaticLowerBarrier start n)
          (harperScheduledAutomaticUpperBarrier start n)
  rw [Problem520.mem_harperPartialSumBarrierSet]
  intro k
  have hk := heta k
  constructor
  · exact (harperScheduledAutomaticLowerBarrier_le_logBallotLower
      start n k).trans hk.1
  · have hwidth : 0 ≤
        Problem520.harperCumulativeCellWidth
          (Problem520.harperScheduledRelativeCellWidth start n) k := by
      exact Problem520.harperCumulativeCellWidth_nonneg
        (fun i ↦ (Problem520.harperScheduledRelativeCellWidth_pos
          start n i).le) k
    have hlog := harper1144LogBallotUpperBarrier_le_one n k
    unfold harperScheduledAutomaticUpperBarrier
    linarith [Problem520.harperCumulativeCellWidth_nonneg
      (fun i ↦ (Problem520.harperScheduledRelativeCellWidth_pos
        start n i).le) k]



theorem harper1144LogBallotCubeEvent_subset_terminalCapped
    (y start n : Nat) (t : Real) (hn : 0 < n) :
    harper1144LogBallotCubeEvent y start n t ⊆
      harperTerminalCappedCentralLowerBallotCubeEvent y start n t := by
  intro eta heta
  refine ⟨harper1144LogBallotCubeEvent_subset_central
      y start n t heta, ?_⟩
  let k : Fin n := ⟨n - 1, by omega⟩
  have hk : k.val + 1 = n := by
    dsimp only [k]
    omega
  have hbar :=
    (Problem520.mem_harperPartialSumBarrierSet.mp heta k).2
  have hterminal : Problem520.harperPathPartialSum
      (Problem520.harperScheduledCenteredBlockVectorVarying
        y start n t (fun _i : Fin n ↦ t) eta) k ≤
      harperTerminalCappedEventLevel n :=
    hbar.trans (harper1144LogBallotUpperBarrier_last_le_terminalCap hn)
  rw [harperPathPartialSum_eq_terminal_sum _ k hk] at hterminal
  change Problem520.harperCenteredLinearPrimeBlockSum y
      (Problem520.harperScheduledPrimeRangeFrom y start n) t t eta ≤
    harperTerminalCappedEventLevel n
  rw [← Problem520.sum_harperScheduledCenteredBlockVector_eq_rangeFrom
    y start n t t eta]
  simpa only [Problem520.harperScheduledCenteredBlockVector,
    Problem520.harperScheduledCenteredBlockVectorVarying] using hterminal

theorem harper1144LogBallotCubeEvent_inter_subset_terminalCapped
    (y start n : Nat) (t s : Real) (hn : 0 < n) :
    harper1144LogBallotCubeEvent y start n t ∩
        harper1144LogBallotCubeEvent y start n s ⊆
      harperTerminalCappedCentralLowerBallotCubeEvent y start n t ∩
        harperTerminalCappedCentralLowerBallotCubeEvent y start n s := by
  exact inter_subset_inter
    (harper1144LogBallotCubeEvent_subset_terminalCapped
      y start n t hn)
    (harper1144LogBallotCubeEvent_subset_terminalCapped
      y start n s hn)





theorem exists_harper1144LogBallotGuarded_twoHeight_upper :
    ∃ C > 0, ∃ J : Nat, ∀ n : Nat, 0 < n →
      let start := harperTerminalGuardStart J n
      let y := Problem520.harperBlockEndpoint (start + n)
      ∀ t ∈ harperLowerVerticalBand,
      ∀ s ∈ harperLowerVerticalBand,
        harperTwoHeightCorrelation y t s *
            (harperTwoHeightCubeLaw y t s).real
              (harper1144LogBallotCubeEvent y start n t ∩
                harper1144LogBallotCubeEvent y start n s) ≤
          C * (2 : Real) ^ n * (n : Real)⁻¹ := by
  obtain ⟨C, hC, J, hterminal⟩ :=
    exists_harperTerminalGuarded_twoHeight_upper
  refine ⟨C, hC, J, ?_⟩
  intro n hn
  dsimp only
  intro t ht s hs
  let start := harperTerminalGuardStart J n
  let y := Problem520.harperBlockEndpoint (start + n)
  have hmeasure :
      (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start n t ∩
            harper1144LogBallotCubeEvent y start n s) ≤
        (harperTwoHeightCubeLaw y t s).real
          (harperTerminalCappedCentralLowerBallotCubeEvent y start n t ∩
            harperTerminalCappedCentralLowerBallotCubeEvent y start n s) :=
    measureReal_mono
      (harper1144LogBallotCubeEvent_inter_subset_terminalCapped
        y start n t s hn)
  calc
    harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harper1144LogBallotCubeEvent y start n t ∩
              harper1144LogBallotCubeEvent y start n s) ≤
        harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harperTerminalCappedCentralLowerBallotCubeEvent y start n t ∩
              harperTerminalCappedCentralLowerBallotCubeEvent y start n s) :=
      mul_le_mul_of_nonneg_left hmeasure
        (harperTwoHeightCorrelation_pos y t s).le
    _ ≤ C * (2 : Real) ^ n * (n : Real)⁻¹ := by
      simpa only [start, y] using hterminal n hn t ht s hs



theorem exists_harper1144LogBallotGuarded_nearDiagonal_integral_le :
    ∃ C > 0, ∃ J : Nat, ∀ n : Nat, 0 < n →
      let start := harperTerminalGuardStart J n
      let y := Problem520.harperBlockEndpoint (start + n)
      (∫ ts in harperTerminalNearDiagonalStrip n,
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harper1144LogBallotCubeEvent y start n ts.1 ∩
                harper1144LogBallotCubeEvent y start n ts.2)
        ∂( volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
        C * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, J, hupper⟩ :=
    exists_harper1144LogBallotGuarded_twoHeight_upper
  refine ⟨C₀ / 3, div_pos hC₀ (by norm_num), J, ?_⟩
  intro n hn
  dsimp only
  let start := harperTerminalGuardStart J n
  let y := Problem520.harperBlockEndpoint (start + n)
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  apply integral_harperTerminalNearDiagonalStrip_le_of_bound
    n hn f C₀ hC₀.le
  · intro ts
    exact mul_nonneg (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      measureReal_nonneg
  · intro ts ht hs
    simpa only [f, start, y] using hupper n hn ts.1 ht ts.2 hs

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperLogBallotLower.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section













noncomputable def harper1144ContractedGaussianLogBallotEvent
    (start n : Nat) : Set (Fin n -> Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k => harper1144LogBallotLowerBarrier start n k +
      Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k)
    (fun k => harper1144LogBallotUpperBarrier n k -
      Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k)






noncomputable def harper1144GaussianLogBallotCoreEvent
    (n : Nat) : Set (Fin n -> Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k => -32 * ((k.val + 1 : Nat) : Real))
    (fun k => (1 / 2 : Real) -
      2 * Real.log ((k.val + 1 : Nat) : Real))

theorem measurableSet_harper1144GaussianLogBallotCoreEvent
    (n : Nat) :
    MeasurableSet (harper1144GaussianLogBallotCoreEvent n) := by
  unfold harper1144GaussianLogBallotCoreEvent
  exact Problem520.measurableSet_harperPartialSumBarrierSet _ _


theorem harperCumulativeScheduledRelativeCellWidth_le_inv
    {start n : Nat} (hstart : 0 < start) (k : Fin n) :
    Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k <=
      1 / (start : Real) := by
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  have hpartial :
      (∑ i ∈ Finset.Iic k, delta i) <= ∑ i : Fin n, delta i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ _
    · intro i _hi _hnot
      exact (Problem520.harperScheduledRelativeIntervalWidth_pos
        (start + (i : Nat))).le
  calc
    Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k =
        ∑ i ∈ Finset.Iic k, delta i := rfl
    _ <= ∑ i : Fin n, delta i := hpartial
    _ <= 1 / (start : Real) := by
      simpa only [delta, Problem520.harperScheduledRelativeCellWidth] using
        sum_fin_harperScheduledRelativeIntervalWidth_le_inv start n hstart



theorem thirtyTwo_le_harperScheduledModerateRadius
    {start n : Nat} (hstart : 16 <= start) (i : Fin n) :
    (32 : Real) <= Problem520.harperScheduledModerateRadius start n i := by
  have hindex : 16 <= start + (i : Nat) := by omega
  have hpowNat : 2 ^ 16 <= 2 ^ (start + (i : Nat)) :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hindex
  have hpowReal : (65536 : Real) <=
      ((2 ^ (start + (i : Nat)) : Nat) : Real) := by
    exact_mod_cast hpowNat
  have hsqrt : (256 : Real) <= Real.sqrt
      (((2 ^ (start + (i : Nat)) : Nat) : Real)) := by
    have := Real.sqrt_le_sqrt hpowReal
    norm_num at this ⊢
    exact this
  have hradius :=
    Problem520.one_eighth_sqrt_two_pow_le_harperScheduledModerateRadius
      i (by omega : 8 <= start + (i : Nat))
  nlinarith



theorem harper1144GaussianLogBallotCoreEvent_subset_contracted
    {start n : Nat} (hstart : 16 <= start) :
    harper1144GaussianLogBallotCoreEvent n ⊆
      harper1144ContractedGaussianLogBallotEvent start n := by
  intro omega homega
  intro k
  have hkCore := homega k
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  let width := Problem520.harperCumulativeCellWidth delta k
  have hwidthNonneg : 0 <= width := by
    dsimp only [width]
    exact Problem520.harperCumulativeCellWidth_nonneg
      (fun i => (Problem520.harperScheduledRelativeIntervalWidth_pos
        (start + (i : Nat))).le) k
  have hwidthInv : width <= 1 / (start : Real) := by
    simpa only [width, delta] using
      harperCumulativeScheduledRelativeCellWidth_le_inv (by omega) k
  have hstartReal : (16 : Real) <= start := by exact_mod_cast hstart
  have hwidthHalf : width <= (1 / 2 : Real) :=
    hwidthInv.trans (by
      exact (one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2)
        (by linarith : (2 : Real) <= start)))
  have hsumRadius :
      32 * ((k.val + 1 : Nat) : Real) <=
        ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledModerateRadius start n i := by
    calc
      32 * ((k.val + 1 : Nat) : Real) =
          ∑ _i ∈ Finset.Iic k, (32 : Real) := by
        simp
        ring
      _ <= ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledModerateRadius start n i := by
        exact Finset.sum_le_sum fun i _hi =>
          thirtyTwo_le_harperScheduledModerateRadius hstart i
  have hlowerContracted :
      harper1144LogBallotLowerBarrier start n k + width <=
        -32 * ((k.val + 1 : Nat) : Real) := by
    unfold harper1144LogBallotLowerBarrier
      harperScheduledAutomaticLowerBarrier
    rw [← max_add_add_right]
    apply max_le
    · dsimp only [width, delta]
      linarith
    · have hkm : (1 : Real) <= ((k.val + 1 : Nat) : Real) := by
        exact_mod_cast (show 1 <= k.val + 1 by omega)
      linarith
  have hupperContracted :
      (1 / 2 : Real) -
          2 * Real.log ((k.val + 1 : Nat) : Real) <=
        harper1144LogBallotUpperBarrier n k - width := by
    unfold harper1144LogBallotUpperBarrier
    linarith
  exact ⟨hlowerContracted.trans hkCore.1,
    hkCore.2.trans hupperContracted⟩



theorem
    exists_three_fourths_mul_contractedGaussianLogBallot_inter_box_le_tiltedLogBallot :
    ∃ J : Nat, ∀ d start : Nat, J + d <= start -> ∀ n y : Nat,
      Problem520.harperBlockEndpoint (start + n) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
            (3 / 4 : Real) *
                (Measure.pi (fun i : Fin n =>
                  Problem520.harperGaussianBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : Nat))) t t)).real
                  (harper1144ContractedGaussianLogBallotEvent start n ∩
                    Problem520.harperCoordinateBox
                      (Problem520.harperScheduledModerateRadius start n)) <=
              (Problem520.harperTiltedCubeLaw y t).real
                (harper1144LogBallotCubeEvent y start n t) := by
  obtain ⟨J, hJ⟩ :=
    exists_three_fourths_mul_gaussian_contractedBarrier_le_harperScheduledCentralBandBarrier
  refine ⟨J, ?_⟩
  intro d start hstart n y hy t htLower htUpper
  let Q : Measure (Fin n -> Real) := Measure.pi (fun i : Fin n =>
    Problem520.harperGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t)
  let P : Measure (Fin n -> Real) := Measure.pi (fun i : Fin n =>
    Problem520.harperCenteredLinearBlockLaw y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t)
  let lower := harper1144LogBallotLowerBarrier start n
  let upper := harper1144LogBallotUpperBarrier n
  have hcompare := hJ d start hstart n y hy t htLower htUpper lower upper
  have hcube :
      (Problem520.harperTiltedCubeLaw y t).real
          (harper1144LogBallotCubeEvent y start n t) =
        P.real (Problem520.harperPartialSumBarrierSet lower upper) := by
    unfold harper1144LogBallotCubeEvent
    rw [Problem520.harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
      y start n t (fun _i : Fin n => t)
      (Problem520.harperPartialSumBarrierSet lower upper)
      (Problem520.measurableSet_harperPartialSumBarrierSet lower upper)]
  rw [hcube]
  simpa only [Q, P, lower, upper,
    harper1144ContractedGaussianLogBallotEvent] using hcompare



theorem
    exists_three_fourths_mul_gaussianLogBallot_sub_boxTail_le_tiltedLogBallot :
    ∃ J : Nat, ∀ d start : Nat, J + d <= start -> ∀ n y : Nat,
      Problem520.harperBlockEndpoint (start + n) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
            ∀ L : Real,
              L <=
                (Measure.pi (fun i : Fin n =>
                  Problem520.harperGaussianBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : Nat))) t t)).real
                  (harper1144ContractedGaussianLogBallotEvent start n) ->
              (3 / 4 : Real) *
                  (L -
                    (Measure.pi (fun i : Fin n =>
                      Problem520.harperGaussianBlockLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (start + (i : Nat))) t t)).real
                      (Problem520.harperCoordinateBox
                        (Problem520.harperScheduledModerateRadius start n))ᶜ) <=
                (Problem520.harperTiltedCubeLaw y t).real
                  (harper1144LogBallotCubeEvent y start n t) := by
  obtain ⟨J, hJ⟩ :=
    exists_three_fourths_mul_contractedGaussianLogBallot_inter_box_le_tiltedLogBallot
  refine ⟨J, ?_⟩
  intro d start hstart n y hy t htLower htUpper L hL
  let Q : Measure (Fin n -> Real) := Measure.pi (fun i : Fin n =>
    Problem520.harperGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t)
  let A := harper1144ContractedGaussianLogBallotEvent start n
  let B := Problem520.harperCoordinateBox
    (Problem520.harperScheduledModerateRadius start n)
  have hcover : A ⊆ (A ∩ B) ∪ Bᶜ := by
    intro omega homega
    by_cases hbox : omega ∈ B
    · exact Or.inl ⟨homega, hbox⟩
    · exact Or.inr hbox
  have hsplit : Q.real A <= Q.real (A ∩ B) + Q.real Bᶜ :=
    (measureReal_mono hcover).trans (measureReal_union_le _ _)
  have hinter : L - Q.real Bᶜ <= Q.real (A ∩ B) := by
    linarith
  have hcompare := hJ d start hstart n y hy t htLower htUpper
  calc
    (3 / 4 : Real) * (L - Q.real Bᶜ) <=
        (3 / 4 : Real) * Q.real (A ∩ B) := by gcongr
    _ <= (Problem520.harperTiltedCubeLaw y t).real
          (harper1144LogBallotCubeEvent y start n t) := by
      simpa only [Q, A, B] using hcompare




theorem
    exists_three_eighths_mul_gaussianLogBallot_le_tiltedLogBallot :
    ∃ J : Nat, ∀ d start : Nat, J + d <= start -> ∀ n y : Nat,
      Problem520.harperBlockEndpoint (start + n) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
            ∀ L : Real,
              L <=
                (Measure.pi (fun i : Fin n =>
                  Problem520.harperGaussianBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : Nat))) t t)).real
                  (harper1144ContractedGaussianLogBallotEvent start n) ->
              (Measure.pi (fun i : Fin n =>
                Problem520.harperGaussianBlockLaw y
                  (Problem520.harperScheduledPrimeBlock y
                    (start + (i : Nat))) t t)).real
                (Problem520.harperCoordinateBox
                  (Problem520.harperScheduledModerateRadius start n))ᶜ <=
                  (1 / 2 : Real) * L ->
              (3 / 8 : Real) * L <=
                (Problem520.harperTiltedCubeLaw y t).real
                  (harper1144LogBallotCubeEvent y start n t) := by
  obtain ⟨J, hJ⟩ :=
    exists_three_fourths_mul_gaussianLogBallot_sub_boxTail_le_tiltedLogBallot
  refine ⟨J, ?_⟩
  intro d start hstart n y hy t htLower htUpper L hL hbox
  have hmain := hJ d start hstart n y hy t htLower htUpper L hL
  have hremain : (1 / 2 : Real) * L <= L -
      (Measure.pi (fun i : Fin n =>
        Problem520.harperGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y
            (start + (i : Nat))) t t)).real
        (Problem520.harperCoordinateBox
          (Problem520.harperScheduledModerateRadius start n))ᶜ := by
    linarith
  calc
    (3 / 8 : Real) * L =
        (3 / 4 : Real) * ((1 / 2 : Real) * L) := by ring
    _ <= (3 / 4 : Real) *
        (L -
          (Measure.pi (fun i : Fin n =>
            Problem520.harperGaussianBlockLaw y
              (Problem520.harperScheduledPrimeBlock y
                (start + (i : Nat))) t t)).real
            (Problem520.harperCoordinateBox
              (Problem520.harperScheduledModerateRadius start n))ᶜ) := by
      gcongr
    _ <= (Problem520.harperTiltedCubeLaw y t).real
          (harper1144LogBallotCubeEvent y start n t) := hmain


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperGaussianTwoWalkBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

















def harper1144ExpandedGaussianLogBallotEvent
    (start n : Nat) : Set (Fin n → Real) :=
  Problem520.harperExpandedPartialSumBarrierSet
    (harper1144LogBallotLowerBarrier start n)
    (harper1144LogBallotUpperBarrier n)
    (Problem520.harperScheduledRelativeCellWidth start n)




theorem harper1144ExpandedGaussianLogBallotEvent_subset_flat
    (start n : Nat) :
    harper1144ExpandedGaussianLogBallotEvent start n ⊆
      Problem520.harperExpandedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start n)
        (Problem520.harperNormalizedReverseLogBarrier n 1 0)
        (Problem520.harperScheduledRelativeCellWidth start n) := by
  intro omega homega
  unfold harper1144ExpandedGaussianLogBallotEvent at homega
  unfold Problem520.harperExpandedPartialSumBarrierSet at homega ⊢
  rw [Problem520.mem_harperPartialSumBarrierSet] at homega ⊢
  intro k
  have hk := homega k
  refine ⟨hk.1, hk.2.trans ?_⟩
  unfold Problem520.harperNormalizedReverseLogBarrier
  have hupper := harper1144LogBallotUpperBarrier_le_one n k
  linarith



noncomputable def harper1144IndependentGaussianTwoWalkMeasure
    (y start n : Nat) (t s : Real) :
    Measure ((Fin n → Real) × (Fin n → Real)) :=
  (Problem520.harperScheduledOffDiagonalGaussianProductMeasure
      y start n t (fun _i : Fin n ↦ t)).prod
    (Problem520.harperScheduledOffDiagonalGaussianProductMeasure
      y start n s (fun _i : Fin n ↦ s))

instance harper1144IndependentGaussianTwoWalkMeasure_isProbabilityMeasure
    (y start n : Nat) (t s : Real) :
    IsProbabilityMeasure
      (harper1144IndependentGaussianTwoWalkMeasure y start n t s) := by
  unfold harper1144IndependentGaussianTwoWalkMeasure
  infer_instance



theorem exists_harper1144IndependentGaussianTwoWalk_logBallot_le :
    ∃ J : Nat, ∀ start : Nat, J + 1 ≤ start →
      ∀ n : Nat, 0 < n → ∀ y : Nat,
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (harper1144IndependentGaussianTwoWalkMeasure
                y start n t s).real
              (harper1144ExpandedGaussianLogBallotEvent start n ×ˢ
                harper1144ExpandedGaussianLogBallotEvent start n) ≤
              (102400 : Real) * (n : Real)⁻¹ := by
  obtain ⟨J, hwalk⟩ :=
    Problem520.exists_harperScheduledCentralBandGaussianWalk_expandedReverseLogBarrier_probability_le
  refine ⟨J, ?_⟩
  intro start hstart n hn y hy t ht s hs
  have htBounds : (1 / 3 : Real) ≤ t ∧ t ≤ 1 / 2 := ht
  have hsBounds : (1 / 3 : Real) ≤ s ∧ s ≤ 1 / 2 := hs
  have htNonneg : 0 ≤ t := by linarith
  have hsNonneg : 0 ≤ s := by linarith
  have htLower : (1 / 2 : Real) ^ (1 + 1) < |t| := by
    rw [abs_of_nonneg htNonneg]
    norm_num
    linarith
  have hsLower : (1 / 2 : Real) ^ (1 + 1) < |s| := by
    rw [abs_of_nonneg hsNonneg]
    norm_num
    linarith
  have htUpper : |t| ≤ (1 / 2 : Real) ^ 1 := by
    rw [abs_of_nonneg htNonneg]
    norm_num
    exact htBounds.2
  have hsUpper : |s| ≤ (1 / 2 : Real) ^ 1 := by
    rw [abs_of_nonneg hsNonneg]
    norm_num
    exact hsBounds.2
  let A := harper1144ExpandedGaussianLogBallotEvent start n
  let Qt := Problem520.harperScheduledOffDiagonalGaussianProductMeasure
    y start n t (fun _i : Fin n ↦ t)
  let Qs := Problem520.harperScheduledOffDiagonalGaussianProductMeasure
    y start n s (fun _i : Fin n ↦ s)
  have htWalk : Qt.real A ≤
      320 / Real.sqrt (n : Real) := by
    have h := hwalk 1 start hstart n hn y hy t htLower htUpper
      (fun _i : Fin n ↦ t) (fun _i ↦ by simp) 1 0
      (by norm_num) (by norm_num)
      (harper1144LogBallotLowerBarrier start n)
    norm_num at h
    exact (measureReal_mono
      (harper1144ExpandedGaussianLogBallotEvent_subset_flat start n)).trans
        (by simpa only [Qt, A] using h)
  have hsWalk : Qs.real A ≤
      320 / Real.sqrt (n : Real) := by
    have h := hwalk 1 start hstart n hn y hy s hsLower hsUpper
      (fun _i : Fin n ↦ s) (fun _i ↦ by simp) 1 0
      (by norm_num) (by norm_num)
      (harper1144LogBallotLowerBarrier start n)
    norm_num at h
    exact (measureReal_mono
      (harper1144ExpandedGaussianLogBallotEvent_subset_flat start n)).trans
        (by simpa only [Qs, A] using h)
  have hproduct : (Qt.prod Qs).real (A ×ˢ A) =
      Qt.real A * Qs.real A := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  change (Qt.prod Qs).real (A ×ˢ A) ≤
    (102400 : Real) * (n : Real)⁻¹
  rw [hproduct]
  calc
    Qt.real A * Qs.real A ≤
        (320 / Real.sqrt (n : Real)) *
          (320 / Real.sqrt (n : Real)) :=
      mul_le_mul htWalk hsWalk measureReal_nonneg (by positivity)
    _ = (102400 : Real) * (n : Real)⁻¹ := by
      rw [div_mul_div_comm, ← pow_two (Real.sqrt (n : Real)),
        Real.sq_sqrt hnR.le]
      field_simp
      norm_num

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperGaussianLogBallotTilt.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section
















def harper1144GaussianLogTiltRate {n : Nat} (i : Fin n) : Real :=
  8 / ((i.val + 1 : Nat) : Real)



def harper1144GaussianLogTiltIncrement {n : Nat}
    (variance : Fin n -> NNReal) (i : Fin n) : Real :=
  harper1144GaussianLogTiltRate i * (variance i : Real)


def harper1144GaussianLogTiltCumulative {n : Nat}
    (variance : Fin n -> NNReal) (k : Fin n) : Real :=
  ∑ i ∈ Finset.Iic k, harper1144GaussianLogTiltIncrement variance i


def harper1144GaussianLogTiltDown {n : Nat}
    (variance : Fin n -> NNReal) (omega : Fin n -> Real) : Fin n -> Real :=
  fun i => omega i - harper1144GaussianLogTiltIncrement variance i

theorem measurable_harper1144GaussianLogTiltDown {n : Nat}
    (variance : Fin n -> NNReal) :
    Measurable (harper1144GaussianLogTiltDown variance) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply i).sub measurable_const



theorem map_pi_harper1144GaussianLogTiltDown {n : Nat}
    (variance : Fin n -> NNReal) :
    Measure.map (harper1144GaussianLogTiltDown variance)
        (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))) =
      Measure.pi (fun i : Fin n =>
        gaussianReal (-harper1144GaussianLogTiltIncrement variance i)
          (variance i)) := by
  let f : (i : Fin n) -> Real -> Real := fun i x =>
    x + (-harper1144GaussianLogTiltIncrement variance i)
  have hpi := Measure.pi_map_pi
    (μ := fun i : Fin n => gaussianReal 0 (variance i))
    (f := f) (fun i => (by fun_prop))
  calc
    Measure.map (harper1144GaussianLogTiltDown variance)
        (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))) =
        Measure.pi (fun i : Fin n =>
          Measure.map (f i) (gaussianReal 0 (variance i))) := by
      exact hpi
    _ = Measure.pi (fun i : Fin n =>
        gaussianReal (-harper1144GaussianLogTiltIncrement variance i)
          (variance i)) := by
      congr 1
      funext i
      simpa only [f, zero_add] using
        (gaussianReal_map_add_const
          (μ := (0 : Real)) (v := variance i)
          (-harper1144GaussianLogTiltIncrement variance i))



theorem sum_fin_inv_succ_eq_sum_Icc (m : Nat) :
    (∑ i : Fin m, ((((i.val + 1 : Nat) : Real))⁻¹)) =
      ∑ j ∈ Finset.Icc 1 m, ((j : Real)⁻¹) := by
  rw [show (∑ i : Fin m, (((i.val + 1 : Nat) : Real)⁻¹)) =
      ∑ i ∈ Finset.range m, (((i + 1 : Nat) : Real)⁻¹) by
    simpa using (Fin.sum_univ_eq_sum_range
      (fun i : Nat => (((i + 1 : Nat) : Real)⁻¹)) m)]
  have hset : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset]
  symm
  simpa [add_comm] using (Finset.sum_Ico_eq_sum_range
    (fun j : Nat => ((j : Real)⁻¹)) 1 (m + 1))


theorem log_nat_succ_succ_le_sum_Iic_inv_succ {n : Nat} (k : Fin n) :
    Real.log ((k.val + 2 : Nat) : Real) <=
      ∑ i ∈ Finset.Iic k, ((((i.val + 1 : Nat) : Real))⁻¹) := by
  rw [Problem520.sum_Iic_eq_sum_fin_prefix
    (f := fun i : Nat => (((i + 1 : Nat) : Real)⁻¹))]
  rw [sum_fin_inv_succ_eq_sum_Icc (k.val + 1)]
  simpa only [Nat.add_assoc] using
    (Aux.log_add_one_le_sum_inv (k.val + 1))



theorem two_mul_inv_succ_le_harper1144GaussianLogTiltIncrement
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) (i : Fin n) :
    2 * ((((i.val + 1 : Nat) : Real))⁻¹) <=
      harper1144GaussianLogTiltIncrement variance i := by
  have hden : (0 : Real) < ((i.val + 1 : Nat) : Real) := by positivity
  have hinv : 0 <= ((((i.val + 1 : Nat) : Real))⁻¹) :=
    inv_nonneg.mpr hden.le
  have hv : (1 / 4 : Real) <= (variance i : Real) := by
    exact_mod_cast hlower i
  unfold harper1144GaussianLogTiltIncrement harper1144GaussianLogTiltRate
  rw [div_eq_mul_inv]
  nlinarith



theorem two_mul_log_succ_succ_le_harper1144GaussianLogTiltCumulative
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) (k : Fin n) :
    2 * Real.log ((k.val + 2 : Nat) : Real) <=
      harper1144GaussianLogTiltCumulative variance k := by
  have hsum :
      ∑ i ∈ Finset.Iic k, 2 * ((((i.val + 1 : Nat) : Real))⁻¹) <=
        ∑ i ∈ Finset.Iic k,
          harper1144GaussianLogTiltIncrement variance i := by
    exact Finset.sum_le_sum fun i _hi =>
      two_mul_inv_succ_le_harper1144GaussianLogTiltIncrement
        variance hlower i
  have hlog := log_nat_succ_succ_le_sum_Iic_inv_succ k
  unfold harper1144GaussianLogTiltCumulative
  rw [← Finset.mul_sum] at hsum
  linarith


theorem harperPathPartialSum_harper1144GaussianLogTiltDown
    {n : Nat} (variance : Fin n -> NNReal)
    (omega : Fin n -> Real) (k : Fin n) :
    Problem520.harperPathPartialSum
        (harper1144GaussianLogTiltDown variance omega) k =
      Problem520.harperPathPartialSum omega k -
        harper1144GaussianLogTiltCumulative variance k := by
  unfold Problem520.harperPathPartialSum harper1144GaussianLogTiltDown
    harper1144GaussianLogTiltCumulative
  rw [Finset.sum_sub_distrib]


def harper1144GaussianLogUpperEvent (n : Nat) : Set (Fin n -> Real) :=
  Problem520.gaussianWalkTimeBarrierSet n 0
    (fun k => (1 / 2 : Real) -
      2 * Real.log ((k.val + 1 : Nat) : Real))




theorem harper1144GaussianLogTiltDown_mem_upper_of_flat
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (omega : Fin n -> Real)
    (homega : omega ∈ Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real)) :
    harper1144GaussianLogTiltDown variance omega ∈
      harper1144GaussianLogUpperEvent n := by
  unfold harper1144GaussianLogUpperEvent
  apply Problem520.gaussianWalkTimeBarrierSurvives_of_partialSum_le
  intro k
  have hflat := harperPathPartialSum_le_of_gaussianWalkSurvives
    n (1 / 2 : Real) omega homega k
  have hshift :=
    two_mul_log_succ_succ_le_harper1144GaussianLogTiltCumulative
      variance hlower k
  have hnat : (0 : Real) < ((k.val + 1 : Nat) : Real) := by positivity
  have harg : ((k.val + 1 : Nat) : Real) <=
      ((k.val + 2 : Nat) : Real) := by norm_num
  have hlog : Real.log ((k.val + 1 : Nat) : Real) <=
      Real.log ((k.val + 2 : Nat) : Real) :=
    Real.log_le_log hnat harg
  rw [zero_add,
    harperPathPartialSum_harper1144GaussianLogTiltDown]
  linarith



theorem harperPathPartialSum_logTiltDown_le_of_flat
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (omega : Fin n -> Real)
    (homega : omega ∈ Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real))
    (k : Fin n) :
    Problem520.harperPathPartialSum
        (harper1144GaussianLogTiltDown variance omega) k <=
      (1 / 2 : Real) -
        2 * Real.log ((k.val + 1 : Nat) : Real) := by
  have hflat := harperPathPartialSum_le_of_gaussianWalkSurvives
    n (1 / 2 : Real) omega homega k
  have hshift :=
    two_mul_log_succ_succ_le_harper1144GaussianLogTiltCumulative
      variance hlower k
  have hnat : (0 : Real) < ((k.val + 1 : Nat) : Real) := by positivity
  have harg : ((k.val + 1 : Nat) : Real) <=
      ((k.val + 2 : Nat) : Real) := by norm_num
  have hlog : Real.log ((k.val + 1 : Nat) : Real) <=
      Real.log ((k.val + 2 : Nat) : Real) :=
    Real.log_le_log hnat harg
  rw [harperPathPartialSum_harper1144GaussianLogTiltDown]
  linarith



theorem sum_harper1144GaussianLogTiltRate_sq_mul_variance_le
    {n : Nat} (variance : Fin n -> NNReal)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (∑ i : Fin n,
        harper1144GaussianLogTiltRate i ^ 2 * (variance i : Real)) <= 64 := by
  have hterm : ∀ i : Fin n,
      harper1144GaussianLogTiltRate i ^ 2 * (variance i : Real) <=
        32 * (((((i.val + 1 : Nat) : Real) ^ 2))⁻¹) := by
    intro i
    have hden : (0 : Real) < ((i.val + 1 : Nat) : Real) := by positivity
    have hv : (variance i : Real) <= (1 / 2 : Real) := by
      exact_mod_cast hupper i
    have hinvSq : 0 <= (((((i.val + 1 : Nat) : Real) ^ 2))⁻¹) := by
      positivity
    unfold harper1144GaussianLogTiltRate
    rw [div_pow, show (8 : Real) ^ 2 = 64 by norm_num]
    rw [div_eq_mul_inv]
    nlinarith
  calc
    (∑ i : Fin n,
        harper1144GaussianLogTiltRate i ^ 2 * (variance i : Real)) <=
        ∑ i : Fin n,
          32 * (((((i.val + 1 : Nat) : Real) ^ 2))⁻¹) :=
      Finset.sum_le_sum fun i _hi => hterm i
    _ = 32 *
        (∑ i ∈ Finset.range n,
          (((((i + 1 : Nat) : Real) ^ 2))⁻¹)) := by
      rw [← Finset.mul_sum]
      rw [show (∑ i : Fin n,
          (((((i.val + 1 : Nat) : Real) ^ 2))⁻¹)) =
          ∑ i ∈ Finset.range n,
            (((((i + 1 : Nat) : Real) ^ 2))⁻¹) by
        simpa using (Fin.sum_univ_eq_sum_range
          (fun i : Nat => (((((i + 1 : Nat) : Real) ^ 2))⁻¹)) n)]
    _ <= 32 * 2 := by
      exact mul_le_mul_of_nonneg_left
        (Problem520.sum_range_inv_nat_succ_sq_le_two n) (by norm_num)
    _ = 64 := by norm_num





theorem pi_withDensity_fintype_prod
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ ν : ι -> Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)]
    (f : ι -> α -> ENNReal) (hf : ∀ i, Measurable (f i))
    (hν : ∀ i, ν i = (μ i).withDensity (f i)) :
    Measure.pi ν = (Measure.pi μ).withDensity
      (fun omega => ∏ i, f i (omega i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let X : ι -> (ι -> α) -> ENNReal := fun i omega =>
    (s i).indicator (f i) (omega i)
  have hXmeas : ∀ i, Measurable (X i) := by
    intro i
    exact ((hf i).indicator (hs i)).comp (measurable_pi_apply i)
  have hXindep : iIndepFun X (Measure.pi μ) := by
    exact iIndepFun_pi
      (X := fun i x => (s i).indicator (f i) x)
      (fun i => ((hf i).indicator (hs i)).aemeasurable)
  have hfactor := lintegral_prod_eq_prod_lintegral_of_indepFun
    (Finset.univ : Finset ι) X hXindep hXmeas
  rw [show (fun omega : ι -> α =>
      (Set.univ.pi s).indicator (fun omega => ∏ i, f i (omega i)) omega) =
      (fun omega => ∏ i, X i omega) by
    funext omega
    by_cases homega : omega ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem homega]
      apply Finset.prod_congr rfl
      intro i _hi
      simp only [X, Set.indicator_of_mem (homega i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem homega]
      have : ∃ i, omega i ∉ s i := by
        simpa only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall]
          using homega
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      change (s i).indicator (f i) (omega i) = 0
      exact Set.indicator_of_notMem hi (f i)]
  rw [hfactor]
  apply Finset.prod_congr rfl
  intro i _hi
  have hmp := measurePreserving_eval μ i
  rw [show (∫⁻ omega : ι -> α, X i omega ∂Measure.pi μ) =
      ∫⁻ x : α, (s i).indicator (f i) x ∂μ i by
    simpa only [X, Function.comp_apply] using
      hmp.lintegral_comp ((hf i).indicator (hs i))]
  rw [lintegral_indicator (hs i)]
  rw [← withDensity_apply (f i) (hs i)]
  rw [← hν i]



theorem gaussianPDFReal_neg_variance_tilt
    (v : NNReal) (hv : v ≠ 0) (lambda x : Real) :
    gaussianPDFReal 0 v x *
        Real.exp (-lambda * x -
          (1 / 2 : Real) * lambda ^ 2 * (v : Real)) =
      gaussianPDFReal (-(lambda * (v : Real))) v x := by
  have hvR : (v : Real) ≠ 0 := by exact_mod_cast hv
  unfold gaussianPDFReal
  rw [mul_assoc, ← Real.exp_add]
  congr 1
  apply Real.exp_injective
  field_simp
  ring


theorem gaussianPDF_neg_variance_tilt
    (v : NNReal) (hv : v ≠ 0) (lambda x : Real) :
    gaussianPDF 0 v x *
        ENNReal.ofReal
          (Real.exp (-lambda * x -
            (1 / 2 : Real) * lambda ^ 2 * (v : Real))) =
      gaussianPDF (-(lambda * (v : Real))) v x := by
  rw [gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]
  congr 1
  exact gaussianPDFReal_neg_variance_tilt v hv lambda x



theorem gaussianReal_neg_variance_tilt_withDensity
    (v : NNReal) (hv : v ≠ 0) (lambda : Real) :
    gaussianReal (-(lambda * (v : Real))) v =
      (gaussianReal 0 v).withDensity (fun x =>
        ENNReal.ofReal
          (Real.exp (-lambda * x -
            (1 / 2 : Real) * lambda ^ 2 * (v : Real)))) := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv]
  rw [← withDensity_mul volume (measurable_gaussianPDF 0 v) (by fun_prop)]
  congr 1
  funext x
  simpa only [Pi.mul_apply] using
    (gaussianPDF_neg_variance_tilt v hv lambda x).symm



def harper1144GaussianLogTiltDensity {n : Nat}
    (variance : Fin n -> NNReal) (i : Fin n) (x : Real) : ENNReal :=
  ENNReal.ofReal (Real.exp
    (-harper1144GaussianLogTiltRate i * x -
      (1 / 2 : Real) * harper1144GaussianLogTiltRate i ^ 2 *
        (variance i : Real)))

theorem measurable_harper1144GaussianLogTiltDensity {n : Nat}
    (variance : Fin n -> NNReal) (i : Fin n) :
    Measurable (harper1144GaussianLogTiltDensity variance i) := by
  unfold harper1144GaussianLogTiltDensity
  fun_prop


def harper1144GaussianLogTiltLinear {n : Nat}
    (omega : Fin n -> Real) : Real :=
  ∑ i, harper1144GaussianLogTiltRate i * omega i


def harper1144GaussianLogTiltEnergy {n : Nat}
    (variance : Fin n -> NNReal) : Real :=
  ∑ i, harper1144GaussianLogTiltRate i ^ 2 * (variance i : Real)



theorem prod_harper1144GaussianLogTiltDensity_eq_exp
    {n : Nat} (variance : Fin n -> NNReal) (omega : Fin n -> Real) :
    (∏ i, harper1144GaussianLogTiltDensity variance i (omega i)) =
      ENNReal.ofReal (Real.exp
        (-harper1144GaussianLogTiltLinear omega -
          (1 / 2 : Real) * harper1144GaussianLogTiltEnergy variance)) := by
  unfold harper1144GaussianLogTiltDensity
    harper1144GaussianLogTiltLinear harper1144GaussianLogTiltEnergy
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun i _hi => (Real.exp_pos _).le)]
  rw [← Real.exp_sum]
  congr 2
  rw [Finset.sum_sub_distrib]
  rw [show (∑ x : Fin n,
      -harper1144GaussianLogTiltRate x * omega x) =
      -(∑ x : Fin n, harper1144GaussianLogTiltRate x * omega x) by
    calc
      (∑ x : Fin n,
          -harper1144GaussianLogTiltRate x * omega x) =
          ∑ x : Fin n,
            -(harper1144GaussianLogTiltRate x * omega x) := by
        apply Finset.sum_congr rfl
        intro x _hx
        ring
      _ = -(∑ x : Fin n,
          harper1144GaussianLogTiltRate x * omega x) := by
        simpa using
          (Finset.sum_neg_distrib
            (s := Finset.univ)
            (fun x : Fin n =>
              harper1144GaussianLogTiltRate x * omega x))]
  rw [show (∑ x : Fin n,
      (1 / 2 : Real) * harper1144GaussianLogTiltRate x ^ 2 *
        (variance x : Real)) =
      (1 / 2 : Real) * ∑ x : Fin n,
        harper1144GaussianLogTiltRate x ^ 2 * (variance x : Real) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _hx
    ring]


theorem pi_gaussianReal_neg_logTilt_eq_withDensity
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) :
    Measure.pi (fun i : Fin n =>
        gaussianReal (-harper1144GaussianLogTiltIncrement variance i)
          (variance i)) =
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).withDensity
        (fun omega => ∏ i,
          harper1144GaussianLogTiltDensity variance i (omega i)) := by
  apply pi_withDensity_fintype_prod
  · exact fun i => measurable_harper1144GaussianLogTiltDensity variance i
  · intro i
    have hvi : variance i ≠ 0 := by
      intro hzero
      have h := hlower i
      simp [hzero] at h
    exact gaussianReal_neg_variance_tilt_withDensity
        (variance i) hvi (harper1144GaussianLogTiltRate i)


theorem pi_gaussianReal_neg_logTilt_eq_withDensity_exp
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) :
    Measure.pi (fun i : Fin n =>
        gaussianReal (-harper1144GaussianLogTiltIncrement variance i)
          (variance i)) =
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).withDensity
        (fun omega => ENNReal.ofReal (Real.exp
          (-harper1144GaussianLogTiltLinear omega -
            (1 / 2 : Real) * harper1144GaussianLogTiltEnergy variance))) := by
  rw [pi_gaussianReal_neg_logTilt_eq_withDensity variance hlower]
  congr 1
  funext omega
  exact prod_harper1144GaussianLogTiltDensity_eq_exp variance omega



theorem measurable_harper1144GaussianLogTiltLinear {n : Nat} :
    Measurable (@harper1144GaussianLogTiltLinear n) := by
  unfold harper1144GaussianLogTiltLinear
  fun_prop




def harper1144GaussianLogTiltTargetEvent {n : Nat}
    (variance : Fin n -> NNReal) (B : Real) : Set (Fin n -> Real) :=
  harper1144GaussianLogBallotCoreEvent n ∩
    {omega | -B <= harper1144GaussianLogTiltLinear omega +
      (1 / 2 : Real) * harper1144GaussianLogTiltEnergy variance}

theorem measurableSet_harper1144GaussianLogTiltTargetEvent {n : Nat}
    (variance : Fin n -> NNReal) (B : Real) :
    MeasurableSet (harper1144GaussianLogTiltTargetEvent variance B) := by
  exact (measurableSet_harper1144GaussianLogBallotCoreEvent n).inter
    (measurableSet_le measurable_const
      (measurable_harper1144GaussianLogTiltLinear.add measurable_const))



theorem harper1144GaussianLogTiltDensity_exp_le_of_mem_target
    {n : Nat} (variance : Fin n -> NNReal) (B : Real)
    {omega : Fin n -> Real}
    (homega : omega ∈ harper1144GaussianLogTiltTargetEvent variance B) :
    ENNReal.ofReal (Real.exp
        (-harper1144GaussianLogTiltLinear omega -
          (1 / 2 : Real) * harper1144GaussianLogTiltEnergy variance)) <=
      ENNReal.ofReal (Real.exp B) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hlinear := homega.2
  change -B <= harper1144GaussianLogTiltLinear omega +
    (1 / 2 : Real) * harper1144GaussianLogTiltEnergy variance at hlinear
  linarith



theorem withDensity_apply_le_const_mul
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : Set α) (hA : MeasurableSet A) (f : α -> ENNReal) (C : ENNReal)
    (hf : ∀ x ∈ A, f x <= C) :
    μ.withDensity f A <= C * μ A := by
  rw [withDensity_apply f hA]
  calc
    (∫⁻ x in A, f x ∂μ) <= ∫⁻ _x in A, C ∂μ := by
      exact setLIntegral_mono' hA hf
    _ = C * μ A := setLIntegral_const A C



theorem pi_gaussianReal_neg_logTilt_target_le
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) (B : Real) :
    Measure.pi (fun i : Fin n =>
        gaussianReal (-harper1144GaussianLogTiltIncrement variance i)
          (variance i))
        (harper1144GaussianLogTiltTargetEvent variance B) <=
      ENNReal.ofReal (Real.exp B) *
        Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
          (harper1144GaussianLogTiltTargetEvent variance B) := by
  rw [pi_gaussianReal_neg_logTilt_eq_withDensity_exp variance hlower]
  exact withDensity_apply_le_const_mul _ _
    (measurableSet_harper1144GaussianLogTiltTargetEvent variance B) _ _
    (fun omega homega =>
      harper1144GaussianLogTiltDensity_exp_le_of_mem_target
        variance B homega)




def harper1144GaussianLogTiltSourceEvent {n : Nat}
    (variance : Fin n -> NNReal) (B : Real) : Set (Fin n -> Real) :=
  Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) ∩
    harper1144GaussianLogTiltDown variance ⁻¹'
      harper1144GaussianLogTiltTargetEvent variance B




def harper1144GaussianLogTiltCertificateEvent {n : Nat}
    (variance : Fin n -> NNReal) (B : Real) : Set (Fin n -> Real) :=
  {omega |
    omega ∈ Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) ∧
    (∀ k : Fin n,
      -32 * ((k.val + 1 : Nat) : Real) <=
        Problem520.harperPathPartialSum
          (harper1144GaussianLogTiltDown variance omega) k) ∧
    -B <= harper1144GaussianLogTiltLinear
        (harper1144GaussianLogTiltDown variance omega) +
      (1 / 2 : Real) * harper1144GaussianLogTiltEnergy variance}




theorem harper1144GaussianLogTiltCertificateEvent_subset_source
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) (B : Real) :
    harper1144GaussianLogTiltCertificateEvent variance B ⊆
      harper1144GaussianLogTiltSourceEvent variance B := by
  intro omega homega
  refine ⟨homega.1, ?_⟩
  refine ⟨?_, homega.2.2⟩
  intro k
  exact ⟨homega.2.1 k,
    harperPathPartialSum_logTiltDown_le_of_flat
      variance hlower omega homega.1 k⟩



theorem pi_gaussianReal_neg_logTilt_target_eq_preimage
    {n : Nat} (variance : Fin n -> NNReal) (B : Real) :
    Measure.pi (fun i : Fin n =>
        gaussianReal (-harper1144GaussianLogTiltIncrement variance i)
          (variance i))
        (harper1144GaussianLogTiltTargetEvent variance B) =
      Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
        (harper1144GaussianLogTiltDown variance ⁻¹'
          harper1144GaussianLogTiltTargetEvent variance B) := by
  rw [← map_pi_harper1144GaussianLogTiltDown variance]
  exact Measure.map_apply
    (measurable_harper1144GaussianLogTiltDown variance)
    (measurableSet_harper1144GaussianLogTiltTargetEvent variance B)




theorem pi_gaussianReal_logTiltSource_le_exp_mul_core
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) (B : Real) :
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
        (harper1144GaussianLogTiltSourceEvent variance B) <=
      ENNReal.ofReal (Real.exp B) *
        Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
          (harper1144GaussianLogBallotCoreEvent n) := by
  let P : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  let T := harper1144GaussianLogTiltDown variance
  let A := harper1144GaussianLogTiltTargetEvent variance B
  have hsource : harper1144GaussianLogTiltSourceEvent variance B ⊆ T ⁻¹' A :=
    fun _omega homega => homega.2
  have hmonoSource :
      P (harper1144GaussianLogTiltSourceEvent variance B) <= P (T ⁻¹' A) :=
    measure_mono hsource
  have hshift := pi_gaussianReal_neg_logTilt_target_le
    variance hlower B
  have hmap := pi_gaussianReal_neg_logTilt_target_eq_preimage variance B
  have htarget : A ⊆ harper1144GaussianLogBallotCoreEvent n :=
    fun _omega homega => homega.1
  have hmonoTarget : P A <= P (harper1144GaussianLogBallotCoreEvent n) :=
    measure_mono htarget
  calc
    P (harper1144GaussianLogTiltSourceEvent variance B) <=
        P (T ⁻¹' A) := hmonoSource
    _ = Measure.pi (fun i : Fin n =>
          gaussianReal (-harper1144GaussianLogTiltIncrement variance i)
            (variance i)) A := by
      simpa only [P, T, A] using hmap.symm
    _ <= ENNReal.ofReal (Real.exp B) * P A := by
      simpa only [P, A] using hshift
    _ <= ENNReal.ofReal (Real.exp B) *
        P (harper1144GaussianLogBallotCoreEvent n) := by
      exact mul_le_mul_right hmonoTarget _



theorem pi_gaussianReal_logTiltCertificate_le_exp_mul_core
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i) (B : Real) :
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
        (harper1144GaussianLogTiltCertificateEvent variance B) <=
      ENNReal.ofReal (Real.exp B) *
        Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
          (harper1144GaussianLogBallotCoreEvent n) := by
  exact (measure_mono
      (harper1144GaussianLogTiltCertificateEvent_subset_source
        variance hlower B)).trans
    (pi_gaussianReal_logTiltSource_le_exp_mul_core variance hlower B)


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCorrelatedGaussianBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section
















theorem sum_range_succ_mul_half_pow_eq (n : Nat) :
    (∑ i ∈ Finset.range n,
        (((i + 1 : Nat) : Real) * (1 / 2 : Real) ^ i)) =
      4 - (((2 * n + 4 : Nat) : Real) * (1 / 2 : Real) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      ring

theorem sum_range_succ_mul_half_pow_le_four (n : Nat) :
    (∑ i ∈ Finset.range n,
        (((i + 1 : Nat) : Real) * (1 / 2 : Real) ^ i)) ≤ 4 := by
  rw [sum_range_succ_mul_half_pow_eq]
  have hnonneg : 0 ≤
      (((2 * n + 4 : Nat) : Real) * (1 / 2 : Real) ^ n) := by
    positivity
  linarith



theorem abs_coordinate_le_of_linear_partialSum_guard
    {n : Nat} (omega : Fin n → Real)
    (hlower : ∀ k : Fin n,
      -64 * (((k.val + 1 : Nat) : Real)) ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 1)
    (i : Fin n) :
    |omega i| ≤ 128 * (((i.val + 1 : Nat) : Real)) := by
  have habsSum (k : Fin n) :
      |Problem520.harperPathPartialSum omega k| ≤
        64 * (((k.val + 1 : Nat) : Real)) := by
    rw [abs_le]
    constructor
    · nlinarith [hlower k]
    · have hk : (1 : Real) ≤
          64 * (((k.val + 1 : Nat) : Real)) := by
        have : (1 : Real) ≤ ((k.val + 1 : Nat) : Real) := by
          exact_mod_cast (show 1 ≤ k.val + 1 by omega)
        nlinarith
      exact (hupper k).trans hk
  by_cases hi : i.val = 0
  · have hset : Finset.Iic i = {i} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro hji
        apply Fin.eq_of_val_eq
        have hj0 : j.val = 0 := by omega
        exact hj0.trans hi.symm
      · rintro rfl
        exact le_rfl
    have hiBound := habsSum i
    unfold Problem520.harperPathPartialSum at hiBound
    rw [hset, Finset.sum_singleton] at hiBound
    have hiCast : (((i.val + 1 : Nat) : Real)) = 1 := by
      rw [hi]
      norm_num
    rw [hiCast] at hiBound ⊢
    linarith
  · let p : Fin n := ⟨i.val - 1, by omega⟩
    have hset : Finset.Iic i = insert i (Finset.Iic p) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          change j.val ≤ p.val
          dsimp only [p]
          have hval : j.val < i.val := by
            have hle : j.val ≤ i.val := hj
            have hne : j.val ≠ i.val := by
              intro heq
              exact hji (Fin.eq_of_val_eq heq)
            omega
          omega
      · rintro (rfl | hj)
        · exact le_rfl
        · exact hj.trans (by
            change p.val ≤ i.val
            dsimp only [p]
            omega)
    have hinot : i ∉ Finset.Iic p := by
      simp only [Finset.mem_Iic]
      change ¬ i.val ≤ p.val
      dsimp only [p]
      omega
    have hsplit :
        Problem520.harperPathPartialSum omega i =
          omega i + Problem520.harperPathPartialSum omega p := by
      unfold Problem520.harperPathPartialSum
      rw [hset, Finset.sum_insert hinot]
    have hcoord : omega i =
        Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p := by
      linarith
    rw [hcoord]
    calc
      |Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p| ≤
          |Problem520.harperPathPartialSum omega i| +
            |Problem520.harperPathPartialSum omega p| := abs_sub _ _
      _ ≤ 64 * (((i.val + 1 : Nat) : Real)) +
          64 * (((p.val + 1 : Nat) : Real)) := by
        exact add_le_add (habsSum i) (habsSum p)
      _ ≤ 128 * (((i.val + 1 : Nat) : Real)) := by
        have hp : p.val + 1 ≤ i.val + 1 := by
          dsimp only [p]
          omega
        exact_mod_cast (show
          64 * (i.val + 1) + 64 * (p.val + 1) ≤
            128 * (i.val + 1) by omega)



theorem abs_partialSum_mul_le_of_geometric_coefficients
    {n : Nat} (lambda omega : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val)
    (hlower : ∀ k : Fin n,
      -64 * (((k.val + 1 : Nat) : Real)) ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 1)
    (k : Fin n) :
    |Problem520.harperPathPartialSum (fun i ↦ lambda i * omega i) k| ≤
      512 * L := by
  unfold Problem520.harperPathPartialSum
  calc
    |∑ i ∈ Finset.Iic k, lambda i * omega i| ≤
        ∑ i ∈ Finset.Iic k, |lambda i * omega i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Iic k,
        (128 * L) *
          ((((i.val + 1 : Nat) : Real)) *
            (1 / 2 : Real) ^ i.val) := by
      gcongr with i hi
      rw [abs_mul]
      have homega := abs_coordinate_le_of_linear_partialSum_guard
        omega hlower hupper i
      have hpow : 0 ≤ (1 / 2 : Real) ^ i.val := by positivity
      calc
        |lambda i| * |omega i| ≤
            (L * (1 / 2 : Real) ^ i.val) *
              (128 * (((i.val + 1 : Nat) : Real))) := by
          exact mul_le_mul (hlambda i) homega (abs_nonneg _)
            (mul_nonneg hL hpow)
        _ = (128 * L) *
            ((((i.val + 1 : Nat) : Real)) *
              (1 / 2 : Real) ^ i.val) := by ring
    _ = (128 * L) *
        (∑ i ∈ Finset.range (k.val + 1),
          (((i + 1 : Nat) : Real) * (1 / 2 : Real) ^ i)) := by
      rw [Finset.mul_sum]
      change Problem520.harperPathPartialSum
          (fun i : Fin n ↦
            (128 * L) *
              ((((i.val + 1 : Nat) : Real)) *
                (1 / 2 : Real) ^ i.val)) k = _
      rw [Problem520.harperPathPartialSum_eq_sum_prefix]
      change (∑ i : Fin (k.val + 1),
        (128 * L) *
          ((((i.val + 1 : Nat) : Real)) *
            (1 / 2 : Real) ^ i.val)) = _
      exact Fin.sum_univ_eq_sum_range
        (fun i : Nat ↦
          (128 * L) *
            ((((i + 1 : Nat) : Real)) * (1 / 2 : Real) ^ i))
        (k.val + 1)
    _ ≤ (128 * L) * 4 := by
      exact mul_le_mul_of_nonneg_left
        (sum_range_succ_mul_half_pow_le_four (k.val + 1))
        (mul_nonneg (by norm_num) hL)
    _ = 512 * L := by ring




def harperLinearGuardPathEvent (n : Nat) : Set (Fin n → Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k ↦ -64 * (((k.val + 1 : Nat) : Real)))
    (fun _ ↦ 1)

theorem measurableSet_harperLinearGuardPathEvent (n : Nat) :
    MeasurableSet (harperLinearGuardPathEvent n) := by
  exact Problem520.measurableSet_harperPartialSumBarrierSet _ _


def harperGaussianRegressionMap {n : Nat} (lambda : Fin n → Real)
    (z : (Fin n → Real) × (Fin n → Real)) :
    (Fin n → Real) × (Fin n → Real) :=
  (z.1, fun i ↦ lambda i * z.1 i + z.2 i)

theorem measurable_harperGaussianRegressionMap
    {n : Nat} (lambda : Fin n → Real) :
    Measurable (harperGaussianRegressionMap lambda) := by
  unfold harperGaussianRegressionMap
  apply measurable_fst.prodMk
  refine Measurable.of_eval fun i ↦ ?_
  exact (measurable_const.mul
      ((measurable_pi_apply i).comp measurable_fst)).add
    ((measurable_pi_apply i).comp measurable_snd)


noncomputable def harperGaussianRegressionSource
    {n : Nat} (variance residualVariance : Fin n → NNReal) :
    Measure ((Fin n → Real) × (Fin n → Real)) :=
  (Measure.pi (fun i ↦ gaussianReal 0 (variance i))).prod
    (Measure.pi (fun i ↦ gaussianReal 0 (residualVariance i)))

instance harperGaussianRegressionSource_isProbabilityMeasure
    {n : Nat} (variance residualVariance : Fin n → NNReal) :
    IsProbabilityMeasure
      (harperGaussianRegressionSource variance residualVariance) := by
  unfold harperGaussianRegressionSource
  infer_instance


noncomputable def harperRegressedGaussianTwoWalkMeasure
    {n : Nat} (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) :
    Measure ((Fin n → Real) × (Fin n → Real)) :=
  Measure.map (harperGaussianRegressionMap lambda)
    (harperGaussianRegressionSource variance residualVariance)

instance harperRegressedGaussianTwoWalkMeasure_isProbabilityMeasure
    {n : Nat} (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) :
    IsProbabilityMeasure
      (harperRegressedGaussianTwoWalkMeasure
        variance residualVariance lambda) := by
  unfold harperRegressedGaussianTwoWalkMeasure
  exact Measure.isProbabilityMeasure_map
    (measurable_harperGaussianRegressionMap lambda).aemeasurable



theorem preimage_regression_pair_guard_subset_survival_product
    {n : Nat} (lambda : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val) :
    harperGaussianRegressionMap lambda ⁻¹'
        (harperLinearGuardPathEvent n ×ˢ harperLinearGuardPathEvent n) ⊆
      harperLinearGuardPathEvent n ×ˢ
        Problem520.gaussianWalkSurvivalSet n (1 + 512 * L) := by
  intro z hz
  have hx : z.1 ∈ harperLinearGuardPathEvent n := hz.1
  have hy : (fun i ↦ lambda i * z.1 i + z.2 i) ∈
      harperLinearGuardPathEvent n := hz.2
  refine ⟨hx, ?_⟩
  change Problem520.gaussianWalkSurvives n (1 + 512 * L) z.2
  rw [gaussianWalkSurvives_iff_harperPathPartialSum_le]
  intro k
  have hxlower : ∀ j : Fin n,
      -64 * (((j.val + 1 : Nat) : Real)) ≤
        Problem520.harperPathPartialSum z.1 j := fun j ↦
    (Problem520.mem_harperPartialSumBarrierSet.mp hx j).1
  have hxupper : ∀ j : Fin n,
      Problem520.harperPathPartialSum z.1 j ≤ 1 := fun j ↦
    (Problem520.mem_harperPartialSumBarrierSet.mp hx j).2
  have hyupper :=
    (Problem520.mem_harperPartialSumBarrierSet.mp hy k).2
  have hdrift := abs_partialSum_mul_le_of_geometric_coefficients
    lambda z.1 L hL hlambda hxlower hxupper k
  have hsplit :
      Problem520.harperPathPartialSum
          (fun i ↦ lambda i * z.1 i + z.2 i) k =
        Problem520.harperPathPartialSum
            (fun i ↦ lambda i * z.1 i) k +
          Problem520.harperPathPartialSum z.2 k := by
    unfold Problem520.harperPathPartialSum
    rw [Finset.sum_add_distrib]
  rw [hsplit] at hyupper
  have hdriftLower :
      -512 * L ≤ Problem520.harperPathPartialSum
        (fun i ↦ lambda i * z.1 i) k := by
    rw [abs_le] at hdrift
    nlinarith [hdrift.1]
  linarith



theorem harperRegressedGaussianTwoWalk_linearGuard_probability_le
    {n : Nat} (hn : 0 < n)
    (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val)
    (hvarianceLower : ∀ i, (1 / 4 : NNReal) ≤ variance i)
    (hvarianceUpper : ∀ i, variance i ≤ (1 / 2 : NNReal))
    (hresidualLower : ∀ i, (1 / 4 : NNReal) ≤ residualVariance i)
    (hresidualUpper : ∀ i, residualVariance i ≤ (1 / 2 : NNReal)) :
    (harperRegressedGaussianTwoWalkMeasure
        variance residualVariance lambda).real
      (harperLinearGuardPathEvent n ×ˢ harperLinearGuardPathEvent n) ≤
        (12288 * (512 * L + 3)) * (n : Real)⁻¹ := by
  let P := Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))
  let Q := Measure.pi
    (fun i : Fin n ↦ gaussianReal 0 (residualVariance i))
  let G := harperLinearGuardPathEvent n
  let H := Problem520.gaussianWalkSurvivalSet n (1 + 512 * L)
  have hGmeas : MeasurableSet G :=
    measurableSet_harperLinearGuardPathEvent n
  have hpairMeas : MeasurableSet (G ×ˢ G) := hGmeas.prod hGmeas
  have hmap :
      (harperRegressedGaussianTwoWalkMeasure
          variance residualVariance lambda).real (G ×ˢ G) =
        (P.prod Q).real
          (harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G)) := by
    unfold harperRegressedGaussianTwoWalkMeasure
      harperGaussianRegressionSource
    exact map_measureReal_apply
      (measurable_harperGaussianRegressionMap lambda) hpairMeas
  have hsubset :
      harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G) ⊆ G ×ˢ H := by
    simpa only [G, H] using
      preimage_regression_pair_guard_subset_survival_product
        lambda L hL hlambda
  have hfirstSubset : G ⊆ Problem520.gaussianWalkSurvivalSet n 1 := by
    intro omega homega
    change Problem520.gaussianWalkSurvives n 1 omega
    rw [gaussianWalkSurvives_iff_harperPathPartialSum_le]
    intro k
    exact (Problem520.mem_harperPartialSumBarrierSet.mp homega k).2
  have hfirst : P.real G ≤ 192 / Real.sqrt (n : Real) := by
    calc
      P.real G ≤ P.real (Problem520.gaussianWalkSurvivalSet n 1) :=
        measureReal_mono hfirstSubset
      _ ≤ 64 * (1 + 2) / Real.sqrt (n : Real) := by
        simpa only [P] using
          Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
            n hn variance (by norm_num) hvarianceLower hvarianceUpper
      _ = 192 / Real.sqrt (n : Real) := by ring
  have hcapNonneg : 0 ≤ 1 + 512 * L := by positivity
  have hsecond : Q.real H ≤
      64 * (512 * L + 3) / Real.sqrt (n : Real) := by
    have hbase :=
      Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
        n hn residualVariance hcapNonneg hresidualLower hresidualUpper
    simpa only [Q, H, show 1 + 512 * L + 2 = 512 * L + 3 by ring]
      using hbase
  have hproduct : (P.prod Q).real (G ×ˢ H) = P.real G * Q.real H := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  change (harperRegressedGaussianTwoWalkMeasure
      variance residualVariance lambda).real (G ×ˢ G) ≤ _
  rw [hmap]
  calc
    (P.prod Q).real
        (harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G)) ≤
      (P.prod Q).real (G ×ˢ H) := measureReal_mono hsubset
    _ = P.real G * Q.real H := hproduct
    _ ≤ (192 / Real.sqrt (n : Real)) *
        (64 * (512 * L + 3) / Real.sqrt (n : Real)) :=
      mul_le_mul hfirst hsecond measureReal_nonneg (by positivity)
    _ = (12288 * (512 * L + 3)) * (n : Real)⁻¹ := by
      rw [div_mul_div_comm, ← pow_two (Real.sqrt (n : Real)),
        Real.sq_sqrt hnR.le]
      field_simp
      ring

end
end Problem1144
end Erdos

end
