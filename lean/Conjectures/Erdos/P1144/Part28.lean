import Conjectures.Erdos.P1144.Part27
import Conjectures.Erdos.P1144.Part22
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part26
import Mathlib.Probability.Moments.SubGaussian
import Conjectures.Erdos.P1144.Part18
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Erdos.P1144.Part19

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceBarrierMoments.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable section















theorem candidate_mixedEuler_le_barrier_residual
    {ι : Type*} [Fintype ι] (y : ℕ)
    (A : ι → Finset (Problem520.HarperPrimeIndex y)) (t B : ι → ℝ)
    (η : Problem520.HarperPrimeCube y)
    (hgood : ∀ i, (∏ p ∈ A i,
      Problem520.harperCoordinateFactor p.1 (t i) (η p)) ≤ B i) :
    (∏ i, ∏ p : Problem520.HarperPrimeIndex y,
      Problem520.harperCoordinateFactor p.1 (t i) (η p)) ≤
      (∏ i, B i) * (∏ p : Problem520.HarperPrimeIndex y,
        ∏ i ∈ Finset.univ.filter (fun i => p ∉ A i),
          Problem520.harperCoordinateFactor p.1 (t i) (η p)) := by
  classical
  let f : ι → Problem520.HarperPrimeIndex y → ℝ :=
    fun i p => Problem520.harperCoordinateFactor p.1 (t i) (η p)
  have hf i p : 0 ≤ f i p :=
    Problem520.harperCoordinateFactor_nonneg p.1 (t i) (η p)
  have hsplit i : (∏ p, f i p) = (∏ p ∈ A i, f i p) *
      ∏ p, if p ∈ A i then 1 else f i p := by
    rw [← show (∏ p : Problem520.HarperPrimeIndex y,
        if p ∈ A i then f i p else 1) = ∏ p ∈ A i, f i p by
      rw [Finset.prod_ite_mem, Finset.univ_inter]]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    split_ifs <;> simp
  have hres : (∏ i, ∏ p : Problem520.HarperPrimeIndex y,
      if p ∈ A i then 1 else f i p) =
      ∏ p : Problem520.HarperPrimeIndex y,
        ∏ i ∈ Finset.univ.filter (fun i => p ∉ A i), f i p := by
    simp only [Finset.prod_filter, ite_not]
    exact Finset.prod_comm
  change (∏ i, ∏ p, f i p) ≤ _
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, hres]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun p _ => hf i p)
      (fun i _ => hgood i))
    (Finset.prod_nonneg fun p _ => Finset.prod_nonneg fun i _ => hf i p)



theorem candidate_integral_barrier_mixedEuler_cube_le
    {ι : Type*} [Fintype ι] (y : ℕ)
    (A : ι → Finset (Problem520.HarperPrimeIndex y)) (t B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) :
    (∫ η, {η | ∀ i, (∏ p ∈ A i,
        Problem520.harperCoordinateFactor p.1 (t i) (η p)) ≤ B i}.indicator
      (fun η => ∏ i, ∏ p : Problem520.HarperPrimeIndex y,
        Problem520.harperCoordinateFactor p.1 (t i) (η p)) η
      ∂Problem520.harperFairCubeLaw y) ≤
      (∏ i, B i) * Real.exp (∑ p : Problem520.HarperPrimeIndex y,
        if 4 ≤ p.1 then candidateEulerMixedExponent p.1
          (Finset.univ.filter (fun i => p ∉ A i)) t
        else (Finset.univ.filter (fun i => p ∉ A i)).card * Real.log 4) := by
  classical
  let I : Problem520.HarperPrimeIndex y → Finset ι :=
    fun p => Finset.univ.filter (fun i => p ∉ A i)
  let R : Problem520.HarperPrimeCube y → ℝ := fun η =>
    ∏ p : Problem520.HarperPrimeIndex y,
      ∏ i ∈ I p, Problem520.harperCoordinateFactor p.1 (t i) (η p)
  have hprodB : 0 ≤ ∏ i, B i := Finset.prod_nonneg fun i _ => hB i
  have hR η : 0 ≤ R η := Finset.prod_nonneg fun p _ =>
    Finset.prod_nonneg fun i _ => Problem520.harperCoordinateFactor_nonneg p.1 (t i) (η p)
  calc
    _ ≤ ∫ η, (∏ i, B i) * R η ∂Problem520.harperFairCubeLaw y := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro η
      simp only [Set.indicator, Set.mem_setOf_eq]
      by_cases hgood : ∀ i, (∏ p ∈ A i,
          Problem520.harperCoordinateFactor p.1 (t i) (η p)) ≤ B i
      · rw [if_pos hgood]
        exact candidate_mixedEuler_le_barrier_residual y A t B η hgood
      · rw [if_neg hgood]
        exact mul_nonneg hprodB (hR η)
    _ = (∏ i, B i) * ∫ η, R η ∂Problem520.harperFairCubeLaw y :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (candidate_integral_mixedEuler_cube_le_all_primes y I t) hprodB



theorem candidate_integral_barrier_mixedEuler_le
    {ι : Type*} [Fintype ι] (y : ℕ)
    (A : ι → Finset (Problem520.HarperPrimeIndex y)) (t B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) :
    (∫ ω, {ω | ∀ i, (∏ p ∈ A i,
        Problem520.harperEulerFactor ω p.1 (t i)) ≤ B i}.indicator
      (fun ω => ∏ i, Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      (∏ i, B i) * Real.exp (∑ p : Problem520.HarperPrimeIndex y,
        if 4 ≤ p.1 then candidateEulerMixedExponent p.1
          (Finset.univ.filter (fun i => p ∉ A i)) t
        else (Finset.univ.filter (fun i => p ∉ A i)).card * Real.log 4) := by
  classical
  have h := candidate_integral_barrier_mixedEuler_cube_le y A t B hB
  rw [Problem520.harperFairCubeLaw,
    ← Problem520.integral_comp_harperPrimeRestriction_mu] at h
  have hfull (ω : Problem520.Omega) :
      (∏ i, Problem520.harperEulerDensity y ω (t i)) =
        ∏ i, ∏ p : Problem520.HarperPrimeIndex y,
          Problem520.harperEulerFactor ω p.1 (t i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact (Finset.prod_coe_sort ((y + 1).primesBelow)
      (fun p => Problem520.harperEulerFactor ω p (t i))).symm
  simp only [Set.indicator, Set.mem_setOf_eq, Problem520.harperCoordinateFactor,
    Problem520.harperPrimeRestriction_apply, Problem520.harperEulerFactor,
    Problem520.ε, hfull] at h ⊢
  exact h



theorem candidate_eulerDensity_eq_primeCube_prefix
    (y c : ℕ) (hc : c ≤ y) (ω : Problem520.Omega) (t : ℝ) :
    Problem520.harperEulerDensity c ω t =
      ∏ p ∈ Finset.univ.filter (fun p : Problem520.HarperPrimeIndex y => p.1 ≤ c),
        Problem520.harperEulerFactor ω p.1 t := by
  classical
  symm
  calc
    _ = ∏ p ∈ (y + 1).primesBelow,
        if p ≤ c then Problem520.harperEulerFactor ω p t else 1 := by
      rw [Finset.prod_filter]
      exact Finset.prod_coe_sort ((y + 1).primesBelow)
        (fun p => if p ≤ c then Problem520.harperEulerFactor ω p t else 1)
    _ = ∏ p ∈ ((y + 1).primesBelow).filter (fun p => p ≤ c),
        Problem520.harperEulerFactor ω p t := (Finset.prod_filter _ _).symm
    _ = Problem520.harperEulerDensity c ω t := by
      unfold Problem520.harperEulerDensity
      congr 1
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · rintro ⟨⟨_, hp⟩, hpc⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hpc, hp⟩
        exact ⟨⟨by omega, hp⟩, by omega⟩




theorem candidate_integral_prefixBarrier_mixedEuler_le
    {ι : Type*} [Fintype ι] (y : ℕ) (c : ι → ℕ) (hc : ∀ i, c i ≤ y)
    (t B : ι → ℝ) (hB : ∀ i, 0 ≤ B i) :
    (∫ ω, {ω | ∀ i, Problem520.harperEulerDensity (c i) ω (t i) ≤ B i}.indicator
      (fun ω => ∏ i, Problem520.harperEulerDensity y ω (t i)) ω ∂Problem520.μ) ≤
      (∏ i, B i) * Real.exp (∑ p : Problem520.HarperPrimeIndex y,
        if 4 ≤ p.1 then candidateEulerMixedExponent p.1
          (Finset.univ.filter (fun i => c i < p.1)) t
        else (Finset.univ.filter (fun i => c i < p.1)).card * Real.log 4) := by
  classical
  have hpref (ω : Problem520.Omega) (i : ι) :=
    (candidate_eulerDensity_eq_primeCube_prefix y (c i) (hc i) ω (t i)).symm
  have h := candidate_integral_barrier_mixedEuler_le y
    (fun i => Finset.univ.filter (fun p : Problem520.HarperPrimeIndex y => p.1 ≤ c i))
    t B hB
  simpa only [hpref, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using h

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceHalfDensityMoments.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144



noncomputable def candidateHalfDensityPairPrimeExponent (p : ℕ) (t v : ℝ) : ℝ :=
  ((1 / 2 : ℝ) - Real.cos (2 * t * Real.log (p : ℝ)) / 4 -
      Real.cos (2 * v * Real.log (p : ℝ)) / 4 +
      Real.cos ((t - v) * Real.log (p : ℝ)) / 2 +
      Real.cos ((t + v) * Real.log (p : ℝ)) / 2) / p

private theorem sqrt_factor_le_exp (ω : Problem520.Omega) {p : ℕ}
    (hp : p.Prime) (hp4 : 4 ≤ p) (t : ℝ) :
    Real.sqrt (Problem520.harperEulerFactor ω p t) ≤
      Real.exp (Problem520.ε ω p * Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) -
        Real.cos (2 * (t * Real.log (p : ℝ))) / (2 * p) +
        (2 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
  have h := (abs_le.mp (Problem520.abs_harperLogPrimeIncrement_sub_main_le ω hp4 t)).2
  rw [Problem520.harperLogPrimeIncrement_eq_half_log_factor] at h
  have hlog : Real.log (Real.sqrt (Problem520.harperEulerFactor ω p t)) ≤
      Problem520.ε ω p * Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) -
        Real.cos (2 * (t * Real.log (p : ℝ))) / (2 * p) +
        (2 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
    rw [Real.log_sqrt (Problem520.harperEulerFactor_pos ω hp t).le]
    linarith
  simpa only [Real.exp_log (Real.sqrt_pos.mpr (Problem520.harperEulerFactor_pos ω hp t))] using
    Real.exp_le_exp.mpr hlog



theorem candidate_integral_coin_halfDensityPair_le {p : ℕ}
    (hp : p.Prime) (hp4 : 4 ≤ p) (t v : ℝ) :
    (∫ b, Real.sqrt (Problem520.harperCoordinateFactor p t b) *
      Real.sqrt (Problem520.harperCoordinateFactor p v b) ∂Problem520.coin) ≤
      Real.exp (candidateHalfDensityPairPrimeExponent p t v +
        (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
  let L := (Real.cos (t * Real.log (p : ℝ)) + Real.cos (v * Real.log (p : ℝ))) /
    Real.sqrt (p : ℝ)
  let B := -(Real.cos (2 * (t * Real.log (p : ℝ))) +
      Real.cos (2 * (v * Real.log (p : ℝ)))) / (2 * p) +
        (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3
  have hprod (b : Bool) :
      Real.sqrt (Problem520.harperCoordinateFactor p t b) *
        Real.sqrt (Problem520.harperCoordinateFactor p v b) ≤
          Real.exp (Problem520.ε (fun _ => b) p * L + B) := by
    have h := mul_le_mul (sqrt_factor_le_exp (fun _ => b) hp hp4 t)
      (sqrt_factor_le_exp (fun _ => b) hp hp4 v) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    rw [← Real.exp_add] at h
    convert h using 1
    congr 1
    dsimp only [L, B]
    ring
  have havg :
      (∫ b, Real.sqrt (Problem520.harperCoordinateFactor p t b) *
        Real.sqrt (Problem520.harperCoordinateFactor p v b) ∂Problem520.coin) ≤
          Real.exp B * Real.cosh L := by
    rw [Problem520.integral_coin_bool]
    have hf := hprod false
    have ht := hprod true
    simp only [Problem520.ε, Bool.false_eq_true, if_false, if_true,
      neg_one_mul, one_mul] at hf ht
    calc
      _ ≤ (Real.exp (-L + B) + Real.exp (L + B)) / 2 := by linarith
      _ = _ := by rw [Real.cosh_eq, Real.exp_add (-L) B, Real.exp_add L B]; ring
  have hmain : B + L ^ 2 / 2 = candidateHalfDensityPairPrimeExponent p t v +
      (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
    dsimp only [B, L, candidateHalfDensityPairPrimeExponent]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    simp only [sub_mul, add_mul, mul_assoc, Real.cos_two_mul, Real.cos_sub, Real.cos_add]
    ring
  calc
    _ ≤ Real.exp B * Real.cosh L := havg
    _ ≤ Real.exp B * Real.exp (L ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq L) (Real.exp_pos B).le
    _ = _ := by rw [← Real.exp_add, hmain]

private theorem pair_prime_exponent_ge_neg_one {p : ℕ} (hp : p.Prime) (t v : ℝ) :
    -1 ≤ candidateHalfDensityPairPrimeExponent p t v := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hn : (-1 : ℝ) ≤ (1 / 2 : ℝ) - Real.cos (2 * t * Real.log (p : ℝ)) / 4 -
      Real.cos (2 * v * Real.log (p : ℝ)) / 4 +
      Real.cos ((t - v) * Real.log (p : ℝ)) / 2 +
      Real.cos ((t + v) * Real.log (p : ℝ)) / 2 := by
    linarith [Real.cos_le_one (2 * t * Real.log (p : ℝ)),
      Real.cos_le_one (2 * v * Real.log (p : ℝ)),
      Real.neg_one_le_cos ((t - v) * Real.log (p : ℝ)),
      Real.neg_one_le_cos ((t + v) * Real.log (p : ℝ))]
  unfold candidateHalfDensityPairPrimeExponent
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < p)).mpr
  nlinarith

private theorem sqrt_coordinateFactor_le_two {p : ℕ} (hp : p.Prime) (t : ℝ) (b : Bool) :
    Real.sqrt (Problem520.harperCoordinateFactor p t b) ≤ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hs1 : (1 : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by simpa using hp1)
  have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hdiv : (2 : ℝ) / Real.sqrt p ≤ 2 :=
    (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hp.pos))).2 (by linarith)
  apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  exact (Problem520.harperEulerFactor_le_uniformFactor (fun _ => b) hp.pos t).trans
    (by norm_num; linarith)

private theorem coin_pair_all_primes {p : ℕ} (hp : p.Prime) (t v : ℝ) :
    (∫ b, Real.sqrt (Problem520.harperCoordinateFactor p t b) *
      Real.sqrt (Problem520.harperCoordinateFactor p v b) ∂Problem520.coin) ≤
      Real.exp (candidateHalfDensityPairPrimeExponent p t v +
        (if p < 4 then (4 : ℝ) else 0) + (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
  by_cases hp4 : 4 ≤ p
  · simpa only [if_neg (not_lt.mpr hp4), add_zero] using
      candidate_integral_coin_halfDensityPair_le hp hp4 t v
  · have hp4' : p < 4 := by omega
    have havg : (∫ b, Real.sqrt (Problem520.harperCoordinateFactor p t b) *
        Real.sqrt (Problem520.harperCoordinateFactor p v b) ∂Problem520.coin) ≤ 4 := by
      rw [Problem520.integral_coin_bool]
      have hb (b : Bool) : Real.sqrt (Problem520.harperCoordinateFactor p t b) *
          Real.sqrt (Problem520.harperCoordinateFactor p v b) ≤ 4 := by
        exact (mul_le_mul (sqrt_coordinateFactor_le_two hp t b)
          (sqrt_coordinateFactor_le_two hp v b) (Real.sqrt_nonneg _) (by norm_num)).trans_eq
          (by norm_num)
      linarith [hb false, hb true]
    apply havg.trans
    rw [if_pos hp4']
    have hlog : Real.log 4 ≤ (3 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    have he : Real.log 4 ≤ candidateHalfDensityPairPrimeExponent p t v + 4 +
        (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
      have hc : 0 ≤ (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by positivity
      linarith [pair_prime_exponent_ge_neg_one hp t v]
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr he


theorem candidate_integral_halfDensityPair_eq_prime_product (Y : ℕ) (t v : ℝ) :
    (∫ ω, Real.sqrt (Problem520.harperEulerDensity Y ω t) *
      Real.sqrt (Problem520.harperEulerDensity Y ω v) ∂Problem520.μ) =
      ∏ p : Problem520.HarperPrimeIndex Y,
        ∫ b, Real.sqrt (Problem520.harperCoordinateFactor p.1 t b) *
          Real.sqrt (Problem520.harperCoordinateFactor p.1 v b) ∂Problem520.coin := by
  rw [← Problem520.integral_prod_harperFairCubeLaw Y,
    Problem520.harperFairCubeLaw, ← Problem520.integral_comp_harperPrimeRestriction_mu]
  apply integral_congr_ae
  filter_upwards [] with ω
  unfold Problem520.harperEulerDensity
  rw [Real.sqrt_prod _ (fun p hp => (Problem520.harperEulerFactor_pos ω
    (Nat.prime_of_mem_primesBelow hp) t).le),
    Real.sqrt_prod _ (fun p hp => (Problem520.harperEulerFactor_pos ω
    (Nat.prime_of_mem_primesBelow hp) v).le), ← Finset.prod_mul_distrib]
  exact (Finset.prod_coe_sort _ _).symm




theorem candidate_exists_halfDensity_pair_moment_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℕ) (t v : ℝ),
      (∫ ω, Real.sqrt (Problem520.harperEulerDensity Y ω t) *
        Real.sqrt (Problem520.harperEulerDensity Y ω v) ∂Problem520.μ) ≤
          C * Real.exp (∑ p ∈ (Y + 1).primesBelow,
            candidateHalfDensityPairPrimeExponent p t v) := by
  let R := (4 / 3 : ℝ) * ∑' p : ℕ, (Real.sqrt (p : ℝ))⁻¹ ^ 3
  refine ⟨Real.exp (16 + R), Real.exp_pos _, ?_⟩
  intro Y t v
  let P := (Y + 1).primesBelow
  have hsmall : (∑ p ∈ P, if p < 4 then (4 : ℝ) else 0) ≤ 16 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hs : P.filter (fun p => p < 4) ⊆ Finset.range 4 := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hc : (P.filter (fun p => p < 4)).card ≤ 4 :=
      (Finset.card_le_card hs).trans_eq (Finset.card_range _)
    have hcR : ((P.filter (fun p => p < 4)).card : ℝ) ≤ 4 := by exact_mod_cast hc
    nlinarith
  have hcubic : (∑ p ∈ P, (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3) ≤ R := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Problem520.summable_harperCubicScale.sum_le_tsum P (fun p _ => by positivity)) (by norm_num)
  calc
    _ = ∏ p : Problem520.HarperPrimeIndex Y,
        ∫ b, Real.sqrt (Problem520.harperCoordinateFactor p.1 t b) *
          Real.sqrt (Problem520.harperCoordinateFactor p.1 v b) ∂Problem520.coin :=
      candidate_integral_halfDensityPair_eq_prime_product Y t v
    _ ≤ ∏ p : Problem520.HarperPrimeIndex Y,
        Real.exp (candidateHalfDensityPairPrimeExponent p.1 t v +
          (if p.1 < 4 then (4 : ℝ) else 0) +
          (4 / 3 : ℝ) * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) := by
      exact Finset.prod_le_prod₀
        (fun p _ => integral_nonneg (fun b => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (fun p _ => coin_pair_all_primes (Nat.prime_of_mem_primesBelow p.2) t v)
    _ = Real.exp ((∑ p ∈ P, candidateHalfDensityPairPrimeExponent p t v) +
        (∑ p ∈ P, if p < 4 then (4 : ℝ) else 0) +
        ∑ p ∈ P, (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
      rw [← Real.exp_sum]
      let f : ℕ → ℝ := fun p => candidateHalfDensityPairPrimeExponent p t v +
        (if p < 4 then 4 else 0) + (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3
      change Real.exp (∑ p : P, f p.val) = _
      rw [Finset.sum_coe_sort P f]
      simp only [f, Finset.sum_add_distrib]
    _ ≤ Real.exp ((∑ p ∈ P, candidateHalfDensityPairPrimeExponent p t v) + 16 + R) :=
      Real.exp_le_exp.mpr (add_le_add (add_le_add (le_refl _) hsmall) hcubic)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperOmegaGoodEvent.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520


















def harperOmegaPrefixEnergyWindowGoodEvent
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ) : Set Omega :=
  harperPrimeRestriction y ⁻¹'
    harperPrefixEnergyWindowGoodSet y start n M lower upper

theorem measurableSet_harperOmegaPrefixEnergyWindowGoodEvent
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ) :
    MeasurableSet
      (harperOmegaPrefixEnergyWindowGoodEvent
        y start n M lower upper) := by
  exact (measurableSet_harperPrefixEnergyWindowGoodSet
    y start n M lower upper).preimage
      (measurable_harperPrimeRestriction y)



theorem mu_real_compl_harperOmegaPrefixEnergyWindowGoodEvent_eq_fairCube
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ) :
    μ.real
        (harperOmegaPrefixEnergyWindowGoodEvent
          y start n M lower upper)ᶜ =
      (harperFairCubeLaw y).real
        (harperPrefixEnergyWindowGoodSet
          y start n M lower upper)ᶜ := by
  have hmap := map_measureReal_apply
    (μ := μ) (measurable_harperPrimeRestriction y)
    (measurableSet_harperPrefixEnergyWindowGoodSet
      y start n M lower upper).compl
  rw [map_harperPrimeRestriction_mu] at hmap
  simpa only [harperOmegaPrefixEnergyWindowGoodEvent,
    harperFairCubeLaw, preimage_compl] using hmap.symm


theorem mu_real_compl_harperOmegaPrefixEnergyWindowGoodEvent_le_firstMomentBudget
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (upperFirstMoment : ℕ → ℝ)
    (inverseFirstMoment : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (hlower : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < lower m u)
    (hupper : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < upper m u)
    (hupperMoment : ∀ m, m ∈ Finset.Icc 1 n →
      harperPrefixEulerNormalizer y start m ≤ upperFirstMoment m)
    (hinverseMoment : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        harperPrefixEulerReciprocalFirstMoment y start m u ≤
          inverseFirstMoment m u) :
    μ.real
        (harperOmegaPrefixEnergyWindowGoodEvent
          y start n M lower upper)ᶜ ≤
      harperPrefixEnergyWindowFirstMomentBudget start n M lower upper
        upperFirstMoment inverseFirstMoment := by
  rw [mu_real_compl_harperOmegaPrefixEnergyWindowGoodEvent_eq_fairCube]
  exact
    harperFairCubeLaw_real_compl_prefixEnergyWindowGoodSet_le_firstMomentBudget
      y start n M lower upper upperFirstMoment inverseFirstMoment
        hlower hupper hupperMoment hinverseMoment






theorem integralOn_rpow_le_rpow_integralOn_of_le_one
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {Z : α → ℝ} {G : Set α} {q : ℝ}
    (hG : MeasurableSet G) (hq : 0 < q) (hq1 : q ≤ 1)
    (hZ : Integrable Z ν) (hZnonneg : ∀ omega, 0 ≤ Z omega) :
    (∫ omega in G, Z omega ^ q ∂ν) ≤
      (∫ omega in G, Z omega ∂ν) ^ q := by
  let W : α → ℝ := G.indicator Z
  let g : ℝ → ℝ := fun x ↦ x ^ q
  have hW : Integrable W ν := hZ.indicator hG
  have hWnonneg : ∀ omega, 0 ≤ W omega := by
    intro omega
    by_cases homega : omega ∈ G
    · simp [W, homega, hZnonneg omega]
    · simp [W, homega]
  have hWq : Integrable (g ∘ W) ν := by
    exact integrable_rpow_of_integrable_nonneg hW hWnonneg hq.le hq1
  have hJ :=
    (Real.concaveOn_rpow hq.le hq1).le_map_integral
      (Real.continuous_rpow_const hq.le).continuousOn
      isClosed_Ici (ae_of_all ν hWnonneg) hW hWq
  have hpowIndicator : (fun omega ↦ W omega ^ q) =
      G.indicator (fun omega ↦ Z omega ^ q) := by
    funext omega
    by_cases homega : omega ∈ G
    · simp [W, homega]
    · simp [W, homega, hq.ne']
  rw [hpowIndicator, integral_indicator hG] at hJ
  simpa only [g, Function.comp_apply, W, integral_indicator hG] using hJ



theorem memLp_rpow_of_integrable_rpow
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {Z : α → ℝ} {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r)
    (hZ : Integrable Z ν) (hZnonneg : ∀ omega, 0 ≤ Z omega)
    (hZr : Integrable (fun omega ↦ Z omega ^ r) ν) :
    MemLp (fun omega ↦ Z omega ^ q)
      (ENNReal.ofReal (r / q)) ν := by
  have hmemZ : MemLp Z (ENNReal.ofReal r) ν := by
    apply (integrable_norm_rpow_iff hZ.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hr.le]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hZnonneg _)] using hZr
  have hpow := hmemZ.norm_rpow_div (ENNReal.ofReal q)
  have hfun :
      (fun omega ↦ ‖Z omega‖ ^ (ENNReal.ofReal q).toReal) =
        fun omega ↦ Z omega ^ q := by
    funext omega
    rw [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs,
      abs_of_nonneg (hZnonneg omega)]
  rw [hfun] at hpow
  rw [ENNReal.ofReal_div_of_pos hq]
  exact hpow










theorem integral_harperEulerSetEnergy_rpow_le_of_prefixGoodEvent
    {y : ℕ} (hy : 2 ≤ y)
    {I : Set ℝ} (hI : MeasurableSet I) (hIfinite : volume I ≠ ∞)
    (start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (upperFirstMoment : ℕ → ℝ)
    (inverseFirstMoment : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (hlower : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < lower m u)
    (hupper : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < upper m u)
    (hupperMoment : ∀ m, m ∈ Finset.Icc 1 n →
      harperPrefixEulerNormalizer y start m ≤ upperFirstMoment m)
    (hinverseMoment : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        harperPrefixEulerReciprocalFirstMoment y start m u ≤
          inverseFirstMoment m u)
    (A : ℝ → Set (HarperPrimeCube y)) (H : ℝ) (hH : 0 ≤ H)
    (hcontain : ∀ t ∈ I,
      harperOmegaPrefixEnergyWindowGoodEvent y start n M lower upper ⊆
        harperPrimeRestriction y ⁻¹' A t)
    (hprob : ∀ t ∈ I,
      (harperTiltedCubeLaw y t).real (A t) ≤ H)
    {q r : ℝ} (hq : 0 < q) (hqr : q < r) (hr1 : r ≤ 1) :
    (∫ omega,
        harperEulerSetEnergy y I omega ^ q ∂μ) ≤
      (harperExplicitMertensConstant * (volume.real I * H)) ^ q +
        (harperPrefixEnergyWindowFirstMomentBudget
            start n M lower upper upperFirstMoment inverseFirstMoment) ^
            (1 - q / r) *
          (∫ omega, harperEulerSetEnergy y I omega ^ r ∂μ) ^
            (q / r) := by
  let G : Set Omega :=
    harperOmegaPrefixEnergyWindowGoodEvent y start n M lower upper
  let Z : Omega → ℝ := harperEulerSetEnergy y I
  let epsilon : ℝ :=
    harperPrefixEnergyWindowFirstMomentBudget
      start n M lower upper upperFirstMoment inverseFirstMoment
  have hy1 : 1 < y := by omega
  have hr : 0 < r := hq.trans hqr
  have hq1 : q ≤ 1 := hqr.le.trans hr1
  have hZ : Integrable Z μ := by
    exact integrable_harperEulerSetEnergy y hI hIfinite
  have hZnonneg : ∀ omega, 0 ≤ Z omega := by
    exact fun omega ↦ harperEulerSetEnergy_nonneg hy1 hI omega
  have hZq : Integrable (fun omega ↦ Z omega ^ q) μ :=
    integrable_rpow_of_integrable_nonneg hZ hZnonneg hq.le hq1
  have hZr : Integrable (fun omega ↦ Z omega ^ r) μ :=
    integrable_rpow_of_integrable_nonneg hZ hZnonneg hr.le hr1
  have hZqLp : MemLp (fun omega ↦ Z omega ^ q)
      (ENNReal.ofReal (r / q)) μ :=
    memLp_rpow_of_integrable_rpow hq hr hZ hZnonneg hZr
  have hG : MeasurableSet G := by
    exact measurableSet_harperOmegaPrefixEnergyWindowGoodEvent
      y start n M lower upper
  have hfirst :
      (∫ omega in G, Z omega ∂μ) ≤
        harperExplicitMertensConstant * (volume.real I * H) := by
    exact integral_harperEulerSetEnergy_restrict_le_explicitMertens
      hy hI hIfinite hG A H hH hcontain hprob
  have hgood :
      (∫ omega in G, Z omega ^ q ∂μ) ≤
        (harperExplicitMertensConstant * (volume.real I * H)) ^ q := by
    refine (integralOn_rpow_le_rpow_integralOn_of_le_one
      hG hq hq1 hZ hZnonneg).trans ?_
    exact Real.rpow_le_rpow
      (integral_nonneg hZnonneg) hfirst hq.le
  have hbad : μ.real Gᶜ ≤ epsilon := by
    exact
      mu_real_compl_harperOmegaPrefixEnergyWindowGoodEvent_le_firstMomentBudget
        y start n M lower upper upperFirstMoment inverseFirstMoment
          hlower hupper hupperMoment hinverseMoment
  have hrec := integral_rpow_le_of_good_bad_at_larger_exponent
    hG hq hqr hZnonneg hZq hZqLp hgood hbad
  simpa only [G, Z, epsilon] using hrec


end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledOffDiagonalBarrier.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520

noncomputable section













theorem gaussianVarianceWalk_probability_le_fin_of_lower_of_sqrt_le
    (lo : ℝ≥0) (hlo : lo ≠ 0) (n : ℕ) (hn : 0 < n)
    (variance : Fin n → ℝ≥0) {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ i, lo ≤ variance i)
    (hupper : ∀ i, Real.sqrt (variance i : ℝ) ≤ 1) :
    (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
        (gaussianWalkSurvivalSet n x) ≤
      (32 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt (n : ℝ) := by
  let vs : List ℝ≥0 := List.ofFn variance
  have hne : vs ≠ [] := by
    intro hnil
    have : vs.length = 0 := by simp [hnil]
    simp only [vs, List.length_ofFn] at this
    omega
  have hlower' : ∀ v ∈ vs, lo ≤ v := by
    exact (List.forall_mem_ofFn_iff).2 hlower
  have hupper' : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1 := by
    exact (List.forall_mem_ofFn_iff).2 hupper
  have h := gaussianVarianceWalkSurvivalProbability_le
    lo hlo vs hne hx hlower' hupper'
  rw [gaussianVarianceWalkSurvivalProbability_eq_measureReal vs hx] at h
  have hvlen : vs.length = n := by simp [vs]
  let e : Fin vs.length ≃ Fin n := finCongr hvlen
  let E : (Fin vs.length → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hcoord (i : Fin vs.length) : vs.get i = variance (e i) := by
    dsimp only [vs, e]
    rw [List.get_ofFn]
    congr 1
  have hsource : gaussianVarianceWalkMeasure vs =
      Measure.pi (fun i : Fin vs.length ↦
        gaussianReal 0 (variance (e i))) := by
    unfold gaussianVarianceWalkMeasure
    congr 1
    funext i
    rw [hcoord]
  have hmp := measurePreserving_piCongrLeft
    (μ := fun i : Fin n ↦ gaussianReal 0 (variance i)) e
  have hE (omega : Fin vs.length → ℝ) :
      E omega = fun j ↦ omega (e.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e)
      omega (e i) = omega i
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n ↦ ℝ) e omega i
  have hpre : E ⁻¹' gaussianWalkSurvivalSet n x =
      gaussianWalkSurvivalSet vs.length x := by
    ext omega
    simp only [Set.mem_preimage, gaussianWalkSurvivalSet, mem_setOf_eq]
    rw [hE]
    exact gaussianWalkSurvives_reindex_finCongr hvlen x omega
  have htransport :
      (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
          (gaussianWalkSurvivalSet n x) =
        (gaussianVarianceWalkMeasure vs).real
          (gaussianWalkSurvivalSet vs.length x) := by
    rw [← hmp.map_eq]
    rw [map_measureReal_apply E.measurable
      (measurableSet_gaussianWalkSurvivalSet n hx)]
    rw [hpre, hsource]
  rw [htransport]
  simpa only [vs, List.length_ofFn] using h



theorem gaussianVarianceWalk_quarter_half_probability_le_fin
    (n : ℕ) (hn : 0 < n) (variance : Fin n → ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ i, (1 / 4 : ℝ≥0) ≤ variance i)
    (hupper : ∀ i, variance i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
        (gaussianWalkSurvivalSet n x) ≤
      64 * (x + 2) / Real.sqrt (n : ℝ) := by
  have hsqrtUpper : ∀ i, Real.sqrt (variance i : ℝ) ≤ 1 := by
    intro i
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · have hv : (variance i : ℝ) ≤ (1 / 2 : ℝ) := by
        exact_mod_cast hupper i
      have : (variance i : ℝ) ≤ 1 := hv.trans (by norm_num)
      simpa using this
  have hmain := gaussianVarianceWalk_probability_le_fin_of_lower_of_sqrt_le
    (1 / 4 : ℝ≥0) (by norm_num) n hn variance hx hlower hsqrtUpper
  have hsqrtlo : (1 / 2 : ℝ) ≤
      Real.sqrt (((1 / 4 : ℝ≥0) : ℝ)) := by
    rw [show (((1 / 4 : ℝ≥0) : ℝ)) = (1 / 4 : ℝ) by
      norm_num [NNReal.coe_div]]
    have hs0 := Real.sqrt_nonneg (1 / 4 : ℝ)
    have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hsqrtpos : 0 < Real.sqrt (((1 / 4 : ℝ≥0) : ℝ)) := by
    apply Real.sqrt_pos.2
    norm_num [NNReal.coe_div]
  have hconst :
      32 / Real.sqrt (((1 / 4 : ℝ≥0) : ℝ)) ≤ 64 := by
    apply (div_le_iff₀ hsqrtpos).2
    nlinarith
  have ha : 0 ≤ x + 2 := by linarith
  have hden : 0 < Real.sqrt (n : ℝ) := by
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact hmain.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst ha) hden.le)



noncomputable def harperScheduledOffDiagonalGaussianVariance
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ≥0 :=
  harperLinearBlockVarianceNNReal y
    (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)

noncomputable def harperScheduledOffDiagonalGaussianProductMeasure
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0
    (harperScheduledOffDiagonalGaussianVariance y start n t u i)

instance harperScheduledOffDiagonalGaussianProductMeasure_isProbabilityMeasure
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ) :
    IsProbabilityMeasure
      (harperScheduledOffDiagonalGaussianProductMeasure y start n t u) := by
  unfold harperScheduledOffDiagonalGaussianProductMeasure
  infer_instance





end
end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperTiltedLargeCoordinate.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos.Problem520














noncomputable def harperLinearPrimeHoeffdingProxy
    (p : ℕ) (u : ℝ) : ℝ≥0 :=
  ⟨(Real.cos (u * Real.log (p : ℝ)) /
      Real.sqrt (p : ℝ)) ^ 2, sq_nonneg _⟩

@[simp] theorem coe_harperLinearPrimeHoeffdingProxy
    (p : ℕ) (u : ℝ) :
    (harperLinearPrimeHoeffdingProxy p u : ℝ) =
      (Real.cos (u * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ)) ^ 2 := rfl




theorem hasSubgaussianMGF_harperCenteredLinearPrimeIncrement
    (p : ℕ) (t u : ℝ) :
    HasSubgaussianMGF
      (harperCenteredLinearPrimeIncrement p t u)
      (harperLinearPrimeHoeffdingProxy p u)
      (harperTiltedCoin p t) := by
  let c : ℝ := Real.cos (u * Real.log (p : ℝ)) /
    Real.sqrt (p : ℝ)
  let X : Bool → ℝ := harperLinearPrimeIncrement p u
  have hX (b : Bool) : X b = cubeSign b * c := by
    dsimp [X, c, harperLinearPrimeIncrement]
    ring
  have hmem : ∀ b, X b ∈ Set.Icc (-|c|) |c| := by
    intro b
    rw [hX]
    have habs : |cubeSign b * c| = |c| := by
      cases b <;> norm_num [cubeSign]
    constructor
    · rw [← habs]
      exact neg_abs_le _
    · rw [← habs]
      exact le_abs_self _
  have hbase := hasSubgaussianMGF_of_mem_Icc
    (μ := harperTiltedCoin p t)
    (X := X) (a := -|c|) (b := |c|)
    (measurable_of_finite X).aemeasurable
    (ae_of_all _ hmem)
  have hparam : ((‖|c| - -|c|‖₊ / 2) ^ 2 : ℝ≥0) =
      harperLinearPrimeHoeffdingProxy p u := by
    apply NNReal.eq
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnnorm, Real.norm_eq_abs]
    have hdiff : |c| - -|c| = 2 * |c| := by ring
    rw [hdiff, abs_of_nonneg (by positivity : 0 ≤ 2 * |c|)]
    dsimp [c, harperLinearPrimeHoeffdingProxy]
    rw [show 2 * |Real.cos (u * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ)| / 2 =
          |Real.cos (u * Real.log (p : ℝ)) /
            Real.sqrt (p : ℝ)| by ring,
      sq_abs]
    rfl
  rw [hparam] at hbase
  apply hbase.congr
  exact ae_of_all _ fun b ↦ by
    unfold X harperCenteredLinearPrimeIncrement
    rw [integral_harperLinearPrimeIncrement]


noncomputable def harperLinearBlockHoeffdingProxy
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (u : ℝ) : ℝ≥0 :=
  ∑ p ∈ S, harperLinearPrimeHoeffdingProxy p.1 u

@[simp] theorem coe_harperLinearBlockHoeffdingProxy
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (u : ℝ) :
    (harperLinearBlockHoeffdingProxy y S u : ℝ) =
      ∑ p ∈ S,
        (Real.cos (u * Real.log (p.1 : ℝ)) /
          Real.sqrt (p.1 : ℝ)) ^ 2 := by
  simp [harperLinearBlockHoeffdingProxy]



theorem hasSubgaussianMGF_harperCenteredLinearPrimeBlockSum
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    HasSubgaussianMGF
      (harperCenteredLinearPrimeBlockSum y S t u)
      (harperLinearBlockHoeffdingProxy y S u)
      (harperTiltedCubeLaw y t) := by
  let X : HarperPrimeIndex y → HarperPrimeCube y → ℝ := fun p eta ↦
    harperCenteredLinearPrimeIncrement p.1 t u (eta p)
  have hindep : iIndepFun X (harperTiltedCubeLaw y t) := by
    have h := (iIndepFun_harperTiltedCube_coordinates y t).comp
      (fun p b ↦ harperCenteredLinearPrimeIncrement p.1 t u b)
      (fun _p ↦ measurable_of_finite _)
    exact h
  have hcoordinate : ∀ p ∈ S,
      HasSubgaussianMGF (X p)
        (harperLinearPrimeHoeffdingProxy p.1 u)
        (harperTiltedCubeLaw y t) := by
    intro p hp
    have hcoin :=
      hasSubgaussianMGF_harperCenteredLinearPrimeIncrement p.1 t u
    have hmp := measurePreserving_harperTiltedCube_eval y t p
    have hcoinMap :
        HasSubgaussianMGF
          (harperCenteredLinearPrimeIncrement p.1 t u)
          (harperLinearPrimeHoeffdingProxy p.1 u)
          ((harperTiltedCubeLaw y t).map
            (fun eta : HarperPrimeCube y ↦ eta p)) := by
      simpa only [hmp.map_eq] using hcoin
    have hpull := HasSubgaussianMGF.of_map
      hmp.measurable.aemeasurable hcoinMap
    exact hpull
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    hindep (s := S) hcoordinate
  exact hsum


theorem harperLinearBlockVariance_le_hoeffdingProxy
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    harperLinearBlockVariance y S t u ≤
      (harperLinearBlockHoeffdingProxy y S u : ℝ) := by
  unfold harperLinearBlockVariance harperLinearBlockHoeffdingProxy
  simp only [NNReal.coe_sum, coe_harperLinearPrimeHoeffdingProxy]
  apply Finset.sum_le_sum
  intro p hp
  unfold harperLinearPrimeCenteredVariance
  have hcoeff : 0 ≤
      (Real.cos (u * Real.log (p.1 : ℝ)) /
        Real.sqrt (p.1 : ℝ)) ^ 2 := sq_nonneg _
  exact mul_le_of_le_one_right hcoeff
    (one_sub_harperTiltBias_sq_le_one p.1 t)



theorem three_fourths_mul_harperLinearBlockHoeffdingProxy_le_variance
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (h16 : ∀ p ∈ S, 16 ≤ p.1) (t u : ℝ) :
    (3 / 4 : ℝ) * (harperLinearBlockHoeffdingProxy y S u : ℝ) ≤
      harperLinearBlockVariance y S t u := by
  unfold harperLinearBlockVariance harperLinearBlockHoeffdingProxy
  simp only [NNReal.coe_sum, coe_harperLinearPrimeHoeffdingProxy,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  unfold harperLinearPrimeCenteredVariance
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left
      (three_fourths_le_one_sub_harperTiltBias_sq (h16 p hp) t)
      (sq_nonneg
        (Real.cos (u * Real.log (p.1 : ℝ)) /
          Real.sqrt (p.1 : ℝ)))



theorem harperScheduledLinearBlockHoeffdingProxy_le_two_thirds
    {y j : ℕ} {t u : ℝ}
    (hvar : harperLinearBlockVariance y
        (harperScheduledPrimeBlock y j) t u ≤ (1 / 2 : ℝ)) :
    (harperLinearBlockHoeffdingProxy y
        (harperScheduledPrimeBlock y j) u : ℝ) ≤ 2 / 3 := by
  have hlower :=
    three_fourths_mul_harperLinearBlockHoeffdingProxy_le_variance
      y (harperScheduledPrimeBlock y j)
      (fun p hp ↦ sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp)
      t u
  linarith




theorem harperCenteredLinearBlockLaw_real_abs_ge_le_exp
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u R : ℝ)
    (hR : 0 ≤ R) :
    (harperCenteredLinearBlockLaw y S t u).real
        {z : ℝ | R ≤ |z|} ≤
      2 * Real.exp
        (-R ^ 2 /
          (2 * (harperLinearBlockHoeffdingProxy y S u : ℝ))) := by
  let X : HarperPrimeCube y → ℝ :=
    harperCenteredLinearPrimeBlockSum y S t u
  let P : ℝ≥0 := harperLinearBlockHoeffdingProxy y S u
  have hsub : HasSubgaussianMGF X P (harperTiltedCubeLaw y t) := by
    simpa only [X, P] using
      hasSubgaussianMGF_harperCenteredLinearPrimeBlockSum y S t u
  have hpos :
      (harperTiltedCubeLaw y t).real {eta | R ≤ X eta} ≤
        Real.exp (-R ^ 2 / (2 * (P : ℝ))) :=
    hsub.measure_ge_le hR
  have hneg :
      (harperTiltedCubeLaw y t).real {eta | R ≤ -X eta} ≤
        Real.exp (-R ^ 2 / (2 * (P : ℝ))) := by
    simpa only [Pi.neg_apply] using hsub.neg.measure_ge_le hR
  have hsplit : {eta | R ≤ |X eta|} ⊆
      {eta | R ≤ X eta} ∪ {eta | R ≤ -X eta} := by
    intro eta heta
    change R ≤ |X eta| at heta
    by_cases hx : 0 ≤ X eta
    · left
      change R ≤ X eta
      rwa [abs_of_nonneg hx] at heta
    · have hx' : X eta ≤ 0 := le_of_not_ge hx
      right
      change R ≤ -X eta
      rwa [abs_of_nonpos hx'] at heta
  have hcube :
      (harperTiltedCubeLaw y t).real {eta | R ≤ |X eta|} ≤
        2 * Real.exp (-R ^ 2 / (2 * (P : ℝ))) := by
    calc
      (harperTiltedCubeLaw y t).real {eta | R ≤ |X eta|} ≤
          (harperTiltedCubeLaw y t).real
            ({eta | R ≤ X eta} ∪ {eta | R ≤ -X eta}) :=
        measureReal_mono hsplit
      _ ≤ (harperTiltedCubeLaw y t).real {eta | R ≤ X eta} +
          (harperTiltedCubeLaw y t).real {eta | R ≤ -X eta} :=
        measureReal_union_le _ _
      _ ≤ Real.exp (-R ^ 2 / (2 * (P : ℝ))) +
          Real.exp (-R ^ 2 / (2 * (P : ℝ))) := add_le_add hpos hneg
      _ = 2 * Real.exp (-R ^ 2 / (2 * (P : ℝ))) := by ring
  have hset : MeasurableSet {z : ℝ | R ≤ |z|} :=
    measurableSet_le measurable_const measurable_id.abs
  have hmap := map_measureReal_apply
    (μ := harperTiltedCubeLaw y t)
    (measurable_of_finite X) hset
  rw [show harperCenteredLinearBlockLaw y S t u =
      Measure.map X (harperTiltedCubeLaw y t) by
        rfl,
    hmap]
  simpa only [Set.preimage_setOf_eq, X, P] using hcube



theorem harperCenteredLinearBlockLaw_real_abs_ge_le_exp_three_fourths
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u R : ℝ)
    (hR : 0 ≤ R)
    (hproxyPos : 0 < (harperLinearBlockHoeffdingProxy y S u : ℝ))
    (hproxy : (harperLinearBlockHoeffdingProxy y S u : ℝ) ≤ 2 / 3) :
    (harperCenteredLinearBlockLaw y S t u).real
        {z : ℝ | R ≤ |z|} ≤
      2 * Real.exp (-(3 / 4 : ℝ) * R ^ 2) := by
  have htail := harperCenteredLinearBlockLaw_real_abs_ge_le_exp
    y S t u R hR
  have hden :
      2 * (harperLinearBlockHoeffdingProxy y S u : ℝ) ≤ 4 / 3 := by
    linarith
  have hdenPos : 0 <
      2 * (harperLinearBlockHoeffdingProxy y S u : ℝ) := by positivity
  have hquot : (3 / 4 : ℝ) * R ^ 2 ≤
      R ^ 2 /
        (2 * (harperLinearBlockHoeffdingProxy y S u : ℝ)) := by
    apply (le_div_iff₀ hdenPos).2
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    nlinarith
  have hexponent :
      -R ^ 2 / (2 * (harperLinearBlockHoeffdingProxy y S u : ℝ)) ≤
        -(3 / 4 : ℝ) * R ^ 2 := by
    calc
      -R ^ 2 / (2 * (harperLinearBlockHoeffdingProxy y S u : ℝ)) =
          -(R ^ 2 /
            (2 * (harperLinearBlockHoeffdingProxy y S u : ℝ))) := by ring
      _ ≤ -((3 / 4 : ℝ) * R ^ 2) := neg_le_neg hquot
      _ = -(3 / 4 : ℝ) * R ^ 2 := by ring
  exact htail.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hexponent) (by norm_num))




theorem gaussianPDFReal_zero_one_ge
    {a delta x : ℝ} (hdelta1 : delta ≤ 1)
    (hx : x ∈ Ioc a (a + delta)) :
    (1 / 3 : ℝ) * Real.exp (-((|a| + 1) ^ 2) / 2) ≤
      gaussianPDFReal 0 (1 : ℝ≥0) x := by
  have hdenPos : 0 < Real.sqrt (2 * Real.pi * (1 : ℝ)) := by
    apply Real.sqrt_pos.2
    positivity
  have hinside : 2 * Real.pi * (1 : ℝ) ≤ 9 := by
    nlinarith [Real.pi_lt_four]
  have hsqrt : Real.sqrt (2 * Real.pi * (1 : ℝ)) ≤ 3 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    nlinarith [hinside]
  have hcoef : (1 / 3 : ℝ) ≤
      (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le hdenPos hsqrt
  have hxsub0 : 0 ≤ x - a := by linarith [hx.1]
  have hxsub : x - a ≤ delta := by linarith [hx.2]
  have hxabs : |x| ≤ |a| + 1 := by
    calc
      |x| = |a + (x - a)| := by ring_nf
      _ ≤ |a| + |x - a| := abs_add_le _ _
      _ = |a| + (x - a) := by rw [abs_of_nonneg hxsub0]
      _ ≤ |a| + delta := by linarith
      _ ≤ |a| + 1 := by linarith
  have hxsq : x ^ 2 ≤ (|a| + 1) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hxabs 2
  have hexp :
      Real.exp (-((|a| + 1) ^ 2) / 2) ≤
        Real.exp (-x ^ 2 / (2 * (1 : ℝ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  unfold gaussianPDFReal
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hcoef' : (1 / 3 : ℝ) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ := by simpa using hcoef
  have hexp' : Real.exp (-((|a| + 1) ^ 2) / 2) ≤
      Real.exp (-x ^ 2 / 2) := by simpa using hexp
  exact mul_le_mul hcoef' hexp' (by positivity) (by positivity)



theorem gaussianReal_zero_one_real_Ioc_ge
    {a delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    (delta / 3) * Real.exp (-((|a| + 1) ^ 2) / 2) ≤
      (gaussianReal 0 (1 : ℝ≥0)).real (Ioc a (a + delta)) := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num)]
  rw [ENNReal.toReal_ofReal]
  · calc
      (delta / 3) * Real.exp (-((|a| + 1) ^ 2) / 2) =
          ∫ _x in Ioc a (a + delta),
            (1 / 3 : ℝ) * Real.exp (-((|a| + 1) ^ 2) / 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ a + delta - a)]
        simp only [smul_eq_mul]
        ring
      _ ≤ ∫ x in Ioc a (a + delta),
          gaussianPDFReal 0 (1 : ℝ≥0) x := by
        apply setIntegral_mono_on
        · exact MeasureTheory.integrableOn_const
            (μ := volume) (s := Ioc a (a + delta))
            (C := (1 / 3 : ℝ) *
              Real.exp (-((|a| + 1) ^ 2) / 2))
            (hs := by rw [Real.volume_Ioc]; simp)
        · exact (integrable_gaussianPDFReal 0 (1 : ℝ≥0)).integrableOn
        · exact measurableSet_Ioc
        · intro x hx
          exact gaussianPDFReal_zero_one_ge hdelta1 hx
  · exact integral_nonneg fun x ↦
      gaussianPDFReal_nonneg 0 (1 : ℝ≥0) x





theorem eventually_six_mul_scheduledWidthDenominator_sq_le_exp_twoPow :
    ∀ᶠ j : ℕ in atTop,
      6 * ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2) ≤
        Real.exp ((((2 ^ j : ℕ) : ℝ)) / 1024) := by
  have ht : Tendsto
      (fun x : ℝ ↦ Real.exp ((1 / 1024 : ℝ) * x) / x ^ (4 : ℝ))
      atTop atTop :=
    tendsto_exp_mul_div_rpow_atTop (4 : ℝ) (1 / 1024 : ℝ) (by norm_num)
  have hpowNat : Tendsto (fun j : ℕ ↦ 2 ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
  have hpowReal : Tendsto (fun j : ℕ ↦ (((2 ^ j : ℕ) : ℝ)))
      atTop atTop := tendsto_natCast_atTop_atTop.comp hpowNat
  have hcomp := ht.comp hpowReal
  filter_upwards [hcomp.eventually (eventually_ge_atTop (96 : ℝ)),
      eventually_ge_atTop (1 : ℕ)] with j hj hjOne
  let n : ℝ := (((2 ^ j : ℕ) : ℝ))
  have hnPos : 0 < n := by dsimp [n]; positivity
  have hjpow : j ≤ 2 ^ j := (Nat.lt_two_pow_self (n := j)).le
  have hsucc : ((j + 1 : ℕ) : ℝ) ≤ 2 * n := by
    have hnat : j + 1 ≤ 2 * (2 ^ j) := by omega
    dsimp [n]
    exact_mod_cast hnat
  have hraw : 96 * n ^ 4 ≤ Real.exp ((1 / 1024 : ℝ) * n) := by
    change 96 ≤ Real.exp ((1 / 1024 : ℝ) * n) / n ^ (4 : ℝ) at hj
    have hj' : 96 ≤ Real.exp ((1 / 1024 : ℝ) * n) / n ^ (4 : ℕ) := by
      have hfour : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [hfour, Real.rpow_natCast] at hj
      exact hj
    exact (le_div_iff₀ (pow_pos hnPos 4)).mp hj'
  calc
    6 * ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2) =
        6 * (((j + 1 : ℕ) : ℝ) ^ 4) := by ring
    _ ≤ 6 * (2 * n) ^ 4 := by gcongr
    _ = 96 * n ^ 4 := by ring
    _ ≤ Real.exp ((1 / 1024 : ℝ) * n) := hraw
    _ = Real.exp ((((2 ^ j : ℕ) : ℝ)) / 1024) := by
      dsimp [n]
      congr 1
      ring



theorem eventually_scheduledOutsideCell_exponential_budget :
    ∀ᶠ j : ℕ in atTop, ∀ a : ℝ,
      (1 / 4 : ℝ) * Real.sqrt (((2 ^ j : ℕ) : ℝ)) < |a| + 1 →
        6 * ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2) *
            Real.exp (-(3 / 4 : ℝ) * (|a| - 1) ^ 2) ≤
          Real.exp (-((|a| + 1) ^ 2) / 2) := by
  filter_upwards
      [eventually_six_mul_scheduledWidthDenominator_sq_le_exp_twoPow,
        eventually_ge_atTop (16 : ℕ)] with j hpoly hj
  intro a ha
  let n : ℝ := (((2 ^ j : ℕ) : ℝ))
  let A : ℝ := |a|
  let T : ℝ := (1 / 4 : ℝ) * Real.sqrt n
  let D : ℝ := (((j + 1 : ℕ) : ℝ) ^ 2)
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  have hsqrtSq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0
  have hpowNat : 2 ^ 16 ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hj
  have hpowReal : (65536 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hpowNat
  have hsqrt : (256 : ℝ) ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hpowReal
    norm_num at h ⊢
    exact h
  have hT : 64 ≤ T := by dsimp [T]; nlinarith
  have hAhalf : T / 2 ≤ A := by
    dsimp [A, T, n] at ha ⊢
    linarith
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA16 : 16 ≤ A := by
    have : 32 ≤ T / 2 := by linarith
    linarith
  have hAsq : n / 64 ≤ A ^ 2 := by
    have hhalf0 : 0 ≤ T / 2 := by linarith
    have hsquare := pow_le_pow_left₀ hhalf0 hAhalf 2
    dsimp [T] at hsquare
    nlinarith
  have hgap : A ^ 2 / 16 ≤
      (3 / 4 : ℝ) * (A - 1) ^ 2 - (A + 1) ^ 2 / 2 := by
    nlinarith
  have hnA : n / 1024 ≤ A ^ 2 / 16 := by nlinarith
  have hpoly' : 6 * D ^ 2 ≤ Real.exp (n / 1024) := by
    simpa only [D, n] using hpoly
  have hcoef : 6 * D ^ 2 ≤ Real.exp
      ((3 / 4 : ℝ) * (A - 1) ^ 2 - (A + 1) ^ 2 / 2) := by
    calc
      6 * D ^ 2 ≤ Real.exp (n / 1024) := hpoly'
      _ ≤ Real.exp (A ^ 2 / 16) := Real.exp_le_exp.mpr hnA
      _ ≤ Real.exp
          ((3 / 4 : ℝ) * (A - 1) ^ 2 - (A + 1) ^ 2 / 2) :=
        Real.exp_le_exp.mpr hgap
  calc
    6 * ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2) *
          Real.exp (-(3 / 4 : ℝ) * (|a| - 1) ^ 2) =
        (6 * D ^ 2) *
          Real.exp (-(3 / 4 : ℝ) * (A - 1) ^ 2) := by rfl
    _ ≤ Real.exp
          ((3 / 4 : ℝ) * (A - 1) ^ 2 - (A + 1) ^ 2 / 2) *
        Real.exp (-(3 / 4 : ℝ) * (A - 1) ^ 2) := by
      exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = Real.exp (-((A + 1) ^ 2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.exp (-((|a| + 1) ^ 2) / 2) := rfl








theorem
    harperScheduledOutsideCellProbability_le_width_mul_gaussianOne_of_variance
    {y j : ℕ} (hj16 : 16 ≤ j) (t u a : ℝ)
    (hvarLower : (1 / 4 : ℝ) <
      harperLinearBlockVariance y
        (harperScheduledPrimeBlock y j) t u)
    (hvarUpper :
      harperLinearBlockVariance y
          (harperScheduledPrimeBlock y j) t u < (1 / 2 : ℝ))
    (ha : (1 / 4 : ℝ) *
      Real.sqrt (((2 ^ j : ℕ) : ℝ)) < |a| + 1)
    (hbudget :
      6 * ((((j + 1 : ℕ) : ℝ) ^ 2) ^ 2) *
          Real.exp (-(3 / 4 : ℝ) * (|a| - 1) ^ 2) ≤
        Real.exp (-((|a| + 1) ^ 2) / 2)) :
    (harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u).real
          (Ioc a (a + harperScheduledRelativeIntervalWidth j)) ≤
      harperScheduledRelativeIntervalWidth j *
        (gaussianReal 0 (1 : ℝ≥0)).real
          (Ioc a (a + harperScheduledRelativeIntervalWidth j)) := by
  let delta : ℝ := harperScheduledRelativeIntervalWidth j
  let D : ℝ := (((j + 1 : ℕ) : ℝ) ^ 2)
  let R : ℝ := |a| - 1
  have hdeltaPos : 0 < delta := by
    simpa only [delta] using harperScheduledRelativeIntervalWidth_pos j
  have hdeltaOne : delta ≤ 1 := by
    simpa only [delta] using harperScheduledRelativeIntervalWidth_le_one j
  have hpowNat : 2 ^ 16 ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hj16
  have hpowReal : (65536 : ℝ) ≤ (((2 ^ j : ℕ) : ℝ)) := by
    exact_mod_cast hpowNat
  have hsqrt : (256 : ℝ) ≤
      Real.sqrt (((2 ^ j : ℕ) : ℝ)) := by
    have h := Real.sqrt_le_sqrt hpowReal
    norm_num at h ⊢
    exact h
  have hR : 0 ≤ R := by
    dsimp [R]
    nlinarith
  have hproxyUpper :
      (harperLinearBlockHoeffdingProxy y
          (harperScheduledPrimeBlock y j) u : ℝ) ≤ 2 / 3 :=
    harperScheduledLinearBlockHoeffdingProxy_le_two_thirds hvarUpper.le
  have hproxyLower :
      harperLinearBlockVariance y
          (harperScheduledPrimeBlock y j) t u ≤
        (harperLinearBlockHoeffdingProxy y
          (harperScheduledPrimeBlock y j) u : ℝ) :=
    harperLinearBlockVariance_le_hoeffdingProxy y
      (harperScheduledPrimeBlock y j) t u
  have hproxyPos : 0 <
      (harperLinearBlockHoeffdingProxy y
        (harperScheduledPrimeBlock y j) u : ℝ) :=
    ((by norm_num : (0 : ℝ) < 1 / 4).trans hvarLower).trans_le hproxyLower
  have htail :=
    harperCenteredLinearBlockLaw_real_abs_ge_le_exp_three_fourths
      y (harperScheduledPrimeBlock y j) t u R hR
      hproxyPos hproxyUpper
  have hcellSubset : Ioc a (a + delta) ⊆ {z : ℝ | R ≤ |z|} := by
    intro z hz
    change R ≤ |z|
    have hzsub0 : 0 ≤ z - a := by linarith [hz.1]
    have hzsub : z - a ≤ delta := by linarith [hz.2]
    have haAbs : |a| ≤ |z| + 1 := by
      calc
        |a| = |z - (z - a)| := by ring_nf
        _ ≤ |z| + |z - a| := abs_sub _ _
        _ = |z| + (z - a) := by rw [abs_of_nonneg hzsub0]
        _ ≤ |z| + delta := by linarith
        _ ≤ |z| + 1 := by linarith
    dsimp [R]
    linarith
  have hcellTail :
      (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u).real
            (Ioc a (a + delta)) ≤
        2 * Real.exp (-(3 / 4 : ℝ) * R ^ 2) :=
    (measureReal_mono hcellSubset).trans htail
  have hDPos : 0 < D := by dsimp [D]; positivity
  have hdeltaD : delta = D⁻¹ := by rfl
  have hscaled := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ delta ^ 2 / 3 by positivity)
  have htailVsDensity :
      2 * Real.exp (-(3 / 4 : ℝ) * R ^ 2) ≤
        delta * ((delta / 3) *
          Real.exp (-((|a| + 1) ^ 2) / 2)) := by
    calc
      2 * Real.exp (-(3 / 4 : ℝ) * R ^ 2) =
          (delta ^ 2 / 3) *
            (6 * D ^ 2 *
              Real.exp (-(3 / 4 : ℝ) * (|a| - 1) ^ 2)) := by
        rw [hdeltaD]
        dsimp [R]
        field_simp [ne_of_gt hDPos]
        ring
      _ ≤ (delta ^ 2 / 3) *
          Real.exp (-((|a| + 1) ^ 2) / 2) := hscaled
      _ = delta * ((delta / 3) *
          Real.exp (-((|a| + 1) ^ 2) / 2)) := by ring
  have hgaussian := gaussianReal_zero_one_real_Ioc_ge
    (a := a) hdeltaPos hdeltaOne
  calc
    (harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u).real
          (Ioc a (a + harperScheduledRelativeIntervalWidth j)) =
        (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u).real
            (Ioc a (a + delta)) := rfl
    _ ≤ 2 * Real.exp (-(3 / 4 : ℝ) * R ^ 2) := hcellTail
    _ ≤ delta * ((delta / 3) *
        Real.exp (-((|a| + 1) ^ 2) / 2)) := htailVsDensity
    _ ≤ delta * (gaussianReal 0 (1 : ℝ≥0)).real
        (Ioc a (a + delta)) :=
      mul_le_mul_of_nonneg_left hgaussian hdeltaPos.le
    _ = harperScheduledRelativeIntervalWidth j *
        (gaussianReal 0 (1 : ℝ≥0)).real
          (Ioc a
            (a + harperScheduledRelativeIntervalWidth j)) := rfl

end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperMovingHeightMoments.lean.
section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520













theorem harperScheduledMovingHeight_geometric_cancellation
    (M J j : ℕ) (hshift : J + Nat.clog 2 (M + 1) ≤ j) :
    (3 + 2 * (M : ℝ)) * (1 / 2 : ℝ) ^ (2 * j) ≤
      5 * (1 / 2 : ℝ) ^ (2 * J) := by
  let s : ℕ := Nat.clog 2 (M + 1)
  have hMnat : M + 1 ≤ 2 ^ s := by
    simpa only [s] using Nat.le_pow_clog (by norm_num) (M + 1)
  have hM : (M : ℝ) + 1 ≤ (2 : ℝ) ^ s := by
    exact_mod_cast hMnat
  have honePow : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hcoeff : 3 + 2 * (M : ℝ) ≤ 5 * (2 : ℝ) ^ s := by
    nlinarith
  have hsj : J + s ≤ j := by simpa only [s] using hshift
  have hpow : (1 / 2 : ℝ) ^ (2 * j) ≤
      (1 / 2 : ℝ) ^ (2 * (J + s)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hcancel :
      (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 * (J + s)) =
        (1 / 2 : ℝ) ^ (2 * J) * (1 / 2 : ℝ) ^ s := by
    rw [show 2 * (J + s) = 2 * J + 2 * s by omega, pow_add]
    rw [show 2 * s = s + s by omega, pow_add]
    calc
      (2 : ℝ) ^ s *
          ((1 / 2 : ℝ) ^ (2 * J) *
            ((1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s)) =
          (1 / 2 : ℝ) ^ (2 * J) *
            (((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) *
              (1 / 2 : ℝ) ^ s) := by ring
      _ = (1 / 2 : ℝ) ^ (2 * J) *
            (((2 : ℝ) * (1 / 2 : ℝ)) ^ s *
              (1 / 2 : ℝ) ^ s) := by rw [mul_pow]
      _ = (1 / 2 : ℝ) ^ (2 * J) * (1 / 2 : ℝ) ^ s := by
        norm_num
  have hcancelLe :
      (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 * (J + s)) ≤
        (1 / 2 : ℝ) ^ (2 * J) := by
    rw [hcancel]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  calc
    (3 + 2 * (M : ℝ)) * (1 / 2 : ℝ) ^ (2 * j) ≤
        (5 * (2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (2 * j) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ ≤ (5 * (2 : ℝ) ^ s) *
        (1 / 2 : ℝ) ^ (2 * (J + s)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 5 * ((2 : ℝ) ^ s *
        (1 / 2 : ℝ) ^ (2 * (J + s))) := by ring
    _ ≤ 5 * (1 / 2 : ℝ) ^ (2 * J) :=
      mul_le_mul_of_nonneg_left hcancelLe (by norm_num)



theorem exists_harperScheduledMovingHeightOscillationBounds :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ M j y : ℕ, J ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ tau : ℝ, 2 ≤ |tau| → |tau| ≤ 2 * M →
            |harperScheduledOscillationMass y j tau| ≤
              harperScheduledOscillationEnvelope M c C j := by
  obtain ⟨c, hc, C, hC, J, hraw⟩ :=
    exists_mediumPNT_harperScheduledPrimeOscillation_bound
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro M j y hj hy tau htauLower htauUpper
  have htau : tau ≠ 0 := by
    have : 0 < |tau| := lt_of_lt_of_le (by norm_num) htauLower
    exact abs_pos.mp this
  have hbase := hraw j hj y hy tau htau
  let delta : ℝ := harperScheduledThetaEnvelope c C j
  let ell : ℝ := invLog (harperBlockEndpoint j)
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    exact harperScheduledThetaEnvelope_nonneg hC.le j
  have hell0 : 0 ≤ ell := by
    dsimp [ell]
    exact (invLog_harperBlockEndpoint_pos j).le
  have hell1 : ell ≤ 1 := by
    dsimp [ell]
    exact invLog_harperBlockEndpoint_le_one j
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
  have htauDiv : 2 / |tau| ≤ 1 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) htauLower)).2
    linarith
  change |harperScheduledOscillationMass y j tau| ≤ _
  calc
    |harperScheduledOscillationMass y j tau| ≤
        (2 / |tau| + 2 * delta +
          delta * (1 + |tau|) *
            Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
              harperBlockEndpoint j)) * ell := by
      simpa only [harperScheduledOscillationMass, delta, ell,
        harperScheduledThetaEnvelope] using hbase
    _ = (2 / |tau|) * ell + 2 * delta * ell +
        delta * (1 + |tau|) *
          (Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
            harperBlockEndpoint j) * ell) := by ring
    _ = (2 / |tau|) * ell + 2 * delta * ell +
        delta * (1 + |tau|) := by rw [hlogCancel, mul_one]
    _ ≤ ell + 2 * delta + delta * (1 + 2 * (M : ℝ)) := by
      have hfirst : (2 / |tau|) * ell ≤ ell := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right htauDiv hell0
      have hsecond : 2 * delta * ell ≤ 2 * delta := by nlinarith
      have hthird : delta * (1 + |tau|) ≤
          delta * (1 + 2 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hdelta
      linarith
    _ = harperScheduledOscillationEnvelope M c C j := by
      dsimp [ell, delta, harperScheduledOscillationEnvelope]
      ring



theorem harperScheduledOscillationEnvelope_le_clog_shift
    {c C : ℝ} (hC : 0 ≤ C) {M J j : ℕ}
    (hshift : J + Nat.clog 2 (M + 1) ≤ j)
    (htheta : harperScheduledThetaEnvelope c C j ≤
      (C + 1) * invLog (harperBlockEndpoint j) ^ 2) :
    harperScheduledOscillationEnvelope M c C j ≤
      (1 / 2 : ℝ) ^ J +
        5 * (C + 1) * (1 / 2 : ℝ) ^ (2 * J) := by
  have hJj : J ≤ j := by omega
  have hell := invLog_harperBlockEndpoint_le_geometric j
  have hpowJ : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ J :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hJj
  have hellJ : invLog (harperBlockEndpoint j) ≤
      (1 / 2 : ℝ) ^ J := hell.trans hpowJ
  have hell0 := (invLog_harperBlockEndpoint_pos j).le
  have hellSq : invLog (harperBlockEndpoint j) ^ 2 ≤
      (1 / 2 : ℝ) ^ (2 * j) := by
    calc
      invLog (harperBlockEndpoint j) ^ 2 ≤
          ((1 / 2 : ℝ) ^ j) ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) ^ (2 * j) := by
        rw [← pow_mul]
        congr 1
        omega
  have htheta' : harperScheduledThetaEnvelope c C j ≤
      (C + 1) * (1 / 2 : ℝ) ^ (2 * j) :=
    htheta.trans (mul_le_mul_of_nonneg_left hellSq (by linarith))
  have hcancel :=
    harperScheduledMovingHeight_geometric_cancellation M J j hshift
  calc
    harperScheduledOscillationEnvelope M c C j =
        invLog (harperBlockEndpoint j) +
          (3 + 2 * (M : ℝ)) *
            harperScheduledThetaEnvelope c C j := rfl
    _ ≤ (1 / 2 : ℝ) ^ J +
        (3 + 2 * (M : ℝ)) *
          ((C + 1) * (1 / 2 : ℝ) ^ (2 * j)) := by gcongr
    _ = (1 / 2 : ℝ) ^ J +
        (C + 1) *
          ((3 + 2 * (M : ℝ)) * (1 / 2 : ℝ) ^ (2 * j)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ J +
        (C + 1) * (5 * (1 / 2 : ℝ) ^ (2 * J)) := by
      gcongr
    _ = (1 / 2 : ℝ) ^ J +
        5 * (C + 1) * (1 / 2 : ℝ) ^ (2 * J) := by ring



theorem exists_harperScheduledMovingHeightOscillation_le_milli :
    ∃ J : ℕ, ∀ M j y : ℕ,
      J + Nat.clog 2 (M + 1) ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
            |harperScheduledOscillationMass y j (2 * t)| ≤
              (1 / 1000 : ℝ) := by
  obtain ⟨c, hc, C, hC, Josc, hosc⟩ :=
    exists_harperScheduledMovingHeightOscillationBounds
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1
    (eventually_harperScheduledThetaEnvelope_le_invLog_sq hc hC.le)
  have hq : Tendsto (fun J : ℕ ↦ (1 / 2 : ℝ) ^ J)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hq2 : Tendsto (fun J : ℕ ↦ (1 / 2 : ℝ) ^ (2 * J))
      atTop (𝓝 0) := by
    convert hq.pow 2 using 1
    · funext J
      rw [show 2 * J = J * 2 by omega, pow_mul]
    · norm_num
  have hsmallTendsto : Tendsto
      (fun J : ℕ ↦ (1 / 2 : ℝ) ^ J +
        5 * (C + 1) * (1 / 2 : ℝ) ^ (2 * J))
      atTop (𝓝 0) := by
    convert hq.add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 5 * (C + 1))
        atTop (𝓝 (5 * (C + 1)))).mul hq2) using 1 <;> norm_num
  have hsmallEventually : ∀ᶠ J : ℕ in atTop,
      (1 / 2 : ℝ) ^ J +
        5 * (C + 1) * (1 / 2 : ℝ) ^ (2 * J) <
          (1 / 1000 : ℝ) :=
    (tendsto_order.mp hsmallTendsto).2 (1 / 1000 : ℝ) (by norm_num)
  obtain ⟨Jsmall, hsmall⟩ := Filter.eventually_atTop.1 hsmallEventually
  let J := max Josc (max Jtheta Jsmall)
  refine ⟨J, ?_⟩
  intro M j y hj hy t htLower htUpper
  have hjOsc : Josc ≤ j := by omega
  have hjTheta : Jtheta ≤ j := by omega
  have hshiftSmall : Jsmall + Nat.clog 2 (M + 1) ≤ j := by omega
  have hraw := hosc M j y hjOsc hy (2 * t) (by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith) (by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left htUpper (by norm_num))
  have henvelope := harperScheduledOscillationEnvelope_le_clog_shift
    hC.le hshiftSmall (htheta j hjTheta)
  exact hraw.trans (henvelope.trans (hsmall Jsmall le_rfl).le)



theorem exists_harperScheduledMovingHeightDiagonalVariance_third_threeEighths :
    ∃ J : ℕ, ∀ M j y : ℕ,
      J + Nat.clog 2 (M + 1) ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
            (1 / 3 : ℝ) <
                harperLinearBlockVariance y
                  (harperScheduledPrimeBlock y j) t t ∧
              harperLinearBlockVariance y
                (harperScheduledPrimeBlock y j) t t < 3 / 8 := by
  obtain ⟨Jmass, hmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
      (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨Josc, hosc⟩ :=
    exists_harperScheduledMovingHeightOscillation_le_milli
  obtain ⟨Jloss, hloss⟩ :=
    exists_eventually_harperScheduledVarianceBiasLoss_lt
      (by norm_num : (0 : ℝ) < 1 / 1000)
  refine ⟨max Jmass (max Josc Jloss), ?_⟩
  intro M j y hj hy t htLower htUpper
  have hjmass : Jmass ≤ j := by omega
  have hjosc : Josc + Nat.clog 2 (M + 1) ≤ j := by omega
  have hjloss : Jloss ≤ j := by omega
  let reciprocalMass : ℝ :=
    ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹
  let oscillatoryMass : ℝ :=
    ∑ p ∈ harperScheduledPrimeBlock y j,
      Real.cos ((2 * t) * Real.log (p.1 : ℝ)) / p.1
  let biasLoss : ℝ := harperScheduledVarianceBiasLoss y j t
  have hmassj : |reciprocalMass - Real.log 2| < (1 / 1000 : ℝ) :=
    hmass j hjmass y hy
  have hoscj : |oscillatoryMass| ≤ (1 / 1000 : ℝ) := by
    simpa only [oscillatoryMass, harperScheduledOscillationMass] using
      hosc M j y hjosc hy t htLower htUpper
  have hlossj : biasLoss < (1 / 1000 : ℝ) :=
    hloss j hjloss y hy t
  have hlossNonneg : 0 ≤ biasLoss :=
    harperScheduledVarianceBiasLoss_nonneg y j t
  have hvarianceIdentity :
      harperLinearBlockVariance y
          (harperScheduledPrimeBlock y j) t t =
        (1 / 2 : ℝ) * (reciprocalMass + oscillatoryMass) - biasLoss := by
    rw [harperScheduledDiagonalVariance_eq_cosineMass_sub_biasLoss,
      sum_harperScheduledPrimeBlock_cos_sq_div]
  rw [hvarianceIdentity]
  have hmassLower := neg_lt_of_abs_lt hmassj
  have hmassUpper := lt_of_abs_lt hmassj
  have hoscLower := neg_le_of_abs_le hoscj
  have hoscUpper := le_of_abs_le hoscj
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]





theorem exists_harperScheduledMovingHeightMainMeanPerturbation :
    ∃ J : ℕ, ∀ M j y : ℕ,
      J + Nat.clog 2 (M + 1) ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ t u delta : ℝ, 0 ≤ delta →
            |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤ delta →
              |harperLogMainBlockMean y
                    (harperScheduledPrimeBlock y j) t u -
                harperLogMainBlockMean y
                    (harperScheduledPrimeBlock y j) t t| ≤
                  (9 / 2 : ℝ) * delta := by
  obtain ⟨Jmass, hJmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_inv_bounds
  refine ⟨Jmass, ?_⟩
  intro M j y hj hy t u delta hdelta hscale
  exact abs_harperScheduledLogMainBlockMean_sub_diagonal_le_nine_halves_mul
    y j t u delta hdelta (hJmass j (by omega) y hy).2 hscale



theorem exists_harperScheduledMovingHeightOffDiagonalVariance_quarter_half :
    ∃ J : ℕ, ∀ M j y : ℕ,
      J + Nat.clog 2 (M + 1) ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ u : ℝ,
            |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
                (1 / 64 : ℝ) →
              (1 / 4 : ℝ) <
                  harperLinearBlockVariance y
                    (harperScheduledPrimeBlock y j) t u ∧
                harperLinearBlockVariance y
                  (harperScheduledPrimeBlock y j) t u < 1 / 2 := by
  obtain ⟨Jmass, hJmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_inv_bounds
  obtain ⟨Jdiag, hJdiag⟩ :=
    exists_harperScheduledMovingHeightDiagonalVariance_third_threeEighths
  refine ⟨max Jmass Jdiag, ?_⟩
  intro M j y hj hy t htLower htUpper u hscale
  have hdiag := hJdiag M j y (by omega) hy t htLower htUpper
  have hclose :=
    abs_harperScheduledLinearBlockVariance_sub_diagonal_le_three_mul
      y j t u (1 / 64 : ℝ) (by norm_num)
        (hJmass j (by omega) y hy).2 hscale
  have hlower := neg_le_of_abs_le hclose
  have hupper := le_of_abs_le hclose
  constructor <;> nlinarith



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperRankinVarianceWindow.lean.
section

open Finset Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem1144

noncomputable section













theorem harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg
    {p : ℕ} (hp : 0 < p) (a : ℝ) :
    harperRankinEulerRadius p a ^ 2 =
      (p : ℝ)⁻¹ * (p : ℝ) ^ (-a) := by
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  unfold harperRankinEulerRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpR]
  have hexponent :
      (-(1 + a) / 2) * ((2 : ℕ) : ℝ) = (-1 : ℝ) + (-a) := by
    norm_num
    ring
  rw [hexponent]
  rw [Real.rpow_add hpRpos, Real.rpow_neg_one]



theorem fifteen_sixteenths_mul_weight_mul_cos_sq_div_le_rankinVariance
    {p : ℕ} (hp : 64 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t : ℝ)
    (hweight : (4 / 5 : ℝ) ≤ (p : ℝ) ^ (-a)) :
    (15 / 16 : ℝ) * (4 / 5 : ℝ) *
        (Real.cos (t * Real.log (p : ℝ)) ^ 2 / p) ≤
      harperRankinCenteredLinearPrimeVariance p a t t := by
  have hpPos : 0 < p := by omega
  have hpInvNonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hradial :
      (4 / 5 : ℝ) * (p : ℝ)⁻¹ ≤
        harperRankinEulerRadius p a ^ 2 := by
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hpPos a]
    nlinarith [mul_le_mul_of_nonneg_left hweight hpInvNonneg]
  have hbias :=
    fifteen_sixteenths_le_one_sub_harperRankinTiltBias_sq hp ha t
  unfold harperRankinCenteredLinearPrimeVariance
  rw [mul_pow]
  calc
    (15 / 16 : ℝ) * (4 / 5 : ℝ) *
          (Real.cos (t * Real.log (p : ℝ)) ^ 2 / p) =
        ((4 / 5 : ℝ) * (p : ℝ)⁻¹) *
          Real.cos (t * Real.log (p : ℝ)) ^ 2 * (15 / 16 : ℝ) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ harperRankinEulerRadius p a ^ 2 *
          Real.cos (t * Real.log (p : ℝ)) ^ 2 *
            (1 - harperRankinTiltBias p a t ^ 2) := by
      gcongr



theorem harperRankinCenteredLinearPrimeVariance_le_cos_sq_div
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    harperRankinCenteredLinearPrimeVariance p a t t ≤
      Real.cos (t * Real.log (p : ℝ)) ^ 2 / p := by
  let r : ℝ := harperRankinEulerRadius p a
  let c : ℝ := Real.cos (t * Real.log (p : ℝ))
  let b : ℝ := harperRankinTiltBias p a t
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hrle : r ≤ (Real.sqrt (p : ℝ))⁻¹ :=
    harperRankinEulerRadius_le_inv_sqrt hp ha
  have hrSq : r ^ 2 ≤ (Real.sqrt (p : ℝ))⁻¹ ^ 2 :=
    pow_le_pow_left₀ hr hrle 2
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hinvSq : (Real.sqrt (p : ℝ))⁻¹ ^ 2 = (p : ℝ)⁻¹ := by
    calc
      (Real.sqrt (p : ℝ))⁻¹ ^ 2 =
          (Real.sqrt (p : ℝ) ^ 2)⁻¹ := by rw [inv_pow]
      _ = (p : ℝ)⁻¹ := by rw [Real.sq_sqrt hpR]
  have hbAbs : |b| ≤ 1 := abs_harperRankinTiltBias_le_one p a t
  have hbSq : b ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg b) hbAbs
  unfold harperRankinCenteredLinearPrimeVariance
  change (r * c) ^ 2 * (1 - b ^ 2) ≤ c ^ 2 / (p : ℝ)
  calc
    (r * c) ^ 2 * (1 - b ^ 2) ≤ (r * c) ^ 2 * 1 := by
      gcongr
      nlinarith [sq_nonneg b]
    _ = r ^ 2 * c ^ 2 := by ring
    _ ≤ (p : ℝ)⁻¹ * c ^ 2 := by
      rw [← hinvSq]
      gcongr
    _ = c ^ 2 / (p : ℝ) := by rw [div_eq_mul_inv]; ring


theorem rankinBlockVariance_lower_of_radialWeight
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    {a : ℝ} (ha : 0 ≤ a) (t : ℝ)
    (hprime : ∀ p ∈ S, 64 ≤ p.1)
    (hweight : ∀ p ∈ S, (4 / 5 : ℝ) ≤ (p.1 : ℝ) ^ (-a)) :
    (15 / 16 : ℝ) * (4 / 5 : ℝ) *
        (∑ p ∈ S, Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) ≤
      harperRankinLinearBlockVariance y S a t t := by
  unfold harperRankinLinearBlockVariance
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hpS
  exact fifteen_sixteenths_mul_weight_mul_cos_sq_div_le_rankinVariance
    (hprime p hpS) ha t (hweight p hpS)



theorem one_fourth_lt_rankinScheduledBlockVariance_of_weight
    {y j : ℕ} {a : ℝ} (ha : 0 ≤ a) (t : ℝ)
    (hcritical : (1 / 3 : ℝ) <
      Problem520.harperLinearBlockVariance y
        (Problem520.harperScheduledPrimeBlock y j) t t)
    (hweight : ∀ p ∈ Problem520.harperScheduledPrimeBlock y j,
      (4 / 5 : ℝ) ≤ (p.1 : ℝ) ^ (-a)) :
    (1 / 4 : ℝ) < harperRankinLinearBlockVariance y
      (Problem520.harperScheduledPrimeBlock y j) a t t := by
  have hcosine : (1 / 3 : ℝ) <
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
        Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1 :=
    hcritical.trans_le (Problem520.blockVariance_le_cos_sq_sum y j t)
  have hlower := rankinBlockVariance_lower_of_radialWeight y
    (Problem520.harperScheduledPrimeBlock y j) ha t
    (fun p hpS ↦ Problem520.sixtyFour_le_prime_of_mem_harperScheduledPrimeBlock hpS)
    hweight
  norm_num at hlower ⊢
  nlinarith



theorem exists_harperRankinScheduledCentralBandVarianceWindow :
    ∃ J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ a t : ℝ, 0 ≤ a →
          (∀ p ∈ Problem520.harperScheduledPrimeBlock y j,
            (4 / 5 : ℝ) ≤ (p.1 : ℝ) ^ (-a)) →
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            (1 / 4 : ℝ) < harperRankinLinearBlockVariance y
                (Problem520.harperScheduledPrimeBlock y j) a t t ∧
              harperRankinLinearBlockVariance y
                (Problem520.harperScheduledPrimeBlock y j) a t t < 3 / 8 := by
  obtain ⟨Jcritical, hcritical⟩ :=
    Problem520.exists_harperScheduledCentralBandDiagonalVariance_third_threeEighths
  obtain ⟨Jmass, hmass⟩ :=
    Problem520.exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
      (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨Josc, hosc⟩ :=
    Problem520.exists_harperScheduledCentralBandOscillation_le_milli
  refine ⟨max Jcritical (max Jmass Josc), ?_⟩
  intro d j y hj hy a t ha hweight htLower htUpper
  have hjcritical : Jcritical + d ≤ j := by omega
  have hjmass : Jmass ≤ j := by omega
  have hjosc : Josc + d ≤ j := by omega
  have hcriticalj := hcritical d j y hjcritical hy t htLower htUpper
  constructor
  · exact one_fourth_lt_rankinScheduledBlockVariance_of_weight ha t
      hcriticalj.1 hweight
  · let reciprocalMass : ℝ :=
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹
    let oscillatoryMass : ℝ :=
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
        Real.cos ((2 * t) * Real.log (p.1 : ℝ)) / p.1
    have hmassj : |reciprocalMass - Real.log 2| < (1 / 1000 : ℝ) :=
      hmass j hjmass y hy
    have hoscj : |oscillatoryMass| ≤ (1 / 1000 : ℝ) := by
      simpa only [oscillatoryMass, Problem520.harperScheduledOscillationMass] using
        hosc d j y hjosc hy t htLower htUpper
    have hblockUpper :
        harperRankinLinearBlockVariance y
            (Problem520.harperScheduledPrimeBlock y j) a t t ≤
          ∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
            Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1 := by
      unfold harperRankinLinearBlockVariance
      apply Finset.sum_le_sum
      intro p hpS
      exact harperRankinCenteredLinearPrimeVariance_le_cos_sq_div
        (show 1 ≤ p.1 by
          have := Problem520.sixtyFour_le_prime_of_mem_harperScheduledPrimeBlock hpS
          omega) ha t
    have hcosineIdentity :
        (∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
            Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) =
          (1 / 2 : ℝ) * (reciprocalMass + oscillatoryMass) := by
      simpa only [reciprocalMass, oscillatoryMass] using
        Problem520.sum_harperScheduledPrimeBlock_cos_sq_div y j t
    rw [hcosineIdentity] at hblockUpper
    have hmassUpper := lt_of_abs_lt hmassj
    have hoscUpper := le_of_abs_le hoscj
    exact hblockUpper.trans_lt (by
      nlinarith [Real.log_two_lt_d9])





theorem exists_harperRankinRadialGap (V : ℝ) :
    ∃ gap : ℕ, 20 * V ≤ (2 : ℝ) ^ gap := by
  have ht : Tendsto (fun gap : ℕ ↦ (2 : ℝ) ^ gap) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hevent : ∀ᶠ gap : ℕ in atTop, 20 * V ≤ (2 : ℝ) ^ gap :=
    ht.eventually (eventually_ge_atTop (20 * V))
  obtain ⟨gap, hgap⟩ := eventually_atTop.1 hevent
  exact ⟨gap, hgap gap le_rfl⟩



theorem exists_harperRankinStrongRadialGap (V : ℝ) :
    ∃ gap : ℕ, 80 * V ≤ (2 : ℝ) ^ gap := by
  have ht : Tendsto (fun gap : ℕ ↦ (2 : ℝ) ^ gap) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hevent : ∀ᶠ gap : ℕ in atTop, 80 * V ≤ (2 : ℝ) ^ gap :=
    ht.eventually (eventually_ge_atTop (80 * V))
  obtain ⟨gap, hgap⟩ := eventually_atTop.1 hevent
  exact ⟨gap, hgap gap le_rfl⟩



theorem log_harperBlockEndpoint_add_gap
    (j gap : ℕ) :
    Real.log (Problem520.harperBlockEndpoint (j + gap + 1) : ℝ) =
      (2 : ℝ) ^ gap *
        Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) := by
  rw [Problem520.log_harperBlockEndpoint_eq,
    Problem520.log_harperBlockEndpoint_eq]
  rw [show j + gap + 1 = (j + 1) + gap by omega, pow_add]
  ring




theorem harperRankinScheduledPrime_radialWeight_of_gap
    {V : ℝ} {gap : ℕ}
    (hgap : 20 * V ≤ (2 : ℝ) ^ gap)
    {j y : ℕ}
    (hy : Problem520.harperBlockEndpoint (j + gap + 1) ≤ y)
    (p : Problem520.HarperPrimeIndex y)
    (hpS : p ∈ Problem520.harperScheduledPrimeBlock y j) :
    (4 / 5 : ℝ) ≤
      (p.1 : ℝ) ^ (-(4 * V / Real.log (y : ℝ))) := by
  have hpNat : 1 ≤ p.1 := by
    have := Problem520.sixtyFour_le_prime_of_mem_harperScheduledPrimeBlock hpS
    omega
  have hpPos : (0 : ℝ) < (p.1 : ℝ) := by positivity
  have hpUpperNat :
      p.1 ≤ Problem520.harperBlockEndpoint (j + 1) :=
    ((Problem520.mem_harperScheduledPrimeBlock p).mp hpS).2
  have hpUpper :
      (p.1 : ℝ) ≤ (Problem520.harperBlockEndpoint (j + 1) : ℝ) := by
    exact_mod_cast hpUpperNat
  have hendpointPos :
      (0 : ℝ) < (Problem520.harperBlockEndpoint (j + 1) : ℝ) := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos (j + 1)
  have hlogp :
      Real.log (p.1 : ℝ) ≤
        Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) :=
    Real.log_le_log hpPos hpUpper
  have hlogpNonneg : 0 ≤ Real.log (p.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hpNat)
  have hfarCast :
      (Problem520.harperBlockEndpoint (j + gap + 1) : ℝ) ≤ (y : ℝ) := by
    exact_mod_cast hy
  have hfarPos :
      (0 : ℝ) <
        (Problem520.harperBlockEndpoint (j + gap + 1) : ℝ) := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos (j + gap + 1)
  have hlogFar :
      Real.log (Problem520.harperBlockEndpoint (j + gap + 1) : ℝ) ≤
        Real.log (y : ℝ) :=
    Real.log_le_log hfarPos hfarCast
  have hlogScale :
      (2 : ℝ) ^ gap *
          Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) ≤
        Real.log (y : ℝ) := by
    rw [← log_harperBlockEndpoint_add_gap]
    exact hlogFar
  have hlogEndpointNonneg :
      0 ≤ Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) :=
    Real.log_nonneg (by
      have hbase := Problem520.harperBlockEndpoint_ge_sixteen (j + 1)
      exact_mod_cast (show 1 ≤ Problem520.harperBlockEndpoint (j + 1) by omega))
  have htwenty :
      20 * V * Real.log (p.1 : ℝ) ≤ Real.log (y : ℝ) := by
    calc
      20 * V * Real.log (p.1 : ℝ) ≤
          (2 : ℝ) ^ gap * Real.log (p.1 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hgap hlogpNonneg
      _ ≤ (2 : ℝ) ^ gap *
          Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogp (by positivity)
      _ ≤ Real.log (y : ℝ) := hlogScale
  have hyOne : 1 < y := by
    have hbase := Problem520.harperBlockEndpoint_ge_sixteen (j + gap + 1)
    omega
  have hlogYPos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hyOne)
  have hsmall :
      (4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ) ≤
        (1 / 5 : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hlogYPos).2
    nlinarith
  rw [Real.rpow_def_of_pos hpPos]
  have hexp := Real.one_sub_le_exp_neg
    ((4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ))
  calc
    (4 / 5 : ℝ) ≤
        1 - (4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ) := by
      linarith
    _ ≤ Real.exp
        (-((4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ))) := by
      exact hexp
    _ = Real.exp
        (Real.log (p.1 : ℝ) * (-(4 * V / Real.log (y : ℝ)))) := by
      congr 1
      ring




theorem harperRankinScheduledPrime_radialWeight_of_strongGap
    {V : ℝ} {gap : ℕ}
    (hgap : 80 * V ≤ (2 : ℝ) ^ gap)
    {j y : ℕ}
    (hy : Problem520.harperBlockEndpoint (j + gap + 1) ≤ y)
    (p : Problem520.HarperPrimeIndex y)
    (hpS : p ∈ Problem520.harperScheduledPrimeBlock y j) :
    (19 / 20 : ℝ) ≤
      (p.1 : ℝ) ^ (-(4 * V / Real.log (y : ℝ))) := by
  have hpNat : 1 ≤ p.1 := by
    have := Problem520.sixtyFour_le_prime_of_mem_harperScheduledPrimeBlock hpS
    omega
  have hpPos : (0 : ℝ) < (p.1 : ℝ) := by positivity
  have hpUpperNat :
      p.1 ≤ Problem520.harperBlockEndpoint (j + 1) :=
    ((Problem520.mem_harperScheduledPrimeBlock p).mp hpS).2
  have hpUpper :
      (p.1 : ℝ) ≤ (Problem520.harperBlockEndpoint (j + 1) : ℝ) := by
    exact_mod_cast hpUpperNat
  have hendpointPos :
      (0 : ℝ) < (Problem520.harperBlockEndpoint (j + 1) : ℝ) := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos (j + 1)
  have hlogp :
      Real.log (p.1 : ℝ) ≤
        Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) :=
    Real.log_le_log hpPos hpUpper
  have hlogpNonneg : 0 ≤ Real.log (p.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hpNat)
  have hfarCast :
      (Problem520.harperBlockEndpoint (j + gap + 1) : ℝ) ≤ (y : ℝ) := by
    exact_mod_cast hy
  have hfarPos :
      (0 : ℝ) <
        (Problem520.harperBlockEndpoint (j + gap + 1) : ℝ) := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos (j + gap + 1)
  have hlogFar :
      Real.log (Problem520.harperBlockEndpoint (j + gap + 1) : ℝ) ≤
        Real.log (y : ℝ) :=
    Real.log_le_log hfarPos hfarCast
  have hlogScale :
      (2 : ℝ) ^ gap *
          Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) ≤
        Real.log (y : ℝ) := by
    rw [← log_harperBlockEndpoint_add_gap]
    exact hlogFar
  have heighty :
      80 * V * Real.log (p.1 : ℝ) ≤ Real.log (y : ℝ) := by
    calc
      80 * V * Real.log (p.1 : ℝ) ≤
          (2 : ℝ) ^ gap * Real.log (p.1 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hgap hlogpNonneg
      _ ≤ (2 : ℝ) ^ gap *
          Real.log (Problem520.harperBlockEndpoint (j + 1) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogp (by positivity)
      _ ≤ Real.log (y : ℝ) := hlogScale
  have hyOne : 1 < y := by
    have hbase := Problem520.harperBlockEndpoint_ge_sixteen (j + gap + 1)
    omega
  have hlogYPos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hyOne)
  have hsmall :
      (4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ) ≤
        (1 / 20 : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hlogYPos).2
    nlinarith
  rw [Real.rpow_def_of_pos hpPos]
  have hexp := Real.one_sub_le_exp_neg
    ((4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ))
  calc
    (19 / 20 : ℝ) ≤
        1 - (4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ) := by
      linarith
    _ ≤ Real.exp
        (-((4 * V / Real.log (y : ℝ)) * Real.log (p.1 : ℝ))) := by
      exact hexp
    _ = Real.exp
        (Real.log (p.1 : ℝ) * (-(4 * V / Real.log (y : ℝ)))) := by
      congr 1
      ring




theorem exists_gap_harperRankinScheduledCentralBandVarianceWindow
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ gap J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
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
  obtain ⟨gap, hgap⟩ := exists_harperRankinRadialGap V
  obtain ⟨J, hwindow⟩ := exists_harperRankinScheduledCentralBandVarianceWindow
  refine ⟨gap, J, ?_⟩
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

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMixedOrdered.lean.
section

open Finset
open scoped BigOperators Classical

namespace Erdos.Problem1144

private theorem sum_offDiag_eq_two_sum_lt {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → α → ℝ)
    (hsym : ∀ a ∈ s, ∀ b ∈ s, f a b = f b a) :
    (∑ ab ∈ s.offDiag, f ab.1 ab.2) =
      2 * ∑ a ∈ s, ∑ b ∈ s.filter (fun b => a < b), f a b := by
  classical
  have hoff : s.offDiag = (s ×ˢ s).filter (fun ab => ab.1 ≠ ab.2) := by
    ext ab
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
    tauto
  have hp (a : α) (ha : a ∈ s) (b : α) (hb : b ∈ s) :
      (if a ≠ b then f a b else 0) =
        (if a < b then f a b else 0) + (if b < a then f b a else 0) := by
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [hab, hab.ne, not_lt_of_ge hab.le]
    · subst b; simp
    · simp [hab, hab.ne', not_lt_of_ge hab.le, hsym a ha b hb]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  calc
    _ = (∑ a ∈ s, ∑ b ∈ s, if a < b then f a b else 0) +
        ∑ a ∈ s, ∑ b ∈ s, if b < a then f b a else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact hp a ha b hb
    _ = (∑ a ∈ s, ∑ b ∈ s, if a < b then f a b else 0) +
        ∑ b ∈ s, ∑ a ∈ s, if b < a then f b a else 0 := by
      congr 1
      exact Finset.sum_comm
    _ = _ := by simp only [Finset.sum_filter]; ring

private theorem sum_offDiag_range_eq_two_triangular (m : ℕ) (f : ℕ → ℕ → ℝ)
    (hsym : ∀ a < m, ∀ b < m, f a b = f b a) :
    (∑ ab ∈ (Finset.range m).offDiag, f ab.1 ab.2) =
      2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m - i - 1), f i (i + j + 1) := by
  rw [sum_offDiag_eq_two_sum_lt _ f (by
    intro a ha b hb
    exact hsym a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb))]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hset : (Finset.range m).filter (fun j => i < j) = Finset.Ico (i + 1) m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.sub_sub]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega



theorem candidate_sum_offDiag_rademacher_interactions_le
    (w t : ℕ → ℝ) (hw : ∀ i, 0 < w i) (m : ℕ)
    (ht : ∀ i, i < m → 0 ≤ t i)
    (hgap : ∀ i, i + 1 < m → w i ≤ t (i + 1) - t i) :
    (∑ ab ∈ (Finset.range m).offDiag,
      (min (w ab.1) (w ab.2) / |t ab.1 - t ab.2| +
        min (w ab.1) (w ab.2) / |t ab.1 + t ab.2|)) ≤
      8 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
  have hmono : StrictMonoOn t (Set.Iio m) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Iio
    intro i _ hi hisucc
    change t i < t (i + 1)
    linarith [hgap i hisucc, hw i]
  rw [sum_offDiag_range_eq_two_triangular m
    (fun a b => min (w a) (w b) / |t a - t b| + min (w a) (w b) / |t a + t b|) (by
    intro a ha b hb
    simp only [min_comm (w a), abs_sub_comm (t a), add_comm (t a)])]
  have heq : (∑ i ∈ range m, ∑ j ∈ range (m - i - 1),
      (min (w i) (w (i + j + 1)) / |t i - t (i + j + 1)| +
        min (w i) (w (i + j + 1)) / |t i + t (i + j + 1)|)) =
      ∑ i ∈ range m, ∑ j ∈ range (m - i - 1),
        (min (w i) (w (i + j + 1)) / (t (i + j + 1) - t i) +
          min (w i) (w (i + j + 1)) / |t (i + j + 1) + t i|) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hij : i + j + 1 < m := by omega
    have hpos : 0 < t (i + j + 1) - t i :=
      sub_pos.mpr (hmono hi' hij (by omega))
    rw [abs_sub_comm, abs_of_pos hpos]
    rw [add_comm (t i)]
  rw [heq]
  have h := candidate_sum_rademacher_height_interactions_le w t hw m ht hgap
  linarith




theorem candidate_sum_survivor_rademacher_interactions_le
    {α : Type*} [LinearOrder α] [Inhabited α]
    (s : Finset α) (w t : α → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i < j → w i ≤ t j - t i) :
    (∑ ab ∈ s.offDiag,
      (min (w ab.1) (w ab.2) / |t ab.1 - t ab.2| +
        min (w ab.1) (w ab.2) / |t ab.1 + t ab.2|)) ≤
      8 * (s.card : ℝ) * Real.log ((s.card : ℝ) + 1) := by
  classical
  let e := s.orderEmbOfFin rfl
  let v : ℕ → α := fun n => if h : n < s.card then e ⟨n, h⟩ else default
  let w' : ℕ → ℝ := fun n => if h : n < s.card then w (e ⟨n, h⟩) else 1
  let t' : ℕ → ℝ := fun n => t (v n)
  have hv (n : ℕ) (hn : n < s.card) : v n = e ⟨n, hn⟩ := by simp [v, hn]
  have hvmem (n : ℕ) (hn : n < s.card) : v n ∈ s := by
    rw [hv n hn]
    exact s.orderEmbOfFin_mem rfl _
  have hvstrict (a b : ℕ) (ha : a < s.card) (hb : b < s.card) (hab : a < b) :
      v a < v b := by
    rw [hv a ha, hv b hb]
    exact e.strictMono (by exact hab)
  have hw' : ∀ n, 0 < w' n := by
    intro n
    dsimp only [w']
    split_ifs with hn
    · exact hw _ (s.orderEmbOfFin_mem rfl _)
    · norm_num
  have ht' : ∀ n, n < s.card → 0 ≤ t' n := fun n hn => ht _ (hvmem n hn)
  have hgap' : ∀ n, n + 1 < s.card → w' n ≤ t' (n + 1) - t' n := by
    intro n hn
    have hn' : n < s.card := by omega
    have h := hgap _ (hvmem n hn') _ (hvmem (n + 1) hn)
      (hvstrict n (n + 1) hn' hn (by omega))
    simpa [w', t', hv n hn', hn'] using h
  have hsum :
      (∑ ab ∈ (range s.card).offDiag,
        (min (w' ab.1) (w' ab.2) / |t' ab.1 - t' ab.2| +
          min (w' ab.1) (w' ab.2) / |t' ab.1 + t' ab.2|)) =
      ∑ ab ∈ s.offDiag,
        (min (w ab.1) (w ab.2) / |t ab.1 - t ab.2| +
          min (w ab.1) (w ab.2) / |t ab.1 + t ab.2|) := by
    apply Finset.sum_bij (fun ab _ => (v ab.1, v ab.2))
    · intro ab hab
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      refine Finset.mem_offDiag.mpr ⟨hvmem _ ha', hvmem _ hb', ?_⟩
      rw [hv _ ha', hv _ hb']
      intro he
      exact hne (congrArg Fin.val (e.injective he))
    · intro ab hab cd hcd he
      obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hab
      obtain ⟨hc, hd, _⟩ := Finset.mem_offDiag.mp hcd
      have he₁ := congrArg Prod.fst he
      have he₂ := congrArg Prod.snd he
      simp only [Prod.fst, Prod.snd] at he₁ he₂
      rw [hv _ (mem_range.mp ha), hv _ (mem_range.mp hc)] at he₁
      rw [hv _ (mem_range.mp hb), hv _ (mem_range.mp hd)] at he₂
      exact Prod.ext (congrArg Fin.val (e.injective he₁)) (congrArg Fin.val (e.injective he₂))
    · intro ab hab
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      let a := (s.orderIsoOfFin rfl).symm ⟨ab.1, ha⟩
      let b := (s.orderIsoOfFin rfl).symm ⟨ab.2, hb⟩
      have hae : v a.val = ab.1 := by
        rw [hv _ a.isLt]
        exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨ab.1, ha⟩)
      have hbe : v b.val = ab.2 := by
        rw [hv _ b.isLt]
        exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨ab.2, hb⟩)
      refine ⟨(a.val, b.val), Finset.mem_offDiag.mpr
        ⟨mem_range.mpr a.isLt, mem_range.mpr b.isLt, ?_⟩, ?_⟩
      · intro he
        exact hne (hae.symm.trans ((congrArg v he).trans hbe))
      · exact Prod.ext hae hbe
    · intro ab hab
      obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hab
      simp [w', t', hv _ (mem_range.mp ha), hv _ (mem_range.mp hb),
        mem_range.mp ha, mem_range.mp hb]
  rw [← hsum]
  exact candidate_sum_offDiag_rademacher_interactions_le w' t' hw' s.card ht' hgap'




theorem candidate_sum_fintype_rademacher_interactions_le
    {α : Type*} [Fintype α] (w t : α → ℝ)
    (hw : ∀ i, 0 < w i) (ht : ∀ i, 0 ≤ t i) (hinj : Function.Injective t)
    (hgap : ∀ i j, t i < t j → w i ≤ t j - t i) :
    (∑ ab ∈ (Finset.univ : Finset α).offDiag,
      (min (w ab.1) (w ab.2) / |t ab.1 - t ab.2| +
        min (w ab.1) (w ab.2) / |t ab.1 + t ab.2|)) ≤
      8 * (Fintype.card α : ℝ) * Real.log ((Fintype.card α : ℝ) + 1) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    letI : Inhabited α := Classical.inhabited_of_nonempty h
    letI : LinearOrder α := LinearOrder.lift' t hinj
    simpa only [Finset.card_univ] using
      candidate_sum_survivor_rademacher_interactions_le (Finset.univ : Finset α)
        w t (fun i _ => hw i) (fun i _ => ht i) (fun i _ j _ hij => hgap i j hij)


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperAbstractMomentRecursion.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520

























theorem rpow_le_max_one_self {x theta : ℝ}
    (hx : 0 ≤ x) (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    x ^ theta ≤ max 1 x := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 htheta0).trans (le_max_left _ _)
  · have h1x : 1 ≤ x := le_of_not_ge hx1
    exact (Real.rpow_le_self_of_one_le h1x htheta1).trans
      (le_max_right _ _)



theorem harperDyadicBadWeight_transfer_with_prefactor
    {N C Kbad : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (hKbad : 0 ≤ Kbad)
    (m : ℕ) :
    (Kbad * Real.exp (-2 * C / harperDyadicMomentGap m)) ^
          (harperDyadicBadHolderExponent m) *
        (harperDyadicMomentWeight N (m + 1)) ^
          (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) ≤
      (2 * max 1 Kbad * Real.exp (-C)) *
        harperDyadicMomentWeight N m := by
  have htheta0 := harperDyadicBadHolderExponent_nonneg m
  have htheta1 := harperDyadicBadHolderExponent_le_one m
  have hKpow :
      Kbad ^ harperDyadicBadHolderExponent m ≤ max 1 Kbad :=
    rpow_le_max_one_self hKbad htheta0 htheta1
  have hbare := harperDyadicBadWeight_transfer hN hC m
  rw [Real.mul_rpow hKbad (Real.exp_pos _).le]
  have hbare0 : 0 ≤
      (Real.exp (-2 * C / harperDyadicMomentGap m)) ^
          (harperDyadicBadHolderExponent m) *
        (harperDyadicMomentWeight N (m + 1)) ^
          (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) :=
    mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
      (Real.rpow_nonneg
        (harperDyadicMomentWeight_pos hN (m + 1)).le _)
  have hmax0 : 0 ≤ max 1 Kbad := le_trans (by norm_num) (le_max_left _ _)
  calc
    (Kbad ^ harperDyadicBadHolderExponent m *
          Real.exp (-2 * C / harperDyadicMomentGap m) ^
            harperDyadicBadHolderExponent m) *
        harperDyadicMomentWeight N (m + 1) ^
          (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) =
      Kbad ^ harperDyadicBadHolderExponent m *
        ((Real.exp (-2 * C / harperDyadicMomentGap m)) ^
            harperDyadicBadHolderExponent m *
          (harperDyadicMomentWeight N (m + 1)) ^
            (harperDyadicMomentExponent m /
              harperDyadicMomentExponent (m + 1))) := by ring
    _ ≤ max 1 Kbad *
        ((Real.exp (-2 * C / harperDyadicMomentGap m)) ^
            harperDyadicBadHolderExponent m *
          (harperDyadicMomentWeight N (m + 1)) ^
            (harperDyadicMomentExponent m /
              harperDyadicMomentExponent (m + 1))) :=
      mul_le_mul_of_nonneg_right hKpow hbare0
    _ ≤ max 1 Kbad *
        ((2 * Real.exp (-C)) * harperDyadicMomentWeight N m) :=
      mul_le_mul_of_nonneg_left hbare hmax0
    _ = (2 * max 1 Kbad * Real.exp (-C)) *
        harperDyadicMomentWeight N m := by ring



theorem two_mul_max_mul_exp_neg_le_half
    {C Kbad : ℝ}
    (hC : Real.log (4 * max 1 Kbad) ≤ C) :
    2 * max 1 Kbad * Real.exp (-C) ≤ 1 / 2 := by
  have hmax : 0 < max 1 Kbad :=
    lt_of_lt_of_le (by norm_num) (le_max_left 1 Kbad)
  have hfour : 0 < 4 * max 1 Kbad := mul_pos (by norm_num) hmax
  have hExp : Real.exp (-C) ≤
      Real.exp (-Real.log (4 * max 1 Kbad)) := by
    rw [Real.exp_le_exp]
    linarith
  have hlog : Real.exp (-Real.log (4 * max 1 Kbad)) =
      (4 * max 1 Kbad)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hfour]
  rw [hlog] at hExp
  have hnonneg : 0 ≤ 2 * max 1 Kbad := by positivity
  calc
    2 * max 1 Kbad * Real.exp (-C) ≤
        2 * max 1 Kbad * (4 * max 1 Kbad)⁻¹ :=
      mul_le_mul_of_nonneg_left hExp hnonneg
    _ = 1 / 2 := by field_simp; norm_num




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperVarianceExplicitBarrier.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos
namespace Problem520

noncomputable section






















theorem harperScheduledOffDiagonalCDFDistance_le_strong_of_variance_quarter
    {y j : ℕ} {t u : ℝ}
    (hvar : (1 / 4 : ℝ) <
      harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t u) :
    harperCDFDistance
        (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u)
        (harperGaussianBlockLaw y
          (harperScheduledPrimeBlock y j) t u) ≤
      130 / harperScheduledStrongComparisonFrequency j := by
  let V : ℝ := harperLinearBlockVariance y
    (harperScheduledPrimeBlock y j) t u
  let T : ℝ := harperScheduledStrongComparisonFrequency j
  have hV : (1 / 4 : ℝ) < V := hvar
  have hVnn : harperLinearBlockVarianceNNReal y
      (harperScheduledPrimeBlock y j) t u ≠ 0 := by
    intro hzero
    have hcoezero : V = 0 := by
      simpa only [V, coe_harperLinearBlockVarianceNNReal, NNReal.coe_zero] using
        congrArg ((↑·) : NNReal → ℝ) hzero
    linarith
  have hT : 0 < T := harperScheduledStrongComparisonFrequency_pos j
  have hfrequency : 2 * T ≤ Real.sqrt (harperBlockEndpoint j : ℝ) :=
    harperScheduledStrongComparisonFrequency_condition j
  have hbase := harperCDFDistance_scheduledBlock_le_of_fejer_identity
    y j t u T hT hfrequency hVnn
      (by simpa only [T] using
        harperScheduledStrongFejerSmoothedCDFIdentity y j t u)
  have hkernel :
      (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
          (32 * T ^ 3 + T ^ 4) ≤ 33 / T := by
    simpa only [T] using
      harperScheduledStrongComparisonFrequency_kernel_budget j
  have hkernel' :
      (2 * Real.pi)⁻¹ *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
            (32 * T ^ 3 + T ^ 4) ≤ 33 / T := by
    calc
      (2 * Real.pi)⁻¹ *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
            (32 * T ^ 3 + T ^ 4) =
          (2 * Real.pi)⁻¹ *
            ((Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
              (32 * T ^ 3 + T ^ 4)) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * (33 / T) := by gcongr
      _ ≤ 1 * (33 / T) := by
        gcongr
        exact fejer_coefficient_le_one
      _ = 33 / T := by ring
  have hvarinv : (Real.sqrt V)⁻¹ ≤ 2 :=
    inv_sqrt_le_two_of_one_quarter_lt hV
  have hvariance : 16 * (Real.sqrt V)⁻¹ / T ≤ 32 / T := by
    rw [div_le_div_iff_of_pos_right hT]
    nlinarith
  calc
    harperCDFDistance
          (harperCenteredLinearBlockLaw y
            (harperScheduledPrimeBlock y j) t u)
          (harperGaussianBlockLaw y
            (harperScheduledPrimeBlock y j) t u) ≤
        2 * ((2 * Real.pi)⁻¹ *
            (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
              (32 * T ^ 3 + T ^ 4) +
          16 * (Real.sqrt V)⁻¹ / T) := by
      simpa only [T, V, coe_harperLinearBlockVarianceNNReal] using hbase
    _ ≤ 2 * (33 / T + 32 / T) := by gcongr
    _ = 130 / T := by ring
    _ = 130 / harperScheduledStrongComparisonFrequency j := rfl





theorem eventually_harperScheduledOffDiagonalRelativeIntervalProbability_le_one_add_width_mul_gaussian_of_variance :
    ∀ᶠ j : ℕ in atTop, ∀ y : ℕ, ∀ t u a : ℝ,
      (1 / 4 : ℝ) <
          harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t u →
      harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t u < (1 / 2 : ℝ) →
      |a| + 1 ≤ (1 / 4 : ℝ) *
          Real.sqrt (((2 ^ j : ℕ) : ℝ)) →
      (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u).real
            (Ioc a (a + harperScheduledRelativeIntervalWidth j)) ≤
        (1 + harperScheduledRelativeIntervalWidth j) *
          (harperGaussianBlockLaw y
            (harperScheduledPrimeBlock y j) t u).real
              (Ioc a (a + harperScheduledRelativeIntervalWidth j)) := by
  filter_upwards
    [eventually_harperScheduledStrongBudget_le_width_mul_relativeGaussianMass]
      with j hbudget
  intro y t u a hvarLower hvarUpper ha
  let rho := harperCenteredLinearBlockLaw y
    (harperScheduledPrimeBlock y j) t u
  let nu := harperGaussianBlockLaw y
    (harperScheduledPrimeBlock y j) t u
  let delta := harperScheduledRelativeIntervalWidth j
  have hdist : harperCDFDistance rho nu ≤
      130 / harperScheduledStrongComparisonFrequency j :=
    harperScheduledOffDiagonalCDFDistance_le_strong_of_variance_quarter
      hvarLower
  have habs : |rho.real (Ioc a (a + delta)) -
      nu.real (Ioc a (a + delta))| ≤ 2 * harperCDFDistance rho nu :=
    abs_measureReal_Ioc_sub_le_two_mul_cdfDistance rho nu
      (by dsimp [delta]; linarith [harperScheduledRelativeIntervalWidth_pos j])
  have hgaussian :
      (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) ≤
        nu.real (Ioc a (a + delta)) := by
    dsimp only [nu, harperGaussianBlockLaw]
    exact gaussianReal_real_Ioc_ge_of_variance_quarter_half
      (v := harperLinearBlockVarianceNNReal y
        (harperScheduledPrimeBlock y j) t u)
      (by simpa only [coe_harperLinearBlockVarianceNNReal] using hvarLower.le)
      (by simpa only [coe_harperLinearBlockVarianceNNReal] using hvarUpper.le)
      (by simpa only [delta] using harperScheduledRelativeIntervalWidth_pos j)
      (by simpa only [delta] using harperScheduledRelativeIntervalWidth_le_one j)
  have hbudget' := hbudget a ha
  have herr : rho.real (Ioc a (a + delta)) -
      nu.real (Ioc a (a + delta)) ≤
        delta * nu.real (Ioc a (a + delta)) := by
    calc
      rho.real (Ioc a (a + delta)) - nu.real (Ioc a (a + delta)) ≤
          |rho.real (Ioc a (a + delta)) -
            nu.real (Ioc a (a + delta))| := le_abs_self _
      _ ≤ 2 * harperCDFDistance rho nu := habs
      _ ≤ 2 * (130 / harperScheduledStrongComparisonFrequency j) := by
        gcongr
      _ = 260 / harperScheduledStrongComparisonFrequency j := by ring
      _ ≤ delta * ((delta / 2) *
          Real.exp (-2 * (|a| + 1) ^ 2)) := by
        simpa only [delta] using hbudget'
      _ ≤ delta * nu.real (Ioc a (a + delta)) := by
        gcongr
        exact (harperScheduledRelativeIntervalWidth_pos j).le
  dsimp only [rho, nu, delta] at herr ⊢
  linarith






theorem eventually_harperScheduledOffDiagonalModerateCoordinateCell_le_exp_two_mul_gaussian_of_variance :
    ∀ᶠ start : ℕ in atTop, ∀ n y : ℕ, ∀ t : ℝ,
      ∀ u : Fin n → ℝ,
      (∀ i : Fin n,
        (1 / 4 : ℝ) <
            harperLinearBlockVariance y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) ∧
          harperLinearBlockVariance y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) <
            (1 / 2 : ℝ)) →
      ∀ z : Fin n → ℤ,
        (∀ i : Fin n,
          |(z i : ℝ) *
              harperScheduledRelativeIntervalWidth
                (start + (i : ℕ))| + 1 ≤
            (1 / 4 : ℝ) *
              Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ))) →
        (Measure.pi (fun i : Fin n ↦
          harperCenteredLinearBlockLaw y
            (harperScheduledPrimeBlock y
              (start + (i : ℕ))) t (u i))).real
            (harperLatticeIocCell
              (fun i : Fin n ↦
                harperScheduledRelativeIntervalWidth
                  (start + (i : ℕ))) z) ≤
          Real.exp 2 *
            (Measure.pi (fun i : Fin n ↦
              harperGaussianBlockLaw y
                (harperScheduledPrimeBlock y
                  (start + (i : ℕ))) t (u i))).real
              (harperLatticeIocCell
                (fun i : Fin n ↦
                  harperScheduledRelativeIntervalWidth
                    (start + (i : ℕ))) z) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    eventually_harperScheduledOffDiagonalRelativeIntervalProbability_le_one_add_width_mul_gaussian_of_variance
  filter_upwards [eventually_ge_atTop J] with start hstart
  intro n y t u hvar z hz
  let rho : Fin n → Measure ℝ := fun i ↦
    harperCenteredLinearBlockLaw y
      (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)
  let nu : Fin n → Measure ℝ := fun i ↦
    harperGaussianBlockLaw y
      (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)
  let delta : Fin n → ℝ := fun i ↦
    harperScheduledRelativeIntervalWidth (start + (i : ℕ))
  let C : Fin n → ℝ := fun i ↦ 1 + delta i
  have hcoord (i : Fin n) :
      (rho i).real (Ioc ((z i : ℝ) * delta i)
        ((z i : ℝ) * delta i + delta i)) ≤
        C i * (nu i).real (Ioc ((z i : ℝ) * delta i)
          ((z i : ℝ) * delta i + delta i)) := by
    exact hJ (start + (i : ℕ))
      (hstart.trans (Nat.le_add_right start (i : ℕ))) y t (u i)
      ((z i : ℝ) * delta i) (hvar i).1 (hvar i).2
      (by simpa only [delta] using hz i)
  have hprod := measureReal_pi_coordinateCell_le_prod_mul rho nu C
    (fun i ↦ (z i : ℝ) * delta i) delta hcoord
  have hCprod : (∏ i, C i) ≤ Real.exp 2 := by
    simpa only [C, delta] using
      prod_one_add_harperScheduledRelativeIntervalWidth_le_exp_two start n
  calc
    (Measure.pi rho).real (harperLatticeIocCell delta z) ≤
        (∏ i, C i) *
          (Measure.pi nu).real (harperLatticeIocCell delta z) := by
      simpa only [harperLatticeIocCell] using hprod
    _ ≤ Real.exp 2 *
        (Measure.pi nu).real (harperLatticeIocCell delta z) := by
      exact mul_le_mul_of_nonneg_right hCprod (by positivity)


theorem eventually_harperScheduledOffDiagonalModerateBoxBarrierProbability_le_exp_two_mul_gaussian_of_variance :
    ∀ᶠ start : ℕ in atTop, ∀ n y : ℕ, ∀ t : ℝ,
      ∀ u : Fin n → ℝ,
      (∀ i : Fin n,
        (1 / 4 : ℝ) <
            harperLinearBlockVariance y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) ∧
          harperLinearBlockVariance y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) <
            (1 / 2 : ℝ)) →
      ∀ lower upper : Fin n → ℝ,
        (Measure.pi (fun i : Fin n ↦
          harperCenteredLinearBlockLaw y
            (harperScheduledPrimeBlock y
              (start + (i : ℕ))) t (u i))).real
            (harperPartialSumBarrierSet lower upper ∩
              harperCoordinateBox
                (harperScheduledModerateRadius start n)) ≤
          Real.exp 2 *
            (Measure.pi (fun i : Fin n ↦
              harperGaussianBlockLaw y
                (harperScheduledPrimeBlock y
                  (start + (i : ℕ))) t (u i))).real
              (harperExpandedPartialSumBarrierSet lower upper
                (harperScheduledRelativeCellWidth start n)) := by
  filter_upwards
    [eventually_harperScheduledOffDiagonalModerateCoordinateCell_le_exp_two_mul_gaussian_of_variance]
      with start hcell
  intro n y t u hvar lower upper
  apply measureReal_inter_barrier_box_le_expandedBarrier
    (P := Measure.pi (fun i : Fin n ↦
      harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)))
    (Q := Measure.pi (fun i : Fin n ↦
      harperGaussianBlockLaw y
        (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)))
    (C := Real.exp 2) (by positivity)
    (delta := harperScheduledRelativeCellWidth start n)
    (R := harperScheduledModerateRadius start n)
    (lower := lower) (upper := upper)
    (harperScheduledRelativeCellWidth_pos start n)
  intro z hz
  have hmoderate : ∀ i : Fin n,
      |(z i : ℝ) *
          harperScheduledRelativeIntervalWidth (start + (i : ℕ))| + 1 ≤
        (1 / 4 : ℝ) *
          Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ)) := by
    intro i
    simpa only [harperScheduledRelativeCellWidth,
      harperScheduledModerateThreshold] using
        abs_scheduledLatticeCell_lowerCorner_add_one_le_of_mem_activeSlice
          hz i
  exact hcell n y t u hvar z hmoderate





theorem harperScheduledOffDiagonalGaussianWalk_expandedReverseLogBarrier_probability_le_of_variance
    {y start n : ℕ} (hn : 0 < n) (t : ℝ) (u : Fin n → ℝ)
    (hvar : ∀ i : Fin n,
      (1 / 4 : ℝ) <
          harperLinearBlockVariance y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) ∧
        harperLinearBlockVariance y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) <
          (1 / 2 : ℝ))
    {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (lower : Fin n → ℝ) :
    (harperScheduledOffDiagonalGaussianProductMeasure
      y start n t u).real
        (harperExpandedPartialSumBarrierSet lower
          (harperNormalizedReverseLogBarrier n x c)
          (harperScheduledRelativeCellWidth start n)) ≤
      64 * (x + 4) / Real.sqrt (n : ℝ) := by
  have hvariance : ∀ i : Fin n,
      (1 / 4 : ℝ≥0) ≤
          harperScheduledOffDiagonalGaussianVariance y start n t u i ∧
        harperScheduledOffDiagonalGaussianVariance y start n t u i ≤
          (1 / 2 : ℝ≥0) := by
    intro i
    constructor
    · exact_mod_cast (hvar i).1.le
    · exact_mod_cast (hvar i).2.le
  have hbarrier : ∀ k : Fin n,
      harperNormalizedReverseLogBarrier n x c k +
          harperCumulativeCellWidth
            (harperScheduledRelativeCellWidth start n) k ≤ x + 2 := by
    intro k
    have hreverse := harperNormalizedReverseLogBarrier_le n x hc k
    have hwidth := harperCumulativeScheduledRelativeCellWidth_le_two start n k
    linarith
  have hsubset :
      harperExpandedPartialSumBarrierSet lower
          (harperNormalizedReverseLogBarrier n x c)
          (harperScheduledRelativeCellWidth start n) ⊆
        gaussianWalkSurvivalSet n (x + 2) :=
    harperExpandedPartialSumBarrierSet_subset_gaussianWalkSurvivalSet
      (lower := lower) hbarrier
  have hwalk := gaussianVarianceWalk_quarter_half_probability_le_fin
    n hn (harperScheduledOffDiagonalGaussianVariance y start n t u)
      (by linarith : 0 ≤ x + 2)
      (fun i ↦ (hvariance i).1) (fun i ↦ (hvariance i).2)
  calc
    (harperScheduledOffDiagonalGaussianProductMeasure
        y start n t u).real
          (harperExpandedPartialSumBarrierSet lower
            (harperNormalizedReverseLogBarrier n x c)
            (harperScheduledRelativeCellWidth start n)) ≤
        (harperScheduledOffDiagonalGaussianProductMeasure
          y start n t u).real (gaussianWalkSurvivalSet n (x + 2)) :=
      measureReal_mono hsubset
    _ ≤ 64 * (x + 2 + 2) / Real.sqrt (n : ℝ) := by
      simpa only [harperScheduledOffDiagonalGaussianProductMeasure] using hwalk
    _ = 64 * (x + 4) / Real.sqrt (n : ℝ) := by ring


end
end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperTiltedVaryingBarrier.lean.
section

open Finset MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520












theorem iIndepFun_harperScheduledCenteredBlockSumsVarying
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ) :
    iIndepFun
      (fun i : Fin n ↦
        harperCenteredLinearPrimeBlockSum y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i))
      (harperTiltedCubeLaw y t) := by
  let κ : Fin n → Type := fun i ↦
    {p : HarperPrimeIndex y //
      p ∈ harperScheduledPrimeBlock y (start + (i : ℕ))}
  let embed : (p : (i : Fin n) × κ i) → HarperPrimeIndex y :=
    fun p ↦ p.2.1
  have hblocks : Pairwise fun i j : Fin n ↦
      Disjoint
        (harperScheduledPrimeBlock y (start + (i : ℕ)))
        (harperScheduledPrimeBlock y (start + (j : ℕ))) := by
    intro i j hij
    apply disjoint_harperScheduledPrimeBlock y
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
        fun eta : HarperPrimeCube y ↦ eta (embed p))
      (harperTiltedCubeLaw y t) :=
    iIndepFun.precomp hembed
      (iIndepFun_harperTiltedCube_coordinates y t)
  have hgroup : iIndepFun
      (fun i : Fin n ↦ fun eta : HarperPrimeCube y ↦
        fun p : κ i ↦ eta p.1)
      (harperTiltedCubeLaw y t) := by
    simpa only [embed] using
      iIndepFun_piCurry_of_iIndepFun
        (fun p : (i : Fin n) × κ i ↦
          fun eta : HarperPrimeCube y ↦ eta (embed p))
        (fun _p ↦ measurable_of_finite _) hflat
  let blockSum : (i : Fin n) → (κ i → Bool) → ℝ :=
    fun i z ↦ ∑ p : κ i,
      harperCenteredLinearPrimeIncrement p.1.1 t (u i) (z p)
  have hsum := hgroup.comp blockSum
    (fun _i ↦ measurable_of_finite _)
  apply hsum.congr
  intro i
  exact ae_of_all (harperTiltedCubeLaw y t) fun eta ↦ by
    change blockSum i (fun p : κ i ↦ eta p.1) =
      harperCenteredLinearPrimeBlockSum y
        (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i) eta
    unfold blockSum harperCenteredLinearPrimeBlockSum
    exact Finset.sum_coe_sort
      (harperScheduledPrimeBlock y (start + (i : ℕ)))
      (fun p ↦ harperCenteredLinearPrimeIncrement p.1 t (u i) (eta p))


theorem map_harperScheduledCenteredBlockVectorVarying_eq_pi
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ) :
    Measure.map
        (harperScheduledCenteredBlockVectorVarying y start n t u)
        (harperTiltedCubeLaw y t) =
      Measure.pi (fun i : Fin n ↦
        harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)) := by
  have hmeas : ∀ i : Fin n, Measurable
      (harperCenteredLinearPrimeBlockSum y
        (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)) :=
    fun _i ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (hmeas i).aemeasurable)).mp
      (iIndepFun_harperScheduledCenteredBlockSumsVarying
        y start n t u)
  exact h

theorem measurable_harperScheduledCenteredBlockVectorVarying
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ) :
    Measurable
      (harperScheduledCenteredBlockVectorVarying y start n t u) := by
  exact measurable_of_finite _


theorem measurableSet_harperPartialSumBarrierSet
    {n : ℕ} (lower upper : Fin n → ℝ) :
    MeasurableSet (harperPartialSumBarrierSet lower upper) := by
  have hsum (k : Fin n) : Measurable
      (fun omega : Fin n → ℝ ↦ harperPathPartialSum omega k) := by
    unfold harperPathPartialSum
    exact Finset.measurable_sum _ fun i _hi ↦ measurable_pi_apply i
  rw [show harperPartialSumBarrierSet lower upper =
      ⋂ k : Fin n,
        {omega : Fin n → ℝ |
          lower k ≤ harperPathPartialSum omega k ∧
            harperPathPartialSum omega k ≤ upper k} by
    ext omega
    simp only [mem_harperPartialSumBarrierSet, mem_iInter, mem_setOf_eq]]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_le measurable_const (hsum k)).inter
      (measurableSet_le (hsum k) measurable_const)



theorem harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    (harperTiltedCubeLaw y t).real
        ((harperScheduledCenteredBlockVectorVarying y start n t u) ⁻¹' A) =
      (Measure.pi (fun i : Fin n ↦
        harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i))).real A := by
  have hmap := map_measureReal_apply
    (μ := harperTiltedCubeLaw y t)
    (measurable_harperScheduledCenteredBlockVectorVarying
      y start n t u) hA
  rw [map_harperScheduledCenteredBlockVectorVarying_eq_pi] at hmap
  exact hmap.symm



noncomputable def harperTiltedVaryingModerateReverseLogBarrierEvent
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ)
    (x c : ℝ) (lower : Fin n → ℝ) : Set (HarperPrimeCube y) :=
  (harperScheduledCenteredBlockVectorVarying y start n t u) ⁻¹'
    (harperPartialSumBarrierSet lower
        (harperNormalizedReverseLogBarrier n x c) ∩
      harperCoordinateBox (harperScheduledModerateRadius start n))



end Problem520
end Erdos

end
