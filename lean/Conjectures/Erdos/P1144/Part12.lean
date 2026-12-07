import Conjectures.Erdos.P1144.Part11
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Erdos.P1144.Part03
import Conjectures.Erdos.P1144.Part09
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Exp

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperLogTaylor.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem520

















noncomputable def harperComplexPrimeTerm
    (omega : Omega) (p : ℕ) (t : ℝ) : ℂ :=
  ((ε omega p / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
    Complex.exp
      ((-(t * Real.log (p : ℝ)) : ℝ) * Complex.I)

theorem norm_harperComplexPhase (u : ℝ) :
    ‖Complex.exp ((-u : ℝ) * Complex.I)‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I (-u)

theorem norm_harperComplexPrimeTerm
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖harperComplexPrimeTerm omega p t‖ = (Real.sqrt (p : ℝ))⁻¹ := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [harperComplexPrimeTerm, norm_mul, norm_harperComplexPhase]
  simp only [mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_div, abs_ε, abs_of_pos (Real.sqrt_pos.2 hpR)]
  simp

@[simp] theorem harperComplexPrimeTerm_re
    (omega : Omega) (p : ℕ) (t : ℝ) :
    (harperComplexPrimeTerm omega p t).re =
      ε omega p * Real.cos (t * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ) := by
  rw [harperComplexPrimeTerm, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, Complex.mul_re,
    Complex.ofReal_re, Complex.add_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, Complex.I_im, mul_one]
  ring

@[simp] theorem harperComplexPrimeTerm_im
    (omega : Omega) (p : ℕ) (t : ℝ) :
    (harperComplexPrimeTerm omega p t).im =
      -(ε omega p * Real.sin (t * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ)) := by
  rw [harperComplexPrimeTerm, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, Complex.mul_im,
    Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero]
  ring



theorem harperEulerFactor_eq_normSq_complex
    (omega : Omega) (p : ℕ) (t : ℝ) :
    harperEulerFactor omega p t =
      ‖1 + harperComplexPrimeTerm omega p t‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re,
    harperComplexPrimeTerm_re, Complex.add_im, Complex.one_im,
    harperComplexPrimeTerm_im]
  unfold harperEulerFactor
  ring

theorem harperEulerFactor_pos
    (omega : Omega) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    0 < harperEulerFactor omega p t := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsqrtOne : (1 : ℝ) < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using hpR
  have htermLt : ‖harperComplexPrimeTerm omega p t‖ < 1 := by
    rw [norm_harperComplexPrimeTerm omega hp.pos t]
    exact (inv_lt_one₀ (Real.sqrt_pos.2 (by positivity))).2 hsqrtOne
  have hne : 1 + harperComplexPrimeTerm omega p t ≠ 0 := by
    intro hzero
    have hneg : harperComplexPrimeTerm omega p t = -1 := by
      exact eq_neg_of_add_eq_zero_right hzero
    have hone : ‖harperComplexPrimeTerm omega p t‖ = 1 := by
      rw [hneg]
      norm_num
    linarith
  rw [harperEulerFactor_eq_normSq_complex]
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

theorem norm_harperComplexPrimeTerm_le_half
    (omega : Omega) {p : ℕ} (hp : 4 ≤ p) (t : ℝ) :
    ‖harperComplexPrimeTerm omega p t‖ ≤ 1 / 2 := by
  rw [norm_harperComplexPrimeTerm omega (by omega) t]
  have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hp
  simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hsqrt


noncomputable def harperLogQuadratic (z : ℂ) : ℂ := z - z ^ 2 / 2




theorem harperLogQuadratic_primeTerm_re
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (harperLogQuadratic (harperComplexPrimeTerm omega p t)).re =
      ε omega p * Real.cos (t * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ) -
        Real.cos (2 * (t * Real.log (p : ℝ))) / (2 * (p : ℝ)) := by
  let θ : ℝ := t * Real.log (p : ℝ)
  let a : ℝ := ε omega p / Real.sqrt (p : ℝ)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  have haSq : a ^ 2 = (p : ℝ)⁻¹ := by
    dsimp [a]
    rw [div_pow, ε_sq, hsqrtSq]
    simp [one_div]
  unfold harperLogQuadratic
  rw [pow_two]
  simp only [Complex.sub_re, Complex.div_re, Complex.mul_re, Complex.mul_im,
    harperComplexPrimeTerm_re, harperComplexPrimeTerm_im]
  norm_num [Complex.normSq]
  have hre : ε omega p * Real.cos (t * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ) = a * Real.cos θ := by
    dsimp [a, θ]
    ring
  have him : ε omega p * Real.sin (t * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ) = a * Real.sin θ := by
    dsimp [a, θ]
    ring
  rw [hre, him]
  change ((a * Real.cos θ) * (a * Real.cos θ) -
        (a * Real.sin θ) * (a * Real.sin θ)) * 2 / 4 =
      Real.cos (2 * θ) / (2 * (p : ℝ))
  rw [show Real.cos (2 * θ) =
      Real.cos θ ^ 2 - Real.sin θ ^ 2 by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]]
  rw [show a * Real.cos θ * (a * Real.cos θ) -
        a * Real.sin θ * (a * Real.sin θ) =
      a ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) by ring, haSq]
  dsimp [a, θ]
  field_simp
  ring


noncomputable def harperLogPrimeIncrement
    (omega : Omega) (p : ℕ) (t : ℝ) : ℝ :=
  (Complex.log (1 + harperComplexPrimeTerm omega p t)).re



theorem harperLogPrimeIncrement_eq_half_log_factor
    (omega : Omega) (p : ℕ) (t : ℝ) :
    harperLogPrimeIncrement omega p t =
      (1 / 2 : ℝ) * Real.log (harperEulerFactor omega p t) := by
  rw [harperLogPrimeIncrement, Complex.log_re,
    harperEulerFactor_eq_normSq_complex, Real.log_pow]
  ring

theorem harperEulerDensity_pos
    (y : ℕ) (omega : Omega) (t : ℝ) :
    0 < harperEulerDensity y omega t := by
  unfold harperEulerDensity
  exact Finset.prod_pos fun p hp ↦
    harperEulerFactor_pos omega
      (Nat.prime_of_mem_primesBelow hp) t



theorem norm_log_one_add_harperPrimeTerm_sub_quadratic_le
    (omega : Omega) {p : ℕ} (hp : 4 ≤ p) (t : ℝ) :
    ‖Complex.log (1 + harperComplexPrimeTerm omega p t) -
        harperLogQuadratic (harperComplexPrimeTerm omega p t)‖ ≤
      (2 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  let z := harperComplexPrimeTerm omega p t
  have hzhalf : ‖z‖ ≤ 1 / 2 :=
    norm_harperComplexPrimeTerm_le_half omega hp t
  have hzlt : ‖z‖ < 1 := hzhalf.trans_lt (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 2 hzlt
  have hpoly : Complex.log (1 + z) - Complex.logTaylor 3 z =
      Complex.log (1 + z) - harperLogQuadratic z := by
    congr 1
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero,
      harperLogQuadratic]
    ring
  rw [hpoly] at h
  norm_num at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ (2 : ℝ) := by
    apply (inv_le_comm₀ (by linarith [norm_nonneg z]) (by norm_num)).2
    linarith
  have hnorm := norm_harperComplexPrimeTerm omega (by omega : 0 < p) t
  calc
    ‖Complex.log (1 + z) - harperLogQuadratic z‖ ≤
        ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ / 3 := h
    _ ≤ ‖z‖ ^ 3 * 2 / 3 := by
      gcongr
    _ = (2 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
      rw [hnorm]
      ring



theorem abs_harperLogPrimeIncrement_sub_main_le
    (omega : Omega) {p : ℕ} (hp : 4 ≤ p) (t : ℝ) :
    |harperLogPrimeIncrement omega p t -
        (ε omega p * Real.cos (t * Real.log (p : ℝ)) /
            Real.sqrt (p : ℝ) -
          Real.cos (2 * (t * Real.log (p : ℝ))) / (2 * (p : ℝ)))| ≤
      (2 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  let z := harperComplexPrimeTerm omega p t
  let A := Complex.log (1 + z) - harperLogQuadratic z
  calc
    |harperLogPrimeIncrement omega p t -
        (ε omega p * Real.cos (t * Real.log (p : ℝ)) /
            Real.sqrt (p : ℝ) -
          Real.cos (2 * (t * Real.log (p : ℝ))) / (2 * (p : ℝ)))| =
        |A.re| := by
      congr 1
      dsimp [A, z, harperLogPrimeIncrement]
      rw [harperLogQuadratic_primeTerm_re omega (by omega) t]
    _ ≤ ‖A‖ := Complex.abs_re_le_norm A
    _ ≤ (2 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
      exact norm_log_one_add_harperPrimeTerm_sub_quadratic_le
        omega hp t



theorem summable_harperCubicScale :
    Summable (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ ^ 3) := by
  have h := Real.summable_nat_rpow.mpr
    (by norm_num : (-3 / 2 : ℝ) < -1)
  convert h using 1
  funext n
  rw [← Real.rpow_neg_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (Real.sqrt_nonneg (n : ℝ)), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperTiltedLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520














noncomputable def harperCoordinateFactor (p : ℕ) (t : ℝ) (b : Bool) : ℝ :=
  harperEulerFactor (fun _ ↦ b) p t

theorem harperCoordinateFactor_nonneg (p : ℕ) (t : ℝ) (b : Bool) :
    0 ≤ harperCoordinateFactor p t b :=
  harperEulerFactor_nonneg (fun _ ↦ b) p t


theorem harperCoordinateFactor_false_add_true (p : ℕ) (t : ℝ) :
    harperCoordinateFactor p t false + harperCoordinateFactor p t true =
      2 * (1 + (p : ℝ)⁻¹) := by
  by_cases hp : p = 0
  · subst p
    norm_num [harperCoordinateFactor, harperEulerFactor, ε]
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    rw [harperCoordinateFactor, harperCoordinateFactor,
      harperEulerFactor_eq (fun _ ↦ false) hp0,
      harperEulerFactor_eq (fun _ ↦ true) hp0]
    simp [ε]
    ring


noncomputable def harperTiltedCoinWeight (p : ℕ) (t : ℝ) (b : Bool) : ℝ :=
  harperCoordinateFactor p t b / (2 * (1 + (p : ℝ)⁻¹))

theorem harperTiltedCoinWeight_nonneg (p : ℕ) (t : ℝ) (b : Bool) :
    0 ≤ harperTiltedCoinWeight p t b := by
  unfold harperTiltedCoinWeight
  exact div_nonneg (harperCoordinateFactor_nonneg p t b) (by positivity)

theorem harperTiltedCoinWeight_false_add_true (p : ℕ) (t : ℝ) :
    harperTiltedCoinWeight p t false + harperTiltedCoinWeight p t true = 1 := by
  unfold harperTiltedCoinWeight
  rw [← add_div, harperCoordinateFactor_false_add_true]
  field_simp


noncomputable def harperTiltedCoinWeightNNReal
    (p : ℕ) (t : ℝ) (b : Bool) : ℝ≥0 :=
  ⟨harperTiltedCoinWeight p t b, harperTiltedCoinWeight_nonneg p t b⟩

@[simp] theorem coe_harperTiltedCoinWeightNNReal
    (p : ℕ) (t : ℝ) (b : Bool) :
    (harperTiltedCoinWeightNNReal p t b : ℝ) =
      harperTiltedCoinWeight p t b := rfl

theorem harperTiltedCoinWeightNNReal_false_add_true (p : ℕ) (t : ℝ) :
    harperTiltedCoinWeightNNReal p t false +
        harperTiltedCoinWeightNNReal p t true = 1 := by
  ext
  exact harperTiltedCoinWeight_false_add_true p t



noncomputable def harperTiltedCoin (p : ℕ) (t : ℝ) : Measure Bool :=
  (harperTiltedCoinWeightNNReal p t false : ℝ≥0∞) • Measure.dirac false +
    (harperTiltedCoinWeightNNReal p t true : ℝ≥0∞) • Measure.dirac true

instance harperTiltedCoin_isProbabilityMeasure (p : ℕ) (t : ℝ) :
    IsProbabilityMeasure (harperTiltedCoin p t) where
  measure_univ := by
    simp [harperTiltedCoin]
    rw [← ENNReal.coe_add, harperTiltedCoinWeightNNReal_false_add_true]
    simp

@[simp] theorem harperTiltedCoin_apply_singleton
    (p : ℕ) (t : ℝ) (b : Bool) :
    harperTiltedCoin p t {b} =
      (harperTiltedCoinWeightNNReal p t b : ℝ≥0∞) := by
  cases b <;> simp [harperTiltedCoin] <;>
    rw [ENNReal.smul_def, smul_eq_mul, mul_one]

@[simp] theorem harperTiltedCoin_real_singleton
    (p : ℕ) (t : ℝ) (b : Bool) :
    (harperTiltedCoin p t).real {b} =
      harperTiltedCoinWeight p t b := by
  rw [Measure.real, harperTiltedCoin_apply_singleton]
  simp



theorem integral_harperTiltedCoin (p : ℕ) (t : ℝ) (g : Bool → ℝ) :
    (∫ b, g b ∂harperTiltedCoin p t) =
      harperTiltedCoinWeight p t false * g false +
        harperTiltedCoinWeight p t true * g true := by
  rw [integral_fintype (Integrable.of_finite :
    Integrable g (harperTiltedCoin p t))]
  simp [smul_eq_mul]
  ring

theorem integral_coin_bool (g : Bool → ℝ) :
    (∫ b, g b ∂coin) = (g false + g true) / 2 := by
  have hgfalse : Integrable g
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (f := g) (by simp)).smul_measure (by norm_num)
  have hgtrue : Integrable g
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (f := g) (by simp)).smul_measure (by norm_num)
  rw [coin, integral_add_measure hgfalse hgtrue,
    integral_smul_measure, integral_smul_measure]
  norm_num
  ring



noncomputable def harperTiltBias (p : ℕ) (t : ℝ) : ℝ :=
  2 * Real.cos (t * Real.log (p : ℝ)) /
    (Real.sqrt (p : ℝ) * (1 + (p : ℝ)⁻¹))

theorem harperCoordinateFactor_true_sub_false (p : ℕ) (t : ℝ) :
    harperCoordinateFactor p t true - harperCoordinateFactor p t false =
      4 * Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
  by_cases hp : p = 0
  · subst p
    norm_num [harperCoordinateFactor, harperEulerFactor, ε]
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    rw [harperCoordinateFactor, harperCoordinateFactor,
      harperEulerFactor_eq (fun _ ↦ true) hp0,
      harperEulerFactor_eq (fun _ ↦ false) hp0]
    simp [ε]
    ring

theorem harperTiltedCoinWeight_true_sub_false (p : ℕ) (t : ℝ) :
    harperTiltedCoinWeight p t true - harperTiltedCoinWeight p t false =
      harperTiltBias p t := by
  by_cases hp : p = 0
  · subst p
    norm_num [harperTiltedCoinWeight, harperCoordinateFactor,
      harperEulerFactor, harperTiltBias, ε]
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hsqrt : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hpR).ne'
    have hnormalizer : 1 + (p : ℝ)⁻¹ ≠ 0 := by positivity
    unfold harperTiltedCoinWeight harperTiltBias
    rw [← sub_div, harperCoordinateFactor_true_sub_false]
    field_simp
    ring



abbrev HarperPrimeIndex (y : ℕ) := {p : ℕ // p ∈ (y + 1).primesBelow}


abbrev HarperPrimeCube (y : ℕ) := HarperPrimeIndex y → Bool


noncomputable def harperTiltedCubeLaw (y : ℕ) (t : ℝ) :
    Measure (HarperPrimeCube y) :=
  Measure.pi fun p : HarperPrimeIndex y ↦ harperTiltedCoin p.1 t

instance harperTiltedCubeLaw_isProbabilityMeasure (y : ℕ) (t : ℝ) :
    IsProbabilityMeasure (harperTiltedCubeLaw y t) := by
  unfold harperTiltedCubeLaw
  infer_instance


noncomputable def harperCubeDensity
    (y : ℕ) (t : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∏ p : HarperPrimeIndex y, harperCoordinateFactor p.1 t (eta p)



noncomputable def normalizedHarperCubeDensity
    (y : ℕ) (t : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  harperCubeDensity y t eta / primeEnergyNormalizer y


theorem harperTiltedCoinWeight_eq_normalized_mul_half
    (p : ℕ) (t : ℝ) (b : Bool) :
    harperTiltedCoinWeight p t b =
      (harperCoordinateFactor p t b / (1 + (p : ℝ)⁻¹)) * (1 / 2 : ℝ) := by
  unfold harperTiltedCoinWeight
  have hnormalizer : 1 + (p : ℝ)⁻¹ ≠ 0 := by positivity
  field_simp



theorem prod_harperCoordinateNormalizer (y : ℕ) :
    (∏ p : HarperPrimeIndex y, (1 + (p.1 : ℝ)⁻¹)) =
      primeEnergyNormalizer y := by
  unfold primeEnergyNormalizer
  exact Finset.prod_coe_sort ((y + 1).primesBelow)
    (fun p ↦ 1 + (p : ℝ)⁻¹)



theorem prod_harperTiltedCoinWeight_eq
    (y : ℕ) (t : ℝ) (eta : HarperPrimeCube y) :
    (∏ p : HarperPrimeIndex y, harperTiltedCoinWeight p.1 t (eta p)) =
      normalizedHarperCubeDensity y t eta *
        ∏ _p : HarperPrimeIndex y, (1 / 2 : ℝ) := by
  simp_rw [harperTiltedCoinWeight_eq_normalized_mul_half]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
    prod_harperCoordinateNormalizer]
  rfl

@[simp] theorem harperTiltedCubeLaw_real_singleton
    (y : ℕ) (t : ℝ) (eta : HarperPrimeCube y) :
    (harperTiltedCubeLaw y t).real {eta} =
      ∏ p : HarperPrimeIndex y, harperTiltedCoinWeight p.1 t (eta p) := by
  rw [Measure.real, harperTiltedCubeLaw, Measure.pi_singleton,
    ENNReal.toReal_prod]
  simp

theorem fairHarperCubeLaw_real_singleton
    (y : ℕ) (eta : HarperPrimeCube y) :
    (Measure.pi (fun _ : HarperPrimeIndex y ↦ coin)).real {eta} =
      ∏ _p : HarperPrimeIndex y, (1 / 2 : ℝ) := by
  rw [Measure.real, Measure.pi_singleton]
  have hcoin (p : HarperPrimeIndex y) :
      coin {eta p} = (1 / 2 : ℝ≥0∞) := by
    cases eta p <;> simp [coin]
  simp_rw [hcoin]
  rw [ENNReal.toReal_prod]
  simp


theorem harperTiltedCubeLaw_real_singleton_eq
    (y : ℕ) (t : ℝ) (eta : HarperPrimeCube y) :
    (harperTiltedCubeLaw y t).real {eta} =
      normalizedHarperCubeDensity y t eta *
        (Measure.pi (fun _ : HarperPrimeIndex y ↦ coin)).real {eta} := by
  rw [harperTiltedCubeLaw_real_singleton,
    fairHarperCubeLaw_real_singleton,
    prod_harperTiltedCoinWeight_eq]



theorem integral_harperTiltedCubeLaw_eq
    (y : ℕ) (t : ℝ) (g : HarperPrimeCube y → ℝ) :
    (∫ eta, g eta ∂harperTiltedCubeLaw y t) =
      ∫ eta, normalizedHarperCubeDensity y t eta * g eta
        ∂Measure.pi (fun _ : HarperPrimeIndex y ↦ coin) := by
  rw [integral_fintype (Integrable.of_finite :
      Integrable g (harperTiltedCubeLaw y t)),
    integral_fintype (Integrable.of_finite :
      Integrable (fun eta ↦ normalizedHarperCubeDensity y t eta * g eta)
        (Measure.pi (fun _ : HarperPrimeIndex y ↦ coin)))]
  apply Finset.sum_congr rfl
  intro eta heta
  rw [harperTiltedCubeLaw_real_singleton_eq]
  simp only [smul_eq_mul]
  ring



theorem iIndepFun_harperTiltedCube_coordinates (y : ℕ) (t : ℝ) :
    iIndepFun
      (fun p : HarperPrimeIndex y ↦
        fun eta : HarperPrimeCube y ↦ eta p)
      (harperTiltedCubeLaw y t) := by
  unfold harperTiltedCubeLaw
  exact iIndepFun_pi
    (X := fun _ : HarperPrimeIndex y ↦ id)
    (fun _ ↦ aemeasurable_id)



theorem measurePreserving_harperTiltedCube_eval
    (y : ℕ) (t : ℝ) (p : HarperPrimeIndex y) :
    MeasurePreserving
      (fun eta : HarperPrimeCube y ↦ eta p)
      (harperTiltedCubeLaw y t) (harperTiltedCoin p.1 t) := by
  unfold harperTiltedCubeLaw
  exact measurePreserving_eval
    (fun q : HarperPrimeIndex y ↦ harperTiltedCoin q.1 t) p



theorem integral_prod_harperTiltedCubeLaw
    (y : ℕ) (t : ℝ)
    (g : HarperPrimeIndex y → Bool → ℝ) :
    (∫ eta, ∏ p : HarperPrimeIndex y, g p (eta p)
        ∂harperTiltedCubeLaw y t) =
      ∏ p : HarperPrimeIndex y,
        ∫ b, g p b ∂harperTiltedCoin p.1 t := by
  let X : HarperPrimeIndex y → HarperPrimeCube y → ℝ :=
    fun p eta ↦ g p (eta p)
  have hbase := iIndepFun_harperTiltedCube_coordinates y t
  have hX : iIndepFun X (harperTiltedCubeLaw y t) := by
    have hcomp := hbase.comp g (fun _ ↦ measurable_of_finite _)
    exact hcomp
  have hprod := hX.integral_fun_prod_eq_prod_integral
    (fun p ↦ (measurable_of_finite (X p)).aestronglyMeasurable)
  calc
    (∫ eta, ∏ p : HarperPrimeIndex y, g p (eta p)
        ∂harperTiltedCubeLaw y t) =
        ∏ p : HarperPrimeIndex y,
          ∫ eta, g p (eta p) ∂harperTiltedCubeLaw y t := by
      simpa only [X] using hprod
    _ = ∏ p : HarperPrimeIndex y,
        ∫ b, g p b ∂harperTiltedCoin p.1 t := by
      apply Finset.prod_congr rfl
      intro p hp
      have hmp := measurePreserving_harperTiltedCube_eval y t p
      calc
        (∫ eta, g p (eta p) ∂harperTiltedCubeLaw y t) =
            ∫ b, g p b ∂Measure.map
              (fun eta : HarperPrimeCube y ↦ eta p)
              (harperTiltedCubeLaw y t) := by
          symm
          exact integral_map
            (hmp.measurable.aemeasurable)
            (measurable_of_finite (g p)).aestronglyMeasurable
        _ = ∫ b, g p b ∂harperTiltedCoin p.1 t := by
          rw [hmp.map_eq]



def spliceHarperCube
    (y : ℕ) (old : Omega) (eta : HarperPrimeCube y) : Omega :=
  Function.updateFinset old ((y + 1).primesBelow) eta





end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperParseval.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators FourierTransform ComplexConjugate

namespace Erdos
namespace Problem520









private noncomputable def cauchyFourierSeed (u : ℝ) : ℂ :=
  Complex.exp ((-(|u| / 2) : ℝ) : ℂ)

private theorem continuous_cauchyFourierSeed :
    Continuous cauchyFourierSeed := by
  unfold cauchyFourierSeed
  fun_prop

private theorem integrable_cauchyFourierSeed :
    Integrable cauchyFourierSeed := by
  have hleft : IntegrableOn cauchyFourierSeed (Iic (0 : ℝ)) := by
    have h := integrableOn_exp_mul_complex_Iic
      (a := (1 / 2 : ℝ)) (by norm_num) 0
    refine h.congr_fun (g := cauchyFourierSeed) ?_ measurableSet_Iic
    intro u hu
    unfold cauchyFourierSeed
    rw [abs_of_nonpos hu]
    refine congrArg Complex.exp ?_
    push_cast
    ring_nf
  have hright : IntegrableOn cauchyFourierSeed (Ioi (0 : ℝ)) := by
    have h := integrableOn_exp_mul_complex_Ioi
      (a := (-1 / 2 : ℝ)) (by norm_num) 0
    refine h.congr_fun (g := cauchyFourierSeed) ?_ measurableSet_Ioi
    intro u hu
    unfold cauchyFourierSeed
    rw [abs_of_pos hu]
    refine congrArg Complex.exp ?_
    push_cast
    ring_nf
  rw [← integrableOn_univ]
  simpa only [Iic_union_Ioi] using hleft.union hright

private theorem cauchyComplexAlgebra (b : ℝ) :
    (((1 / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I)⁻¹ -
      (((-1 / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I)⁻¹ =
        ((((1 / 4 : ℝ) + b ^ 2)⁻¹ : ℝ) : ℂ) := by
  apply Complex.ext <;>
    norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      Complex.div_re, Complex.div_im, ← Complex.ofReal_pow] <;>
    field_simp <;>
    ring_nf

private theorem fourier_cauchyFourierSeed (w : ℝ) :
    FourierTransform.fourier cauchyFourierSeed w =
      (1 : ℂ) / (((1 / 4 : ℝ) + (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) := by
  let leftRate : ℂ := (1 / 2 : ℝ) - (2 * Real.pi * w : ℝ) * Complex.I
  let rightRate : ℂ := (-1 / 2 : ℝ) - (2 * Real.pi * w : ℝ) * Complex.I
  let integrand : ℝ → ℂ := fun u ↦
    Complex.exp ((-2 * Real.pi * u * w : ℝ) * Complex.I) •
      cauchyFourierSeed u
  have hInt : Integrable integrand := by
    have hexp : Continuous (fun u : ℝ ↦
        Complex.exp ((-2 * Real.pi * u * w : ℝ) * Complex.I)) := by
      apply Complex.continuous_exp.comp
      fun_prop
    have hmeas : AEStronglyMeasurable integrand := by
      exact (hexp.smul continuous_cauchyFourierSeed).aestronglyMeasurable
    apply (integrable_norm_iff hmeas).mp
    convert integrable_cauchyFourierSeed.norm using 1
    funext u
    unfold integrand
    rw [norm_smul, Complex.norm_exp]
    simp
  have hleft :
      (∫ u in Iic (0 : ℝ), integrand u) =
        ∫ u in Iic (0 : ℝ), Complex.exp (leftRate * u) := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro u hu
    unfold integrand cauchyFourierSeed leftRate
    rw [abs_of_nonpos hu]
    simp only [smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hright :
      (∫ u in Ioi (0 : ℝ), integrand u) =
        ∫ u in Ioi (0 : ℝ), Complex.exp (rightRate * u) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    unfold integrand cauchyFourierSeed rightRate
    rw [abs_of_pos hu]
    simp only [smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hleftRate : 0 < leftRate.re := by
    norm_num [leftRate]
  have hrightRate : rightRate.re < 0 := by
    norm_num [rightRate]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ u : ℝ, integrand u) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi
      hInt.integrableOn hInt.integrableOn,
    hleft, hright, integral_exp_mul_complex_Iic hleftRate,
    integral_exp_mul_complex_Ioi hrightRate]
  unfold leftRate rightRate
  push_cast
  simpa [Complex.exp_zero, div_eq_mul_inv, sub_eq_add_neg, mul_assoc, mul_comm,
    mul_left_comm, pow_two] using
    cauchyComplexAlgebra (2 * Real.pi * w)

private theorem integrable_fourier_cauchyFourierSeed :
    Integrable (FourierTransform.fourier cauchyFourierSeed) := by
  have hbase : Integrable (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) :=
    integrable_inv_one_add_sq
  have hscale : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hscaled := hbase.comp_mul_left' hscale
  have hreal : Integrable (fun w : ℝ ↦
      4 * (1 + (4 * Real.pi * w) ^ 2)⁻¹) :=
    hscaled.const_mul 4
  have hcomplex : Integrable (fun w : ℝ ↦
      ((4 * (1 + (4 * Real.pi * w) ^ 2)⁻¹ : ℝ) : ℂ)) :=
    hreal.ofReal
  apply hcomplex.congr
  exact ae_of_all volume fun w ↦ by
    rw [fourier_cauchyFourierSeed]
    norm_cast
    field_simp
    ring_nf



theorem integral_complexExp_mul_div_cauchyKernel (u : ℝ) :
    (∫ t : ℝ, Complex.exp ((t * u : ℝ) * Complex.I) /
        (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)) =
      (2 * Real.pi : ℝ) * Complex.exp ((-(|u| / 2) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp ((t * u : ℝ) * Complex.I) /
      (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)
  have hinv := congrFun
    (continuous_cauchyFourierSeed.fourierInv_fourier_eq
      integrable_cauchyFourierSeed integrable_fourier_cauchyFourierSeed) u
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [fourier_cauchyFourierSeed] at hinv
  have hscaled :
      (∫ w : ℝ, g ((2 * Real.pi) * w)) =
        |((2 * Real.pi : ℝ)⁻¹)| • ∫ t : ℝ, g t :=
    Measure.integral_comp_mul_left g (2 * Real.pi)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmatch :
      (∫ w : ℝ,
          Complex.exp ((↑(2 * Real.pi * inner ℝ w u) : ℂ) * Complex.I) •
            ((1 : ℂ) /
              (((1 / 4 : ℝ) + (2 * Real.pi * w) ^ 2 : ℝ) : ℂ))) =
        ∫ w : ℝ, g ((2 * Real.pi) * w) := by
    apply integral_congr_ae
    exact ae_of_all volume fun w ↦ by
      change
        Complex.exp ((↑(2 * Real.pi * inner ℝ w u) : ℂ) * Complex.I) •
            ((1 : ℂ) /
              (((1 / 4 : ℝ) + (2 * Real.pi * w) ^ 2 : ℝ) : ℂ)) =
          g ((2 * Real.pi) * w)
      unfold g
      rw [show inner ℝ w u = w * u by
        change u * w = w * u
        ring]
      simp only [smul_eq_mul, one_div, one_mul]
      congr 2
      · congr 2
        push_cast
        ring_nf
  rw [hmatch, hscaled] at hinv
  unfold cauchyFourierSeed at hinv
  rw [abs_inv, abs_of_pos hpi] at hinv
  have hmul := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℝ) • z) hinv
  have hne : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hcoef :
      ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ hne
  simp only [Complex.real_smul, ← mul_assoc] at hmul
  rw [hcoef, one_mul] at hmul
  simpa only [g, Complex.real_smul] using hmul

private theorem integrable_complexExp_mul_div_cauchyKernel (u : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.exp ((t * u : ℝ) * Complex.I) /
        (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)) := by
  have hbase : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq
  have hscaled := hbase.comp_mul_left' (show (2 : ℝ) ≠ 0 by norm_num)
  have hreal : Integrable (fun t : ℝ ↦
      4 * (1 + (2 * t) ^ 2)⁻¹) := hscaled.const_mul 4
  have hcomplex : Integrable (fun t : ℝ ↦
      ((4 * (1 + (2 * t) ^ 2)⁻¹ : ℝ) : ℂ)) := hreal.ofReal
  have hden : Integrable (fun t : ℝ ↦
      (1 : ℂ) / (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)) := by
    apply hcomplex.congr
    exact ae_of_all volume fun t ↦ by
      norm_cast
      field_simp
      ring_nf
  let e : ℝ → ℂ := fun t ↦ Complex.exp ((t * u : ℝ) * Complex.I)
  have he : Continuous e := by
    unfold e
    fun_prop
  have hprod := hden.bdd_mul
    (f := e) (c := 1) he.aestronglyMeasurable
    (ae_of_all volume fun t ↦ by
      unfold e
      rw [Complex.norm_exp]
      norm_num)
  simpa [e, div_eq_mul_inv] using hprod



theorem integral_cos_mul_div_cauchyKernel (u : ℝ) :
    (∫ t : ℝ, Real.cos (t * u) / ((1 / 4 : ℝ) + t ^ 2)) =
      2 * Real.pi * Real.exp (-|u| / 2) := by
  have hInt := integrable_complexExp_mul_div_cauchyKernel u
  calc
    (∫ t : ℝ, Real.cos (t * u) / ((1 / 4 : ℝ) + t ^ 2)) =
        Complex.re (∫ t : ℝ, Complex.exp ((t * u : ℝ) * Complex.I) /
          (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)) := by
      have hre := integral_re hInt
      change
        (∫ t : ℝ, Complex.re (Complex.exp ((t * u : ℝ) * Complex.I) /
          (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ))) =
            Complex.re (∫ t : ℝ, Complex.exp ((t * u : ℝ) * Complex.I) /
              (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)) at hre
      rw [← hre]
      apply integral_congr_ae
      exact ae_of_all volume fun t ↦ by
        change Real.cos (t * u) / ((1 / 4 : ℝ) + t ^ 2) =
          (Complex.exp ((t * u : ℝ) * Complex.I) /
            (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)).re
        rw [Complex.div_re, Complex.normSq_ofReal, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        have hden : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
        field_simp [hden]
        ring
    _ = Complex.re ((2 * Real.pi : ℝ) *
          Complex.exp ((-(|u| / 2) : ℝ) : ℂ)) :=
      congrArg Complex.re (integral_complexExp_mul_div_cauchyKernel u)
    _ = 2 * Real.pi * Real.exp (-|u| / 2) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_re, zero_mul, sub_zero]
      congr 1
      ring_nf

private theorem integrable_cos_mul_div_cauchyKernel (u : ℝ) :
    Integrable (fun t : ℝ ↦
      Real.cos (t * u) / ((1 / 4 : ℝ) + t ^ 2)) := by
  have h := (integrable_complexExp_mul_div_cauchyKernel u).re
  apply h.congr
  exact ae_of_all volume fun t ↦ by
    change (Complex.exp ((t * u : ℝ) * Complex.I) /
        (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)).re =
      Real.cos (t * u) / ((1 / 4 : ℝ) + t ^ 2)
    rw [Complex.div_re, Complex.normSq_ofReal, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    have hden : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring




theorem exp_neg_abs_log_sub_div_sqrt_mul
    {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    Real.exp (-|Real.log d - Real.log e| / 2) /
        (Real.sqrt d * Real.sqrt e) =
      1 / max d e := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hse : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  by_cases hde : d ≤ e
  · have hlog : Real.log d ≤ Real.log e :=
      Real.strictMonoOn_log.monotoneOn hd he hde
    rw [max_eq_right hde, abs_of_nonpos (sub_nonpos.mpr hlog)]
    have hexp :
        Real.exp (-(Real.log e - Real.log d) / 2) =
          Real.sqrt d / Real.sqrt e := by
      rw [show -(Real.log e - Real.log d) / 2 =
          Real.log (Real.sqrt d) - Real.log (Real.sqrt e) by
        rw [Real.log_sqrt hd.le, Real.log_sqrt he.le]
        ring]
      rw [Real.exp_sub, Real.exp_log hsd, Real.exp_log hse]
    rw [show - -(Real.log d - Real.log e) / 2 =
        -(Real.log e - Real.log d) / 2 by ring, hexp]
    field_simp [hsd.ne', hse.ne']
    rw [Real.sq_sqrt he.le]
  · have hed : e ≤ d := le_of_not_ge hde
    have hlog : Real.log e ≤ Real.log d :=
      Real.strictMonoOn_log.monotoneOn he hd hed
    rw [max_eq_left hed, abs_of_nonneg (sub_nonneg.mpr hlog)]
    have hexp :
        Real.exp (-(Real.log d - Real.log e) / 2) =
          Real.sqrt e / Real.sqrt d := by
      rw [show -(Real.log d - Real.log e) / 2 =
          Real.log (Real.sqrt e) - Real.log (Real.sqrt d) by
        rw [Real.log_sqrt he.le, Real.log_sqrt hd.le]
        ring]
      rw [Real.exp_sub, Real.exp_log hse, Real.exp_log hsd]
    rw [hexp]
    field_simp [hsd.ne', hse.ne']
    rw [Real.sq_sqrt hd.le]






theorem integral_finiteDirichletCosineDensity
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a d : ι → ℝ) (hd : ∀ i ∈ s, 0 < d i) :
    (∫ t : ℝ,
        (∑ i ∈ s, ∑ j ∈ s,
          (a i * a j / (Real.sqrt (d i) * Real.sqrt (d j))) *
            Real.cos (t * (Real.log (d i) - Real.log (d j)))) /
          ((1 / 4 : ℝ) + t ^ 2)) =
      2 * Real.pi *
        ∑ i ∈ s, ∑ j ∈ s, a i * a j / max (d i) (d j) := by
  let term : ι → ι → ℝ → ℝ := fun i j t ↦
    (a i * a j / (Real.sqrt (d i) * Real.sqrt (d j))) *
      (Real.cos (t * (Real.log (d i) - Real.log (d j))) /
        ((1 / 4 : ℝ) + t ^ 2))
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (term i j) := by
    exact (integrable_cos_mul_div_cauchyKernel
      (Real.log (d i) - Real.log (d j))).const_mul _
  calc
    (∫ t : ℝ,
        (∑ i ∈ s, ∑ j ∈ s,
          (a i * a j / (Real.sqrt (d i) * Real.sqrt (d j))) *
            Real.cos (t * (Real.log (d i) - Real.log (d j)))) /
          ((1 / 4 : ℝ) + t ^ 2)) =
        ∫ t : ℝ, ∑ i ∈ s, ∑ j ∈ s, term i j t := by
      congr 1
      funext t
      unfold term
      simp_rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i ∈ s, ∑ j ∈ s, ∫ t : ℝ, term i j t := by
      rw [integral_finsetSum s]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum s (hterm i hi)]
      · intro i hi
        exact integrable_finsetSum s (hterm i hi)
    _ = ∑ i ∈ s, ∑ j ∈ s,
        (a i * a j / (Real.sqrt (d i) * Real.sqrt (d j))) *
          (2 * Real.pi *
            Real.exp (-|Real.log (d i) - Real.log (d j)| / 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      unfold term
      rw [integral_const_mul, integral_cos_mul_div_cauchyKernel]
    _ = 2 * Real.pi *
        ∑ i ∈ s, ∑ j ∈ s, a i * a j / max (d i) (d j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hk := exp_neg_abs_log_sub_div_sqrt_mul (hd i hi) (hd j hj)
      calc
        a i * a j / (Real.sqrt (d i) * Real.sqrt (d j)) *
            (2 * Real.pi *
              Real.exp (-|Real.log (d i) - Real.log (d j)| / 2)) =
            2 * Real.pi * (a i * a j) *
              (Real.exp (-|Real.log (d i) - Real.log (d j)| / 2) /
                (Real.sqrt (d i) * Real.sqrt (d j))) := by ring
        _ = 2 * Real.pi * (a i * a j) *
              (1 / max (d i) (d j)) := by rw [hk]
        _ = 2 * Real.pi * (a i * a j / max (d i) (d j)) := by ring



private theorem integrableOn_tailIndicator_div_sq
    {m : ℝ} (hm : 0 < m) (c : ℝ) :
    IntegrableOn (fun z : ℝ ↦ if m ≤ z then c / z ^ 2 else 0)
      (Ioi (0 : ℝ)) := by
  have hpow : IntegrableOn (fun z : ℝ ↦ c * z ^ (-2 : ℝ)) (Ioi m) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hm).const_mul c
  have hpowIci : IntegrableOn (fun z : ℝ ↦ c * z ^ (-2 : ℝ)) (Ici m) :=
    hpow.congr_set_ae Ioi_ae_eq_Ici.symm
  have hdivIci : IntegrableOn (fun z : ℝ ↦ c / z ^ 2) (Ici m) := by
    apply hpowIci.congr_fun
    · intro z hz
      have hzpos : 0 < z := hm.trans_le hz
      change c * z ^ (-2 : ℝ) = c / z ^ (2 : ℕ)
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hzpos.le, Real.rpow_two]
      ring
    · exact measurableSet_Ici
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hi := hdivIci.integrable_indicator measurableSet_Ici
  apply hi.congr
  exact ae_of_all volume fun z ↦ by
    by_cases hz : m ≤ z
    · have hzpos : 0 < z := hm.trans_le hz
      simp [Set.indicator, hz, hzpos]
    · simp [Set.indicator, hz]



private theorem integral_tailIndicator_div_sq
    {m : ℝ} (hm : 0 < m) (c : ℝ) :
    (∫ z in Ioi (0 : ℝ), if m ≤ z then c / z ^ 2 else 0) = c / m := by
  calc
    (∫ z in Ioi (0 : ℝ), if m ≤ z then c / z ^ 2 else 0) =
        ∫ z in Ici m, c / z ^ 2 := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      exact ae_of_all volume fun z ↦ by
        by_cases hz : m ≤ z
        · have hzpos : 0 < z := hm.trans_le hz
          simp [Set.indicator, hz, hzpos]
        · simp [Set.indicator, hz]
    _ = ∫ z in Ioi m, c / z ^ 2 := integral_Ici_eq_integral_Ioi
    _ = ∫ z in Ioi m, c * z ^ (-2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      have hzpos : 0 < z := hm.trans hz
      change c / z ^ (2 : ℕ) = c * z ^ (-2 : ℝ)
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hzpos.le, Real.rpow_two]
      ring
    _ = c * ∫ z in Ioi m, z ^ (-2 : ℝ) := by
      rw [integral_const_mul]
    _ = c / m := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hm]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      simp [div_eq_mul_inv]





theorem ΨReal_eq_sum_powerset_indicator
    (omega : Omega) (y : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ΨReal omega z y =
      ∑ S ∈ (y + 1).primesBelow.powerset,
        if (freshProduct S : ℝ) ≤ z then freshCharacter omega S else 0 := by
  rw [ΨReal, Ψ_eq_sum_squarefreeSmoothSets]
  unfold squarefreeSmoothSets
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [Nat.le_floor_iff hz]



theorem abs_ΨReal_sq_eq_sum_powerset_maxIndicator
    (omega : Omega) (y : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |ΨReal omega z y| ^ 2 =
      ∑ S ∈ (y + 1).primesBelow.powerset,
        ∑ T ∈ (y + 1).primesBelow.powerset,
          if max (freshProduct S : ℝ) (freshProduct T : ℝ) ≤ z then
            freshCharacter omega S * freshCharacter omega T else 0 := by
  rw [ΨReal_eq_sum_powerset_indicator omega y hz, sq_abs, pow_two,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hSz : (freshProduct S : ℝ) ≤ z <;>
    by_cases hTz : (freshProduct T : ℝ) ≤ z <;>
      simp [hSz, hTz, max_le_iff]



theorem smoothEnergy_eq_sum_powerset_max
    (omega : Omega) (y : ℕ) :
    smoothEnergy omega y =
      ∑ S ∈ (y + 1).primesBelow.powerset,
        ∑ T ∈ (y + 1).primesBelow.powerset,
          freshCharacter omega S * freshCharacter omega T /
            max (freshProduct S : ℝ) (freshProduct T : ℝ) := by
  classical
  let P : Finset (Finset ℕ) := (y + 1).primesBelow.powerset
  have hprodPos (S : Finset ℕ) (hS : S ∈ P) :
      0 < (freshProduct S : ℝ) := by
    have hsub : S ⊆ (y + 1).primesBelow := by
      simpa only [P, Finset.mem_powerset] using hS
    have hnat : 0 < freshProduct S :=
      freshProduct_pos_of_primes fun p hp ↦
        Nat.prime_of_mem_primesBelow (hsub hp)
    exact_mod_cast hnat
  have hmaxPos (S : Finset ℕ) (hS : S ∈ P)
      (T : Finset ℕ) (hT : T ∈ P) :
      0 < max (freshProduct S : ℝ) (freshProduct T : ℝ) :=
    lt_max_of_lt_left (hprodPos S hS)
  unfold smoothEnergy
  change
    (∫ z in Ioi (0 : ℝ), |ΨReal omega z y| ^ 2 / z ^ 2) = _
  calc
    (∫ z in Ioi (0 : ℝ), |ΨReal omega z y| ^ 2 / z ^ 2) =
        ∫ z in Ioi (0 : ℝ),
          ∑ S ∈ P, ∑ T ∈ P,
            if max (freshProduct S : ℝ) (freshProduct T : ℝ) ≤ z then
              freshCharacter omega S * freshCharacter omega T / z ^ 2
            else 0 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      change |ΨReal omega z y| ^ 2 / z ^ 2 =
        ∑ S ∈ P, ∑ T ∈ P,
          if max (freshProduct S : ℝ) (freshProduct T : ℝ) ≤ z then
            freshCharacter omega S * freshCharacter omega T / z ^ 2
          else 0
      rw [abs_ΨReal_sq_eq_sum_powerset_maxIndicator omega y hz.le]
      change
        (∑ S ∈ P, ∑ T ∈ P,
          if max (freshProduct S : ℝ) (freshProduct T : ℝ) ≤ z then
            freshCharacter omega S * freshCharacter omega T else 0) / z ^ 2 = _
      simp_rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro T hT
      by_cases hmax : max (freshProduct S : ℝ) (freshProduct T : ℝ) ≤ z <;>
        simp [hmax]
    _ = ∑ S ∈ P, ∑ T ∈ P,
        ∫ z in Ioi (0 : ℝ),
          if max (freshProduct S : ℝ) (freshProduct T : ℝ) ≤ z then
            freshCharacter omega S * freshCharacter omega T / z ^ 2
          else 0 := by
      rw [integral_finsetSum P]
      · apply Finset.sum_congr rfl
        intro S hS
        rw [integral_finsetSum P]
        intro T hT
        exact integrableOn_tailIndicator_div_sq (hmaxPos S hS T hT) _
      · intro S hS
        exact integrable_finsetSum P fun T hT ↦
          integrableOn_tailIndicator_div_sq (hmaxPos S hS T hT) _
    _ = ∑ S ∈ P, ∑ T ∈ P,
        freshCharacter omega S * freshCharacter omega T /
          max (freshProduct S : ℝ) (freshProduct T : ℝ) := by
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro T hT
      exact integral_tailIndicator_div_sq (hmaxPos S hS T hT) _


private theorem log_freshProduct
    {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) :
    Real.log (freshProduct S : ℝ) =
      ∑ p ∈ S, Real.log (p : ℝ) := by
  unfold freshProduct
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (hprime p hp).ne_zero


private theorem sqrt_freshProduct
    {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) :
    Real.sqrt (freshProduct S : ℝ) =
      ∏ p ∈ S, Real.sqrt (p : ℝ) := by
  unfold freshProduct
  rw [Nat.cast_prod, Real.sqrt_prod]
  intro p hp
  positivity

private theorem prod_epsilon_div_sqrt
    (omega : Omega) {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, ε omega p / Real.sqrt (p : ℝ)) =
      freshCharacter omega S / Real.sqrt (freshProduct S : ℝ) := by
  unfold freshCharacter
  rw [Finset.prod_div_distrib, sqrt_freshProduct hprime]



private theorem prod_harperPrimeMonomial
    (omega : Omega) (t : ℝ) {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S,
        (((ε omega p / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          Complex.exp ((t * Real.log (p : ℝ) : ℝ) * Complex.I))) =
      ((freshCharacter omega S /
          Real.sqrt (freshProduct S : ℝ) : ℝ) : ℂ) *
        Complex.exp ((t * Real.log (freshProduct S : ℝ) : ℝ) *
          Complex.I) := by
  rw [Finset.prod_mul_distrib]
  have hcoeff := prod_epsilon_div_sqrt omega hprime
  have hcoeffC :
      (∏ p ∈ S, ((ε omega p / Real.sqrt (p : ℝ) : ℝ) : ℂ)) =
        ((freshCharacter omega S /
          Real.sqrt (freshProduct S : ℝ) : ℝ) : ℂ) := by
    norm_cast
  rw [hcoeffC, ← Complex.exp_sum]
  congr 2
  have hlog :
      (∑ p ∈ S, t * Real.log (p : ℝ)) =
        t * Real.log (freshProduct S : ℝ) := by
    rw [← Finset.mul_sum, ← log_freshProduct hprime]
  calc
    ∑ p ∈ S,
        (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((∑ p ∈ S, t * Real.log (p : ℝ) : ℝ) : ℂ) *
          Complex.I) := by
      push_cast
      rw [Finset.sum_mul]
    _ = (((t * Real.log (freshProduct S : ℝ) : ℝ) : ℂ) *
          Complex.I) := by rw [hlog]



noncomputable def harperDirichletPolynomial
    (y : ℕ) (omega : Omega) (t : ℝ) : ℂ :=
  ∑ S ∈ (y + 1).primesBelow.powerset,
    ((freshCharacter omega S /
        Real.sqrt (freshProduct S : ℝ) : ℝ) : ℂ) *
      Complex.exp ((t * Real.log (freshProduct S : ℝ) : ℝ) *
        Complex.I)

private noncomputable def harperComplexEulerFactor
    (omega : Omega) (p : ℕ) (t : ℝ) : ℂ :=
  1 + (((ε omega p / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
    Complex.exp ((t * Real.log (p : ℝ) : ℝ) * Complex.I))



theorem prod_harperComplexEulerFactor_eq_dirichletPolynomial
    (y : ℕ) (omega : Omega) (t : ℝ) :
    (∏ p ∈ (y + 1).primesBelow,
        harperComplexEulerFactor omega p t) =
      harperDirichletPolynomial y omega t := by
  classical
  unfold harperComplexEulerFactor harperDirichletPolynomial
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S hS
  apply prod_harperPrimeMonomial
  intro p hp
  exact Nat.prime_of_mem_primesBelow ((Finset.mem_powerset.mp hS) hp)

private theorem normSq_harperComplexEulerFactor
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    Complex.normSq (harperComplexEulerFactor omega p t) =
      harperEulerFactor omega p t := by
  unfold harperComplexEulerFactor harperEulerFactor
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero, zero_add, mul_zero, add_zero]
  ring



theorem harperEulerDensity_eq_normSq_dirichletPolynomial
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperEulerDensity y omega t =
      Complex.normSq (harperDirichletPolynomial y omega t) := by
  rw [← prod_harperComplexEulerFactor_eq_dirichletPolynomial]
  unfold harperEulerDensity
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  symm
  exact normSq_harperComplexEulerFactor omega
    (Nat.Prime.pos (Nat.prime_of_mem_primesBelow hp)) t

private theorem normSq_sum_real_mul_exp
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Complex.normSq
        (∑ i ∈ s, ((a i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)) =
      ∑ i ∈ s, ∑ j ∈ s,
        a i * a j * Real.cos (b i - b j) := by
  classical
  have hre :
      (∑ i ∈ s, ((a i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)).re =
        ∑ i ∈ s, a i * Real.cos (b i) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have him :
      (∑ i ∈ s, ((a i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)).im =
        ∑ i ∈ s, a i * Real.sin (b i) := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  rw [Complex.normSq_apply, hre, him]
  calc
    (∑ i ∈ s, a i * Real.cos (b i)) *
          (∑ j ∈ s, a j * Real.cos (b j)) +
        (∑ i ∈ s, a i * Real.sin (b i)) *
          (∑ j ∈ s, a j * Real.sin (b j)) =
        (∑ i ∈ s, ∑ j ∈ s,
          (a i * Real.cos (b i)) * (a j * Real.cos (b j))) +
        (∑ i ∈ s, ∑ j ∈ s,
          (a i * Real.sin (b i)) * (a j * Real.sin (b j))) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          ((a i * Real.cos (b i)) * (a j * Real.cos (b j)) +
            (a i * Real.sin (b i)) * (a j * Real.sin (b j))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          a i * a j * Real.cos (b i - b j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Real.cos_sub]
      ring


set_option maxHeartbeats 800000 in
theorem harperEulerDensity_eq_sum_powerset_cosine
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperEulerDensity y omega t =
      ∑ S ∈ (y + 1).primesBelow.powerset,
        ∑ T ∈ (y + 1).primesBelow.powerset,
          (freshCharacter omega S * freshCharacter omega T /
              (Real.sqrt (freshProduct S : ℝ) *
                Real.sqrt (freshProduct T : ℝ))) *
            Real.cos
              (t * (Real.log (freshProduct S : ℝ) -
                Real.log (freshProduct T : ℝ))) := by
  rw [harperEulerDensity_eq_normSq_dirichletPolynomial]
  unfold harperDirichletPolynomial
  rw [normSq_sum_real_mul_exp]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  congr 1
  · ring
  · congr 1
    ring




theorem integral_harperEulerDensity_div_cauchyKernel
    (y : ℕ) (omega : Omega) :
    (∫ t : ℝ, harperEulerDensity y omega t /
        ((1 / 4 : ℝ) + t ^ 2)) =
      2 * Real.pi * smoothEnergy omega y := by
  classical
  let P : Finset (Finset ℕ) := (y + 1).primesBelow.powerset
  have hprodPos (S : Finset ℕ) (hS : S ∈ P) :
      0 < (freshProduct S : ℝ) := by
    have hsub : S ⊆ (y + 1).primesBelow := by
      simpa only [P, Finset.mem_powerset] using hS
    have hnat : 0 < freshProduct S :=
      freshProduct_pos_of_primes fun p hp ↦
        Nat.prime_of_mem_primesBelow (hsub hp)
    exact_mod_cast hnat
  have h := integral_finiteDirichletCosineDensity P
    (fun S ↦ freshCharacter omega S)
    (fun S ↦ (freshProduct S : ℝ)) hprodPos
  simpa only [P, harperEulerDensity_eq_sum_powerset_cosine,
    smoothEnergy_eq_sum_powerset_max] using h



theorem continuous_harperEulerDensity_vertical
    (y : ℕ) (omega : Omega) :
    Continuous (fun t : ℝ ↦ harperEulerDensity y omega t) := by
  unfold harperEulerDensity harperEulerFactor
  fun_prop


theorem integrable_harperEulerDensity_div_cauchyKernel
    (y : ℕ) (omega : Omega) :
    Integrable (fun t : ℝ ↦
      harperEulerDensity y omega t / ((1 / 4 : ℝ) + t ^ 2)) := by
  classical
  let P : Finset (Finset ℕ) := (y + 1).primesBelow.powerset
  let term : Finset ℕ → Finset ℕ → ℝ → ℝ := fun S T t ↦
    (freshCharacter omega S * freshCharacter omega T /
        (Real.sqrt (freshProduct S : ℝ) *
          Real.sqrt (freshProduct T : ℝ))) *
      (Real.cos (t * (Real.log (freshProduct S : ℝ) -
        Real.log (freshProduct T : ℝ))) /
          ((1 / 4 : ℝ) + t ^ 2))
  have hterm (S T : Finset ℕ) : Integrable (term S T) := by
    exact (integrable_cos_mul_div_cauchyKernel
      (Real.log (freshProduct S : ℝ) -
        Real.log (freshProduct T : ℝ))).const_mul _
  have hsum : Integrable (fun t : ℝ ↦
      ∑ S ∈ P, ∑ T ∈ P, term S T t) :=
    integrable_finsetSum P fun S hS ↦
      integrable_finsetSum P fun T hT ↦ hterm S T
  apply hsum.congr
  exact ae_of_all volume fun t ↦ by
    change (∑ S ∈ P, ∑ T ∈ P, term S T t) =
      harperEulerDensity y omega t / ((1 / 4 : ℝ) + t ^ 2)
    rw [harperEulerDensity_eq_sum_powerset_cosine]
    change
      (∑ S ∈ P, ∑ T ∈ P, term S T t) =
        (∑ S ∈ P, ∑ T ∈ P,
          (freshCharacter omega S * freshCharacter omega T /
              (Real.sqrt (freshProduct S : ℝ) *
                Real.sqrt (freshProduct T : ℝ))) *
            Real.cos (t * (Real.log (freshProduct S : ℝ) -
              Real.log (freshProduct T : ℝ)))) /
          ((1 / 4 : ℝ) + t ^ 2)
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    unfold term
    ring

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ExactCaichEnergyComparison.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520

















theorem caichNormalizedEnergy_initial_eq
    (ell K y₀ : ℕ) (hy₀ : 1 < y₀) (omega : Omega) :
    caichNormalizedEnergy ell K y₀ y₀ omega =
      (2 * Real.pi) * smoothEnergy omega y₀ /
        Real.log (y₀ : ℝ) := by
  have hlog : Real.log (y₀ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hy₀)).ne'
  unfold caichNormalizedEnergy
  rw [div_self hlog, Real.log_one, neg_zero, zero_div, Real.exp_zero]
  ring







end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/AlignedGlobalTestAssembly.lean.
section

open Filter MeasureTheory
open scoped Topology

namespace Erdos
namespace Problem520






















noncomputable def alignedOuterLevel (K x : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ ell, x ≤ alignedOuterEndpoint K ell then Nat.find h else 0











end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/AlignedClampedSchedule.lean.
section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Erdos
namespace Problem520

















def clampedAlignedScale (S ell : ℕ) : ℕ := max S ell



def clampedAlignedThinBlockCount (K S ell : ℕ) : ℕ :=
  if ell = 0 then 0 else alignedThinBlockCount K (clampedAlignedScale S ell)












end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichConcreteSmoothingReduction.lean.
section

open Finset MeasureTheory

namespace Erdos
namespace Problem520



















noncomputable def caichUnaccountedSmoothedMain
    (X : ℝ) (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (ell : ℕ) (omega : Omega) (x a b : ℕ) : ℝ :=
  max 0
    (caichInitialSmoothedMain X omega x a b / (x : ℝ) -
      (ell : ℝ) * Real.log (ell : ℝ) *
        caichBlockEnergyMax J U ell omega)



noncomputable def caichConcreteSmoothingRemainder
    (X : ℝ) (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (ell : ℕ) (omega : Omega) (x a b : ℕ) : ℝ :=
  caichUnaccountedSmoothedMain X J U ell omega x a b +
    caichInitialSmoothingError X omega x a b / (x : ℝ)







end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperFreshCoefficientScreen.lean.
section

open scoped BigOperators

namespace Erdos
namespace Problem1144

















theorem f_freshSignFlip_eq_of_disjoint_sfKernel
    (s : Finset ℕ) (omega : Omega) (n : ℕ)
    (hdisj : Disjoint s (sfKernel n)) :
    f (freshSignFlip s omega) n = f omega n := by
  classical
  unfold f
  apply Finset.prod_congr rfl
  intro q hq
  apply eps_freshSignFlip_of_notMem
  intro hqs
  exact Finset.disjoint_left.mp hdisj hqs hq


theorem sfKernel_subset_primeFactors (n : ℕ) :
    sfKernel n ⊆ n.primeFactors := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1



theorem disjoint_sfKernel_of_isXSmooth_of_above
    {Y n : ℕ} (hn : IsXSmooth Y n) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Y < q) :
    Disjoint s (sfKernel n) := by
  rw [Finset.disjoint_left]
  intro q hqs hqker
  have hqY : q ≤ Y := hn q (sfKernel_subset_primeFactors n hqker)
  exact (not_lt_of_ge hqY) (hs q hqs)



theorem smoothSum_freshSignFlip_eq_of_above
    (s : Finset ℕ) (omega : Omega) (Y N : ℕ)
    (hs : ∀ q ∈ s, Y < q) :
    smoothSum (freshSignFlip s omega) Y N = smoothSum omega Y N := by
  classical
  unfold smoothSum
  apply Finset.sum_congr rfl
  intro n hn
  have hsmooth : IsXSmooth Y n := (Finset.mem_filter.mp hn).2
  exact f_freshSignFlip_eq_of_disjoint_sfKernel s omega n
    (disjoint_sfKernel_of_isXSmooth_of_above hsmooth s hs)



theorem largePrimeCoeff_freshSignFlip_eq_of_above
    (s : Finset ℕ) (omega : Omega) {X Y N p : ℕ}
    (hN : N < X * Y) (hp : p ∈ largePrimeInterval X N)
    (hs : ∀ q ∈ s, Y < q) :
    largePrimeCoeff (freshSignFlip s omega) X N p =
      largePrimeCoeff omega X N p := by
  rw [largePrimeCoeff_eq_smallerSmoothSum
      (freshSignFlip s omega) hN hp,
    largePrimeCoeff_eq_smallerSmoothSum omega hN hp,
    smoothSum_freshSignFlip_eq_of_above s omega Y (N / p) hs]



theorem largePrimeVariance_freshSignFlip_eq_of_above
    (s : Finset ℕ) (omega : Omega) {X Y N : ℕ}
    (hN : N < X * Y) (hs : ∀ q ∈ s, Y < q) :
    largePrimeVariance (freshSignFlip s omega) X N =
      largePrimeVariance omega X N := by
  classical
  unfold largePrimeVariance
  apply Finset.sum_congr rfl
  intro p hp
  rw [largePrimeCoeff_freshSignFlip_eq_of_above s omega hN hp hs]



theorem largePrimeCovariance_freshSignFlip_eq_of_above
    (s : Finset ℕ) (omega : Omega) {X Y M N : ℕ}
    (hM : M < X * Y) (hN : N < X * Y)
    (hs : ∀ q ∈ s, Y < q) :
    largePrimeCovariance (freshSignFlip s omega) X M N =
      largePrimeCovariance omega X M N := by
  classical
  unfold largePrimeCovariance
  apply Finset.sum_congr rfl
  intro p hp
  have hpM : p ∈ largePrimeInterval X M := (Finset.mem_inter.mp hp).1
  have hpN : p ∈ largePrimeInterval X N := (Finset.mem_inter.mp hp).2
  rw [largePrimeCoeff_freshSignFlip_eq_of_above s omega hM hpM hs,
    largePrimeCoeff_freshSignFlip_eq_of_above s omega hN hpN hs]




theorem largePrimeProcess_freshSignFlip_eq_of_screen
    (s : Finset ℕ) (omega : Omega) {X Y N : ℕ}
    (hN : N < X * Y)
    (hsLo : ∀ q ∈ s, Y < q) (hsHi : ∀ q ∈ s, q ≤ X) :
    largePrimeProcess (freshSignFlip s omega) X N =
      largePrimeProcess omega X N := by
  classical
  rw [largePrimeProcess_eq_sum_coeff, largePrimeProcess_eq_sum_coeff]
  apply Finset.sum_congr rfl
  intro p hp
  have hXp : X < p :=
    (mem_largePrimeInterval (X := X) (N := N) (p := p)).mp hp |>.2.1
  have hpNot : p ∉ s := by
    intro hps
    exact (not_lt_of_ge (hsHi p hps)) hXp
  rw [eps_freshSignFlip_of_notMem s omega hpNot,
    largePrimeCoeff_freshSignFlip_eq_of_above s omega hN hp hsLo]






theorem largePrimeCoeff_freshSignFlip_eq_powerTwo_oneThirdScreen
    (s : Finset ℕ) (omega : Omega) {m N p : ℕ}
    (hN : N < 2 ^ (28 * m))
    (hp : p ∈ largePrimeInterval (2 ^ (21 * m)) N)
    (hsLo : ∀ q ∈ s, 2 ^ (7 * m) < q) :
    largePrimeCoeff (freshSignFlip s omega) (2 ^ (21 * m)) N p =
      largePrimeCoeff omega (2 ^ (21 * m)) N p := by
  have hN' : N < 2 ^ (21 * m) * 2 ^ (7 * m) := by
    have hexp : 21 * m + 7 * m = 28 * m := by omega
    simpa only [← pow_add, hexp] using hN
  exact largePrimeCoeff_freshSignFlip_eq_of_above s omega hN' hp hsLo



theorem largePrimeVariance_freshSignFlip_eq_powerTwo_oneThirdScreen
    (s : Finset ℕ) (omega : Omega) {m N : ℕ}
    (hN : N < 2 ^ (28 * m))
    (hsLo : ∀ q ∈ s, 2 ^ (7 * m) < q) :
    largePrimeVariance (freshSignFlip s omega) (2 ^ (21 * m)) N =
      largePrimeVariance omega (2 ^ (21 * m)) N := by
  have hN' : N < 2 ^ (21 * m) * 2 ^ (7 * m) := by
    have hexp : 21 * m + 7 * m = 28 * m := by omega
    simpa only [← pow_add, hexp] using hN
  apply largePrimeVariance_freshSignFlip_eq_of_above s omega
    (X := 2 ^ (21 * m)) (Y := 2 ^ (7 * m))
  · exact hN'
  · exact hsLo



theorem largePrimeCovariance_freshSignFlip_eq_powerTwo_oneThirdScreen
    (s : Finset ℕ) (omega : Omega) {m M N : ℕ}
    (hM : M < 2 ^ (28 * m)) (hN : N < 2 ^ (28 * m))
    (hsLo : ∀ q ∈ s, 2 ^ (7 * m) < q) :
    largePrimeCovariance (freshSignFlip s omega) (2 ^ (21 * m)) M N =
      largePrimeCovariance omega (2 ^ (21 * m)) M N := by
  have hexp : 21 * m + 7 * m = 28 * m := by omega
  have hM' : M < 2 ^ (21 * m) * 2 ^ (7 * m) := by
    simpa only [← pow_add, hexp] using hM
  have hN' : N < 2 ^ (21 * m) * 2 ^ (7 * m) := by
    simpa only [← pow_add, hexp] using hN
  exact largePrimeCovariance_freshSignFlip_eq_of_above
    s omega hM' hN' hsLo




theorem largePrimeProcess_freshSignFlip_eq_powerTwo_oneThirdScreen
    (s : Finset ℕ) (omega : Omega) {m N : ℕ}
    (hN : N < 2 ^ (28 * m))
    (hsLo : ∀ q ∈ s, 2 ^ (7 * m) < q)
    (hsHi : ∀ q ∈ s, q ≤ 2 ^ (21 * m)) :
    largePrimeProcess (freshSignFlip s omega) (2 ^ (21 * m)) N =
      largePrimeProcess omega (2 ^ (21 * m)) N := by
  have hN' : N < 2 ^ (21 * m) * 2 ^ (7 * m) := by
    have hexp : 21 * m + 7 * m = 28 * m := by omega
    simpa only [← pow_add, hexp] using hN
  apply largePrimeProcess_freshSignFlip_eq_of_screen s omega
    (X := 2 ^ (21 * m)) (Y := 2 ^ (7 * m))
  · exact hN'
  · exact hsLo
  · exact hsHi

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateLogProcess.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144











noncomputable def harperCandidateLogProcess (omega : Omega) (t : ℝ) : ℝ :=
  if 0 ≤ t then S omega ⌊Real.exp t⌋₊ / Real.exp (t / 2) else 0



noncomputable def harperCandidateLogNormalization (t : ℝ) : ℝ :=
  Real.sqrt (⌊Real.exp t⌋₊ : ℝ) / Real.exp (t / 2)


theorem measurable_harperCandidateLogProcess :
    Measurable (fun z : Omega × ℝ ↦ harperCandidateLogProcess z.1 z.2) := by
  have hS : Measurable (fun z : Omega × ℕ ↦ S z.1 z.2) :=
    measurable_from_prod_countable_left measurable_S
  have hnum : Measurable (fun z : Omega × ℝ ↦ S z.1 ⌊Real.exp z.2⌋₊) :=
    hS.comp (measurable_fst.prodMk (Real.measurable_exp.comp measurable_snd).nat_floor)
  exact (hnum.div (Real.measurable_exp.comp (measurable_snd.div_const 2))).ite
    (measurableSet_le measurable_const measurable_snd) measurable_const


theorem measurable_harperCandidateLogNormalization :
    Measurable harperCandidateLogNormalization := by
  unfold harperCandidateLogNormalization
  fun_prop


theorem harperCandidateLogCutoff_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < ⌊Real.exp t⌋₊ :=
  Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr ht)


theorem harperCandidateLogNormalization_mem_Icc (t : ℝ) :
    harperCandidateLogNormalization t ∈ Icc 0 1 := by
  constructor
  · unfold harperCandidateLogNormalization
    positivity
  · unfold harperCandidateLogNormalization
    apply (div_le_one (Real.exp_pos _)).2
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos t).le)


theorem harperCandidateLogProcess_eq_cutoffNormSum_mul
    (omega : Omega) {t : ℝ} (ht : 0 ≤ t) :
    harperCandidateLogProcess omega t =
      cutoffNormSum omega ⌊Real.exp t⌋₊ * harperCandidateLogNormalization t := by
  have hcut : (⌊Real.exp t⌋₊ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (harperCandidateLogCutoff_pos ht))
  have hsqrt : Real.sqrt (⌊Real.exp t⌋₊ : ℝ) ≠ 0 := by
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [harperCandidateLogProcess, if_pos ht, cutoffNormSum,
    harperCandidateLogNormalization]
  field_simp



theorem harperCandidateLogProcess_le_of_cutoffNormSum_le
    (omega : Omega) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ N : ℕ, cutoffNormSum omega N ≤ M) (t : ℝ) :
    harperCandidateLogProcess omega t ≤ M := by
  by_cases ht : 0 ≤ t
  · rw [harperCandidateLogProcess_eq_cutoffNormSum_mul omega ht]
    have hfactor := harperCandidateLogNormalization_mem_Icc t
    calc
      _ ≤ M * harperCandidateLogNormalization t :=
        mul_le_mul_of_nonneg_right (hbound _) hfactor.1
      _ ≤ M := mul_le_of_le_one_right hM hfactor.2
  · simpa [harperCandidateLogProcess, ht] using hM



theorem harperCandidateLogProcess_le_of_normSum_le
    (omega : Omega) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ N : ℕ, normSum omega N ≤ M) (t : ℝ) :
    harperCandidateLogProcess omega t ≤ M := by
  apply harperCandidateLogProcess_le_of_cutoffNormSum_le omega hM _ t
  intro N
  cases N with
  | zero => simpa [cutoffNormSum] using hM
  | succ N => exact hbound N


end Erdos.Problem1144

end
