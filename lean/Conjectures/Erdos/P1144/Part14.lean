import Conjectures.Erdos.P1144.Part12
import Conjectures.Erdos.P1144.Part11
import Conjectures.Erdos.P1144.Part10
import Conjectures.Erdos.P1144.Part09
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.PSeries
import Conjectures.Erdos.P1144.Part13
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperTiltedOmega.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520












def harperPrimeRestriction (y : ℕ) : Omega → HarperPrimeCube y :=
  fun omega p ↦ omega p.1

@[simp] theorem harperPrimeRestriction_apply
    (y : ℕ) (omega : Omega) (p : HarperPrimeIndex y) :
    harperPrimeRestriction y omega p = omega p.1 := rfl

theorem measurable_harperPrimeRestriction (y : ℕ) :
    Measurable (harperPrimeRestriction y) := by
  rw [measurable_pi_iff]
  intro p
  exact measurable_pi_apply p.1



theorem map_harperPrimeRestriction_mu (y : ℕ) :
    μ.map (harperPrimeRestriction y) =
      Measure.pi (fun _ : HarperPrimeIndex y ↦ coin) := by
  let X : (p : HarperPrimeIndex y) → Omega → Bool :=
    fun p omega ↦ omega p.1
  have hIndep : iIndepFun X μ := by
    exact iIndepFun_coordinates.precomp Subtype.val_injective
  have hXmeas (p : HarperPrimeIndex y) : AEMeasurable (X p) μ := by
    simpa [X] using
      (measurable_pi_apply p.1 :
        Measurable (fun omega : Omega ↦ omega p.1)).aemeasurable
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map
      (μ := μ) (f := X) hXmeas).mp hIndep
  calc
    μ.map (harperPrimeRestriction y) =
        μ.map (fun omega p ↦ X p omega) := by
      rfl
    _ = Measure.pi (fun p : HarperPrimeIndex y ↦ μ.map (X p)) := hmap
    _ = Measure.pi (fun _ : HarperPrimeIndex y ↦ coin) := by
      congr 1
      funext p
      simpa [μ, X] using
        (Measure.infinitePi_map_eval (fun _ : ℕ ↦ coin) p.1)




theorem integral_comp_harperPrimeRestriction_mu
    (y : ℕ) (g : HarperPrimeCube y → ℝ) :
    (∫ omega, g (harperPrimeRestriction y omega) ∂μ) =
      ∫ eta, g eta ∂Measure.pi (fun _ : HarperPrimeIndex y ↦ coin) := by
  calc
    (∫ omega, g (harperPrimeRestriction y omega) ∂μ) =
        ∫ eta, g eta ∂μ.map (harperPrimeRestriction y) := by
      symm
      exact integral_map
        (measurable_harperPrimeRestriction y).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ eta, g eta
        ∂Measure.pi (fun _ : HarperPrimeIndex y ↦ coin) := by
      rw [map_harperPrimeRestriction_mu]



theorem harperCubeDensity_harperPrimeRestriction
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperCubeDensity y t (harperPrimeRestriction y omega) =
      harperEulerDensity y omega t := by
  unfold harperCubeDensity harperEulerDensity harperCoordinateFactor
  calc
    (∏ p : HarperPrimeIndex y,
        harperEulerFactor
          (fun _ ↦ harperPrimeRestriction y omega p) p.1 t) =
        ∏ p : HarperPrimeIndex y, harperEulerFactor omega p.1 t := by
      apply Finset.prod_congr rfl
      intro p hp
      cases h : omega p.1 <;> simp [harperEulerFactor, ε, harperPrimeRestriction, h]
    _ = ∏ p ∈ (y + 1).primesBelow,
        harperEulerFactor omega p t :=
      Finset.prod_coe_sort ((y + 1).primesBelow)
        (fun p ↦ harperEulerFactor omega p t)



theorem normalizedHarperCubeDensity_harperPrimeRestriction
    (y : ℕ) (omega : Omega) (t : ℝ) :
    normalizedHarperCubeDensity y t (harperPrimeRestriction y omega) =
      normalizedHarperEulerDensity y omega t := by
  unfold normalizedHarperCubeDensity normalizedHarperEulerDensity
  rw [harperCubeDensity_harperPrimeRestriction]


theorem integral_normalizedHarperEulerDensity_mul_comp_eq
    (y : ℕ) (t : ℝ) (g : HarperPrimeCube y → ℝ) :
    (∫ omega,
        normalizedHarperEulerDensity y omega t *
          g (harperPrimeRestriction y omega) ∂μ) =
      ∫ eta, normalizedHarperCubeDensity y t eta * g eta
        ∂Measure.pi (fun _ : HarperPrimeIndex y ↦ coin) := by
  rw [← integral_comp_harperPrimeRestriction_mu y
    (fun eta ↦ normalizedHarperCubeDensity y t eta * g eta)]
  apply integral_congr_ae
  exact ae_of_all μ fun omega ↦ by
    change normalizedHarperEulerDensity y omega t *
        g (harperPrimeRestriction y omega) =
      normalizedHarperCubeDensity y t (harperPrimeRestriction y omega) *
        g (harperPrimeRestriction y omega)
    rw [normalizedHarperCubeDensity_harperPrimeRestriction]





theorem integral_harperTiltedCubeLaw_eq_omega
    (y : ℕ) (t : ℝ) (g : HarperPrimeCube y → ℝ) :
    (∫ eta, g eta ∂harperTiltedCubeLaw y t) =
      ∫ omega,
        normalizedHarperEulerDensity y omega t *
          g (harperPrimeRestriction y omega) ∂μ := by
  calc
    (∫ eta, g eta ∂harperTiltedCubeLaw y t) =
        ∫ eta, normalizedHarperCubeDensity y t eta * g eta
          ∂Measure.pi (fun _ : HarperPrimeIndex y ↦ coin) :=
      integral_harperTiltedCubeLaw_eq y t g
    _ = ∫ omega,
        normalizedHarperEulerDensity y omega t *
          g (harperPrimeRestriction y omega) ∂μ :=
      (integral_normalizedHarperEulerDensity_mul_comp_eq y t g).symm



theorem harperTiltedCubeLaw_real_apply_eq_omega
    (y : ℕ) (t : ℝ) (A : Set (HarperPrimeCube y)) :
    (harperTiltedCubeLaw y t).real A =
      ∫ omega in harperPrimeRestriction y ⁻¹' A,
        normalizedHarperEulerDensity y omega t ∂μ := by
  have hAfin : A.Finite := Set.toFinite A
  have hA : MeasurableSet A := hAfin.measurableSet
  have hpre : MeasurableSet (harperPrimeRestriction y ⁻¹' A) :=
    hA.preimage (measurable_harperPrimeRestriction y)
  rw [← integral_indicator_one (μ := harperTiltedCubeLaw y t) hA,
    integral_harperTiltedCubeLaw_eq_omega]
  rw [← integral_indicator hpre]
  apply integral_congr_ae
  exact ae_of_all μ fun omega ↦ by
    by_cases hmem : harperPrimeRestriction y omega ∈ A
    · simp [Set.indicator_of_mem, hmem]
    · simp [Set.indicator_of_notMem, hmem]

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperRankinTiltedLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

















noncomputable def harperRankinEulerRadius (p : ℕ) (a : ℝ) : ℝ :=
  (p : ℝ) ^ (-(1 + a) / 2)

theorem harperRankinEulerRadius_nonneg (p : ℕ) (a : ℝ) :
    0 ≤ harperRankinEulerRadius p a :=
  Real.rpow_nonneg (Nat.cast_nonneg p) _

theorem harperRankinEulerRadius_pos {p : ℕ} (hp : 0 < p) (a : ℝ) :
    0 < harperRankinEulerRadius p a :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp) _


theorem harperRankinEulerRadius_le_inv_sqrt
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    harperRankinEulerRadius p a ≤ (Real.sqrt (p : ℝ))⁻¹ := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp : -(1 + a) / 2 ≤ -(1 : ℝ) / 2 := by linarith
  calc
    harperRankinEulerRadius p a ≤ (p : ℝ) ^ (-(1 : ℝ) / 2) := by
      exact Real.rpow_le_rpow_of_exponent_le hpR hexp
    _ = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow]

theorem harperRankinEulerRadius_zero
    (p : ℕ) :
    harperRankinEulerRadius p 0 = (Real.sqrt (p : ℝ))⁻¹ := by
  unfold harperRankinEulerRadius
  norm_num
  rw [Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow]


noncomputable def harperRankinEulerFactor
    (omega : Problem520.Omega) (p : ℕ) (a t : ℝ) : ℝ :=
  (1 + Problem520.ε omega p * harperRankinEulerRadius p a *
      Real.cos (t * Real.log (p : ℝ))) ^ 2 +
    (Problem520.ε omega p * harperRankinEulerRadius p a *
      Real.sin (t * Real.log (p : ℝ))) ^ 2

theorem harperRankinEulerFactor_nonneg
    (omega : Problem520.Omega) (p : ℕ) (a t : ℝ) :
    0 ≤ harperRankinEulerFactor omega p a t := by
  unfold harperRankinEulerFactor
  positivity


theorem harperRankinEulerFactor_eq
    (omega : Problem520.Omega) (p : ℕ) (a t : ℝ) :
    harperRankinEulerFactor omega p a t =
      1 + harperRankinEulerRadius p a ^ 2 +
        2 * Problem520.ε omega p * harperRankinEulerRadius p a *
          Real.cos (t * Real.log (p : ℝ)) := by
  have htrig := Real.sin_sq_add_cos_sq (t * Real.log (p : ℝ))
  have heps := Problem520.ε_sq omega p
  unfold harperRankinEulerFactor
  calc
    (1 + Problem520.ε omega p * harperRankinEulerRadius p a *
          Real.cos (t * Real.log (p : ℝ))) ^ 2 +
        (Problem520.ε omega p * harperRankinEulerRadius p a *
          Real.sin (t * Real.log (p : ℝ))) ^ 2 =
      1 + 2 * Problem520.ε omega p * harperRankinEulerRadius p a *
          Real.cos (t * Real.log (p : ℝ)) +
        Problem520.ε omega p ^ 2 * harperRankinEulerRadius p a ^ 2 *
          (Real.sin (t * Real.log (p : ℝ)) ^ 2 +
            Real.cos (t * Real.log (p : ℝ)) ^ 2) := by ring
    _ = _ := by rw [htrig, heps]; ring


noncomputable def harperRankinEulerNormalizer (p : ℕ) (a : ℝ) : ℝ :=
  1 + harperRankinEulerRadius p a ^ 2

theorem harperRankinEulerNormalizer_pos (p : ℕ) (a : ℝ) :
    0 < harperRankinEulerNormalizer p a := by
  unfold harperRankinEulerNormalizer
  positivity

theorem harperRankinEulerNormalizer_zero
    {p : ℕ} (hp : 0 < p) :
    harperRankinEulerNormalizer p 0 = 1 + (p : ℝ)⁻¹ := by
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  rw [harperRankinEulerNormalizer, harperRankinEulerRadius_zero p]
  congr 1
  calc
    (Real.sqrt (p : ℝ))⁻¹ ^ 2 =
        (Real.sqrt (p : ℝ) ^ 2)⁻¹ := by rw [inv_pow]
    _ = (p : ℝ)⁻¹ := by rw [Real.sq_sqrt hpR]


noncomputable def harperRankinTiltBias (p : ℕ) (a t : ℝ) : ℝ :=
  2 * harperRankinEulerRadius p a *
      Real.cos (t * Real.log (p : ℝ)) /
    harperRankinEulerNormalizer p a


theorem abs_harperRankinTiltBias_le_one (p : ℕ) (a t : ℝ) :
    |harperRankinTiltBias p a t| ≤ 1 := by
  let r : ℝ := harperRankinEulerRadius p a
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hN : 0 < 1 + r ^ 2 := by positivity
  have hcos : |Real.cos (t * Real.log (p : ℝ))| ≤ 1 :=
    Real.abs_cos_le_one _
  have hnum : |2 * r * Real.cos (t * Real.log (p : ℝ))| ≤ 2 * r := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hr]
    nlinarith
  have hamgm : 2 * r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  unfold harperRankinTiltBias harperRankinEulerNormalizer
  change |2 * r * Real.cos (t * Real.log (p : ℝ)) / (1 + r ^ 2)| ≤ 1
  rw [abs_div, abs_of_pos hN]
  exact (div_le_one hN).2 (hnum.trans hamgm)



theorem abs_harperRankinTiltBias_le_two_mul_inv_sqrt
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    |harperRankinTiltBias p a t| ≤
      2 * (Real.sqrt (p : ℝ))⁻¹ := by
  let r : ℝ := harperRankinEulerRadius p a
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hrle : r ≤ (Real.sqrt (p : ℝ))⁻¹ :=
    harperRankinEulerRadius_le_inv_sqrt hp ha
  have hN : 1 ≤ harperRankinEulerNormalizer p a := by
    unfold harperRankinEulerNormalizer
    exact le_add_of_nonneg_right (sq_nonneg r)
  have hNpos : 0 < harperRankinEulerNormalizer p a :=
    harperRankinEulerNormalizer_pos p a
  have hcos := Real.abs_cos_le_one (t * Real.log (p : ℝ))
  unfold harperRankinTiltBias
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hr, abs_of_pos hNpos]
  calc
    2 * r * |Real.cos (t * Real.log (p : ℝ))| /
        harperRankinEulerNormalizer p a ≤ 2 * r / 1 := by
      apply (div_le_iff₀ hNpos).2
      have hnum :
          2 * r * |Real.cos (t * Real.log (p : ℝ))| ≤ 2 * r := by
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left hcos
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr))
      nlinarith
    _ ≤ 2 * (Real.sqrt (p : ℝ))⁻¹ := by nlinarith

theorem harperRankinTiltBias_sq_le_four_div
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    harperRankinTiltBias p a t ^ 2 ≤ 4 / (p : ℝ) := by
  have hbound := abs_harperRankinTiltBias_le_two_mul_inv_sqrt hp ha t
  have hsquare := pow_le_pow_left₀ (abs_nonneg _ ) hbound 2
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  rw [sq_abs] at hsquare
  calc
    harperRankinTiltBias p a t ^ 2 ≤
        (2 * (Real.sqrt (p : ℝ))⁻¹) ^ 2 := hsquare
    _ = 4 / (p : ℝ) := by
      rw [mul_pow]
      have hinvSq : (Real.sqrt (p : ℝ))⁻¹ ^ 2 = (p : ℝ)⁻¹ := by
        calc
          (Real.sqrt (p : ℝ))⁻¹ ^ 2 =
              (Real.sqrt (p : ℝ) ^ 2)⁻¹ := by rw [inv_pow]
          _ = (p : ℝ)⁻¹ := by rw [Real.sq_sqrt hpR]
      rw [hinvSq]
      norm_num [div_eq_mul_inv]

theorem fifteen_sixteenths_le_one_sub_harperRankinTiltBias_sq
    {p : ℕ} (hp : 64 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (15 / 16 : ℝ) ≤ 1 - harperRankinTiltBias p a t ^ 2 := by
  have hb := harperRankinTiltBias_sq_le_four_div (show 1 ≤ p by omega) ha t
  have hpR : (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hfour : 4 / (p : ℝ) ≤ (1 / 16 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))).2
    nlinarith
  linarith


theorem harperRankinEulerFactor_div_normalizer_eq
    (omega : Problem520.Omega) (p : ℕ) (a t : ℝ) :
    harperRankinEulerFactor omega p a t /
        harperRankinEulerNormalizer p a =
      1 + harperRankinTiltBias p a t * Problem520.ε omega p := by
  rw [harperRankinEulerFactor_eq]
  unfold harperRankinTiltBias harperRankinEulerNormalizer
  field_simp [ne_of_gt (harperRankinEulerNormalizer_pos p a)]


noncomputable def harperRankinCoordinateFactor
    (p : ℕ) (a t : ℝ) (b : Bool) : ℝ :=
  harperRankinEulerFactor (fun _ ↦ b) p a t


noncomputable def harperRankinTiltedCoinWeight
    (p : ℕ) (a t : ℝ) (b : Bool) : ℝ :=
  harperRankinCoordinateFactor p a t b /
    (2 * harperRankinEulerNormalizer p a)

theorem harperRankinTiltedCoinWeight_nonneg
    (p : ℕ) (a t : ℝ) (b : Bool) :
    0 ≤ harperRankinTiltedCoinWeight p a t b := by
  unfold harperRankinTiltedCoinWeight harperRankinCoordinateFactor
  exact div_nonneg
    (harperRankinEulerFactor_nonneg (fun _ ↦ b) p a t)
    (mul_nonneg (by norm_num) (harperRankinEulerNormalizer_pos p a).le)

theorem harperRankinCoordinateFactor_false_add_true
    (p : ℕ) (a t : ℝ) :
    harperRankinCoordinateFactor p a t false +
        harperRankinCoordinateFactor p a t true =
      2 * harperRankinEulerNormalizer p a := by
  unfold harperRankinCoordinateFactor
  rw [harperRankinEulerFactor_eq, harperRankinEulerFactor_eq]
  simp [Problem520.ε, harperRankinEulerNormalizer]
  ring

theorem harperRankinTiltedCoinWeight_false_add_true
    (p : ℕ) (a t : ℝ) :
    harperRankinTiltedCoinWeight p a t false +
        harperRankinTiltedCoinWeight p a t true = 1 := by
  unfold harperRankinTiltedCoinWeight
  rw [← add_div, harperRankinCoordinateFactor_false_add_true]
  field_simp [ne_of_gt (harperRankinEulerNormalizer_pos p a)]

theorem harperRankinTiltedCoinWeight_eq_affine
    (p : ℕ) (a t : ℝ) (b : Bool) :
    harperRankinTiltedCoinWeight p a t b =
      (1 + harperRankinTiltBias p a t * Problem520.cubeSign b) / 2 := by
  unfold harperRankinTiltedCoinWeight harperRankinCoordinateFactor
  have hnormalized :=
    harperRankinEulerFactor_div_normalizer_eq (fun _ ↦ b) p a t
  have heps : Problem520.ε (fun _ ↦ b) p = Problem520.cubeSign b := by
    cases b <;> rfl
  rw [heps] at hnormalized
  calc
    harperRankinEulerFactor (fun _ ↦ b) p a t /
        (2 * harperRankinEulerNormalizer p a) =
      (harperRankinEulerFactor (fun _ ↦ b) p a t /
        harperRankinEulerNormalizer p a) / 2 := by ring
    _ = _ := by rw [hnormalized]


noncomputable def harperRankinTiltedCoinWeightNNReal
    (p : ℕ) (a t : ℝ) (b : Bool) : ℝ≥0 :=
  ⟨harperRankinTiltedCoinWeight p a t b,
    harperRankinTiltedCoinWeight_nonneg p a t b⟩

@[simp] theorem coe_harperRankinTiltedCoinWeightNNReal
    (p : ℕ) (a t : ℝ) (b : Bool) :
    (harperRankinTiltedCoinWeightNNReal p a t b : ℝ) =
      harperRankinTiltedCoinWeight p a t b := rfl

theorem harperRankinTiltedCoinWeightNNReal_false_add_true
    (p : ℕ) (a t : ℝ) :
    harperRankinTiltedCoinWeightNNReal p a t false +
        harperRankinTiltedCoinWeightNNReal p a t true = 1 := by
  ext
  exact harperRankinTiltedCoinWeight_false_add_true p a t


noncomputable def harperRankinTiltedCoin
    (p : ℕ) (a t : ℝ) : Measure Bool :=
  (harperRankinTiltedCoinWeightNNReal p a t false : ℝ≥0∞) •
      Measure.dirac false +
    (harperRankinTiltedCoinWeightNNReal p a t true : ℝ≥0∞) •
      Measure.dirac true

instance harperRankinTiltedCoin_isProbabilityMeasure
    (p : ℕ) (a t : ℝ) :
    IsProbabilityMeasure (harperRankinTiltedCoin p a t) where
  measure_univ := by
    simp [harperRankinTiltedCoin]
    rw [← ENNReal.coe_add,
      harperRankinTiltedCoinWeightNNReal_false_add_true]
    simp

@[simp] theorem harperRankinTiltedCoin_apply_singleton
    (p : ℕ) (a t : ℝ) (b : Bool) :
    harperRankinTiltedCoin p a t {b} =
      (harperRankinTiltedCoinWeightNNReal p a t b : ℝ≥0∞) := by
  cases b <;> simp [harperRankinTiltedCoin] <;>
    rw [ENNReal.smul_def, smul_eq_mul, mul_one]

@[simp] theorem harperRankinTiltedCoin_real_singleton
    (p : ℕ) (a t : ℝ) (b : Bool) :
    (harperRankinTiltedCoin p a t).real {b} =
      harperRankinTiltedCoinWeight p a t b := by
  rw [Measure.real, harperRankinTiltedCoin_apply_singleton]
  simp

theorem integral_harperRankinTiltedCoin
    (p : ℕ) (a t : ℝ) (g : Bool → ℝ) :
    (∫ b, g b ∂harperRankinTiltedCoin p a t) =
      harperRankinTiltedCoinWeight p a t false * g false +
        harperRankinTiltedCoinWeight p a t true * g true := by
  let wf : ℝ≥0∞ := harperRankinTiltedCoinWeightNNReal p a t false
  let wt : ℝ≥0∞ := harperRankinTiltedCoinWeightNNReal p a t true
  have hgfalse : Integrable g (wf • Measure.dirac false) :=
    (integrable_dirac (f := g) (by simp)).smul_measure (by simp [wf])
  have hgtrue : Integrable g (wt • Measure.dirac true) :=
    (integrable_dirac (f := g) (by simp)).smul_measure (by simp [wt])
  rw [show harperRankinTiltedCoin p a t =
      wf • Measure.dirac false + wt • Measure.dirac true by rfl,
    integral_add_measure hgfalse hgtrue,
    integral_smul_measure, integral_smul_measure]
  simp [wf, wt, smul_eq_mul]


theorem integral_cubeSign_harperRankinTiltedCoin
    (p : ℕ) (a t : ℝ) :
    (∫ b, Problem520.cubeSign b ∂harperRankinTiltedCoin p a t) =
      harperRankinTiltBias p a t := by
  rw [integral_harperRankinTiltedCoin]
  rw [harperRankinTiltedCoinWeight_eq_affine,
    harperRankinTiltedCoinWeight_eq_affine]
  norm_num [Problem520.cubeSign]
  ring


theorem integral_cubeSign_sub_rankinBias_sq
    (p : ℕ) (a t : ℝ) :
    (∫ b, (Problem520.cubeSign b - harperRankinTiltBias p a t) ^ 2
        ∂harperRankinTiltedCoin p a t) =
      1 - harperRankinTiltBias p a t ^ 2 := by
  rw [integral_harperRankinTiltedCoin]
  rw [harperRankinTiltedCoinWeight_eq_affine,
    harperRankinTiltedCoinWeight_eq_affine]
  norm_num [Problem520.cubeSign]
  ring




noncomputable def harperRankinLinearPrimeIncrement
    (p : ℕ) (a u : ℝ) (b : Bool) : ℝ :=
  Problem520.cubeSign b * harperRankinEulerRadius p a *
    Real.cos (u * Real.log (p : ℝ))


noncomputable def harperRankinCenteredLinearPrimeIncrement
    (p : ℕ) (a t u : ℝ) (b : Bool) : ℝ :=
  harperRankinLinearPrimeIncrement p a u b -
    harperRankinTiltBias p a t * harperRankinEulerRadius p a *
      Real.cos (u * Real.log (p : ℝ))


noncomputable def harperRankinCenteredLinearPrimeVariance
    (p : ℕ) (a t u : ℝ) : ℝ :=
  (harperRankinEulerRadius p a *
      Real.cos (u * Real.log (p : ℝ))) ^ 2 *
    (1 - harperRankinTiltBias p a t ^ 2)

theorem integral_harperRankinLinearPrimeIncrement
    (p : ℕ) (a t u : ℝ) :
    (∫ b, harperRankinLinearPrimeIncrement p a u b
        ∂harperRankinTiltedCoin p a t) =
      harperRankinTiltBias p a t * harperRankinEulerRadius p a *
        Real.cos (u * Real.log (p : ℝ)) := by
  let c : ℝ := harperRankinEulerRadius p a *
    Real.cos (u * Real.log (p : ℝ))
  have hfun : (fun b ↦ harperRankinLinearPrimeIncrement p a u b) =
      fun b ↦ c * Problem520.cubeSign b := by
    funext b
    unfold harperRankinLinearPrimeIncrement
    dsimp only [c]
    ring
  rw [hfun, integral_const_mul,
    integral_cubeSign_harperRankinTiltedCoin]
  dsimp only [c]
  ring

theorem integral_harperRankinCenteredLinearPrimeIncrement
    (p : ℕ) (a t u : ℝ) :
    (∫ b, harperRankinCenteredLinearPrimeIncrement p a t u b
        ∂harperRankinTiltedCoin p a t) = 0 := by
  unfold harperRankinCenteredLinearPrimeIncrement
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_harperRankinLinearPrimeIncrement, integral_const,
    probReal_univ, one_smul, sub_self]

theorem integral_harperRankinCenteredLinearPrimeIncrement_sq
    (p : ℕ) (a t u : ℝ) :
    (∫ b, harperRankinCenteredLinearPrimeIncrement p a t u b ^ 2
        ∂harperRankinTiltedCoin p a t) =
      harperRankinCenteredLinearPrimeVariance p a t u := by
  let c : ℝ := harperRankinEulerRadius p a *
    Real.cos (u * Real.log (p : ℝ))
  have hpoint (b : Bool) :
      harperRankinCenteredLinearPrimeIncrement p a t u b =
        c * (Problem520.cubeSign b - harperRankinTiltBias p a t) := by
    unfold harperRankinCenteredLinearPrimeIncrement
      harperRankinLinearPrimeIncrement
    dsimp only [c]
    ring
  simp_rw [hpoint, mul_pow]
  rw [integral_const_mul, integral_cubeSign_sub_rankinBias_sq]
  rfl



theorem abs_harperRankinCenteredLinearPrimeIncrement_le
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a)
    (t u : ℝ) (b : Bool) :
    |harperRankinCenteredLinearPrimeIncrement p a t u b| ≤
      2 * (Real.sqrt (p : ℝ))⁻¹ := by
  let r : ℝ := harperRankinEulerRadius p a
  let c : ℝ := Real.cos (u * Real.log (p : ℝ))
  let bias : ℝ := harperRankinTiltBias p a t
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hrle : r ≤ (Real.sqrt (p : ℝ))⁻¹ :=
    harperRankinEulerRadius_le_inv_sqrt hp ha
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hbias : |bias| ≤ 1 := abs_harperRankinTiltBias_le_one p a t
  have hsign : |Problem520.cubeSign b| = 1 := by
    cases b <;> norm_num [Problem520.cubeSign]
  rw [show harperRankinCenteredLinearPrimeIncrement p a t u b =
      r * c * (Problem520.cubeSign b - bias) by
        unfold harperRankinCenteredLinearPrimeIncrement
          harperRankinLinearPrimeIncrement
        dsimp only [r, c, bias]
        ring,
    abs_mul, abs_mul, abs_of_nonneg hr]
  have hdiff : |Problem520.cubeSign b - bias| ≤ 2 := by
    calc
      |Problem520.cubeSign b - bias| ≤
          |Problem520.cubeSign b| + |bias| := abs_sub _ _
      _ ≤ 2 := by rw [hsign]; linarith
  calc
    r * |c| * |Problem520.cubeSign b - bias| ≤ r * 1 * 2 := by
      gcongr
    _ ≤ 2 * (Real.sqrt (p : ℝ))⁻¹ := by nlinarith



theorem integral_abs_harperRankinCenteredLinearPrimeIncrement_pow_three_le
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t u : ℝ) :
    (∫ b, |harperRankinCenteredLinearPrimeIncrement p a t u b| ^ 3
        ∂harperRankinTiltedCoin p a t) ≤
      8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  calc
    (∫ b, |harperRankinCenteredLinearPrimeIncrement p a t u b| ^ 3
        ∂harperRankinTiltedCoin p a t) ≤
      ∫ _b : Bool, (2 * (Real.sqrt (p : ℝ))⁻¹) ^ 3
        ∂harperRankinTiltedCoin p a t := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro b
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_harperRankinCenteredLinearPrimeIncrement_le hp ha t u b) 3
    _ = 8 * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
      rw [integral_const, probReal_univ, one_smul]
      ring




noncomputable def harperRankinTiltedCubeLaw
    (y : ℕ) (a t : ℝ) : Measure (Problem520.HarperPrimeCube y) :=
  Measure.pi fun p : Problem520.HarperPrimeIndex y ↦
    harperRankinTiltedCoin p.1 a t

instance harperRankinTiltedCubeLaw_isProbabilityMeasure
    (y : ℕ) (a t : ℝ) :
    IsProbabilityMeasure (harperRankinTiltedCubeLaw y a t) := by
  unfold harperRankinTiltedCubeLaw
  infer_instance


noncomputable def harperRankinCubeDensity
    (y : ℕ) (a t : ℝ) (eta : Problem520.HarperPrimeCube y) : ℝ :=
  ∏ p : Problem520.HarperPrimeIndex y,
    harperRankinCoordinateFactor p.1 a t (eta p)


noncomputable def harperRankinEnergyNormalizer (y : ℕ) (a : ℝ) : ℝ :=
  ∏ p : Problem520.HarperPrimeIndex y,
    harperRankinEulerNormalizer p.1 a



noncomputable def normalizedHarperRankinCubeDensity
    (y : ℕ) (a t : ℝ) (eta : Problem520.HarperPrimeCube y) : ℝ :=
  harperRankinCubeDensity y a t eta / harperRankinEnergyNormalizer y a

theorem harperRankinTiltedCoinWeight_eq_normalized_mul_half
    (p : ℕ) (a t : ℝ) (b : Bool) :
    harperRankinTiltedCoinWeight p a t b =
      (harperRankinCoordinateFactor p a t b /
        harperRankinEulerNormalizer p a) * (1 / 2 : ℝ) := by
  unfold harperRankinTiltedCoinWeight
  ring

theorem prod_harperRankinTiltedCoinWeight_eq
    (y : ℕ) (a t : ℝ) (eta : Problem520.HarperPrimeCube y) :
    (∏ p : Problem520.HarperPrimeIndex y,
        harperRankinTiltedCoinWeight p.1 a t (eta p)) =
      normalizedHarperRankinCubeDensity y a t eta *
        ∏ _p : Problem520.HarperPrimeIndex y, (1 / 2 : ℝ) := by
  simp_rw [harperRankinTiltedCoinWeight_eq_normalized_mul_half]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
  rfl

@[simp] theorem harperRankinTiltedCubeLaw_real_singleton
    (y : ℕ) (a t : ℝ) (eta : Problem520.HarperPrimeCube y) :
    (harperRankinTiltedCubeLaw y a t).real {eta} =
      ∏ p : Problem520.HarperPrimeIndex y,
        harperRankinTiltedCoinWeight p.1 a t (eta p) := by
  rw [Measure.real, harperRankinTiltedCubeLaw, Measure.pi_singleton,
    ENNReal.toReal_prod]
  simp


theorem harperRankinTiltedCubeLaw_real_singleton_eq
    (y : ℕ) (a t : ℝ) (eta : Problem520.HarperPrimeCube y) :
    (harperRankinTiltedCubeLaw y a t).real {eta} =
      normalizedHarperRankinCubeDensity y a t eta *
        (Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
          Problem520.coin)).real {eta} := by
  rw [harperRankinTiltedCubeLaw_real_singleton,
    Problem520.fairHarperCubeLaw_real_singleton,
    prod_harperRankinTiltedCoinWeight_eq]


theorem integral_harperRankinTiltedCubeLaw_eq
    (y : ℕ) (a t : ℝ) (g : Problem520.HarperPrimeCube y → ℝ) :
    (∫ eta, g eta ∂harperRankinTiltedCubeLaw y a t) =
      ∫ eta, normalizedHarperRankinCubeDensity y a t eta * g eta
        ∂Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
          Problem520.coin) := by
  rw [integral_fintype (Integrable.of_finite :
      Integrable g (harperRankinTiltedCubeLaw y a t)),
    integral_fintype (Integrable.of_finite :
      Integrable (fun eta ↦ normalizedHarperRankinCubeDensity y a t eta * g eta)
        (Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
          Problem520.coin)))]
  apply Finset.sum_congr rfl
  intro eta heta
  rw [harperRankinTiltedCubeLaw_real_singleton_eq]
  simp only [smul_eq_mul]
  ring


theorem iIndepFun_harperRankinTiltedCube_coordinates
    (y : ℕ) (a t : ℝ) :
    iIndepFun
      (fun p : Problem520.HarperPrimeIndex y ↦
        fun eta : Problem520.HarperPrimeCube y ↦ eta p)
      (harperRankinTiltedCubeLaw y a t) := by
  unfold harperRankinTiltedCubeLaw
  exact iIndepFun_pi
    (X := fun _ : Problem520.HarperPrimeIndex y ↦ id)
    (fun _ ↦ aemeasurable_id)


theorem measurePreserving_harperRankinTiltedCube_eval
    (y : ℕ) (a t : ℝ) (p : Problem520.HarperPrimeIndex y) :
    MeasurePreserving
      (fun eta : Problem520.HarperPrimeCube y ↦ eta p)
      (harperRankinTiltedCubeLaw y a t)
      (harperRankinTiltedCoin p.1 a t) := by
  unfold harperRankinTiltedCubeLaw
  exact measurePreserving_eval
    (fun q : Problem520.HarperPrimeIndex y ↦
      harperRankinTiltedCoin q.1 a t) p


theorem integral_prod_harperRankinTiltedCubeLaw
    (y : ℕ) (a t : ℝ)
    (g : Problem520.HarperPrimeIndex y → Bool → ℝ) :
    (∫ eta, ∏ p : Problem520.HarperPrimeIndex y, g p (eta p)
        ∂harperRankinTiltedCubeLaw y a t) =
      ∏ p : Problem520.HarperPrimeIndex y,
        ∫ b, g p b ∂harperRankinTiltedCoin p.1 a t := by
  let X : Problem520.HarperPrimeIndex y →
      Problem520.HarperPrimeCube y → ℝ := fun p eta ↦ g p (eta p)
  have hbase := iIndepFun_harperRankinTiltedCube_coordinates y a t
  have hX : iIndepFun X (harperRankinTiltedCubeLaw y a t) := by
    have hcomp := hbase.comp g (fun _ ↦ measurable_of_finite _)
    exact hcomp
  have hprod := hX.integral_fun_prod_eq_prod_integral
    (fun p ↦ (measurable_of_finite (X p)).aestronglyMeasurable)
  calc
    (∫ eta, ∏ p : Problem520.HarperPrimeIndex y, g p (eta p)
        ∂harperRankinTiltedCubeLaw y a t) =
        ∏ p : Problem520.HarperPrimeIndex y,
          ∫ eta, g p (eta p) ∂harperRankinTiltedCubeLaw y a t := by
      simpa only [X] using hprod
    _ = ∏ p : Problem520.HarperPrimeIndex y,
        ∫ b, g p b ∂harperRankinTiltedCoin p.1 a t := by
      apply Finset.prod_congr rfl
      intro p hp
      have hmp := measurePreserving_harperRankinTiltedCube_eval y a t p
      calc
        (∫ eta, g p (eta p) ∂harperRankinTiltedCubeLaw y a t) =
            ∫ b, g p b ∂Measure.map
              (fun eta : Problem520.HarperPrimeCube y ↦ eta p)
              (harperRankinTiltedCubeLaw y a t) := by
          symm
          exact integral_map hmp.measurable.aemeasurable
            (measurable_of_finite (g p)).aestronglyMeasurable
        _ = ∫ b, g p b ∂harperRankinTiltedCoin p.1 a t := by
          rw [hmp.map_eq]

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/CaichSmallEnergy.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520











noncomputable def energyMertensUpperConstant : ℝ :=
  Real.exp
    (1 - Real.log (Real.log 2) +
      2 * (Real.log 4 + 4) / Real.log 2)



noncomputable def caichToExactEnergyConstant : ℝ :=
  2 * Real.pi * energyMertensUpperConstant







noncomputable def scheduledCaichNormalizedEnergy
    (ell K : ℕ) (y : ℕ → ℕ) (j : ℕ) (omega : Omega) : ℝ :=
  caichNormalizedEnergy ell K (y 0) (y j) omega




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/AlignedSmoothContribution.lean.
section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos
namespace Problem520















def testsFrom (S : ℕ) (tests : ℕ → Finset ℕ) (ell : ℕ) : Finset ℕ :=
  if S ≤ ell then tests ell else ∅












noncomputable def alignedSmoothRankinCoefficient
    (C : ℝ) (N m : ℕ) : ℝ :=
  max 2 (max (8 * smoothRankinLogConstant C N) (4 * (2 * m + 2 : ℕ)))






noncomputable def alignedSmoothRankinU
    (C : ℝ) (N m K ell : ℕ) : ℝ :=
  alignedSmoothRankinCoefficient C N m * (ell : ℝ) ^ K










end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichConcreteAuxiliaryAssembly.lean.
section

open Filter Finset MeasureTheory
open scoped Topology

namespace Erdos
namespace Problem520













noncomputable def caichConcreteWoverX
    (X : ℕ → ℕ → ℝ) (x a b : ℕ → ℕ → ℕ)
    (ell r : ℕ) (omega : Omega) : ℝ :=
  caichInitialSmoothingError (X ell r) omega
      (x ell r) (a ell r) (b ell r) /
    (x ell r : ℝ)








def caichUnaccountedMainDominatedAtScale
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (X : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (lambda2 lambda3 L12 L2 : ℕ → ℕ → Omega → ℝ)
    (ell : ℕ) (omega : Omega) : Prop :=
  ∀ r ∈ tests ell,
    caichUnaccountedSmoothedMain (X ell r) J U ell omega
        (x ell r) (a ell r) (b ell r) ≤
      caichAuxiliaryLogFactor ell *
          (lambda2 ell r omega + lambda3 ell r omega) +
        L12 ell r omega + L2 ell r omega





end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateReflection.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144











section FiniteMeasure

variable {α ι : Type*} [MeasurableSpace α]
variable {ν : Measure α}



theorem candidate_measurePreserving_restrict_of_invariant
    {τ : α → α} (hτ : MeasurePreserving τ ν ν)
    {C : Set α} (hC : MeasurableSet C) (hCI : τ ⁻¹' C = C) :
    MeasurePreserving τ (ν.restrict C) (ν.restrict C) := by
  simpa only [hCI] using hτ.restrict_preimage hC

variable [IsFiniteMeasure ν]



theorem candidate_measureReal_le_two_of_reflection_cover
    {τ : α → α} (hτ : MeasurePreserving τ ν ν)
    {E P : Set α} (hcover : E ⊆ P ∪ τ ⁻¹' P) :
    ν.real E ≤ 2 * ν.real P := by
  have hpre : ν.real (τ ⁻¹' P) ≤ ν.real P :=
    ENNReal.toReal_mono (measure_ne_top ν P) (hτ.measure_preimage_le P)
  calc
    ν.real E ≤ ν.real (P ∪ τ ⁻¹' P) := measureReal_mono hcover
    _ ≤ ν.real P + ν.real (τ ⁻¹' P) := measureReal_union_le _ _
    _ ≤ 2 * ν.real P := by linarith



theorem candidate_measureReal_old_negative_le_twice_full
    {τ : α → α} (hτ : MeasurePreserving τ ν ν)
    (A Z : α → ℝ) (b : ℝ)
    (hA : ∀ ω, A (τ ω) = A ω)
    (hZ : ∀ ω, Z (τ ω) = -Z ω) :
    ν.real {ω | A ω < -b} ≤ 2 * ν.real {ω | A ω + Z ω < -b} := by
  apply candidate_measureReal_le_two_of_reflection_cover hτ
  intro ω hω
  change A ω < -b at hω
  by_cases hz : Z ω ≤ 0
  · exact Or.inl (by change A ω + Z ω < -b; linarith)
  · right
    change A (τ ω) + Z (τ ω) < -b
    rw [hA, hZ]
    linarith





theorem candidate_measureReal_selected_positive_ge_half_absolute
    {τ : α → α} (hτ : MeasurePreserving τ ν ν)
    (Z : α → ι → ℝ) (R : α → ι → Prop) (K : ℝ)
    (hR : ∀ ω i, R (τ ω) i ↔ R ω i)
    (hZ : ∀ ω i, Z (τ ω) i = -Z ω i) :
    ν.real {ω | ∃ i, R ω i ∧ K < |Z ω i|} / 2 ≤
      ν.real {ω | ∃ i, R ω i ∧ K < Z ω i} := by
  have htwice :
      ν.real {ω | ∃ i, R ω i ∧ K < |Z ω i|} ≤
        2 * ν.real {ω | ∃ i, R ω i ∧ K < Z ω i} := by
    apply candidate_measureReal_le_two_of_reflection_cover hτ
    rintro ω ⟨i, hi, hzi⟩
    rcases lt_abs.mp hzi with hp | hn
    · exact Or.inl ⟨i, hi, hp⟩
    · right
      refine ⟨i, (hR ω i).mpr hi, ?_⟩
      rw [hZ]
      linarith
  linarith

end FiniteMeasure



theorem smoothProcess_freshSignFlip_eq_of_above
    (s : Finset ℕ) (ω : Omega) (X N : ℕ)
    (hs : ∀ p ∈ s, X < p) :
    smoothProcess (freshSignFlip s ω) X N = smoothProcess ω X N := by
  unfold smoothProcess
  rw [smoothSum_freshSignFlip_eq_of_above s ω X N hs]



theorem largePrimeProcess_freshSignFlip_superset_eq_neg
    (s : Finset ℕ) (ω : Omega) {X N : ℕ}
    (hN : N < X ^ 2) (hs : ∀ p ∈ s, X < p)
    (hcover : largePrimeInterval X N ⊆ s) :
    largePrimeProcess (freshSignFlip s ω) X N = -largePrimeProcess ω X N := by
  classical
  rw [largePrimeProcess_eq_sum_coeff, largePrimeProcess_eq_sum_coeff, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [eps_freshSignFlip_of_mem s ω (hcover hp),
    largePrimeCoeff_freshSignFlip_eq_of_above s ω
      (by simpa [pow_two] using hN) hp hs]
  ring


noncomputable def candidateGridFreshPrimes
    {ι : Type*} [Fintype ι] (X : ℕ) (N : ι → ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i => largePrimeInterval X (N i)

theorem candidateGridFreshPrimes_above {ι : Type*} [Fintype ι]
    (X : ℕ) (N : ι → ℕ) :
    ∀ p ∈ candidateGridFreshPrimes X N, X < p := by
  classical
  intro p hp
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
  exact (mem_largePrimeInterval.mp hi).2.1

theorem largePrimeInterval_subset_candidateGridFreshPrimes
    {ι : Type*} [Fintype ι] (X : ℕ) (N : ι → ℕ) (i : ι) :
    largePrimeInterval X (N i) ⊆ candidateGridFreshPrimes X N := by
  classical
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩


theorem largePrimeProcess_candidateGridFreshFlip_eq_neg
    {ι : Type*} [Fintype ι] (X : ℕ) (N : ι → ℕ)
    (hN : ∀ i, N i < X ^ 2) (ω : Omega) (i : ι) :
    largePrimeProcess (freshSignFlip (candidateGridFreshPrimes X N) ω) X (N i) =
      -largePrimeProcess ω X (N i) :=
  largePrimeProcess_freshSignFlip_superset_eq_neg _ ω (hN i)
    (candidateGridFreshPrimes_above X N)
    (largePrimeInterval_subset_candidateGridFreshPrimes X N i)



theorem candidate_measureReal_smooth_negative_le_twice_cutoff
    {ν : Measure Omega} [IsFiniteMeasure ν]
    (s : Finset ℕ) (hν : MeasurePreserving (freshSignFlip s) ν ν)
    {X N : ℕ} (hN : N < X ^ 2)
    (hs : ∀ p ∈ s, X < p) (hcover : largePrimeInterval X N ⊆ s) (b : ℝ) :
    ν.real {ω | smoothProcess ω X N < -b} ≤
      2 * ν.real {ω | cutoffNormSum ω N < -b} := by
  have h := candidate_measureReal_old_negative_le_twice_full hν
    (fun ω => smoothProcess ω X N) (fun ω => largePrimeProcess ω X N) b
    (fun ω => smoothProcess_freshSignFlip_eq_of_above s ω X N hs)
    (fun ω => largePrimeProcess_freshSignFlip_superset_eq_neg s ω hN hs hcover)
  simpa only [cutoffNormSum_eq_smoothProcess_add_largePrimeProcess _ hN] using h



theorem candidate_measureReal_largePrime_selected_positive_ge_half_absolute
    {ι : Type*} [Fintype ι] {ν : Measure Omega} [IsFiniteMeasure ν]
    (X : ℕ) (N : ι → ℕ) (hN : ∀ i, N i < X ^ 2)
    (hν : MeasurePreserving (freshSignFlip (candidateGridFreshPrimes X N)) ν ν)
    (R : Omega → ι → Prop) (K : ℝ)
    (hR : ∀ ω i, R (freshSignFlip (candidateGridFreshPrimes X N) ω) i ↔ R ω i) :
    ν.real {ω | ∃ i, R ω i ∧ K < |largePrimeProcess ω X (N i)|} / 2 ≤
      ν.real {ω | ∃ i, R ω i ∧ K < largePrimeProcess ω X (N i)} :=
  candidate_measureReal_selected_positive_ge_half_absolute hν
    (fun ω i => largePrimeProcess ω X (N i)) R K hR
    (largePrimeProcess_candidateGridFreshFlip_eq_neg X N hN)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralConvolution.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144



noncomputable def harperCandidateSquarefreeLogProcess (ω : Omega) (t : ℝ) : ℝ :=
  if 0 ≤ t then GSquarefree ω ⌊Real.exp t⌋₊ / Real.exp (t / 2) else 0

theorem measurable_harperCandidateSquarefreeLogProcess :
    Measurable fun z : Omega × ℝ => harperCandidateSquarefreeLogProcess z.1 z.2 := by
  have hG : Measurable fun z : Omega × ℕ => GSquarefree z.1 z.2 :=
    measurable_from_prod_countable_left measurable_GSquarefree
  exact ((hG.comp (measurable_fst.prodMk
    (Real.measurable_exp.comp measurable_snd).nat_floor)).div
    (Real.measurable_exp.comp (measurable_snd.div_const 2))).ite
    (measurableSet_le measurable_const measurable_snd) measurable_const


theorem harperCandidateSquarefreeLogProcess_eq_quotient (ω : Omega) (t : ℝ) :
    harperCandidateSquarefreeLogProcess ω t =
      GSquarefree ω ⌊Real.exp t⌋₊ / Real.exp (t / 2) := by
  unfold harperCandidateSquarefreeLogProcess
  split_ifs with ht
  · rfl
  · have hf : ⌊Real.exp t⌋₊ = 0 := Nat.floor_eq_zero.mpr
      (by simpa using Real.exp_lt_one_iff.mpr (lt_of_not_ge ht))
    simp [hf, GSquarefree]



theorem harperCandidateLogProcess_eq_quotient (ω : Omega) (t : ℝ) :
    harperCandidateLogProcess ω t = S ω ⌊Real.exp t⌋₊ / Real.exp (t / 2) := by
  unfold harperCandidateLogProcess
  split_ifs with ht
  · rfl
  · have hf : ⌊Real.exp t⌋₊ = 0 := Nat.floor_eq_zero.mpr
      (by simpa using Real.exp_lt_one_iff.mpr (lt_of_not_ge ht))
    simp [hf, S]


theorem candidate_exp_sub_two_log {r : ℕ} (hr : 0 < r) (t : ℝ) :
    Real.exp (t - 2 * Real.log r) = Real.exp t / (r : ℝ) ^ 2 := by
  rw [Real.exp_sub, show 2 * Real.log (r : ℝ) = Real.log ((r : ℝ) ^ 2) by
    rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos (Nat.cast_pos.mpr hr) 2)]

theorem candidate_exp_half_sub_two_log {r : ℕ} (hr : 0 < r) (t : ℝ) :
    Real.exp ((t - 2 * Real.log r) / 2) = Real.exp (t / 2) / r := by
  rw [show (t - 2 * Real.log (r : ℝ)) / 2 = t / 2 - Real.log r by ring,
    Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr hr)]



theorem candidate_floor_exp_sub_two_log {r : ℕ} (hr : 0 < r) (t : ℝ) :
    ⌊Real.exp (t - 2 * Real.log r)⌋₊ = ⌊Real.exp t⌋₊ / r ^ 2 := by
  rw [candidate_exp_sub_two_log hr, ← Nat.cast_pow, Nat.floor_div_natCast]


theorem candidate_squarefree_log_translate_term
    (ω : Omega) {r : ℕ} (hr : 0 < r) (t : ℝ) :
    (1 / (r : ℝ)) * harperCandidateSquarefreeLogProcess ω (t - 2 * Real.log r) =
      GSquarefree ω (⌊Real.exp t⌋₊ / r ^ 2) / Real.exp (t / 2) := by
  rw [harperCandidateSquarefreeLogProcess_eq_quotient,
    candidate_floor_exp_sub_two_log hr, candidate_exp_half_sub_two_log hr]
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp



theorem harperCandidateLogProcess_eq_finite_squarefree_translates (ω : Omega) (t : ℝ) :
    harperCandidateLogProcess ω t =
      ∑ r ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
        (1 / (r : ℝ)) * harperCandidateSquarefreeLogProcess ω (t - 2 * Real.log r) := by
  rw [harperCandidateLogProcess_eq_quotient, S_eq_squareSmoothing, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  exact (candidate_squarefree_log_translate_term ω (Finset.mem_Icc.mp hr).1 t).symm



theorem candidate_squarefree_log_translate_vanishes
    (ω : Omega) (t : ℝ) {r : ℕ} (hr : r ∉ Finset.Icc 1 ⌊Real.exp t⌋₊) :
    (1 / (r : ℝ)) * harperCandidateSquarefreeLogProcess ω (t - 2 * Real.log r) = 0 := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hrpos := Nat.pos_of_ne_zero hr0
    rw [candidate_squarefree_log_translate_term ω hrpos t]
    have hrlarge : ⌊Real.exp t⌋₊ < r := by
      by_contra h
      exact hr (Finset.mem_Icc.mpr ⟨hrpos, le_of_not_gt h⟩)
    have hr2 : ⌊Real.exp t⌋₊ < r ^ 2 :=
      hrlarge.trans_le (by simpa [pow_two] using Nat.le_mul_self r)
    simp [Nat.div_eq_of_lt hr2, GSquarefree]



theorem harperCandidateLogProcess_eq_tsum_squarefree_translates (ω : Omega) (t : ℝ) :
    harperCandidateLogProcess ω t =
      ∑' r : ℕ, (1 / (r : ℝ)) *
        harperCandidateSquarefreeLogProcess ω (t - 2 * Real.log r) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp t⌋₊)
    (fun r hr => candidate_squarefree_log_translate_vanishes ω t hr)]
  exact harperCandidateLogProcess_eq_finite_squarefree_translates ω t


noncomputable def candidateSquareTranslationWeight (σ : ℝ) (r : ℕ) : ℝ :=
  (1 / (r : ℝ)) * Real.exp (-2 * σ * Real.log r)

theorem candidateSquareTranslationWeight_eq_rpow {σ : ℝ} (hσ : 0 < σ) (r : ℕ) :
    candidateSquareTranslationWeight σ r = (r : ℝ) ^ (-(1 + 2 * σ)) := by
  by_cases hr : r = 0
  · subst r
    simp only [candidateSquareTranslationWeight, Nat.cast_zero, div_zero, zero_mul]
    rw [Real.zero_rpow (by linarith : -(1 + 2 * σ) ≠ 0)]
  · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    unfold candidateSquareTranslationWeight
    rw [Real.rpow_def_of_pos hrpos]
    have he : 1 / (r : ℝ) = Real.exp (-Real.log r) := by
      rw [Real.exp_neg, Real.exp_log hrpos]
      simp [one_div]
    rw [he, ← Real.exp_add]
    congr 1
    ring



theorem summable_candidateSquareTranslationWeight {σ : ℝ} (hσ : 0 < σ) :
    Summable (candidateSquareTranslationWeight σ) := by
  rw [show candidateSquareTranslationWeight σ =
    (fun r : ℕ => (r : ℝ) ^ (-(1 + 2 * σ))) from
      funext (candidateSquareTranslationWeight_eq_rpow hσ)]
  exact Real.summable_nat_rpow.mpr (by linarith)



theorem harperCandidateLogProcess_damped_eq_tsum_translates
    (ω : Omega) (σ t : ℝ) :
    Real.exp (-σ * t) * harperCandidateLogProcess ω t =
      ∑' r : ℕ, candidateSquareTranslationWeight σ r *
        (Real.exp (-σ * (t - 2 * Real.log r)) *
          harperCandidateSquarefreeLogProcess ω (t - 2 * Real.log r)) := by
  rw [harperCandidateLogProcess_eq_tsum_squarefree_translates, ← tsum_mul_left]
  apply tsum_congr
  intro r
  have he : Real.exp (-2 * σ * Real.log r) *
      Real.exp (-σ * (t - 2 * Real.log r)) = Real.exp (-σ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold candidateSquareTranslationWeight
  calc
    _ = (1 / (r : ℝ)) * Real.exp (-σ * t) *
        harperCandidateSquarefreeLogProcess ω (t - 2 * Real.log r) := by ring
    _ = _ := by rw [← he]; ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSquareError.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144











theorem normSum_eq_canonicalWeightedSum (omega : Omega) (N : ℕ) :
    normSum omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBCompleteCanonicalWeight N) omega := by
  apply normSum_eq_canonicalWeightedSum_of_S_eq_unnormalized
  exact S_eq_canonicalUnnormalized_of_squareSmoothing omega (N + 1)



theorem trackBError_eq_canonicalWeightedSum (omega : Omega) (N : ℕ) :
    trackBError omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBGridErrorCanonicalWeight N) omega :=
  trackBError_eq_canonicalWeightedSum_of_normSum_eq omega N
    (normSum_eq_canonicalWeightedSum omega N)


theorem integrable_trackBError_sq (N : ℕ) :
    Integrable (fun omega : Omega ↦ trackBError omega N ^ 2) mu := by
  simp_rw [trackBError_eq_canonicalWeightedSum]
  exact integrable_squarefreeWeightedSum_sq _ _


theorem integral_trackBError_sq_eq (N : ℕ) :
    (∫ omega, trackBError omega N ^ 2 ∂mu) =
      ∑ d ∈ trackBGridErrorCanonicalSupport N,
        trackBGridErrorCanonicalWeight N d ^ 2 := by
  simp_rw [trackBError_eq_canonicalWeightedSum]
  exact integral_squarefreeWeightedSum_sq_eq_diag _ _
    (fun _ hd ↦ trackBGridErrorCanonicalSupport_pos hd)
    (fun _ hd ↦ trackBGridErrorCanonicalSupport_squarefree hd)



theorem integral_trackBError_sq_le_one (N : ℕ) :
    (∫ omega, trackBError omega N ^ 2 ∂mu) ≤ 1 := by
  rw [integral_trackBError_sq_eq]
  have hN : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ ∑ _d ∈ trackBGridErrorCanonicalSupport N,
        (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      have h := trackBGridErrorCanonicalWeight_abs_le
        (N := N) (trackBGridErrorCanonicalSupport_pos hd)
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity :
        0 ≤ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹)] using h)
    _ = (trackBGridErrorCanonicalSupport N).card *
        (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by simp
    _ ≤ ((N + 1 : ℕ) : ℝ) * (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (trackBGridErrorCanonicalSupport_card_le N) (sq_nonneg _)
    _ = 1 := by rw [inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianIteration.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144


noncomputable def candidateRademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

instance candidateRademacherLaw_isProbabilityMeasure : IsProbabilityMeasure candidateRademacherLaw where
  measure_univ := by simp [candidateRademacherLaw, ENNReal.inv_two_add_inv_two]

theorem candidate_integral_rademacher (f : ℝ → ℝ) :
    (∫ x, f x ∂candidateRademacherLaw) = (f 1 + f (-1)) / 2 := by
  have hi (x : ℝ) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (f := f) (by simp)).smul_measure (by norm_num)
  rw [candidateRademacherLaw, integral_add_measure (hi 1) (hi (-1)),
    integral_smul_measure, integral_smul_measure]
  simp
  ring

private def candidatePiSplit {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).trans
    MeasurableEquiv.prodComm

private theorem candidate_pi_integral_split {n : ℕ}
    (M : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ)
    (hF : Measurable F) {D : ℝ} (hD : ∀ x, |F x| ≤ D) :
    (∫ x, F x ∂Measure.pi M) =
      ∫ w, ∫ t, F (i.insertNth t w) ∂M i
        ∂Measure.pi (fun j : Fin n => M (i.succAbove j)) := by
  let e := candidatePiSplit i
  have hp : MeasurePreserving e (Measure.pi M)
      ((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) :=
    (measurePreserving_piFinSuccAbove M i).trans Measure.measurePreserving_swap
  have hm : Measurable (fun z => F (e.symm z)) := hF.comp e.symm.measurable
  have hi : Integrable (fun z => F (e.symm z))
      ((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) :=
    Integrable.of_bound hm.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hD (e.symm z))
  calc
    _ = ∫ z, F (e.symm z) ∂((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) := by
      simpa only [e.symm_apply_apply] using hp.integral_comp' (fun z => F (e.symm z))
    _ = _ := integral_prod _ hi




theorem candidate_pi_coordinate_smooth_replacement {n : ℕ}
    (M : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (i : Fin (n + 1)) (hMi : M i = candidateRademacherLaw)
    (F : (Fin (n + 1) → ℝ) → ℝ) (hF : Measurable F) {C D : ℝ}
    (hD : ∀ x, |F x| ≤ D)
    (hC3 : ∀ v, ContDiff ℝ 3 (fun t => F (Function.update v i t)))
    (hC : ∀ v t, |iteratedDeriv 3 (fun s => F (Function.update v i s)) t| ≤ C) :
    |(∫ x, F x ∂Measure.pi M) -
      ∫ x, F x ∂Measure.pi (Function.update M i (gaussianReal 0 1))| ≤
      (C / 6) * (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) := by
  classical
  let M' := Function.update M i (gaussianReal 0 1)
  let R : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n => M (i.succAbove j)
  let e := candidatePiSplit i
  haveI : ∀ j, IsProbabilityMeasure (M' j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [M', Function.update_self] using
        (inferInstance : IsProbabilityMeasure (gaussianReal 0 1))
    · simpa [M', hj] using (inferInstance : IsProbabilityMeasure (M j))
  have hrest : Measure.pi (fun j : Fin n => M' (i.succAbove j)) = R := by
    congr 1
    funext j
    simp [M', i.succAbove_ne j]
  have hsource := candidate_pi_integral_split M i F hF hD
  have htarget := candidate_pi_integral_split M' i F hF hD
  rw [hrest] at htarget
  simp only [M', Function.update_self] at htarget
  rw [hMi] at hsource
  have hi (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable (fun z : (Fin n → ℝ) × ℝ => F (e.symm z)) (R.prod ν) :=
    Integrable.of_bound (hF.comp e.symm.measurable).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hD (e.symm z))
  have hiR : Integrable (fun w => ∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) R :=
    (hi candidateRademacherLaw).integral_prod_left
  have hiG : Integrable (fun w => ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1) R :=
    (hi (gaussianReal 0 1)).integral_prod_left
  have hpoint (w : Fin n → ℝ) :
      |(∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) -
        ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1| ≤
      (C / 6) * (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) := by
    rw [candidate_integral_rademacher]
    have heq : (fun t => F (Function.update (i.insertNth 0 w) i t)) =
        (fun t => F (i.insertNth t w)) := by simp only [Fin.update_insertNth]
    apply candidate_rademacher_gaussian_smooth_replacement
      (f := fun t => F (i.insertNth t w)) (C := C) (D := D)
    · simpa only [heq] using hC3 (i.insertNth 0 w)
    · intro t
      simpa only [heq] using hC (i.insertNth 0 w) t
    · exact fun t => hD _
  rw [hsource, htarget]
  change |(∫ w, _ ∂R) - ∫ w, _ ∂R| ≤ _
  rw [← integral_sub hiR hiG]
  calc
    _ ≤ ∫ w, |(∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) -
        ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1| ∂R := abs_integral_le_integral_abs
    _ ≤ ∫ _w, (C / 6) * (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) ∂R :=
      integral_mono (hiR.sub hiG).abs (integrable_const _) hpoint
    _ = _ := by simp




theorem candidate_pi_rademacher_gaussian_smooth_replacement {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (C : Fin n → ℝ) {D : ℝ}
    (hD : ∀ x, |F x| ≤ D)
    (hC3 : ∀ i v, ContDiff ℝ 3 (fun t => F (Function.update v i t)))
    (hC : ∀ i v t, |iteratedDeriv 3 (fun s => F (Function.update v i s)) t| ≤ C i) :
    |(∫ x, F x ∂Measure.pi (fun _ : Fin n => candidateRademacherLaw)) -
      ∫ x, F x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)| ≤
      ((∑ i, C i) / 6) * (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) := by
  classical
  cases n with
  | zero =>
      have hmeas : (fun _ : Fin 0 => candidateRademacherLaw) =
          (fun _ : Fin 0 => gaussianReal 0 1) := funext fun i => Fin.elim0 i
      rw [hmeas]
      simp
  | succ n =>
      let M : ℕ → Fin (n + 1) → Measure ℝ := fun k i =>
        if (i : ℕ) < k then gaussianReal 0 1 else candidateRademacherLaw
      haveI hM (k : ℕ) : ∀ i, IsProbabilityMeasure (M k i) := by
        intro i
        dsimp [M]
        split <;> infer_instance
      let E : ℕ → ℝ := fun k => ∫ x, F x ∂Measure.pi (M k)
      let c : ℕ → ℝ := fun k => if hk : k < n + 1 then C ⟨k, hk⟩ else 0
      have hzero : M 0 = fun _ => candidateRademacherLaw := by funext i; simp [M]
      have hlast : M (n + 1) = fun _ => gaussianReal 0 1 := by
        funext i
        simp [M, i.isLt]
      have hstep (k : ℕ) (hk : k < n + 1) :
          |E k - E (k + 1)| ≤ (c k / 6) *
            (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) := by
        let i : Fin (n + 1) := ⟨k, hk⟩
        have hki : M k i = candidateRademacherLaw := by simp [M, i]
        have hupdate : M (k + 1) = Function.update (M k) i (gaussianReal 0 1) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [M, i]
          · have hjk : (j : ℕ) ≠ k := by
              intro h
              exact hj (Fin.ext h)
            simp [M, hj, show ((j : ℕ) < k + 1) ↔ (j : ℕ) < k by omega]
        have h := candidate_pi_coordinate_smooth_replacement (M k) i hki F hF hD
          (hC3 i) (hC i)
        simpa only [E, hupdate, c, dif_pos hk, i] using h
      have hsum : (∑ k ∈ Finset.range (n + 1), c k) = ∑ i, C i := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [c]
        rw [dif_pos i.isLt]
      rw [← hzero, ← hlast]
      change |E 0 - E (n + 1)| ≤ _
      · rw [← Finset.sum_range_sub' E (n + 1)]
        calc
          _ ≤ ∑ k ∈ Finset.range (n + 1), |E k - E (k + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (n + 1), (c k / 6) *
              (1 + ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1) := by
            apply Finset.sum_le_sum
            intro k hk
            exact hstep k (Finset.mem_range.mp hk)
          _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, hsum]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperSelector.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144




def selectedLargeSuccess
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (M buffer : ℕ → ℝ) (selector : ℕ → Omega → ℕ)
    (omega : Omega) (j : ℕ) : Prop :=
  selector j omega ∈ testSet j ∧
    M j + buffer j ≤
      largePrimeProcess omega (cut j) (selector j omega + 1)


def selectedLargeFailure
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (M buffer : ℕ → ℝ) (selector : ℕ → Omega → ℕ)
    (j : ℕ) : Set Omega :=
  {omega | ¬ selectedLargeSuccess testSet cut M buffer selector omega j}




def selectedSmoothBad
    (cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (selector : ℕ → Omega → ℕ) (j : ℕ) : Set Omega :=
  {omega |
    smoothProcess omega (cut j) (selector j omega + 1) < -buffer j}




noncomputable def largePrimeMaxSelector
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) : ℕ :=
  if h : (testSet j).Nonempty then
    Classical.choose
      (Finset.exists_mem_eq_sup'
        (s := testSet j) h
        (f := fun N => largePrimeProcess omega (cut j) (N + 1)))
  else 0






noncomputable def largePrimeMaximizerSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) : Finset ℕ :=
  (testSet j).filter fun N =>
    largePrimeTestMax testSet cut omega j =
      largePrimeProcess omega (cut j) (N + 1)


theorem largePrimeMaximizerSet_nonempty
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) (htest : (testSet j).Nonempty) :
    (largePrimeMaximizerSet testSet cut j omega).Nonempty := by
  classical
  rcases
    Finset.exists_mem_eq_sup'
      (s := testSet j) htest
      (f := fun N => largePrimeProcess omega (cut j) (N + 1))
    with ⟨N, hN, hmax⟩
  refine ⟨N, ?_⟩
  unfold largePrimeMaximizerSet largePrimeTestMax
  simp [hN, htest, hmax]




noncomputable def largePrimeFirstMaxSelector
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) : ℕ :=
  if h : (largePrimeMaximizerSet testSet cut j omega).Nonempty then
    (largePrimeMaximizerSet testSet cut j omega).min' h
  else 0


theorem largePrimeFirstMaxSelector_mem_maximizerSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) (htest : (testSet j).Nonempty) :
    largePrimeFirstMaxSelector testSet cut j omega ∈
      largePrimeMaximizerSet testSet cut j omega := by
  classical
  unfold largePrimeFirstMaxSelector
  rw [dif_pos (largePrimeMaximizerSet_nonempty testSet cut j omega htest)]
  exact
    Finset.min'_mem
      (largePrimeMaximizerSet testSet cut j omega)
      (largePrimeMaximizerSet_nonempty testSet cut j omega htest)



theorem largePrimeFirstMaxSelector_mem
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) (htest : (testSet j).Nonempty) :
    largePrimeFirstMaxSelector testSet cut j omega ∈ testSet j := by
  classical
  have hmem :=
    largePrimeFirstMaxSelector_mem_maximizerSet
      testSet cut j omega htest
  unfold largePrimeMaximizerSet at hmem
  exact (Finset.mem_filter.mp hmem).1



theorem largePrimeFirstMaxSelector_attains
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) (htest : (testSet j).Nonempty) :
    largePrimeTestMax testSet cut omega j =
      largePrimeProcess omega (cut j)
        (largePrimeFirstMaxSelector testSet cut j omega + 1) := by
  classical
  have hmem :=
    largePrimeFirstMaxSelector_mem_maximizerSet
      testSet cut j omega htest
  unfold largePrimeMaximizerSet at hmem
  exact (Finset.mem_filter.mp hmem).2



theorem selectedLargeSuccess_firstMaxSelector_iff_largePrimeTestSuccess
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) (htest : (testSet j).Nonempty) :
    selectedLargeSuccess testSet cut M buffer
        (largePrimeFirstMaxSelector testSet cut) omega j ↔
      largePrimeTestSuccess testSet cut M buffer omega j := by
  classical
  constructor
  · intro hsel
    exact ⟨largePrimeFirstMaxSelector testSet cut j omega, hsel.1, hsel.2⟩
  · rintro ⟨N, hN, hle⟩
    refine
      ⟨largePrimeFirstMaxSelector_mem testSet cut j omega htest, ?_⟩
    calc
      M j + buffer j
          ≤ largePrimeProcess omega (cut j) (N + 1) := hle
      _ ≤ largePrimeTestMax testSet cut omega j := by
            have hmax :
                largePrimeTestMax testSet cut omega j =
                  (testSet j).sup' htest fun N =>
                    largePrimeProcess omega (cut j) (N + 1) := by
              unfold largePrimeTestMax
              simp [htest]
            calc
              largePrimeProcess omega (cut j) (N + 1)
                  ≤
                  (testSet j).sup' htest fun N =>
                    largePrimeProcess omega (cut j) (N + 1) := by
                    exact
                      Finset.le_sup'
                        (fun N => largePrimeProcess omega (cut j) (N + 1))
                        hN
              _ = largePrimeTestMax testSet cut omega j := hmax.symm
      _ =
          largePrimeProcess omega (cut j)
            (largePrimeFirstMaxSelector testSet cut j omega + 1) := by
            rw [largePrimeFirstMaxSelector_attains testSet cut j omega htest]



theorem selectedLargeFailure_firstMaxSelector_eq_largePrimeTestFailure
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (j : ℕ) (htest : (testSet j).Nonempty) :
    selectedLargeFailure testSet cut M buffer
        (largePrimeFirstMaxSelector testSet cut) j =
      largePrimeTestFailure testSet cut M buffer j := by
  ext omega
  simp [selectedLargeFailure, largePrimeTestFailure,
    selectedLargeSuccess_firstMaxSelector_iff_largePrimeTestSuccess
      testSet cut M buffer omega j htest]



theorem largePrimeFirstMaxSelector_le_of_mem_maximizerSet
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) {N : ℕ}
    (hN : N ∈ largePrimeMaximizerSet testSet cut j omega) :
    largePrimeFirstMaxSelector testSet cut j omega ≤ N := by
  classical
  unfold largePrimeFirstMaxSelector
  rw [dif_pos ⟨N, hN⟩]
  exact
    Finset.min'_le
      (largePrimeMaximizerSet testSet cut j omega) N hN



theorem largePrimeFirstMaxSelector_eq_iff
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j : ℕ) (omega : Omega) (htest : (testSet j).Nonempty)
    {N : ℕ} :
    largePrimeFirstMaxSelector testSet cut j omega = N ↔
      N ∈ largePrimeMaximizerSet testSet cut j omega ∧
        ∀ M,
          M ∈ largePrimeMaximizerSet testSet cut j omega →
            N ≤ M := by
  classical
  constructor
  · intro hN
    constructor
    · simpa [hN] using
        largePrimeFirstMaxSelector_mem_maximizerSet
          testSet cut j omega htest
    · intro M hM
      simpa [hN] using
        largePrimeFirstMaxSelector_le_of_mem_maximizerSet
          testSet cut j omega hM
  · rintro ⟨hNmem, hNleast⟩
    have hsel_mem :
        largePrimeFirstMaxSelector testSet cut j omega ∈
          largePrimeMaximizerSet testSet cut j omega :=
      largePrimeFirstMaxSelector_mem_maximizerSet
        testSet cut j omega htest
    have hsel_le_N :
        largePrimeFirstMaxSelector testSet cut j omega ≤ N :=
      largePrimeFirstMaxSelector_le_of_mem_maximizerSet
        testSet cut j omega hNmem
    have hN_le_sel :
        N ≤ largePrimeFirstMaxSelector testSet cut j omega :=
      hNleast
        (largePrimeFirstMaxSelector testSet cut j omega) hsel_mem
    exact le_antisymm hsel_le_N hN_le_sel


def largePrimeFirstMaxEvent
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j N : ℕ) : Set Omega :=
  {omega |
    N ∈ largePrimeMaximizerSet testSet cut j omega ∧
      ∀ M,
        M ∈ largePrimeMaximizerSet testSet cut j omega →
          N ≤ M}



theorem mem_largePrimeFirstMaxEvent_iff_selector_eq
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (j N : ℕ) (omega : Omega) (htest : (testSet j).Nonempty) :
    omega ∈ largePrimeFirstMaxEvent testSet cut j N ↔
      largePrimeFirstMaxSelector testSet cut j omega = N := by
  classical
  simpa [largePrimeFirstMaxEvent] using
    (largePrimeFirstMaxSelector_eq_iff
      testSet cut j omega htest (N := N)).symm


def firstMaxSmoothBadAt
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (j N : ℕ) : Set Omega :=
  {omega |
    omega ∈ largePrimeFirstMaxEvent testSet cut j N ∧
      smoothProcess omega (cut j) (N + 1) < -buffer j}




theorem selectedSmoothBad_firstMaxSelector_iff_exists_firstMaxSmoothBadAt
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (j : ℕ) (omega : Omega) (htest : (testSet j).Nonempty) :
    omega ∈ selectedSmoothBad cut buffer
        (largePrimeFirstMaxSelector testSet cut) j ↔
      ∃ N ∈ testSet j,
        omega ∈ firstMaxSmoothBadAt testSet cut buffer j N := by
  classical
  constructor
  · intro hbad
    refine
      ⟨largePrimeFirstMaxSelector testSet cut j omega,
        largePrimeFirstMaxSelector_mem testSet cut j omega htest, ?_⟩
    constructor
    · exact
        (mem_largePrimeFirstMaxEvent_iff_selector_eq
          testSet cut j
          (largePrimeFirstMaxSelector testSet cut j omega)
          omega htest).2 rfl
    · simpa [selectedSmoothBad] using hbad
  · rintro ⟨N, _hNtest, hbadAt⟩
    rcases hbadAt with ⟨hfirst, hsmooth⟩
    have hsel :
        largePrimeFirstMaxSelector testSet cut j omega = N :=
      (mem_largePrimeFirstMaxEvent_iff_selector_eq
        testSet cut j N omega htest).1 hfirst
    simpa [selectedSmoothBad, hsel] using hsmooth



theorem blockFailure_subset_selectedLargeFailure_union_selectedSmoothBad
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (testSet : ℕ → Finset ℕ) (selector : ℕ → Omega → ℕ) (j : ℕ)
    (selector_in_block :
      ∀ omega,
        selector j omega ∈ testSet j →
          selector j omega ∈ Finset.Icc (lo j) (hi j))
    (selector_in_range :
      ∀ omega,
        selector j omega ∈ testSet j →
          selector j omega + 1 < (cut j) ^ 2) :
    blockFailure lo hi M j ⊆
      selectedLargeFailure testSet cut M buffer selector j ∪
        selectedSmoothBad cut buffer selector j := by
  intro omega hfail
  by_cases hLarge :
      selectedLargeSuccess testSet cut M buffer selector omega j
  · by_cases hSmoothBad :
        omega ∈ selectedSmoothBad cut buffer selector j
    · exact Or.inr hSmoothBad
    · exfalso
      rcases hLarge with ⟨hsel, hlarge⟩
      have hsmooth :
          -buffer j ≤
            smoothProcess omega (cut j) (selector j omega + 1) := by
        exact not_lt.mp hSmoothBad
      have hsucc :
          blockSuccess lo hi M omega j :=
        blockSuccess_of_largePrimeProcess_ge_of_smoothProcess_ge
          lo hi cut M buffer omega j (selector j omega)
          (selector_in_block omega hsel)
          (selector_in_range omega hsel)
          hlarge
          hsmooth
      exact hfail hsucc
  · exact Or.inl hLarge






structure HarperSelectorBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  selector : ℕ → Omega → ℕ
  failLarge : ℕ → ℝ≥0∞
  failSmooth : ℕ → ℝ≥0∞
  selector_in_block :
    ∀ j omega,
      selector j omega ∈ testSet j →
        selector j omega ∈ Finset.Icc (lo j) (hi j)
  selector_in_range :
    ∀ j omega,
      selector j omega ∈ testSet j →
        selector j omega + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j, (failLarge j + failSmooth j)) ≠ ⊤
  prob_selected_large_fail :
    ∀ j,
      mu (selectedLargeFailure testSet cut M buffer selector j) ≤ failLarge j
  prob_selected_smooth_bad :
    ∀ j,
      mu (selectedSmoothBad cut buffer selector j) ≤ failSmooth j



noncomputable def positiveBlockOmega_of_harperSelectorBlockCertificate
    (h : HarperSelectorBlockCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := fun j => h.failLarge j + h.failSmooth j
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    calc
      mu (blockFailure h.lo h.hi h.M j)
          ≤
          mu
            (selectedLargeFailure h.testSet h.cut h.M h.buffer
                h.selector j ∪
              selectedSmoothBad h.cut h.buffer h.selector j) := by
            exact
              measure_mono
                (blockFailure_subset_selectedLargeFailure_union_selectedSmoothBad
                  h.lo h.hi h.cut h.M h.buffer h.testSet h.selector j
                  (h.selector_in_block j)
                  (h.selector_in_range j))
      _ ≤
          mu
            (selectedLargeFailure h.testSet h.cut h.M h.buffer
              h.selector j) +
          mu (selectedSmoothBad h.cut h.buffer h.selector j) :=
            measure_union_le _ _
      _ ≤ h.failLarge j + h.failSmooth j :=
            (add_le_add)
              (h.prob_selected_large_fail j)
              (h.prob_selected_smooth_bad j)





structure HarperMaxSelectorBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  failLarge : ℕ → ℝ≥0∞
  failSmooth : ℕ → ℝ≥0∞
  testSet_nonempty : ∀ j, (testSet j).Nonempty
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j, (failLarge j + failSmooth j)) ≠ ⊤
  prob_large_test_fail :
    ∀ j,
      mu (largePrimeTestFailure testSet cut M buffer j) ≤ failLarge j
  prob_selected_smooth_bad :
    ∀ j,
      mu
        (selectedSmoothBad cut buffer
          (largePrimeFirstMaxSelector testSet cut) j) ≤ failSmooth j



noncomputable def harperSelectorBlockCertificate_of_maxSelector
    (h : HarperMaxSelectorBlockCertificate) :
    HarperSelectorBlockCertificate where
  lo := h.lo
  hi := h.hi
  cut := h.cut
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  selector := largePrimeFirstMaxSelector h.testSet h.cut
  failLarge := h.failLarge
  failSmooth := h.failSmooth
  selector_in_block := by
    intro j omega hsel
    exact
      h.testSet_in_block j
        (largePrimeFirstMaxSelector h.testSet h.cut j omega) hsel
  selector_in_range := by
    intro j omega hsel
    exact
      h.testSet_in_range j
        (largePrimeFirstMaxSelector h.testSet h.cut j omega) hsel
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_selected_large_fail := by
    intro j
    rw [selectedLargeFailure_firstMaxSelector_eq_largePrimeTestFailure
      h.testSet h.cut h.M h.buffer j (h.testSet_nonempty j)]
    exact h.prob_large_test_fail j
  prob_selected_smooth_bad := h.prob_selected_smooth_bad


noncomputable def positiveBlockOmega_of_harperMaxSelectorBlockCertificate
    (h : HarperMaxSelectorBlockCertificate) :
    PositiveBlockOmega :=
  positiveBlockOmega_of_harperSelectorBlockCertificate
    (harperSelectorBlockCertificate_of_maxSelector h)








structure HarperFirstMaxEventBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  failLarge : ℕ → ℝ≥0∞
  failSmoothAt : ℕ → ℕ → ℝ≥0∞
  testSet_nonempty : ∀ j, (testSet j).Nonempty
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j,
      (failLarge j + Finset.sum (testSet j) (fun N => failSmoothAt j N))) ≠ ⊤
  prob_large_test_fail :
    ∀ j,
      mu (largePrimeTestFailure testSet cut M buffer j) ≤ failLarge j
  prob_firstMax_smooth_bad :
    ∀ j N,
      N ∈ testSet j →
        mu (firstMaxSmoothBadAt testSet cut buffer j N) ≤
          failSmoothAt j N



noncomputable def harperMaxSelectorBlockCertificate_of_firstMaxEvent
    (h : HarperFirstMaxEventBlockCertificate) :
    HarperMaxSelectorBlockCertificate where
  lo := h.lo
  hi := h.hi
  cut := h.cut
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  failLarge := h.failLarge
  failSmooth := fun j =>
    Finset.sum (h.testSet j) (fun N => h.failSmoothAt j N)
  testSet_nonempty := h.testSet_nonempty
  testSet_in_block := h.testSet_in_block
  testSet_in_range := h.testSet_in_range
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_large_test_fail := h.prob_large_test_fail
  prob_selected_smooth_bad := by
    intro j
    calc
      mu
          (selectedSmoothBad h.cut h.buffer
            (largePrimeFirstMaxSelector h.testSet h.cut) j)
          ≤
          mu
            (⋃ N ∈ h.testSet j,
              firstMaxSmoothBadAt h.testSet h.cut h.buffer j N) := by
            refine measure_mono ?_
            intro omega hbad
            rw [selectedSmoothBad_firstMaxSelector_iff_exists_firstMaxSmoothBadAt
              h.testSet h.cut h.buffer j omega (h.testSet_nonempty j)] at hbad
            rcases hbad with ⟨N, hN, hbadAt⟩
            exact Set.mem_iUnion.2 ⟨N, Set.mem_iUnion.2 ⟨hN, hbadAt⟩⟩
      _ ≤
          Finset.sum (h.testSet j) (fun N =>
            mu (firstMaxSmoothBadAt h.testSet h.cut h.buffer j N)) :=
            MeasureTheory.measure_biUnion_finset_le
              (h.testSet j)
              (fun N => firstMaxSmoothBadAt h.testSet h.cut h.buffer j N)
      _ ≤ Finset.sum (h.testSet j) (fun N => h.failSmoothAt j N) :=
            Finset.sum_le_sum fun N hN =>
              h.prob_firstMax_smooth_bad j N hN



noncomputable def positiveBlockOmega_of_harperFirstMaxEventBlockCertificate
    (h : HarperFirstMaxEventBlockCertificate) :
    PositiveBlockOmega :=
  positiveBlockOmega_of_harperMaxSelectorBlockCertificate
    (harperMaxSelectorBlockCertificate_of_firstMaxEvent h)


end Problem1144
end Erdos

end
