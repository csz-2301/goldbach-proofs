import Conjectures.Erdos.P1144.Part35
import Conjectures.Erdos.P1144.Part17
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.PSeries
import Conjectures.Erdos.P1144.Part30
import Conjectures.Erdos.P1144.Part34
import Conjectures.Erdos.P1144.MathlibCompat
import Conjectures.Erdos.P1144.Part26

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTwoHeightCharacteristic.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section
















noncomputable def harperTwoHeightPrimeFluctuation
    (p : Nat) (t s u : Real) (b : Bool) : Real :=
  (Problem520.cubeSign b - harperTwoHeightTiltBias p t s) *
    (Real.cos (u * Real.log (p : Real)) / Real.sqrt (p : Real))

theorem neg_one_le_harperTwoHeightTiltBias
    {p : Nat} (hp : p.Prime) (t s : Real) :
    (-1 : Real) ≤ harperTwoHeightTiltBias p t s := by
  have hsum := harperTwoHeightCoinWeight_false_add_true hp t s
  have hfalse := harperTwoHeightCoinWeight_nonneg p t s false
  have htrue := harperTwoHeightCoinWeight_nonneg p t s true
  unfold harperTwoHeightTiltBias
  linarith

theorem harperTwoHeightTiltBias_le_one
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightTiltBias p t s ≤ (1 : Real) := by
  have hsum := harperTwoHeightCoinWeight_false_add_true hp t s
  have hfalse := harperTwoHeightCoinWeight_nonneg p t s false
  have htrue := harperTwoHeightCoinWeight_nonneg p t s true
  unfold harperTwoHeightTiltBias
  linarith

theorem abs_cubeSign_sub_harperTwoHeightTiltBias_le_two
    {p : Nat} (hp : p.Prime) (t s : Real) (b : Bool) :
    |Problem520.cubeSign b - harperTwoHeightTiltBias p t s| ≤ 2 := by
  have hlower := neg_one_le_harperTwoHeightTiltBias hp t s
  have hupper := harperTwoHeightTiltBias_le_one hp t s
  cases b <;> simp only [Problem520.cubeSign, Bool.false_eq_true,
    if_false, if_true] <;> rw [abs_le] <;> constructor <;> linarith



theorem abs_harperTwoHeightPrimeFluctuation_le
    {p : Nat} (hp : p.Prime) (t s u : Real) (b : Bool) :
    |harperTwoHeightPrimeFluctuation p t s u b| ≤
      2 * (Real.sqrt (p : Real))⁻¹ := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  have hsqrt : 0 < Real.sqrt (p : Real) := Real.sqrt_pos.2 hpR
  unfold harperTwoHeightPrimeFluctuation
  rw [abs_mul, abs_div]
  calc
    |Problem520.cubeSign b - harperTwoHeightTiltBias p t s| *
          (|Real.cos (u * Real.log (p : Real))| /
            |Real.sqrt (p : Real)|) ≤
        2 * (1 / Real.sqrt (p : Real)) := by
      gcongr
      · exact abs_cubeSign_sub_harperTwoHeightTiltBias_le_two hp t s b
      · exact Real.abs_cos_le_one _
      · rw [abs_of_pos hsqrt]
    _ = 2 * (Real.sqrt (p : Real))⁻¹ := by
      rw [inv_eq_one_div]


theorem integral_harperTwoHeightPrimeFluctuation
    (p : Nat) (hp : p.Prime) (t s u : Real) :
    (∫ b, harperTwoHeightPrimeFluctuation p t s u b
        ∂harperTwoHeightCoin p hp t s) = 0 := by
  let c : Real :=
    Real.cos (u * Real.log (p : Real)) / Real.sqrt (p : Real)
  unfold harperTwoHeightPrimeFluctuation
  change (∫ b, (Problem520.cubeSign b -
      harperTwoHeightTiltBias p t s) * c
      ∂harperTwoHeightCoin p hp t s) = 0
  rw [integral_mul_const, integral_sub Integrable.of_finite
    Integrable.of_finite, integral_cubeSign_harperTwoHeightCoin,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self,
    zero_mul]



noncomputable def harperTwoHeightProjectedPrimeIncrement
    (p : Nat) (t s v w : Real) (b : Bool) : Real :=
  v * harperTwoHeightPrimeFluctuation p t s t b +
    w * harperTwoHeightPrimeFluctuation p t s s b

theorem integral_harperTwoHeightProjectedPrimeIncrement
    (p : Nat) (hp : p.Prime) (t s v w : Real) :
    (∫ b, harperTwoHeightProjectedPrimeIncrement p t s v w b
        ∂harperTwoHeightCoin p hp t s) = 0 := by
  unfold harperTwoHeightProjectedPrimeIncrement
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul,
    integral_harperTwoHeightPrimeFluctuation,
    integral_harperTwoHeightPrimeFluctuation, mul_zero, mul_zero, add_zero]

theorem abs_harperTwoHeightProjectedPrimeIncrement_le
    {p : Nat} (hp : p.Prime) (t s v w : Real) (b : Bool) :
    |harperTwoHeightProjectedPrimeIncrement p t s v w b| ≤
      2 * (|v| + |w|) * (Real.sqrt (p : Real))⁻¹ := by
  unfold harperTwoHeightProjectedPrimeIncrement
  calc
    |v * harperTwoHeightPrimeFluctuation p t s t b +
        w * harperTwoHeightPrimeFluctuation p t s s b| ≤
      |v * harperTwoHeightPrimeFluctuation p t s t b| +
        |w * harperTwoHeightPrimeFluctuation p t s s b| := abs_add_le _ _
    _ = |v| * |harperTwoHeightPrimeFluctuation p t s t b| +
        |w| * |harperTwoHeightPrimeFluctuation p t s s b| := by
      rw [abs_mul, abs_mul]
    _ ≤ |v| * (2 * (Real.sqrt (p : Real))⁻¹) +
        |w| * (2 * (Real.sqrt (p : Real))⁻¹) := by
      gcongr
      · exact abs_harperTwoHeightPrimeFluctuation_le hp t s t b
      · exact abs_harperTwoHeightPrimeFluctuation_le hp t s s b
    _ = 2 * (|v| + |w|) * (Real.sqrt (p : Real))⁻¹ := by ring


noncomputable def harperTwoHeightProjectedPrimeVariance
    (p : Nat) (hp : p.Prime) (t s v w : Real) : Real :=
  ∫ b, harperTwoHeightProjectedPrimeIncrement p t s v w b ^ (2 : Nat)
    ∂harperTwoHeightCoin p hp t s

theorem harperTwoHeightProjectedPrimeVariance_nonneg
    (p : Nat) (hp : p.Prime) (t s v w : Real) :
    0 ≤ harperTwoHeightProjectedPrimeVariance p hp t s v w := by
  unfold harperTwoHeightProjectedPrimeVariance
  exact integral_nonneg fun b ↦ sq_nonneg _

theorem harperTwoHeightProjectedPrimeVariance_le_envelope
    {p : Nat} (hp : p.Prime) (t s v w : Real) :
    harperTwoHeightProjectedPrimeVariance p hp t s v w ≤
      (2 * (|v| + |w|) * (Real.sqrt (p : Real))⁻¹) ^ (2 : Nat) := by
  let B : Real := 2 * (|v| + |w|) * (Real.sqrt (p : Real))⁻¹
  unfold harperTwoHeightProjectedPrimeVariance
  calc
    (∫ b, harperTwoHeightProjectedPrimeIncrement p t s v w b ^ (2 : Nat)
        ∂harperTwoHeightCoin p hp t s) ≤
      ∫ _b : Bool, B ^ (2 : Nat)
        ∂harperTwoHeightCoin p hp t s := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro b
      have habs := abs_harperTwoHeightProjectedPrimeIncrement_le
        hp t s v w b
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (by
        simpa only [B] using habs) 2
      simpa only [sq_abs] using hsq
    _ = B ^ (2 : Nat) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]


noncomputable def harperTwoHeightProjectedCharacteristicExponent
    (p : Nat) (t s v w : Real) (b : Bool) : Complex :=
  ((harperTwoHeightProjectedPrimeIncrement p t s v w b : Real) : Complex) *
    Complex.I


noncomputable def harperTwoHeightProjectedPrimeCharacteristic
    (p : Nat) (hp : p.Prime) (t s v w : Real) : Complex :=
  ∫ b, Complex.exp
      (harperTwoHeightProjectedCharacteristicExponent p t s v w b)
    ∂harperTwoHeightCoin p hp t s

theorem norm_harperTwoHeightProjectedPrimeCharacteristic_le_one
    (p : Nat) (hp : p.Prime) (t s v w : Real) :
    ‖harperTwoHeightProjectedPrimeCharacteristic p hp t s v w‖ ≤ 1 := by
  unfold harperTwoHeightProjectedPrimeCharacteristic
  calc
    ‖∫ b, Complex.exp
          (harperTwoHeightProjectedCharacteristicExponent p t s v w b)
        ∂harperTwoHeightCoin p hp t s‖ ≤
        ∫ b, ‖Complex.exp
          (harperTwoHeightProjectedCharacteristicExponent p t s v w b)‖
          ∂harperTwoHeightCoin p hp t s := norm_integral_le_integral_norm _
    _ = ∫ _b : Bool, (1 : Real) ∂harperTwoHeightCoin p hp t s := by
      apply integral_congr_ae
      exact ae_of_all _ fun b ↦ by
        exact Complex.norm_exp_ofReal_mul_I _
    _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]



theorem norm_harperTwoHeightProjectedPrimeCharacteristic_sub_quadratic_le
    {p : Nat} (hp : p.Prime) (t s v w : Real)
    (hsmall :
      2 * (|v| + |w|) * (Real.sqrt (p : Real))⁻¹ ≤ 1) :
    ‖harperTwoHeightProjectedPrimeCharacteristic p hp t s v w -
        (1 - ((harperTwoHeightProjectedPrimeVariance p hp t s v w / 2 :
          Real) : Complex))‖ ≤
      (2 * (|v| + |w|) * (Real.sqrt (p : Real))⁻¹) ^ (3 : Nat) := by
  let X : Bool → Real :=
    harperTwoHeightProjectedPrimeIncrement p t s v w
  let Z : Bool → Complex := fun b ↦ ((X b : Real) : Complex) * Complex.I
  let Q : Bool → Complex := fun b ↦ 1 + Z b + Z b ^ (2 : Nat) / 2
  let B : Real := 2 * (|v| + |w|) * (Real.sqrt (p : Real))⁻¹
  have hZ (b : Bool) : ‖Z b‖ ≤ 1 := by
    have hX := abs_harperTwoHeightProjectedPrimeIncrement_le
      hp t s v w b
    have hnorm : ‖Z b‖ = |X b| := by
      dsimp only [Z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
    rw [hnorm]
    exact hX.trans hsmall
  have hTaylor (b : Bool) :
      ‖Complex.exp (Z b) - Q b‖ ≤ B ^ (3 : Nat) := by
    have hExp := Complex.exp_bound (hZ b) (n := 3) (by decide)
    have hpoly :
        (∑ m ∈ Finset.range 3, Z b ^ m / (m.factorial : Complex)) =
          Q b := by
      dsimp only [Q]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hpoly] at hExp
    have hnorm : ‖Z b‖ = |X b| := by
      dsimp only [Z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
    calc
      ‖Complex.exp (Z b) - Q b‖ ≤
          ‖Z b‖ ^ 3 *
            ((Nat.succ 3 : Real) *
              ((Nat.factorial 3) * (3 : Nat) : Real)⁻¹) := hExp
      _ ≤ ‖Z b‖ ^ 3 := by
        have hzpow : 0 ≤ ‖Z b‖ ^ 3 := by positivity
        norm_num [Nat.factorial]
        linarith
      _ = |X b| ^ 3 := by rw [hnorm]
      _ ≤ B ^ 3 := by
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          simpa only [X, B] using
            abs_harperTwoHeightProjectedPrimeIncrement_le hp t s v w b) 3
  have hmeanZ : (∫ b, Z b ∂harperTwoHeightCoin p hp t s) = 0 := by
    dsimp only [Z]
    calc
      (∫ b, (((X b : Real) : Complex) * Complex.I)
          ∂harperTwoHeightCoin p hp t s) =
          (∫ b, ((X b : Real) : Complex)
            ∂harperTwoHeightCoin p hp t s) * Complex.I :=
        integral_mul_const Complex.I _
      _ = (((∫ b, X b ∂harperTwoHeightCoin p hp t s) : Real) :
          Complex) * Complex.I := by
        have hcast :
            (∫ b, ((X b : Real) : Complex)
                ∂harperTwoHeightCoin p hp t s) =
              (((∫ b, X b ∂harperTwoHeightCoin p hp t s) : Real) :
                Complex) := integral_ofReal
        rw [hcast]
      _ = 0 := by
        rw [show (∫ b, X b ∂harperTwoHeightCoin p hp t s) = 0 by
          simpa only [X] using
            integral_harperTwoHeightProjectedPrimeIncrement
              p hp t s v w]
        simp
  have hsecondZ :
      (∫ b, Z b ^ (2 : Nat) ∂harperTwoHeightCoin p hp t s) =
        -((harperTwoHeightProjectedPrimeVariance p hp t s v w : Real) :
          Complex) := by
    have hpoint (b : Bool) : Z b ^ (2 : Nat) =
        -(((X b) ^ (2 : Nat) : Real) : Complex) := by
      dsimp only [Z]
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    simp_rw [hpoint]
    rw [integral_neg]
    have hcast :
        (∫ b, (((X b) ^ (2 : Nat) : Real) : Complex)
            ∂harperTwoHeightCoin p hp t s) =
          (((∫ b, X b ^ (2 : Nat)
              ∂harperTwoHeightCoin p hp t s) : Real) : Complex) :=
      integral_ofReal
    rw [hcast]
    rfl
  have hquad :
      (∫ b, Q b ∂harperTwoHeightCoin p hp t s) =
        1 - ((harperTwoHeightProjectedPrimeVariance p hp t s v w / 2 :
          Real) : Complex) := by
    have hone : (∫ _b : Bool, (1 : Complex)
        ∂harperTwoHeightCoin p hp t s) = 1 := by
      rw [integral_const, probReal_univ]
      exact one_smul Real (1 : Complex)
    have hdiv :
        (∫ b, Z b ^ (2 : Nat) / 2
            ∂harperTwoHeightCoin p hp t s) =
          -((harperTwoHeightProjectedPrimeVariance p hp t s v w : Real) :
            Complex) / 2 := by
      calc
        (∫ b, Z b ^ (2 : Nat) / 2
            ∂harperTwoHeightCoin p hp t s) =
            (∫ b, Z b ^ (2 : Nat)
              ∂harperTwoHeightCoin p hp t s) / 2 :=
          integral_div 2 _
        _ = -((harperTwoHeightProjectedPrimeVariance p hp t s v w : Real) :
              Complex) / 2 := by rw [hsecondZ]
    dsimp only [Q]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      hone, hmeanZ, hdiv]
    push_cast
    ring
  let R : Bool → Complex := fun b ↦ Complex.exp (Z b) - Q b
  have hidentity :
      harperTwoHeightProjectedPrimeCharacteristic p hp t s v w -
          (1 - ((harperTwoHeightProjectedPrimeVariance p hp t s v w / 2 :
            Real) : Complex)) =
        ∫ b, R b ∂harperTwoHeightCoin p hp t s := by
    rw [← hquad]
    unfold harperTwoHeightProjectedPrimeCharacteristic
    change (∫ b, Complex.exp (Z b) ∂harperTwoHeightCoin p hp t s) -
        ∫ b, Q b ∂harperTwoHeightCoin p hp t s = _
    exact (integral_sub Integrable.of_finite Integrable.of_finite).symm
  rw [hidentity]
  calc
    ‖∫ b, R b ∂harperTwoHeightCoin p hp t s‖ ≤
        ∫ b, ‖R b‖ ∂harperTwoHeightCoin p hp t s :=
      norm_integral_le_integral_norm R
    _ ≤ ∫ _b : Bool, B ^ (3 : Nat)
        ∂harperTwoHeightCoin p hp t s := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro b
      simpa only [R] using hTaylor b
    _ = B ^ (3 : Nat) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]




noncomputable def harperTwoHeightProjectedPrimeBlockSum
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) (eta : Problem520.HarperPrimeCube y) : Real :=
  ∑ p ∈ S, harperTwoHeightProjectedPrimeIncrement p.1 t s v w (eta p)



noncomputable def harperTwoHeightProjectedCubeCharacteristic
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) : Complex :=
  ∫ eta, Complex.exp
      (((harperTwoHeightProjectedPrimeBlockSum y S t s v w eta : Real) :
        Complex) * Complex.I)
    ∂harperTwoHeightCubeLaw y t s



theorem integral_harperTwoHeightCube_eval_complex
    (y : Nat) (t s : Real) (p : Problem520.HarperPrimeIndex y)
    (g : Bool → Complex) :
    (∫ eta, g (eta p) ∂harperTwoHeightCubeLaw y t s) =
      ∫ b, g b ∂harperTwoHeightCoin p.1
        (Nat.prime_of_mem_primesBelow p.property) t s := by
  have hmp := measurePreserving_harperTwoHeightCube_eval y t s p
  calc
    (∫ eta, g (eta p) ∂harperTwoHeightCubeLaw y t s) =
        ∫ b, g b ∂Measure.map
          (fun eta : Problem520.HarperPrimeCube y ↦ eta p)
          (harperTwoHeightCubeLaw y t s) := by
      symm
      exact integral_map hmp.measurable.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ b, g b ∂harperTwoHeightCoin p.1
          (Nat.prime_of_mem_primesBelow p.property) t s := by
      rw [hmp.map_eq]

noncomputable def harperTwoHeightProjectedBlockCharacteristic
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) : Complex :=
  ∏ p ∈ S, harperTwoHeightProjectedPrimeCharacteristic p.1
    (Nat.prime_of_mem_primesBelow p.property) t s v w



theorem harperTwoHeightProjectedCubeCharacteristic_eq_block
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    harperTwoHeightProjectedCubeCharacteristic y S t s v w =
      harperTwoHeightProjectedBlockCharacteristic y S t s v w := by
  let coord : S → Problem520.HarperPrimeCube y → Bool :=
    fun p eta ↦ eta p.1
  let g : (p : S) → Bool → Complex := fun p b ↦
    Complex.exp
      (((harperTwoHeightProjectedPrimeIncrement p.1.1 t s v w b : Real) :
        Complex) * Complex.I)
  have hcoord : iIndepFun coord (harperTwoHeightCubeLaw y t s) := by
    exact iIndepFun.precomp Subtype.val_injective
      (iIndepFun_harperTwoHeightCube_coordinates y t s)
  have hfunctions : iIndepFun
      (fun p : S ↦ g p ∘ coord p) (harperTwoHeightCubeLaw y t s) :=
    hcoord.comp g (fun _ ↦ measurable_of_finite _)
  have hprod := hfunctions.integral_fun_prod_eq_prod_integral
    (fun p ↦ (measurable_of_finite (g p ∘ coord p)).aestronglyMeasurable)
  calc
    harperTwoHeightProjectedCubeCharacteristic y S t s v w =
        ∫ eta, ∏ p ∈ S, Complex.exp
          (((harperTwoHeightProjectedPrimeIncrement p.1 t s v w (eta p) :
            Real) : Complex) * Complex.I)
          ∂harperTwoHeightCubeLaw y t s := by
      unfold harperTwoHeightProjectedCubeCharacteristic
        harperTwoHeightProjectedPrimeBlockSum
      apply integral_congr_ae
      exact ae_of_all _ fun eta ↦ by
        change
          Complex.exp
              (((∑ p ∈ S,
                harperTwoHeightProjectedPrimeIncrement p.1 t s v w
                  (eta p) : Real) : Complex) * Complex.I) =
            ∏ p ∈ S, Complex.exp
              (((harperTwoHeightProjectedPrimeIncrement p.1 t s v w
                (eta p) : Real) : Complex) * Complex.I)
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.sum_mul]
    _ = ∫ eta, ∏ p : S, Complex.exp
          (((harperTwoHeightProjectedPrimeIncrement p.1.1 t s v w
            (eta p.1) : Real) : Complex) * Complex.I)
          ∂harperTwoHeightCubeLaw y t s := by
      congr 1
      funext eta
      exact (Finset.prod_coe_sort S (fun p ↦ Complex.exp
        (((harperTwoHeightProjectedPrimeIncrement p.1 t s v w (eta p) :
          Real) : Complex) * Complex.I))).symm
    _ = ∏ p : S, ∫ eta, Complex.exp
          (((harperTwoHeightProjectedPrimeIncrement p.1.1 t s v w
            (eta p.1) : Real) : Complex) * Complex.I)
          ∂harperTwoHeightCubeLaw y t s := by
      simpa only [g, coord, Function.comp_apply] using hprod
    _ = ∏ p : S, harperTwoHeightProjectedPrimeCharacteristic p.1.1
          (Nat.prime_of_mem_primesBelow p.1.property) t s v w := by
      apply Finset.prod_congr rfl
      intro p hpS
      exact integral_harperTwoHeightCube_eval_complex y t s p.1
        (fun b ↦ Complex.exp
          (((harperTwoHeightProjectedPrimeIncrement p.1.1 t s v w b :
            Real) : Complex) * Complex.I))
    _ = harperTwoHeightProjectedBlockCharacteristic y S t s v w := by
      unfold harperTwoHeightProjectedBlockCharacteristic
      exact Finset.prod_coe_sort S (fun p ↦
        harperTwoHeightProjectedPrimeCharacteristic p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w)

noncomputable def harperTwoHeightProjectedBlockVariance
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) : Real :=
  ∑ p ∈ S, harperTwoHeightProjectedPrimeVariance p.1
    (Nat.prime_of_mem_primesBelow p.property) t s v w

theorem harperTwoHeightProjectedBlockVariance_nonneg
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    0 ≤ harperTwoHeightProjectedBlockVariance y S t s v w := by
  unfold harperTwoHeightProjectedBlockVariance
  exact Finset.sum_nonneg fun p hpS ↦
    harperTwoHeightProjectedPrimeVariance_nonneg p.1
      (Nat.prime_of_mem_primesBelow p.property) t s v w




theorem norm_harperTwoHeightProjectedBlockCharacteristic_sub_gaussian_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real)
    (hsmall : ∀ p ∈ S,
      2 * (|v| + |w|) * (Real.sqrt (p.1 : Real))⁻¹ ≤ 1)
    (hquad : ∀ p ∈ S,
      harperTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w / 2 ≤
        1 / 2) :
    ‖harperTwoHeightProjectedBlockCharacteristic y S t s v w -
        Complex.exp
          (-((harperTwoHeightProjectedBlockVariance y S t s v w / 2 :
            Real) : Complex))‖ ≤
      (∑ p ∈ S,
        (2 * (|v| + |w|) *
          (Real.sqrt (p.1 : Real))⁻¹) ^ (3 : Nat)) +
      ∑ p ∈ S,
        (harperTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w / 2) ^
            (2 : Nat) := by
  let phi : Problem520.HarperPrimeIndex y → Complex := fun p ↦
    harperTwoHeightProjectedPrimeCharacteristic p.1
      (Nat.prime_of_mem_primesBelow p.property) t s v w
  let q : Problem520.HarperPrimeIndex y → Real := fun p ↦
    harperTwoHeightProjectedPrimeVariance p.1
      (Nat.prime_of_mem_primesBelow p.property) t s v w / 2
  let linear : Problem520.HarperPrimeIndex y → Complex := fun p ↦
    1 - (q p : Complex)
  let gaussian : Problem520.HarperPrimeIndex y → Complex := fun p ↦
    Complex.exp (-(q p : Complex))
  have hphi : ∀ p ∈ S, ‖phi p‖ ≤ 1 := by
    intro p hpS
    exact norm_harperTwoHeightProjectedPrimeCharacteristic_le_one p.1
      (Nat.prime_of_mem_primesBelow p.property) t s v w
  have hqNonneg : ∀ p, 0 ≤ q p := by
    intro p
    exact div_nonneg
      (harperTwoHeightProjectedPrimeVariance_nonneg p.1
        (Nat.prime_of_mem_primesBelow p.property) t s v w)
      (by norm_num)
  have hlinear : ∀ p ∈ S, ‖linear p‖ ≤ 1 := by
    intro p hpS
    have hqle : q p ≤ 1 := (hquad p hpS).trans (by norm_num)
    change ‖(1 : Complex) - (q p : Complex)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hqle)]
    linarith [hqNonneg p]
  have hgaussian : ∀ p ∈ S, ‖gaussian p‖ ≤ 1 := by
    intro p hpS
    change ‖Complex.exp (-(q p : Complex))‖ ≤ 1
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hqNonneg p))
  have hfirst := Problem520.norm_prod_sub_prod_le_sum_norm_sub
    S phi linear hphi hlinear
  have hsecond := Problem520.norm_prod_sub_prod_le_sum_norm_sub
    S linear gaussian hlinear hgaussian
  have hfirstBound :
      ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, linear p‖ ≤
        ∑ p ∈ S,
          (2 * (|v| + |w|) *
            (Real.sqrt (p.1 : Real))⁻¹) ^ (3 : Nat) := by
    exact hfirst.trans (Finset.sum_le_sum fun p hpS ↦ by
      simpa only [phi, linear, q] using
        norm_harperTwoHeightProjectedPrimeCharacteristic_sub_quadratic_le
          (Nat.prime_of_mem_primesBelow p.property) t s v w
          (hsmall p hpS))
  have hsecondBound :
      ‖(∏ p ∈ S, linear p) - ∏ p ∈ S, gaussian p‖ ≤
        ∑ p ∈ S, (q p) ^ (2 : Nat) := by
    exact hsecond.trans (Finset.sum_le_sum fun p hpS ↦ by
      simpa only [linear, gaussian] using
        Problem520.norm_one_sub_sub_exp_neg_le_sq
          (hqNonneg p) ((hquad p hpS).trans (by norm_num)))
  have hprodGaussian :
      (∏ p ∈ S, gaussian p) =
        Complex.exp
          (-((harperTwoHeightProjectedBlockVariance y S t s v w / 2 :
            Real) : Complex)) := by
    rw [← Complex.exp_sum]
    congr 1
    unfold harperTwoHeightProjectedBlockVariance
    dsimp only [gaussian, q]
    push_cast
    rw [Finset.sum_neg_distrib, Finset.sum_div]
  change
    ‖(∏ p ∈ S, phi p) -
        Complex.exp
          (-((harperTwoHeightProjectedBlockVariance y S t s v w / 2 :
            Real) : Complex))‖ ≤ _
  rw [← hprodGaussian]
  calc
    ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, gaussian p‖ ≤
        ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, linear p‖ +
          ‖(∏ p ∈ S, linear p) - ∏ p ∈ S, gaussian p‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ p ∈ S,
          (2 * (|v| + |w|) *
            (Real.sqrt (p.1 : Real))⁻¹) ^ (3 : Nat)) +
        ∑ p ∈ S, (q p) ^ (2 : Nat) :=
      (add_le_add) hfirstBound hsecondBound
    _ = _ := by rfl


theorem norm_harperTwoHeightProjectedCubeCharacteristic_sub_gaussian_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real)
    (hsmall : ∀ p ∈ S,
      2 * (|v| + |w|) * (Real.sqrt (p.1 : Real))⁻¹ ≤ 1)
    (hquad : ∀ p ∈ S,
      harperTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w / 2 ≤
        1 / 2) :
    ‖harperTwoHeightProjectedCubeCharacteristic y S t s v w -
        Complex.exp
          (-((harperTwoHeightProjectedBlockVariance y S t s v w / 2 :
            Real) : Complex))‖ ≤
      (∑ p ∈ S,
        (2 * (|v| + |w|) *
          (Real.sqrt (p.1 : Real))⁻¹) ^ (3 : Nat)) +
      ∑ p ∈ S,
        (harperTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w / 2) ^
            (2 : Nat) := by
  rw [harperTwoHeightProjectedCubeCharacteristic_eq_block]
  exact norm_harperTwoHeightProjectedBlockCharacteristic_sub_gaussian_le
    y S t s v w hsmall hquad






theorem norm_harperTwoHeightScheduledProjectedCubeCharacteristic_sub_gaussian_le
    (y j : Nat) (t s v w : Real)
    (hfrequency :
      2 * (|v| + |w|) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real)) :
    ‖harperTwoHeightProjectedCubeCharacteristic y
          (Problem520.harperScheduledPrimeBlock y j) t s v w -
        Complex.exp
          (-((harperTwoHeightProjectedBlockVariance y
            (Problem520.harperScheduledPrimeBlock y j) t s v w / 2 :
              Real) : Complex))‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (16 * (|v| + |w|) ^ (3 : Nat) +
          2 * (|v| + |w|) ^ (4 : Nat)) := by
  let S := Problem520.harperScheduledPrimeBlock y j
  let R : Real := |v| + |w|
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hsmall : ∀ p ∈ S,
      2 * R * (Real.sqrt (p.1 : Real))⁻¹ ≤ 1 := by
    intro p hpS
    have hpPos : (0 : Real) < p.1 := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow p.property).pos
    have hsqrtPos : 0 < Real.sqrt (p.1 : Real) := Real.sqrt_pos.2 hpPos
    have hpA : (Problem520.harperBlockEndpoint j : Real) ≤ p.1 := by
      exact_mod_cast
        ((Problem520.mem_harperScheduledPrimeBlock p).mp hpS).1.le
    have hsqrtOrder :
        Real.sqrt (Problem520.harperBlockEndpoint j : Real) ≤
          Real.sqrt (p.1 : Real) := Real.sqrt_le_sqrt hpA
    have hnum : 2 * R ≤ Real.sqrt (p.1 : Real) :=
      hfrequency.trans hsqrtOrder
    rw [mul_inv_le_iff₀ hsqrtPos]
    simpa only [one_mul] using hnum
  have hquad : ∀ p ∈ S,
      harperTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w / 2 ≤
        1 / 2 := by
    intro p hpS
    let B : Real := 2 * R * (Real.sqrt (p.1 : Real))⁻¹
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hB1 : B ≤ 1 := hsmall p hpS
    have hvar := harperTwoHeightProjectedPrimeVariance_le_envelope
      (Nat.prime_of_mem_primesBelow p.property) t s v w
    have hBsq : B ^ (2 : Nat) ≤ 1 := by nlinarith [sq_nonneg (1 - B)]
    have hvarB :
        harperTwoHeightProjectedPrimeVariance p.1
            (Nat.prime_of_mem_primesBelow p.property) t s v w ≤ B ^ (2 : Nat) := by
      simpa only [B, R] using hvar
    nlinarith
  have hbase :=
    norm_harperTwoHeightProjectedCubeCharacteristic_sub_gaussian_le
      y S t s v w
      (by simpa only [R] using hsmall)
      hquad
  have hcubicEq :
      (∑ p ∈ S,
        (2 * R * (Real.sqrt (p.1 : Real))⁻¹) ^ (3 : Nat)) =
        12 * R ^ (3 : Nat) *
          Problem520.harperBlockCubicRemainder y S := by
    unfold Problem520.harperBlockCubicRemainder
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hpS
    ring
  have hquarticPoint : ∀ p ∈ S,
      (harperTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w / 2) ^
          (2 : Nat) ≤
        R ^ (4 : Nat) * (Real.sqrt (p.1 : Real))⁻¹ ^ (3 : Nat) := by
    intro p hpS
    let z : Real := (Real.sqrt (p.1 : Real))⁻¹
    let q : Real := harperTwoHeightProjectedPrimeVariance p.1
      (Nat.prime_of_mem_primesBelow p.property) t s v w / 2
    have hpPrime := Nat.prime_of_mem_primesBelow p.property
    have hp16 : 16 ≤ p.1 :=
      Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpS
    have hpPos : (0 : Real) < p.1 := by exact_mod_cast hpPrime.pos
    have hsqrtPos : 0 < Real.sqrt (p.1 : Real) := Real.sqrt_pos.2 hpPos
    have hz0 : 0 ≤ z := by dsimp only [z]; positivity
    have hsqrtFour : (4 : Real) ≤ Real.sqrt (p.1 : Real) := by
      have h16 : (16 : Real) ≤ p.1 := by exact_mod_cast hp16
      have := Real.sqrt_le_sqrt h16
      norm_num at this ⊢
      exact this
    have hzQuarter : z ≤ (1 / 4 : Real) := by
      dsimp only [z]
      simpa only [one_div] using
        (one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4)
          hsqrtFour)
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      exact div_nonneg
        (harperTwoHeightProjectedPrimeVariance_nonneg p.1 hpPrime
          t s v w) (by norm_num)
    have hvar := harperTwoHeightProjectedPrimeVariance_le_envelope
      hpPrime t s v w
    have hqle : q ≤ 2 * R ^ (2 : Nat) * z ^ (2 : Nat) := by
      dsimp only [q, z, R] at hvar ⊢
      nlinarith
    have hqSq := pow_le_pow_left₀ hq0 hqle 2
    calc
      q ^ (2 : Nat) ≤
          (2 * R ^ (2 : Nat) * z ^ (2 : Nat)) ^ (2 : Nat) := hqSq
      _ = R ^ (4 : Nat) * z ^ (3 : Nat) * (4 * z) := by ring
      _ ≤ R ^ (4 : Nat) * z ^ (3 : Nat) * 1 := by
        gcongr
        nlinarith
      _ = R ^ (4 : Nat) * z ^ (3 : Nat) := by ring
  have hquartic :
      (∑ p ∈ S,
        (harperTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) t s v w / 2) ^
            (2 : Nat)) ≤
        (3 / 2 : Real) * R ^ (4 : Nat) *
          Problem520.harperBlockCubicRemainder y S := by
    calc
      (∑ p ∈ S,
          (harperTwoHeightProjectedPrimeVariance p.1
            (Nat.prime_of_mem_primesBelow p.property) t s v w / 2) ^
              (2 : Nat)) ≤
          ∑ p ∈ S,
            R ^ (4 : Nat) *
              (Real.sqrt (p.1 : Real))⁻¹ ^ (3 : Nat) :=
        Finset.sum_le_sum hquarticPoint
      _ = (3 / 2 : Real) * R ^ (4 : Nat) *
          Problem520.harperBlockCubicRemainder y S := by
        unfold Problem520.harperBlockCubicRemainder
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hpS
        ring
  have hremainder := Problem520.harperBlockCubicRemainder_scheduled_le y j
  change
    ‖harperTwoHeightProjectedCubeCharacteristic y S t s v w -
        Complex.exp
          (-((harperTwoHeightProjectedBlockVariance y S t s v w / 2 :
            Real) : Complex))‖ ≤ _
  calc
    _ ≤ (∑ p ∈ S,
          (2 * R * (Real.sqrt (p.1 : Real))⁻¹) ^ (3 : Nat)) +
        ∑ p ∈ S,
          (harperTwoHeightProjectedPrimeVariance p.1
            (Nat.prime_of_mem_primesBelow p.property) t s v w / 2) ^
              (2 : Nat) := by
      simpa only [R] using hbase
    _ ≤ 12 * R ^ (3 : Nat) *
          Problem520.harperBlockCubicRemainder y S +
        (3 / 2 : Real) * R ^ (4 : Nat) *
          Problem520.harperBlockCubicRemainder y S := by
      rw [hcubicEq]
      gcongr
    _ ≤ 12 * R ^ (3 : Nat) *
          ((4 / 3 : Real) *
            (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹) +
        (3 / 2 : Real) * R ^ (4 : Nat) *
          ((4 / 3 : Real) *
            (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹) := by
      gcongr
    _ = (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (16 * R ^ (3 : Nat) + 2 * R ^ (4 : Nat)) := by ring
    _ = _ := by rfl

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperGaussianLogBallotFence.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

















def harper1144GaussianLogFencePower (m : Nat) : Real :=
  ((m : Real) ^ (3 / 4 : Real))



def harper1144GaussianLogAuxFenceEvent (n : Nat) (K : Real) :
    Set (Fin n -> Real) :=
  {omega | ∀ k : Fin n,
    -K * harper1144GaussianLogFencePower (k.val + 1) <=
      Problem520.harperPathPartialSum omega k}




theorem harper1144GaussianLogTiltLinear_tiltDown
    {n : Nat} (variance : Fin n -> NNReal) (omega : Fin n -> Real) :
    harper1144GaussianLogTiltLinear
        (harper1144GaussianLogTiltDown variance omega) =
      harper1144GaussianLogTiltLinear omega -
        harper1144GaussianLogTiltEnergy variance := by
  unfold harper1144GaussianLogTiltLinear
    harper1144GaussianLogTiltDown harper1144GaussianLogTiltIncrement
    harper1144GaussianLogTiltEnergy
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  ring


def harper1144GaussianLogTiltRateNat (i : Nat) : Real :=
  8 / ((i + 1 : Nat) : Real)

theorem harper1144GaussianLogTiltRate_eq_nat
    {n : Nat} (i : Fin n) :
    harper1144GaussianLogTiltRate i =
      harper1144GaussianLogTiltRateNat i.val := rfl


def harper1144GaussianZeroExtend {n : Nat}
    (omega : Fin n -> Real) (i : Nat) : Real :=
  if hi : i < n then omega ⟨i, hi⟩ else 0


def harper1144GaussianPrefixNat {n : Nat}
    (omega : Fin n -> Real) (m : Nat) : Real :=
  ∑ i ∈ Finset.range m, harper1144GaussianZeroExtend omega i

theorem harper1144GaussianZeroExtend_eq
    {n : Nat} (omega : Fin n -> Real) {i : Nat} (hi : i < n) :
    harper1144GaussianZeroExtend omega i = omega ⟨i, hi⟩ := by
  simp [harper1144GaussianZeroExtend, hi]

theorem harper1144GaussianPrefixNat_eq_sum_fin
    {n : Nat} (omega : Fin n -> Real) :
    harper1144GaussianPrefixNat omega n = ∑ i : Fin n, omega i := by
  unfold harper1144GaussianPrefixNat
  rw [show (∑ i : Fin n, omega i) =
      ∑ i ∈ Finset.range n, harper1144GaussianZeroExtend omega i by
    simpa [harper1144GaussianZeroExtend] using
      (Fin.sum_univ_eq_sum_range
        (fun i : Nat => harper1144GaussianZeroExtend omega i) n)]



theorem harper1144GaussianPrefixNat_eq_partialSum
    {n : Nat} (omega : Fin n -> Real) (k : Fin n) :
    harper1144GaussianPrefixNat omega (k.val + 1) =
      Problem520.harperPathPartialSum omega k := by
  rw [Problem520.harperPathPartialSum_eq_sum_prefix]
  unfold harper1144GaussianPrefixNat
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : Nat => harper1144GaussianZeroExtend omega i) (k.val + 1)]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [harper1144GaussianZeroExtend,
    Problem520.harperPathPrefix]
  split
  · rfl
  · omega


theorem harper1144GaussianLogTiltLinear_eq_by_parts
    {n : Nat} (omega : Fin n -> Real) :
    harper1144GaussianLogTiltLinear omega =
      harper1144GaussianLogTiltRateNat (n - 1) *
          harper1144GaussianPrefixNat omega n +
        ∑ i ∈ Finset.range (n - 1),
          (harper1144GaussianLogTiltRateNat i -
              harper1144GaussianLogTiltRateNat (i + 1)) *
            harper1144GaussianPrefixNat omega (i + 1) := by
  unfold harper1144GaussianLogTiltLinear
  rw [show (∑ i : Fin n, harper1144GaussianLogTiltRate i * omega i) =
      ∑ i ∈ Finset.range n,
        harper1144GaussianLogTiltRateNat i *
          harper1144GaussianZeroExtend omega i by
    simpa [harper1144GaussianLogTiltRate_eq_nat,
      harper1144GaussianZeroExtend] using
      (Fin.sum_univ_eq_sum_range
        (fun i : Nat => harper1144GaussianLogTiltRateNat i *
          harper1144GaussianZeroExtend omega i) n)]
  have hparts := Finset.sum_range_by_parts
    harper1144GaussianLogTiltRateNat
    (harper1144GaussianZeroExtend omega) n
  calc
    (∑ i ∈ Finset.range n,
        harper1144GaussianLogTiltRateNat i *
          harper1144GaussianZeroExtend omega i) =
        harper1144GaussianLogTiltRateNat (n - 1) *
            harper1144GaussianPrefixNat omega n -
          ∑ i ∈ Finset.range (n - 1),
            (harper1144GaussianLogTiltRateNat (i + 1) -
                harper1144GaussianLogTiltRateNat i) *
              harper1144GaussianPrefixNat omega (i + 1) := by
      simpa only [smul_eq_mul, harper1144GaussianPrefixNat] using hparts
    _ = harper1144GaussianLogTiltRateNat (n - 1) *
            harper1144GaussianPrefixNat omega n +
          ∑ i ∈ Finset.range (n - 1),
            (harper1144GaussianLogTiltRateNat i -
                harper1144GaussianLogTiltRateNat (i + 1)) *
              harper1144GaussianPrefixNat omega (i + 1) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      ring


theorem harper1144GaussianLogTiltRateNat_succ_le (i : Nat) :
    harper1144GaussianLogTiltRateNat (i + 1) <=
      harper1144GaussianLogTiltRateNat i := by
  unfold harper1144GaussianLogTiltRateNat
  have hi1 : (0 : Real) < ((i + 1 : Nat) : Real) := by positivity
  have hi2 : (0 : Real) < ((i + 2 : Nat) : Real) := by positivity
  apply (div_le_div_iff_of_pos_left (by norm_num : (0 : Real) < 8) hi2 hi1).mpr
  norm_num

theorem harper1144GaussianLogTiltRateNat_sub_succ_nonneg (i : Nat) :
    0 <= harper1144GaussianLogTiltRateNat i -
      harper1144GaussianLogTiltRateNat (i + 1) :=
  sub_nonneg.mpr (harper1144GaussianLogTiltRateNat_succ_le i)




theorem harper1144GaussianLogFencePower_le_self
    {m : Nat} (hm : 1 <= m) :
    harper1144GaussianLogFencePower m <= (m : Real) := by
  unfold harper1144GaussianLogFencePower
  calc
    (m : Real) ^ (3 / 4 : Real) <= (m : Real) ^ (1 : Real) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast hm
      · norm_num
    _ = (m : Real) := Real.rpow_one _


theorem harper1144GaussianLogTiltRateNat_sub_succ (i : Nat) :
    harper1144GaussianLogTiltRateNat i -
        harper1144GaussianLogTiltRateNat (i + 1) =
      8 / (((i + 1 : Nat) : Real) * ((i + 2 : Nat) : Real)) := by
  unfold harper1144GaussianLogTiltRateNat
  have hi1 : (0 : Real) < ((i + 1 : Nat) : Real) := by positivity
  have hi2 : (0 : Real) < ((i + 2 : Nat) : Real) := by positivity
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp
  ring



def harper1144GaussianLogFencePSeriesTerm (i : Nat) : Real :=
  8 * (((i + 1 : Nat) : Real) ^ (-5 / 4 : Real))

theorem summable_harper1144GaussianLogFencePSeriesTerm :
    Summable harper1144GaussianLogFencePSeriesTerm := by
  unfold harper1144GaussianLogFencePSeriesTerm
  apply Summable.mul_left
  have hbase :=
    Real.summable_nat_rpow.mpr (by norm_num : (-5 / 4 : Real) < -1)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr hbase



theorem harper1144GaussianLogTiltRateDiff_mul_fencePower_le (i : Nat) :
    (harper1144GaussianLogTiltRateNat i -
        harper1144GaussianLogTiltRateNat (i + 1)) *
        harper1144GaussianLogFencePower (i + 1) <=
      harper1144GaussianLogFencePSeriesTerm i := by
  let x : Real := ((i + 1 : Nat) : Real)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x <= ((i + 2 : Nat) : Real) := by
    dsimp [x]
    norm_num
  have hfrac :
      8 / (x * ((i + 2 : Nat) : Real)) <= 8 / (x * x) := by
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hx hx)
    exact mul_le_mul_of_nonneg_left hx1 hx.le
  have hpow : 0 <= x ^ (3 / 4 : Real) := by positivity
  have hrpow : x ^ (3 / 4 : Real) / x ^ 2 =
      x ^ (-5 / 4 : Real) := by
    rw [← Real.rpow_sub_natCast hx.ne' (3 / 4 : Real) 2]
    congr 1
    norm_num
  rw [harper1144GaussianLogTiltRateNat_sub_succ]
  change 8 / (x * ((i + 2 : Nat) : Real)) * x ^ (3 / 4 : Real) <=
    8 * x ^ (-5 / 4 : Real)
  calc
    8 / (x * ((i + 2 : Nat) : Real)) * x ^ (3 / 4 : Real) <=
        8 / (x * x) * x ^ (3 / 4 : Real) :=
      mul_le_mul_of_nonneg_right hfrac hpow
    _ = 8 * (x ^ (3 / 4 : Real) / x ^ 2) := by
      rw [pow_two]
      field_simp
    _ = 8 * x ^ (-5 / 4 : Real) := by rw [hrpow]



def harper1144GaussianLogFenceAbelBudget : Real :=
  8 + ∑' i : Nat, harper1144GaussianLogFencePSeriesTerm i

theorem harper1144GaussianLogFenceAbelBudget_nonneg :
    0 <= harper1144GaussianLogFenceAbelBudget := by
  unfold harper1144GaussianLogFenceAbelBudget
  have hterm : ∀ i, 0 <= harper1144GaussianLogFencePSeriesTerm i := by
    intro i
    unfold harper1144GaussianLogFencePSeriesTerm
    positivity
  exact add_nonneg (by norm_num)
    (tsum_nonneg hterm)



theorem harper1144GaussianLogTiltRateLast_mul_fencePower_le_eight
    {n : Nat} (hn : 0 < n) :
    harper1144GaussianLogTiltRateNat (n - 1) *
        harper1144GaussianLogFencePower n <= 8 := by
  have hpower := harper1144GaussianLogFencePower_le_self
    (Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hrate : 0 <= harper1144GaussianLogTiltRateNat (n - 1) := by
    unfold harper1144GaussianLogTiltRateNat
    positivity
  calc
    harper1144GaussianLogTiltRateNat (n - 1) *
        harper1144GaussianLogFencePower n <=
      harper1144GaussianLogTiltRateNat (n - 1) * (n : Real) :=
        mul_le_mul_of_nonneg_left hpower hrate
    _ = 8 := by
      unfold harper1144GaussianLogTiltRateNat
      have hnR : (n : Real) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show n - 1 + 1 = n by omega]
      field_simp



theorem harper1144GaussianLogTiltLinear_lower_of_auxFence
    {n : Nat} {K : Real} (hK : 0 <= K) (omega : Fin n -> Real)
    (hfence : omega ∈ harper1144GaussianLogAuxFenceEvent n K) :
    -K * harper1144GaussianLogFenceAbelBudget <=
      harper1144GaussianLogTiltLinear omega := by
  by_cases hn : n = 0
  · subst n
    simp only [harper1144GaussianLogTiltLinear, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK)
      harper1144GaussianLogFenceAbelBudget_nonneg
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlastFence :
      -K * harper1144GaussianLogFencePower n <=
        harper1144GaussianPrefixNat omega n := by
    have h := hfence last
    rw [← harper1144GaussianPrefixNat_eq_partialSum omega last] at h
    simpa only [last, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
      using h
  have hlastRate : 0 <= harper1144GaussianLogTiltRateNat (n - 1) := by
    unfold harper1144GaussianLogTiltRateNat
    positivity
  have hlastTerm :
      -K * 8 <=
        harper1144GaussianLogTiltRateNat (n - 1) *
          harper1144GaussianPrefixNat omega n := by
    calc
      -K * 8 <= -K *
          (harper1144GaussianLogTiltRateNat (n - 1) *
            harper1144GaussianLogFencePower n) := by
        exact mul_le_mul_of_nonpos_left
          (harper1144GaussianLogTiltRateLast_mul_fencePower_le_eight hnpos)
          (neg_nonpos.mpr hK)
      _ = harper1144GaussianLogTiltRateNat (n - 1) *
          (-K * harper1144GaussianLogFencePower n) := by ring
      _ <= harper1144GaussianLogTiltRateNat (n - 1) *
          harper1144GaussianPrefixNat omega n :=
        mul_le_mul_of_nonneg_left hlastFence hlastRate
  have hprefixTerm : ∀ i ∈ Finset.range (n - 1),
      -K * harper1144GaussianLogFencePSeriesTerm i <=
        (harper1144GaussianLogTiltRateNat i -
            harper1144GaussianLogTiltRateNat (i + 1)) *
          harper1144GaussianPrefixNat omega (i + 1) := by
    intro i hi
    have hin : i < n := by
      have : i < n - 1 := Finset.mem_range.mp hi
      omega
    let k : Fin n := ⟨i, hin⟩
    have hprefix :
        -K * harper1144GaussianLogFencePower (i + 1) <=
          harper1144GaussianPrefixNat omega (i + 1) := by
      have h := hfence k
      rw [← harper1144GaussianPrefixNat_eq_partialSum omega k] at h
      simpa only [k] using h
    have hdiff : 0 <= harper1144GaussianLogTiltRateNat i -
        harper1144GaussianLogTiltRateNat (i + 1) :=
      harper1144GaussianLogTiltRateNat_sub_succ_nonneg i
    calc
      -K * harper1144GaussianLogFencePSeriesTerm i <=
          -K * ((harper1144GaussianLogTiltRateNat i -
              harper1144GaussianLogTiltRateNat (i + 1)) *
            harper1144GaussianLogFencePower (i + 1)) := by
        exact mul_le_mul_of_nonpos_left
          (harper1144GaussianLogTiltRateDiff_mul_fencePower_le i)
          (neg_nonpos.mpr hK)
      _ = (harper1144GaussianLogTiltRateNat i -
              harper1144GaussianLogTiltRateNat (i + 1)) *
            (-K * harper1144GaussianLogFencePower (i + 1)) := by ring
      _ <= (harper1144GaussianLogTiltRateNat i -
              harper1144GaussianLogTiltRateNat (i + 1)) *
            harper1144GaussianPrefixNat omega (i + 1) :=
        mul_le_mul_of_nonneg_left hprefix hdiff
  have hsumTerms :
      -K * (∑ i ∈ Finset.range (n - 1),
          harper1144GaussianLogFencePSeriesTerm i) <=
        ∑ i ∈ Finset.range (n - 1),
          (harper1144GaussianLogTiltRateNat i -
              harper1144GaussianLogTiltRateNat (i + 1)) *
            harper1144GaussianPrefixNat omega (i + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hprefixTerm
  have hfiniteTsum :
      (∑ i ∈ Finset.range (n - 1),
          harper1144GaussianLogFencePSeriesTerm i) <=
        ∑' i : Nat, harper1144GaussianLogFencePSeriesTerm i := by
    exact summable_harper1144GaussianLogFencePSeriesTerm.sum_le_tsum
      (Finset.range (n - 1)) (fun i _hi => by
        unfold harper1144GaussianLogFencePSeriesTerm
        positivity)
  rw [harper1144GaussianLogTiltLinear_eq_by_parts]
  unfold harper1144GaussianLogFenceAbelBudget
  calc
    -K * (8 + ∑' i : Nat, harper1144GaussianLogFencePSeriesTerm i) =
        -K * 8 + -K *
          (∑' i : Nat, harper1144GaussianLogFencePSeriesTerm i) := by ring
    _ <= -K * 8 + -K *
          (∑ i ∈ Finset.range (n - 1),
            harper1144GaussianLogFencePSeriesTerm i) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonpos_left hfiniteTsum (neg_nonpos.mpr hK))
    _ <= harper1144GaussianLogTiltRateNat (n - 1) *
          harper1144GaussianPrefixNat omega n +
        ∑ i ∈ Finset.range (n - 1),
          (harper1144GaussianLogTiltRateNat i -
              harper1144GaussianLogTiltRateNat (i + 1)) *
            harper1144GaussianPrefixNat omega (i + 1) :=
      (add_le_add) hlastTerm hsumTerms



theorem harper1144GaussianLogTiltIncrement_le_four_div
    {n : Nat} (variance : Fin n -> NNReal)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) (i : Fin n) :
    harper1144GaussianLogTiltIncrement variance i <=
      4 / ((i.val + 1 : Nat) : Real) := by
  have hden : (0 : Real) < ((i.val + 1 : Nat) : Real) := by positivity
  have hv : (variance i : Real) <= (1 / 2 : Real) := by
    exact_mod_cast hupper i
  unfold harper1144GaussianLogTiltIncrement
    harper1144GaussianLogTiltRate
  calc
    8 / ((i.val + 1 : Nat) : Real) * (variance i : Real) <=
        8 / ((i.val + 1 : Nat) : Real) * (1 / 2 : Real) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 4 / ((i.val + 1 : Nat) : Real) := by
      field_simp
      ring



theorem harper1144GaussianLogTiltCumulative_le_four_mul
    {n : Nat} (variance : Fin n -> NNReal)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) (k : Fin n) :
    harper1144GaussianLogTiltCumulative variance k <=
      4 * ((k.val + 1 : Nat) : Real) := by
  have hterm : ∀ i : Fin n,
      harper1144GaussianLogTiltIncrement variance i <= 4 := by
    intro i
    have hdiv := harper1144GaussianLogTiltIncrement_le_four_div
      variance hupper i
    have hden : (1 : Real) <= ((i.val + 1 : Nat) : Real) := by norm_num
    have hfour : 4 / ((i.val + 1 : Nat) : Real) <= (4 : Real) := by
      apply (div_le_iff₀ (by positivity :
        (0 : Real) < ((i.val + 1 : Nat) : Real))).mpr
      nlinarith
    exact hdiv.trans hfour
  unfold harper1144GaussianLogTiltCumulative
  calc
    (∑ i ∈ Finset.Iic k,
        harper1144GaussianLogTiltIncrement variance i) <=
        ∑ _i ∈ Finset.Iic k, (4 : Real) :=
      Finset.sum_le_sum fun i _hi => hterm i
    _ = 4 * ((k.val + 1 : Nat) : Real) := by
      simp [Finset.sum_const, mul_comm]



def harper1144GaussianLogFenceCertificateBudget : Real :=
  16 * harper1144GaussianLogFenceAbelBudget + 32




theorem flat_inter_auxFence_subset_logTiltCertificate
    {n : Nat} (variance : Fin n -> NNReal)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) ∩
        harper1144GaussianLogAuxFenceEvent n 16 ⊆
      harper1144GaussianLogTiltCertificateEvent variance
        harper1144GaussianLogFenceCertificateBudget := by
  intro omega homega
  refine ⟨homega.1, ?_, ?_⟩
  · intro k
    have hfence := homega.2 k
    have hpower := harper1144GaussianLogFencePower_le_self
      (m := k.val + 1) (by omega)
    have hlinearFence :
        -16 * ((k.val + 1 : Nat) : Real) <=
          Problem520.harperPathPartialSum omega k := by
      exact (mul_le_mul_of_nonpos_left hpower (by norm_num :
        (-16 : Real) <= 0)).trans hfence
    have hcumulative :=
      harper1144GaussianLogTiltCumulative_le_four_mul
        variance hupper k
    rw [harperPathPartialSum_harper1144GaussianLogTiltDown]
    linarith
  · have hlinear := harper1144GaussianLogTiltLinear_lower_of_auxFence
      (K := (16 : Real)) (by norm_num) omega homega.2
    have henergy :=
      sum_harper1144GaussianLogTiltRate_sq_mul_variance_le
        variance hupper
    change harper1144GaussianLogTiltEnergy variance <= 64 at henergy
    rw [harper1144GaussianLogTiltLinear_tiltDown]
    unfold harper1144GaussianLogFenceCertificateBudget
    linarith




theorem pi_gaussianReal_flat_inter_auxFence_le_exp_mul_core
    {n : Nat} (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
        (Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) ∩
          harper1144GaussianLogAuxFenceEvent n 16) <=
      ENNReal.ofReal
          (Real.exp harper1144GaussianLogFenceCertificateBudget) *
        Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
          (harper1144GaussianLogBallotCoreEvent n) := by
  exact (measure_mono
      (flat_inter_auxFence_subset_logTiltCertificate variance hupper)).trans
    (pi_gaussianReal_logTiltCertificate_le_exp_mul_core variance hlower
      harper1144GaussianLogFenceCertificateBudget)


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperOverlapShell.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section



















def harper1144OverlapShell (r : Nat) : Set (Real × Real) :=
  harperNearDiagonalStrip (((2 : Real) ^ r)⁻¹) \
    harperNearDiagonalStrip (((2 : Real) ^ (r + 1))⁻¹)

theorem measurableSet_harper1144OverlapShell (r : Nat) :
    MeasurableSet (harper1144OverlapShell r) := by
  exact (measurableSet_harperNearDiagonalStrip _).diff
    (measurableSet_harperNearDiagonalStrip _)

theorem mem_harper1144OverlapShell_iff
    {r : Nat} {ts : Real × Real} :
    ts ∈ harper1144OverlapShell r ↔
      (((2 : Real) ^ (r + 1))⁻¹ < |ts.1 - ts.2| ∧
        |ts.1 - ts.2| ≤ ((2 : Real) ^ r)⁻¹) := by
  simp only [harper1144OverlapShell, harperNearDiagonalStrip,
    Set.mem_diff, Set.mem_setOf_eq, not_le]
  tauto

theorem harper1144OverlapShell_subset_nearDiagonal (r : Nat) :
    harper1144OverlapShell r ⊆
      harperNearDiagonalStrip (((2 : Real) ^ r)⁻¹) :=
  diff_subset



theorem exists_mem_harper1144OverlapShell_of_mem_terminalZero_diff_terminal
    {n : Nat} {ts : Real × Real}
    (hts : ts ∈ harperTerminalNearDiagonalStrip 0 \
      harperTerminalNearDiagonalStrip n) :
    ∃ r < n, ts ∈ harper1144OverlapShell r := by
  induction n with
  | zero =>
      exact False.elim (hts.2 hts.1)
  | succ n ih =>
      by_cases hn : ts ∈ harperTerminalNearDiagonalStrip n
      · refine ⟨n, Nat.lt_succ_self n, ?_⟩
        exact ⟨hn, hts.2⟩
      · obtain ⟨r, hr, hrs⟩ := ih ⟨hts.1, hn⟩
        exact ⟨r, hr.trans (Nat.lt_succ_self n), hrs⟩



theorem harperLowerVerticalBand_pair_terminal_or_overlapShell
    (n : Nat) {ts : Real × Real}
    (hts : ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand) :
    ts ∈ harperTerminalNearDiagonalStrip n ∨
      ∃ r < n, ts ∈ harper1144OverlapShell r := by
  by_cases hterminal : ts ∈ harperTerminalNearDiagonalStrip n
  · exact Or.inl hterminal
  · right
    apply exists_mem_harper1144OverlapShell_of_mem_terminalZero_diff_terminal
    refine ⟨?_, hterminal⟩
    unfold harperTerminalNearDiagonalStrip harperNearDiagonalStrip
    simp only [Set.mem_setOf_eq, Nat.cast_ofNat, pow_zero, inv_one]
    rw [abs_le]
    rcases hts with ⟨⟨htLower, htUpper⟩, hsLower, hsUpper⟩
    constructor <;> linarith


theorem measureReal_harper1144OverlapShell_le (r : Nat) :
    ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)).real
          (harper1144OverlapShell r) ≤
      (1 / 3 : Real) * (((2 : Real) ^ r)⁻¹) := by
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hnearFinite :
      (nu.prod nu) (harperNearDiagonalStrip (((2 : Real) ^ r)⁻¹)) ≠ ∞ :=
    measure_ne_top _ _
  have hmono := measureReal_mono
    (μ := nu.prod nu)
    (harper1144OverlapShell_subset_nearDiagonal r) hnearFinite
  exact hmono.trans
    (by
      simpa only [nu, harperTerminalNearDiagonalStrip] using
        measureReal_harperTerminalNearDiagonalStrip_le r)


noncomputable def harper1144OverlapShellWeight (n r : Nat) : Real :=
  ((((r + 1 : Nat) : Real) ^ (2 : Nat)) *
    ((n - r + 1 : Nat) : Real))⁻¹

theorem harper1144OverlapShellWeight_nonneg (n r : Nat) :
    0 ≤ harper1144OverlapShellWeight n r := by
  unfold harper1144OverlapShellWeight
  positivity


theorem harper1144OverlapShellWeight_eq
    {n r : Nat} (hr : r < n) :
    harper1144OverlapShellWeight n r =
      (((n + 2 : Nat) : Real))⁻¹ *
          ((((r + 1 : Nat) : Real) ^ (2 : Nat))⁻¹) +
        (((n + 2 : Nat) : Real) ^ (2 : Nat))⁻¹ *
          ((((r + 1 : Nat) : Real))⁻¹ +
            (((n - r + 1 : Nat) : Real))⁻¹) := by
  have ha : (0 : Real) < ((r + 1 : Nat) : Real) := by positivity
  have hb : (0 : Real) < ((n - r + 1 : Nat) : Real) := by positivity
  have hN : (0 : Real) < ((n + 2 : Nat) : Real) := by positivity
  have hadd : ((r + 1 : Nat) : Real) + ((n - r + 1 : Nat) : Real) =
      ((n + 2 : Nat) : Real) := by
    norm_num only [Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_sub (Nat.le_of_lt hr)]
    ring
  unfold harper1144OverlapShellWeight
  field_simp
  nlinarith


private theorem overlapShell_harmonic_term_le_two
    {n r : Nat} (hr : r < n) :
    (((r + 1 : Nat) : Real))⁻¹ +
        (((n - r + 1 : Nat) : Real))⁻¹ ≤ 2 := by
  have ha : (1 : Real) ≤ ((r + 1 : Nat) : Real) := by
    exact_mod_cast (show 1 ≤ r + 1 by omega)
  have hb : (1 : Real) ≤ ((n - r + 1 : Nat) : Real) := by
    exact_mod_cast (show 1 ≤ n - r + 1 by omega)
  have haInv : (((r + 1 : Nat) : Real))⁻¹ ≤ 1 := by
    simpa using (inv_le_one₀ (by positivity) |>.2 ha)
  have hbInv : (((n - r + 1 : Nat) : Real))⁻¹ ≤ 1 := by
    simpa using (inv_le_one₀ (by positivity) |>.2 hb)
  linarith



theorem sum_harper1144OverlapShellWeight_le
    (n : Nat) (hn : 0 < n) :
    (∑ r ∈ Finset.range n, harper1144OverlapShellWeight n r) ≤
      4 * (n : Real)⁻¹ := by
  have hdecomp :
      (∑ r ∈ Finset.range n, harper1144OverlapShellWeight n r) =
        (((n + 2 : Nat) : Real))⁻¹ *
            (∑ r ∈ Finset.range n,
              ((((r + 1 : Nat) : Real) ^ (2 : Nat))⁻¹)) +
          (((n + 2 : Nat) : Real) ^ (2 : Nat))⁻¹ *
            (∑ r ∈ Finset.range n,
              ((((r + 1 : Nat) : Real))⁻¹ +
                (((n - r + 1 : Nat) : Real))⁻¹)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    exact harper1144OverlapShellWeight_eq (Finset.mem_range.mp hr)
  have hsquare :
      (∑ r ∈ Finset.range n,
        ((((r + 1 : Nat) : Real) ^ (2 : Nat))⁻¹)) ≤ 2 :=
    Problem520.sum_range_inv_nat_succ_sq_le_two n
  have hharmonic :
      (∑ r ∈ Finset.range n,
        ((((r + 1 : Nat) : Real))⁻¹ +
          (((n - r + 1 : Nat) : Real))⁻¹)) ≤ 2 * n := by
    calc
      _ ≤ ∑ _r ∈ Finset.range n, (2 : Real) := by
        apply Finset.sum_le_sum
        intro r hr
        exact overlapShell_harmonic_term_le_two (Finset.mem_range.mp hr)
      _ = 2 * n := by simp [mul_comm]
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hN : (n : Real) ≤ ((n + 2 : Nat) : Real) := by norm_num
  have hNpos : (0 : Real) < ((n + 2 : Nat) : Real) := by positivity
  have hinvN : (((n + 2 : Nat) : Real))⁻¹ ≤ (n : Real)⁻¹ :=
    (inv_le_inv₀ hNpos hnR).2 hN
  have hinvNSq : (((n + 2 : Nat) : Real) ^ (2 : Nat))⁻¹ ≤
      ((n : Real) ^ (2 : Nat))⁻¹ := by
    exact (inv_le_inv₀ (sq_pos_of_pos hNpos) (sq_pos_of_pos hnR)).2
      (pow_le_pow_left₀ hnR.le hN 2)
  rw [hdecomp]
  calc
    _ ≤ (((n + 2 : Nat) : Real))⁻¹ * 2 +
        (((n + 2 : Nat) : Real) ^ (2 : Nat))⁻¹ * (2 * n) := by
      gcongr
    _ ≤ (n : Real)⁻¹ * 2 +
        ((n : Real) ^ (2 : Nat))⁻¹ * (2 * n) := by
      gcongr
    _ = 4 * (n : Real)⁻¹ := by
      field_simp
      ring






def Harper1144TwoHeightOverlapShellStatement : Prop :=
  ∃ C > 0, ∃ J : Nat, ∀ n : Nat, 0 < n →
    let start := harperTerminalGuardStart J n
    let y := Problem520.harperBlockEndpoint (start + n)
    ∀ r < n,
      (∫ ts in harper1144OverlapShell r,
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harper1144LogBallotCubeEvent y start n ts.1 ∩
                harper1144LogBallotCubeEvent y start n ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
        C * harper1144OverlapShellWeight n r




theorem sum_harper1144OverlapShell_integrals_le_of_bound
    (n : Nat) (hn : 0 < n) (C : Real) (hC : 0 ≤ C)
    (f : Real × Real → Real)
    (hlocal : ∀ r < n,
      (∫ ts in harper1144OverlapShell r, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
        C * harper1144OverlapShellWeight n r) :
    (∑ r ∈ Finset.range n,
      ∫ ts in harper1144OverlapShell r, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
      4 * C * (n : Real)⁻¹ := by
  calc
    _ ≤ ∑ r ∈ Finset.range n,
        C * harper1144OverlapShellWeight n r := by
      apply Finset.sum_le_sum
      intro r hr
      exact hlocal r (Finset.mem_range.mp hr)
    _ = C * (∑ r ∈ Finset.range n,
        harper1144OverlapShellWeight n r) := by
      rw [Finset.mul_sum]
    _ ≤ C * (4 * (n : Real)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (sum_harper1144OverlapShellWeight_le n hn) hC
    _ = 4 * C * (n : Real)⁻¹ := by ring

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperGaussianFenceTail.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section














theorem affine_le_exp_of_le_neg
    {a c t z : Real} (ha : 0 <= a) (hc : 0 <= c) (ht : 0 < t)
    (hz : z <= -a) :
    c - z <= (c + a + 1 / t) * Real.exp (-t * (z + a)) := by
  let y : Real := -z - a
  have hy : 0 <= y := by
    dsimp only [y]
    linarith
  have hty : 0 <= t * y := mul_nonneg ht.le hy
  have hone : 1 <= Real.exp (t * y) := Real.one_le_exp hty
  have hlinear : y <= (1 / t) * Real.exp (t * y) := by
    have hbasic : t * y <= Real.exp (t * y) := by
      calc
        t * y <= t * y + 1 := by norm_num
        _ <= Real.exp (t * y) := Real.add_one_le_exp (t * y)
    rw [one_div, mul_comm]
    exact (le_mul_inv_iff₀ ht).mpr (by simpa only [mul_comm] using hbasic)
  have hconst : c + a <= (c + a) * Real.exp (t * y) := by
    nlinarith [add_nonneg hc ha]
  have hsum : c + a + y <=
      (c + a + 1 / t) * Real.exp (t * y) := by
    calc
      c + a + y <=
          (c + a) * Real.exp (t * y) +
            (1 / t) * Real.exp (t * y) := add_le_add hconst hlinear
      _ = (c + a + 1 / t) * Real.exp (t * y) := by ring
  have hleft : c - z = c + a + y := by
    dsimp only [y]
    ring
  have hexp : -t * (z + a) = t * y := by
    dsimp only [y]
    ring
  simpa only [hleft, hexp] using hsum



theorem integral_Iic_gaussianReal_affine_lowerTail_le
    (v : NNReal) {a c t : Real} (ha : 0 <= a) (hc : 0 <= c) (ht : 0 < t) :
    (∫ z in Set.Iic (-a), (c - z) ∂gaussianReal 0 v) <=
      (c + a + 1 / t) * Real.exp (-t * a + (v : Real) * t ^ 2 / 2) := by
  let C : Real := c + a + 1 / t
  have hC : 0 <= C := by
    dsimp only [C]
    positivity
  have hleft : IntegrableOn (fun z : Real => c - z)
      (Set.Iic (-a)) (gaussianReal 0 v) :=
    ((integrable_const c).sub
      (memLp_one_iff_integrable.mp
        (memLp_id_gaussianReal' (μ := (0 : Real)) (v := v) 1 (by norm_num)))).integrableOn
  have hexpInt : Integrable (fun z : Real => Real.exp (-t * z))
      (gaussianReal 0 v) := by
    simpa only [neg_mul] using
      (integrable_exp_mul_gaussianReal (μ := (0 : Real)) (v := v) (-t))
  have hright : IntegrableOn
      (fun z : Real => C * Real.exp (-t * a) * Real.exp (-t * z))
      (Set.Iic (-a)) (gaussianReal 0 v) :=
    (hexpInt.const_mul (C * Real.exp (-t * a))).integrableOn
  have hpoint : ∀ z ∈ Set.Iic (-a),
      c - z <= C * Real.exp (-t * a) * Real.exp (-t * z) := by
    intro z hz
    have hbase := affine_le_exp_of_le_neg ha hc ht hz
    rw [show Real.exp (-t * (z + a)) =
        Real.exp (-t * a) * Real.exp (-t * z) by
      rw [← Real.exp_add]
      congr 1
      ring] at hbase
    simpa only [C, mul_assoc] using hbase
  calc
    (∫ z in Set.Iic (-a), (c - z) ∂gaussianReal 0 v) <=
        ∫ z in Set.Iic (-a),
          C * Real.exp (-t * a) * Real.exp (-t * z)
          ∂gaussianReal 0 v := by
      exact setIntegral_mono_on hleft hright measurableSet_Iic hpoint
    _ <= ∫ z,
          C * Real.exp (-t * a) * Real.exp (-t * z)
          ∂gaussianReal 0 v := by
      exact setIntegral_le_integral
        (hexpInt.const_mul (C * Real.exp (-t * a)))
        (Filter.Eventually.of_forall fun z => by positivity)
    _ = C * Real.exp (-t * a) *
          Real.exp ((v : Real) * t ^ 2 / 2) := by
      rw [integral_const_mul]
      have hmgf := congrFun
        (mgf_fun_id_gaussianReal (μ := (0 : Real)) (v := v)) (-t)
      rw [mgf] at hmgf
      have hmgf' : (∫ z, Real.exp (-t * z) ∂gaussianReal 0 v) =
          Real.exp ((v : Real) * t ^ 2 / 2) := by
        simpa only [zero_mul, zero_add, neg_sq, neg_mul] using hmgf
      rw [hmgf']
    _ = (c + a + 1 / t) *
          Real.exp (-t * a + (v : Real) * t ^ 2 / 2) := by
      rw [Real.exp_add]
      dsimp only [C]
      ring




theorem gaussianReal_Iic_neg_le_exp
    (v : NNReal) {a t : Real} (ht : 0 < t) :
    (gaussianReal 0 v).real (Set.Iic (-a)) <=
      Real.exp (-t * a + (v : Real) * t ^ 2 / 2) := by
  have hint : Integrable (fun z : Real => Real.exp ((-t) * z))
      (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (μ := (0 : Real)) (v := v) (-t)
  have hchernoff := ProbabilityTheory.measure_le_le_exp_mul_mgf
    (μ := gaussianReal 0 v) (X := fun z : Real => z)
    (-a) (t := -t) (by linarith) hint
  rw [mgf_fun_id_gaussianReal] at hchernoff
  exact hchernoff.trans_eq (by
    rw [← Real.exp_add]
    congr 1
    ring)



private theorem map_split_prefix_general
    {m q : Nat} (k : Fin q) :
    (Finset.univ.map (Fin.castAddEmb q)) ∪
        ((Finset.Iic k).map (Fin.natAddEmb m)) =
      Finset.Iic (Fin.natAdd m k) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hleft : Fin.castAdd q j ∈
        Finset.univ.map (Fin.castAddEmb q) :=
      Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have htarget : Fin.castAdd q j ∈
        Finset.Iic (Fin.natAdd m k) := by
      simp only [Finset.mem_Iic]
      exact Fin.le_iff_val_le_val.mpr (by simp; omega)
    simp only [Finset.mem_union]
    exact iff_of_true (Or.inl hleft) htarget
  · intro j
    have hnotleft : Fin.natAdd m j ∉
        Finset.univ.map (Fin.castAddEmb q) := by
      intro h
      obtain ⟨i, _hi, heq⟩ := Finset.mem_map.mp h
      have hval := congrArg Fin.val heq
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd,
        Fin.val_natAdd] at hval
      omega
    have hsecond : Fin.natAdd m j ∈
          (Finset.Iic k).map (Fin.natAddEmb m) ↔ j <= k := by
      constructor
      · intro h
        obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp h
        have hij : i = j := by
          apply Fin.ext
          have hval := congrArg Fin.val heq
          simpa only [Fin.natAddEmb_apply, Fin.val_natAdd] using
            Nat.add_left_cancel hval
        simpa only [Finset.mem_Iic, hij] using hi
      · intro hj
        exact Finset.mem_map.mpr
          ⟨j, Finset.mem_Iic.mpr hj, rfl⟩
    have htarget : Fin.natAdd m j ∈
          Finset.Iic (Fin.natAdd m k) ↔ j <= k := by
      simp only [Finset.mem_Iic]
      exact Fin.le_iff_val_le_val.trans (by simp)
    simp only [Finset.mem_union, hnotleft, false_or, hsecond, htarget]

private theorem disjoint_split_prefix_general
    {m q : Nat} (k : Fin q) :
    Disjoint (Finset.univ.map (Fin.castAddEmb q))
      ((Finset.Iic k).map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨i, _hi, hi⟩ := Finset.mem_map.mp hz1
  obtain ⟨j, _hj, hj⟩ := Finset.mem_map.mp hz2
  have hval := congrArg Fin.val (hi.trans hj.symm)
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply,
    Fin.val_castAdd, Fin.val_natAdd] at hval
  omega



theorem sum_harperFinSplit_fst_add_partialSum_snd
    {m q : Nat} (omega : Fin (m + q) -> Real) (k : Fin q) :
    (∑ i, (harperFinSplit omega).1 i) +
        Problem520.harperPathPartialSum (harperFinSplit omega).2 k =
      Problem520.harperPathPartialSum omega (Fin.natAdd m k) := by
  unfold Problem520.harperPathPartialSum harperFinSplit
  calc
    (∑ i : Fin m, omega (Fin.castAdd q i)) +
        ∑ j ∈ Finset.Iic k, omega (Fin.natAdd m j) =
      (∑ z ∈ Finset.univ.map (Fin.castAddEmb q), omega z) +
        ∑ z ∈ (Finset.Iic k).map (Fin.natAddEmb m), omega z := by
          rw [Finset.sum_map, Finset.sum_map]
          simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    _ = ∑ z ∈
        (Finset.univ.map (Fin.castAddEmb q)) ∪
          ((Finset.Iic k).map (Fin.natAddEmb m)), omega z := by
      rw [Finset.sum_union (disjoint_split_prefix_general k)]
    _ = ∑ z ∈ Finset.Iic (Fin.natAdd m k), omega z := by
      rw [map_split_prefix_general k]



theorem gaussianWalkSurvives_snd_of_harperFinSplit
    {m q : Nat} (x : Real) (omega : Fin (m + q) -> Real)
    (hsurv : Problem520.gaussianWalkSurvives (m + q) x omega) :
    Problem520.gaussianWalkSurvives q
      (x - ∑ i, (harperFinSplit omega).1 i)
      (harperFinSplit omega).2 := by
  apply (gaussianWalkSurvives_iff_harperPathPartialSum_le q
    (x - ∑ i, (harperFinSplit omega).1 i)
    (harperFinSplit omega).2).mpr
  intro k
  have hfull :=
    (gaussianWalkSurvives_iff_harperPathPartialSum_le
      (m + q) x omega).mp hsurv (Fin.natAdd m k)
  rw [← sum_harperFinSplit_fst_add_partialSum_snd omega k] at hfull
  linarith


def gaussianWalkDeepAtSplitSet
    (m q : Nat) (x a : Real) : Set (Fin (m + q) -> Real) :=
  Problem520.gaussianWalkSurvivalSet (m + q) x ∩
    {omega | (∑ i, (harperFinSplit omega).1 i) <= -a}




def gaussianWalkDeepSuffixSet
    (m q : Nat) (x a : Real) :
    Set ((Fin m -> Real) × (Fin q -> Real)) :=
  {p | (∑ i, p.1 i) <= -a ∧
    Problem520.gaussianWalkSurvives q
      (x - ∑ i, p.1 i) p.2}

theorem measurableSet_gaussianWalkDeepSuffixSet
    (m q : Nat) (x a : Real) :
    MeasurableSet (gaussianWalkDeepSuffixSet m q x a) := by
  rw [show gaussianWalkDeepSuffixSet m q x a =
      {p : (Fin m -> Real) × (Fin q -> Real) |
        (∑ i, p.1 i) <= -a} ∩
      ⋂ k : Fin q,
        {p : (Fin m -> Real) × (Fin q -> Real) |
          Problem520.harperPathPartialSum p.2 k <=
            x - ∑ i, p.1 i} by
    ext p
    simp only [gaussianWalkDeepSuffixSet, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_iInter]
    rw [gaussianWalkSurvives_iff_harperPathPartialSum_le]]
  have hprefixMeas : Measurable
      (fun p : (Fin m → ℝ) × (Fin q → ℝ) => ∑ i, p.1 i) :=
    Finset.measurable_fun_sum Finset.univ fun i _ =>
      (measurable_pi_apply i).comp measurable_fst
  apply MeasurableSet.inter
  · exact measurableSet_le
      hprefixMeas
      measurable_const
  · apply MeasurableSet.iInter
    intro k
    exact measurableSet_le
      ((Finset.measurable_sum _ fun i _hi =>
        (measurable_pi_apply i).comp measurable_snd))
      (measurable_const.sub
        hprefixMeas)



theorem gaussianWalkDeepAtSplitSet_subset_preimage
    (m q : Nat) (x a : Real) :
    gaussianWalkDeepAtSplitSet m q x a <=
      harperFinSplit ⁻¹'
        gaussianWalkDeepSuffixSet m q x a := by
  intro omega homega
  refine ⟨homega.2, ?_⟩
  exact gaussianWalkSurvives_snd_of_harperFinSplit x omega homega.1



theorem gaussianWalkDeepAtSplit_probability_le_product
    (m q : Nat) (variance : Fin (m + q) -> NNReal)
    {x a : Real} :
    (Measure.pi (fun i : Fin (m + q) =>
      gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtSplitSet m q x a) <=
      ((Measure.pi (fun i : Fin m =>
          gaussianReal 0 (variance (Fin.castAdd q i)))).prod
        (Measure.pi (fun j : Fin q =>
          gaussianReal 0 (variance (Fin.natAdd m j))))).real
        (gaussianWalkDeepSuffixSet m q x a) := by
  let P : Measure (Fin (m + q) -> Real) :=
    Measure.pi (fun i : Fin (m + q) => gaussianReal 0 (variance i))
  let Psplit : Measure ((Fin m -> Real) × (Fin q -> Real)) :=
    (Measure.pi (fun i : Fin m =>
      gaussianReal 0 (variance (Fin.castAdd q i)))).prod
    (Measure.pi (fun j : Fin q =>
      gaussianReal 0 (variance (Fin.natAdd m j))))
  have hsplit := measurePreserving_harperFinSplit m q variance
  have hH := measurableSet_gaussianWalkDeepSuffixSet m q x a
  calc
    P.real (gaussianWalkDeepAtSplitSet m q x a) <=
        P.real (harperFinSplit ⁻¹'
          gaussianWalkDeepSuffixSet m q x a) :=
      measureReal_mono (gaussianWalkDeepAtSplitSet_subset_preimage m q x a)
    _ = Psplit.real (gaussianWalkDeepSuffixSet m q x a) := by
      have hmap := map_measureReal_apply (μ := P) hsplit.measurable hH
      rw [hsplit.map_eq] at hmap
      exact hmap.symm




theorem map_pi_gaussianReal_sum_eq
    (n : Nat) (variance : Fin n -> NNReal) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).map
        (fun omega => ∑ i, omega i) =
      gaussianReal 0 (List.ofFn variance).sum := by
  let vs : List NNReal := List.ofFn variance
  have hvlen : vs.length = n := by simp only [vs, List.length_ofFn]
  let e : Fin vs.length ≃ Fin n := finCongr hvlen
  let E : (Fin vs.length -> Real) ≃ᵐ (Fin n -> Real) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => Real) e
  let Q : Measure (Fin vs.length -> Real) :=
    Problem520.gaussianVarianceWalkMeasure vs
  let P : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  have hcoord (i : Fin vs.length) : vs.get i = variance (e i) := by
    dsimp only [vs, e]
    rw [List.get_ofFn]
    congr 1
  have hsource : Q = Measure.pi (fun i : Fin vs.length =>
      gaussianReal 0 (variance (e i))) := by
    dsimp only [Q, Problem520.gaussianVarianceWalkMeasure]
    congr 1
    funext i
    rw [hcoord]
  have hmp := measurePreserving_piCongrLeft
    (μ := fun i : Fin n => gaussianReal 0 (variance i)) e
  have hmpQ : Q.map E = P := by
    rw [hsource]
    exact hmp.map_eq
  have hE (omega : Fin vs.length -> Real) :
      E omega = fun j => omega (e.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Real) e)
      omega (e i) = omega i
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n => Real) e omega i
  have hsumE (omega : Fin vs.length -> Real) :
      (∑ j, E omega j) = ∑ i, omega i := by
    rw [hE]
    exact e.symm.sum_comp omega
  have hlist := Problem520.map_gaussianVarianceWalk_sum_eq vs
  calc
    P.map (fun omega => ∑ i, omega i) =
        (Q.map E).map (fun omega => ∑ i, omega i) := by rw [hmpQ]
    _ = Q.map ((fun omega => ∑ i, omega i) ∘ E) := by
      rw [Measure.map_map (by fun_prop) E.measurable]
    _ = Q.map (fun omega => ∑ i, omega i) := by
      apply Measure.map_congr
      exact Filter.Eventually.of_forall fun omega => hsumE omega
    _ = gaussianReal 0 (List.ofFn variance).sum := by
      simpa only [Q, vs] using hlist




theorem gaussianWalkDeepSuffix_probability_le_affineTail
    (m q : Nat) (hq : 0 < q) (variance : Fin (m + q) -> NNReal)
    {x a : Real} (hx : 0 <= x) (ha : 0 <= a)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    ((Measure.pi (fun i : Fin m =>
        gaussianReal 0 (variance (Fin.castAdd q i)))).prod
      (Measure.pi (fun j : Fin q =>
        gaussianReal 0 (variance (Fin.natAdd m j))))).real
        (gaussianWalkDeepSuffixSet m q x a) <=
      (64 / Real.sqrt (q : Real)) *
        (∫ z in Set.Iic (-a), (x + 2 - z)
          ∂gaussianReal 0
            (List.ofFn (fun i : Fin m =>
              variance (Fin.castAdd q i))).sum) := by
  let P1 : Measure (Fin m -> Real) :=
    Measure.pi (fun i : Fin m =>
      gaussianReal 0 (variance (Fin.castAdd q i)))
  let P2 : Measure (Fin q -> Real) :=
    Measure.pi (fun j : Fin q =>
      gaussianReal 0 (variance (Fin.natAdd m j)))
  let H : Set ((Fin m -> Real) × (Fin q -> Real)) :=
    gaussianWalkDeepSuffixSet m q x a
  let S : (Fin m -> Real) -> Real := fun u => ∑ i, u i
  let F : ((Fin m -> Real) × (Fin q -> Real)) -> Real :=
    fun p => H.indicator (fun _ => (1 : Real)) p
  let c : Real := 64 / Real.sqrt (q : Real)
  have hH : MeasurableSet H :=
    measurableSet_gaussianWalkDeepSuffixSet m q x a
  have hFint : Integrable F (P1.prod P2) := by
    dsimp only [F]
    exact (integrable_const (1 : Real)).indicator hH
  have hSmeas : Measurable S := by
    dsimp only [S]
    exact Finset.measurable_sum _ fun i _hi => measurable_pi_apply i
  have hSid (i : Fin m) :
      Integrable (fun u : Fin m -> Real => u i) P1 := by
    dsimp only [P1]
    exact integrable_eval
      (memLp_one_iff_integrable.mp
        (by simpa only [id_eq] using
          (memLp_id_gaussianReal' (μ := (0 : Real))
            (v := variance (Fin.castAdd q i)) 1 (by norm_num))))
  have hSint : Integrable S P1 := by
    dsimp only [S]
    exact integrable_finsetSum Finset.univ (fun i _hi => hSid i)
  have hweightedInt : Integrable
      (fun u => (Set.Iic (-a)).indicator
        (fun z : Real => x + 2 - z) (S u)) P1 := by
    have hpre : MeasurableSet (S ⁻¹' Set.Iic (-a)) :=
      measurableSet_Iic.preimage hSmeas
    have hbase : Integrable
        ((S ⁻¹' Set.Iic (-a)).indicator
          (fun u => x + 2 - S u)) P1 :=
      ((integrable_const (x + 2)).sub hSint).indicator hpre
    exact hbase
  have hc : 0 <= c := by
    dsimp only [c]
    positivity
  have hinner (u : Fin m -> Real) :
      (∫ v, F (u, v) ∂P2) =
        if hu : S u <= -a then
          P2.real (Problem520.gaussianWalkSurvivalSet q (x - S u))
        else 0 := by
    split_ifs with hu
    · have hd : 0 <= x - S u := by linarith
      have hset := Problem520.measurableSet_gaussianWalkSurvivalSet q hd
      have hfun : (fun v => F (u, v)) =
          (Problem520.gaussianWalkSurvivalSet q (x - S u)).indicator
            (fun _ => (1 : Real)) := by
        funext v
        dsimp only [S] at hu ⊢
        by_cases hv : Problem520.gaussianWalkSurvives q
            (x - ∑ i, u i) v
        · simp [F, H, gaussianWalkDeepSuffixSet,
            Problem520.gaussianWalkSurvivalSet, Set.indicator, hu, hv]
        · simp [F, H, gaussianWalkDeepSuffixSet,
            Problem520.gaussianWalkSurvivalSet, Set.indicator, hu, hv]
      rw [hfun]
      exact integral_indicator_one (μ := P2) hset
    · have hfun : (fun v => F (u, v)) = 0 := by
        funext v
        dsimp only [S] at hu ⊢
        by_cases hv : Problem520.gaussianWalkSurvives q
            (x - ∑ i, u i) v
        · simp [F, H, gaussianWalkDeepSuffixSet,
            Set.indicator, hu, hv]
        · simp [F, H, gaussianWalkDeepSuffixSet,
            Set.indicator, hu, hv]
      rw [hfun]
      simp
  have hinnerBound (u : Fin m -> Real) :
      (∫ v, F (u, v) ∂P2) <=
        c * (Set.Iic (-a)).indicator (fun z => x + 2 - z) (S u) := by
    by_cases hu : S u <= -a
    · have hu' : S u ∈ Set.Iic (-a) := hu
      rw [hinner, dif_pos hu, Set.indicator_of_mem hu']
      have hd : 0 <= x - S u := by linarith
      have hballot :=
        Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
          q hq (fun j : Fin q => variance (Fin.natAdd m j)) hd
          (fun j => hlower _) (fun j => hupper _)
      dsimp only [P2, c] at hballot ⊢
      convert hballot using 1 <;> ring
    · have hu' : S u ∉ Set.Iic (-a) := hu
      rw [hinner, dif_neg hu, Set.indicator_of_notMem hu']
      positivity
  have hinnerInt : Integrable (fun u => ∫ v, F (u, v) ∂P2) P1 :=
    hFint.integral_prod_left
  have hrightInt : Integrable
      (fun u => c * (Set.Iic (-a)).indicator
        (fun z => x + 2 - z) (S u)) P1 :=
    hweightedInt.const_mul c
  have hmapS : P1.map S =
      gaussianReal 0
        (List.ofFn (fun i : Fin m =>
          variance (Fin.castAdd q i))).sum := by
    simpa only [P1, S] using
      map_pi_gaussianReal_sum_eq m
        (fun i : Fin m => variance (Fin.castAdd q i))
  have htailMap :
      (∫ u, (Set.Iic (-a)).indicator
          (fun z => x + 2 - z) (S u) ∂P1) =
        ∫ z in Set.Iic (-a), (x + 2 - z)
          ∂gaussianReal 0
            (List.ofFn (fun i : Fin m =>
              variance (Fin.castAdd q i))).sum := by
    let g : Real -> Real :=
      fun z => (Set.Iic (-a)).indicator (fun z => x + 2 - z) z
    have hgmeas : Measurable g := by
      dsimp only [g]
      exact (measurable_const.sub measurable_id).indicator measurableSet_Iic
    have hmap := integral_map hSmeas.aemeasurable
      hgmeas.aestronglyMeasurable (μ := P1)
    rw [hmapS] at hmap
    rw [← integral_indicator measurableSet_Iic]
    simpa only [g] using hmap.symm
  calc
    (P1.prod P2).real H = ∫ p, F p ∂(P1.prod P2) := by
      exact (integral_indicator_one (μ := P1.prod P2) hH).symm
    _ = ∫ u, ∫ v, F (u, v) ∂P2 ∂P1 := integral_prod F hFint
    _ <= ∫ u, c * (Set.Iic (-a)).indicator
          (fun z => x + 2 - z) (S u) ∂P1 := by
      exact integral_mono hinnerInt hrightInt hinnerBound
    _ = c * ∫ u, (Set.Iic (-a)).indicator
          (fun z => x + 2 - z) (S u) ∂P1 := by
      rw [integral_const_mul]
    _ = c * (∫ z in Set.Iic (-a), (x + 2 - z)
          ∂gaussianReal 0
            (List.ofFn (fun i : Fin m =>
              variance (Fin.castAdd q i))).sum) := by rw [htailMap]



theorem gaussianWalkDeepAtSplit_probability_le_exp
    (m q : Nat) (hq : 0 < q) (variance : Fin (m + q) -> NNReal)
    {x a t : Real} (hx : 0 <= x) (ha : 0 <= a) (ht : 0 < t)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin (m + q) =>
      gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtSplitSet m q x a) <=
      (64 / Real.sqrt (q : Real)) *
        (x + 2 + a + 1 / t) *
          Real.exp (-t * a +
            ((List.ofFn (fun i : Fin m =>
              variance (Fin.castAdd q i))).sum : Real) * t ^ 2 / 2) := by
  have hsplit := gaussianWalkDeepAtSplit_probability_le_product
    m q variance (x := x) (a := a)
  have hsuffix := gaussianWalkDeepSuffix_probability_le_affineTail
    m q hq variance hx ha hlower hupper
  have htail := integral_Iic_gaussianReal_affine_lowerTail_le
    (List.ofFn (fun i : Fin m => variance (Fin.castAdd q i))).sum
    (a := a) (c := x + 2) (t := t) ha (by linarith) ht
  have hc : 0 <= 64 / Real.sqrt (q : Real) := by positivity
  calc
    (Measure.pi (fun i : Fin (m + q) =>
      gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtSplitSet m q x a) <=
      ((Measure.pi (fun i : Fin m =>
          gaussianReal 0 (variance (Fin.castAdd q i)))).prod
        (Measure.pi (fun j : Fin q =>
          gaussianReal 0 (variance (Fin.natAdd m j))))).real
        (gaussianWalkDeepSuffixSet m q x a) := hsplit
    _ <= (64 / Real.sqrt (q : Real)) *
        (∫ z in Set.Iic (-a), (x + 2 - z)
          ∂gaussianReal 0
            (List.ofFn (fun i : Fin m =>
              variance (Fin.castAdd q i))).sum) := hsuffix
    _ <= (64 / Real.sqrt (q : Real)) *
        ((x + 2 + a + 1 / t) *
          Real.exp (-t * a +
            ((List.ofFn (fun i : Fin m =>
              variance (Fin.castAdd q i))).sum : Real) * t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left htail hc
    _ = (64 / Real.sqrt (q : Real)) *
        (x + 2 + a + 1 / t) *
          Real.exp (-t * a +
            ((List.ofFn (fun i : Fin m =>
              variance (Fin.castAdd q i))).sum : Real) * t ^ 2 / 2) := by
      ring


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTwoHeightVectorLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section















noncomputable def harperTwoHeightPrimeBlockVector
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) (eta : Problem520.HarperPrimeCube y) : Real × Real :=
  (∑ p ∈ S, harperTwoHeightPrimeFluctuation p.1 t s t (eta p),
    ∑ p ∈ S, harperTwoHeightPrimeFluctuation p.1 t s s (eta p))


noncomputable def harperTwoHeightProjection (v w : Real) :
    StrongDual Real (Real × Real) :=
  v • ContinuousLinearMap.fst Real Real Real +
    w • ContinuousLinearMap.snd Real Real Real

@[simp] theorem harperTwoHeightProjection_apply
    (v w : Real) (x : Real × Real) :
    harperTwoHeightProjection v w x = v * x.1 + w * x.2 := by
  simp [harperTwoHeightProjection]



theorem harperTwoHeightProjection_blockVector
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) (eta : Problem520.HarperPrimeCube y) :
    harperTwoHeightProjection v w
        (harperTwoHeightPrimeBlockVector y S t s eta) =
      harperTwoHeightProjectedPrimeBlockSum y S t s v w eta := by
  simp only [harperTwoHeightProjection_apply,
    harperTwoHeightPrimeBlockVector,
    harperTwoHeightProjectedPrimeBlockSum,
    harperTwoHeightProjectedPrimeIncrement]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]


noncomputable def harperTwoHeightPrimeBlockVectorLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Measure (Real × Real) :=
  Measure.map (harperTwoHeightPrimeBlockVector y S t s)
    (harperTwoHeightCubeLaw y t s)

instance harperTwoHeightPrimeBlockVectorLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    IsProbabilityMeasure (harperTwoHeightPrimeBlockVectorLaw y S t s) := by
  unfold harperTwoHeightPrimeBlockVectorLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_of_finite _).aemeasurable



theorem charFunDual_harperTwoHeightPrimeBlockVectorLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    charFunDual (harperTwoHeightPrimeBlockVectorLaw y S t s)
        (harperTwoHeightProjection v w) =
      harperTwoHeightProjectedCubeCharacteristic y S t s v w := by
  rw [charFunDual_apply]
  unfold harperTwoHeightPrimeBlockVectorLaw
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  unfold harperTwoHeightProjectedCubeCharacteristic
  apply integral_congr_ae
  exact ae_of_all _ fun eta ↦ by
    change
      Complex.exp
          (((harperTwoHeightProjection v w
            (harperTwoHeightPrimeBlockVector y S t s eta) : Real) :
              Complex) * Complex.I) =
        Complex.exp
          (((harperTwoHeightProjectedPrimeBlockSum y S t s v w eta :
            Real) : Complex) * Complex.I)
    rw [harperTwoHeightProjection_blockVector]




theorem norm_charFunDual_harperTwoHeightScheduledVectorLaw_sub_gaussian_le
    (y j : Nat) (t s v w : Real)
    (hfrequency :
      2 * (|v| + |w|) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real)) :
    ‖charFunDual
          (harperTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s)
          (harperTwoHeightProjection v w) -
        Complex.exp
          (-((harperTwoHeightProjectedBlockVariance y
            (Problem520.harperScheduledPrimeBlock y j) t s v w / 2 :
              Real) : Complex))‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (16 * (|v| + |w|) ^ (3 : Nat) +
          2 * (|v| + |w|) ^ (4 : Nat)) := by
  rw [charFunDual_harperTwoHeightPrimeBlockVectorLaw]
  exact
    norm_harperTwoHeightScheduledProjectedCubeCharacteristic_sub_gaussian_le
      y j t s v w hfrequency

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceBarrierTailGaussian.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section













theorem candidate_gaussianBlock_interval_probability_le
    (n : ℕ) (v : Fin n → ℝ≥0) (hv : (∑ i, v i) ≠ 0)
    (a r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (v i))).real
      {z | ∑ i, z i ∈ Set.Icc a (a + r)} ≤
        r / Real.sqrt ((∑ i, v i : ℝ≥0) : ℝ) := by
  have hsum : Measurable (fun z : Fin n → ℝ => ∑ i, z i) := by fun_prop
  have hmap := map_pi_gaussianReal_sum_eq n v
  rw [List.sum_ofFn] at hmap
  have hreal := map_measureReal_apply
    (μ := Measure.pi (fun i : Fin n => gaussianReal 0 (v i))) hsum
    (measurableSet_Icc (a := a) (b := a + r))
  rw [hmap] at hreal
  change (Measure.pi (fun i : Fin n => gaussianReal 0 (v i))).real
    ((fun z : Fin n → ℝ => ∑ i, z i) ⁻¹' Set.Icc a (a + r)) ≤ _
  rw [← hreal]
  simpa only [add_sub_cancel_left] using
    Problem520.gaussianReal_real_Icc_le_inv_sqrt 0 hv
      (show a ≤ a + r by linarith)



theorem candidate_gaussianMiddle_interval_probability_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) (g : Ω → ℝ) (hg : Measurable g)
    (n : ℕ) (v : Fin n → ℝ≥0) (hv : (∑ i, v i) ≠ 0)
    (x r : ℝ) (hr : 0 ≤ r) :
    (μ.prod (Measure.pi (fun i : Fin n => gaussianReal 0 (v i)))).real
      {z | z.1 ∈ A ∧ x - r ≤ g z.1 + ∑ i, z.2 i ∧
        g z.1 + ∑ i, z.2 i ≤ x} ≤
      μ.real A * (r / Real.sqrt ((∑ i, v i : ℝ≥0) : ℝ)) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun i => gaussianReal 0 (v i)
  let E : Set (Ω × (Fin n → ℝ)) :=
    {z | z.1 ∈ A ∧ x - r ≤ g z.1 + ∑ i, z.2 i ∧ g z.1 + ∑ i, z.2 i ≤ x}
  let F : Ω × (Fin n → ℝ) → ℝ := E.indicator 1
  let q : ℝ := r / Real.sqrt ((∑ i, v i : ℝ≥0) : ℝ)
  have hq : 0 ≤ q := div_nonneg hr (Real.sqrt_nonneg _)
  have hE : MeasurableSet E := by
    exact (hA.preimage measurable_fst).inter
      ((measurableSet_le measurable_const
        ((hg.comp measurable_fst).add (by fun_prop))).inter
          (measurableSet_le ((hg.comp measurable_fst).add (by fun_prop)) measurable_const))
  have hF : Integrable F (μ.prod ν) := (integrable_const 1).indicator hE
  have hinner (ω : Ω) : (∫ z, F (ω, z) ∂ν) ≤ A.indicator (fun _ => q) ω := by
    by_cases hω : ω ∈ A
    · have hfun : (fun z => F (ω, z)) =
          {z : Fin n → ℝ | ∑ i, z i ∈ Set.Icc (x - r - g ω) (x - g ω)}.indicator 1 := by
        funext z
        simp only [F, E, Set.indicator, Set.mem_setOf_eq, hω, true_and,
          Set.mem_Icc, Pi.one_apply]
        congr 1
        apply propext
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [hfun, integral_indicator_one (by measurability), Set.indicator_of_mem hω]
      have h := candidate_gaussianBlock_interval_probability_le n v hv
        (x - r - g ω) r hr
      simpa only [show x - r - g ω + r = x - g ω by ring] using h
    · have hfun : (fun z => F (ω, z)) = 0 := by
        funext z
        simp [F, E, hω]
      simp only [hfun, integral_zero', Set.indicator_of_notMem hω]
      exact le_rfl
  calc
    _ = ∫ z, F z ∂μ.prod ν := (integral_indicator_one hE).symm
    _ = ∫ ω, ∫ z, F (ω, z) ∂ν ∂μ := integral_prod F hF
    _ ≤ ∫ ω, A.indicator (fun _ => q) ω ∂μ :=
      integral_mono hF.integral_prod_left ((integrable_const q).indicator hA) hinner
    _ = μ.real A * q := by
      rw [integral_indicator hA]
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]




def candidateGaussianThreeBlockTerminalEvent (m n k : ℕ) (x r : ℝ) :
    Set (((Fin m → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ)) :=
  {z | Problem520.gaussianWalkSurvives m x z.1.1 ∧
    Problem520.gaussianWalkSurvives k r (harperReverseNegate z.1.2) ∧
    x - r ≤ (∑ i, z.1.1 i) + (∑ i, z.1.2 i) + ∑ i, z.2 i ∧
    (∑ i, z.1.1 i) + (∑ i, z.1.2 i) + ∑ i, z.2 i ≤ x}




theorem candidate_gaussianThreeBlock_terminal_probability_le
    (m n k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (v₁ : Fin m → ℝ≥0) (v₂ : Fin n → ℝ≥0) (v₃ : Fin k → ℝ≥0)
    (hv₂ : (∑ i, v₂ i) ≠ 0) (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hlo₁ : ∀ i, (1 / 4 : ℝ≥0) ≤ v₁ i) (hhi₁ : ∀ i, v₁ i ≤ (1 / 2 : ℝ≥0))
    (hlo₃ : ∀ i, (1 / 4 : ℝ≥0) ≤ v₃ i) (hhi₃ : ∀ i, v₃ i ≤ (1 / 2 : ℝ≥0)) :
    (((Measure.pi (fun i : Fin m => gaussianReal 0 (v₁ i))).prod
      (Measure.pi (fun i : Fin k => gaussianReal 0 (v₃ i)))).prod
        (Measure.pi (fun i : Fin n => gaussianReal 0 (v₂ i)))).real
      (candidateGaussianThreeBlockTerminalEvent m n k x r) ≤
      (64 * (x + 2) / Real.sqrt (m : ℝ)) *
        (64 * (r + 2) / Real.sqrt (k : ℝ)) *
          (r / Real.sqrt ((∑ i, v₂ i : ℝ≥0) : ℝ)) := by
  let P₁ := Measure.pi (fun i : Fin m => gaussianReal 0 (v₁ i))
  let P₃ := Measure.pi (fun i : Fin k => gaussianReal 0 (v₃ i))
  let A₁ := Problem520.gaussianWalkSurvivalSet m x
  let A₃ := harperReverseNegate ⁻¹' Problem520.gaussianWalkSurvivalSet k r
  have hrev := measurePreserving_harperReverseNegate k v₃
  have hA₁ : MeasurableSet A₁ := Problem520.measurableSet_gaussianWalkSurvivalSet m hx
  have hA₃ : MeasurableSet A₃ :=
    (Problem520.measurableSet_gaussianWalkSurvivalSet k hr).preimage hrev.measurable
  have houter : (P₁.prod P₃).real (A₁ ×ˢ A₃) ≤
      (64 * (x + 2) / Real.sqrt (m : ℝ)) *
        (64 * (r + 2) / Real.sqrt (k : ℝ)) := by
    rw [measureReal_prod_prod]
    have hfirst := Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
      m hm v₁ hx hlo₁ hhi₁
    have hlast : P₃.real A₃ ≤ 64 * (r + 2) / Real.sqrt (k : ℝ) := by
      have hmap := map_measureReal_apply (μ := P₃) hrev.measurable
        (Problem520.measurableSet_gaussianWalkSurvivalSet k hr)
      rw [hrev.map_eq] at hmap
      change _ ≤ _
      rw [← hmap]
      exact Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
        k hk (fun i => v₃ i.rev) hr (fun i => hlo₃ i.rev) (fun i => hhi₃ i.rev)
    exact mul_le_mul hfirst hlast (by positivity) (by positivity)
  have hmiddle := candidate_gaussianMiddle_interval_probability_le (P₁.prod P₃)
    (A₁ ×ˢ A₃) (hA₁.prod hA₃)
    (fun z => (∑ i, z.1 i) + ∑ i, z.2 i) (by fun_prop) n v₂ hv₂ x r hr
  have hE : {z : ((Fin m → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) |
      z.1 ∈ A₁ ×ˢ A₃ ∧ x - r ≤ (∑ i, z.1.1 i) + (∑ i, z.1.2 i) + ∑ i, z.2 i ∧
        (∑ i, z.1.1 i) + (∑ i, z.1.2 i) + ∑ i, z.2 i ≤ x} =
        candidateGaussianThreeBlockTerminalEvent m n k x r := by
    ext z
    simp only [A₁, A₃, Problem520.gaussianWalkSurvivalSet,
      candidateGaussianThreeBlockTerminalEvent, Set.mem_setOf_eq,
      Set.mem_prod, Set.mem_preimage]
    tauto
  rw [hE] at hmiddle
  exact hmiddle.trans (mul_le_mul_of_nonneg_right houter
    (div_nonneg hr (Real.sqrt_nonneg _)))

private theorem survives_split_fst {m n : ℕ} (x : ℝ)
    (ω : Fin (m + n) → ℝ) (h : Problem520.gaussianWalkSurvives (m + n) x ω) :
    Problem520.gaussianWalkSurvives m x (harperFinSplit ω).1 := by
  apply (gaussianWalkSurvives_iff_harperPathPartialSum_le m x _).2
  intro k
  have hmap : (Finset.Iic k).map (Fin.castAddEmb n) = Finset.Iic (Fin.castAdd n k) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.castAddEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact_mod_cast hj
    · intro hi
      have hiv : i.val < m := lt_of_le_of_lt (by exact_mod_cast hi) k.isLt
      exact ⟨⟨i.val, hiv⟩, by exact_mod_cast hi, Fin.ext rfl⟩
  have hfull := (gaussianWalkSurvives_iff_harperPathPartialSum_le (m + n) x ω).1 h
    (Fin.castAdd n k)
  unfold Problem520.harperPathPartialSum at hfull ⊢
  rw [← hmap, Finset.sum_map] at hfull
  exact hfull

private theorem survives_reverse_of_terminal_near {n : ℕ}
    (x r : ℝ) (hx : 0 ≤ x) (ω : Fin n → ℝ)
    (h : Problem520.gaussianWalkSurvives n x ω)
    (ht : Problem520.gaussianWalkTerminalDistance n x ω ≤ r) :
    Problem520.gaussianWalkSurvives n r (harperReverseNegate ω) := by
  have hbefore (j : Fin n) : (∑ i ∈ Finset.Iio j, ω i) ≤ x := by
    by_cases hj : j.val = 0
    · have hempty : Finset.Iio j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hij := Finset.mem_Iio.mp hi
        have := Fin.lt_iff_val_lt_val.mp hij
        omega
      simpa only [hempty, Finset.sum_empty] using hx
    · let q : Fin n := ⟨j.val - 1, by omega⟩
      have heq : Finset.Iio j = Finset.Iic q := by
        ext i
        simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_iff_val_lt_val,
          Fin.le_iff_val_le_val, q]
        omega
      rw [heq]
      exact (gaussianWalkSurvives_iff_harperPathPartialSum_le n x ω).1 h q
  apply (gaussianWalkSurvives_iff_harperPathPartialSum_le n r _).2
  intro k
  rw [harperPathPartialSum_reverseNegate]
  have hdisj : Disjoint (Finset.Iio k.rev) (Finset.Ici k.rev) := by
    simp only [Finset.disjoint_left, Finset.mem_Iio, Finset.mem_Ici]
    exact fun i hi hki => (not_le_of_gt hi) hki
  have hunion : Finset.Iio k.rev ∪ Finset.Ici k.rev = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact lt_or_ge i k.rev
  have hsum : (∑ i, ω i) =
      (∑ i ∈ Finset.Iio k.rev, ω i) + ∑ i ∈ Finset.Ici k.rev, ω i := by
    rw [← Finset.sum_union hdisj, hunion]
  unfold Problem520.gaussianWalkTerminalDistance at ht
  rw [hsum] at ht
  linarith [hbefore k.rev]

private theorem measurable_threeBlockTerminalEvent (m n k : ℕ)
    (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    MeasurableSet (candidateGaussianThreeBlockTerminalEvent m n k x r) := by
  have hrev : Measurable (harperReverseNegate (n := k)) := by
    unfold harperReverseNegate
    fun_prop
  unfold candidateGaussianThreeBlockTerminalEvent
  simp only [Set.setOf_and]
  exact ((Problem520.measurableSet_gaussianWalkSurvivalSet m hx).preimage
    (by fun_prop)).inter
      (((Problem520.measurableSet_gaussianWalkSurvivalSet k hr).preimage
        (hrev.comp (by fun_prop))).inter
          ((measurableSet_le measurable_const (by fun_prop)).inter
            (measurableSet_le (by fun_prop) measurable_const)))



theorem candidate_gaussianWalkTerminalNear_probability_le_three_blocks
    (m n k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (v : Fin (m + (n + k)) → ℝ≥0)
    (hv : (∑ i : Fin n, v (Fin.natAdd m (Fin.castAdd k i))) ≠ 0)
    (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hlo : ∀ i, (1 / 4 : ℝ≥0) ≤ v i) (hhi : ∀ i, v i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin (m + (n + k)) => gaussianReal 0 (v i))).real
      (gaussianWalkTerminalNearSet (m + (n + k)) x r) ≤
      (64 * (x + 2) / Real.sqrt (m : ℝ)) *
        (64 * (r + 2) / Real.sqrt (k : ℝ)) *
          (r / Real.sqrt ((∑ i : Fin n, v (Fin.natAdd m (Fin.castAdd k i)) : ℝ≥0) : ℝ)) := by
  let v₁ : Fin m → ℝ≥0 := fun i => v (Fin.castAdd (n + k) i)
  let vs : Fin (n + k) → ℝ≥0 := fun i => v (Fin.natAdd m i)
  let v₂ : Fin n → ℝ≥0 := fun i => vs (Fin.castAdd k i)
  let v₃ : Fin k → ℝ≥0 := fun i => vs (Fin.natAdd n i)
  let P₁ := Measure.pi fun i : Fin m => gaussianReal 0 (v₁ i)
  let Ps := Measure.pi fun i : Fin (n + k) => gaussianReal 0 (vs i)
  let P₂ := Measure.pi fun i : Fin n => gaussianReal 0 (v₂ i)
  let P₃ := Measure.pi fun i : Fin k => gaussianReal 0 (v₃ i)
  let T : (Fin (m + (n + k)) → ℝ) →
      ((Fin m → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) := fun ω =>
    (((harperFinSplit ω).1, (harperFinSplit (harperFinSplit ω).2).2),
      (harperFinSplit (harperFinSplit ω).2).1)
  have hsplit := measurePreserving_harperFinSplit m (n + k) v
  have hsecond := (MeasurePreserving.id P₁).prod (measurePreserving_harperFinSplit n k vs)
  have hswap := (MeasurePreserving.id P₁).prod (Measure.measurePreserving_swap (μ := P₂) (ν := P₃))
  have hassoc := (measurePreserving_prodAssoc P₁ P₃ P₂).symm MeasurableEquiv.prodAssoc
  have hT : MeasurePreserving T
      (Measure.pi fun i : Fin (m + (n + k)) => gaussianReal 0 (v i))
      ((P₁.prod P₃).prod P₂) := by
    exact hassoc.comp (hswap.comp (hsecond.comp hsplit))
  have hsubset : gaussianWalkTerminalNearSet (m + (n + k)) x r ⊆
      T ⁻¹' candidateGaussianThreeBlockTerminalEvent m n k x r := by
    intro ω hω
    obtain ⟨hs, ht⟩ := hω
    change Problem520.gaussianWalkTerminalDistance (m + (n + k)) x ω ≤ r at ht
    let u := (harperFinSplit ω).1
    let z := (harperFinSplit ω).2
    let b := (harperFinSplit z).1
    let w := (harperFinSplit z).2
    have hu := survives_split_fst x ω hs
    have hz := gaussianWalkSurvives_snd_of_harperFinSplit x ω hs
    have hx₁ : 0 ≤ x - ∑ i, u i :=
      Problem520.gaussianWalkTerminalDistance_nonneg_of_survives m x u hx hu
    have hb := survives_split_fst (x - ∑ i, u i) z hz
    have hx₂ : 0 ≤ x - (∑ i, u i) - ∑ i, b i :=
      Problem520.gaussianWalkTerminalDistance_nonneg_of_survives n
        (x - ∑ i, u i) b hx₁ hb
    have hw := gaussianWalkSurvives_snd_of_harperFinSplit (x - ∑ i, u i) z hz
    have hsum : (∑ i, ω i) = (∑ i, u i) + (∑ i, b i) + ∑ i, w i := by
      rw [sum_harperFinSplit ω, sum_harperFinSplit z]
      dsimp [u, z, b, w]
      ring
    have ht' : Problem520.gaussianWalkTerminalDistance k
        (x - (∑ i, u i) - ∑ i, b i) w ≤ r := by
      unfold Problem520.gaussianWalkTerminalDistance at ht ⊢
      rw [hsum] at ht
      linarith
    have hwrev := survives_reverse_of_terminal_near
      (x - (∑ i, u i) - ∑ i, b i) r hx₂ w hw ht'
    have htop := Problem520.gaussianWalkTerminalDistance_nonneg_of_survives
      (m + (n + k)) x ω hx hs
    unfold Problem520.gaussianWalkTerminalDistance at ht htop
    rw [hsum] at ht htop
    change Problem520.gaussianWalkSurvives m x u ∧
      Problem520.gaussianWalkSurvives k r (harperReverseNegate w) ∧
      x - r ≤ (∑ i, u i) + (∑ i, w i) + ∑ i, b i ∧
      (∑ i, u i) + (∑ i, w i) + ∑ i, b i ≤ x
    exact ⟨hu, hwrev, by linarith, by linarith⟩
  have htransport := map_measureReal_apply
    (μ := Measure.pi fun i : Fin (m + (n + k)) => gaussianReal 0 (v i)) hT.measurable
    (measurable_threeBlockTerminalEvent m n k x r hx hr)
  rw [hT.map_eq] at htransport
  calc
    _ ≤ (Measure.pi fun i : Fin (m + (n + k)) => gaussianReal 0 (v i)).real
        (T ⁻¹' candidateGaussianThreeBlockTerminalEvent m n k x r) := measureReal_mono hsubset
    _ = ((P₁.prod P₃).prod P₂).real
        (candidateGaussianThreeBlockTerminalEvent m n k x r) := htransport.symm
    _ ≤ _ := candidate_gaussianThreeBlock_terminal_probability_le m n k hm hk
      v₁ v₂ v₃ hv x r hx hr (fun i => hlo _) (fun i => hhi _)
        (fun i => hlo _) (fun i => hhi _)


end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperGaussianFenceSummation.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section
















def harper1144GaussianFenceDepth (m : Nat) : Real :=
  16 * harper1144GaussianLogFencePower m


def harper1144GaussianFenceChernoff (m : Nat) : Real :=
  8 * ((m : Real) ^ (-1 / 4 : Real))


theorem harper1144GaussianFenceChernoff_mul_depth
    {m : Nat} (hm : 0 < m) :
    harper1144GaussianFenceChernoff m *
        harper1144GaussianFenceDepth m =
      128 * Real.sqrt (m : Real) := by
  have hmReal : 0 < (m : Real) := by exact_mod_cast hm
  have hpow :
      ((m : Real) ^ (-1 / 4 : Real)) *
          ((m : Real) ^ (3 / 4 : Real)) =
        Real.sqrt (m : Real) := by
    rw [← Real.rpow_add hmReal]
    norm_num
    exact (Real.sqrt_eq_rpow (m : Real)).symm
  unfold harper1144GaussianFenceChernoff
    harper1144GaussianFenceDepth harper1144GaussianLogFencePower
  rw [← hpow]
  ring



theorem harper1144GaussianFence_variance_energy_le
    {m : Nat} (hm : 0 < m) {V : Real} (hV0 : 0 <= V)
    (hV : V <= (m : Real) / 2) :
    V * harper1144GaussianFenceChernoff m ^ 2 / 2 <=
      16 * Real.sqrt (m : Real) := by
  have hmReal : 0 < (m : Real) := by exact_mod_cast hm
  have hpowSq :
      ((m : Real) ^ (-1 / 4 : Real)) ^ 2 =
        (m : Real) ^ (-1 / 2 : Real) := by
    rw [show ((m : Real) ^ (-1 / 4 : Real)) ^ 2 =
        ((m : Real) ^ (-1 / 4 : Real)) *
          ((m : Real) ^ (-1 / 4 : Real)) by ring]
    rw [← Real.rpow_add hmReal]
    norm_num
  have hpowMul :
      (m : Real) * ((m : Real) ^ (-1 / 2 : Real)) =
        Real.sqrt (m : Real) := by
    calc
      (m : Real) * ((m : Real) ^ (-1 / 2 : Real)) =
          (m : Real) ^ (1 : Real) *
            ((m : Real) ^ (-1 / 2 : Real)) := by rw [Real.rpow_one]
      _ = (m : Real) ^ ((1 : Real) + (-1 / 2 : Real)) :=
        (Real.rpow_add hmReal _ _).symm
      _ = Real.sqrt (m : Real) := by
        norm_num
        exact (Real.sqrt_eq_rpow (m : Real)).symm
  have htSq : harper1144GaussianFenceChernoff m ^ 2 =
      64 * ((m : Real) ^ (-1 / 2 : Real)) := by
    unfold harper1144GaussianFenceChernoff
    rw [mul_pow, hpowSq]
    norm_num
  rw [htSq]
  calc
    V * (64 * ((m : Real) ^ (-1 / 2 : Real))) / 2 <=
        ((m : Real) / 2) *
          (64 * ((m : Real) ^ (-1 / 2 : Real))) / 2 := by
      gcongr
    _ = 16 * Real.sqrt (m : Real) := by rw [← hpowMul]; ring


theorem harper1144GaussianFence_exponent_le
    {m : Nat} (hm : 0 < m) {V : Real} (hV0 : 0 <= V)
    (hV : V <= (m : Real) / 2) :
    -harper1144GaussianFenceChernoff m *
          harper1144GaussianFenceDepth m +
        V * harper1144GaussianFenceChernoff m ^ 2 / 2 <=
      -112 * Real.sqrt (m : Real) := by
  rw [neg_mul]
  have hdepth := harper1144GaussianFenceChernoff_mul_depth hm
  have henergy := harper1144GaussianFence_variance_energy_le hm hV0 hV
  nlinarith



theorem harper1144GaussianFence_affineWeight_le
    {m : Nat} (hm : 0 < m) :
    (1 / 2 : Real) + 2 + harper1144GaussianFenceDepth m +
        1 / harper1144GaussianFenceChernoff m <=
      20 * (m : Real) := by
  have hmReal : 0 < (m : Real) := by exact_mod_cast hm
  have hmOne : (1 : Real) <= m := by exact_mod_cast hm
  have hthreeQuarter :
      (m : Real) ^ (3 / 4 : Real) <= (m : Real) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hmOne (by norm_num :
        (3 / 4 : Real) <= 1)
  have honeQuarter :
      (m : Real) ^ (1 / 4 : Real) <= (m : Real) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hmOne (by norm_num :
        (1 / 4 : Real) <= 1)
  have htInv : 1 / harper1144GaussianFenceChernoff m =
      ((m : Real) ^ (1 / 4 : Real)) / 8 := by
    unfold harper1144GaussianFenceChernoff
    rw [show (-1 / 4 : Real) = -(1 / 4 : Real) by norm_num,
      Real.rpow_neg hmReal.le]
    field_simp [(Real.rpow_pos_of_pos hmReal (1 / 4 : Real)).ne']
  rw [htInv]
  unfold harper1144GaussianFenceDepth
    harper1144GaussianLogFencePower
  nlinarith


theorem harper1144Gaussian_prefixVariance_le
    {m q : Nat} (variance : Fin (m + q) -> NNReal)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    ((List.ofFn (fun i : Fin m =>
        variance (Fin.castAdd q i))).sum : Real) <=
      (m : Real) / 2 := by
  calc
    ((List.ofFn (fun i : Fin m =>
        variance (Fin.castAdd q i))).sum : Real) =
        ∑ i : Fin m, (variance (Fin.castAdd q i) : Real) := by
      simp [List.sum_ofFn]
    _ <= ∑ _i : Fin m, (1 / 2 : Real) := by
      exact Finset.sum_le_sum fun i _hi => by exact_mod_cast hupper _
    _ = (m : Real) / 2 := by simp; ring


theorem gaussianWalkDeepAtSplit_fence_probability_le
    (m q : Nat) (hm : 0 < m) (hq : 0 < q)
    (variance : Fin (m + q) -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin (m + q) =>
      gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtSplitSet m q (1 / 2)
          (harper1144GaussianFenceDepth m)) <=
      (1280 * (m : Real) / Real.sqrt (q : Real)) *
        Real.exp (-112 * Real.sqrt (m : Real)) := by
  let V : Real :=
    ((List.ofFn (fun i : Fin m =>
      variance (Fin.castAdd q i))).sum : Real)
  have hV0 : 0 <= V := by dsimp only [V]; positivity
  have hV : V <= (m : Real) / 2 := by
    exact harper1144Gaussian_prefixVariance_le variance hupper
  have ha : 0 <= harper1144GaussianFenceDepth m := by
    unfold harper1144GaussianFenceDepth
      harper1144GaussianLogFencePower
    positivity
  have ht : 0 < harper1144GaussianFenceChernoff m := by
    unfold harper1144GaussianFenceChernoff
    positivity
  have hmain := gaussianWalkDeepAtSplit_probability_le_exp
    m q hq variance (x := (1 / 2 : Real))
    (a := harper1144GaussianFenceDepth m)
    (t := harper1144GaussianFenceChernoff m)
    (by norm_num) ha ht hlower hupper
  have hweight := harper1144GaussianFence_affineWeight_le hm
  have hexponent := harper1144GaussianFence_exponent_le hm hV0 hV
  have hsqrtq : 0 < Real.sqrt (q : Real) := by positivity
  calc
    (Measure.pi (fun i : Fin (m + q) =>
      gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtSplitSet m q (1 / 2)
          (harper1144GaussianFenceDepth m)) <=
      (64 / Real.sqrt (q : Real)) *
        ((1 / 2 : Real) + 2 + harper1144GaussianFenceDepth m +
          1 / harper1144GaussianFenceChernoff m) *
        Real.exp (-harper1144GaussianFenceChernoff m *
            harper1144GaussianFenceDepth m +
          V * harper1144GaussianFenceChernoff m ^ 2 / 2) := by
        simpa only [V] using hmain
    _ <= (64 / Real.sqrt (q : Real)) * (20 * (m : Real)) *
        Real.exp (-112 * Real.sqrt (m : Real)) := by
      gcongr
    _ = (1280 * (m : Real) / Real.sqrt (q : Real)) *
        Real.exp (-112 * Real.sqrt (m : Real)) := by ring



theorem exp_neg_112_sqrt_nat_le_inv_fourth
    {m : Nat} (hm : 0 < m) :
    Real.exp (-112 * Real.sqrt (m : Real)) <=
      Real.exp (-56) * (((m : Real) ^ 4)⁻¹) := by
  have hmReal : 0 < (m : Real) := by exact_mod_cast hm
  have hmOne : (1 : Real) <= m := by exact_mod_cast hm
  have hsqrtPos : 0 < Real.sqrt (m : Real) := Real.sqrt_pos.2 hmReal
  have hsqrtOne : (1 : Real) <= Real.sqrt (m : Real) := by
    have hsq := Real.sq_sqrt hmReal.le
    nlinarith [Real.sqrt_nonneg (m : Real)]
  have hlogBase := Real.log_le_sub_one_of_pos hsqrtPos
  have hlog : Real.log (m : Real) <=
      2 * (Real.sqrt (m : Real) - 1) := by
    rw [Real.log_sqrt hmReal.le] at hlogBase
    linarith
  have hexponent :
      -112 * Real.sqrt (m : Real) <=
        -56 - 4 * Real.log (m : Real) := by
    nlinarith
  calc
    Real.exp (-112 * Real.sqrt (m : Real)) <=
        Real.exp (-56 - 4 * Real.log (m : Real)) :=
      Real.exp_le_exp.mpr hexponent
    _ = Real.exp (-56) * (((m : Real) ^ 4)⁻¹) := by
      rw [show -56 - 4 * Real.log (m : Real) =
          -56 + -(4 * Real.log (m : Real)) by ring,
        Real.exp_add]
      congr 1
      rw [Real.exp_neg]
      congr 1
      simpa only [Nat.cast_ofNat, Real.exp_log hmReal] using
        Real.exp_nat_mul (Real.log (m : Real)) 4



theorem inv_sqrt_le_two_mul_div_sqrt_add
    {m q : Nat} (hm : 0 < m) (hq : 0 < q) :
    (Real.sqrt (q : Real))⁻¹ <=
      2 * (m : Real) / Real.sqrt ((m + q : Nat) : Real) := by
  have hqReal : 0 < (q : Real) := by exact_mod_cast hq
  have hnReal : 0 < ((m + q : Nat) : Real) := by positivity
  have hsqrtq : 0 < Real.sqrt (q : Real) := Real.sqrt_pos.2 hqReal
  have hsqrtn : 0 < Real.sqrt ((m + q : Nat) : Real) :=
    Real.sqrt_pos.2 hnReal
  have hmq : ((m + q : Nat) : Real) <=
      (2 * (m : Real) * Real.sqrt (q : Real)) ^ 2 := by
    have hsq := Real.sq_sqrt hqReal.le
    have hmNat : m <= m ^ 2 * q := by
      have hmqOne : 1 <= m * q := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.ne_of_gt hm) (Nat.ne_of_gt hq))
      calc
        m = m * 1 := by omega
        _ <= m * (m * q) := Nat.mul_le_mul_left m hmqOne
        _ = m ^ 2 * q := by ring
    have hqNat : q <= m ^ 2 * q := by
      have hmSqOne : 1 <= m ^ 2 := Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero 2 (Nat.ne_of_gt hm))
      calc
        q = 1 * q := by omega
        _ <= (m ^ 2) * q := Nat.mul_le_mul_right q hmSqOne
    have hnat : m + q <= 4 * m ^ 2 * q := by
      calc
        m + q <= m ^ 2 * q + m ^ 2 * q := Nat.add_le_add hmNat hqNat
        _ = 2 * (m ^ 2 * q) := by ring
        _ <= 4 * (m ^ 2 * q) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * m ^ 2 * q := by ring
    rw [mul_pow]
    nlinarith [show ((m + q : Nat) : Real) <=
        4 * (m : Real) ^ 2 * (q : Real) by exact_mod_cast hnat]
  have hsqrt : Real.sqrt ((m + q : Nat) : Real) <=
      2 * (m : Real) * Real.sqrt (q : Real) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · simpa only [sq] using hmq
  rw [inv_eq_one_div]
  exact (div_le_div_iff₀ hsqrtq hsqrtn).2 (by
    simpa only [one_mul, mul_assoc] using hsqrt)



theorem gaussianWalkDeepAtSplit_fence_probability_le_invSq
    (m q : Nat) (hm : 0 < m) (hq : 0 < q)
    (variance : Fin (m + q) -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin (m + q) =>
      gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtSplitSet m q (1 / 2)
          (harper1144GaussianFenceDepth m)) <=
      (2560 * Real.exp (-56) /
          Real.sqrt ((m + q : Nat) : Real)) *
        (((m : Real) ^ 2)⁻¹) := by
  have hbase := gaussianWalkDeepAtSplit_fence_probability_le
    m q hm hq variance hlower hupper
  have hexp := exp_neg_112_sqrt_nat_le_inv_fourth hm
  have hsuffix := inv_sqrt_le_two_mul_div_sqrt_add hm hq
  have hmReal : 0 < (m : Real) := by exact_mod_cast hm
  have hsqrtq : 0 < Real.sqrt (q : Real) := by positivity
  have hsqrtn : 0 < Real.sqrt ((m + q : Nat) : Real) := by positivity
  calc
    (Measure.pi (fun i : Fin (m + q) =>
      gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtSplitSet m q (1 / 2)
          (harper1144GaussianFenceDepth m)) <=
      (1280 * (m : Real) / Real.sqrt (q : Real)) *
        Real.exp (-112 * Real.sqrt (m : Real)) := hbase
    _ <= (1280 * (m : Real) *
          (2 * (m : Real) / Real.sqrt ((m + q : Nat) : Real))) *
        (Real.exp (-56) * (((m : Real) ^ 4)⁻¹)) := by
      rw [div_eq_mul_inv]
      gcongr
    _ = (2560 * Real.exp (-56) /
          Real.sqrt ((m + q : Nat) : Real)) *
        (((m : Real) ^ 2)⁻¹) := by
      field_simp
      ring




def gaussianWalkDeepAtTimeSet (n m : Nat) (x a : Real) :
    Set (Fin n -> Real) :=
  {omega | Problem520.gaussianWalkSurvives n x omega ∧
    harper1144GaussianPrefixNat omega m <= -a}




theorem sum_harperFinSplit_fst_eq_prefixNat
    {m q : Nat} (omega : Fin (m + q) -> Real) :
    (∑ i, (harperFinSplit omega).1 i) =
      harper1144GaussianPrefixNat omega m := by
  calc
    (∑ i, (harperFinSplit omega).1 i) =
        ∑ i : Fin m, harper1144GaussianZeroExtend omega i.val := by
      apply Finset.sum_congr rfl
      intro i _hi
      simp only [harperFinSplit]
      rw [harper1144GaussianZeroExtend_eq omega (by omega)]
      congr 1
    _ = ∑ i ∈ Finset.range m,
        harper1144GaussianZeroExtend omega i :=
      Fin.sum_univ_eq_sum_range
        (fun i : Nat => harper1144GaussianZeroExtend omega i) m
    _ = harper1144GaussianPrefixNat omega m := rfl

theorem gaussianWalkDeepAtSplitSet_eq_timeSet
    (m q : Nat) (x a : Real) :
    gaussianWalkDeepAtSplitSet m q x a =
      gaussianWalkDeepAtTimeSet (m + q) m x a := by
  ext omega
  rw [show (omega ∈ gaussianWalkDeepAtSplitSet m q x a) ↔
      Problem520.gaussianWalkSurvives (m + q) x omega ∧
        (∑ i, (harperFinSplit omega).1 i) <= -a by rfl]
  rw [sum_harperFinSplit_fst_eq_prefixNat]
  rfl


theorem gaussianWalkDeepAtTime_fence_probability_le_invSq
    (n m : Nat) (hm : 0 < m) (hmn : m < n)
    (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (gaussianWalkDeepAtTimeSet n m (1 / 2)
          (harper1144GaussianFenceDepth m)) <=
      (2560 * Real.exp (-56) / Real.sqrt (n : Real)) *
        (((m : Real) ^ 2)⁻¹) := by
  obtain ⟨q, rfl : n = m + q⟩ := Nat.exists_eq_add_of_le hmn.le
  have hq : 0 < q := by omega
  rw [← gaussianWalkDeepAtSplitSet_eq_timeSet]
  exact gaussianWalkDeepAtSplit_fence_probability_le_invSq
    m q hm hq variance hlower hupper



theorem sum_Ico_inv_nat_sq_le_two (n : Nat) :
    (∑ m ∈ Finset.Ico 1 n, (((m : Real) ^ 2)⁻¹)) <= 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := Problem520.sum_range_inv_nat_succ_sq_le_two (n - 1)
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h


def gaussianWalkDeepBeforeTerminalSet (n : Nat) : Set (Fin n -> Real) :=
  ⋃ m ∈ Finset.Ico 1 n,
    gaussianWalkDeepAtTimeSet n m (1 / 2)
      (harper1144GaussianFenceDepth m)




theorem gaussianWalkDeepBeforeTerminal_probability_le
    (n : Nat) (hn : 0 < n) (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (gaussianWalkDeepBeforeTerminalSet n) <=
      5120 * Real.exp (-56) / Real.sqrt (n : Real) := by
  let P : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  let C : Real := 2560 * Real.exp (-56) / Real.sqrt (n : Real)
  have hC : 0 <= C := by dsimp only [C]; positivity
  calc
    P.real (gaussianWalkDeepBeforeTerminalSet n) <=
        ∑ m ∈ Finset.Ico 1 n,
          P.real (gaussianWalkDeepAtTimeSet n m (1 / 2)
            (harper1144GaussianFenceDepth m)) := by
      unfold gaussianWalkDeepBeforeTerminalSet
      exact measureReal_biUnion_finset_le _ _
    _ <= ∑ m ∈ Finset.Ico 1 n, C * (((m : Real) ^ 2)⁻¹) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' := Finset.mem_Ico.mp hm
      exact gaussianWalkDeepAtTime_fence_probability_le_invSq
        n m hm'.1 hm'.2 variance hlower hupper
    _ = C * ∑ m ∈ Finset.Ico 1 n, (((m : Real) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
    _ <= C * 2 := mul_le_mul_of_nonneg_left
      (sum_Ico_inv_nat_sq_le_two n) hC
    _ = 5120 * Real.exp (-56) / Real.sqrt (n : Real) := by
      dsimp only [C]
      ring




def gaussianWalkTerminalDeepSet (n : Nat) (a : Real) :
    Set (Fin n -> Real) :=
  {omega | (∑ i, omega i) <= -a}


theorem gaussianWalkTerminalDeep_probability_eq
    (n : Nat) (variance : Fin n -> NNReal) (a : Real) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (gaussianWalkTerminalDeepSet n a) =
      (gaussianReal 0 (List.ofFn variance).sum).real (Set.Iic (-a)) := by
  let P : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  let S : (Fin n -> Real) -> Real := fun omega => ∑ i, omega i
  have hS : Measurable S :=
    Finset.measurable_sum _ fun i _hi => measurable_pi_apply i
  have hmap : P.map S = gaussianReal 0 (List.ofFn variance).sum := by
    simpa only [P, S] using map_pi_gaussianReal_sum_eq n variance
  rw [← hmap, map_measureReal_apply hS measurableSet_Iic]
  rfl



theorem gaussianWalkTerminalDeep_fence_probability_le
    (n : Nat) (hn : 0 < n) (variance : Fin n -> NNReal)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (gaussianWalkTerminalDeepSet n
          (harper1144GaussianFenceDepth n)) <=
      Real.exp (-56) / Real.sqrt (n : Real) := by
  let V : Real := (List.ofFn variance).sum
  have hV0 : 0 <= V := by dsimp only [V]; positivity
  have hV : V <= (n : Real) / 2 := by
    exact harper1144Gaussian_prefixVariance_le (m := n) (q := 0) variance hupper
  have ht : 0 < harper1144GaussianFenceChernoff n := by
    unfold harper1144GaussianFenceChernoff
    positivity
  have htail := gaussianReal_Iic_neg_le_exp
    (List.ofFn variance).sum
    (a := harper1144GaussianFenceDepth n)
    (t := harper1144GaussianFenceChernoff n) ht
  have hexponent := harper1144GaussianFence_exponent_le hn hV0 hV
  have hpoly := exp_neg_112_sqrt_nat_le_inv_fourth hn
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hsqrtPos : 0 < Real.sqrt (n : Real) := Real.sqrt_pos.2 hnReal
  have hsqrtLeN : Real.sqrt (n : Real) <= (n : Real) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · exact hnReal.le
    · have hnOne : (1 : Real) <= n := by exact_mod_cast hn
      nlinarith
  have hnLeFourth : (n : Real) <= (n : Real) ^ 4 := by
    have hnOne : (1 : Real) <= n := by exact_mod_cast hn
    let x : Real := n
    have hx0 : 0 <= x := by
      dsimp only [x]
      positivity
    have hx1 : 0 <= x - 1 := by
      dsimp only [x]
      linarith
    have hpoly : 0 <= x ^ 2 + x + 1 := by
      nlinarith [sq_nonneg x]
    have hfactor : 0 <= x * (x - 1) * (x ^ 2 + x + 1) :=
      mul_nonneg (mul_nonneg hx0 hx1) hpoly
    dsimp only [x] at hfactor
    nlinarith
  have hinv : (((n : Real) ^ 4)⁻¹) <=
      1 / Real.sqrt (n : Real) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hsqrtPos (hsqrtLeN.trans hnLeFourth)
  calc
    (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (gaussianWalkTerminalDeepSet n
          (harper1144GaussianFenceDepth n)) =
      (gaussianReal 0 (List.ofFn variance).sum).real
        (Set.Iic (-harper1144GaussianFenceDepth n)) :=
      gaussianWalkTerminalDeep_probability_eq n variance _
    _ <= Real.exp (-harper1144GaussianFenceChernoff n *
          harper1144GaussianFenceDepth n +
        V * harper1144GaussianFenceChernoff n ^ 2 / 2) := by
      simpa only [V] using htail
    _ <= Real.exp (-112 * Real.sqrt (n : Real)) :=
      Real.exp_le_exp.mpr hexponent
    _ <= Real.exp (-56) * (((n : Real) ^ 4)⁻¹) := hpoly
    _ <= Real.exp (-56) * (1 / Real.sqrt (n : Real)) := by
      gcongr
    _ = Real.exp (-56) / Real.sqrt (n : Real) := by ring





theorem flat_diff_auxFence_subset_deepBeforeTerminal_union_terminal
    (n : Nat) :
    Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) \
        harper1144GaussianLogAuxFenceEvent n 16 ⊆
      gaussianWalkDeepBeforeTerminalSet n ∪
        gaussianWalkTerminalDeepSet n
          (harper1144GaussianFenceDepth n) := by
  intro omega homega
  rcases homega with ⟨hflat, hfence⟩
  simp only [harper1144GaussianLogAuxFenceEvent, Set.mem_setOf_eq,
    not_forall, not_le] at hfence
  obtain ⟨k, hk⟩ := hfence
  let m : Nat := k.val + 1
  have hmPos : 0 < m := by
    dsimp only [m]
    omega
  have hpref : harper1144GaussianPrefixNat omega m <
      -harper1144GaussianFenceDepth m := by
    dsimp only [m]
    rw [harper1144GaussianPrefixNat_eq_partialSum omega k]
    simpa only [harper1144GaussianFenceDepth, neg_mul] using hk
  by_cases hmTerminal : m < n
  · left
    simp only [gaussianWalkDeepBeforeTerminalSet, Set.mem_iUnion]
    refine ⟨m, Finset.mem_Ico.mpr ⟨hmPos, hmTerminal⟩, ?_⟩
    exact ⟨hflat, hpref.le⟩
  · right
    have hmLe : m <= n := by
      dsimp only [m]
      omega
    have hmEq : m = n := Nat.le_antisymm hmLe (Nat.le_of_not_gt hmTerminal)
    have hprefn : harper1144GaussianPrefixNat omega n <
        -harper1144GaussianFenceDepth n := by
      simpa only [hmEq] using hpref
    have hterminal : (∑ i : Fin n, omega i) <
        -harper1144GaussianFenceDepth n := by
      rw [← harper1144GaussianPrefixNat_eq_sum_fin omega]
      exact hprefn
    exact hterminal.le



theorem flat_diff_auxFence_probability_le
    (n : Nat) (hn : 0 < n) (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) \
          harper1144GaussianLogAuxFenceEvent n 16) <=
      5121 * Real.exp (-56) / Real.sqrt (n : Real) := by
  let P : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  have hbefore := gaussianWalkDeepBeforeTerminal_probability_le
    n hn variance hlower hupper
  have hterminal := gaussianWalkTerminalDeep_fence_probability_le
    n hn variance hupper
  calc
    P.real (Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) \
        harper1144GaussianLogAuxFenceEvent n 16) <=
      P.real (gaussianWalkDeepBeforeTerminalSet n ∪
        gaussianWalkTerminalDeepSet n
          (harper1144GaussianFenceDepth n)) :=
      measureReal_mono
        (flat_diff_auxFence_subset_deepBeforeTerminal_union_terminal n)
    _ <= P.real (gaussianWalkDeepBeforeTerminalSet n) +
        P.real (gaussianWalkTerminalDeepSet n
          (harper1144GaussianFenceDepth n)) := measureReal_union_le _ _
    _ <= 5120 * Real.exp (-56) / Real.sqrt (n : Real) +
        Real.exp (-56) / Real.sqrt (n : Real) :=
      (add_le_add) hbefore hterminal
    _ = 5121 * Real.exp (-56) / Real.sqrt (n : Real) := by ring





theorem harper1144GaussianFence_error_constant_le :
    5121 * Real.exp (-56) <= Real.exp (-2) / 4 := by
  have htwo : (2 : Real) <= Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : Real)
  have hpow : (2 : Real) ^ 54 <= (Real.exp 1) ^ 54 := by
    gcongr
  have hexp54 : Real.exp (54 : Real) = (Real.exp 1) ^ 54 := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, mul_one] using
      (Real.exp_nat_mul (1 : Real) 54)
  have hnum : (20484 : Real) <= (2 : Real) ^ 54 := by norm_num
  have hbig : (20484 : Real) <= Real.exp 54 := by
    rw [hexp54]
    exact hnum.trans hpow
  rw [show (-2 : Real) = -56 + 54 by norm_num, Real.exp_add]
  calc
    5121 * Real.exp (-56) <=
        (Real.exp 54 / 4) * Real.exp (-56) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · positivity
    _ = Real.exp (-56) * Real.exp 54 / 4 := by ring



theorem quarter_exp_neg_two_div_sqrt_le_flat_inter_auxFence
    (n : Nat) (hn : 0 < n) (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    Real.exp (-2) / (4 * Real.sqrt (n : Real)) <=
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) ∩
          harper1144GaussianLogAuxFenceEvent n 16) := by
  let P : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  let A := Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real)
  let F := harper1144GaussianLogAuxFenceEvent n 16
  have hflat :=
    half_exp_neg_two_div_sqrt_le_gaussianVarianceWalk_probability_fin
      n hn variance hlower hupper
  have herror := flat_diff_auxFence_probability_le
    n hn variance hlower hupper
  have hsqrtPos : 0 < Real.sqrt (n : Real) := by
    apply Real.sqrt_pos.2
    exact_mod_cast hn
  have hconstant := harper1144GaussianFence_error_constant_le
  have herror' : P.real (A \ F) <=
      Real.exp (-2) / (4 * Real.sqrt (n : Real)) := by
    calc
      P.real (A \ F) <=
          5121 * Real.exp (-56) / Real.sqrt (n : Real) := by
        simpa only [P, A, F] using herror
      _ <= (Real.exp (-2) / 4) / Real.sqrt (n : Real) :=
        div_le_div_of_nonneg_right hconstant hsqrtPos.le
      _ = Real.exp (-2) / (4 * Real.sqrt (n : Real)) := by ring
  have hcover : A ⊆ (A ∩ F) ∪ (A \ F) := by
    intro omega homega
    by_cases hfence : omega ∈ F
    · exact Or.inl ⟨homega, hfence⟩
    · exact Or.inr ⟨homega, hfence⟩
  have hsplit : P.real A <= P.real (A ∩ F) + P.real (A \ F) :=
    (measureReal_mono hcover).trans (measureReal_union_le _ _)
  have hflat' : Real.exp (-2) / (2 * Real.sqrt (n : Real)) <=
      P.real A := by
    simpa only [P, A] using hflat
  let c : Real := Real.exp (-2) / (4 * Real.sqrt (n : Real))
  have hflatC : 2 * c <= P.real A := by
    calc
      2 * c = Real.exp (-2) / (2 * Real.sqrt (n : Real)) := by
        dsimp only [c]
        ring
      _ <= P.real A := hflat'
  have herrorC : P.real (A \ F) <= c := by
    simpa only [c] using herror'
  change c <= P.real (A ∩ F)
  linarith



theorem exp_neg_certificateBudget_div_sqrt_le_gaussianLogBallotCore
    (n : Nat) (hn : 0 < n) (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget) /
        (4 * Real.sqrt (n : Real)) <=
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (harper1144GaussianLogBallotCoreEvent n) := by
  let P : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  let A := Problem520.gaussianWalkSurvivalSet n (1 / 2 : Real) ∩
    harper1144GaussianLogAuxFenceEvent n 16
  let G := harper1144GaussianLogBallotCoreEvent n
  let B := harper1144GaussianLogFenceCertificateBudget
  have hsource := quarter_exp_neg_two_div_sqrt_le_flat_inter_auxFence
    n hn variance hlower hupper
  have hcompare := pi_gaussianReal_flat_inter_auxFence_le_exp_mul_core
    variance hlower hupper
  have hcompareReal : P.real A <= Real.exp B * P.real G := by
    calc
      P.real A = (P A).toReal := measureReal_def P A
      _ <= (ENNReal.ofReal (Real.exp B) * P G).toReal :=
        ENNReal.toReal_mono (by finiteness) (by
          simpa only [P, A, G, B] using hcompare)
      _ = Real.exp B * P.real G := by
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_pos B).le]
        rfl
  have hsourceReal : Real.exp (-2) / (4 * Real.sqrt (n : Real)) <=
      P.real A := by
    simpa only [P, A] using hsource
  have hdiv :
      (Real.exp (-2) / (4 * Real.sqrt (n : Real))) / Real.exp B <=
        P.real G := by
    apply (div_le_iff₀ (Real.exp_pos B)).2
    calc
      Real.exp (-2) / (4 * Real.sqrt (n : Real)) <=
          Real.exp B * P.real G := hsourceReal.trans hcompareReal
      _ = P.real G * Real.exp B := mul_comm _ _
  change Real.exp (-2 - B) / (4 * Real.sqrt (n : Real)) <= P.real G
  rw [Real.exp_sub]
  convert hdiv using 1 <;> ring





theorem
    exists_three_eighths_mul_exp_neg_certificateBudget_div_sqrt_le_harper1144LogBallot :
    ∃ J : Nat, ∀ d start : Nat, J + d <= start -> ∀ n : Nat, 0 < n ->
      ∀ y : Nat, Problem520.harperBlockEndpoint (start + n) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
          64 * (1 / 2 : Real) ^ start <=
              (1 / 2 : Real) *
                (Real.exp
                    (-2 - harper1144GaussianLogFenceCertificateBudget) /
                  (4 * Real.sqrt (n : Real))) ->
            (3 / 8 : Real) *
                (Real.exp
                    (-2 - harper1144GaussianLogFenceCertificateBudget) /
                  (4 * Real.sqrt (n : Real))) <=
              (Problem520.harperTiltedCubeLaw y t).real
                (harper1144LogBallotCubeEvent y start n t) := by
  obtain ⟨Jtransfer, htransfer⟩ :=
    exists_three_eighths_mul_gaussianLogBallot_le_tiltedLogBallot
  obtain ⟨Jvar, hvar⟩ :=
    Problem520.exists_harperScheduledCentralBandVarianceVector_quarter_half
  refine ⟨max 16 (max Jtransfer Jvar), ?_⟩
  intro d start hstart n hn y hy t htLower htUpper hbudget
  have hstart16 : 16 <= start := by omega
  have hstart8 : 8 <= start := by omega
  have hstartTransfer : Jtransfer + d <= start := by omega
  have hstartVar : Jvar + d <= start := by omega
  let variance : Fin n -> NNReal := fun i =>
    Problem520.harperLinearBlockVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t
  let Q : Measure (Fin n -> Real) :=
    Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))
  let coreMass : Real :=
    Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget) /
      (4 * Real.sqrt (n : Real))
  have hvarianceVector := hvar d start hstartVar n y hy t htLower htUpper
    (fun _i : Fin n => t) (by intro i; simp)
  have hlower : ∀ i, (1 / 4 : NNReal) <= variance i := by
    intro i
    exact_mod_cast (hvarianceVector i).1.le
  have hupper : ∀ i, variance i <= (1 / 2 : NNReal) := by
    intro i
    exact_mod_cast (hvarianceVector i).2.le
  have hcore : coreMass <=
      Q.real (harper1144GaussianLogBallotCoreEvent n) := by
    simpa only [coreMass, Q] using
      exp_neg_certificateBudget_div_sqrt_le_gaussianLogBallotCore
        n hn variance hlower hupper
  have hcontracted : coreMass <=
      Q.real (harper1144ContractedGaussianLogBallotEvent start n) :=
    hcore.trans (measureReal_mono
      (harper1144GaussianLogBallotCoreEvent_subset_contracted hstart16))
  have hvarianceUpperReal : ∀ i : Fin n,
      Problem520.harperLinearBlockVariance y
          (Problem520.harperScheduledPrimeBlock y
            (start + (i : Nat))) t t <= (1 / 2 : Real) := by
    intro i
    exact (hvarianceVector i).2.le
  have hbox :
      Q.real (Problem520.harperCoordinateBox
        (Problem520.harperScheduledModerateRadius start n))ᶜ <=
        64 * (1 / 2 : Real) ^ start := by
    simpa only [Q, variance, Problem520.harperGaussianBlockLaw] using
      harperScheduledGaussianProductMeasure_box_compl_le
        t hstart8 hvarianceUpperReal
  have hboxBudget :
      Q.real (Problem520.harperCoordinateBox
        (Problem520.harperScheduledModerateRadius start n))ᶜ <=
        (1 / 2 : Real) * coreMass :=
    hbox.trans (by simpa only [coreMass] using hbudget)
  have hmain := htransfer d start hstartTransfer n y hy t htLower htUpper
    coreMass
  simpa only [Q, variance, coreMass,
    Problem520.harperGaussianBlockLaw] using hmain hcontracted hboxBudget


theorem half_pow_clog_four_le_inv_sqrt
    {n : Nat} (hn : 0 < n) :
    (1 / 2 : Real) ^ Nat.clog 4 n <=
      1 / Real.sqrt (n : Real) := by
  let k := Nat.clog 4 n
  have hnpowNat : n <= 4 ^ k := by
    dsimp only [k]
    exact Nat.le_pow_clog (by norm_num) n
  have hnpowReal : (n : Real) <= (4 : Real) ^ k := by
    exact_mod_cast hnpowNat
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hsqrtPos : 0 < Real.sqrt (n : Real) := Real.sqrt_pos.2 hnReal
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
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hsqrtPos hsqrt



theorem exists_harperTerminalGuardStart_logFence_gaussian_box_budget :
    ∃ J₀ : Nat, ∀ J : Nat, J₀ <= J -> ∀ n : Nat, 0 < n ->
      64 * (1 / 2 : Real) ^ harperTerminalGuardStart J n <=
        (1 / 2 : Real) *
          (Real.exp
              (-2 - harper1144GaussianLogFenceCertificateBudget) /
            (4 * Real.sqrt (n : Real))) := by
  let ε : Real :=
    Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget) / 512
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  have hq : Tendsto (fun J : Nat => (1 / 2 : Real) ^ J)
      atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hevent : ∀ᶠ J : Nat in atTop, (1 / 2 : Real) ^ J < ε :=
    (tendsto_order.mp hq).2 ε hε
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨J₀, ?_⟩
  intro J hJ n hn
  have hfixed : (1 / 2 : Real) ^ J <= ε := (hJ₀ J hJ).le
  have hclog := half_pow_clog_four_le_inv_sqrt hn
  unfold harperTerminalGuardStart
  rw [pow_add]
  calc
    64 * ((1 / 2 : Real) ^ J *
          (1 / 2 : Real) ^ Nat.clog 4 n) <=
        64 * (ε * (1 / Real.sqrt (n : Real))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hfixed hclog (by positivity) hε.le
    _ = (1 / 2 : Real) *
        (Real.exp
            (-2 - harper1144GaussianLogFenceCertificateBudget) /
          (4 * Real.sqrt (n : Real))) := by
      dsimp only [ε]
      ring




theorem exists_harper1144LogBallotGuarded_oneHeight_lower :
    ∃ J : Nat, ∀ n : Nat, 0 < n ->
      let start := harperTerminalGuardStart J n
      let y := Problem520.harperBlockEndpoint (start + n)
      ∀ t ∈ harperLowerVerticalBand,
        (3 / 32 : Real) *
            Real.exp
              (-2 - harper1144GaussianLogFenceCertificateBudget) /
              Real.sqrt (n : Real) <=
          (Problem520.harperTiltedCubeLaw y t).real
            (harper1144LogBallotCubeEvent y start n t) := by
  obtain ⟨Jballot, hballot⟩ :=
    exists_three_eighths_mul_exp_neg_certificateBudget_div_sqrt_le_harper1144LogBallot
  obtain ⟨Jbox, hbox⟩ :=
    exists_harperTerminalGuardStart_logFence_gaussian_box_budget
  let J : Nat := max Jbox (Jballot + 1)
  refine ⟨J, ?_⟩
  intro n hn
  dsimp only
  let start := harperTerminalGuardStart J n
  let y := Problem520.harperBlockEndpoint (start + n)
  have hJbox : Jbox <= J := le_max_left _ _
  have hJballot : Jballot + 1 <= J := le_max_right _ _
  have hstartBallot : Jballot + 1 <= start :=
    hJballot.trans (Nat.le_add_right J (Nat.clog 4 n))
  have hbudget := hbox J hJbox n hn
  intro t ht
  have htBounds : (1 / 3 : Real) <= t ∧ t <= (1 / 2 : Real) := ht
  have htPositive : 0 < t := by linarith
  have htLower : (1 / 2 : Real) ^ (1 + 1) < |t| := by
    rw [abs_of_pos htPositive]
    norm_num
    linarith
  have htUpper : |t| <= (1 / 2 : Real) ^ (1 : Nat) := by
    rw [abs_of_pos htPositive]
    norm_num
    exact htBounds.2
  have hmain := hballot 1 start hstartBallot n hn y le_rfl t
    htLower htUpper hbudget
  calc
    (3 / 32 : Real) *
          Real.exp
            (-2 - harper1144GaussianLogFenceCertificateBudget) /
            Real.sqrt (n : Real) =
        (3 / 8 : Real) *
          (Real.exp
              (-2 - harper1144GaussianLogFenceCertificateBudget) /
            (4 * Real.sqrt (n : Real))) := by ring
    _ <= (Problem520.harperTiltedCubeLaw y t).real
          (harper1144LogBallotCubeEvent y start n t) := hmain


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperBivariateFejer.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

















noncomputable def harperBivariateCharacteristic
    (mu : Measure (Real × Real)) (z : Real × Real) : Complex :=
  charFunDual mu (harperTwoHeightProjection z.1 z.2)


noncomputable def harperBivariateSmoothRectangle
    (kappa : Measure Real) (mu : Measure (Real × Real))
    (a b c d : Real) : Real :=
  ∫ x,
    (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
      (cdf kappa (d - x.2) - cdf kappa (c - x.2)) ∂mu



noncomputable def harperFejerIntervalMultiplier
    (T a b v : Real) : Complex :=
  if v = 0 then 0 else
    (Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
        Complex.exp (((-v * a : Real) : Complex) * Complex.I)) *
      (Problem520.harperFejerTriangle (T⁻¹ * v) : Complex) /
        (-((v : Complex) * Complex.I))



noncomputable def harperBivariateFejerRectangleIntegrand
    (phi psi : (Real × Real) → Complex)
    (T a b c d : Real) (z : Real × Real) : Complex :=
  (phi z - psi z) *
    harperFejerIntervalMultiplier T a b z.1 *
      harperFejerIntervalMultiplier T c d z.2




def HarperBivariateFejerRectangleIdentity
    (mu nu : Measure (Real × Real)) (T : Real) : Prop :=
  ∀ a b c d : Real,
    (((harperBivariateSmoothRectangle
        (Problem520.harperFejerMeasureScaled T) mu a b c d -
      harperBivariateSmoothRectangle
        (Problem520.harperFejerMeasureScaled T) nu a b c d : Real) :
          Complex)) =
      ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) ^ (2 : Nat)) *
        ∫ z in Icc (-T) T ×ˢ Icc (-T) T,
          harperBivariateFejerRectangleIntegrand
            (harperBivariateCharacteristic mu)
            (harperBivariateCharacteristic nu) T a b c d z



theorem norm_harperFejerIntervalMultiplier_le
    (T a b v : Real) :
    ‖harperFejerIntervalMultiplier T a b v‖ ≤ |b - a| := by
  by_cases hv : v = 0
  · simp [harperFejerIntervalMultiplier, hv]
  have hIntBound :
      ‖∫ x in a..b,
          Complex.exp (((-v * x : Real) : Complex) * Complex.I)‖ ≤
        1 * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [Problem520.intervalIntegral_exp_neg_mul_I hv] at hIntBound
  have hquot :
      ‖(Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
          Complex.exp (((-v * a : Real) : Complex) * Complex.I)) /
            (-((v : Complex) * Complex.I))‖ ≤ |b - a| := by
    simpa only [one_mul] using hIntBound
  have htri0 : 0 ≤ Problem520.harperFejerTriangle (T⁻¹ * v) :=
    Problem520.harperFejerTriangle_nonneg _
  have htri1 : Problem520.harperFejerTriangle (T⁻¹ * v) ≤ 1 :=
    Problem520.harperFejerTriangle_le_one _
  rw [harperFejerIntervalMultiplier, if_neg hv]
  rw [show
      (Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
          Complex.exp (((-v * a : Real) : Complex) * Complex.I)) *
            (Problem520.harperFejerTriangle (T⁻¹ * v) : Complex) /
              (-((v : Complex) * Complex.I)) =
        ((Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
          Complex.exp (((-v * a : Real) : Complex) * Complex.I)) /
            (-((v : Complex) * Complex.I))) *
          (Problem520.harperFejerTriangle (T⁻¹ * v) : Complex) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htri0]
  exact (mul_le_mul hquot htri1 htri0 (abs_nonneg _)).trans_eq (mul_one _)

theorem norm_harperBivariateFejerRectangleIntegrand_le
    (phi psi : (Real × Real) → Complex)
    (T a b c d : Real) (z : Real × Real) :
    ‖harperBivariateFejerRectangleIntegrand phi psi T a b c d z‖ ≤
      ‖phi z - psi z‖ * |b - a| * |d - c| := by
  unfold harperBivariateFejerRectangleIntegrand
  rw [norm_mul, norm_mul]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (norm_harperFejerIntervalMultiplier_le T a b z.1)
      (norm_nonneg (phi z - psi z)))
    (norm_harperFejerIntervalMultiplier_le T c d z.2)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))





theorem abs_harperBivariateSmoothRectangle_sub_le_of_identity
    (mu nu : Measure (Real × Real))
    (T A B a b c d : Real)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hidentity : HarperBivariateFejerRectangleIdentity mu nu T)
    (hchar : ∀ z ∈ Icc (-T) T ×ˢ Icc (-T) T,
      ‖harperBivariateCharacteristic mu z -
          harperBivariateCharacteristic nu z‖ ≤
        A * (|z.1| + |z.2|) ^ (3 : Nat) +
          B * (|z.1| + |z.2|) ^ (4 : Nat)) :
    |harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) mu a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) nu a b c d| ≤
      (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (32 * A * T ^ (5 : Nat) + 64 * B * T ^ (6 : Nat)) := by
  let box : Set (Real × Real) := Icc (-T) T ×ˢ Icc (-T) T
  let phi := harperBivariateCharacteristic mu
  let psi := harperBivariateCharacteristic nu
  let f := harperBivariateFejerRectangleIntegrand phi psi T a b c d
  let lambda : Measure (Real × Real) := volume
  let M : Real := |b - a| * |d - c| *
    (A * (2 * T) ^ (3 : Nat) + B * (2 * T) ^ (4 : Nat))
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hfBound : ∀ z ∈ box, ‖f z‖ ≤ M := by
    intro z hz
    have hz1 : |z.1| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.1.1], hz.1.2⟩
    have hz2 : |z.2| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.2.1], hz.2.2⟩
    have hradius : |z.1| + |z.2| ≤ 2 * T := by linarith
    calc
      ‖f z‖ ≤ ‖phi z - psi z‖ * |b - a| * |d - c| :=
        norm_harperBivariateFejerRectangleIntegrand_le
          phi psi T a b c d z
      _ ≤ (A * (|z.1| + |z.2|) ^ (3 : Nat) +
            B * (|z.1| + |z.2|) ^ (4 : Nat)) *
          |b - a| * |d - c| := by
        gcongr
        exact hchar z hz
      _ ≤ (A * (2 * T) ^ (3 : Nat) + B * (2 * T) ^ (4 : Nat)) *
          |b - a| * |d - c| := by
        gcongr
      _ = M := by dsimp only [M]; ring
  have hboxFinite : lambda box < ∞ := by
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hnorm : ‖∫ z in box, f z ∂lambda‖ ≤ M * lambda.real box := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hboxFinite
    filter_upwards with z
    intro hz
    exact hfBound z hz
  have hboxVolume : lambda.real box = (2 * T) ^ (2 : Nat) := by
    dsimp only [lambda, box]
    rw [Measure.volume_eq_prod, Measure.real, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul]
    simp only [sub_neg_eq_add,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ T + T)]
    ring
  have hid := hidentity a b c d
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  change
    (2 * Real.pi)⁻¹ ^ (2 : Nat) * ‖∫ z in box, f z ∂lambda‖ ≤ _
  calc
    _ ≤ (2 * Real.pi)⁻¹ ^ (2 : Nat) * (M * lambda.real box) := by
      gcongr
    _ = (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (32 * A * T ^ (5 : Nat) + 64 * B * T ^ (6 : Nat)) := by
      rw [hboxVolume]
      dsimp only [M]
      ring







noncomputable def harperScheduledTwoHeightGaussianCharacteristic
    (y j : Nat) (t s : Real) (z : Real × Real) : Complex :=
  Complex.exp
    (-((harperTwoHeightProjectedBlockVariance y
      (Problem520.harperScheduledPrimeBlock y j) t s z.1 z.2 / 2 :
        Real) : Complex))



theorem norm_harperBivariateCharacteristic_scheduledVectorLaw_sub_gaussian_le
    (y j : Nat) (t s v w : Real)
    (hfrequency :
      2 * (|v| + |w|) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real)) :
    ‖harperBivariateCharacteristic
          (harperTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s) (v, w) -
        harperScheduledTwoHeightGaussianCharacteristic y j t s (v, w)‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (16 * (|v| + |w|) ^ (3 : Nat) +
          2 * (|v| + |w|) ^ (4 : Nat)) := by
  unfold harperBivariateCharacteristic
    harperScheduledTwoHeightGaussianCharacteristic
  exact
    norm_charFunDual_harperTwoHeightScheduledVectorLaw_sub_gaussian_le
      y j t s v w hfrequency




theorem abs_harperScheduledTwoHeightSmoothRectangle_sub_gaussian_le
    (y j : Nat) (t s : Real) (nu : Measure (Real × Real))
    (T a b c d : Real)
    (hT : 0 ≤ T)
    (hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hnu : ∀ z : Real × Real,
      harperBivariateCharacteristic nu z =
        harperScheduledTwoHeightGaussianCharacteristic y j t s z)
    (hidentity : HarperBivariateFejerRectangleIdentity
      (harperTwoHeightPrimeBlockVectorLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s) nu T) :
    |harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T)
          (harperTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s) a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) nu a b c d| ≤
      (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
          (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by
  let q : Real :=
    (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hchar : ∀ z ∈ Icc (-T) T ×ˢ Icc (-T) T,
      ‖harperBivariateCharacteristic
          (harperTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s) z -
        harperBivariateCharacteristic nu z‖ ≤
      (16 * q) * (|z.1| + |z.2|) ^ (3 : Nat) +
        (2 * q) * (|z.1| + |z.2|) ^ (4 : Nat) := by
    intro z hz
    have hz1 : |z.1| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.1.1], hz.1.2⟩
    have hz2 : |z.2| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.2.1], hz.2.2⟩
    have hwindow :
        2 * (|z.1| + |z.2|) ≤
          Real.sqrt (Problem520.harperBlockEndpoint j : Real) := by
      calc
        2 * (|z.1| + |z.2|) ≤ 4 * T := by linarith
        _ ≤ _ := hfrequency
    rw [hnu]
    have hbase :=
      norm_harperBivariateCharacteristic_scheduledVectorLaw_sub_gaussian_le
        y j t s z.1 z.2 hwindow
    calc
      _ ≤ q * (16 * (|z.1| + |z.2|) ^ (3 : Nat) +
          2 * (|z.1| + |z.2|) ^ (4 : Nat)) := by
        simpa only [q] using hbase
      _ = (16 * q) * (|z.1| + |z.2|) ^ (3 : Nat) +
          (2 * q) * (|z.1| + |z.2|) ^ (4 : Nat) := by ring
  have hbase := abs_harperBivariateSmoothRectangle_sub_le_of_identity
    (harperTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y j) t s) nu
    T (16 * q) (2 * q) a b c d hT (by positivity) (by positivity)
    hidentity hchar
  calc
    _ ≤ (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (32 * (16 * q) * T ^ (5 : Nat) +
          64 * (2 * q) * T ^ (6 : Nat)) := hbase
    _ = (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        q * (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by ring
    _ = _ := by rfl

end
end Problem1144
end Erdos

end
