import Conjectures.Erdos.P1144.Part33
import Conjectures.Erdos.P1144.Part21
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part25

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTwoHeightTilt.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section












noncomputable def harperTwoHeightPrimeNormalizer
    (p : Nat) (t s : Real) : Real :=
  ∫ b, Problem520.harperCoordinateFactor p t b *
    Problem520.harperCoordinateFactor p s b ∂Problem520.coin

theorem harperTwoHeightPrimeNormalizer_eq
    (p : Nat) (t s : Real) :
    harperTwoHeightPrimeNormalizer p t s =
      (Problem520.harperCoordinateFactor p t false *
          Problem520.harperCoordinateFactor p s false +
        Problem520.harperCoordinateFactor p t true *
          Problem520.harperCoordinateFactor p s true) / 2 := by
  unfold harperTwoHeightPrimeNormalizer
  rw [Problem520.integral_coin_bool]

theorem harperCoordinateFactor_false_eq_base_sub
    {p : Nat} (hp : p.Prime) (t : Real) :
    Problem520.harperCoordinateFactor p t false =
      1 + (p : Real)⁻¹ -
        2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real) := by
  rw [Problem520.harperCoordinateFactor,
    Problem520.harperEulerFactor_eq (fun _ => false) hp.pos]
  simp only [Problem520.ε, Bool.false_eq_true, if_false]
  ring

theorem harperCoordinateFactor_true_eq_base_add
    {p : Nat} (hp : p.Prime) (t : Real) :
    Problem520.harperCoordinateFactor p t true =
      1 + (p : Real)⁻¹ +
        2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real) := by
  rw [Problem520.harperCoordinateFactor,
    Problem520.harperEulerFactor_eq (fun _ => true) hp.pos]
  simp only [Problem520.ε, if_true]
  ring




theorem harperTwoHeightPrimeNormalizer_eq_correlation
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightPrimeNormalizer p t s =
      (1 + (p : Real)⁻¹) ^ (2 : Nat) +
        4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  have hsqrt : Real.sqrt (p : Real) ≠ 0 :=
    (Real.sqrt_pos.2 hpR).ne'
  have hsqrtSq : Real.sqrt (p : Real) ^ (2 : Nat) = (p : Real) :=
    Real.sq_sqrt hpR.le
  let A : Real := 1 + (p : Real)⁻¹
  let Bt : Real :=
    2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real)
  let Bs : Real :=
    2 * Real.cos (s * Real.log (p : Real)) / Real.sqrt (p : Real)
  have htfalse : Problem520.harperCoordinateFactor p t false = A - Bt := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => false) hp.pos]
    simp only [Problem520.ε, Bool.false_eq_true, if_false]
    dsimp [A, Bt]
    ring
  have httrue : Problem520.harperCoordinateFactor p t true = A + Bt := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => true) hp.pos]
    simp only [Problem520.ε, if_true]
    dsimp [A, Bt]
    ring
  have hsfalse : Problem520.harperCoordinateFactor p s false = A - Bs := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => false) hp.pos]
    simp only [Problem520.ε, Bool.false_eq_true, if_false]
    dsimp [A, Bs]
    ring
  have hstrue : Problem520.harperCoordinateFactor p s true = A + Bs := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => true) hp.pos]
    simp only [Problem520.ε, if_true]
    dsimp [A, Bs]
    ring
  have hBtBs :
      Bt * Bs =
        4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ := by
    dsimp [Bt, Bs]
    field_simp [hsqrt]
    rw [hsqrtSq]
    ring
  rw [harperTwoHeightPrimeNormalizer_eq, htfalse, httrue, hsfalse, hstrue]
  rw [show ((A - Bt) * (A - Bs) + (A + Bt) * (A + Bs)) / 2 =
      A ^ (2 : Nat) + Bt * Bs by ring, hBtBs]

theorem harperTwoHeightPrimeNormalizer_pos
    {p : Nat} (hp : p.Prime) (t s : Real) :
    0 < harperTwoHeightPrimeNormalizer p t s := by
  rw [harperTwoHeightPrimeNormalizer_eq]
  exact div_pos
    (add_pos
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t false)
        (Problem520.harperCoordinateFactor_pos hp s false))
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t true)
        (Problem520.harperCoordinateFactor_pos hp s true)))
    (by norm_num)



noncomputable def harperTwoHeightPrimeCorrelation
    (p : Nat) (t s : Real) : Real :=
  harperTwoHeightPrimeNormalizer p t s /
    (1 + (p : Real)⁻¹) ^ (2 : Nat)

theorem harperTwoHeightPrimeCorrelation_eq
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightPrimeCorrelation p t s =
      1 +
        (4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹) /
            (1 + (p : Real)⁻¹) ^ (2 : Nat) := by
  unfold harperTwoHeightPrimeCorrelation
  rw [harperTwoHeightPrimeNormalizer_eq_correlation hp]
  have hden : (1 + (p : Real)⁻¹) ^ (2 : Nat) ≠ 0 := by positivity
  field_simp [hden]

theorem harperTwoHeightPrimeCorrelation_pos
    {p : Nat} (hp : p.Prime) (t s : Real) :
    0 < harperTwoHeightPrimeCorrelation p t s := by
  unfold harperTwoHeightPrimeCorrelation
  exact div_pos (harperTwoHeightPrimeNormalizer_pos hp t s) (by positivity)

private theorem four_mul_div_one_add_sq_le_linear_add_twelve_sq
    {r c : Real} (hr : 0 <= r) (hc : -1 <= c) :
    4 * c * r / (1 + r) ^ (2 : Nat) <=
      4 * c * r + 12 * r ^ (2 : Nat) := by
  have hden : 0 < (1 + r) ^ (2 : Nat) := by positivity
  have hdelta : 0 <= (1 + r) ^ (2 : Nat) - 1 := by nlinarith
  have hcmul :
      -(1 + r) ^ (2 : Nat) + 1 <=
        c * ((1 + r) ^ (2 : Nat) - 1) := by
    have := mul_le_mul_of_nonneg_right hc hdelta
    nlinarith
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg r, mul_nonneg hr (sq_nonneg r)]



theorem log_harperTwoHeightPrimeCorrelation_le
    {p : Nat} (hp : p.Prime) (t s : Real) :
    Real.log (harperTwoHeightPrimeCorrelation p t s) <=
      4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ +
        12 * (p : Real)⁻¹ ^ (2 : Nat) := by
  let ct := Real.cos (t * Real.log (p : Real))
  let cs := Real.cos (s * Real.log (p : Real))
  let r := (p : Real)⁻¹
  have hr : 0 <= r := by positivity
  have habs : |ct * cs| <= 1 := by
    calc
      |ct * cs| = |ct| * |cs| := abs_mul _ _
      _ <= 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
        (Real.abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hc : -1 <= ct * cs := (abs_le.mp habs).1
  have hlinear :
      harperTwoHeightPrimeCorrelation p t s - 1 <=
        4 * ct * cs * r + 12 * r ^ (2 : Nat) := by
    rw [harperTwoHeightPrimeCorrelation_eq hp]
    simp only [add_sub_cancel_left]
    simpa only [ct, cs, r, mul_assoc] using
      (four_mul_div_one_add_sq_le_linear_add_twelve_sq hr hc)
  exact (Real.log_le_sub_one_of_pos
    (harperTwoHeightPrimeCorrelation_pos hp t s)).trans (by
      simpa only [ct, cs, r] using hlinear)


noncomputable def harperTwoHeightCorrelation
    (y : Nat) (t s : Real) : Real :=
  ∏ p : Problem520.HarperPrimeIndex y,
    harperTwoHeightPrimeCorrelation p.1 t s


noncomputable def harperPrimeCosineKernel
    (y : Nat) (u : Real) : Real :=
  ∑ p : Problem520.HarperPrimeIndex y,
    Real.cos (u * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹




noncomputable def harperPrimeSquareBudget (y : Nat) : Real :=
  ∑ p : Problem520.HarperPrimeIndex y,
    (p.1 : Real)⁻¹ ^ (2 : Nat)




theorem harperPrimeSquareBudget_le_one (y : Nat) :
    harperPrimeSquareBudget y <= 1 := by
  unfold harperPrimeSquareBudget
  have hsum :
      (∑ p : Problem520.HarperPrimeIndex y,
          (p.1 : Real)⁻¹ ^ (2 : Nat)) =
        ∑ p ∈ (y + 1).primesBelow,
          (p : Real)⁻¹ ^ (2 : Nat) := by
    exact Finset.sum_coe_sort ((y + 1).primesBelow)
      (fun p => (p : Real)⁻¹ ^ (2 : Nat))
  rw [hsum]
  calc
    (∑ p ∈ (y + 1).primesBelow,
        (p : Real)⁻¹ ^ (2 : Nat)) <=
      ∑ p ∈ Finset.Ioo 1 (y + 1),
        (p : Real)⁻¹ ^ (2 : Nat) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hpInfo := Nat.mem_primesBelow.mp hp
            exact Finset.mem_Ioo.mpr
              ⟨(Nat.prime_of_mem_primesBelow hp).one_lt, hpInfo.1⟩
          · intro p _hp _hnot
            positivity
    _ <= 1 := by
      have h := sum_Ioo_inv_sq_le (α := Real) 1 (y + 1)
      norm_num at h
      simpa only [inv_pow] using h

theorem harperTwoHeightCorrelation_pos
    (y : Nat) (t s : Real) :
    0 < harperTwoHeightCorrelation y t s := by
  unfold harperTwoHeightCorrelation
  exact Finset.prod_pos fun p _hp =>
    harperTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) t s



theorem log_harperTwoHeightCorrelation_le
    (y : Nat) (t s : Real) :
    Real.log (harperTwoHeightCorrelation y t s) <=
      ∑ p : Problem520.HarperPrimeIndex y,
        (4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
  rw [harperTwoHeightCorrelation, Real.log_prod]
  · exact Finset.sum_le_sum fun p _hp =>
      log_harperTwoHeightPrimeCorrelation_le
        (Nat.prime_of_mem_primesBelow p.property) t s
  · intro p _hp
    exact (harperTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) t s).ne'




theorem log_harperTwoHeightCorrelation_le_differenceKernel
    (y : Nat) (t s : Real) :
    Real.log (harperTwoHeightCorrelation y t s) <=
      2 * harperPrimeCosineKernel y (t - s) +
        2 * harperPrimeCosineKernel y (t + s) +
        12 * harperPrimeSquareBudget y := by
  refine (log_harperTwoHeightCorrelation_le y t s).trans_eq ?_
  unfold harperPrimeCosineKernel harperPrimeSquareBudget
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  have hsub :
      (t - s) * Real.log (p.1 : Real) =
        t * Real.log (p.1 : Real) - s * Real.log (p.1 : Real) := by ring
  have hadd :
      (t + s) * Real.log (p.1 : Real) =
        t * Real.log (p.1 : Real) + s * Real.log (p.1 : Real) := by ring
  rw [hsub, hadd, Real.cos_sub, Real.cos_add]
  ring


theorem harperTwoHeightCorrelation_le_exp_differenceKernel
    (y : Nat) (t s : Real) :
    harperTwoHeightCorrelation y t s <=
      Real.exp
        (2 * harperPrimeCosineKernel y (t - s) +
          2 * harperPrimeCosineKernel y (t + s) +
          12 * harperPrimeSquareBudget y) := by
  rw [← Real.exp_log (harperTwoHeightCorrelation_pos y t s)]
  exact Real.exp_le_exp.mpr
    (log_harperTwoHeightCorrelation_le_differenceKernel y t s)

theorem harperTwoHeightCorrelation_le_exp_differenceKernel_add_twelve
    (y : Nat) (t s : Real) :
    harperTwoHeightCorrelation y t s <=
      Real.exp
        (2 * harperPrimeCosineKernel y (t - s) +
          2 * harperPrimeCosineKernel y (t + s) + 12) := by
  refine (harperTwoHeightCorrelation_le_exp_differenceKernel y t s).trans ?_
  rw [Real.exp_le_exp]
  have hbudget := harperPrimeSquareBudget_le_one y
  nlinarith


noncomputable def harperTwoHeightCoinWeight
    (p : Nat) (t s : Real) (b : Bool) : Real :=
  Problem520.harperCoordinateFactor p t b *
      Problem520.harperCoordinateFactor p s b /
    (2 * harperTwoHeightPrimeNormalizer p t s)

theorem harperTwoHeightCoinWeight_nonneg
    (p : Nat) (t s : Real) (b : Bool) :
    0 <= harperTwoHeightCoinWeight p t s b := by
  unfold harperTwoHeightCoinWeight
  exact div_nonneg
    (mul_nonneg
      (Problem520.harperCoordinateFactor_nonneg p t b)
      (Problem520.harperCoordinateFactor_nonneg p s b))
    (mul_nonneg (by norm_num) (by
      unfold harperTwoHeightPrimeNormalizer
      exact integral_nonneg_of_ae (ae_of_all _ fun z =>
        mul_nonneg
          (Problem520.harperCoordinateFactor_nonneg p t z)
          (Problem520.harperCoordinateFactor_nonneg p s z))))

noncomputable def harperTwoHeightCoinWeightNNReal
    (p : Nat) (t s : Real) (b : Bool) : NNReal :=
  ⟨harperTwoHeightCoinWeight p t s b,
    harperTwoHeightCoinWeight_nonneg p t s b⟩

@[simp] theorem coe_harperTwoHeightCoinWeightNNReal
    (p : Nat) (t s : Real) (b : Bool) :
    (harperTwoHeightCoinWeightNNReal p t s b : Real) =
      harperTwoHeightCoinWeight p t s b := rfl

theorem harperTwoHeightCoinWeight_false_add_true
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightCoinWeight p t s false +
      harperTwoHeightCoinWeight p t s true = 1 := by
  unfold harperTwoHeightCoinWeight
  rw [← add_div, harperTwoHeightPrimeNormalizer_eq]
  have hsum :
      0 < Problem520.harperCoordinateFactor p t false *
            Problem520.harperCoordinateFactor p s false +
          Problem520.harperCoordinateFactor p t true *
            Problem520.harperCoordinateFactor p s true :=
    (add_pos)
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t false)
        (Problem520.harperCoordinateFactor_pos hp s false))
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t true)
        (Problem520.harperCoordinateFactor_pos hp s true))
  field_simp [hsum.ne']

theorem harperTwoHeightCoinWeightNNReal_false_add_true
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightCoinWeightNNReal p t s false +
      harperTwoHeightCoinWeightNNReal p t s true = 1 := by
  ext
  exact harperTwoHeightCoinWeight_false_add_true hp t s


noncomputable def harperTwoHeightTiltBias
    (p : Nat) (t s : Real) : Real :=
  harperTwoHeightCoinWeight p t s true -
    harperTwoHeightCoinWeight p t s false

theorem harperTwoHeightTiltBias_eq
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightTiltBias p t s =
      (1 + (p : Real)⁻¹) *
          (2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real) +
            2 * Real.cos (s * Real.log (p : Real)) / Real.sqrt (p : Real)) /
        harperTwoHeightPrimeNormalizer p t s := by
  unfold harperTwoHeightTiltBias harperTwoHeightCoinWeight
  rw [harperCoordinateFactor_true_eq_base_add hp,
    harperCoordinateFactor_true_eq_base_add hp,
    harperCoordinateFactor_false_eq_base_sub hp,
    harperCoordinateFactor_false_eq_base_sub hp]
  field_simp [(harperTwoHeightPrimeNormalizer_pos hp t s).ne']
  ring


noncomputable def harperTwoHeightCoin
    (p : Nat) (_hp : p.Prime) (t s : Real) : Measure Bool :=
  (harperTwoHeightCoinWeightNNReal p t s false : ENNReal) •
      Measure.dirac false +
    (harperTwoHeightCoinWeightNNReal p t s true : ENNReal) •
      Measure.dirac true

instance harperTwoHeightCoin_isProbabilityMeasure
    (p : Nat) (hp : p.Prime) (t s : Real) :
    IsProbabilityMeasure (harperTwoHeightCoin p hp t s) where
  measure_univ := by
    simp [harperTwoHeightCoin]
    rw [← ENNReal.coe_add,
      harperTwoHeightCoinWeightNNReal_false_add_true hp]
    simp

@[simp] theorem harperTwoHeightCoin_apply_singleton
    (p : Nat) (hp : p.Prime) (t s : Real) (b : Bool) :
    harperTwoHeightCoin p hp t s {b} =
      (harperTwoHeightCoinWeightNNReal p t s b : ENNReal) := by
  cases b <;> simp [harperTwoHeightCoin] <;>
    rw [ENNReal.smul_def, smul_eq_mul, mul_one]

@[simp] theorem harperTwoHeightCoin_real_singleton
    (p : Nat) (hp : p.Prime) (t s : Real) (b : Bool) :
    (harperTwoHeightCoin p hp t s).real {b} =
      harperTwoHeightCoinWeight p t s b := by
  rw [Measure.real, harperTwoHeightCoin_apply_singleton]
  simp



theorem integral_harperTwoHeightCoin
    (p : Nat) (hp : p.Prime) (t s : Real) (g : Bool -> Real) :
    (∫ b, g b ∂harperTwoHeightCoin p hp t s) =
      harperTwoHeightCoinWeight p t s false * g false +
        harperTwoHeightCoinWeight p t s true * g true := by
  rw [integral_fintype (Integrable.of_finite :
    Integrable g (harperTwoHeightCoin p hp t s))]
  simp only [harperTwoHeightCoin_real_singleton, smul_eq_mul]
  rw [Fintype.sum_bool]
  ring

theorem integral_cubeSign_harperTwoHeightCoin
    (p : Nat) (hp : p.Prime) (t s : Real) :
    (∫ b, Problem520.cubeSign b ∂harperTwoHeightCoin p hp t s) =
      harperTwoHeightTiltBias p t s := by
  rw [integral_harperTwoHeightCoin]
  change harperTwoHeightCoinWeight p t s false * (-1) +
      harperTwoHeightCoinWeight p t s true * 1 = _
  unfold harperTwoHeightTiltBias
  ring



noncomputable def harperTwoHeightCenteredPrimeDrift
    (p : Nat) (t s u : Real) : Real :=
  (harperTwoHeightTiltBias p t s - Problem520.harperTiltBias p t) *
    (Real.cos (u * Real.log (p : Real)) / Real.sqrt (p : Real))

theorem integral_harperCenteredLinearPrimeIncrement_twoHeightCoin
    (p : Nat) (hp : p.Prime) (t s u : Real) :
    (∫ b, Problem520.harperCenteredLinearPrimeIncrement p t u b
        ∂harperTwoHeightCoin p hp t s) =
      harperTwoHeightCenteredPrimeDrift p t s u := by
  rw [integral_harperTwoHeightCoin]
  unfold Problem520.harperCenteredLinearPrimeIncrement
    Problem520.harperLinearPrimeIncrement
    harperTwoHeightCenteredPrimeDrift
  have hsum := harperTwoHeightCoinWeight_false_add_true hp t s
  unfold harperTwoHeightTiltBias
  simp only [Problem520.cubeSign, Bool.false_eq_true, if_false, if_true]
  calc
    _ = (harperTwoHeightCoinWeight p t s true -
          harperTwoHeightCoinWeight p t s false) *
            (Real.cos (u * Real.log (p : Real)) / Real.sqrt (p : Real)) -
        (harperTwoHeightCoinWeight p t s false +
          harperTwoHeightCoinWeight p t s true) *
            Problem520.harperTiltBias p t *
              (Real.cos (u * Real.log (p : Real)) /
                Real.sqrt (p : Real)) := by ring
    _ = _ := by rw [hsum]; ring




theorem hasSubgaussianMGF_harperTwoHeightCenteredPrimeIncrement
    (p : Nat) (hp : p.Prime) (t s u : Real) :
    HasSubgaussianMGF
      (fun b =>
        Problem520.harperCenteredLinearPrimeIncrement p t u b -
          harperTwoHeightCenteredPrimeDrift p t s u)
      (Problem520.harperLinearPrimeHoeffdingProxy p u)
      (harperTwoHeightCoin p hp t s) := by
  let c : Real :=
    Real.cos (u * Real.log (p : Real)) / Real.sqrt (p : Real)
  let d : Real := Problem520.harperTiltBias p t * c
  let X : Bool -> Real :=
    Problem520.harperCenteredLinearPrimeIncrement p t u
  have hX (b : Bool) : X b = Problem520.cubeSign b * c - d := by
    dsimp [X, c, d]
    unfold Problem520.harperCenteredLinearPrimeIncrement
      Problem520.harperLinearPrimeIncrement
    ring
  have hmem : ∀ b, X b ∈ Set.Icc (-|c| - d) (|c| - d) := by
    intro b
    rw [hX]
    have habs : |Problem520.cubeSign b * c| = |c| := by
      cases b <;> norm_num [Problem520.cubeSign]
    constructor
    · have h := neg_abs_le (Problem520.cubeSign b * c)
      rw [habs] at h
      linarith
    · have h := le_abs_self (Problem520.cubeSign b * c)
      rw [habs] at h
      linarith
  have hbase := hasSubgaussianMGF_of_mem_Icc
    (μ := harperTwoHeightCoin p hp t s)
    (X := X) (a := -|c| - d) (b := |c| - d)
    (measurable_of_finite X).aemeasurable
    (ae_of_all _ hmem)
  have hparam :
      ((‖(|c| - d) - (-|c| - d)‖₊ / 2) ^ (2 : Nat) : NNReal) =
        Problem520.harperLinearPrimeHoeffdingProxy p u := by
    apply NNReal.eq
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnnorm, Real.norm_eq_abs]
    have hdiff : (|c| - d) - (-|c| - d) = 2 * |c| := by ring
    rw [hdiff, abs_of_nonneg (by positivity : 0 <= 2 * |c|)]
    dsimp [c, Problem520.harperLinearPrimeHoeffdingProxy]
    rw [show 2 * |Real.cos (u * Real.log (p : Real)) /
        Real.sqrt (p : Real)| / 2 =
          |Real.cos (u * Real.log (p : Real)) /
            Real.sqrt (p : Real)| by ring,
      sq_abs]
    rfl
  rw [hparam] at hbase
  apply hbase.congr
  exact ae_of_all _ fun b => by
    dsimp only [X]
    rw [integral_harperCenteredLinearPrimeIncrement_twoHeightCoin]




theorem harperTwoHeightCenteredPrimeDrift_eq_product
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightCenteredPrimeDrift p t s t =
      let A : Real := 1 + (p : Real)⁻¹
      let qt : Real :=
        Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real)
      let qs : Real :=
        Real.cos (s * Real.log (p : Real)) / Real.sqrt (p : Real)
      2 * qt * qs * (A ^ (2 : Nat) - (2 * qt) ^ (2 : Nat)) /
        (A * harperTwoHeightPrimeNormalizer p t s) := by
  let A : Real := 1 + (p : Real)⁻¹
  let qt : Real :=
    Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real)
  let qs : Real :=
    Real.cos (s * Real.log (p : Real)) / Real.sqrt (p : Real)
  let M : Real := harperTwoHeightPrimeNormalizer p t s
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := harperTwoHeightPrimeNormalizer_pos hp t s
  have hMformula : M = A ^ (2 : Nat) + 4 * qt * qs := by
    dsimp only [M]
    rw [harperTwoHeightPrimeNormalizer_eq,
      harperCoordinateFactor_false_eq_base_sub hp,
      harperCoordinateFactor_false_eq_base_sub hp,
      harperCoordinateFactor_true_eq_base_add hp,
      harperCoordinateFactor_true_eq_base_add hp]
    dsimp only [A, qt, qs]
    ring
  have hOneBias : Problem520.harperTiltBias p t = (2 * qt) / A := by
    have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
    have hsqrt : Real.sqrt (p : Real) ≠ 0 :=
      (Real.sqrt_pos.2 hpR).ne'
    unfold Problem520.harperTiltBias
    dsimp only [A, qt]
    field_simp [hsqrt]
  unfold harperTwoHeightCenteredPrimeDrift
  rw [harperTwoHeightTiltBias_eq hp, hOneBias]
  have hqt :
      2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real) =
        2 * qt := by
    dsimp only [qt]
    ring
  have hqs :
      2 * Real.cos (s * Real.log (p : Real)) / Real.sqrt (p : Real) =
        2 * qs := by
    dsimp only [qs]
    ring
  rw [hqt, hqs]
  change
    (A * (2 * qt + 2 * qs) / M - (2 * qt) / A) * qt =
      2 * qt * qs * (A ^ (2 : Nat) - (2 * qt) ^ (2 : Nat)) /
        (A * M)
  apply (eq_div_iff (mul_ne_zero hA.ne' hM.ne')).2
  field_simp [hA.ne', hM.ne']
  rw [hMformula]
  ring








noncomputable def harperTwoHeightCenteredBlockDrift
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u : Real) : Real :=
  ∑ p ∈ S, harperTwoHeightCenteredPrimeDrift p.1 t s u





noncomputable def harperTwoHeightNormalizer
    (y : Nat) (t s : Real) : Real :=
  ∏ p : Problem520.HarperPrimeIndex y,
    harperTwoHeightPrimeNormalizer p.1 t s




theorem harperTwoHeightNormalizer_eq_energy_sq_mul_correlation
    (y : Nat) (t s : Real) :
    harperTwoHeightNormalizer y t s =
      Problem520.primeEnergyNormalizer y ^ (2 : Nat) *
        harperTwoHeightCorrelation y t s := by
  unfold harperTwoHeightNormalizer harperTwoHeightCorrelation
  calc
    (∏ p : Problem520.HarperPrimeIndex y,
        harperTwoHeightPrimeNormalizer p.1 t s) =
      ∏ p : Problem520.HarperPrimeIndex y,
        ((1 + (p.1 : Real)⁻¹) ^ (2 : Nat) *
          harperTwoHeightPrimeCorrelation p.1 t s) := by
            apply Finset.prod_congr rfl
            intro p _hp
            unfold harperTwoHeightPrimeCorrelation
            have hden : (1 + (p.1 : Real)⁻¹) ^ (2 : Nat) ≠ 0 := by
              positivity
            field_simp [hden]
    _ = (∏ p : Problem520.HarperPrimeIndex y,
          (1 + (p.1 : Real)⁻¹) ^ (2 : Nat)) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperTwoHeightPrimeCorrelation p.1 t s := by
            rw [Finset.prod_mul_distrib]
    _ = (∏ p : Problem520.HarperPrimeIndex y,
          (1 + (p.1 : Real)⁻¹)) ^ (2 : Nat) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperTwoHeightPrimeCorrelation p.1 t s := by
            rw [Finset.prod_pow]
    _ = Problem520.primeEnergyNormalizer y ^ (2 : Nat) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperTwoHeightPrimeCorrelation p.1 t s := by
            rw [Problem520.prod_harperCoordinateNormalizer]


noncomputable def harperTwoHeightCubeLaw
    (y : Nat) (t s : Real) : Measure (Problem520.HarperPrimeCube y) :=
  Measure.pi fun p : Problem520.HarperPrimeIndex y =>
    harperTwoHeightCoin p.1
      (Nat.prime_of_mem_primesBelow p.property) t s

instance harperTwoHeightCubeLaw_isProbabilityMeasure
    (y : Nat) (t s : Real) :
    IsProbabilityMeasure (harperTwoHeightCubeLaw y t s) := by
  unfold harperTwoHeightCubeLaw
  infer_instance



theorem iIndepFun_harperTwoHeightCube_coordinates
    (y : Nat) (t s : Real) :
    iIndepFun
      (fun p : Problem520.HarperPrimeIndex y =>
        fun eta : Problem520.HarperPrimeCube y => eta p)
      (harperTwoHeightCubeLaw y t s) := by
  unfold harperTwoHeightCubeLaw
  exact iIndepFun_pi
    (X := fun _ : Problem520.HarperPrimeIndex y => id)
    (fun _ => aemeasurable_id)



theorem measurePreserving_harperTwoHeightCube_eval
    (y : Nat) (t s : Real) (p : Problem520.HarperPrimeIndex y) :
    MeasurePreserving
      (fun eta : Problem520.HarperPrimeCube y => eta p)
      (harperTwoHeightCubeLaw y t s)
      (harperTwoHeightCoin p.1
        (Nat.prime_of_mem_primesBelow p.property) t s) := by
  unfold harperTwoHeightCubeLaw
  exact measurePreserving_eval
    (fun q : Problem520.HarperPrimeIndex y =>
      harperTwoHeightCoin q.1
        (Nat.prime_of_mem_primesBelow q.property) t s) p



theorem integral_harperTwoHeightCube_eval
    (y : Nat) (t s : Real) (p : Problem520.HarperPrimeIndex y)
    (g : Bool -> Real) :
    (∫ eta, g (eta p) ∂harperTwoHeightCubeLaw y t s) =
      ∫ b, g b ∂harperTwoHeightCoin p.1
        (Nat.prime_of_mem_primesBelow p.property) t s := by
  have hmp := measurePreserving_harperTwoHeightCube_eval y t s p
  calc
    (∫ eta, g (eta p) ∂harperTwoHeightCubeLaw y t s) =
        ∫ b, g b ∂Measure.map
          (fun eta : Problem520.HarperPrimeCube y => eta p)
          (harperTwoHeightCubeLaw y t s) := by
      symm
      exact integral_map hmp.measurable.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ b, g b ∂harperTwoHeightCoin p.1
          (Nat.prime_of_mem_primesBelow p.property) t s := by
      rw [hmp.map_eq]



theorem integral_harperCenteredLinearPrimeBlockSum_twoHeightCube
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u : Real) :
    (∫ eta, Problem520.harperCenteredLinearPrimeBlockSum y S t u eta
        ∂harperTwoHeightCubeLaw y t s) =
      harperTwoHeightCenteredBlockDrift y S t s u := by
  unfold Problem520.harperCenteredLinearPrimeBlockSum
    harperTwoHeightCenteredBlockDrift
  rw [integral_finsetSum S fun _ _ => Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro p hpS
  rw [integral_harperTwoHeightCube_eval,
    integral_harperCenteredLinearPrimeIncrement_twoHeightCoin]



theorem hasSubgaussianMGF_harperTwoHeightCenteredPrimeBlockSum
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u : Real) :
    HasSubgaussianMGF
      (fun eta =>
        Problem520.harperCenteredLinearPrimeBlockSum y S t u eta -
          harperTwoHeightCenteredBlockDrift y S t s u)
      (Problem520.harperLinearBlockHoeffdingProxy y S u)
      (harperTwoHeightCubeLaw y t s) := by
  let X : Problem520.HarperPrimeIndex y ->
      Problem520.HarperPrimeCube y -> Real := fun p eta =>
    Problem520.harperCenteredLinearPrimeIncrement p.1 t u (eta p) -
      harperTwoHeightCenteredPrimeDrift p.1 t s u
  have hindep : iIndepFun X (harperTwoHeightCubeLaw y t s) := by
    have h := (iIndepFun_harperTwoHeightCube_coordinates y t s).comp
      (fun p b =>
        Problem520.harperCenteredLinearPrimeIncrement p.1 t u b -
          harperTwoHeightCenteredPrimeDrift p.1 t s u)
      (fun _p => measurable_of_finite _)
    exact h
  have hcoordinate : ∀ p ∈ S,
      HasSubgaussianMGF (X p)
        (Problem520.harperLinearPrimeHoeffdingProxy p.1 u)
        (harperTwoHeightCubeLaw y t s) := by
    intro p hpS
    have hcoin :=
      hasSubgaussianMGF_harperTwoHeightCenteredPrimeIncrement p.1
        (Nat.prime_of_mem_primesBelow p.property) t s u
    have hmp := measurePreserving_harperTwoHeightCube_eval y t s p
    have hcoinMap :
        HasSubgaussianMGF
          (fun b =>
            Problem520.harperCenteredLinearPrimeIncrement p.1 t u b -
              harperTwoHeightCenteredPrimeDrift p.1 t s u)
          (Problem520.harperLinearPrimeHoeffdingProxy p.1 u)
          ((harperTwoHeightCubeLaw y t s).map
            (fun eta : Problem520.HarperPrimeCube y => eta p)) := by
      simpa only [hmp.map_eq] using hcoin
    have hpull := HasSubgaussianMGF.of_map
      hmp.measurable.aemeasurable hcoinMap
    exact hpull
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    hindep (s := S) hcoordinate
  simp only [X, Finset.sum_sub_distrib] at hsum
  exact hsum




theorem harperTwoHeightCubeLaw_blockSum_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u U : Real)
    (hU : U <= harperTwoHeightCenteredBlockDrift y S t s u) :
    (harperTwoHeightCubeLaw y t s).real
        {eta |
          Problem520.harperCenteredLinearPrimeBlockSum y S t u eta <= U} <=
      Real.exp
        (-(harperTwoHeightCenteredBlockDrift y S t s u - U) ^ (2 : Nat) /
          (2 * (Problem520.harperLinearBlockHoeffdingProxy y S u : Real))) := by
  let Z : Problem520.HarperPrimeCube y -> Real := fun eta =>
    Problem520.harperCenteredLinearPrimeBlockSum y S t u eta -
      harperTwoHeightCenteredBlockDrift y S t s u
  have hsub : HasSubgaussianMGF Z
      (Problem520.harperLinearBlockHoeffdingProxy y S u)
      (harperTwoHeightCubeLaw y t s) := by
    simpa only [Z] using
      hasSubgaussianMGF_harperTwoHeightCenteredPrimeBlockSum y S t s u
  have htail := hsub.neg.measure_ge_le (sub_nonneg.mpr hU)
  have hevent :
      {eta : Problem520.HarperPrimeCube y |
          Problem520.harperCenteredLinearPrimeBlockSum y S t u eta <= U} =
        {eta |
          harperTwoHeightCenteredBlockDrift y S t s u - U <= -Z eta} := by
    ext eta
    change
      Problem520.harperCenteredLinearPrimeBlockSum y S t u eta <= U ↔
        harperTwoHeightCenteredBlockDrift y S t s u - U <=
          -(Problem520.harperCenteredLinearPrimeBlockSum y S t u eta -
            harperTwoHeightCenteredBlockDrift y S t s u)
    constructor <;> intro h <;> linarith
  rw [hevent]
  simpa only [Pi.neg_apply] using htail

@[simp] theorem harperTwoHeightCubeLaw_real_singleton
    (y : Nat) (t s : Real) (eta : Problem520.HarperPrimeCube y) :
    (harperTwoHeightCubeLaw y t s).real {eta} =
      ∏ p : Problem520.HarperPrimeIndex y,
        harperTwoHeightCoinWeight p.1 t s (eta p) := by
  rw [Measure.real, harperTwoHeightCubeLaw, Measure.pi_singleton,
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro p _hp
  rw [← Measure.real, harperTwoHeightCoin_real_singleton]

theorem harperTwoHeightPrimeNormalizer_mul_weight
    {p : Nat} (hp : p.Prime) (t s : Real) (b : Bool) :
    harperTwoHeightPrimeNormalizer p t s *
        harperTwoHeightCoinWeight p t s b =
      Problem520.harperCoordinateFactor p t b *
        Problem520.harperCoordinateFactor p s b * (1 / 2 : Real) := by
  unfold harperTwoHeightCoinWeight
  field_simp [(harperTwoHeightPrimeNormalizer_pos hp t s).ne']


theorem harperTwoHeightNormalizer_mul_cubeLaw_singleton
    (y : Nat) (t s : Real) (eta : Problem520.HarperPrimeCube y) :
    harperTwoHeightNormalizer y t s *
        (harperTwoHeightCubeLaw y t s).real {eta} =
      Problem520.harperCubeDensity y t eta *
        Problem520.harperCubeDensity y s eta *
        (Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
          Problem520.coin)).real {eta} := by
  rw [harperTwoHeightCubeLaw_real_singleton,
    Problem520.fairHarperCubeLaw_real_singleton]
  unfold harperTwoHeightNormalizer Problem520.harperCubeDensity
  calc
    (∏ p : Problem520.HarperPrimeIndex y,
        harperTwoHeightPrimeNormalizer p.1 t s) *
        ∏ p : Problem520.HarperPrimeIndex y,
          harperTwoHeightCoinWeight p.1 t s (eta p) =
      ∏ p : Problem520.HarperPrimeIndex y,
        (harperTwoHeightPrimeNormalizer p.1 t s *
          harperTwoHeightCoinWeight p.1 t s (eta p)) := by
            rw [Finset.prod_mul_distrib]
    _ = ∏ p : Problem520.HarperPrimeIndex y,
        (Problem520.harperCoordinateFactor p.1 t (eta p) *
          Problem520.harperCoordinateFactor p.1 s (eta p) *
          (1 / 2 : Real)) := by
            apply Finset.prod_congr rfl
            intro p _hp
            exact harperTwoHeightPrimeNormalizer_mul_weight
              (Nat.prime_of_mem_primesBelow p.property) t s (eta p)
    _ = (∏ p : Problem520.HarperPrimeIndex y,
          Problem520.harperCoordinateFactor p.1 t (eta p)) *
        (∏ p : Problem520.HarperPrimeIndex y,
          Problem520.harperCoordinateFactor p.1 s (eta p)) *
        ∏ _p : Problem520.HarperPrimeIndex y, (1 / 2 : Real) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]



theorem harperTwoHeightNormalizer_mul_integral_cubeLaw_eq
    (y : Nat) (t s : Real)
    (g : Problem520.HarperPrimeCube y -> Real) :
    harperTwoHeightNormalizer y t s *
        (∫ eta, g eta ∂harperTwoHeightCubeLaw y t s) =
      ∫ eta,
        (Problem520.harperCubeDensity y t eta *
          Problem520.harperCubeDensity y s eta) * g eta
        ∂Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
          Problem520.coin) := by
  rw [integral_fintype (Integrable.of_finite :
      Integrable g (harperTwoHeightCubeLaw y t s)),
    integral_fintype (Integrable.of_finite :
      Integrable (fun eta =>
        (Problem520.harperCubeDensity y t eta *
          Problem520.harperCubeDensity y s eta) * g eta)
        (Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
          Problem520.coin))),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro eta _heta
  calc
    harperTwoHeightNormalizer y t s *
        ((harperTwoHeightCubeLaw y t s).real {eta} • g eta) =
      (harperTwoHeightNormalizer y t s *
          (harperTwoHeightCubeLaw y t s).real {eta}) * g eta := by
            simp only [smul_eq_mul]
            ring
    _ = (Problem520.harperCubeDensity y t eta *
          Problem520.harperCubeDensity y s eta *
          (Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
            Problem520.coin)).real {eta}) * g eta := by
            rw [harperTwoHeightNormalizer_mul_cubeLaw_singleton]
    _ = (Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
          Problem520.coin)).real {eta} •
        ((Problem520.harperCubeDensity y t eta *
          Problem520.harperCubeDensity y s eta) * g eta) := by
            simp only [smul_eq_mul]
            ring




theorem harperTwoHeightCorrelation_mul_cubeLaw_singleton
    (y : Nat) (t s : Real) (eta : Problem520.HarperPrimeCube y) :
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real {eta} =
      Problem520.normalizedHarperCubeDensity y s eta *
        (Problem520.harperTiltedCubeLaw y t).real {eta} := by
  let E : Real := Problem520.primeEnergyNormalizer y
  have hE : E ≠ 0 := Problem520.primeEnergyNormalizer_pos y |>.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hE)
  calc
    E ^ (2 : Nat) *
        (harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real {eta}) =
      harperTwoHeightNormalizer y t s *
        (harperTwoHeightCubeLaw y t s).real {eta} := by
          rw [harperTwoHeightNormalizer_eq_energy_sq_mul_correlation]
          dsimp only [E]
          ring
    _ = Problem520.harperCubeDensity y t eta *
          Problem520.harperCubeDensity y s eta *
          (Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
            Problem520.coin)).real {eta} := by
          rw [harperTwoHeightNormalizer_mul_cubeLaw_singleton]
    _ = E ^ (2 : Nat) *
        (Problem520.normalizedHarperCubeDensity y s eta *
          (Problem520.harperTiltedCubeLaw y t).real {eta}) := by
          rw [Problem520.harperTiltedCubeLaw_real_singleton_eq]
          unfold Problem520.normalizedHarperCubeDensity
          change
            Problem520.harperCubeDensity y t eta *
                  Problem520.harperCubeDensity y s eta *
                  (Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
                    Problem520.coin)).real {eta} =
              E ^ (2 : Nat) *
                (Problem520.harperCubeDensity y s eta / E *
                  (Problem520.harperCubeDensity y t eta / E *
                    (Measure.pi (fun _ : Problem520.HarperPrimeIndex y =>
                      Problem520.coin)).real {eta}))
          field_simp [hE]


theorem harperTwoHeightCorrelation_mul_integral_cubeLaw_eq_oneHeight
    (y : Nat) (t s : Real)
    (g : Problem520.HarperPrimeCube y -> Real) :
    harperTwoHeightCorrelation y t s *
        (∫ eta, g eta ∂harperTwoHeightCubeLaw y t s) =
      ∫ eta,
        Problem520.normalizedHarperCubeDensity y s eta * g eta
        ∂Problem520.harperTiltedCubeLaw y t := by
  rw [integral_fintype (Integrable.of_finite :
      Integrable g (harperTwoHeightCubeLaw y t s)),
    integral_fintype (Integrable.of_finite :
      Integrable (fun eta =>
        Problem520.normalizedHarperCubeDensity y s eta * g eta)
        (Problem520.harperTiltedCubeLaw y t)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro eta heta
  simp only [smul_eq_mul]
  calc
    harperTwoHeightCorrelation y t s *
        ((harperTwoHeightCubeLaw y t s).real {eta} * g eta) =
      (harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real {eta}) * g eta := by ring
    _ = (Problem520.normalizedHarperCubeDensity y s eta *
          (Problem520.harperTiltedCubeLaw y t).real {eta}) * g eta := by
      rw [harperTwoHeightCorrelation_mul_cubeLaw_singleton]
    _ = (Problem520.harperTiltedCubeLaw y t).real {eta} *
        (Problem520.normalizedHarperCubeDensity y s eta * g eta) := by ring



theorem harperTwoHeightCorrelation_mul_probability_eq_oneHeight_restrict
    (y : Nat) (t s : Real)
    (A : Set (Problem520.HarperPrimeCube y)) :
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real A =
      ∫ eta in A,
        Problem520.normalizedHarperCubeDensity y s eta
        ∂Problem520.harperTiltedCubeLaw y t := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← integral_indicator_one (μ := harperTwoHeightCubeLaw y t s) hA,
    harperTwoHeightCorrelation_mul_integral_cubeLaw_eq_oneHeight]
  rw [← integral_indicator hA]
  apply integral_congr_ae
  exact ae_of_all _ fun eta => by
    by_cases heta : eta ∈ A
    · simp [Set.indicator_of_mem heta]
    · simp [Set.indicator_of_notMem heta]





noncomputable def harperSubsetNormalizedDensity
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (s : Real) (eta : Problem520.HarperPrimeCube y) : Real :=
  ∏ p ∈ S,
    Problem520.harperCoordinateFactor p.1 s (eta p) /
      (1 + (p.1 : Real)⁻¹)



noncomputable def harperSubsetCorrelation
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Real :=
  ∏ p ∈ S, harperTwoHeightPrimeCorrelation p.1 t s


noncomputable def harperSubsetOneHeightNormalizer
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y)) : Real :=
  ∏ p ∈ S, (1 + (p.1 : Real)⁻¹)

theorem harperSubsetOneHeightNormalizer_pos
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y)) :
    0 < harperSubsetOneHeightNormalizer y S := by
  unfold harperSubsetOneHeightNormalizer
  exact Finset.prod_pos fun p _hp => by positivity


theorem harperSubsetNormalizedDensity_eq_energy_div
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (s : Real) (eta : Problem520.HarperPrimeCube y) :
    harperSubsetNormalizedDensity y S s eta =
      (∏ p ∈ S, Problem520.harperCoordinateFactor p.1 s (eta p)) /
        harperSubsetOneHeightNormalizer y S := by
  unfold harperSubsetNormalizedDensity harperSubsetOneHeightNormalizer
  rw [Finset.prod_div_distrib]

theorem harperSubsetNormalizedDensity_pos
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (s : Real) (eta : Problem520.HarperPrimeCube y) :
    0 < harperSubsetNormalizedDensity y S s eta := by
  unfold harperSubsetNormalizedDensity
  apply Finset.prod_pos
  intro p hp
  exact div_pos
    (Problem520.harperCoordinateFactor_pos
      (Nat.prime_of_mem_primesBelow p.property) s (eta p))
    (by positivity)


theorem log_harperSubsetNormalizedDensity
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (s : Real) (eta : Problem520.HarperPrimeCube y) :
    Real.log (harperSubsetNormalizedDensity y S s eta) =
      2 * Problem520.harperLogBlockSum y S s eta -
        Real.log (harperSubsetOneHeightNormalizer y S) := by
  rw [harperSubsetNormalizedDensity_eq_energy_div, Real.log_div,
    Problem520.log_harperEulerBlockEnergy_eq_two_mul_logBlockSum]
  · apply (Finset.prod_pos fun p _hp =>
      Problem520.harperCoordinateFactor_pos
        (Nat.prime_of_mem_primesBelow p.property) s (eta p)).ne'
  · exact (harperSubsetOneHeightNormalizer_pos y S).ne'

private theorem sub_sq_le_log_one_add
    {x : Real} (hx : 0 <= x) :
    x - x ^ (2 : Nat) <= Real.log (1 + x) := by
  have hden : 0 < x + 2 := by linarith
  have hrat : x - x ^ (2 : Nat) <= 2 * x / (x + 2) := by
    apply (le_div_iff₀ hden).2
    nlinarith [mul_nonneg hx hx]
  exact hrat.trans (Real.le_log_one_add_of_nonneg hx)




theorem sum_inv_sub_sq_le_log_harperSubsetOneHeightNormalizer
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y)) :
    (∑ p ∈ S,
        let x : Real := (p.1 : Real)⁻¹
        x - x ^ (2 : Nat)) <=
      Real.log (harperSubsetOneHeightNormalizer y S) := by
  unfold harperSubsetOneHeightNormalizer
  rw [Real.log_prod]
  · apply Finset.sum_le_sum
    intro p hp
    exact sub_sq_le_log_one_add
      (show 0 <= (p.1 : Real)⁻¹ by positivity)
  · intro p hp
    positivity



theorem normalizedHarperCubeDensity_eq_subset_mul_compl
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (s : Real) (eta : Problem520.HarperPrimeCube y) :
    Problem520.normalizedHarperCubeDensity y s eta =
      harperSubsetNormalizedDensity y S s eta *
        harperSubsetNormalizedDensity y Sᶜ s eta := by
  unfold Problem520.normalizedHarperCubeDensity
    Problem520.harperCubeDensity harperSubsetNormalizedDensity
  rw [← Problem520.prod_harperCoordinateNormalizer]
  rw [← Finset.prod_div_distrib]
  exact (Finset.prod_mul_prod_compl S
    (fun p : Problem520.HarperPrimeIndex y =>
      Problem520.harperCoordinateFactor p.1 s (eta p) /
        (1 + (p.1 : Real)⁻¹))).symm



theorem integral_normalizedCoordinateFactor_harperTiltedCoin
    (p : Nat) (t s : Real) :
    (∫ b,
        Problem520.harperCoordinateFactor p s b /
          (1 + (p : Real)⁻¹)
        ∂Problem520.harperTiltedCoin p t) =
      harperTwoHeightPrimeCorrelation p t s := by
  rw [Problem520.integral_harperTiltedCoin]
  unfold Problem520.harperTiltedCoinWeight
    harperTwoHeightPrimeCorrelation
  rw [harperTwoHeightPrimeNormalizer_eq]
  have hA : 1 + (p : Real)⁻¹ ≠ 0 := by positivity
  field_simp [hA]



theorem integral_harperSubsetNormalizedDensity
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    (∫ eta, harperSubsetNormalizedDensity y S s eta
        ∂Problem520.harperTiltedCubeLaw y t) =
      harperSubsetCorrelation y S t s := by
  let g : Problem520.HarperPrimeIndex y -> Bool -> Real := fun p b =>
    if p ∈ S then
      Problem520.harperCoordinateFactor p.1 s b /
        (1 + (p.1 : Real)⁻¹)
    else 1
  have hfactor := Problem520.integral_prod_harperTiltedCubeLaw y t g
  have hleft :
      (fun eta => ∏ p : Problem520.HarperPrimeIndex y, g p (eta p)) =
        harperSubsetNormalizedDensity y S s := by
    funext eta
    simp only [g, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have hright :
      (∏ p : Problem520.HarperPrimeIndex y,
          ∫ b, g p b ∂Problem520.harperTiltedCoin p.1 t) =
        harperSubsetCorrelation y S t s := by
    unfold harperSubsetCorrelation
    calc
      (∏ p : Problem520.HarperPrimeIndex y,
          ∫ b, g p b ∂Problem520.harperTiltedCoin p.1 t) =
          ∏ p : Problem520.HarperPrimeIndex y,
            if p ∈ S then harperTwoHeightPrimeCorrelation p.1 t s
            else 1 := by
              apply Finset.prod_congr rfl
              intro p _hp
              by_cases hpS : p ∈ S
              · simp only [g, if_pos hpS]
                exact integral_normalizedCoordinateFactor_harperTiltedCoin
                  p.1 t s
              · simp only [g, if_neg hpS, integral_const,
                  probReal_univ, one_smul]
      _ = ∏ p ∈ S, harperTwoHeightPrimeCorrelation p.1 t s :=
        Fintype.prod_ite_mem S _
  rw [hleft, hright] at hfactor
  exact hfactor


def HarperEventDependsOn
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (A : Set (Problem520.HarperPrimeCube y)) : Prop :=
  ∀ eta xi, (∀ p, p ∈ S -> eta p = xi p) ->
    (eta ∈ A ↔ xi ∈ A)



theorem harperScheduledCenteredBlockVectorVarying_eq_of_eqOn_rangeFrom
    (y start n : Nat) (t : Real) (u : Fin n -> Real)
    (eta xi : Problem520.HarperPrimeCube y)
    (heq : ∀ p,
      p ∈ Problem520.harperScheduledPrimeRangeFrom y start n ->
        eta p = xi p) :
    Problem520.harperScheduledCenteredBlockVectorVarying
        y start n t u eta =
      Problem520.harperScheduledCenteredBlockVectorVarying
        y start n t u xi := by
  funext i
  unfold Problem520.harperScheduledCenteredBlockVectorVarying
    Problem520.harperCenteredLinearPrimeBlockSum
  apply Finset.sum_congr rfl
  intro p hp
  have hpRange :
      p ∈ Problem520.harperScheduledPrimeRangeFrom y start n := by
    unfold Problem520.harperScheduledPrimeRangeFrom
    rw [Finset.mem_biUnion]
    exact ⟨i.1, Finset.mem_range.mpr i.2, by simpa using hp⟩
  rw [heq p hpRange]



theorem harperCentralLowerBallotCubeEvent_dependsOn_rangeFrom
    (y start n : Nat) (t : Real) :
    HarperEventDependsOn y
      (Problem520.harperScheduledPrimeRangeFrom y start n)
      (harperCentralLowerBallotCubeEvent y start n t) := by
  intro eta xi heq
  unfold harperCentralLowerBallotCubeEvent
  change
    Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n => t) eta ∈
        Problem520.harperPartialSumBarrierSet
          (harperScheduledAutomaticLowerBarrier start n)
          (harperScheduledAutomaticUpperBarrier start n) ↔
      Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n => t) xi ∈
        Problem520.harperPartialSumBarrierSet
          (harperScheduledAutomaticLowerBarrier start n)
          (harperScheduledAutomaticUpperBarrier start n)
  rw [harperScheduledCenteredBlockVectorVarying_eq_of_eqOn_rangeFrom
    y start n t (fun _i : Fin n => t) eta xi heq]




theorem harperCenteredRangeFrom_le_three_of_mem_centralLowerBallot
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y)
    (heta : eta ∈ harperCentralLowerBallotCubeEvent y start n t)
    (k : Fin n) :
    Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
        t t eta <= 3 := by
  let v := Problem520.harperScheduledCenteredBlockVectorVarying
    y start n t (fun _i : Fin n => t) eta
  have hpath : Problem520.harperPathPartialSum v k <=
      harperScheduledAutomaticUpperBarrier start n k := by
    change v ∈ Problem520.harperPartialSumBarrierSet
        (harperScheduledAutomaticLowerBarrier start n)
        (harperScheduledAutomaticUpperBarrier start n) at heta
    exact (Problem520.mem_harperPartialSumBarrierSet.mp heta k).2
  have hprefix :
      Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
          t t eta = Problem520.harperPathPartialSum v k := by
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
          Problem520.harperPathPrefix (show k.val + 1 <= n by omega) v i := by
            rfl
      _ = Problem520.harperPathPartialSum v k :=
        (Problem520.harperPathPartialSum_eq_sum_prefix v k).symm
  have hwidth :=
    Problem520.harperCumulativeScheduledRelativeCellWidth_le_two start n k
  calc
    Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
        t t eta = Problem520.harperPathPartialSum v k := hprefix
    _ <= harperScheduledAutomaticUpperBarrier start n k := hpath
    _ <= 3 := by
      unfold harperScheduledAutomaticUpperBarrier
      linarith





theorem harperSubsetNormalizedDensity_prefix_le_exp_of_mem_centralLowerBallot
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y)
    (heta : eta ∈ harperCentralLowerBallotCubeEvent y start n t)
    (k : Fin n) :
    let S := Problem520.harperScheduledPrimeRangeFrom
      y start (k.val + 1)
    let R := (4 / 3 : Real) *
      (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
    harperSubsetNormalizedDensity y S t eta <=
      Real.exp
        (2 * (3 +
          Problem520.harperLogMainBlockMean y S t t + R) -
          Real.log (harperSubsetOneHeightNormalizer y S)) := by
  dsimp only
  let S := Problem520.harperScheduledPrimeRangeFrom
    y start (k.val + 1)
  let R := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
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
    harperCenteredRangeFrom_le_three_of_mem_centralLowerBallot
      y start n t eta heta k
  change
    2 * Problem520.harperLogBlockSum y S t eta -
          Real.log (harperSubsetOneHeightNormalizer y S) <=
      2 * (3 + Problem520.harperLogMainBlockMean y S t t + R) -
        Real.log (harperSubsetOneHeightNormalizer y S)
  change
    Problem520.harperLogBlockSum y S t eta -
        (Problem520.harperCenteredLinearPrimeBlockSum y S t t eta +
          Problem520.harperLogMainBlockMean y S t t) <= R at hTaylorUpper
  change Problem520.harperCenteredLinearPrimeBlockSum y S t t eta <= 3
    at hcenter
  nlinarith




theorem harperSubsetNormalizedDensity_prefix_le_exp_reciprocalBudget
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y)
    (heta : eta ∈ harperCentralLowerBallotCubeEvent y start n t)
    (k : Fin n) :
    let S := Problem520.harperScheduledPrimeRangeFrom
      y start (k.val + 1)
    let R := (4 / 3 : Real) *
      (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
    let Q := ∑ p ∈ S,
      let x : Real := (p.1 : Real)⁻¹
      x - x ^ (2 : Nat)
    harperSubsetNormalizedDensity y S t eta <=
      Real.exp
        (2 * (3 +
          Problem520.harperLogMainBlockMean y S t t + R) - Q) := by
  dsimp only
  let S := Problem520.harperScheduledPrimeRangeFrom
    y start (k.val + 1)
  let R := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
  let Q := ∑ p ∈ S,
    let x : Real := (p.1 : Real)⁻¹
    x - x ^ (2 : Nat)
  have hcap :=
    harperSubsetNormalizedDensity_prefix_le_exp_of_mem_centralLowerBallot
      y start n t eta heta k
  have hnormalizer : Q <=
      Real.log (harperSubsetOneHeightNormalizer y S) := by
    exact sum_inv_sub_sq_le_log_harperSubsetOneHeightNormalizer y S
  dsimp only at hcap
  apply hcap.trans
  apply Real.exp_le_exp.mpr
  change
    2 * (3 + Problem520.harperLogMainBlockMean y S t t + R) -
          Real.log (harperSubsetOneHeightNormalizer y S) <=
      2 * (3 + Problem520.harperLogMainBlockMean y S t t + R) - Q
  linarith



theorem harperSubsetNormalizedDensity_eq_subset_mul_sdiff
    (y : Nat) {P S : Finset (Problem520.HarperPrimeIndex y)}
    (hPS : P ⊆ S) (s : Real) (eta : Problem520.HarperPrimeCube y) :
    harperSubsetNormalizedDensity y S s eta =
      harperSubsetNormalizedDensity y P s eta *
        harperSubsetNormalizedDensity y (S \ P) s eta := by
  unfold harperSubsetNormalizedDensity
  have hprod := Finset.prod_sdiff
    (f := fun p : Problem520.HarperPrimeIndex y =>
      Problem520.harperCoordinateFactor p.1 s (eta p) /
        (1 + (p.1 : Real)⁻¹)) hPS
  nlinarith

theorem harperSubsetCorrelation_pos
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    0 < harperSubsetCorrelation y S t s := by
  unfold harperSubsetCorrelation
  exact Finset.prod_pos fun p _hp =>
    harperTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) t s




theorem harperSubsetCorrelation_compl_mul_sdiff
    (y : Nat) {P S : Finset (Problem520.HarperPrimeIndex y)}
    (hPS : P ⊆ S) (t s : Real) :
    harperSubsetCorrelation y Sᶜ t s *
        harperSubsetCorrelation y (S \ P) t s =
      harperSubsetCorrelation y Pᶜ t s := by
  unfold harperSubsetCorrelation
  have hdis : Disjoint Sᶜ (S \ P) := by
    rw [Finset.disjoint_left]
    intro p hpCompl hpDiff
    have hpNotS : p ∉ S := by simpa using hpCompl
    exact hpNotS (Finset.mem_sdiff.mp hpDiff).1
  have hset : Sᶜ ∪ (S \ P) = Pᶜ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    constructor
    · intro hp
      rcases hp with hp | hp
      · exact fun hpP => hp (hPS hpP)
      · exact hp.2
    · intro hpP
      by_cases hpS : p ∈ S
      · exact Or.inr ⟨hpS, hpP⟩
      · exact Or.inl hpS
  rw [← Finset.prod_union hdis, hset]




theorem integral_harperSubsetNormalizedDensity_restrict_le_of_prefixCap
    (y : Nat) {P S : Finset (Problem520.HarperPrimeIndex y)}
    (hPS : P ⊆ S) (t s M : Real)
    (A : Set (Problem520.HarperPrimeCube y)) (hM : 0 <= M)
    (hcap : ∀ eta ∈ A,
      harperSubsetNormalizedDensity y P s eta <= M) :
    (∫ eta in A, harperSubsetNormalizedDensity y S s eta
        ∂Problem520.harperTiltedCubeLaw y t) <=
      M * harperSubsetCorrelation y (S \ P) t s := by
  have hAmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← integral_indicator hAmeas]
  calc
    (∫ eta,
        A.indicator (harperSubsetNormalizedDensity y S s) eta
        ∂Problem520.harperTiltedCubeLaw y t) <=
      ∫ eta,
        M * harperSubsetNormalizedDensity y (S \ P) s eta
        ∂Problem520.harperTiltedCubeLaw y t := by
          apply integral_mono Integrable.of_finite Integrable.of_finite
          intro eta
          by_cases heta : eta ∈ A
          · rw [Set.indicator_of_mem heta,
              harperSubsetNormalizedDensity_eq_subset_mul_sdiff y hPS]
            exact mul_le_mul_of_nonneg_right (hcap eta heta)
              (harperSubsetNormalizedDensity_pos y (S \ P) s eta).le
          · rw [Set.indicator_of_notMem heta]
            exact mul_nonneg hM
              (harperSubsetNormalizedDensity_pos y (S \ P) s eta).le
    _ = M * harperSubsetCorrelation y (S \ P) t s := by
      rw [integral_const_mul,
        integral_harperSubsetNormalizedDensity]



theorem HarperEventDependsOn.inter
    {y : Nat} {S : Finset (Problem520.HarperPrimeIndex y)}
    {A B : Set (Problem520.HarperPrimeCube y)}
    (hA : HarperEventDependsOn y S A)
    (hB : HarperEventDependsOn y S B) :
    HarperEventDependsOn y S (A ∩ B) := by
  intro eta xi heq
  simp only [Set.mem_inter_iff, hA eta xi heq, hB eta xi heq]




theorem harperTwoHeightCorrelation_mul_probability_eq_localized
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) (A : Set (Problem520.HarperPrimeCube y))
    (hA : HarperEventDependsOn y S A) :
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real A =
      harperSubsetCorrelation y Sᶜ t s *
        (∫ eta in A, harperSubsetNormalizedDensity y S s eta
          ∂Problem520.harperTiltedCubeLaw y t) := by
  let mu := Problem520.harperTiltedCubeLaw y t
  let active : Problem520.HarperPrimeCube y -> Real :=
    harperSubsetNormalizedDensity y S s
  let outside : Problem520.HarperPrimeCube y -> Real :=
    harperSubsetNormalizedDensity y Sᶜ s
  let restrictS : Problem520.HarperPrimeCube y -> (S -> Bool) :=
    fun eta p => eta p.1
  let restrictOutside :
      Problem520.HarperPrimeCube y -> (↥(Sᶜ) -> Bool) :=
    fun eta p => eta p.1
  let fillS : (S -> Bool) -> Problem520.HarperPrimeCube y :=
    fun z p => if hp : p ∈ S then z ⟨p, hp⟩ else false
  let fillOutside : (↥(Sᶜ) -> Bool) -> Problem520.HarperPrimeCube y :=
    fun z p => if hp : p ∈ Sᶜ then z ⟨p, hp⟩ else false
  let F : Problem520.HarperPrimeCube y -> Real :=
    A.indicator active
  let G : Problem520.HarperPrimeCube y -> Real := outside
  let f : (S -> Bool) -> Real := fun z => F (fillS z)
  let g : (↥(Sᶜ) -> Bool) -> Real := fun z => G (fillOutside z)
  have hactive (eta : Problem520.HarperPrimeCube y) :
      active eta = active (fillS (restrictS eta)) := by
    unfold active harperSubsetNormalizedDensity
    apply Finset.prod_congr rfl
    intro p hp
    simp only [fillS, restrictS, hp, dite_true]
  have houtside (eta : Problem520.HarperPrimeCube y) :
      outside eta = outside (fillOutside (restrictOutside eta)) := by
    unfold outside harperSubsetNormalizedDensity
    apply Finset.prod_congr rfl
    intro p hp
    simp only [fillOutside, restrictOutside, hp, dite_true]
  have hF : F = f ∘ restrictS := by
    funext eta
    have hmem : eta ∈ A ↔ fillS (restrictS eta) ∈ A := by
      apply hA
      intro p hp
      simp only [fillS, restrictS, hp, dite_true]
    by_cases heta : eta ∈ A
    · have hfill : fillS (restrictS eta) ∈ A := hmem.mp heta
      simp only [F, f, Function.comp_apply, Set.indicator_of_mem heta,
        Set.indicator_of_mem hfill]
      exact hactive eta
    · have hfill : fillS (restrictS eta) ∉ A := by
        exact fun h => heta (hmem.mpr h)
      simp only [F, f, Function.comp_apply, Set.indicator_of_notMem heta,
        Set.indicator_of_notMem hfill]
  have hG : G = g ∘ restrictOutside := by
    funext eta
    change outside eta = outside (fillOutside (restrictOutside eta))
    exact houtside eta
  have hrestrict : restrictS ⟂ᵢ[mu] restrictOutside := by
    exact (Problem520.iIndepFun_harperTiltedCube_coordinates y t).indepFun_finset
      S Sᶜ (disjoint_compl_right : Disjoint S Sᶜ)
        (fun _p => measurable_of_finite _)
  have hFG : F ⟂ᵢ[mu] G := by
    rw [hF, hG]
    exact hrestrict.comp (measurable_of_finite f) (measurable_of_finite g)
  have hfactor :
      (∫ eta, F eta * G eta ∂mu) =
        (∫ eta, F eta ∂mu) * ∫ eta, G eta ∂mu :=
    hFG.integral_fun_mul_eq_mul_integral
      (measurable_of_finite F).aestronglyMeasurable
      (measurable_of_finite G).aestronglyMeasurable
  have hAmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [harperTwoHeightCorrelation_mul_probability_eq_oneHeight_restrict]
  calc
    (∫ eta in A, Problem520.normalizedHarperCubeDensity y s eta
        ∂Problem520.harperTiltedCubeLaw y t) =
        ∫ eta, F eta * G eta ∂mu := by
          rw [← integral_indicator hAmeas]
          apply integral_congr_ae
          exact ae_of_all _ fun eta => by
            by_cases heta : eta ∈ A
            · rw [Set.indicator_of_mem heta,
                normalizedHarperCubeDensity_eq_subset_mul_compl y S s eta]
              simp [F, G, active, outside, heta]
            · simp [F, G, active, outside, heta]
    _ = (∫ eta, F eta ∂mu) * ∫ eta, G eta ∂mu := hfactor
    _ = (∫ eta in A, harperSubsetNormalizedDensity y S s eta
          ∂Problem520.harperTiltedCubeLaw y t) *
        harperSubsetCorrelation y Sᶜ t s := by
          rw [show (∫ eta, F eta ∂mu) =
              ∫ eta in A, harperSubsetNormalizedDensity y S s eta
                ∂Problem520.harperTiltedCubeLaw y t by
            rw [← integral_indicator hAmeas],
            show (∫ eta, G eta ∂mu) =
                harperSubsetCorrelation y Sᶜ t s by
              exact integral_harperSubsetNormalizedDensity y Sᶜ t s]
    _ = harperSubsetCorrelation y Sᶜ t s *
        (∫ eta in A, harperSubsetNormalizedDensity y S s eta
          ∂Problem520.harperTiltedCubeLaw y t) := by ring




theorem harperTwoHeightCorrelation_mul_probability_le_of_prefixCap
    (y : Nat) {P S : Finset (Problem520.HarperPrimeIndex y)}
    (hPS : P ⊆ S) (t s M : Real)
    (A : Set (Problem520.HarperPrimeCube y))
    (hA : HarperEventDependsOn y S A) (hM : 0 <= M)
    (hcap : ∀ eta ∈ A,
      harperSubsetNormalizedDensity y P s eta <= M) :
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real A <=
      M * harperSubsetCorrelation y Pᶜ t s := by
  rw [harperTwoHeightCorrelation_mul_probability_eq_localized
    y S t s A hA]
  have hrestricted :=
    integral_harperSubsetNormalizedDensity_restrict_le_of_prefixCap
      y hPS t s M A hM hcap
  calc
    harperSubsetCorrelation y Sᶜ t s *
        (∫ eta in A, harperSubsetNormalizedDensity y S s eta
          ∂Problem520.harperTiltedCubeLaw y t) <=
      harperSubsetCorrelation y Sᶜ t s *
        (M * harperSubsetCorrelation y (S \ P) t s) :=
          mul_le_mul_of_nonneg_left hrestricted
            (harperSubsetCorrelation_pos y Sᶜ t s).le
    _ = M * (harperSubsetCorrelation y Sᶜ t s *
        harperSubsetCorrelation y (S \ P) t s) := by ring
    _ = M * harperSubsetCorrelation y Pᶜ t s := by
      rw [harperSubsetCorrelation_compl_mul_sdiff y hPS]




theorem harperCentralLowerBallot_correlation_probability_eq_localized
    (y start n : Nat) (t s : Real) :
    let S := Problem520.harperScheduledPrimeRangeFrom y start n
    let A : Real -> Set (Problem520.HarperPrimeCube y) := fun u =>
      harperCentralLowerBallotCubeEvent y start n u
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real (A t ∩ A s) =
      harperSubsetCorrelation y Sᶜ t s *
        (∫ eta in A t ∩ A s,
          harperSubsetNormalizedDensity y S s eta
          ∂Problem520.harperTiltedCubeLaw y t) := by
  dsimp only
  apply harperTwoHeightCorrelation_mul_probability_eq_localized
  exact (harperCentralLowerBallotCubeEvent_dependsOn_rangeFrom
      y start n t).inter
    (harperCentralLowerBallotCubeEvent_dependsOn_rangeFrom
      y start n s)


theorem harperCentralLowerBallot_normalizer_probability_eq_localized
    (y start n : Nat) (t s : Real) :
    let S := Problem520.harperScheduledPrimeRangeFrom y start n
    let A : Real -> Set (Problem520.HarperPrimeCube y) := fun u =>
      harperCentralLowerBallotCubeEvent y start n u
    harperTwoHeightNormalizer y t s *
        (harperTwoHeightCubeLaw y t s).real (A t ∩ A s) =
      Problem520.primeEnergyNormalizer y ^ (2 : Nat) *
        harperSubsetCorrelation y Sᶜ t s *
        (∫ eta in A t ∩ A s,
          harperSubsetNormalizedDensity y S s eta
          ∂Problem520.harperTiltedCubeLaw y t) := by
  dsimp only
  rw [harperTwoHeightNormalizer_eq_energy_sq_mul_correlation]
  rw [show
      Problem520.primeEnergyNormalizer y ^ (2 : Nat) *
            harperTwoHeightCorrelation y t s *
              (harperTwoHeightCubeLaw y t s).real
                (harperCentralLowerBallotCubeEvent y start n t ∩
                  harperCentralLowerBallotCubeEvent y start n s) =
        Problem520.primeEnergyNormalizer y ^ (2 : Nat) *
          (harperTwoHeightCorrelation y t s *
            (harperTwoHeightCubeLaw y t s).real
              (harperCentralLowerBallotCubeEvent y start n t ∩
                harperCentralLowerBallotCubeEvent y start n s)) by ring,
    harperCentralLowerBallot_correlation_probability_eq_localized]
  ring





theorem harperCentralLowerBallot_correlation_probability_le_prefix
    (y start n : Nat) (t s : Real) (k : Fin n) :
    let P := Problem520.harperScheduledPrimeRangeFrom
      y start (k.val + 1)
    let R := (4 / 3 : Real) *
      (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
    let Q := ∑ p ∈ P,
      let x : Real := (p.1 : Real)⁻¹
      x - x ^ (2 : Nat)
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harperCentralLowerBallotCubeEvent y start n t ∩
            harperCentralLowerBallotCubeEvent y start n s) <=
      Real.exp
          (2 * (3 +
            Problem520.harperLogMainBlockMean y P s s + R) - Q) *
        harperSubsetCorrelation y Pᶜ t s := by
  dsimp only
  let P := Problem520.harperScheduledPrimeRangeFrom
    y start (k.val + 1)
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let R := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
  let Q := ∑ p ∈ P,
    let x : Real := (p.1 : Real)⁻¹
    x - x ^ (2 : Nat)
  let M := Real.exp
    (2 * (3 + Problem520.harperLogMainBlockMean y P s s + R) - Q)
  have hPS : P ⊆ S := by
    intro p hp
    have hp' :=
      (Problem520.mem_harperScheduledPrimeRangeFrom p).mp hp
    apply (Problem520.mem_harperScheduledPrimeRangeFrom p).mpr
    refine ⟨hp'.1, hp'.2.trans ?_⟩
    apply Problem520.monotone_harperBlockEndpoint
    omega
  apply harperTwoHeightCorrelation_mul_probability_le_of_prefixCap
    y hPS t s M
  · exact (harperCentralLowerBallotCubeEvent_dependsOn_rangeFrom
        y start n t).inter
      (harperCentralLowerBallotCubeEvent_dependsOn_rangeFrom
        y start n s)
  · exact Real.exp_pos _ |>.le
  · intro eta heta
    exact harperSubsetNormalizedDensity_prefix_le_exp_reciprocalBudget
      y start n s eta heta.2 k




theorem harperTwoHeightCubeMass_eq_normalizer_mul_probability
    (y : Nat) (t s : Real)
    (A : Set (Problem520.HarperPrimeCube y)) :
    harperTwoHeightCubeMass y t s A =
      harperTwoHeightNormalizer y t s *
        (harperTwoHeightCubeLaw y t s).real A := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← integral_indicator_one (μ := harperTwoHeightCubeLaw y t s) hA,
    harperTwoHeightNormalizer_mul_integral_cubeLaw_eq]
  unfold harperTwoHeightCubeMass
  rw [← integral_indicator hA]
  apply integral_congr_ae
  exact ae_of_all _ fun eta => by
    by_cases heta : eta ∈ A
    · simp [Set.indicator_of_mem heta]
    · simp [Set.indicator_of_notMem heta]







def HarperCentralLowerBallotLocalizedStatement : Prop :=
  ∃ C : Real, 0 < C ∧ ∃ Y : Nat, ∀ y : Nat,
    Y <= y -> 4 <= y ->
      let n := harper1144LowerBallotPathLength y
      let S := Problem520.harperScheduledPrimeRangeFrom y n n
      let A : Real -> Set (Problem520.HarperPrimeCube y) := fun t =>
        harperCentralLowerBallotCubeEvent y n n t
      (∫ ts,
          Problem520.primeEnergyNormalizer y ^ (2 : Nat) *
            harperSubsetCorrelation y Sᶜ ts.1 ts.2 *
            (∫ eta in A ts.1 ∩ A ts.2,
              harperSubsetNormalizedDensity y S ts.2 eta
              ∂Problem520.harperTiltedCubeLaw y ts.1)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) <=
        ((C * harperInitialCriticalScale y) *
          Real.log (y : Real)) ^ (2 : Nat)



def HarperCentralLowerBallotTwoHeightTiltStatement : Prop :=
  ∃ C : Real, 0 < C ∧ ∃ Y : Nat, ∀ y : Nat,
    Y <= y -> 4 <= y ->
      let n := harper1144LowerBallotPathLength y
      let A : Real -> Set (Problem520.HarperPrimeCube y) := fun t =>
        harperCentralLowerBallotCubeEvent y n n t
      (∫ ts,
          harperTwoHeightNormalizer y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (A ts.1 ∩ A ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) <=
        ((C * harperInitialCriticalScale y) *
          Real.log (y : Real)) ^ (2 : Nat)



theorem harperCentralLowerBallotTwoHeightTiltStatement_of_localized
    (hlocal : HarperCentralLowerBallotLocalizedStatement) :
    HarperCentralLowerBallotTwoHeightTiltStatement := by
  obtain ⟨C, hC, Y, hlocal⟩ := hlocal
  refine ⟨C, hC, Y, ?_⟩
  intro y hyY hy4
  let n := harper1144LowerBallotPathLength y
  let S := Problem520.harperScheduledPrimeRangeFrom y n n
  let A : Real -> Set (Problem520.HarperPrimeCube y) := fun t =>
    harperCentralLowerBallotCubeEvent y n n t
  have hmain := hlocal y hyY hy4
  dsimp only at hmain ⊢
  calc
    (∫ ts,
        harperTwoHeightNormalizer y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperCentralLowerBallotCubeEvent y n n ts.1 ∩
              harperCentralLowerBallotCubeEvent y n n ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) =
      ∫ ts,
        Problem520.primeEnergyNormalizer y ^ (2 : Nat) *
          harperSubsetCorrelation y
            (Problem520.harperScheduledPrimeRangeFrom y n n)ᶜ
            ts.1 ts.2 *
          (∫ eta in
              harperCentralLowerBallotCubeEvent y n n ts.1 ∩
                harperCentralLowerBallotCubeEvent y n n ts.2,
            harperSubsetNormalizedDensity y
              (Problem520.harperScheduledPrimeRangeFrom y n n) ts.2 eta
            ∂Problem520.harperTiltedCubeLaw y ts.1)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand) := by
            apply integral_congr_ae
            exact ae_of_all _ fun ts =>
              harperCentralLowerBallot_normalizer_probability_eq_localized
                y n n ts.1 ts.2
    _ <= ((C * harperInitialCriticalScale y) *
          Real.log (y : Real)) ^ (2 : Nat) := hmain



theorem harperCentralLowerBallotTwoHeightStatement_of_tilt
    (htilt : HarperCentralLowerBallotTwoHeightTiltStatement) :
    HarperCentralLowerBallotTwoHeightStatement := by
  obtain ⟨C, hC, Y, htilt⟩ := htilt
  refine ⟨C, hC, Y, ?_⟩
  intro y hyY hy4
  let n := harper1144LowerBallotPathLength y
  let A : Real -> Set (Problem520.HarperPrimeCube y) := fun t =>
    harperCentralLowerBallotCubeEvent y n n t
  have hmain := htilt y hyY hy4
  dsimp only at hmain ⊢
  simpa only [harperTwoHeightCubeMass_eq_normalizer_mul_probability]
    using hmain



theorem harperRademacherInitialHalfMomentLowerStatement_of_twoHeightTilt
    (htilt : HarperCentralLowerBallotTwoHeightTiltStatement) :
    HarperRademacherInitialHalfMomentLowerStatement :=
  harperRademacherInitialHalfMomentLowerStatement_of_centralLowerBallot
    (harperCentralLowerBallotTwoHeightStatement_of_tilt htilt)



theorem harperRademacherInitialHalfMomentLowerStatement_of_localized
    (hlocal : HarperCentralLowerBallotLocalizedStatement) :
    HarperRademacherInitialHalfMomentLowerStatement :=
  harperRademacherInitialHalfMomentLowerStatement_of_twoHeightTilt
    (harperCentralLowerBallotTwoHeightTiltStatement_of_localized hlocal)

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTwoHeightDeterministic.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section













theorem exists_harperScheduledVerticalCumulativeDrift_diagonal_close :
    ∃ J : Nat, ∀ start n y : Nat, J ≤ start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t : Real, ∀ k : Fin n,
          |Problem520.harperScheduledVerticalCumulativeDrift
                y start n t k -
              Problem520.harperLogMainBlockMean y
                (Problem520.harperScheduledPrimeRangeFrom
                  y start (k.val + 1)) t t| ≤
            (9 / 64 : Real) := by
  obtain ⟨J, hperturb⟩ :=
    Problem520.exists_harperScheduledMovingHeightMainMeanPerturbation
  refine ⟨J, ?_⟩
  intro start n y hstart hy t k
  have hyi : ∀ i : Fin n,
      Problem520.harperBlockEndpoint (start + (i : Nat) + 1) ≤ y := by
    intro i
    exact (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hpoint : ∀ i : Fin n,
      |Problem520.harperScheduledMainMeanVectorVarying y start n t
            (Problem520.harperScheduledVerticalCheckpoint start n t) i -
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y
              (start + (i : Nat))) t t| ≤
        (9 / 2 : Real) *
          ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2)))) := by
    intro i
    simpa only [Problem520.harperScheduledMainMeanVectorVarying] using
      hperturb 0 (start + (i : Nat)) y (by simpa using (show
        J ≤ start + (i : Nat) by omega)) (hyi i)
        t (Problem520.harperScheduledVerticalCheckpoint start n t i)
        ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2))))
        (by positivity)
        (Problem520.harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
          start n t i)
  have hsum :
      |(∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledMainMeanVectorVarying y start n t
            (Problem520.harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            Problem520.harperLogMainBlockMean y
              (Problem520.harperScheduledPrimeBlock y
                (start + (i : Nat))) t t| ≤
        (9 / 64 : Real) := by
    calc
      |(∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledMainMeanVectorVarying y start n t
            (Problem520.harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            Problem520.harperLogMainBlockMean y
              (Problem520.harperScheduledPrimeBlock y
                (start + (i : Nat))) t t| =
          |∑ i ∈ Finset.Iic k,
            (Problem520.harperScheduledMainMeanVectorVarying y start n t
                (Problem520.harperScheduledVerticalCheckpoint start n t) i -
              Problem520.harperLogMainBlockMean y
                (Problem520.harperScheduledPrimeBlock y
                  (start + (i : Nat))) t t)| := by
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ Finset.Iic k,
          |Problem520.harperScheduledMainMeanVectorVarying y start n t
              (Problem520.harperScheduledVerticalCheckpoint start n t) i -
            Problem520.harperLogMainBlockMean y
              (Problem520.harperScheduledPrimeBlock y
                (start + (i : Nat))) t t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (9 / 2 : Real) *
            ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2)))) :=
          Finset.sum_le_sum fun i _hi => hpoint i
      _ = (9 / 2 : Real) *
          (∑ i ∈ Finset.Iic k,
            ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2))))) := by
          rw [Finset.mul_sum]
      _ ≤ (9 / 2 : Real) * (1 / 32 : Real) :=
          mul_le_mul_of_nonneg_left
            (Problem520.sum_Iic_harperScheduledVerticalScaleBudget_le_one_thirtyTwo k)
            (by norm_num)
      _ = (9 / 64 : Real) := by norm_num
  have hrange :
      (∑ i ∈ Finset.Iic k,
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y
              (start + (i : Nat))) t t) =
        Problem520.harperLogMainBlockMean y
          (Problem520.harperScheduledPrimeRangeFrom
            y start (k.val + 1)) t t := by
    rw [Problem520.sum_Iic_eq_sum_fin_prefix
      (fun q => Problem520.harperLogMainBlockMean y
        (Problem520.harperScheduledPrimeBlock y (start + q)) t t) k]
    rw [show
      (∑ i : Fin (k.val + 1),
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y
              (start + (i : Nat))) t t) =
        ∑ q ∈ Finset.range (k.val + 1),
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y (start + q)) t t by
      simpa using (Fin.sum_univ_eq_sum_range
        (fun q : Nat => Problem520.harperLogMainBlockMean y
          (Problem520.harperScheduledPrimeBlock y (start + q)) t t)
        (k.val + 1))]
    exact Problem520.sum_harperLogMainBlockMean_eq_rangeFrom
      y start (k.val + 1) t t
  unfold Problem520.harperScheduledVerticalCumulativeDrift
  rw [hrange] at hsum
  exact hsum


theorem sum_inv_harperScheduledPrimeRangeFrom_eq
    (y start m : Nat) :
    (∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start m,
        (p.1 : Real)⁻¹) =
      ∑ i : Fin m,
        Problem520.harperScheduledReciprocalMass y
          (start + (i : Nat)) := by
  unfold Problem520.harperScheduledPrimeRangeFrom
    Problem520.harperScheduledReciprocalMass
  rw [Finset.sum_biUnion
    (Problem520.pairwiseDisjoint_harperScheduledPrimeBlock_add
      y start m)]
  exact (Fin.sum_univ_eq_sum_range
    (fun i : Nat =>
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + i),
        (p.1 : Real)⁻¹) m).symm




theorem exists_harperCentralPrefixLikelihoodExponent_le :
    ∃ C ≥ 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ s ∈ harperLowerVerticalBand, ∀ k : Fin n,
            let P := Problem520.harperScheduledPrimeRangeFrom
              y start (k.val + 1)
            let R := (4 / 3 : Real) *
              (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
            let Q := ∑ p ∈ P,
              let x : Real := (p.1 : Real)⁻¹
              x - x ^ (2 : Nat)
            2 * (3 +
                Problem520.harperLogMainBlockMean y P s s + R) - Q ≤
              ((k.val + 1 : Nat) : Real) * Real.log 2 + C := by
  obtain ⟨K, hK, Jdrift, hdrift⟩ :=
    Problem520.exists_harperScheduledCentralBandVerticalCumulativeDrift_constant_bound
  obtain ⟨Jmesh, hmesh⟩ :=
    exists_harperScheduledVerticalCumulativeDrift_diagonal_close
  let C : Real := 10 + 3 * K
  let J := max Jdrift Jmesh
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, J, ?_⟩
  intro start n y hstart hy s hs k
  dsimp only
  let m : Nat := k.val + 1
  let P := Problem520.harperScheduledPrimeRangeFrom y start m
  let R : Real := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
  let Q : Real := ∑ p ∈ P,
    let x : Real := (p.1 : Real)⁻¹
    x - x ^ (2 : Nat)
  let T : Real := ∑ i ∈ Finset.Iic k,
    Problem520.harperScheduledReciprocalMass y (start + (i : Nat))
  let V : Real := Problem520.harperScheduledVerticalCumulativeDrift
    y start n s k
  let M : Real := Problem520.harperLogMainBlockMean y P s s
  have hstartDrift : Jdrift + 1 ≤ start := by
    have : Jdrift ≤ J := le_max_left _ _
    omega
  have hstartMesh : Jmesh ≤ start := by
    have : Jmesh ≤ J := le_max_right _ _
    omega
  have hs' : (1 / 3 : Real) ≤ s ∧ s ≤ 1 / 2 := hs
  have hsNonneg : 0 ≤ s := by linarith
  have habs : |s| = s := abs_of_nonneg hsNonneg
  have hsLower : (1 / 2 : Real) ^ (1 + 1) < |s| := by
    rw [habs]
    norm_num
    linarith
  have hsUpper : |s| ≤ (1 / 2 : Real) ^ 1 := by
    rw [habs]
    norm_num
    exact hs'.2
  have hcentral := hdrift 1 start n y hstartDrift hy s
    hsLower hsUpper k
  have hT : |T - (m : Real) * Real.log 2| ≤ K := by
    simpa only [T, m] using hcentral.1
  have hV : |V - (m : Real) * Real.log 2| ≤ K := by
    simpa only [V, m] using hcentral.2
  have hVM : |V - M| ≤ (9 / 64 : Real) := by
    simpa only [V, M, P, m] using
      hmesh start n y hstartMesh hy s k
  have hMupper : M ≤ (m : Real) * Real.log 2 + K + 9 / 64 := by
    have hVupper := le_of_abs_le hV
    have hdiff := neg_le_of_abs_le hVM
    linarith
  have hTlower : (m : Real) * Real.log 2 - K ≤ T := by
    linarith [neg_le_of_abs_le hT]
  have hTP :
      (∑ p ∈ P, (p.1 : Real)⁻¹) = T := by
    rw [sum_inv_harperScheduledPrimeRangeFrom_eq y start m]
    rw [← Problem520.sum_Iic_eq_sum_fin_prefix
      (fun q => Problem520.harperScheduledReciprocalMass y (start + q)) k]
  have hSq :
      (∑ p ∈ P, (p.1 : Real)⁻¹ ^ (2 : Nat)) ≤ 1 := by
    calc
      (∑ p ∈ P, (p.1 : Real)⁻¹ ^ (2 : Nat)) ≤
          ∑ p : Problem520.HarperPrimeIndex y,
            (p.1 : Real)⁻¹ ^ (2 : Nat) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg P.subset_univ
          (fun p _hp _hnot => by positivity)
      _ = harperPrimeSquareBudget y := by
        rfl
      _ ≤ 1 := harperPrimeSquareBudget_le_one y
  have hQeq :
      Q = (∑ p ∈ P, (p.1 : Real)⁻¹) -
        ∑ p ∈ P, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
    dsimp [Q]
    rw [Finset.sum_sub_distrib]
  have hQlower : (m : Real) * Real.log 2 - K - 1 ≤ Q := by
    rw [hQeq, hTP]
    linarith
  have hR : R ≤ 4 / 3 := by
    simpa only [R, Problem520.harperScheduledLogTaylorAllowance] using
      Problem520.harperScheduledLogTaylorAllowance_le_four_thirds start
  change 2 * (3 + M + R) - Q ≤
    (m : Real) * Real.log 2 + C
  dsimp [C]
  linarith



theorem exists_harperCentralPrefixLikelihoodBudget_le_powTwo :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ s ∈ harperLowerVerticalBand, ∀ k : Fin n,
            let P := Problem520.harperScheduledPrimeRangeFrom
              y start (k.val + 1)
            let R := (4 / 3 : Real) *
              (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
            let Q := ∑ p ∈ P,
              let x : Real := (p.1 : Real)⁻¹
              x - x ^ (2 : Nat)
            Real.exp
                (2 * (3 +
                  Problem520.harperLogMainBlockMean y P s s + R) - Q) ≤
              B * (2 : Real) ^ (k.val + 1) := by
  obtain ⟨C, hC, J, hbound⟩ :=
    exists_harperCentralPrefixLikelihoodExponent_le
  refine ⟨Real.exp C, Real.exp_pos C, J, ?_⟩
  intro start n y hstart hy s hs k
  have h := hbound start n y hstart hy s hs k
  dsimp only at h ⊢
  calc
    Real.exp
        (2 * (3 + Problem520.harperLogMainBlockMean y
          (Problem520.harperScheduledPrimeRangeFrom
            y start (k.val + 1)) s s +
          (4 / 3 : Real) *
            (Real.sqrt
              (Problem520.harperBlockEndpoint start : Real))⁻¹) -
          ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom
              y start (k.val + 1),
            ((p.1 : Real)⁻¹ - (p.1 : Real)⁻¹ ^ (2 : Nat))) ≤
      Real.exp (((k.val + 1 : Nat) : Real) * Real.log 2 + C) :=
        Real.exp_le_exp.mpr h
    _ = Real.exp C * (2 : Real) ^ (k.val + 1) := by
      rw [Real.exp_add]
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : Real) < 2)]
      ring




theorem exists_harperCentralLowerBallot_correlation_probability_le_powTwo_compl :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand, ∀ k : Fin n,
              let P := Problem520.harperScheduledPrimeRangeFrom
                y start (k.val + 1)
              harperTwoHeightCorrelation y t s *
                  (harperTwoHeightCubeLaw y t s).real
                    (harperCentralLowerBallotCubeEvent y start n t ∩
                      harperCentralLowerBallotCubeEvent y start n s) ≤
                B * (2 : Real) ^ (k.val + 1) *
                  harperSubsetCorrelation y Pᶜ t s := by
  obtain ⟨B, hB, J, hbudget⟩ :=
    exists_harperCentralPrefixLikelihoodBudget_le_powTwo
  refine ⟨B, hB, J, ?_⟩
  intro start n y hstart hy t ht s hs k
  dsimp only
  have hpoint :=
    harperCentralLowerBallot_correlation_probability_le_prefix
      y start n t s k
  have hcost := hbudget start n y hstart hy s hs k
  dsimp only at hpoint hcost
  exact hpoint.trans (mul_le_mul_of_nonneg_right hcost
    (harperSubsetCorrelation_pos y
      (Problem520.harperScheduledPrimeRangeFrom
        y start (k.val + 1))ᶜ t s).le)

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTerminalCappedBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section



















noncomputable def harperTerminalCenteredCap (n : Nat) : Real :=
  -2 * Real.log (n : Real)




noncomputable def harperTerminalCappedEventLevel (n : Nat) : Real :=
  harperTerminalCenteredCap n + 2



def harperTerminalCappedCentralLowerBallotCubeEvent
    (y start n : Nat) (t : Real) :
    Set (Problem520.HarperPrimeCube y) :=
  harperCentralLowerBallotCubeEvent y start n t ∩
    {eta |
      Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeRangeFrom y start n)
          t t eta <= harperTerminalCappedEventLevel n}





theorem harperTerminalCappedCentralLowerBallotCubeEvent_dependsOn_rangeFrom
    (y start n : Nat) (t : Real) :
    HarperEventDependsOn y
      (Problem520.harperScheduledPrimeRangeFrom y start n)
      (harperTerminalCappedCentralLowerBallotCubeEvent y start n t) := by
  intro eta xi heq
  constructor
  · intro heta
    refine ⟨(harperCentralLowerBallotCubeEvent_dependsOn_rangeFrom
      y start n t eta xi heq).mp heta.1, ?_⟩
    change Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start n)
        t t xi <= harperTerminalCappedEventLevel n
    rw [show Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeRangeFrom y start n)
          t t xi =
        Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeRangeFrom y start n)
          t t eta by
      unfold Problem520.harperCenteredLinearPrimeBlockSum
      apply Finset.sum_congr rfl
      intro p hp
      rw [heq p hp]]
    exact heta.2
  · intro hxi
    refine ⟨(harperCentralLowerBallotCubeEvent_dependsOn_rangeFrom
      y start n t eta xi heq).mpr hxi.1, ?_⟩
    change Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start n)
        t t eta <= harperTerminalCappedEventLevel n
    rw [show Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeRangeFrom y start n)
          t t eta =
        Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeRangeFrom y start n)
          t t xi by
      unfold Problem520.harperCenteredLinearPrimeBlockSum
      apply Finset.sum_congr rfl
      intro p hp
      rw [heq p hp]]
    exact hxi.2



theorem harperSubsetNormalizedDensity_terminal_le_exp_of_mem
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y)
    (heta : eta ∈
      harperTerminalCappedCentralLowerBallotCubeEvent y start n t) :
    let S := Problem520.harperScheduledPrimeRangeFrom y start n
    let R := (4 / 3 : Real) *
      (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
    harperSubsetNormalizedDensity y S t eta <=
      Real.exp
        (2 * (harperTerminalCappedEventLevel n +
          Problem520.harperLogMainBlockMean y S t t + R) -
          Real.log (harperSubsetOneHeightNormalizer y S)) := by
  dsimp only
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let R := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
  have hpos : 0 < harperSubsetNormalizedDensity y S t eta :=
    harperSubsetNormalizedDensity_pos y S t eta
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [log_harperSubsetNormalizedDensity]
  have hTaylor :=
    Problem520.abs_harperLogRangeFrom_sub_centered_add_mean_le
      y start n t t eta
  have hTaylorUpper := le_of_abs_le hTaylor
  change
    Problem520.harperLogBlockSum y S t eta -
        (Problem520.harperCenteredLinearPrimeBlockSum y S t t eta +
          Problem520.harperLogMainBlockMean y S t t) <= R at hTaylorUpper
  have hterminal := heta.2
  change Problem520.harperCenteredLinearPrimeBlockSum y S t t eta <=
    harperTerminalCappedEventLevel n at hterminal
  change
    2 * Problem520.harperLogBlockSum y S t eta -
          Real.log (harperSubsetOneHeightNormalizer y S) <=
      2 * (harperTerminalCappedEventLevel n +
          Problem520.harperLogMainBlockMean y S t t + R) -
        Real.log (harperSubsetOneHeightNormalizer y S)
  linarith


theorem harperSubsetNormalizedDensity_terminal_le_exp_reciprocalBudget
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y)
    (heta : eta ∈
      harperTerminalCappedCentralLowerBallotCubeEvent y start n t) :
    let S := Problem520.harperScheduledPrimeRangeFrom y start n
    let R := (4 / 3 : Real) *
      (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
    let Q := ∑ p ∈ S,
      let x : Real := (p.1 : Real)⁻¹
      x - x ^ (2 : Nat)
    harperSubsetNormalizedDensity y S t eta <=
      Real.exp
        (2 * (harperTerminalCappedEventLevel n +
          Problem520.harperLogMainBlockMean y S t t + R) - Q) := by
  dsimp only
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let R := (4 / 3 : Real) *
    (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
  let Q := ∑ p ∈ S,
    let x : Real := (p.1 : Real)⁻¹
    x - x ^ (2 : Nat)
  have hcap := harperSubsetNormalizedDensity_terminal_le_exp_of_mem
    y start n t eta heta
  have hnormalizer : Q <=
      Real.log (harperSubsetOneHeightNormalizer y S) :=
    sum_inv_sub_sq_le_log_harperSubsetOneHeightNormalizer y S
  dsimp only at hcap
  apply hcap.trans
  apply Real.exp_le_exp.mpr
  linarith



theorem exists_harperTerminalLikelihoodExponent_le :
    ∃ C ≥ 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start → 0 < n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ s ∈ harperLowerVerticalBand,
            let S := Problem520.harperScheduledPrimeRangeFrom y start n
            let R := (4 / 3 : Real) *
              (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
            let Q := ∑ p ∈ S,
              let x : Real := (p.1 : Real)⁻¹
              x - x ^ (2 : Nat)
            2 * (harperTerminalCappedEventLevel n +
                Problem520.harperLogMainBlockMean y S s s + R) - Q ≤
              (n : Real) * Real.log 2 + C -
                4 * Real.log (n : Real) := by
  obtain ⟨C, hC, J, hprefix⟩ :=
    exists_harperCentralPrefixLikelihoodExponent_le
  refine ⟨C + 4, by linarith, J, ?_⟩
  intro start n y hstart hn hy s hs
  dsimp only
  let k : Fin n := ⟨n - 1, by omega⟩
  have hk : k.val + 1 = n := by
    dsimp [k]
    omega
  have h := hprefix start n y hstart hy s hs k
  dsimp only at h
  rw [hk] at h
  unfold harperTerminalCappedEventLevel harperTerminalCenteredCap
  linarith


theorem exists_harperTerminalLikelihoodBudget_le_powTwo_div :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start → 0 < n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ s ∈ harperLowerVerticalBand,
            let S := Problem520.harperScheduledPrimeRangeFrom y start n
            let R := (4 / 3 : Real) *
              (Real.sqrt (Problem520.harperBlockEndpoint start : Real))⁻¹
            let Q := ∑ p ∈ S,
              let x : Real := (p.1 : Real)⁻¹
              x - x ^ (2 : Nat)
            Real.exp
                (2 * (harperTerminalCappedEventLevel n +
                  Problem520.harperLogMainBlockMean y S s s + R) - Q) ≤
              B * (2 : Real) ^ n * ((n : Real)⁻¹ ^ 4) := by
  obtain ⟨C, hC, J, hbound⟩ :=
    exists_harperTerminalLikelihoodExponent_le
  refine ⟨Real.exp C, Real.exp_pos C, J, ?_⟩
  intro start n y hstart hn hy s hs
  have h := hbound start n y hstart hn hy s hs
  dsimp only at h ⊢
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  calc
    Real.exp
        (2 * (harperTerminalCappedEventLevel n +
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeRangeFrom y start n) s s +
          (4 / 3 : Real) *
            (Real.sqrt
              (Problem520.harperBlockEndpoint start : Real))⁻¹) -
          ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
            ((p.1 : Real)⁻¹ - (p.1 : Real)⁻¹ ^ (2 : Nat))) ≤
      Real.exp ((n : Real) * Real.log 2 + C -
        4 * Real.log (n : Real)) :=
        Real.exp_le_exp.mpr h
    _ = Real.exp C * (2 : Real) ^ n * ((n : Real)⁻¹ ^ 4) := by
      rw [show (n : Real) * Real.log 2 + C -
          4 * Real.log (n : Real) =
        ((((n : Real) * Real.log 2 + C - Real.log (n : Real)) -
          Real.log (n : Real)) - Real.log (n : Real)) -
          Real.log (n : Real) by ring,
        Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_sub,
        Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : Real) < 2), Real.exp_log hnR]
      field_simp


theorem exists_harperSubsetNormalizedDensity_terminal_le_powTwo_div :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start → 0 < n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ s ∈ harperLowerVerticalBand,
            ∀ eta ∈ harperTerminalCappedCentralLowerBallotCubeEvent
              y start n s,
              harperSubsetNormalizedDensity y
                  (Problem520.harperScheduledPrimeRangeFrom y start n)
                  s eta ≤
                B * (2 : Real) ^ n * ((n : Real)⁻¹ ^ 4) := by
  obtain ⟨B, hB, J, hbudget⟩ :=
    exists_harperTerminalLikelihoodBudget_le_powTwo_div
  refine ⟨B, hB, J, ?_⟩
  intro start n y hstart hn hy s hs eta heta
  exact (harperSubsetNormalizedDensity_terminal_le_exp_reciprocalBudget
    y start n s eta heta).trans (hbudget start n y hstart hn hy s hs)




theorem
    exists_harperTerminalCapped_correlation_probability_le_powTwo_div_compl :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 ≤ start → 0 < n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              harperTwoHeightCorrelation y t s *
                  (harperTwoHeightCubeLaw y t s).real
                    (harperTerminalCappedCentralLowerBallotCubeEvent
                        y start n t ∩
                      harperTerminalCappedCentralLowerBallotCubeEvent
                        y start n s) ≤
                B * (2 : Real) ^ n * (n : Real)⁻¹ *
                  (n : Real)⁻¹ * (n : Real)⁻¹ *
                  (n : Real)⁻¹ *
                  harperSubsetCorrelation y
                    (Problem520.harperScheduledPrimeRangeFrom
                      y start n)ᶜ t s := by
  obtain ⟨B, hB, J, hpoint⟩ :=
    exists_harperSubsetNormalizedDensity_terminal_le_powTwo_div
  refine ⟨B, hB, J, ?_⟩
  intro start n y hstart hn hy t ht s hs
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let M := B * (2 : Real) ^ n * ((n : Real)⁻¹ ^ 4)
  calc
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harperTerminalCappedCentralLowerBallotCubeEvent y start n t ∩
            harperTerminalCappedCentralLowerBallotCubeEvent y start n s) <=
      M * harperSubsetCorrelation y Sᶜ t s := by
        apply harperTwoHeightCorrelation_mul_probability_le_of_prefixCap
          y (show S ⊆ S from Finset.Subset.rfl) t s M
        · exact
            (harperTerminalCappedCentralLowerBallotCubeEvent_dependsOn_rangeFrom
                y start n t).inter
              (harperTerminalCappedCentralLowerBallotCubeEvent_dependsOn_rangeFrom
                y start n s)
        · dsimp [M]
          positivity
        · intro eta heta
          exact hpoint start n y hstart hn hy s hs eta heta.2
    _ = B * (2 : Real) ^ n * (n : Real)⁻¹ * (n : Real)⁻¹ *
        (n : Real)⁻¹ * (n : Real)⁻¹ *
        harperSubsetCorrelation y
          (Problem520.harperScheduledPrimeRangeFrom y start n)ᶜ t s := by
      dsimp [M, S]
      ring

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperGaussianTerminalBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section













theorem gaussianWalkSurvives_iff_harperPathPartialSum_le
    (n : Nat) (x : Real) (omega : Fin n -> Real) :
    Problem520.gaussianWalkSurvives n x omega ↔
      ∀ k, Problem520.harperPathPartialSum omega k <= x := by
  constructor
  · intro h k
    exact harperPathPartialSum_le_of_gaussianWalkSurvives n x omega h k
  · intro h
    induction n generalizing x with
    | zero => trivial
    | succ n ih =>
        constructor
        · simpa only [Problem520.harperPathPartialSum_zero] using h 0
        · apply ih (x - omega 0) (fun i => omega i.succ)
          intro k
          have hk := h k.succ
          rw [Problem520.harperPathPartialSum_succ] at hk
          linarith



def harperReverseNegate {n : Nat} (omega : Fin n -> Real) : Fin n -> Real :=
  fun i => -omega i.rev



theorem harperPathPartialSum_reverseNegate
    {n : Nat} (omega : Fin n -> Real) (k : Fin n) :
    Problem520.harperPathPartialSum (harperReverseNegate omega) k =
      -∑ i ∈ Finset.Ici k.rev, omega i := by
  unfold Problem520.harperPathPartialSum harperReverseNegate
  rw [Finset.sum_neg_distrib]
  congr 1
  calc
    (∑ i ∈ Finset.Iic k, omega i.rev) =
        ∑ i ∈ (Finset.Iic k).map Fin.revPerm.toEmbedding, omega i := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [show Fin.revPerm.toEmbedding i = i.rev by
        exact Fin.revPerm_apply i]
    _ = ∑ i ∈ Finset.Ici k.rev, omega i := by
      rw [Fin.map_revPerm_Iic]


def harperFinSplit {m n : Nat} (omega : Fin (m + n) -> Real) :
    (Fin m -> Real) × (Fin n -> Real) :=
  (fun i => omega (Fin.castAdd n i), fun j => omega (Fin.natAdd m j))



theorem sum_harperFinSplit
    {m n : Nat} (omega : Fin (m + n) -> Real) :
    (∑ i, omega i) =
      (∑ i, (harperFinSplit omega).1 i) +
        ∑ j, (harperFinSplit omega).2 j := by
  simpa only [harperFinSplit] using Fin.sum_univ_add omega

private theorem map_Iic_castAdd {m : Nat} (k : Fin m) :
    (Finset.Iic k).map (Fin.castAddEmb m) =
      Finset.Iic (Fin.castAdd m k) := by
  ext i
  simp only [Finset.mem_map, Finset.mem_Iic, Fin.castAddEmb_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact_mod_cast hj
  · intro hi
    have hiv : i.val < m := lt_of_le_of_lt (by exact_mod_cast hi) k.isLt
    let j : Fin m := ⟨i.val, hiv⟩
    refine ⟨j, ?_, Fin.ext ?_⟩
    · exact_mod_cast hi
    · rfl

private theorem map_split_prefix {m : Nat} (k : Fin m) (hk : 0 < k.val) :
    (Finset.univ.map (Fin.castAddEmb m)) ∪
        ((Finset.Iio k).map (Fin.natAddEmb m)) =
      Finset.Iic (⟨m + (k.val - 1), by omega⟩ : Fin (m + m)) := by
  ext q
  refine Fin.addCases ?_ ?_ q
  · intro i
    have hleft : Fin.castAdd m i ∈
        Finset.univ.map (Fin.castAddEmb m) :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hright : Fin.castAdd m i ∈
        Finset.Iic
          (⟨m + (k.val - 1), by omega⟩ : Fin (m + m)) := by
      simp only [Finset.mem_Iic]
      change i.val ≤ m + (k.val - 1)
      omega
    simp only [Finset.mem_union]
    exact iff_of_true (Or.inl hleft) hright
  · intro i
    have hnotleft : Fin.natAdd m i ∉
        Finset.univ.map (Fin.castAddEmb m) := by
      intro h
      obtain ⟨j, _hj, heq⟩ := Finset.mem_map.mp h
      have hval := congrArg Fin.val heq
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd,
        Fin.val_natAdd] at hval
      omega
    have hsecond : Fin.natAdd m i ∈
          (Finset.Iio k).map (Fin.natAddEmb m) ↔ i < k := by
      constructor
      · intro h
        obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp h
        have hji : j = i := by
          apply Fin.ext
          have hval := congrArg Fin.val heq
          simpa only [Fin.natAddEmb_apply, Fin.val_natAdd] using
            Nat.add_left_cancel hval
        simpa only [Finset.mem_Iio, hji] using hj
      · intro hi
        exact Finset.mem_map.mpr
          ⟨i, Finset.mem_Iio.mpr hi, rfl⟩
    have htarget : Fin.natAdd m i ∈
          Finset.Iic
            (⟨m + (k.val - 1), by omega⟩ : Fin (m + m)) ↔ i < k := by
      simp only [Finset.mem_Iic]
      change m + i.val ≤ m + (k.val - 1) ↔ i.val < k.val
      omega
    simp only [Finset.mem_union, hnotleft, false_or, hsecond, htarget]





theorem gaussianWalkSurvives_halves_of_terminalDistance_le
    (m : Nat) (x r : Real) (omega : Fin (m + m) -> Real)
    (hsurv : Problem520.gaussianWalkSurvives (m + m) x omega)
    (hterminal : Problem520.gaussianWalkTerminalDistance (m + m) x omega <= r) :
    Problem520.gaussianWalkSurvives m x (harperFinSplit omega).1 ∧
      Problem520.gaussianWalkSurvives m r
        (harperReverseNegate (harperFinSplit omega).2) := by
  let u : Fin m -> Real := (harperFinSplit omega).1
  let v : Fin m -> Real := (harperFinSplit omega).2
  have hall : ∀ k, Problem520.harperPathPartialSum omega k <= x :=
    (gaussianWalkSurvives_iff_harperPathPartialSum_le
      (m + m) x omega).mp hsurv
  have hfirst : Problem520.gaussianWalkSurvives m x u := by
    apply (gaussianWalkSurvives_iff_harperPathPartialSum_le m x u).mpr
    intro k
    let j : Fin (m + m) := Fin.castAdd m k
    have hj := hall j
    unfold Problem520.harperPathPartialSum at hj ⊢
    calc
      (∑ i ∈ Finset.Iic k, u i) =
          ∑ i ∈ (Finset.Iic k).map (Fin.castAddEmb m), omega i := by
        rw [Finset.sum_map]
        rfl
      _ = ∑ i ∈ Finset.Iic j, omega i := by
        rw [show j = Fin.castAdd m k by rfl, map_Iic_castAdd]
      _ ≤ x := hj
  refine ⟨hfirst, ?_⟩
  apply (gaussianWalkSurvives_iff_harperPathPartialSum_le m r
    (harperReverseNegate v)).mpr
  intro k
  rw [harperPathPartialSum_reverseNegate]
  have htotal : x - ((∑ i, u i) + ∑ i, v i) <= r := by
    simpa only [Problem520.gaussianWalkTerminalDistance,
      sum_harperFinSplit, u, v] using hterminal
  by_cases hkzero : k.rev.val = 0
  · have hIci : Finset.Ici k.rev = Finset.univ := by
      ext i
      simp only [Finset.mem_Ici, Finset.mem_univ, iff_true]
      exact Fin.le_iff_val_le_val.mpr (by omega)
    rw [hIci]
    have hmpos : 0 < m := Nat.zero_lt_of_lt k.isLt
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast := harperPathPartialSum_le_of_gaussianWalkSurvives
      m x u hfirst last
    have hIicLast : Finset.Iic last = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      apply Fin.le_iff_val_le_val.mpr
      dsimp [last]
      omega
    unfold Problem520.harperPathPartialSum at hlast
    rw [hIicLast] at hlast
    linarith
  · let j0 : Nat := k.rev.val - 1
    have hj0lt : j0 < m := by
      dsimp [j0]
      omega
    let j : Fin (m + m) :=
      ⟨m + j0, by dsimp [j0]; omega⟩
    have hj := hall j
    have hAB : Disjoint
        (Finset.univ.map (Fin.castAddEmb m))
        ((Finset.Iio k.rev).map (Fin.natAddEmb m)) := by
      rw [Finset.disjoint_left]
      intro q hqA hqB
      obtain ⟨a, _ha, haeq⟩ := Finset.mem_map.mp hqA
      obtain ⟨b, _hb, hbeq⟩ := Finset.mem_map.mp hqB
      have hval := congrArg Fin.val (haeq.trans hbeq.symm)
      simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply,
        Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have hdecomp :
        (∑ i ∈ Finset.Iic j, omega i) =
          (∑ i, u i) + ∑ i ∈ Finset.Iio k.rev, v i := by
      calc
        (∑ i ∈ Finset.Iic j, omega i) =
            ∑ i ∈
              (Finset.univ.map (Fin.castAddEmb m)) ∪
                ((Finset.Iio k.rev).map (Fin.natAddEmb m)), omega i := by
          rw [map_split_prefix k.rev (by omega)]
        _ = (∑ i ∈ Finset.univ.map (Fin.castAddEmb m), omega i) +
            ∑ i ∈ (Finset.Iio k.rev).map (Fin.natAddEmb m), omega i := by
          rw [Finset.sum_union hAB]
        _ = (∑ i, u i) + ∑ i ∈ Finset.Iio k.rev, v i := by
          rw [Finset.sum_map, Finset.sum_map]
          rfl
    have hdisj : Disjoint (Finset.Iio k.rev) (Finset.Ici k.rev) := by
      rw [Finset.disjoint_left]
      intro i hi hci
      exact (not_le_of_gt (Finset.mem_Iio.mp hi))
        (Finset.mem_Ici.mp hci)
    have hunion : Finset.Iio k.rev ∪ Finset.Ici k.rev = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
        Finset.mem_univ, iff_true]
      exact lt_or_ge i k.rev
    have hvSplit :
        (∑ i, v i) =
          (∑ i ∈ Finset.Iio k.rev, v i) +
            ∑ i ∈ Finset.Ici k.rev, v i := by
      rw [← Finset.sum_union hdisj, hunion]
    unfold Problem520.harperPathPartialSum at hj
    rw [hdecomp] at hj
    linarith




theorem measurePreserving_harperFinSplit
    (m n : Nat) (variance : Fin (m + n) -> NNReal) :
    MeasurePreserving (harperFinSplit (m := m) (n := n))
      (Measure.pi (fun i : Fin (m + n) => gaussianReal 0 (variance i)))
      ((Measure.pi (fun i : Fin m =>
          gaussianReal 0 (variance (Fin.castAdd n i)))).prod
        (Measure.pi (fun j : Fin n =>
          gaussianReal 0 (variance (Fin.natAdd m j))))) := by
  let laws : Fin (m + n) -> Measure Real :=
    fun i => gaussianReal 0 (variance i)
  let E : (Fin m ⊕ Fin n -> Real) ≃ᵐ (Fin (m + n) -> Real) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => Real)
      (finSumFinEquiv (m := m) (n := n))
  have hcongr := measurePreserving_piCongrLeft laws
    (finSumFinEquiv (m := m) (n := n))
  have hsum := measurePreserving_sumPiEquivProdPi
    (fun sigma : Fin m ⊕ Fin n => laws (finSumFinEquiv sigma))
  exact hsum.comp (hcongr.symm E)



theorem measurePreserving_harperReverseNegate
    (n : Nat) (variance : Fin n -> NNReal) :
    MeasurePreserving (harperReverseNegate (n := n))
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i)))
      (Measure.pi (fun j : Fin n => gaussianReal 0 (variance j.rev))) := by
  have hcoordinate : ∀ i : Fin n,
      MeasurePreserving (MeasurableEquiv.neg Real)
        (gaussianReal 0 (variance i))
        (gaussianReal 0 (variance (Fin.revPerm i).rev)) := by
    intro i
    constructor
    · exact (MeasurableEquiv.neg Real).measurable
    · simp only [Fin.revPerm_apply, Fin.rev_rev]
      have hneg := gaussianReal_map_neg (μ := (0 : Real)) (v := variance i)
      simp only [neg_zero] at hneg
      exact hneg
  exact measurePreserving_arrowCongr'
    (fun i : Fin n => gaussianReal 0 (variance i))
    (fun j : Fin n => gaussianReal 0 (variance j.rev))
    Fin.revPerm (MeasurableEquiv.neg Real) hcoordinate




def gaussianWalkTerminalNearSet (n : Nat) (x r : Real) :
    Set (Fin n -> Real) :=
  Problem520.gaussianWalkSurvivalSet n x ∩
    {omega | Problem520.gaussianWalkTerminalDistance n x omega <= r}

theorem measurableSet_gaussianWalkTerminalNearSet
    (n : Nat) {x r : Real} (hx : 0 <= x) :
    MeasurableSet (gaussianWalkTerminalNearSet n x r) := by
  apply (Problem520.measurableSet_gaussianWalkSurvivalSet n hx).inter
  unfold Problem520.gaussianWalkTerminalDistance
  have hsum : Measurable (fun omega : Fin n → ℝ => ∑ i, omega i) :=
    Finset.measurable_fun_sum Finset.univ fun i _ => measurable_pi_apply i
  exact measurableSet_le (measurable_const.sub hsum) measurable_const




theorem gaussianWalkTerminalNear_probability_le_two_half_ballots
    (m : Nat) (hm : 0 < m) (variance : Fin (m + m) -> NNReal)
    {x r : Real} (hx : 0 <= x) (hr : 0 <= r)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    (Measure.pi (fun i : Fin (m + m) =>
        gaussianReal 0 (variance i))).real
          (gaussianWalkTerminalNearSet (m + m) x r) <=
      (64 * (x + 2) / Real.sqrt (m : Real)) *
        (64 * (r + 2) / Real.sqrt (m : Real)) := by
  let P : Measure (Fin (m + m) -> Real) :=
    Measure.pi (fun i : Fin (m + m) => gaussianReal 0 (variance i))
  let P1 : Measure (Fin m -> Real) :=
    Measure.pi (fun i : Fin m =>
      gaussianReal 0 (variance (Fin.castAdd m i)))
  let P2 : Measure (Fin m -> Real) :=
    Measure.pi (fun j : Fin m =>
      gaussianReal 0 (variance (Fin.natAdd m j)))
  let P2rev : Measure (Fin m -> Real) :=
    Measure.pi (fun j : Fin m =>
      gaussianReal 0 (variance (Fin.natAdd m j.rev)))
  let A : Set (Fin m -> Real) :=
    Problem520.gaussianWalkSurvivalSet m x
  let B : Set (Fin m -> Real) :=
    {v | Problem520.gaussianWalkSurvives m r (harperReverseNegate v)}
  have hA : MeasurableSet A :=
    Problem520.measurableSet_gaussianWalkSurvivalSet m hx
  have hrev := measurePreserving_harperReverseNegate m
    (fun j : Fin m => variance (Fin.natAdd m j))
  have hB : MeasurableSet B := by
    exact (Problem520.measurableSet_gaussianWalkSurvivalSet m hr).preimage
      hrev.measurable
  have hsplit := measurePreserving_harperFinSplit m m variance
  have hsubset : gaussianWalkTerminalNearSet (m + m) x r <=
      harperFinSplit ⁻¹' (A ×ˢ B) := by
    intro omega homega
    exact gaussianWalkSurvives_halves_of_terminalDistance_le m x r omega
      homega.1 homega.2
  have htransport :
      P.real (harperFinSplit ⁻¹' (A ×ˢ B)) =
        (P1.prod P2).real (A ×ˢ B) := by
    symm
    rw [← hsplit.map_eq]
    exact map_measureReal_apply hsplit.measurable (hA.prod hB)
  have hprod :
      (P1.prod P2).real (A ×ˢ B) = P1.real A * P2.real B := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hreverse : P2.real B =
      P2rev.real (Problem520.gaussianWalkSurvivalSet m r) := by
    change (Measure.pi (fun j : Fin m =>
        gaussianReal 0 (variance (Fin.natAdd m j)))).real B =
      (Measure.pi (fun j : Fin m =>
        gaussianReal 0 (variance (Fin.natAdd m j.rev)))).real
          (Problem520.gaussianWalkSurvivalSet m r)
    rw [← hrev.map_eq]
    exact (map_measureReal_apply hrev.measurable
      (Problem520.measurableSet_gaussianWalkSurvivalSet m hr)).symm
  have hfirst : P1.real A <=
      64 * (x + 2) / Real.sqrt (m : Real) := by
    exact Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
      m hm (fun i => variance (Fin.castAdd m i)) hx
        (fun i => hlower _) (fun i => hupper _)
  have hsecond : P2.real B <=
      64 * (r + 2) / Real.sqrt (m : Real) := by
    rw [hreverse]
    exact Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
      m hm (fun j => variance (Fin.natAdd m j.rev)) hr
        (fun j => hlower _) (fun j => hupper _)
  calc
    P.real (gaussianWalkTerminalNearSet (m + m) x r) <=
        P.real (harperFinSplit ⁻¹' (A ×ˢ B)) := measureReal_mono hsubset
    _ = (P1.prod P2).real (A ×ˢ B) := htransport
    _ = P1.real A * P2.real B := hprod
    _ <= (64 * (x + 2) / Real.sqrt (m : Real)) *
        (64 * (r + 2) / Real.sqrt (m : Real)) := by
      exact mul_le_mul hfirst hsecond measureReal_nonneg (by positivity)



def gaussianWalkTerminalCappedSurvivalSet
    (n : Nat) (x cap : Real) : Set (Fin n -> Real) :=
  Problem520.gaussianWalkSurvivalSet n x ∩
    {omega | (∑ i, omega i) <= cap}






theorem half_exp_neg_two_div_sqrt_le_gaussianTerminalCapped_probability
    (m : Nat) (hm : 0 < m) (variance : Fin (m + m) -> NNReal)
    {cap : Real} (hcap : cap <= 1)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal))
    (hbudget :
      (64 * ((1 : Real) + 2) / Real.sqrt (m : Real)) *
          (64 * ((1 - cap) + 2) / Real.sqrt (m : Real)) <=
        (1 / 2 : Real) *
          (Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real))) :
    (1 / 2 : Real) *
        (Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real)) <=
      (Measure.pi (fun i : Fin (m + m) =>
        gaussianReal 0 (variance i))).real
          (gaussianWalkTerminalCappedSurvivalSet (m + m) 1 cap) := by
  let P : Measure (Fin (m + m) -> Real) :=
    Measure.pi (fun i : Fin (m + m) => gaussianReal 0 (variance i))
  let S : Set (Fin (m + m) -> Real) :=
    Problem520.gaussianWalkSurvivalSet (m + m) 1
  let C : Set (Fin (m + m) -> Real) :=
    gaussianWalkTerminalCappedSurvivalSet (m + m) 1 cap
  let R : Set (Fin (m + m) -> Real) :=
    gaussianWalkTerminalNearSet (m + m) 1 (1 - cap)
  have hcover : S <= C ∪ R := by
    intro omega homega
    by_cases hsum : (∑ i, omega i) <= cap
    · exact Or.inl ⟨homega, hsum⟩
    · exact Or.inr ⟨homega, by
        change (1 : Real) - (∑ i, omega i) <= 1 - cap
        have hsum' : cap < ∑ i, omega i := lt_of_not_ge hsum
        linarith⟩
  have hsurvLower :
      Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real) <= P.real S := by
    exact exp_neg_two_div_sqrt_le_gaussianVarianceWalk_probability_fin
      (m + m) (by omega) variance hlower hupper
  have hnear : P.real R <=
      (1 / 2 : Real) *
        (Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real)) := by
    exact (gaussianWalkTerminalNear_probability_le_two_half_ballots
      m hm variance (x := (1 : Real)) (r := 1 - cap)
      (by norm_num) (sub_nonneg.2 hcap) hlower hupper).trans hbudget
  have hupperCover : P.real S <= P.real C + P.real R :=
    (measureReal_mono hcover).trans (measureReal_union_le C R)
  linarith



theorem tendsto_harperTerminalBallot_ratio :
    Tendsto (fun x : Real =>
      (3 + 2 * Real.log (2 * x)) / Real.sqrt x)
      atTop (nhds 0) := by
  have hsqrt : Tendsto (fun x : Real => Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop
  have hlog : Tendsto (fun x : Real =>
      Real.log x / Real.sqrt x) atTop (nhds 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop
        (by norm_num : (0 : Real) < 1 / 2)).tendsto_div_nhds_zero
  have hconst : Tendsto (fun x : Real =>
      (3 + 2 * Real.log 2) / Real.sqrt x)
      atTop (nhds 0) := by
    simpa only [zero_div] using
      (tendsto_const_nhds.div_atTop hsqrt :
        Tendsto (fun x : Real =>
          (3 + 2 * Real.log 2) / Real.sqrt x)
          atTop (nhds 0))
  have hlogTwo : Tendsto (fun x : Real =>
      2 * (Real.log x / Real.sqrt x)) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hlog
  have hmain := hconst.add hlogTwo
  have heq : (fun x : Real =>
      (3 + 2 * Real.log (2 * x)) / Real.sqrt x) =ᶠ[atTop]
      (fun x : Real =>
        (3 + 2 * Real.log 2) / Real.sqrt x +
          2 * (Real.log x / Real.sqrt x)) := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) hx.ne']
    ring
  simpa only [add_zero] using hmain.congr' heq.symm



theorem eventually_harperTerminalBallot_budget :
    ∀ᶠ m : Nat in atTop,
      (64 * ((1 : Real) + 2) / Real.sqrt (m : Real)) *
          (64 *
              ((1 - harperTerminalCenteredCap (m + m)) + 2) /
            Real.sqrt (m : Real)) <=
        (1 / 2 : Real) *
          (Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real)) := by
  have htNat := tendsto_harperTerminalBallot_ratio.comp
    (tendsto_natCast_atTop_atTop :
      Tendsto (fun m : Nat => (m : Real)) atTop atTop)
  have hc : 0 < Real.exp (-2) / (49152 : Real) := by positivity
  have hsmall := htNat.eventually (eventually_lt_nhds hc)
  filter_upwards [hsmall, eventually_ge_atTop 1] with m hratio hm
  have hmpos : 0 < m := by omega
  have ha : 0 < Real.sqrt (m : Real) :=
    Real.sqrt_pos.2 (by exact_mod_cast hmpos)
  have hq : 0 < Real.sqrt ((m + m : Nat) : Real) :=
    Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m + m by omega))
  change (3 + 2 * Real.log (2 * (m : Real))) /
      Real.sqrt (m : Real) < Real.exp (-2) / 49152 at hratio
  have harg : 2 * (m : Real) = ((m + m : Nat) : Real) := by
    push_cast
    ring
  rw [harg] at hratio
  have hsqrtBound : Real.sqrt ((m + m : Nat) : Real) <=
      2 * Real.sqrt (m : Real) := by
    rw [show ((m + m : Nat) : Real) = 2 * (m : Real) by
        push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : Real) <= 2)]
    have hsqrtTwo : Real.sqrt (2 : Real) <= 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    exact mul_le_mul_of_nonneg_right hsqrtTwo (Real.sqrt_nonneg _)
  have hleft :
      (64 * ((1 : Real) + 2) / Real.sqrt (m : Real)) *
          (64 *
              ((1 - harperTerminalCenteredCap (m + m)) + 2) /
            Real.sqrt (m : Real)) <=
        Real.exp (-2) / (4 * Real.sqrt (m : Real)) := by
    unfold harperTerminalCenteredCap
    rw [show ((1 - (-2 * Real.log ((m + m : Nat) : Real))) + 2) =
        3 + 2 * Real.log ((m + m : Nat) : Real) by ring]
    calc
      (64 * ((1 : Real) + 2) / Real.sqrt (m : Real)) *
          (64 * (3 + 2 * Real.log ((m + m : Nat) : Real)) /
            Real.sqrt (m : Real)) =
          (192 / Real.sqrt (m : Real)) *
            (64 * ((3 + 2 * Real.log ((m + m : Nat) : Real)) /
                Real.sqrt (m : Real))) := by ring
      _ <= (192 / Real.sqrt (m : Real)) *
          (64 * (Real.exp (-2) / 49152)) := by
        gcongr
      _ = Real.exp (-2) / (4 * Real.sqrt (m : Real)) := by
        field_simp
        ring
  calc
    (64 * ((1 : Real) + 2) / Real.sqrt (m : Real)) *
        (64 * ((1 - harperTerminalCenteredCap (m + m)) + 2) /
          Real.sqrt (m : Real)) <=
      Real.exp (-2) / (4 * Real.sqrt (m : Real)) := hleft
    _ <= (1 / 2 : Real) *
        (Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real)) := by
      rw [show (1 / 2 : Real) *
          (Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real)) =
        Real.exp (-2) / (2 * Real.sqrt ((m + m : Nat) : Real)) by ring]
      apply (div_le_div_iff₀ (by positivity :
        0 < 4 * Real.sqrt (m : Real)) (by positivity :
        0 < 2 * Real.sqrt ((m + m : Nat) : Real))).2
      nlinarith [Real.exp_pos (-2)]




theorem eventually_half_exp_neg_two_div_sqrt_le_gaussianTerminalCapped_probability :
    ∀ᶠ m : Nat in atTop, ∀ variance : Fin (m + m) -> NNReal,
      (∀ i, (1 / 4 : NNReal) <= variance i) ->
      (∀ i, variance i <= (1 / 2 : NNReal)) ->
      (1 / 2 : Real) *
          (Real.exp (-2) / Real.sqrt ((m + m : Nat) : Real)) <=
        (Measure.pi (fun i : Fin (m + m) =>
          gaussianReal 0 (variance i))).real
            (gaussianWalkTerminalCappedSurvivalSet (m + m) 1
              (harperTerminalCenteredCap (m + m))) := by
  filter_upwards [eventually_harperTerminalBallot_budget,
    eventually_ge_atTop 1] with m hbudget hm
  intro variance hlower hupper
  have hmpos : 0 < m := by omega
  have hcap : harperTerminalCenteredCap (m + m) <= (1 : Real) := by
    unfold harperTerminalCenteredCap
    have hlog : 0 <= Real.log ((m + m : Nat) : Real) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 <= m + m by omega)
    nlinarith
  exact half_exp_neg_two_div_sqrt_le_gaussianTerminalCapped_probability
    m hmpos variance hcap hlower hupper hbudget



theorem harperTerminalCappedEventLevel_le_one
    {n : Nat} (hn : 8 <= n) :
    harperTerminalCappedEventLevel n <= (1 : Real) := by
  have hnpos : (0 : Real) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogmono : Real.log (8 : Real) <= Real.log (n : Real) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog8 : (2 : Real) <= Real.log 8 := by
    rw [show (8 : Real) = 2 ^ (3 : Nat) by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_two_gt_d9]
  unfold harperTerminalCappedEventLevel harperTerminalCenteredCap
  nlinarith


theorem harperPathPartialSum_eq_terminal_sum
    {n : Nat} (omega : Fin n -> Real) (k : Fin n)
    (hk : k.val + 1 = n) :
    Problem520.harperPathPartialSum omega k = ∑ i, omega i := by
  unfold Problem520.harperPathPartialSum
  have hIic : Finset.Iic k = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    apply Fin.le_iff_val_le_val.mpr
    omega
  rw [hIic]



noncomputable def harperScheduledTerminalCappedUpperBarrier
    (start n : Nat) (k : Fin n) : Real :=
  if k.val + 1 = n then harperTerminalCappedEventLevel n
  else harperScheduledAutomaticUpperBarrier start n k





theorem gaussianTerminalCapped_inter_box_subset_contractedTerminalBarrier
    (start n : Nat) :
    gaussianWalkTerminalCappedSurvivalSet n 1
          (harperTerminalCenteredCap n) ∩
        Problem520.harperCoordinateBox
          (Problem520.harperScheduledModerateRadius start n) <=
      Problem520.harperPartialSumBarrierSet
          (fun k => harperScheduledAutomaticLowerBarrier start n k +
            Problem520.harperCumulativeCellWidth
              (Problem520.harperScheduledRelativeCellWidth start n) k)
          (fun k => harperScheduledTerminalCappedUpperBarrier start n k -
            Problem520.harperCumulativeCellWidth
              (Problem520.harperScheduledRelativeCellWidth start n) k) ∩
        Problem520.harperCoordinateBox
          (Problem520.harperScheduledModerateRadius start n) := by
  rintro omega ⟨⟨hsurv, hterminal⟩, hbox⟩
  refine ⟨?_, hbox⟩
  intro k
  let R := Problem520.harperScheduledModerateRadius start n
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  have hlowerPath :
      -(∑ i ∈ Finset.Iic k, R i) <=
        Problem520.harperPathPartialSum omega k := by
    unfold Problem520.harperPathPartialSum
    have hcoord : ∀ i ∈ Finset.Iic k, -R i <= omega i := by
      intro i _hi
      exact (abs_le.mp ((Problem520.mem_harperCoordinateBox.mp hbox) i)).1
    have hsum := Finset.sum_le_sum hcoord
    simpa only [Finset.sum_neg_distrib] using hsum
  constructor
  · dsimp only [harperScheduledAutomaticLowerBarrier, delta, R]
    linarith
  · by_cases hk : k.val + 1 = n
    · have hsum : Problem520.harperPathPartialSum omega k <=
          harperTerminalCenteredCap n := by
        rw [harperPathPartialSum_eq_terminal_sum omega k hk]
        exact hterminal
      have hwidth :=
        Problem520.harperCumulativeScheduledRelativeCellWidth_le_two
          start n k
      dsimp only [harperScheduledTerminalCappedUpperBarrier]
      rw [if_pos hk]
      unfold harperTerminalCappedEventLevel
      linarith
    · have hupperPath : Problem520.harperPathPartialSum omega k <= 1 :=
        harperPathPartialSum_le_of_gaussianWalkSurvives n 1 omega hsurv k
      dsimp only [harperScheduledTerminalCappedUpperBarrier,
        harperScheduledAutomaticUpperBarrier]
      rw [if_neg hk]
      linarith




theorem harperTerminalBarrier_preimage_subset_cappedBallotEvent
    (y start n : Nat) (hn : 8 <= n) (t : Real) :
    (Problem520.harperScheduledCenteredBlockVectorVarying
        y start n t (fun _i : Fin n => t)) ⁻¹'
      Problem520.harperPartialSumBarrierSet
        (harperScheduledAutomaticLowerBarrier start n)
        (harperScheduledTerminalCappedUpperBarrier start n) <=
      harperTerminalCappedCentralLowerBallotCubeEvent y start n t := by
  intro eta heta
  have hlevel := harperTerminalCappedEventLevel_le_one hn
  have hcentral : eta ∈ harperCentralLowerBallotCubeEvent y start n t := by
    change Problem520.harperScheduledCenteredBlockVectorVarying
        y start n t (fun _i : Fin n => t) eta ∈
      Problem520.harperPartialSumBarrierSet
        (harperScheduledAutomaticLowerBarrier start n)
        (harperScheduledAutomaticUpperBarrier start n)
    intro k
    have hkbar := heta k
    refine ⟨hkbar.1, ?_⟩
    by_cases hk : k.val + 1 = n
    · have hwidth : 0 <= Problem520.harperCumulativeCellWidth
          (Problem520.harperScheduledRelativeCellWidth start n) k := by
        exact Problem520.harperCumulativeCellWidth_nonneg
          (fun i => (Problem520.harperScheduledRelativeCellWidth_pos
            start n i).le) k
      have hkupper : Problem520.harperPathPartialSum
          (Problem520.harperScheduledCenteredBlockVectorVarying
            y start n t (fun _i : Fin n => t) eta) k <=
          harperTerminalCappedEventLevel n := by
        simpa only [harperScheduledTerminalCappedUpperBarrier,
          if_pos hk] using hkbar.2
      unfold harperScheduledAutomaticUpperBarrier
      linarith
    · simpa only [harperScheduledTerminalCappedUpperBarrier,
        if_neg hk] using hkbar.2
  refine ⟨hcentral, ?_⟩
  let k : Fin n := ⟨n - 1, by omega⟩
  have hk : k.val + 1 = n := by dsimp [k]; omega
  have hkbar := heta k
  have hterminalPath : Problem520.harperPathPartialSum
      (Problem520.harperScheduledCenteredBlockVectorVarying
        y start n t (fun _i : Fin n => t) eta) k <=
      harperTerminalCappedEventLevel n := by
    simpa only [harperScheduledTerminalCappedUpperBarrier,
      if_pos hk] using hkbar.2
  rw [harperPathPartialSum_eq_terminal_sum _ k hk] at hterminalPath
  change Problem520.harperCenteredLinearPrimeBlockSum y
      (Problem520.harperScheduledPrimeRangeFrom y start n) t t eta <=
    harperTerminalCappedEventLevel n
  rw [← Problem520.sum_harperScheduledCenteredBlockVector_eq_rangeFrom
    y start n t t eta]
  simpa only [Problem520.harperScheduledCenteredBlockVector,
    Problem520.harperScheduledCenteredBlockVectorVarying] using hterminalPath




theorem
    exists_three_fourths_mul_terminalGaussianBallot_sub_boxTail_le_harperTerminalCappedBallot :
    ∃ J : Nat, ∀ d start : Nat, J + d <= start ->
      ∀ n : Nat, 8 <= n ->
      ∀ y : Nat, Problem520.harperBlockEndpoint (start + n) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
          (1 / 2 : Real) *
              (Real.exp (-2) / Real.sqrt (n : Real)) <=
            (Measure.pi (fun i : Fin n =>
              Problem520.harperGaussianBlockLaw y
                (Problem520.harperScheduledPrimeBlock y
                  (start + (i : Nat))) t t)).real
              (gaussianWalkTerminalCappedSurvivalSet n 1
                (harperTerminalCenteredCap n)) ->
          (3 / 4 : Real) *
              ((1 / 2 : Real) *
                  (Real.exp (-2) / Real.sqrt (n : Real)) -
                (Measure.pi (fun i : Fin n =>
                  Problem520.harperGaussianBlockLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + (i : Nat))) t t)).real
                  (Problem520.harperCoordinateBox
                    (Problem520.harperScheduledModerateRadius start n))ᶜ) <=
            (Problem520.harperTiltedCubeLaw y t).real
              (harperTerminalCappedCentralLowerBallotCubeEvent
                y start n t) := by
  obtain ⟨J, hreverse⟩ :=
    exists_three_fourths_mul_gaussian_contractedBarrier_le_harperScheduledCentralBandBarrier
  refine ⟨J, ?_⟩
  intro d start hstart n hn y hy t htLower htUpper hgaussian
  let Q : Measure (Fin n -> Real) := Measure.pi (fun i : Fin n =>
    Problem520.harperGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t)
  let P : Measure (Fin n -> Real) := Measure.pi (fun i : Fin n =>
    Problem520.harperCenteredLinearBlockLaw y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t)
  let A := gaussianWalkTerminalCappedSurvivalSet n 1
    (harperTerminalCenteredCap n)
  let B := Problem520.harperCoordinateBox
    (Problem520.harperScheduledModerateRadius start n)
  let lower := harperScheduledAutomaticLowerBarrier start n
  let upper := harperScheduledTerminalCappedUpperBarrier start n
  let contracted := Problem520.harperPartialSumBarrierSet
      (fun k => lower k + Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k)
      (fun k => upper k - Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k) ∩ B
  let barrier := Problem520.harperPartialSumBarrierSet lower upper
  have hcover : A <= (A ∩ B) ∪ Bᶜ := by
    intro omega homega
    by_cases hbox : omega ∈ B
    · exact Or.inl ⟨homega, hbox⟩
    · exact Or.inr hbox
  have hsplit : Q.real A <= Q.real (A ∩ B) + Q.real Bᶜ :=
    (measureReal_mono hcover).trans (measureReal_union_le _ _)
  have hinterLower :
      (1 / 2 : Real) *
          (Real.exp (-2) / Real.sqrt (n : Real)) - Q.real Bᶜ <=
        Q.real (A ∩ B) := by
    change (1 / 2 : Real) *
        (Real.exp (-2) / Real.sqrt (n : Real)) <= Q.real A at hgaussian
    linarith
  have hinside : A ∩ B <= contracted := by
    simpa only [A, B, contracted, lower, upper] using
      gaussianTerminalCapped_inter_box_subset_contractedTerminalBarrier
        start n
  have hcontracted : Q.real (A ∩ B) <= Q.real contracted :=
    measureReal_mono hinside
  have hreverseMain := hreverse d start hstart n y hy t
    htLower htUpper lower upper
  have hbarrier : (3 / 4 : Real) * Q.real contracted <=
      P.real barrier := by
    simpa only [Q, P, B, contracted, barrier, lower, upper] using hreverseMain
  have hmap : P.real barrier =
      (Problem520.harperTiltedCubeLaw y t).real
        ((Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n => t)) ⁻¹' barrier) := by
    rw [Problem520.harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
      y start n t (fun _i : Fin n => t) barrier
      (Problem520.measurableSet_harperPartialSumBarrierSet lower upper)]
  have hevent :
      (Problem520.harperTiltedCubeLaw y t).real
          ((Problem520.harperScheduledCenteredBlockVectorVarying
            y start n t (fun _i : Fin n => t)) ⁻¹' barrier) <=
        (Problem520.harperTiltedCubeLaw y t).real
          (harperTerminalCappedCentralLowerBallotCubeEvent
            y start n t) := by
    exact measureReal_mono (by
      simpa only [barrier, lower, upper] using
        harperTerminalBarrier_preimage_subset_cappedBallotEvent
          y start n hn t)
  change (3 / 4 : Real) *
      ((1 / 2 : Real) *
          (Real.exp (-2) / Real.sqrt (n : Real)) - Q.real Bᶜ) <=
    (Problem520.harperTiltedCubeLaw y t).real
      (harperTerminalCappedCentralLowerBallotCubeEvent y start n t)
  calc
    (3 / 4 : Real) *
        ((1 / 2 : Real) *
            (Real.exp (-2) / Real.sqrt (n : Real)) - Q.real Bᶜ) <=
      (3 / 4 : Real) * Q.real (A ∩ B) := by gcongr
    _ <= (3 / 4 : Real) * Q.real contracted := by gcongr
    _ <= P.real barrier := hbarrier
    _ = (Problem520.harperTiltedCubeLaw y t).real
        ((Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n => t)) ⁻¹' barrier) := hmap
    _ <= (Problem520.harperTiltedCubeLaw y t).real
        (harperTerminalCappedCentralLowerBallotCubeEvent
          y start n t) := hevent





theorem
    exists_eventually_three_sixteenths_mul_exp_neg_two_div_sqrt_le_harperTiltedCubeLaw_terminalCappedBallot :
    ∃ J m0 : Nat, ∀ d start : Nat, J + d <= start ->
      ∀ m : Nat, m0 <= m ->
      ∀ y : Nat, Problem520.harperBlockEndpoint (start + (m + m)) <= y ->
        ∀ t : Real,
          (1 / 2 : Real) ^ (d + 1) < |t| ->
          |t| <= (1 / 2 : Real) ^ d ->
          64 * (1 / 2 : Real) ^ start <=
            (1 / 4 : Real) *
              (Real.exp (-2) /
                Real.sqrt ((m + m : Nat) : Real)) ->
          (3 / 16 : Real) *
              (Real.exp (-2) /
                Real.sqrt ((m + m : Nat) : Real)) <=
            (Problem520.harperTiltedCubeLaw y t).real
              (harperTerminalCappedCentralLowerBallotCubeEvent
                y start (m + m) t) := by
  obtain ⟨Jtransfer, htransfer⟩ :=
    exists_three_fourths_mul_terminalGaussianBallot_sub_boxTail_le_harperTerminalCappedBallot
  obtain ⟨Jvar, hvar⟩ :=
    Problem520.exists_harperScheduledCentralBandVarianceVector_quarter_half
  obtain ⟨m0, hm0⟩ := eventually_atTop.1
    eventually_half_exp_neg_two_div_sqrt_le_gaussianTerminalCapped_probability
  refine ⟨max 8 (max Jtransfer Jvar), max 4 m0, ?_⟩
  intro d start hstart m hm y hy t htLower htUpper hbudget
  have hstart8 : 8 <= start := by omega
  have hstartTransfer : Jtransfer + d <= start := by omega
  have hstartVar : Jvar + d <= start := by omega
  have hm0' : m0 <= m := by omega
  let n : Nat := m + m
  have hn8 : 8 <= n := by dsimp [n]; omega
  let variance : Fin n -> NNReal := fun i =>
    Problem520.harperLinearBlockVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t
  let Q : Measure (Fin n -> Real) := Measure.pi (fun i : Fin n =>
    Problem520.harperGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y
        (start + (i : Nat))) t t)
  let box := Problem520.harperCoordinateBox
    (Problem520.harperScheduledModerateRadius start n)
  let ballotMass := Real.exp (-2) / Real.sqrt (n : Real)
  have hvarianceVector := hvar d start hstartVar n y
    (by simpa only [n] using hy) t htLower htUpper
    (fun _i : Fin n => t) (by intro i; simp)
  have hlower : ∀ i, (1 / 4 : NNReal) <= variance i := by
    intro i
    exact_mod_cast (hvarianceVector i).1.le
  have hupper : ∀ i, variance i <= (1 / 2 : NNReal) := by
    intro i
    exact_mod_cast (hvarianceVector i).2.le
  have hgaussian : (1 / 2 : Real) * ballotMass <=
      Q.real (gaussianWalkTerminalCappedSurvivalSet n 1
        (harperTerminalCenteredCap n)) := by
    have h := hm0 m hm0' variance hlower hupper
    simpa only [n, variance, Q, ballotMass,
      Problem520.harperGaussianBlockLaw] using h
  have hvarianceUpper : ∀ i : Fin n,
      Problem520.harperLinearBlockVariance y
          (Problem520.harperScheduledPrimeBlock y
            (start + (i : Nat))) t t <= (1 / 2 : Real) := by
    intro i
    exact (hvarianceVector i).2.le
  have hbox : Q.real boxᶜ <= 64 * (1 / 2 : Real) ^ start := by
    simpa only [Q, box] using
      harperScheduledGaussianProductMeasure_box_compl_le
        t hstart8 hvarianceUpper
  have hboxBudget : Q.real boxᶜ <= (1 / 4 : Real) * ballotMass :=
    hbox.trans (by simpa only [n, ballotMass] using hbudget)
  have hmain := htransfer d start hstartTransfer n hn8 y
    (by simpa only [n] using hy) t htLower htUpper hgaussian
  change (3 / 16 : Real) * ballotMass <=
    (Problem520.harperTiltedCubeLaw y t).real
      (harperTerminalCappedCentralLowerBallotCubeEvent y start n t)
  have hremaining : (1 / 4 : Real) * ballotMass <=
      (1 / 2 : Real) * ballotMass - Q.real boxᶜ := by
    linarith
  calc
    (3 / 16 : Real) * ballotMass =
        (3 / 4 : Real) * ((1 / 4 : Real) * ballotMass) := by ring
    _ <= (3 / 4 : Real) *
        ((1 / 2 : Real) * ballotMass - Q.real boxᶜ) := by gcongr
    _ <= (Problem520.harperTiltedCubeLaw y t).real
        (harperTerminalCappedCentralLowerBallotCubeEvent
          y start n t) := by
      simpa only [Q, box, ballotMass] using hmain

end
end Problem1144
end Erdos

end
