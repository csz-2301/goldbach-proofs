import Conjectures.Erdos.P1144.Part21
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Erdos.P1144.MathlibCompat
import Conjectures.Erdos.P1144.Part18
import Conjectures.Erdos.P1144.Part22
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Conjectures.Erdos.P1144.Part09
import Conjectures.Erdos.P1144.Part02
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.P1144.Part12
import Conjectures.Erdos.P1144.Part10
import Conjectures.Erdos.P1144.Part23
import Conjectures.Erdos.P1144.Part01
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Fernique

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperBlockLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos
namespace Problem520











noncomputable def harperCenteredLinearBlockLaw
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) : Measure ℝ :=
  Measure.map (harperCenteredLinearPrimeBlockSum y S t u)
    (harperTiltedCubeLaw y t)

instance harperCenteredLinearBlockLaw_isProbabilityMeasure
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    IsProbabilityMeasure (harperCenteredLinearBlockLaw y S t u) := by
  unfold harperCenteredLinearBlockLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_of_finite _).aemeasurable


noncomputable def harperLinearBlockVarianceNNReal
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) : NNReal :=
  ⟨harperLinearBlockVariance y S t u,
    by
      unfold harperLinearBlockVariance
      exact Finset.sum_nonneg fun p hp ↦
        harperCenteredLinearPrimeVariance_nonneg p.1 t u⟩

@[simp] theorem coe_harperLinearBlockVarianceNNReal
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    (harperLinearBlockVarianceNNReal y S t u : ℝ) =
      harperLinearBlockVariance y S t u := rfl


noncomputable def harperGaussianBlockLaw
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) : Measure ℝ :=
  gaussianReal 0 (harperLinearBlockVarianceNNReal y S t u)

instance harperGaussianBlockLaw_isProbabilityMeasure
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    IsProbabilityMeasure (harperGaussianBlockLaw y S t u) := by
  unfold harperGaussianBlockLaw
  infer_instance



theorem charFun_harperCenteredLinearBlockLaw
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u v : ℝ) :
    charFun (harperCenteredLinearBlockLaw y S t u) v =
      harperTiltedLinearPrimeBlockCharacteristic y S t u v := by
  rw [charFun_apply_real]
  unfold harperCenteredLinearBlockLaw
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  unfold harperTiltedLinearPrimeBlockCharacteristic
    harperCharacteristicBlockExponent
  apply integral_congr_ae
  exact ae_of_all _ fun eta ↦ by
    push_cast
    rfl


theorem charFun_harperGaussianBlockLaw
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u v : ℝ) :
    charFun (harperGaussianBlockLaw y S t u) v =
      Complex.exp
        (-((v ^ 2 * harperLinearBlockVariance y S t u / 2 : ℝ) : ℂ)) := by
  unfold harperGaussianBlockLaw
  rw [charFun_gaussianReal]
  simp only [coe_harperLinearBlockVarianceNNReal,
    mul_zero, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  push_cast
  ring_nf



theorem norm_charFun_harperScheduledBlockLaw_sub_gaussian_le
    (y j : ℕ) (t u v : ℝ)
    (hsmall : ∀ p ∈ harperScheduledPrimeBlock y j,
      |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1)
    (hquad : ∀ p ∈ harperScheduledPrimeBlock y j,
      harperPrimeGaussianQuadratic p.1 t u v ≤ 1 / 2) :
    ‖charFun (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u) v -
        charFun (harperGaussianBlockLaw y
          (harperScheduledPrimeBlock y j) t u) v‖ ≤
      (16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 3 +
        harperBlockGaussianQuarticBudget y
          (harperScheduledPrimeBlock y j) t u * |v| ^ 4 := by
  rw [charFun_harperCenteredLinearBlockLaw,
    charFun_harperGaussianBlockLaw]
  exact norm_harperScheduledBlockCharacteristic_sub_gaussian_le_cubic_quartic
    y j t u v hsmall hquad

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperGaussianCDF.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Erdos
namespace Problem520





theorem abs_cdf_gaussianReal_sub_le_inv_sqrt
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    |cdf (gaussianReal m v) x - cdf (gaussianReal m v) y| ≤
      (Real.sqrt (v : ℝ))⁻¹ * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · have hyx : y ≤ x := le_of_not_ge hxy
    have h := this y x hyx
    simpa only [abs_sub_comm] using h
  have hmono : cdf (gaussianReal m v) x ≤ cdf (gaussianReal m v) y :=
    monotone_cdf (gaussianReal m v) hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  rw [← measureReal_Ioc_eq_cdf_sub (gaussianReal m v) hxy]
  calc
    (gaussianReal m v).real (Ioc x y) ≤
        (gaussianReal m v).real (Icc x y) :=
      measureReal_mono Ioc_subset_Icc_self
    _ ≤ (y - x) / Real.sqrt (v : ℝ) :=
      gaussianReal_real_Icc_le_inv_sqrt m hv hxy
    _ = (Real.sqrt (v : ℝ))⁻¹ * (y - x) := by ring



theorem gaussianPDFReal_zero_ge_of_variance_mem
    {v : ℝ≥0} (hvLower : (1 / 3 : ℝ) ≤ (v : ℝ))
    (hvUpper : (v : ℝ) ≤ 3 / 8)
    {a delta x : ℝ} (hdelta1 : delta ≤ 1)
    (hx : x ∈ Ioc a (a + delta)) :
    (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2) ≤
      gaussianPDFReal 0 v x := by
  have hv : v ≠ 0 := by
    intro hzero
    simp only [hzero, NNReal.coe_zero] at hvLower
    norm_num at hvLower
  have hvpos : 0 < (v : ℝ) := by linarith
  have hdenpos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    apply Real.sqrt_pos.2
    positivity
  have hinside : 2 * Real.pi * (v : ℝ) ≤ 4 := by
    calc
      2 * Real.pi * (v : ℝ) ≤ 2 * Real.pi * (3 / 8 : ℝ) := by gcongr
      _ ≤ 4 := by nlinarith [Real.pi_lt_four]
  have hdensqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    nlinarith [hinside]
  have hcoef : (1 / 2 : ℝ) ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le hdenpos hdensqrt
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
  have hbase : 0 ≤ (|a| + 1) ^ 2 := sq_nonneg _
  have hdenLower : (2 / 3 : ℝ) ≤ 2 * (v : ℝ) := by linarith
  have hquot : x ^ 2 / (2 * (v : ℝ)) ≤ 2 * (|a| + 1) ^ 2 := by
    calc
      x ^ 2 / (2 * (v : ℝ)) ≤
          (|a| + 1) ^ 2 / (2 * (v : ℝ)) := by gcongr
      _ ≤ (|a| + 1) ^ 2 / (2 / 3 : ℝ) := by
        exact div_le_div_of_nonneg_left hbase (by norm_num) hdenLower
      _ ≤ 2 * (|a| + 1) ^ 2 := by
        rw [div_eq_mul_inv]
        norm_num
        nlinarith
  have hexp : Real.exp (-2 * (|a| + 1) ^ 2) ≤
      Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
    apply Real.exp_le_exp.mpr
    calc
      -2 * (|a| + 1) ^ 2 = -(2 * (|a| + 1) ^ 2) := by ring
      _ ≤ -(x ^ 2 / (2 * (v : ℝ))) := neg_le_neg hquot
      _ = -x ^ 2 / (2 * (v : ℝ)) := by ring
  unfold gaussianPDFReal
  simp only [sub_zero]
  exact mul_le_mul hcoef hexp (by positivity) (by positivity)



theorem gaussianReal_real_Ioc_ge_of_variance_mem
    {v : ℝ≥0} (hvLower : (1 / 3 : ℝ) ≤ (v : ℝ))
    (hvUpper : (v : ℝ) ≤ 3 / 8)
    {a delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) ≤
      (gaussianReal 0 v).real (Ioc a (a + delta)) := by
  have hv : v ≠ 0 := by
    intro hzero
    simp only [hzero, NNReal.coe_zero] at hvLower
    norm_num at hvLower
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv]
  rw [ENNReal.toReal_ofReal]
  · calc
      (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) =
          ∫ _x in Ioc a (a + delta),
            (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ a + delta - a)]
        simp only [smul_eq_mul]
        ring
      _ ≤ ∫ x in Ioc a (a + delta), gaussianPDFReal 0 v x := by
        apply setIntegral_mono_on
        · exact MeasureTheory.integrableOn_const
            (μ := volume) (s := Ioc a (a + delta))
            (C := (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2))
            (hs := by rw [Real.volume_Ioc]; simp)
        · exact (integrable_gaussianPDFReal 0 v).integrableOn
        · exact measurableSet_Ioc
        · intro x hx
          exact gaussianPDFReal_zero_ge_of_variance_mem
            hvLower hvUpper hdelta1 hx
  · exact integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 v x

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFejerCDFDensity.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped Interval Pointwise

namespace Erdos
namespace Problem520




theorem cdf_harperFejerMeasure_eq_integral (x : ℝ) :
    cdf harperFejerMeasure x =
      ∫ y in Iic x, harperFejerDensity y := by
  rw [cdf_eq_real, harperFejerMeasure, measureReal_def,
    withDensity_apply _ measurableSet_Iic]
  refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).symm
  · exact ae_of_all _ fun y ↦ harperFejerDensity_nonneg y
  · exact continuous_harperFejerDensity.measurable.aestronglyMeasurable.restrict



theorem cdf_harperFejerMeasureScaled_eq_integral
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    cdf (harperFejerMeasureScaled T) x =
      ∫ y in Iic x, T * harperFejerDensity (T * y) := by
  have hpre : (T⁻¹ * ·) ⁻¹' Iic x = Iic (T * x) := by
    ext y
    change T⁻¹ * y ≤ x ↔ y ≤ T * x
    rw [inv_mul_le_iff₀ hT]
  have hmap : cdf (harperFejerMeasureScaled T) x =
      cdf harperFejerMeasure (T * x) := by
    rw [cdf_eq_real, cdf_eq_real, harperFejerMeasureScaled,
      map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre]
  rw [hmap, cdf_harperFejerMeasure_eq_integral]
  have hchange := Measure.setIntegral_comp_smul_of_pos
    (volume : Measure ℝ) harperFejerDensity (Iic x) hT
  simp only [smul_eq_mul, Module.finrank_self, pow_one,
    LinearOrderedField.smul_Iic hT] at hchange
  rw [integral_const_mul, hchange]
  field_simp



theorem cdf_harperFejerMeasureScaled_sub_eq_intervalIntegral
    {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    cdf (harperFejerMeasureScaled T) b -
        cdf (harperFejerMeasureScaled T) a =
      ∫ y in a..b, T * harperFejerDensity (T * y) := by
  rw [cdf_harperFejerMeasureScaled_eq_integral hT,
    cdf_harperFejerMeasureScaled_eq_integral hT]
  apply intervalIntegral.integral_Iic_sub_Iic
  · exact (integrable_harperFejerDensity.comp_mul_left' hT.ne').const_mul T |>.integrableOn
  · exact (integrable_harperFejerDensity.comp_mul_left' hT.ne').const_mul T |>.integrableOn

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperGaussianVaryingWalk.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos.Problem520

noncomputable section











theorem integral_Iic_gaussianReal_scaled_barrierPotential_le
    {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (∫ z in Iic x, (x - z + 2 * Real.sqrt (v : ℝ))
        ∂gaussianReal 0 v) ≤
      x + 2 * Real.sqrt (v : ℝ) := by
  let s : ℝ := Real.sqrt (v : ℝ)
  have hvreal : 0 < (v : ℝ) := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hvreal
  have hmap :
      (gaussianReal 0 1).map (fun w : ℝ ↦ s * w) =
        gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero]
    congr
    ext
    simp only [NNReal.coe_mk, mul_one]
    exact Real.sq_sqrt hvreal.le
  rw [← hmap]
  rw [MeasureTheory.setIntegral_map measurableSet_Iic (by fun_prop) (by fun_prop)]
  have hpre : (fun w : ℝ ↦ s * w) ⁻¹' Iic x = Iic (x / s) := by
    ext w
    simp only [mem_preimage, mem_Iic]
    exact (le_div_iff₀' hs).symm
  rw [hpre]
  have hbase := integral_Iic_gaussianReal_barrierPotential_le
    (x := x / s) (div_nonneg hx hs.le)
  calc
    (∫ w in Iic (x / s), (x - s * w + 2 * s) ∂gaussianReal 0 1) =
        ∫ w in Iic (x / s), s * (x / s - w + 2) ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      filter_upwards [] with w
      field_simp
    _ = s * (∫ w in Iic (x / s), (x / s - w + 2) ∂gaussianReal 0 1) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ s * (x / s + 2) := mul_le_mul_of_nonneg_left hbase hs.le
    _ = x + 2 * s := by
      field_simp
    _ = x + 2 * Real.sqrt (v : ℝ) := rfl

theorem integral_Iic_gaussianReal_barrierPotential_le_of_sqrt_le
    {v : ℝ≥0} (hv : v ≠ 0) {L x : ℝ} (hx : 0 ≤ x)
    (hvL : Real.sqrt (v : ℝ) ≤ L) :
    (∫ z in Iic x, (x - z + 2 * L) ∂gaussianReal 0 v) ≤ x + 2 * L := by
  let s : ℝ := Real.sqrt (v : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hdiff : 0 ≤ 2 * (L - s) := by
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by simpa only [s] using hvL))
  have hbase := integral_Iic_gaussianReal_scaled_barrierPotential_le hv hx
  have hint : IntegrableOn (fun z : ℝ ↦ x - z + 2 * s) (Iic x)
      (gaussianReal 0 v) := by
    have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
      memLp_one_iff_integrable.mp
        (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by norm_num))
    exact (((integrable_const (x : ℝ)).sub hid).add
      (integrable_const (2 * s))).integrableOn
  have hconst : IntegrableOn (fun _z : ℝ ↦ 2 * (L - s)) (Iic x)
      (gaussianReal 0 v) := integrableOn_const
  calc
    (∫ z in Iic x, (x - z + 2 * L) ∂gaussianReal 0 v) =
        ∫ z in Iic x, ((x - z + 2 * s) + 2 * (L - s))
          ∂gaussianReal 0 v := by
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    _ = (∫ z in Iic x, (x - z + 2 * s) ∂gaussianReal 0 v) +
        ∫ _z in Iic x, 2 * (L - s) ∂gaussianReal 0 v := by
      rw [integral_add hint hconst]
    _ = (∫ z in Iic x, (x - z + 2 * s) ∂gaussianReal 0 v) +
        (gaussianReal 0 v).real (Iic x) * (2 * (L - s)) := by
      rw [setIntegral_const]
      simp only [smul_eq_mul]
    _ ≤ (x + 2 * s) + 1 * (2 * (L - s)) := by
      apply add_le_add
      · simpa only [s] using hbase
      · exact mul_le_mul_of_nonneg_right measureReal_le_one hdiff
    _ = x + 2 * L := by ring

noncomputable def gaussianVarianceKilledExpectation :
    List ℝ≥0 → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | v :: vs, f, x =>
      ∫ z in Iic x, gaussianVarianceKilledExpectation vs f (x - z) ∂gaussianReal 0 v

@[simp] theorem gaussianVarianceKilledExpectation_nil (f : ℝ → ℝ) (x : ℝ) :
    gaussianVarianceKilledExpectation [] f x = f x := rfl

@[simp] theorem gaussianVarianceKilledExpectation_cons (v : ℝ≥0) (vs : List ℝ≥0)
    (f : ℝ → ℝ) (x : ℝ) :
    gaussianVarianceKilledExpectation (v :: vs) f x =
      ∫ z in Iic x, gaussianVarianceKilledExpectation vs f (x-z) ∂gaussianReal 0 v := rfl

theorem gaussianVarianceKilledExpectation_append (us vs : List ℝ≥0) (f : ℝ → ℝ) (x : ℝ) :
    gaussianVarianceKilledExpectation (us ++ vs) f x =
      gaussianVarianceKilledExpectation us (gaussianVarianceKilledExpectation vs f) x := by
  induction us generalizing x with
  | nil => simp
  | cons u us ih =>
      simp only [List.cons_append, gaussianVarianceKilledExpectation_cons]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ ih (x-z)

noncomputable def gaussianVarianceWalkMeasure (vs : List ℝ≥0) :
    Measure (Fin vs.length → ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (vs.get i)

instance (vs : List ℝ≥0) : IsProbabilityMeasure (gaussianVarianceWalkMeasure vs) := by
  unfold gaussianVarianceWalkMeasure
  infer_instance

theorem integrable_gaussianWalkKilledTerminalPayoff_variances
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (vs : List ℝ≥0) (x : ℝ) :
    Integrable (gaussianWalkKilledTerminalPayoff f vs.length x)
      (gaussianVarianceWalkMeasure vs) := by
  exact (integrable_const (μ := gaussianVarianceWalkMeasure vs) C).mono'
    (measurable_gaussianWalkKilledTerminalPayoff hf vs.length x).aestronglyMeasurable
    (Filter.Eventually.of_forall
      (norm_gaussianWalkKilledTerminalPayoff_le hC vs.length x))

theorem integral_gaussianWalkKilledTerminalPayoff_variances_eq
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (vs : List ℝ≥0) (x : ℝ) :
    (∫ omega : Fin vs.length → ℝ,
        gaussianWalkKilledTerminalPayoff f vs.length x omega
        ∂gaussianVarianceWalkMeasure vs) = gaussianVarianceKilledExpectation vs f x := by
  induction vs generalizing x with
  | nil => simp [gaussianWalkKilledTerminalPayoff, gaussianVarianceKilledExpectation,
      gaussianVarianceWalkMeasure]
  | cons v vs ih =>
      change (∫ omega : Fin (vs.length + 1) → ℝ,
        gaussianWalkKilledTerminalPayoff f (vs.length + 1) x omega
        ∂gaussianVarianceWalkMeasure (v :: vs)) = gaussianVarianceKilledExpectation (v :: vs) f x
      let gamma : Measure ℝ := gaussianReal 0 v
      let Ptail : Measure (Fin vs.length → ℝ) := gaussianVarianceWalkMeasure vs
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (vs.length + 1) ↦ ℝ) 0
      have hmp0 :=
        (measurePreserving_piFinSuccAbove
          (fun i : Fin (vs.length + 1) ↦
            gaussianReal 0 ((v :: vs).get i)) 0).symm
      have hmp : MeasurePreserving e.symm
          (gamma.prod Ptail) (gaussianVarianceWalkMeasure (v :: vs)) := by
        simp only [gaussianVarianceWalkMeasure, List.length_cons, List.get_eq_getElem,
          Fin.zero_succAbove, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ] at hmp0
        exact hmp0
      have he_symm (p : ℝ × (Fin vs.length → ℝ)) :
          e.symm p = Fin.cons p.1 p.2 := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Fin.zero_succAbove]
      have hint : Integrable
          (fun p : ℝ × (Fin vs.length → ℝ) ↦
            gaussianWalkKilledTerminalPayoff f (vs.length + 1) x (e.symm p))
          (gamma.prod Ptail) := by
        exact hmp.integrable_comp_of_integrable
          (by simpa only [List.length_cons] using
            integrable_gaussianWalkKilledTerminalPayoff_variances hf hC (v :: vs) x)
      rw [← hmp.integral_comp']
      rw [integral_prod _ hint]
      simp_rw [he_symm]
      simp only [Fin.cons_zero, Fin.cons_succ,
        gaussianWalkKilledTerminalPayoff]
      rw [gaussianVarianceKilledExpectation_cons]
      rw [← integral_indicator measurableSet_Iic]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ≤ x
        · simp only [hz, if_true, mem_Iic, Set.indicator_of_mem]
          simpa only [Ptail] using ih (x-z)
        · have hnot : z ∉ Iic x := hz
          simp only [hz, if_false, integral_zero,
            Set.indicator_of_notMem hnot]

private theorem sum_get_coe (vs : List ℝ≥0) :
    (∑ i : Fin vs.length, ((vs.get i : ℝ≥0) : ℝ)) = (vs.sum : ℝ) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      change (∑ i : Fin (vs.length + 1),
        (((v :: vs).get i : ℝ≥0) : ℝ)) = ((v :: vs).sum : ℝ)
      rw [Fin.sum_univ_succ]
      simpa using congrArg (fun y : ℝ ↦ (v : ℝ) + y) ih

private theorem coe_sum_eq_map (vs : List ℝ≥0) :
    ((vs.sum : ℝ≥0) : ℝ) = (vs.map NNReal.toReal).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih]

theorem map_gaussianVarianceWalk_sum_eq (vs : List ℝ≥0) :
    (gaussianVarianceWalkMeasure vs).map (fun omega ↦ ∑ i, omega i) =
      gaussianReal 0 vs.sum := by
  apply Measure.ext_of_charFun
  ext t
  unfold gaussianVarianceWalkMeasure
  rw [charFun_map_sum_pi_eq_prod]
  rw [Fintype.prod_apply]
  simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_zero]
  push_cast
  have hsum : (∑ i : Fin vs.length, ((vs.get i : ℝ≥0) : ℂ)) =
      ((vs.sum : ℝ≥0) : ℂ) := by
    exact_mod_cast sum_get_coe vs
  have hcoe : (((vs.sum : ℝ≥0) : ℝ) : ℂ) =
      (((vs.map NNReal.toReal).sum : ℝ) : ℂ) := by
    exact_mod_cast coe_sum_eq_map vs
  rw [show (∑ i : Fin vs.length,
      ((t : ℂ) * 0 * Complex.I - ((vs.get i : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2)) =
      -(∑ i : Fin vs.length, ((vs.get i : ℝ≥0) : ℂ)) * (t : ℂ) ^ 2 / 2 by
        simp only [mul_zero, zero_mul, zero_sub, div_eq_mul_inv, mul_assoc]
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
    ]
  rw [hsum]
  rw [hcoe]
  ring

theorem map_gaussianVarianceWalk_terminal_eq (vs : List ℝ≥0) (x : ℝ) :
    (gaussianVarianceWalkMeasure vs).map (gaussianWalkTerminalDistance vs.length x) =
      gaussianReal x vs.sum := by
  let S : (Fin vs.length → ℝ) → ℝ := fun omega ↦ ∑ i, omega i
  have hfun : gaussianWalkTerminalDistance vs.length x =
      (fun z ↦ x-z) ∘ S := by
    funext omega
    rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    show (gaussianVarianceWalkMeasure vs).map S = gaussianReal 0 vs.sum by
      simpa only [S] using map_gaussianVarianceWalk_sum_eq vs,
    gaussianReal_map_const_sub]
  simp only [sub_zero]

private theorem integrable_id_gaussianReal_variance (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
  memLp_one_iff_integrable.mp
    (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by norm_num))

theorem integrable_gaussianWalkKilledPayoff_variances (vs : List ℝ≥0) (x : ℝ) :
    Integrable (gaussianWalkKilledPayoff vs.length x) (gaussianVarianceWalkMeasure vs) := by
  have heval (i : Fin vs.length) :
      Integrable (fun omega : Fin vs.length → ℝ ↦ omega i)
        (gaussianVarianceWalkMeasure vs) := by
    unfold gaussianVarianceWalkMeasure
    exact integrable_eval (integrable_id_gaussianReal_variance (vs.get i))
  have habs (i : Fin vs.length) :
      Integrable (fun omega : Fin vs.length → ℝ ↦ |omega i|)
        (gaussianVarianceWalkMeasure vs) := by
    simpa only [Real.norm_eq_abs] using (heval i).norm
  have hmajorant : Integrable
      (fun omega : Fin vs.length → ℝ ↦
        |x| + ∑ i, |omega i| + 2) (gaussianVarianceWalkMeasure vs) := by
    fun_prop
  exact hmajorant.mono'
    (measurable_gaussianWalkKilledPayoff vs.length x).aestronglyMeasurable
    (Filter.Eventually.of_forall
      (norm_gaussianWalkKilledPayoff_le vs.length x))

noncomputable def gaussianVarianceKilledPotential (vs : List ℝ≥0) (x : ℝ) : ℝ :=
  gaussianVarianceKilledExpectation vs (fun y ↦ y + 2) x

theorem integral_gaussianWalkKilledPayoff_variances_eq (vs : List ℝ≥0) (x : ℝ) :
    (∫ omega : Fin vs.length → ℝ,
      gaussianWalkKilledPayoff vs.length x omega ∂gaussianVarianceWalkMeasure vs) =
      gaussianVarianceKilledPotential vs x := by
  induction vs generalizing x with
  | nil => simp [gaussianWalkKilledPayoff, gaussianVarianceKilledPotential,
      gaussianVarianceKilledExpectation, gaussianVarianceWalkMeasure]
  | cons v vs ih =>
      change (∫ omega : Fin (vs.length + 1) → ℝ,
        gaussianWalkKilledPayoff (vs.length + 1) x omega
        ∂gaussianVarianceWalkMeasure (v :: vs)) = gaussianVarianceKilledPotential (v :: vs) x
      let gamma : Measure ℝ := gaussianReal 0 v
      let Ptail : Measure (Fin vs.length → ℝ) := gaussianVarianceWalkMeasure vs
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (vs.length + 1) ↦ ℝ) 0
      have hmp0 :=
        (measurePreserving_piFinSuccAbove
          (fun i : Fin (vs.length + 1) ↦
            gaussianReal 0 ((v :: vs).get i)) 0).symm
      have hmp : MeasurePreserving e.symm
          (gamma.prod Ptail) (gaussianVarianceWalkMeasure (v :: vs)) := by
        simp only [gaussianVarianceWalkMeasure, List.length_cons, List.get_eq_getElem,
          Fin.zero_succAbove, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ] at hmp0
        exact hmp0
      have he_symm (p : ℝ × (Fin vs.length → ℝ)) :
          e.symm p = Fin.cons p.1 p.2 := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Fin.zero_succAbove]
      have hint : Integrable
          (fun p : ℝ × (Fin vs.length → ℝ) ↦
            gaussianWalkKilledPayoff (vs.length + 1) x (e.symm p))
          (gamma.prod Ptail) := by
        exact hmp.integrable_comp_of_integrable
          (by simpa only [List.length_cons] using
            integrable_gaussianWalkKilledPayoff_variances (v :: vs) x)
      rw [← hmp.integral_comp']
      rw [integral_prod _ hint]
      simp_rw [he_symm]
      simp only [Fin.cons_zero, Fin.cons_succ,
        gaussianWalkKilledPayoff_succ]
      simp only [gaussianVarianceKilledPotential, gaussianVarianceKilledExpectation_cons]
      rw [← integral_indicator measurableSet_Iic]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ≤ x
        · simp only [hz, if_true, mem_Iic, Set.indicator_of_mem]
          simpa only [Ptail, gaussianVarianceKilledPotential] using ih (x-z)
        · have hnot : z ∉ Iic x := hz
          simp only [hz, if_false, integral_zero,
            Set.indicator_of_notMem hnot]

theorem gaussianVarianceKilledPotential_nonneg_le
    (vs : List ℝ≥0) {x : ℝ} (hx : 0 ≤ x)
    (hupper : ∀ v ∈ vs, v ≠ 0 ∧ Real.sqrt (v : ℝ) ≤ 1) :
    0 ≤ gaussianVarianceKilledPotential vs x ∧ gaussianVarianceKilledPotential vs x ≤ x + 2 := by
  induction vs generalizing x with
  | nil =>
      simp [gaussianVarianceKilledPotential, gaussianVarianceKilledExpectation]
      linarith
  | cons v vs ih =>
      have hv : v ≠ 0 := (hupper v (by simp)).1
      have hvone : Real.sqrt (v : ℝ) ≤ 1 := (hupper v (by simp)).2
      have htail : ∀ w ∈ vs, w ≠ 0 ∧ Real.sqrt (w : ℝ) ≤ 1 := by
        intro w hw
        exact hupper w (by simp [hw])
      simp only [gaussianVarianceKilledPotential, gaussianVarianceKilledExpectation_cons]
      have hnonneg : 0 ≤ᵐ[(gaussianReal 0 v).restrict (Iic x)]
          fun z ↦ gaussianVarianceKilledExpectation vs (fun y ↦ y + 2) (x-z) := by
        exact (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦
          (ih (sub_nonneg.mpr hz) htail).1
      have hle : (fun z ↦
          gaussianVarianceKilledExpectation vs (fun y ↦ y + 2) (x-z)) ≤ᵐ[
          (gaussianReal 0 v).restrict (Iic x)] fun z ↦ x-z+2 := by
        exact (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦
          (ih (sub_nonneg.mpr hz) htail).2
      constructor
      · exact integral_nonneg_of_ae hnonneg
      · calc
          (∫ z in Iic x,
              gaussianVarianceKilledExpectation vs (fun y ↦ y + 2) (x-z)
              ∂gaussianReal 0 v) ≤
              ∫ z in Iic x, (x-z+2) ∂gaussianReal 0 v := by
            exact integral_mono_of_nonneg hnonneg
              (((integrable_const x).sub
                (integrable_id_gaussianReal_variance v)).add
                  (integrable_const 2)).integrableOn hle
          _ ≤ x + 2 := by
            simpa only [mul_one] using
              integral_Iic_gaussianReal_barrierPotential_le_of_sqrt_le hv hx hvone

theorem integralOn_gaussianVarianceWalk_survival_affine_eq
    (vs : List ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    (∫ omega in gaussianWalkSurvivalSet vs.length x,
        (gaussianWalkTerminalDistance vs.length x omega + 2)
        ∂gaussianVarianceWalkMeasure vs) = gaussianVarianceKilledPotential vs x := by
  calc
    (∫ omega in gaussianWalkSurvivalSet vs.length x,
        (gaussianWalkTerminalDistance vs.length x omega + 2)
        ∂gaussianVarianceWalkMeasure vs) =
        ∫ omega : Fin vs.length → ℝ,
          gaussianWalkKilledPayoff vs.length x omega
          ∂gaussianVarianceWalkMeasure vs := by
      rw [← integral_indicator
        (measurableSet_gaussianWalkSurvivalSet vs.length hx)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun omega ↦ by
        by_cases h : gaussianWalkSurvives vs.length x omega
        · have hmem : omega ∈ gaussianWalkSurvivalSet vs.length x := h
          rw [Set.indicator_of_mem hmem,
            gaussianWalkKilledPayoff_eq_of_survives vs.length x omega h]
        · have hmem : omega ∉ gaussianWalkSurvivalSet vs.length x := h
          rw [Set.indicator_of_notMem hmem,
            gaussianWalkKilledPayoff_eq_zero_of_not_survives vs.length x omega h]
    _ = gaussianVarianceKilledPotential vs x := integral_gaussianWalkKilledPayoff_variances_eq vs x

theorem integrable_gaussianVarianceWalk_terminalDistance (vs : List ℝ≥0) (x : ℝ) :
    Integrable (gaussianWalkTerminalDistance vs.length x) (gaussianVarianceWalkMeasure vs) := by
  have heval (i : Fin vs.length) :
      Integrable (fun omega : Fin vs.length → ℝ ↦ omega i)
        (gaussianVarianceWalkMeasure vs) := by
    unfold gaussianVarianceWalkMeasure
    exact integrable_eval (integrable_id_gaussianReal_variance (vs.get i))
  have hsum : Integrable (fun omega : Fin vs.length → ℝ ↦
      ∑ i, omega i) (gaussianVarianceWalkMeasure vs) := by
    simpa only [Finset.sum_apply] using
      (integrable_finsetSum Finset.univ (fun i _hi ↦ heval i))
  exact (integrable_const x).sub hsum

theorem integralOn_gaussianVarianceWalkSurvival_eq_killedExpectation
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (vs : List ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    (∫ omega in gaussianWalkSurvivalSet vs.length x,
        f (gaussianWalkTerminalDistance vs.length x omega)
        ∂gaussianVarianceWalkMeasure vs) = gaussianVarianceKilledExpectation vs f x := by
  calc
    (∫ omega in gaussianWalkSurvivalSet vs.length x,
        f (gaussianWalkTerminalDistance vs.length x omega)
        ∂gaussianVarianceWalkMeasure vs) =
        ∫ omega : Fin vs.length → ℝ,
          gaussianWalkKilledTerminalPayoff f vs.length x omega
          ∂gaussianVarianceWalkMeasure vs := by
      rw [← integral_indicator
        (measurableSet_gaussianWalkSurvivalSet vs.length hx)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun omega ↦ by
        by_cases h : gaussianWalkSurvives vs.length x omega
        · have hmem : omega ∈ gaussianWalkSurvivalSet vs.length x := h
          rw [Set.indicator_of_mem hmem,
            gaussianWalkKilledTerminalPayoff_eq_of_survives f vs.length x omega h]
        · have hmem : omega ∉ gaussianWalkSurvivalSet vs.length x := h
          rw [Set.indicator_of_notMem hmem,
            gaussianWalkKilledTerminalPayoff_eq_zero_of_not_survives
              f vs.length x omega h]
    _ = gaussianVarianceKilledExpectation vs f x :=
      integral_gaussianWalkKilledTerminalPayoff_variances_eq hf hC vs x

noncomputable def gaussianVarianceWalkSurvivalProbability (vs : List ℝ≥0) (x : ℝ) : ℝ :=
  gaussianVarianceKilledExpectation vs (fun _ ↦ 1) x

theorem gaussianVarianceWalkSurvivalProbability_nonneg_le_one (vs : List ℝ≥0) (x : ℝ) :
    0 ≤ gaussianVarianceWalkSurvivalProbability vs x ∧
      gaussianVarianceWalkSurvivalProbability vs x ≤ 1 := by
  have hint := integrable_gaussianWalkKilledTerminalPayoff_variances
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
    (C := 1) (fun _ ↦ by norm_num) vs x
  have heq := integral_gaussianWalkKilledTerminalPayoff_variances_eq
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
    (C := 1) (fun _ ↦ by norm_num) vs x
  have hnonneg : ∀ omega : Fin vs.length → ℝ,
      0 ≤ gaussianWalkKilledTerminalPayoff
        (fun _ : ℝ ↦ (1 : ℝ)) vs.length x omega := by
    intro omega
    by_cases h : gaussianWalkSurvives vs.length x omega
    · rw [gaussianWalkKilledTerminalPayoff_eq_of_survives _ vs.length x omega h]
      norm_num
    · rw [gaussianWalkKilledTerminalPayoff_eq_zero_of_not_survives
          _ vs.length x omega h]
  have hle : ∀ omega : Fin vs.length → ℝ,
      gaussianWalkKilledTerminalPayoff
        (fun _ : ℝ ↦ (1 : ℝ)) vs.length x omega ≤ 1 := by
    intro omega
    by_cases h : gaussianWalkSurvives vs.length x omega
    · rw [gaussianWalkKilledTerminalPayoff_eq_of_survives _ vs.length x omega h]
    · rw [gaussianWalkKilledTerminalPayoff_eq_zero_of_not_survives
          _ vs.length x omega h]
      norm_num
  change 0 ≤ gaussianVarianceKilledExpectation vs (fun _ ↦ (1 : ℝ)) x ∧
    gaussianVarianceKilledExpectation vs (fun _ ↦ (1 : ℝ)) x ≤ 1
  rw [← heq]
  constructor
  · exact integral_nonneg hnonneg
  · calc
      (∫ omega : Fin vs.length → ℝ,
          gaussianWalkKilledTerminalPayoff
            (fun _ : ℝ ↦ (1 : ℝ)) vs.length x omega
          ∂gaussianVarianceWalkMeasure vs) ≤
          ∫ _omega : Fin vs.length → ℝ, (1 : ℝ)
            ∂gaussianVarianceWalkMeasure vs := by
        exact integral_mono hint (integrable_const 1) hle
      _ = 1 := by simp

theorem measurable_gaussianVarianceWalkSurvivalProbability (vs : List ℝ≥0) :
    Measurable (gaussianVarianceWalkSurvivalProbability vs) := by
  have hjoint := measurable_gaussianWalkKilledTerminalPayoff_joint
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const vs.length
  have hintMeas : Measurable (fun x : ℝ ↦
      ∫ omega : Fin vs.length → ℝ,
        gaussianWalkKilledTerminalPayoff
          (fun _ : ℝ ↦ (1 : ℝ)) vs.length x omega
        ∂gaussianVarianceWalkMeasure vs) :=
    hjoint.stronglyMeasurable.integral_prod_right.measurable
  convert hintMeas using 1
  funext x
  exact (integral_gaussianWalkKilledTerminalPayoff_variances_eq
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
    (C := 1) (fun _ ↦ by norm_num) vs x).symm

theorem gaussianVarianceWalkSurvivalProbability_eq_measureReal
    (vs : List ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    gaussianVarianceWalkSurvivalProbability vs x =
      (gaussianVarianceWalkMeasure vs).real (gaussianWalkSurvivalSet vs.length x) := by
  have h := integralOn_gaussianVarianceWalkSurvival_eq_killedExpectation
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
    (C := 1) (fun _ ↦ by norm_num) vs hx
  simpa only [gaussianVarianceWalkSurvivalProbability, setIntegral_const,
    smul_eq_mul, one_mul, mul_one] using h.symm

theorem gaussianVarianceWalkSurvivalProbability_append (us vs : List ℝ≥0) (x : ℝ) :
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x =
      gaussianVarianceKilledExpectation us (gaussianVarianceWalkSurvivalProbability vs) x := by
  exact gaussianVarianceKilledExpectation_append us vs (fun _ ↦ (1 : ℝ)) x

theorem gaussianVarianceWalkSurvivalProbability_append_eq_integralOn
    (us vs : List ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x =
      ∫ omega in gaussianWalkSurvivalSet us.length x,
        gaussianVarianceWalkSurvivalProbability vs
          (gaussianWalkTerminalDistance us.length x omega)
        ∂gaussianVarianceWalkMeasure us := by
  rw [gaussianVarianceWalkSurvivalProbability_append]
  symm
  apply integralOn_gaussianVarianceWalkSurvival_eq_killedExpectation
    (measurable_gaussianVarianceWalkSurvivalProbability vs) (C := 1) _ us hx
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg
    (gaussianVarianceWalkSurvivalProbability_nonneg_le_one vs y).1]
  exact (gaussianVarianceWalkSurvivalProbability_nonneg_le_one vs y).2

theorem gaussianVarianceWalkSurvivalProbability_le_fourthRoot
    (vs : List ℝ≥0) {x : ℝ} (hx : 0 ≤ x)
    (hsum : vs.sum ≠ 0)
    (hupper : ∀ v ∈ vs, v ≠ 0 ∧ Real.sqrt (v : ℝ) ≤ 1) :
    gaussianVarianceWalkSurvivalProbability vs x ≤
      2 * Real.sqrt (x + 2) /
        Real.sqrt (Real.sqrt (vs.sum : ℝ)) := by
  let P : Measure (Fin vs.length → ℝ) := gaussianVarianceWalkMeasure vs
  let A : Set (Fin vs.length → ℝ) :=
    gaussianWalkSurvivalSet vs.length x
  let D : (Fin vs.length → ℝ) → ℝ :=
    gaussianWalkTerminalDistance vs.length x
  have hA : MeasurableSet A :=
    measurableSet_gaussianWalkSurvivalSet vs.length hx
  have hDmeas : Measurable D := by
    unfold D gaussianWalkTerminalDistance
    fun_prop
  have hlaw : P.map D = gaussianReal x vs.sum := by
    simpa only [P, D] using map_gaussianVarianceWalk_terminal_eq vs x
  have hD0 : ∀ omega ∈ A, 0 ≤ D omega := by
    intro omega homega
    exact gaussianWalkTerminalDistance_nonneg_of_survives
      vs.length x omega hx homega
  have hint : IntegrableOn (fun omega ↦ D omega + 2) A P := by
    have hfull : Integrable (fun omega ↦ D omega + 2) P := by
      have hterm := integrable_gaussianVarianceWalk_terminalDistance vs x
      have hc := integrable_const (μ := gaussianVarianceWalkMeasure vs) (2 : ℝ)
      exact hterm.add hc
    exact hfull.integrableOn
  have hweighted : (∫ omega in A, (D omega + 2) ∂P) ≤ x + 2 := by
    have heq := integralOn_gaussianVarianceWalk_survival_affine_eq vs hx
    rw [show (∫ omega in A, (D omega + 2) ∂P) =
        gaussianVarianceKilledPotential vs x by simpa only [P, A, D] using heq]
    exact (gaussianVarianceKilledPotential_nonneg_le vs hx hupper).2
  rw [gaussianVarianceWalkSurvivalProbability_eq_measureReal vs hx]
  exact measureReal_gaussianWalk_barrier_le_optimized P hA hDmeas hx hsum
    hlaw hD0 hint hweighted

private theorem lower_mul_length_le_sum
    (lo : ℝ≥0) (vs : List ℝ≥0) (hlower : ∀ v ∈ vs, lo ≤ v) :
    (lo : ℝ) * vs.length ≤ (vs.sum : ℝ) := by
  rw [← sum_get_coe]
  calc
    (lo : ℝ) * vs.length =
        ∑ _i : Fin vs.length, (lo : ℝ) := by
      simp [mul_comm]
    _ ≤ ∑ i : Fin vs.length, ((vs.get i : ℝ≥0) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact_mod_cast hlower (vs.get i) (List.get_mem vs i)

theorem gaussianVarianceWalkSurvivalProbability_le_fourthRoot_of_lower
    (lo : ℝ≥0) (hlo : lo ≠ 0) (vs : List ℝ≥0)
    (hne : vs ≠ []) {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ v ∈ vs, lo ≤ v)
    (hupper : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1) :
    gaussianVarianceWalkSurvivalProbability vs x ≤
      2 * Real.sqrt (x + 2) /
        Real.sqrt (Real.sqrt ((lo : ℝ) * vs.length)) := by
  have heach : ∀ v ∈ vs, v ≠ 0 ∧ Real.sqrt (v : ℝ) ≤ 1 := by
    intro v hv
    refine ⟨?_, hupper v hv⟩
    exact ne_of_gt (lt_of_lt_of_le (show 0 < lo by positivity) (hlower v hv))
  have hsum : vs.sum ≠ 0 := by
    have hlen : 0 < (vs.length : ℝ) := by
      exact_mod_cast (List.length_pos_of_ne_nil hne)
    have hpositive : 0 < (vs.sum : ℝ) :=
      lt_of_lt_of_le (mul_pos (show 0 < (lo : ℝ) by positivity) hlen)
        (lower_mul_length_le_sum lo vs hlower)
    exact_mod_cast hpositive.ne'
  have hsoft := gaussianVarianceWalkSurvivalProbability_le_fourthRoot vs hx hsum heach
  have hvar : (lo : ℝ) * vs.length ≤ (vs.sum : ℝ) :=
    lower_mul_length_le_sum lo vs hlower
  have hden : Real.sqrt (Real.sqrt ((lo : ℝ) * vs.length)) ≤
      Real.sqrt (Real.sqrt (vs.sum : ℝ)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hvar)
  have hnum : 0 ≤ 2 * Real.sqrt (x + 2) := by positivity
  have hlen : 0 < (vs.length : ℝ) := by
    exact_mod_cast (List.length_pos_of_ne_nil hne)
  have hdenpos : 0 < Real.sqrt (Real.sqrt ((lo : ℝ) * vs.length)) := by
    positivity
  exact hsoft.trans (div_le_div_of_nonneg_left hnum
    hdenpos hden)

theorem gaussianVarianceWalkSurvivalProbability_append_le
    (lo : ℝ≥0) (hlo : lo ≠ 0) (us vs : List ℝ≥0)
    (hvsne : vs ≠ []) {x : ℝ} (hx : 0 ≤ x)
    (husupper : ∀ v ∈ us, v ≠ 0 ∧ Real.sqrt (v : ℝ) ≤ 1)
    (hvslower : ∀ v ∈ vs, lo ≤ v)
    (hvsupper : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1) :
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x ≤
      (2 / Real.sqrt (Real.sqrt ((lo : ℝ) * vs.length))) *
        (Real.sqrt (gaussianVarianceWalkSurvivalProbability us x) * Real.sqrt (x + 2)) := by
  let P : Measure (Fin us.length → ℝ) := gaussianVarianceWalkMeasure us
  let A : Set (Fin us.length → ℝ) :=
    gaussianWalkSurvivalSet us.length x
  let D : (Fin us.length → ℝ) → ℝ :=
    gaussianWalkTerminalDistance us.length x
  let c : ℝ := 2 / Real.sqrt (Real.sqrt ((lo : ℝ) * vs.length))
  have hA : MeasurableSet A :=
    measurableSet_gaussianWalkSurvivalSet us.length hx
  have hDmeas : Measurable D := by
    unfold D gaussianWalkTerminalDistance
    fun_prop
  have hlen : 0 < (vs.length : ℝ) := by
    exact_mod_cast List.length_pos_of_ne_nil hvsne
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hD0 : ∀ omega ∈ A, 0 ≤ D omega := by
    intro omega homega
    exact gaussianWalkTerminalDistance_nonneg_of_survives
      us.length x omega hx homega
  have hgint : IntegrableOn (fun omega ↦ D omega + 2) A P := by
    have hterm := integrable_gaussianVarianceWalk_terminalDistance us x
    have hc := integrable_const (μ := gaussianVarianceWalkMeasure us) (2 : ℝ)
    have hfull := hterm.add hc
    exact hfull.integrableOn
  have hsqrtInt : IntegrableOn (fun omega ↦ Real.sqrt (D omega + 2)) A P := by
    have hmeas : AEStronglyMeasurable
        (fun omega ↦ Real.sqrt (D omega + 2)) (P.restrict A) :=
      (Real.continuous_sqrt.measurable.comp
        (hDmeas.add measurable_const)).aestronglyMeasurable
    have hmajorant : Integrable (fun omega ↦ |D omega + 2| + 1)
        (P.restrict A) := hgint.norm.add (integrable_const 1)
    apply hmajorant.mono' hmeas
    exact Filter.Eventually.of_forall fun omega ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      by_cases ht : 0 ≤ D omega + 2
      · rw [abs_of_nonneg ht]
        nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg (D omega + 2)]
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht)]
        positivity
  have hsqrtBound :
      (∫ omega in A, Real.sqrt (D omega + 2) ∂P) ≤
        Real.sqrt (P.real A) *
          Real.sqrt (∫ omega in A, (D omega + 2) ∂P) := by
    have hnonneg : 0 ≤ᵐ[P.restrict A] fun omega ↦ D omega + 2 := by
      exact (ae_restrict_mem hA).mono fun omega homega ↦ by
        change 0 ≤ D omega + 2
        exact add_nonneg (hD0 omega homega) (by norm_num)
    have hcs := integral_sqrt_le_sqrt_measure_mul_integral
      (P.restrict A) (hDmeas.add measurable_const) hnonneg hgint
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter] at hcs
    exact hcs
  have hmass : P.real A = gaussianVarianceWalkSurvivalProbability us x := by
    simpa only [P, A] using
      (gaussianVarianceWalkSurvivalProbability_eq_measureReal us hx).symm
  have hmoment : (∫ omega in A, (D omega + 2) ∂P) ≤ x + 2 := by
    have heq := integralOn_gaussianVarianceWalk_survival_affine_eq us hx
    rw [show (∫ omega in A, (D omega + 2) ∂P) =
        gaussianVarianceKilledPotential us x by simpa only [P, A, D] using heq]
    exact (gaussianVarianceKilledPotential_nonneg_le us hx husupper).2
  have hsqrtBound' :
      (∫ omega in A, Real.sqrt (D omega + 2) ∂P) ≤
        Real.sqrt (gaussianVarianceWalkSurvivalProbability us x) * Real.sqrt (x + 2) := by
    rw [hmass] at hsqrtBound
    exact hsqrtBound.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hmoment) (Real.sqrt_nonneg _))
  calc
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x =
        ∫ omega in A, gaussianVarianceWalkSurvivalProbability vs (D omega) ∂P := by
      simpa only [P, A, D] using
        gaussianVarianceWalkSurvivalProbability_append_eq_integralOn us vs hx
    _ ≤ ∫ omega in A, c * Real.sqrt (D omega + 2) ∂P := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun omega ↦
          (gaussianVarianceWalkSurvivalProbability_nonneg_le_one vs (D omega)).1
      · exact hsqrtInt.const_mul c
      · exact (ae_restrict_mem hA).mono fun omega homega ↦ by
          have hsoft := gaussianVarianceWalkSurvivalProbability_le_fourthRoot_of_lower
            lo hlo vs hvsne (hD0 omega homega) hvslower hvsupper
          dsimp only [c]
          simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsoft
    _ = c * ∫ omega in A, Real.sqrt (D omega + 2) ∂P := by
      rw [integral_const_mul]
    _ ≤ c * (Real.sqrt (gaussianVarianceWalkSurvivalProbability us x) *
          Real.sqrt (x + 2)) := mul_le_mul_of_nonneg_left hsqrtBound' hc0
    _ = (2 / Real.sqrt (Real.sqrt ((lo : ℝ) * vs.length))) *
        (Real.sqrt (gaussianVarianceWalkSurvivalProbability us x) * Real.sqrt (x + 2)) := rfl

theorem gaussianVarianceWalkSurvivalProbability_double_of_le
    (lo : ℝ≥0) (hlo : lo ≠ 0) (m : ℕ) (hm : 0 < m)
    (us vs : List ℝ≥0) (huslen : us.length = m) (hvslen : vs.length = m)
    {x : ℝ} (hx : 0 ≤ x)
    (huslower : ∀ v ∈ us, lo ≤ v)
    (husupper : ∀ v ∈ us, Real.sqrt (v : ℝ) ≤ 1)
    (hvslower : ∀ v ∈ vs, lo ≤ v)
    (hvsupper : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1)
    (hprev : gaussianVarianceWalkSurvivalProbability us x ≤
      (16 / Real.sqrt (lo : ℝ)) * (x + 2) / Real.sqrt (m : ℝ)) :
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x ≤
      (16 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt ((m + m : ℕ) : ℝ) := by
  let a : ℝ := x + 2
  let ell : ℝ := Real.sqrt (lo : ℝ)
  let d : ℝ := Real.sqrt ell
  let u : ℝ := Real.sqrt (m : ℝ)
  let r : ℝ := Real.sqrt u
  let s : ℝ := Real.sqrt a
  let p : ℝ := gaussianVarianceWalkSurvivalProbability us x
  have ha : 0 < a := by dsimp [a]; linarith
  have hloReal : 0 < (lo : ℝ) := by positivity
  have hell : 0 < ell := Real.sqrt_pos.2 hloReal
  have hd : 0 < d := Real.sqrt_pos.2 hell
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hu : 0 < u := Real.sqrt_pos.2 hmreal
  have hr : 0 < r := Real.sqrt_pos.2 hu
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hp0 : 0 ≤ p := gaussianVarianceWalkSurvivalProbability_nonneg_le_one us x |>.1
  have hellSq : ell ^ 2 = (lo : ℝ) := Real.sq_sqrt hloReal.le
  have hdSq : d ^ 2 = ell := Real.sq_sqrt hell.le
  have huSq : u ^ 2 = (m : ℝ) := Real.sq_sqrt hmreal.le
  have hrSq : r ^ 2 = u := Real.sq_sqrt hu.le
  have hsSq : s ^ 2 = a := Real.sq_sqrt ha.le
  have hsqrtP : Real.sqrt p ≤ 4 * s / (d * r) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have heq : (4 * s / (d * r)) ^ 2 =
          (16 / ell) * a / u := by
        field_simp [hd.ne', hr.ne', hell.ne', hu.ne']
        rw [hdSq, hrSq, hsSq]
        ring
      rw [heq]
      simpa only [p, a, ell, u] using hprev
  have husupper' : ∀ v ∈ us, v ≠ 0 ∧ Real.sqrt (v : ℝ) ≤ 1 := by
    intro v hv
    refine ⟨ne_of_gt (lt_of_lt_of_le (show 0 < lo by positivity)
      (huslower v hv)), husupper v hv⟩
  have hvsne : vs ≠ [] := by
    intro hnil
    have : vs.length = 0 := by simp [hnil]
    omega
  have hboot := gaussianVarianceWalkSurvivalProbability_append_le lo hlo us vs hvsne hx
    husupper' hvslower hvsupper
  have hden : Real.sqrt (Real.sqrt ((lo : ℝ) * vs.length)) = d * r := by
    rw [hvslen]
    have hsqrtMul : Real.sqrt ((lo : ℝ) * (m : ℝ)) = ell * u := by
      rw [Real.sqrt_mul hloReal.le]
    rw [hsqrtMul, Real.sqrt_mul hell.le]
  have hcoarse : gaussianVarianceWalkSurvivalProbability (us ++ vs) x ≤
      8 * a / (ell * u) := by
    calc
      gaussianVarianceWalkSurvivalProbability (us ++ vs) x ≤
          (2 / (d * r)) * (Real.sqrt p * s) := by
        rw [← hden]
        simpa only [p, a, s] using hboot
      _ ≤ (2 / (d * r)) * ((4 * s / (d * r)) * s) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrtP hs.le) (by positivity)
      _ = 8 * a / (ell * u) := by
        field_simp [hd.ne', hr.ne', hell.ne', hu.ne']
        rw [hdSq, hrSq, hsSq]
        ring
  have hv : 0 < Real.sqrt ((m + m : ℕ) : ℝ) := by
    apply Real.sqrt_pos.2
    positivity
  have hvle : Real.sqrt ((m + m : ℕ) : ℝ) ≤ 2 * u := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · push_cast
      nlinarith
  calc
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x ≤ 8 * a / (ell * u) := hcoarse
    _ ≤ (16 / ell) * a / Real.sqrt ((m + m : ℕ) : ℝ) := by
      apply (div_le_div_iff₀ (mul_pos hell hu) hv).2
      have h8 : 8 * Real.sqrt ((m + m : ℕ) : ℝ) ≤ 16 * u := by
        nlinarith
      field_simp [hell.ne']
      nlinarith
    _ = (16 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt ((m + m : ℕ) : ℝ) := rfl

theorem gaussianVarianceWalkSurvivalProbability_pow_two_le
    (lo : ℝ≥0) (hlo : lo ≠ 0) (k : ℕ) (vs : List ℝ≥0)
    (hlen : vs.length = 2 ^ k) {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ v ∈ vs, lo ≤ v)
    (hupper : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1) :
    gaussianVarianceWalkSurvivalProbability vs x ≤
      (16 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
  induction k generalizing vs with
  | zero =>
      have hp := (gaussianVarianceWalkSurvivalProbability_nonneg_le_one vs x).2
      have hne : vs ≠ [] := by
        intro hnil
        simp [hnil] at hlen
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil vs hne
      have hv0 : 0 ≤ (v : ℝ) := by positivity
      have hvle : (v : ℝ) ≤ 1 := by
        have hs := hupper v hv
        simpa using ((Real.sqrt_le_iff).1 hs).2
      have hlov : (lo : ℝ) ≤ (v : ℝ) := by
        exact_mod_cast hlower v hv
      have hlole : (lo : ℝ) ≤ 1 := hlov.trans hvle
      have hell : 0 < Real.sqrt (lo : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hellle : Real.sqrt (lo : ℝ) ≤ 1 := by
        exact (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa using hlole⟩
      norm_num only [pow_zero, Nat.cast_one, Real.sqrt_one, div_one]
      have ha : 2 ≤ x + 2 := by linarith
      have hlarge : 1 ≤ (16 / Real.sqrt (lo : ℝ)) * (x + 2) := by
        rw [show (16 / Real.sqrt (lo : ℝ)) * (x + 2) =
            (16 * (x + 2)) / Real.sqrt (lo : ℝ) by ring]
        exact (le_div_iff₀ hell).2 (by nlinarith)
      exact hp.trans hlarge
  | succ k ih =>
      let m : ℕ := 2 ^ k
      let us : List ℝ≥0 := vs.take m
      let ws : List ℝ≥0 := vs.drop m
      have hm : 0 < m := by dsimp [m]; positivity
      have hlen' : vs.length = m + m := by
        simpa only [pow_succ, mul_comm, two_mul, m] using hlen
      have hmle : m ≤ vs.length := by omega
      have huslen : us.length = m := by simp only [us, List.length_take, min_eq_left hmle]
      have hwslen : ws.length = m := by simp only [ws, List.length_drop]; omega
      have huslower : ∀ v ∈ us, lo ≤ v := by
        intro v hv
        exact hlower v (List.mem_of_mem_take hv)
      have husupper : ∀ v ∈ us, Real.sqrt (v : ℝ) ≤ 1 := by
        intro v hv
        exact hupper v (List.mem_of_mem_take hv)
      have hwslower : ∀ v ∈ ws, lo ≤ v := by
        intro v hv
        exact hlower v (List.mem_of_mem_drop hv)
      have hwsupper : ∀ v ∈ ws, Real.sqrt (v : ℝ) ≤ 1 := by
        intro v hv
        exact hupper v (List.mem_of_mem_drop hv)
      have hprev := ih us huslen huslower husupper
      have hdouble := gaussianVarianceWalkSurvivalProbability_double_of_le
        lo hlo m hm us ws huslen hwslen hx huslower husupper
        hwslower hwsupper hprev
      rw [List.take_append_drop] at hdouble
      simpa only [m, pow_succ, mul_comm, two_mul] using hdouble

theorem gaussianVarianceWalkSurvivalProbability_append_le_left
    (us vs : List ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x ≤
      gaussianVarianceWalkSurvivalProbability us x := by
  let P : Measure (Fin us.length → ℝ) := gaussianVarianceWalkMeasure us
  let A : Set (Fin us.length → ℝ) := gaussianWalkSurvivalSet us.length x
  have hmarkov := gaussianVarianceWalkSurvivalProbability_append_eq_integralOn us vs hx
  calc
    gaussianVarianceWalkSurvivalProbability (us ++ vs) x =
        ∫ omega in A,
          gaussianVarianceWalkSurvivalProbability vs
            (gaussianWalkTerminalDistance us.length x omega) ∂P := by
      simpa only [P, A] using hmarkov
    _ ≤ ∫ _omega in A, (1 : ℝ) ∂P := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun omega ↦
          (gaussianVarianceWalkSurvivalProbability_nonneg_le_one vs
            (gaussianWalkTerminalDistance us.length x omega)).1
      · exact integrableOn_const
      · exact Filter.Eventually.of_forall fun omega ↦
          (gaussianVarianceWalkSurvivalProbability_nonneg_le_one vs
            (gaussianWalkTerminalDistance us.length x omega)).2
    _ = P.real A := by
      rw [setIntegral_const]
      simp only [smul_eq_mul, mul_one]
    _ = gaussianVarianceWalkSurvivalProbability us x := by
      simpa only [P, A] using
        (gaussianVarianceWalkSurvivalProbability_eq_measureReal us hx).symm

theorem gaussianVarianceWalkSurvivalProbability_le
    (lo : ℝ≥0) (hlo : lo ≠ 0) (vs : List ℝ≥0)
    (hne : vs ≠ []) {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ v ∈ vs, lo ≤ v)
    (hupper : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1) :
    gaussianVarianceWalkSurvivalProbability vs x ≤
      (32 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt (vs.length : ℝ) := by
  let n : ℕ := vs.length
  let k : ℕ := Nat.log 2 n
  let p : ℕ := 2 ^ k
  let us : List ℝ≥0 := vs.take p
  have hn : 0 < n := by
    dsimp only [n]
    exact List.length_pos_of_ne_nil hne
  have hp : 0 < p := by dsimp only [p]; positivity
  have hp_le : p ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hn_lt : n < p + p := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n
    simpa only [k, p, pow_succ, mul_comm, two_mul] using h
  have huslen : us.length = p := by
    simp only [us, List.length_take, min_eq_left (by simpa only [n] using hp_le)]
  have huslower : ∀ v ∈ us, lo ≤ v := by
    intro v hv
    exact hlower v (List.mem_of_mem_take hv)
  have husupper : ∀ v ∈ us, Real.sqrt (v : ℝ) ≤ 1 := by
    intro v hv
    exact hupper v (List.mem_of_mem_take hv)
  have hprefix := gaussianVarianceWalkSurvivalProbability_pow_two_le
    lo hlo k us (by simpa only [p] using huslen) hx huslower husupper
  have hanti : gaussianVarianceWalkSurvivalProbability vs x ≤
      gaussianVarianceWalkSurvivalProbability us x := by
    have h := gaussianVarianceWalkSurvivalProbability_append_le_left us (vs.drop p) hx
    rw [List.take_append_drop] at h
    exact h
  have hpReal : 0 < (p : ℝ) := by exact_mod_cast hp
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := Real.sqrt (p : ℝ)
  let v : ℝ := Real.sqrt (n : ℝ)
  let ell : ℝ := Real.sqrt (lo : ℝ)
  have hu : 0 < u := Real.sqrt_pos.2 hpReal
  have hv : 0 < v := Real.sqrt_pos.2 hnReal
  have hell : 0 < ell := Real.sqrt_pos.2 (by positivity)
  have huSq : u ^ 2 = (p : ℝ) := Real.sq_sqrt hpReal.le
  have hvle : v ≤ 2 * u := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hnCast : (n : ℝ) < (p : ℝ) + p := by exact_mod_cast hn_lt
      dsimp only [u]
      nlinarith
  have ha : 0 ≤ x + 2 := by linarith
  calc
    gaussianVarianceWalkSurvivalProbability vs x ≤
        gaussianVarianceWalkSurvivalProbability us x := hanti
    _ ≤ (16 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt ((2 ^ k : ℕ) : ℝ) := hprefix
    _ = (16 / ell) * (x + 2) / u := by rfl
    _ ≤ (32 / ell) * (x + 2) / v := by
      apply (div_le_div_iff₀ hu hv).2
      have h16 : 16 * v ≤ 32 * u := by nlinarith
      field_simp [hell.ne']
      exact h16
    _ = (32 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt (vs.length : ℝ) := rfl

theorem gaussianVarianceWalk_third_threeEighths_probability_le
    (vs : List ℝ≥0) (hne : vs ≠ []) {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ v ∈ vs, (1 / 3 : ℝ≥0) ≤ v)
    (hupper : ∀ v ∈ vs, v ≤ (3 / 8 : ℝ≥0)) :
    (gaussianVarianceWalkMeasure vs).real (gaussianWalkSurvivalSet vs.length x) ≤
      64 * (x + 2) / Real.sqrt (vs.length : ℝ) := by
  have hsqrtUpper : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1 := by
    intro v hv
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · have hv' : (v : ℝ) ≤ (3 / 8 : ℝ) := by
        exact_mod_cast hupper v hv
      have : (v : ℝ) ≤ 1 := hv'.trans (by norm_num)
      simpa using this
  have hmain := gaussianVarianceWalkSurvivalProbability_le (1 / 3 : ℝ≥0)
    (by norm_num) vs hne hx hlower hsqrtUpper
  rw [gaussianVarianceWalkSurvivalProbability_eq_measureReal vs hx] at hmain
  have hsqrtlo : (1 / 2 : ℝ) ≤ Real.sqrt ((1 / 3 : ℝ≥0) : ℝ) := by
    rw [show (((1 / 3 : ℝ≥0) : ℝ)) = (1 / 3 : ℝ) by
      norm_num [NNReal.coe_div]]
    have hs0 := Real.sqrt_nonneg (1 / 3 : ℝ)
    have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)
    nlinarith
  have hsqrtpos : 0 < Real.sqrt ((1 / 3 : ℝ≥0) : ℝ) := by
    apply Real.sqrt_pos.2
    norm_num [NNReal.coe_div]
  have hconst : 32 / Real.sqrt ((1 / 3 : ℝ≥0) : ℝ) ≤ 64 := by
    apply (div_le_iff₀ hsqrtpos).2
    nlinarith
  have ha : 0 ≤ x + 2 := by linarith
  have hden : 0 < Real.sqrt (vs.length : ℝ) := by
    apply Real.sqrt_pos.2
    exact_mod_cast List.length_pos_of_ne_nil hne
  exact hmain.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst ha) hden.le)





theorem gaussianWalkSurvives_reindex_finCongr {m n : ℕ} (h : m = n) (x : ℝ)
    (omega : Fin m → ℝ) :
    gaussianWalkSurvives n x
      (fun j ↦ omega ((finCongr h).symm j)) ↔
      gaussianWalkSurvives m x omega := by
  subst n
  simp

theorem gaussianWalkTimeBarrierSurvives_reindex_finCongr {m n : ℕ} (h : m = n) (s : ℝ)
    (b : Fin m → ℝ) (omega : Fin m → ℝ) :
    gaussianWalkTimeBarrierSurvives n s
      (fun j ↦ b ((finCongr h).symm j))
      (fun j ↦ omega ((finCongr h).symm j)) ↔
      gaussianWalkTimeBarrierSurvives m s b omega := by
  subst n
  simp

theorem measurableSet_gaussianWalkTimeBarrierSurvives_joint (n : ℕ) (b : Fin n → ℝ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) |
      gaussianWalkTimeBarrierSurvives n p.1 b p.2} := by
  induction n with
  | zero => simp [gaussianWalkTimeBarrierSurvives]
  | succ n ih =>
      simp only [gaussianWalkTimeBarrierSurvives]
      have hhead : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have htail : Measurable
          (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ fun i : Fin n ↦ p.2 i.succ) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i.succ).comp measurable_snd
      change MeasurableSet ({p : ℝ × (Fin (n + 1) → ℝ) | p.1 + p.2 0 ≤ b 0} ∩
        {p | gaussianWalkTimeBarrierSurvives n (p.1 + p.2 0) (fun i => b i.succ)
          (fun i => p.2 i.succ)})
      apply MeasurableSet.inter
      · exact measurableSet_le (measurable_fst.add hhead) measurable_const
      · exact (ih (fun i ↦ b i.succ)).preimage
          ((measurable_fst.add hhead).prodMk htail)

theorem measurableSet_gaussianWalkTimeBarrierSet (n : ℕ) (s : ℝ) (b : Fin n → ℝ) :
    MeasurableSet (gaussianWalkTimeBarrierSet n s b) := by
  exact (measurableSet_gaussianWalkTimeBarrierSurvives_joint n b).preimage
    (measurable_const.prodMk measurable_id)

theorem gaussianVarianceWalk_third_threeEighths_probability_le_fin
    (n : ℕ) (hn : 0 < n) (variance : Fin n → ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ i, (1 / 3 : ℝ≥0) ≤ variance i)
    (hupper : ∀ i, variance i ≤ (3 / 8 : ℝ≥0)) :
    (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
        (gaussianWalkSurvivalSet n x) ≤
      64 * (x + 2) / Real.sqrt (n : ℝ) := by
  let vs : List ℝ≥0 := List.ofFn variance
  have hne : vs ≠ [] := by
    intro hnil
    have : vs.length = 0 := by simp [hnil]
    simp only [vs, List.length_ofFn] at this
    omega
  have hlower' : ∀ v ∈ vs, (1 / 3 : ℝ≥0) ≤ v := by
    exact (List.forall_mem_ofFn_iff).2 hlower
  have hupper' : ∀ v ∈ vs, v ≤ (3 / 8 : ℝ≥0) := by
    exact (List.forall_mem_ofFn_iff).2 hupper
  have h := gaussianVarianceWalk_third_threeEighths_probability_le
    vs hne hx hlower' hupper'
  have hvlen : vs.length = n := by simp [vs]
  let e : Fin vs.length ≃ Fin n := finCongr hvlen
  let E : (Fin vs.length → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hcoord (i : Fin vs.length) : vs.get i = variance (e i) := by
    dsimp only [vs, e]
    rw [List.get_ofFn]
    congr 1
  have hsource : gaussianVarianceWalkMeasure vs =
      Measure.pi (fun i : Fin vs.length ↦ gaussianReal 0 (variance (e i))) := by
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
    simp only [mem_preimage, gaussianWalkSurvivalSet, mem_setOf_eq]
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



end
end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperDyadicBands.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520












noncomputable def harperDyadicRadius (d : Nat) : Real :=
  1 / (2 : Real) ^ (d + 1)


noncomputable def harperSignedDyadicBand
    (positive : Bool) (d : Nat) : Set Real :=
  if positive then Ioc (harperDyadicRadius (d + 1)) (harperDyadicRadius d)
  else Ico (-harperDyadicRadius d) (-harperDyadicRadius (d + 1))

theorem measurableSet_harperSignedDyadicBand
    (positive : Bool) (d : Nat) :
    MeasurableSet (harperSignedDyadicBand positive d) := by
  cases positive <;> simp [harperSignedDyadicBand]

theorem harperDyadicRadius_pos (d : Nat) :
    0 < harperDyadicRadius d := by
  unfold harperDyadicRadius
  positivity

theorem harperDyadicRadius_succ (d : Nat) :
    harperDyadicRadius (d + 1) = harperDyadicRadius d / 2 := by
  unfold harperDyadicRadius
  rw [pow_succ]
  ring

theorem harperDyadicRadius_succ_le (d : Nat) :
    harperDyadicRadius (d + 1) ≤ harperDyadicRadius d := by
  rw [harperDyadicRadius_succ]
  have h := harperDyadicRadius_pos d
  linarith


theorem volume_real_harperSignedDyadicBand
    (positive : Bool) (d : Nat) :
    volume.real (harperSignedDyadicBand positive d) =
      harperDyadicRadius (d + 1) := by
  cases positive with
  | false =>
      simp only [harperSignedDyadicBand, Bool.false_eq_true, if_false,
        Measure.real, Real.volume_Ico]
      rw [ENNReal.toReal_ofReal]
      rw [harperDyadicRadius_succ]
      ring
      have h := harperDyadicRadius_succ_le d
      linarith
  | true =>
      simp only [harperSignedDyadicBand, if_true, Measure.real,
        Real.volume_Ioc]
      rw [ENNReal.toReal_ofReal]
      rw [harperDyadicRadius_succ]
      ring
      exact sub_nonneg.mpr (harperDyadicRadius_succ_le d)

theorem harperSignedDyadicBand_finite
    (positive : Bool) (d : Nat) :
    volume (harperSignedDyadicBand positive d) ≠ ∞ := by
  cases positive <;>
    simp [harperSignedDyadicBand, Real.volume_Ioc, Real.volume_Ico]


noncomputable def harperDyadicCore (m : Nat) : Set Real :=
  Icc (-harperDyadicRadius m) (harperDyadicRadius m)

theorem measurableSet_harperDyadicCore (m : Nat) :
    MeasurableSet (harperDyadicCore m) := by
  exact measurableSet_Icc

theorem harperDyadicCore_finite (m : Nat) :
    volume (harperDyadicCore m) ≠ ∞ := by
  simp [harperDyadicCore, Real.volume_Icc]

theorem volume_real_harperDyadicCore (m : Nat) :
    volume.real (harperDyadicCore m) = 2 * harperDyadicRadius m := by
  simp only [harperDyadicCore, Measure.real, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal]
  · ring
  · have h := harperDyadicRadius_pos m
    linarith


theorem volume_real_harperDyadicCore_eq_inv_two_pow (m : Nat) :
    volume.real (harperDyadicCore m) = 1 / (2 : Real) ^ m := by
  rw [volume_real_harperDyadicCore]
  unfold harperDyadicRadius
  rw [pow_succ]
  ring




theorem volume_real_harperDyadicCore_clog_le_inv
    {n : Nat} (hn : 1 ≤ n) :
    volume.real (harperDyadicCore (Nat.clog 2 n)) ≤ 1 / (n : Real) := by
  rw [volume_real_harperDyadicCore_eq_inv_two_pow]
  have hnPowNat : n ≤ 2 ^ Nat.clog 2 n :=
    Nat.le_pow_clog (by norm_num) n
  have hnPowReal : (n : Real) ≤ (2 : Real) ^ Nat.clog 2 n := by
    exact_mod_cast hnPowNat
  exact one_div_le_one_div_of_le (by exact_mod_cast hn) hnPowReal




theorem harperDyadicCore_split (d : Nat) :
    harperDyadicCore d =
      harperSignedDyadicBand false d ∪
        harperDyadicCore (d + 1) ∪
          harperSignedDyadicBand true d := by
  ext t
  simp only [harperDyadicCore, harperSignedDyadicBand,
    Bool.false_eq_true, if_false, if_true,
    Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, Set.mem_union]
  rw [harperDyadicRadius_succ]
  have hr := harperDyadicRadius_pos d
  constructor
  · intro ht
    by_cases hleft : t < -(harperDyadicRadius d / 2)
    · exact Or.inl (Or.inl ⟨ht.1, hleft⟩)
    · by_cases hright : t ≤ harperDyadicRadius d / 2
      · exact Or.inl (Or.inr ⟨by linarith, hright⟩)
      · exact Or.inr ⟨by linarith, ht.2⟩
  · rintro ((ht | ht) | ht)
    · exact ⟨ht.1, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, ht.2⟩


noncomputable def harperDyadicBandUnion (m : Nat) : Set Real :=
  ⋃ d ∈ Finset.range m,
    (harperSignedDyadicBand false d ∪
      harperSignedDyadicBand true d)


@[simp] theorem mem_harperDyadicBandUnion
    {m : Nat} {t : Real} :
    t ∈ harperDyadicBandUnion m ↔
      ∃ d : Nat, d < m ∧
        (t ∈ harperSignedDyadicBand false d ∨
          t ∈ harperSignedDyadicBand true d) := by
  simp [harperDyadicBandUnion]





theorem sum_range_inv_two_pow_le_two (m : Nat) :
    (∑ d ∈ Finset.range m, (1 / 2 : Real) ^ d) ≤ 2 := by
  exact sum_le_hasSum (Finset.range m)
    (fun d _hd => by positivity) hasSum_geometric_two



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianRealization.lean.
section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Erdos.Problem1144

local instance {ι : Type*} : MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → ι → ℝ))

local instance {ι : Type*} [Fintype ι] [DecidableEq ι] : BorelSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (BorelSpace (ι → ι → ℝ))

private theorem candidate_cfcHom_isometry
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsSelfAdjoint A) : Isometry (cfcHom hA (R := ℝ)) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  rw [Matrix.IsHermitian.cfcHom_eq_cfcAux hA.isHermitian, Matrix.IsHermitian.cfcAux_apply,
    Unitary.conjStarAlgAut_apply, mul_assoc, CStarRing.norm_coe_unitary_mul,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, Matrix.l2_opNorm_diagonal]
  change ‖(fun i => f ⟨hA.isHermitian.eigenvalues i,
    hA.isHermitian.eigenvalues_mem_spectrum_real i⟩)‖ = ‖f‖
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i => f.norm_coe_le_norm _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    have hxmem : x.val ∈ Set.range hA.isHermitian.eigenvalues := by
      rw [← hA.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact x.property
    obtain ⟨i, hi⟩ := hxmem
    have hx : (⟨hA.isHermitian.eigenvalues i,
        hA.isHermitian.eigenvalues_mem_spectrum_real i⟩ : spectrum ℝ A) = x :=
      Subtype.ext hi
    rw [← hx]
    exact norm_le_pi_norm (fun j => f ⟨hA.isHermitian.eigenvalues j,
      hA.isHermitian.eigenvalues_mem_spectrum_real j⟩) i

local instance {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsometricContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint where
  isometric := candidate_cfcHom_isometry



theorem candidate_measurable_covariance_sqrt
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {A : Ω → Matrix ι ι ℝ} (hA : Measurable A) (hpos : ∀ ω, (A ω).PosSemidef) :
    Measurable (fun ω => CFC.sqrt (A ω)) := by
  have hsub : Measurable (fun ω => (⟨A ω, (hpos ω).nonneg⟩ :
      {B : Matrix ι ι ℝ | 0 ≤ B})) := hA.subtype_mk
  have hc : Continuous (fun B : {B : Matrix ι ι ℝ | 0 ≤ B} => CFC.sqrt B.val) :=
    continuousOn_iff_continuous_restrict.mp CFC.continuousOn_sqrt
  exact hc.measurable.comp hsub




noncomputable def candidateConditionalGaussian
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Ω → Matrix ι ι ℝ) (z : Ω × EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  candidateGaussianLinear (CFC.sqrt (A z.1)) z.2

theorem candidate_measurable_conditionalGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {A : Ω → Matrix ι ι ℝ} (hA : Measurable A) (hpos : ∀ ω, (A ω).PosSemidef) :
    Measurable (candidateConditionalGaussian A) := by
  have hs : Measurable (fun z : Ω × EuclideanSpace ℝ ι => CFC.sqrt (A z.1)) :=
    (candidate_measurable_covariance_sqrt hA hpos).comp measurable_fst
  unfold candidateConditionalGaussian candidateGaussianLinear
  apply (show Continuous (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) by fun_prop).measurable.comp
  apply measurable_pi_lambda
  intro i
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hs)).mul
      ((measurable_pi_apply j).comp (by fun_prop))



theorem candidate_conditionalGaussian_map
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Ω → Matrix ι ι ℝ) (hpos : ∀ ω, (A ω).PosSemidef) (ω : Ω) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map
      (fun ξ => candidateConditionalGaussian A (ω, ξ)) = multivariateGaussian 0 (A ω) := by
  have h := (candidate_measurePreserving_gaussian_linear (CFC.sqrt (A ω))).map_eq
  have hs : (CFC.sqrt (A ω))ᴴ = CFC.sqrt (A ω) := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [hs, CFC.sqrt_mul_sqrt_self _ (hpos ω).nonneg] at h
  exact h



theorem candidate_measurable_random_gram
    {Ω V ι : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype ι] [DecidableEq ι] (ν : Measure V) [SFinite ν]
    (f : ι → Ω → V → ℝ) (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    Measurable (fun ω => candidateWeightedGram ν (fun i v => f i ω v) (fun _ => 1)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  have hF : StronglyMeasurable (Function.uncurry (fun ω v => f i ω v * f j ω v)) :=
    ((hf i).mul (hf j)).stronglyMeasurable
  have h := (hF.integral_prod_right (ν := ν)).measurable
  simpa only [candidateWeightedGram, one_mul, Function.uncurry_apply_pair] using h



theorem candidate_integrable_conditionalGaussian_selected_probability
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    {A : Ω → Matrix ι ι ℝ} (hA : Measurable A) (hpos : ∀ ω, (A ω).PosSemidef)
    (J : Ω → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω}) (K : ℝ) :
    Integrable (fun ω => (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real
      {ξ | ∃ i ∈ J ω, K < |candidateConditionalGaussian A (ω, ξ) i|}) Q := by
  have hE : MeasurableSet {z : Ω × EuclideanSpace ℝ ι |
      ∃ i ∈ J z.1, K < |candidateConditionalGaussian A z i|} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    exact ((hJ i).preimage measurable_fst).inter
      (measurableSet_lt measurable_const
        ((by fun_prop : Measurable (fun x : EuclideanSpace ℝ ι => x i)).comp
          (candidate_measurable_conditionalGaussian hA hpos)).abs)
  exact Measure.integrable_measure_prodMk_left hE (by finiteness)



theorem candidate_conditionalGaussian_selected_probability
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Ω → Matrix ι ι ℝ) (hpos : ∀ ω, (A ω).PosSemidef)
    (J : Ω → Finset ι) (K : ℝ) (ω : Ω) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real
      {ξ | ∃ i ∈ J ω, K < |candidateConditionalGaussian A (ω, ξ) i|} =
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) (A ω)).real
      {x | ∃ i ∈ J ω, K < |x i|} := by
  have hE : MeasurableSet {x : EuclideanSpace ℝ ι | ∃ i ∈ J ω, K < |x i|} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i ∈ J ω
    · simpa only [hi, true_and] using
        (measurableSet_lt (f := fun _ : EuclideanSpace ℝ ι => K)
          (g := fun x => |x i|) measurable_const (by fun_prop))
    · simp [hi]
  rw [← candidate_conditionalGaussian_map A hpos ω]
  change _ = (((multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map
    (fun ξ => candidateConditionalGaussian A (ω, ξ))) _).toReal
  have hm : Measurable (fun ξ : EuclideanSpace ℝ ι =>
      candidateConditionalGaussian A (ω, ξ)) :=
    (candidateGaussianLinear (CFC.sqrt (A ω))).measurable
  rw [Measure.map_apply hm hE]
  rfl



theorem candidate_integrable_gaussian_selected_probability
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    {A : Ω → Matrix ι ι ℝ} (hA : Measurable A) (hpos : ∀ ω, (A ω).PosSemidef)
    (J : Ω → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω}) (K : ℝ) :
    Integrable (fun ω => (multivariateGaussian (0 : EuclideanSpace ℝ ι) (A ω)).real
      {x | ∃ i ∈ J ω, K < |x i|}) Q := by
  have hi := candidate_integrable_conditionalGaussian_selected_probability Q hA hpos J hJ K
  simp_rw [candidate_conditionalGaussian_selected_probability A hpos J K] at hi
  exact hi




theorem candidate_integral_gaussian_gram_selected_crossing_le
    {Ω V ι : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype ι] [DecidableEq ι] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ν : Measure V) [SFinite ν] (f g : ι → Ω → V → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hf2 : ∀ ω i, MemLp (f i ω) 2 ν) (hg2 : ∀ ω i, MemLp (g i ω) 2 ν)
    (J : Ω → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (hE : Integrable (fun ω => ∑ i, ∫ v, (f i ω v - g i ω v) ^ 2 ∂ν) Q)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν (fun i v => g i ω v) (fun _ => 1))).real
        {x | ∃ i ∈ J ω, K + ε < |x i|} ∂Q) ≤
    (∫ ω, (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν (fun i v => f i ω v) (fun _ => 1))).real
        {x | ∃ i ∈ J ω, K < |x i|} ∂Q) +
      (∫ ω, ∑ i, ∫ v, (f i ω v - g i ω v) ^ 2 ∂ν ∂Q) / ε ^ 2 := by
  have hFpos (ω : Ω) : (candidateWeightedGram ν (fun i v => f i ω v)
      (fun _ => 1)).PosSemidef :=
    candidateWeightedGram_posSemidef ν _ _
      (fun i j => by simp only [one_mul]; exact (hf2 ω i).integrable_mul (hf2 ω j))
      (ae_of_all _ fun _ => Or.inl zero_le_one)
  have hGpos (ω : Ω) : (candidateWeightedGram ν (fun i v => g i ω v)
      (fun _ => 1)).PosSemidef :=
    candidateWeightedGram_posSemidef ν _ _
      (fun i j => by simp only [one_mul]; exact (hg2 ω i).integrable_mul (hg2 ω j))
      (ae_of_all _ fun _ => Or.inl zero_le_one)
  have hiF := candidate_integrable_gaussian_selected_probability Q
    (candidate_measurable_random_gram ν f hf) hFpos J hJ K
  have hiG := candidate_integrable_gaussian_selected_probability Q
    (candidate_measurable_random_gram ν g hg) hGpos J hJ (K + ε)
  have h := integral_mono hiG (hiF.add (hE.div_const (ε ^ 2)))
    (fun ω => candidate_gaussian_gram_selected_crossing_le ν
      (fun i v => f i ω v) (fun i v => g i ω v) (hf2 ω) (hg2 ω) (J ω) K hε)
  simp only [Pi.add_apply] at h
  rw [integral_add hiF (hE.div_const (ε ^ 2)), integral_div] at h
  exact h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepian.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Topology MatrixOrder

namespace Erdos.Problem1144

noncomputable section



theorem candidate_gaussianSlepian_cutoff_comparison {n m : ℕ}
    (a b : Fin (n + 1) → Fin m → ℝ) (K : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdiag : ∀ i, (∑ p, a p i * a p i) = ∑ p, b p i * b p i)
    (hcov : ∀ i j, i ≠ j → (∑ p, a p i * a p j) ≤ ∑ p, b p i * b p j) :
    (∫ z, ∏ i, candidateSlepianCutoff K ε (candidateGaussianColumns a z i)
      ∂candidatePiGaussian (n + 1)) ≤
    ∫ z, ∏ i, candidateSlepianCutoff K ε (candidateGaussianColumns b z i)
      ∂candidatePiGaussian (n + 1) := by
  have hφ : ContDiff ℝ 2 (candidateSlepianCutoff K ε) := candidate_slepianCutoff_contDiff K ε
  obtain ⟨B, hB, hbounds⟩ := candidate_slepianCutoff_derivative_bounds K hε
  obtain ⟨_, hmixed, C, _, hC⟩ := candidate_gaussian_product_test hφ
    (candidate_slepianCutoff_nonneg K ε) (candidate_slepianCutoff_le_one K ε)
    (candidate_slepianCutoff_deriv_nonpos K hε) hB hbounds (Finset.univ : Finset (Fin m))
  have hc : ContDiff ℝ 2 (fun x : Fin m → ℝ => ∏ i, candidateSlepianCutoff K ε (x i)) := by
    fun_prop
  exact candidate_gaussianSlepian_covariance_smooth hc (fun x => (hC x).1)
    (fun x => (hC x).2.1) (fun x => (hC x).2.2) a b hdiag hcov hmixed



theorem candidate_gaussianSlepian_linear_box {n m : ℕ}
    (a b : Fin (n + 1) → Fin m → ℝ) (K : ℝ)
    (hdiag : ∀ i, (∑ p, a p i * a p i) = ∑ p, b p i * b p i)
    (hcov : ∀ i j, i ≠ j → (∑ p, a p i * a p j) ≤ ∑ p, b p i * b p j) :
    (candidatePiGaussian (n + 1)).real {z | ∀ i, candidateGaussianColumns a z i ≤ K} ≤
      (candidatePiGaussian (n + 1)).real {z | ∀ i, candidateGaussianColumns b z i ≤ K} := by
  have ha (i : Fin m) : Measurable (fun z => candidateGaussianColumns a z i) := by
    unfold candidateGaussianColumns
    fun_prop
  have hb (i : Fin m) : Measurable (fun z => candidateGaussianColumns b z i) := by
    unfold candidateGaussianColumns
    fun_prop
  apply le_of_tendsto_of_tendsto
    (candidate_integral_slepianCutoff_product_tendsto (candidatePiGaussian (n + 1))
      (fun i z => candidateGaussianColumns a z i) ha K)
    (candidate_integral_slepianCutoff_product_tendsto (candidatePiGaussian (n + 1))
      (fun i z => candidateGaussianColumns b z i) hb K)
  exact Filter.Eventually.of_forall fun r => candidate_gaussianSlepian_cutoff_comparison
    a b K (by positivity : 0 < ((r : ℝ) + 1)⁻¹) hdiag hcov




theorem candidate_gaussianSlepian_box {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdiag : ∀ i, A i i = B i i) (hcov : ∀ i j, i ≠ j → A i j ≤ B i j) (K : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) A).real {z | ∀ i, z i ≤ K} ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) B).real {z | ∀ i, z i ≤ K} := by
  cases m with
  | zero => simp
  | succ m =>
      have hgram (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hC : C.PosSemidef) :
          CFC.sqrt C * (CFC.sqrt C)ᴴ = C := by
        rw [show (CFC.sqrt C)ᴴ = CFC.sqrt C from (CFC.sqrt_nonneg C).isSelfAdjoint]
        exact CFC.sqrt_mul_sqrt_self C hC.nonneg
      have hentry (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hC : C.PosSemidef) (i j) :
          (∑ p, CFC.sqrt C i p * CFC.sqrt C j p) = C i j := by
        have h := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => M i j) (hgram C hC)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      have hbox : MeasurableSet {z : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, z i ≤ K} := by
        simp only [setOf_forall]
        exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
      have hmap (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hC : C.PosSemidef) :
          (candidatePiGaussian (m + 1)).real
            {z | ∀ i, candidateGaussianColumns (fun p i => CFC.sqrt C i p) z i ≤ K} =
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (m + 1))) C).real
            {z | ∀ i, z i ≤ K} := by
        have h := candidate_measurePreserving_pi_gaussian_linear (CFC.sqrt C)
        rw [hgram C hC] at h
        have hh := h.measureReal_preimage hbox.nullMeasurableSet
        simpa [candidateGaussianColumns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hh
      rw [← hmap A hA, ← hmap B hB]
      apply candidate_gaussianSlepian_linear_box _ _ K
      · intro i
        rw [hentry A hA, hentry B hB, hdiag]
      · intro i j hij
        rw [hentry A hA, hentry B hB]
        exact hcov i j hij



theorem candidate_gaussianSlepian_max {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdiag : ∀ i, A i i = B i i) (hcov : ∀ i j, i ≠ j → A i j ≤ B i j) (K : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) B).real {z | ∃ i, K < z i} ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) A).real {z | ∃ i, K < z i} := by
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ≤ K} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have he : {z : EuclideanSpace ℝ (Fin m) | ∃ i, K < z i} =
      {z | ∀ i, z i ≤ K}ᶜ := by ext z; simp
  rw [he, measureReal_compl hs, measureReal_compl hs]
  simp only [probReal_univ]
  exact sub_le_sub_left (candidate_gaussianSlepian_box A B hA hB hdiag hcov K) 1

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryGaussianComparison.lean.
section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section


def candidateGaussianSelectedCrossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (J : Finset ι) (K : ℝ) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι) A).real {x | ∃ i ∈ J, K < |x i|}



def candidateGaussianMaximumTail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι) A).real {x | ∃ i, ε ≤ |x i|}

private theorem selected_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (K : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∃ i ∈ J, K < |x i|} := by
  simp only [setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i ∈ J
  · simpa only [hi, true_and] using
      (measurableSet_lt (f := fun _ : EuclideanSpace ℝ ι => K)
        (g := fun x => |x i|) measurable_const (by fun_prop))
  · simp [hi]



theorem candidate_gaussian_selected_diagonal_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (r : ι → ℝ)
    (J : Finset ι) (K : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr : ∀ i ∈ J, r₀ ≤ |r i|) :
    candidateGaussianSelectedCrossing A J K ≤
      candidateGaussianSelectedCrossing (candidateCovarianceDiagonal r A) J (r₀ * K) := by
  unfold candidateGaussianSelectedCrossing
  rw [← (candidate_measurePreserving_gaussian_diagonal hA r).measureReal_preimage
    (selected_measurable J (r₀ * K)).nullMeasurableSet]
  apply measureReal_mono
  rintro x ⟨i, hi, hx⟩
  refine ⟨i, hi, ?_⟩
  change r₀ * K < |r i * x i|
  rw [abs_mul]
  exact (mul_lt_mul_of_pos_left hx hr₀).trans_le
    (mul_le_mul_of_nonneg_right (hr i hi) (abs_nonneg _))
  all_goals finiteness



theorem candidate_gaussian_selected_smul_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (J : Finset ι) (K : ℝ)
    {c : ℝ} (hc : 0 < c) :
    candidateGaussianSelectedCrossing (c • A) J (Real.sqrt c * K) =
      candidateGaussianSelectedCrossing A J K := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have he : candidateCovarianceDiagonal (fun _ : ι => Real.sqrt c) A = c • A := by
    ext i j
    simp only [candidateCovarianceDiagonal, Matrix.smul_apply, smul_eq_mul]
    nlinarith only [congrArg (fun z : ℝ => z * A i j) (Real.sq_sqrt hc.le)]
  unfold candidateGaussianSelectedCrossing
  rw [← he, ← (candidate_measurePreserving_gaussian_diagonal hA
    (fun _ => Real.sqrt c)).measureReal_preimage (selected_measurable J (Real.sqrt c * K)).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage, mem_setOf_eq, candidateGaussianDiagonal_apply,
    abs_mul, abs_of_pos hs, mul_lt_mul_iff_right₀ hs]



theorem candidate_gaussian_selected_sum_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A H : Matrix ι ι ℝ} (hA : A.PosSemidef) (hH : H.PosSemidef)
    (J : Finset ι) (K ε : ℝ) :
    candidateGaussianSelectedCrossing (A + H) J (K + ε) ≤
      candidateGaussianSelectedCrossing A J K + candidateGaussianMaximumTail H ε := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) A
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) H
  have hm := selected_measurable J (K + ε)
  have hsum : candidateGaussianSelectedCrossing (A + H) J (K + ε) =
      (μ.prod ν).real {z | ∃ i ∈ J, K + ε < |z.1 i + z.2 i|} := by
    unfold candidateGaussianSelectedCrossing
    rw [← candidate_multivariateGaussian_conv hA hH]
    change ((((μ.prod ν).map (fun z => z.1 + z.2)) _).toReal) = _
    rw [Measure.map_apply (by fun_prop) hm]
    rfl
  rw [hsum]
  have hsub : {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | ∃ i ∈ J, K + ε < |z.1 i + z.2 i|} ⊆
      ({x | ∃ i ∈ J, K < |x i|} ×ˢ univ) ∪ (univ ×ˢ {x | ∃ i, ε ≤ |x i|}) := by
    rintro z ⟨i, hi, hzi⟩
    by_cases he : ε ≤ |z.2 i|
    · exact Or.inr ⟨mem_univ _, i, he⟩
    · left
      refine ⟨⟨i, hi, ?_⟩, mem_univ _⟩
      have ht := abs_add_le (z.1 i) (z.2 i)
      linarith
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans_eq
  simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
  rfl




theorem candidate_gaussian_stationary_selected_comparison
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A L H Q E B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hL : L.PosSemidef) (hH : H.PosSemidef)
    (hQ : Q.PosSemidef) (hE : E.PosSemidef) (hB : B.PosSemidef)
    (r d : ι → ℝ) {c lam r₀ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hr₀ : 0 < r₀)
    (hfirst : (L + H - candidateCovarianceDiagonal r A).PosSemidef)
    (hmiddle : (Q + E - c • L).PosSemidef)
    (hlast : (lam • B - candidateCovarianceDiagonal d Q).PosSemidef)
    (J : Finset ι) (hr : ∀ i ∈ J, r₀ ≤ |r i|) (hd : ∀ i ∈ J, 1 ≤ |d i|)
    (K εS εC : ℝ) :
    candidateGaussianSelectedCrossing A J
      (((Real.sqrt lam * K + εC) / Real.sqrt c + εS) / r₀) / 8 ≤
      candidateGaussianSelectedCrossing B J K +
        candidateGaussianMaximumTail H εS / 4 + candidateGaussianMaximumTail E εC / 2 := by
  let KL := (Real.sqrt lam * K + εC) / Real.sqrt c
  have hcroot : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hfirst' := candidate_multivariateGaussian_selected_absolute_ge_half
    (candidateCovarianceDiagonal_posSemidef hA r) hfirst J (KL + εS)
  have hdiag := candidate_gaussian_selected_diagonal_le hA r J ((KL + εS) / r₀) hr₀ hr
  rw [mul_div_cancel₀ _ hr₀.ne'] at hdiag
  have hsf := candidate_gaussian_selected_sum_le hL hH J KL εS
  have hscaled : (c • L).PosSemidef := by
    have hh := candidateCovarianceDiagonal_posSemidef hL (fun _ => Real.sqrt c)
    convert hh using 1
    ext i j
    simp only [candidateCovarianceDiagonal, Matrix.smul_apply, smul_eq_mul]
    nlinarith only [congrArg (fun z : ℝ => z * L i j) (Real.sq_sqrt hc.le)]
  have hmiddle' := candidate_multivariateGaussian_selected_absolute_ge_half hscaled hmiddle J
    (Real.sqrt lam * K + εC)
  have hscale := candidate_gaussian_selected_smul_eq hL J KL hc
  have heq : Real.sqrt c * KL = Real.sqrt lam * K + εC := by dsimp only [KL]; field_simp
  rw [heq] at hscale
  have hcomplete := candidate_gaussian_selected_sum_le hQ hE J (Real.sqrt lam * K) εC
  have hdiag' := candidate_gaussian_selected_diagonal_le hQ d J (Real.sqrt lam * K)
    (by norm_num : (0 : ℝ) < 1) hd
  simp only [one_mul] at hdiag'
  have hlast' := candidate_multivariateGaussian_selected_absolute_ge_half
    (candidateCovarianceDiagonal_posSemidef hQ d) hlast J (Real.sqrt lam * K)
  have hscale' := candidate_gaussian_selected_smul_eq hB J K hlam
  change candidateGaussianSelectedCrossing _ _ _ / 2 ≤ candidateGaussianSelectedCrossing _ _ _ at hfirst'
  change candidateGaussianSelectedCrossing _ _ _ / 2 ≤ candidateGaussianSelectedCrossing _ _ _ at hmiddle'
  change candidateGaussianSelectedCrossing _ _ _ / 2 ≤ candidateGaussianSelectedCrossing _ _ _ at hlast'
  rw [hscale] at hmiddle'
  rw [hscale'] at hlast'
  dsimp only [KL] at *
  linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationRates.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144










theorem candidate_whiteStep_bound_le_polynomial
    {T h D N : ℝ} (hT : 1 ≤ T) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hND : N ≤ D * T) :
    (4 / T) * h * (1 + N * Real.exp h) * (1 + (D * T + 1)) +
      (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * N * (1 + (D * T + 1)) ≤
        (D + 2) * (4 * (D + 1) * Real.exp 1 + 3 * D) * h * T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have hq1 : 4 / T ≤ 4 := (div_le_iff₀ hT0).mpr (by linarith)
  have hq2 : h ^ 2 / T ≤ h ^ 2 := (div_le_iff₀ hT0).mpr (by nlinarith [sq_nonneg h])
  have hq3 : 2 * h ^ 2 / T ^ 3 ≤ 2 * h ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < T ^ 3)).mpr (by nlinarith [sq_nonneg h])
  have hq : h ^ 2 / T + 2 * h ^ 2 / T ^ 3 ≤ 3 * h := by nlinarith
  have he : Real.exp h ≤ Real.exp 1 := Real.exp_le_exp.mpr hh1
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hB : 1 + N * Real.exp h ≤ (D + 1) * Real.exp 1 * T := by
    have hm := mul_le_mul hND he (Real.exp_pos h).le (mul_nonneg hD hT0.le)
    have heT : 1 ≤ Real.exp 1 * T := by
      nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hT)]
    nlinarith
  have hL : 1 + (D * T + 1) ≤ (D + 2) * T := by nlinarith
  have hlead := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right hq1 hh) hB
      (by positivity : 0 ≤ 1 + N * Real.exp h) (by positivity : 0 ≤ 4 * h))
    hL (by positivity : 0 ≤ 1 + (D * T + 1))
    (by positivity : 0 ≤ 4 * h * ((D + 1) * Real.exp 1 * T))
  have htail := mul_le_mul
    (mul_le_mul hq hND hN (by positivity : 0 ≤ 3 * h))
    hL (by positivity : 0 ≤ 1 + (D * T + 1))
    (by positivity : 0 ≤ 3 * h * (D * T))
  nlinarith


theorem candidate_tendsto_rpow_mul_mesh (q : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun T : ℝ ↦ T ^ q * Real.exp (-(T ^ ν))) atTop (𝓝 0) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / ν) 1 (by norm_num)).comp
    (tendsto_rpow_atTop hν)
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul hT.le, mul_div_cancel₀ q hν.ne']
  simp



theorem candidate_eventually_scaled_whiteStepSquare_lt
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      T ^ q * (∫ ω, (∑ j ∈ Finset.range n,
        ∫ x in Ioc (T + (j : ℝ) * Real.exp (-(T ^ ν)))
          (T + (j : ℝ) * Real.exp (-(T ^ ν)) + Real.exp (-(T ^ ν))),
          (harperCandidateLogProcess ω (t - x) / Real.sqrt x -
            harperCandidateLogProcess ω
              (t - (T + (j : ℝ) * Real.exp (-(T ^ ν)) + Real.exp (-(T ^ ν)))) /
                Real.sqrt (T + (j : ℝ) * Real.exp (-(T ^ ν)) +
                  Real.exp (-(T ^ ν)))) ^ 2) ∂mu) < ε := by
  let C := (D + 2) * (4 * (D + 1) * Real.exp 1 + 3 * D)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hrate : Tendsto (fun T : ℝ ↦ C * (T ^ (q + 2) * Real.exp (-(T ^ ν))))
      atTop (𝓝 0) := by simpa using (candidate_tendsto_rpow_mul_mesh (q + 2) hν).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp hrate).2 ε hε] with T hT hrateT
  intro t n ht hn
  let h := Real.exp (-(T ^ ν))
  have hh : 0 ≤ h := (Real.exp_pos _).le
  have hh1 : h ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (by linarith : 0 ≤ T) ν))
  have hT0 : 0 < T := by linarith
  have hfinite := candidate_integral_sum_whiteStepSquare_le (t := t) (T := T) (h := h)
    (L := D * T + 1) (n := n) hT0 hh (by linarith) (by positivity)
  have hpoly := candidate_whiteStep_bound_le_polynomial hT hh hh1 hD
    (mul_nonneg (Nat.cast_nonneg n) hh) hn
  have hbound := hfinite.trans hpoly
  have hm := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hT0.le q)
  apply hm.trans_lt
  have heq : T ^ q * (C * h * T ^ 2) = C * (T ^ (q + 2) * h) := by
    rw [Real.rpow_add hT0, Real.rpow_two]
    ring
  change T ^ q * (C * h * T ^ 2) < ε
  rw [heq]
  exact hrateT

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeNormalizationRates.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144




theorem candidate_eventually_scaled_prime_normalization_sum_lt
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : ν < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      T ^ q * (∑ j ∈ Finset.range n,
        (Real.sqrt (Problem520.weightedPrimeReciprocalBlock
          ⌊Real.exp (T + (j : ℝ) * Real.exp (-(T ^ ν)))⌋₊
          ⌊Real.exp (T + (j : ℝ) * Real.exp (-(T ^ ν)) +
            Real.exp (-(T ^ ν)))⌋₊) - Real.sqrt (Real.exp (-(T ^ ν)))) ^ 2 *
          ((2 + D * T) / T)) < ε := by
  let C := D * (D + 2) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hεC : 0 < ε / C := div_pos hε hC
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    candidate_eventually_log_prime_bin_relative_error (D + 1) (q + 1) hν hεC,
    candidate_eventually_log_prime_bin_relative_error (D + 1) 0 hν
      (show (0 : ℝ) < 1 by norm_num)] with T hT hsmall hunit
  intro n hn
  have hT0 : 0 < T := by linarith
  let δ := Real.exp (-(T ^ ν))
  have hδ : 0 < δ := Real.exp_pos _
  let r := (ε / C) / T ^ (q + 1)
  have hr : 0 < r := div_pos hεC (Real.rpow_pos_of_pos hT0 _)
  have hden : (2 + D * T) / T ≤ D + 2 := by
    apply (div_le_iff₀ hT0).mpr
    nlinarith
  have hpoint (j : ℕ) (hj : j ∈ Finset.range n) :
      (Real.sqrt (Problem520.weightedPrimeReciprocalBlock
        ⌊Real.exp (T + (j : ℝ) * δ)⌋₊ ⌊Real.exp (T + (j : ℝ) * δ + δ)⌋₊) -
          Real.sqrt δ) ^ 2 * ((2 + D * T) / T) ≤ δ * r * (D + 2) := by
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hju : T + (j : ℝ) * δ ∈ Icc T ((D + 1) * T) := by
      constructor
      · nlinarith [mul_nonneg (Nat.cast_nonneg j) hδ.le]
      · have hd := (mul_le_mul_of_nonneg_right hjn hδ.le).trans hn
        nlinarith
    let m := Problem520.weightedPrimeReciprocalBlock
      ⌊Real.exp (T + (j : ℝ) * δ)⌋₊ ⌊Real.exp (T + (j : ℝ) * δ + δ)⌋₊
    have he1 : |m / δ - 1| < 1 := by
      simpa only [Real.rpow_zero, one_mul] using hunit (T + (j : ℝ) * δ) hju
    have her : |m / δ - 1| ≤ r := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hT0 (q + 1))).mpr
      exact (by simpa only [mul_comm] using
        (hsmall (T + (j : ℝ) * δ) hju).le)
    have hm : 0 ≤ m :=
      (candidate_prime_bin_mass_pos_of_relative_error hδ he1 le_rfl).le
    have hs := candidate_sqrt_mass_difference_sq_le hm hδ
      (le_refl |m / δ - 1|)
    have hs' : (Real.sqrt m - Real.sqrt δ) ^ 2 ≤ δ * r := by
      have he0 : 0 ≤ |m / δ - 1| := abs_nonneg _
      have he2 : |m / δ - 1| ^ 2 ≤ |m / δ - 1| := by nlinarith
      exact hs.trans ((mul_le_mul_of_nonneg_left he2 hδ.le).trans
        (mul_le_mul_of_nonneg_left her hδ.le))
    exact mul_le_mul hs' hden (by positivity) (by positivity)
  have hsum : (∑ j ∈ Finset.range n,
      (Real.sqrt (Problem520.weightedPrimeReciprocalBlock
        ⌊Real.exp (T + (j : ℝ) * δ)⌋₊ ⌊Real.exp (T + (j : ℝ) * δ + δ)⌋₊) -
          Real.sqrt δ) ^ 2 * ((2 + D * T) / T)) ≤
        D * T * r * (D + 2) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, δ * r * (D + 2) := Finset.sum_le_sum hpoint
      _ = ((n : ℝ) * δ) * r * (D + 2) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn hr.le) (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hT0.le q)
  apply hscaled.trans_lt
  have hpow : T ^ (q + 1) = T ^ q * T := by rw [Real.rpow_add hT0, Real.rpow_one]
  have heq : T ^ q * (D * T * r * (D + 2)) = (D * (D + 2)) * (ε / C) := by
    dsimp only [r]
    rw [hpow]
    field_simp
  rw [heq]
  calc
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hεC
    _ = ε := mul_div_cancel₀ ε hC.ne'

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperTrackBLinearPrimeScreen.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos
namespace Problem1144

















theorem trackBSquarefreeFreshCoeff_freshSignFlip_eq_of_screen
    (s fresh : Finset ℕ) (omega : Omega) {X Y N p : ℕ}
    (hN : N < X * Y) (hp : p ∈ largePrimeInterval X N)
    (hsLo : ∀ q ∈ s, Y < q) :
    trackBSquarefreeFreshCoeff fresh (freshSignFlip s omega) N p =
      trackBSquarefreeFreshCoeff fresh omega N p := by
  classical
  have hquot : N / p < Y :=
    quotient_cutoff_lt_of_lt_mul_of_largePrimeInterval hN hp
  unfold trackBSquarefreeFreshCoeff
  apply Finset.sum_congr rfl
  intro m hm
  have hmY : m < Y :=
    (mem_trackBSquarefreeFreshCoeffSupport.mp hm).2.1.trans_lt hquot
  have hsmooth : IsXSmooth Y m := isXSmooth_of_lt hmY
  rw [f_freshSignFlip_eq_of_disjoint_sfKernel s omega m
    (disjoint_sfKernel_of_isXSmooth_of_above hsmooth s hsLo)]


theorem trackBSquarefreeFreshLinearCoeff_freshSignFlip_eq_of_screen
    (s : Finset ℕ) (freshSet : ℕ → ℕ → Finset ℕ)
    (omega : Omega) {j X Y N p : ℕ}
    (hN : N < X * Y) (hp : p ∈ largePrimeInterval X N)
    (hsLo : ∀ q ∈ s, Y < q) :
    trackBSquarefreeFreshLinearCoeff freshSet
        (freshSignFlip s omega) j N p =
      trackBSquarefreeFreshLinearCoeff freshSet omega j N p := by
  exact trackBSquarefreeFreshCoeff_freshSignFlip_eq_of_screen
    s (freshSet j N) omega hN hp hsLo




theorem trackBSquarefreeFreshCoeff_freshSignFlip_fresh_eq
    (fresh : Finset ℕ) (omega : Omega) (N p : ℕ) :
    trackBSquarefreeFreshCoeff fresh (freshSignFlip fresh omega) N p =
      trackBSquarefreeFreshCoeff fresh omega N p := by
  classical
  unfold trackBSquarefreeFreshCoeff
  apply Finset.sum_congr rfl
  intro m hm
  have hno : trackBNoFreshFactor fresh m :=
    trackBSquarefreeFreshCoeffSupport_noFresh hm
  rw [f_freshSignFlip_eq_of_disjoint_sfKernel fresh omega m hno.symm]



theorem trackBSquarefreeFreshCoeff_freshSignFlip_subset_eq
    (fresh t : Finset ℕ) (omega : Omega) (N p : ℕ) (ht : t ⊆ fresh) :
    trackBSquarefreeFreshCoeff fresh (freshSignFlip t omega) N p =
      trackBSquarefreeFreshCoeff fresh omega N p := by
  classical
  unfold trackBSquarefreeFreshCoeff
  apply Finset.sum_congr rfl
  intro m hm
  have hno : trackBNoFreshFactor fresh m :=
    trackBSquarefreeFreshCoeffSupport_noFresh hm
  have hdisj : Disjoint t (sfKernel m) := by
    rw [Finset.disjoint_left]
    intro q hqt hqKernel
    exact Finset.disjoint_left.mp hno.symm (ht hqt) hqKernel
  rw [f_freshSignFlip_eq_of_disjoint_sfKernel t omega m hdisj]




theorem trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_freshSignFlip_eq_neg
    (freshSet : ℕ → ℕ → Finset ℕ) (omega : Omega) (j N : ℕ) :
    trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet)
        (freshSignFlip (freshSet j N) omega) j N =
      -trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N := by
  classical
  unfold trackBLinearPrimeCoreRaw trackBSquarefreeFreshLinearCoeff
  calc
    (∑ p ∈ freshSet j N,
        eps (freshSignFlip (freshSet j N) omega) p *
          trackBSquarefreeFreshCoeff (freshSet j N)
            (freshSignFlip (freshSet j N) omega) N p) =
        ∑ p ∈ freshSet j N,
          -(eps omega p *
            trackBSquarefreeFreshCoeff (freshSet j N) omega N p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [eps_freshSignFlip_of_mem _ omega hp,
        trackBSquarefreeFreshCoeff_freshSignFlip_fresh_eq]
      ring
    _ = -(∑ p ∈ freshSet j N,
        eps omega p *
          trackBSquarefreeFreshCoeff (freshSet j N) omega N p) := by
      rw [Finset.sum_neg_distrib]




theorem trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_freshSignFlip_subset_eq_orbitLinear
    (freshSet : ℕ → ℕ → Finset ℕ) (omega : Omega) (j N : ℕ)
    (t : Finset ℕ) (ht : t ⊆ freshSet j N) :
    trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet)
        (freshSignFlip t omega) j N =
      orbitLinear (freshSet j N)
        (fun p => trackBSquarefreeFreshCoeff (freshSet j N) omega N p)
        omega t := by
  classical
  unfold trackBLinearPrimeCoreRaw trackBSquarefreeFreshLinearCoeff
    orbitLinear epsLinearForm
  apply Finset.sum_congr rfl
  intro p _hp
  rw [trackBSquarefreeFreshCoeff_freshSignFlip_subset_eq
    (freshSet j N) t omega N p ht]
  ring



noncomputable def trackBSquarefreeFreshCoreOrbitLargeSet
    (fresh : Finset ℕ) (omega : Omega) (N : ℕ) (U : ℝ) :
    Finset (Finset ℕ) := by
  classical
  exact fresh.powerset.filter fun t =>
    U ≤
      |trackBLinearPrimeCoreRaw
        (fun _j _N => fresh)
        (trackBSquarefreeFreshLinearCoeff (fun _j _N => fresh))
        (freshSignFlip t omega) 0 N|







theorem card_trackBSquarefreeFreshCoreOrbitLargeSet_lower
    (fresh : Finset ℕ) (omega : Omega) (N : ℕ) (U : ℝ)
    (hV : 0 < trackBLinearPrimeVariance
      (fun _j _N => fresh)
      (trackBSquarefreeFreshLinearCoeff (fun _j _N => fresh)) omega 0 N)
    (hU : U ^ 2 ≤
      trackBLinearPrimeVariance
        (fun _j _N => fresh)
        (trackBSquarefreeFreshLinearCoeff (fun _j _N => fresh)) omega 0 N / 2) :
    ((2 ^ fresh.card : ℕ) : ℝ) / 12 ≤
      ((trackBSquarefreeFreshCoreOrbitLargeSet fresh omega N U).card : ℝ) := by
  let a : ℕ → ℝ := fun p => trackBSquarefreeFreshCoeff fresh omega N p
  have horbit :
      trackBSquarefreeFreshCoreOrbitLargeSet fresh omega N U =
        orbitLargeSet fresh a omega U := by
    classical
    ext t
    simp only [trackBSquarefreeFreshCoreOrbitLargeSet, orbitLargeSet,
      Finset.mem_filter]
    apply and_congr_right
    intro ht
    rw [trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_freshSignFlip_subset_eq_orbitLinear
      (fun _j _N => fresh) omega 0 N t (Finset.mem_powerset.mp ht)]
  rw [horbit]
  apply card_orbitLargeSet_lower fresh a omega U
  · simpa [trackBLinearPrimeVariance, trackBSquarefreeFreshLinearCoeff, a]
      using hV
  · simpa [trackBLinearPrimeVariance, trackBSquarefreeFreshLinearCoeff, a]
      using hU



theorem trackBLinearPrimeVariance_sqfreeFreshCoeff_freshSignFlip_subset_eq
    (freshSet : ℕ → ℕ → Finset ℕ) (omega : Omega) (j N : ℕ)
    (t : Finset ℕ) (ht : t ⊆ freshSet j N) :
    trackBLinearPrimeVariance freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet)
        (freshSignFlip t omega) j N =
      trackBLinearPrimeVariance freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N := by
  classical
  unfold trackBLinearPrimeVariance trackBSquarefreeFreshLinearCoeff
  apply Finset.sum_congr rfl
  intro p _hp
  rw [trackBSquarefreeFreshCoeff_freshSignFlip_subset_eq
    (freshSet j N) t omega N p ht]


def trackBSquarefreeFreshCoreLargeEvent
    (fresh : Finset ℕ) (N : ℕ) (U : ℝ) : Set Omega :=
  {omega |
    U ≤
      |trackBLinearPrimeCoreRaw
        (fun _j _N => fresh)
        (trackBSquarefreeFreshLinearCoeff (fun _j _N => fresh)) omega 0 N|}



def trackBSquarefreeFreshVarianceThresholdEvent
    (fresh : Finset ℕ) (N : ℕ) (U : ℝ) : Set Omega :=
  {omega |
    0 <
        trackBLinearPrimeVariance
          (fun _j _N => fresh)
          (trackBSquarefreeFreshLinearCoeff (fun _j _N => fresh)) omega 0 N ∧
      U ^ 2 ≤
        trackBLinearPrimeVariance
          (fun _j _N => fresh)
          (trackBSquarefreeFreshLinearCoeff (fun _j _N => fresh)) omega 0 N / 2}

theorem measurableSet_trackBSquarefreeFreshCoreLargeEvent
    (fresh : Finset ℕ) (N : ℕ) (U : ℝ) :
    MeasurableSet (trackBSquarefreeFreshCoreLargeEvent fresh N U) := by
  exact measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      (measurable_trackBLinearPrimeCoreRaw_sqfreeFreshCoeff
        (fun _j _N => fresh) 0 N))

theorem measurableSet_trackBSquarefreeFreshVarianceThresholdEvent
    (fresh : Finset ℕ) (N : ℕ) (U : ℝ) :
    MeasurableSet (trackBSquarefreeFreshVarianceThresholdEvent fresh N U) := by
  let freshSet : ℕ → ℕ → Finset ℕ := fun _j _N => fresh
  let V : Omega → ℝ := fun omega =>
    trackBLinearPrimeVariance freshSet
      (trackBSquarefreeFreshLinearCoeff freshSet) omega 0 N
  have hV : Measurable V :=
    measurable_trackBLinearPrimeVariance freshSet
      (trackBSquarefreeFreshLinearCoeff freshSet)
      (measurable_trackBSquarefreeFreshLinearCoeff freshSet) 0 N
  change MeasurableSet ({omega | 0 < V omega} ∩ {omega | U ^ 2 ≤ V omega / 2})
  exact (measurableSet_lt measurable_const hV).inter
    (measurableSet_le measurable_const (hV.div_const 2))

theorem trackBSquarefreeFreshVarianceThresholdEvent_freshSignFlip_subset_iff
    (fresh t : Finset ℕ) (omega : Omega) (N : ℕ) (U : ℝ)
    (ht : t ⊆ fresh) :
    freshSignFlip t omega ∈
        trackBSquarefreeFreshVarianceThresholdEvent fresh N U ↔
      omega ∈ trackBSquarefreeFreshVarianceThresholdEvent fresh N U := by
  unfold trackBSquarefreeFreshVarianceThresholdEvent
  simp only [Set.mem_setOf_eq]
  rw [trackBLinearPrimeVariance_sqfreeFreshCoeff_freshSignFlip_subset_eq
    (fun _j _N => fresh) omega 0 N t ht]





theorem measureReal_trackBSquarefreeFreshCoreLarge_inter_varianceThreshold_lower
    (fresh : Finset ℕ) (N : ℕ) (U : ℝ) :
    (1 : ℝ) / 12 *
        mu.real (trackBSquarefreeFreshVarianceThresholdEvent fresh N U) ≤
      mu.real
        (trackBSquarefreeFreshVarianceThresholdEvent fresh N U ∩
          trackBSquarefreeFreshCoreLargeEvent fresh N U) := by
  let G := trackBSquarefreeFreshVarianceThresholdEvent fresh N U
  let E := trackBSquarefreeFreshCoreLargeEvent fresh N U
  apply measureReal_inter_lower_of_orbitEventCount fresh
    (measurableSet_trackBSquarefreeFreshVarianceThresholdEvent fresh N U)
    (measurableSet_trackBSquarefreeFreshCoreLargeEvent fresh N U)
  · intro t ht omega
    exact
      (trackBSquarefreeFreshVarianceThresholdEvent_freshSignFlip_subset_iff
        fresh t omega N U (Finset.mem_powerset.mp ht)).symm
  · intro omega homega
    have hcard := card_trackBSquarefreeFreshCoreOrbitLargeSet_lower
      fresh omega N U homega.1 homega.2
    have hcount :
        orbitEventCount fresh E omega =
          ((trackBSquarefreeFreshCoreOrbitLargeSet fresh omega N U).card : ℝ) := by
      classical
      unfold orbitEventCount trackBSquarefreeFreshCoreOrbitLargeSet E
        trackBSquarefreeFreshCoreLargeEvent
      rfl
    rw [hcount]
    simpa [div_eq_mul_inv, mul_comm] using hcard




theorem measureReal_trackBSquarefreeFreshCoreLarge_lower_of_varianceThreshold
    (fresh : Finset ℕ) (N : ℕ) (U delta : ℝ)
    (hdelta : delta ≤
      mu.real (trackBSquarefreeFreshVarianceThresholdEvent fresh N U)) :
    delta / 12 ≤
      mu.real (trackBSquarefreeFreshCoreLargeEvent fresh N U) := by
  have hinter :=
    measureReal_trackBSquarefreeFreshCoreLarge_inter_varianceThreshold_lower
      fresh N U
  have hmono :
      mu.real
          (trackBSquarefreeFreshVarianceThresholdEvent fresh N U ∩
            trackBSquarefreeFreshCoreLargeEvent fresh N U) ≤
        mu.real (trackBSquarefreeFreshCoreLargeEvent fresh N U) :=
    measureReal_mono Set.inter_subset_right
  calc
    delta / 12 ≤ (1 : ℝ) / 12 *
        mu.real (trackBSquarefreeFreshVarianceThresholdEvent fresh N U) := by
          nlinarith
    _ ≤ mu.real
        (trackBSquarefreeFreshVarianceThresholdEvent fresh N U ∩
          trackBSquarefreeFreshCoreLargeEvent fresh N U) := hinter
    _ ≤ mu.real (trackBSquarefreeFreshCoreLargeEvent fresh N U) := hmono



theorem trackBLinearPrimeVariance_sqfreeFreshCoeff_freshSignFlip_eq_of_screen
    (s : Finset ℕ) (freshSet : ℕ → ℕ → Finset ℕ)
    (omega : Omega) {j X Y N : ℕ}
    (hN : N < X * Y)
    (hfresh : ∀ p ∈ freshSet j N, p ∈ largePrimeInterval X N)
    (hsLo : ∀ q ∈ s, Y < q) :
    trackBLinearPrimeVariance freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet)
        (freshSignFlip s omega) j N =
      trackBLinearPrimeVariance freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N := by
  classical
  unfold trackBLinearPrimeVariance
  apply Finset.sum_congr rfl
  intro p hp
  rw [trackBSquarefreeFreshLinearCoeff_freshSignFlip_eq_of_screen
    s freshSet omega hN (hfresh p hp) hsLo]


theorem trackBLinearPrimeCovariance_sqfreeFreshCoeff_freshSignFlip_eq_of_screen
    (s : Finset ℕ) (freshSet : ℕ → ℕ → Finset ℕ)
    (omega : Omega) {j X Y M N : ℕ}
    (hM : M < X * Y) (hN : N < X * Y)
    (hfreshM : ∀ p ∈ freshSet j M, p ∈ largePrimeInterval X M)
    (hfreshN : ∀ p ∈ freshSet j N, p ∈ largePrimeInterval X N)
    (hsLo : ∀ q ∈ s, Y < q) :
    trackBLinearPrimeCovariance freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet)
        (freshSignFlip s omega) j M N =
      trackBLinearPrimeCovariance freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j M N := by
  classical
  unfold trackBLinearPrimeCovariance trackBLinearPrimeCoeffOn
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hpM : p ∈ freshSet j M
  · by_cases hpN : p ∈ freshSet j N
    · simp only [hpM, hpN, if_true]
      rw [trackBSquarefreeFreshLinearCoeff_freshSignFlip_eq_of_screen
          s freshSet omega hM (hfreshM p hpM) hsLo,
        trackBSquarefreeFreshLinearCoeff_freshSignFlip_eq_of_screen
          s freshSet omega hN (hfreshN p hpN) hsLo]
    · simp [hpM, hpN]
  · simp [hpM]




theorem trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_freshSignFlip_eq_of_screen
    (s : Finset ℕ) (freshSet : ℕ → ℕ → Finset ℕ)
    (omega : Omega) {j X Y N : ℕ}
    (hN : N < X * Y)
    (hfresh : ∀ p ∈ freshSet j N, p ∈ largePrimeInterval X N)
    (hsLo : ∀ q ∈ s, Y < q) (hsHi : ∀ q ∈ s, q ≤ X) :
    trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet)
        (freshSignFlip s omega) j N =
      trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N := by
  classical
  unfold trackBLinearPrimeCoreRaw
  apply Finset.sum_congr rfl
  intro p hp
  have hXp : X < p :=
    (mem_largePrimeInterval.mp (hfresh p hp)).2.1
  have hpNot : p ∉ s := by
    intro hps
    exact (not_lt_of_ge (hsHi p hps)) hXp
  rw [eps_freshSignFlip_of_notMem s omega hpNot,
    trackBSquarefreeFreshLinearCoeff_freshSignFlip_eq_of_screen
      s freshSet omega hN (hfresh p hp) hsLo]



structure TrackBLinearPrimeCloudGeometry (cloud : Finset ℕ) where
  variance : {N // N ∈ cloud} → ℝ
  covariance : {N // N ∈ cloud} → {N // N ∈ cloud} → ℝ



theorem TrackBLinearPrimeCloudGeometry.equals_of_fields {cloud : Finset ℕ}
    {a b : TrackBLinearPrimeCloudGeometry cloud}
    (hv : a.variance = b.variance) (hc : a.covariance = b.covariance) : a = b := by
  cases a
  cases b
  cases hv
  cases hc
  rfl

noncomputable def trackBSquarefreeFreshCloudGeometry
    (freshSet : ℕ → ℕ → Finset ℕ) (omega : Omega)
    (j : ℕ) (cloud : Finset ℕ) : TrackBLinearPrimeCloudGeometry cloud where
  variance := fun N ↦
    trackBLinearPrimeVariance freshSet
      (trackBSquarefreeFreshLinearCoeff freshSet) omega j N.1
  covariance := fun M N ↦
    trackBLinearPrimeCovariance freshSet
      (trackBSquarefreeFreshLinearCoeff freshSet) omega j M.1 N.1



theorem trackBSquarefreeFreshCloudGeometry_freshSignFlip_eq_of_screen
    (s : Finset ℕ) (freshSet : ℕ → ℕ → Finset ℕ)
    (omega : Omega) (j : ℕ) (cloud : Finset ℕ) {X Y : ℕ}
    (hendpoint : ∀ N ∈ cloud, N < X * Y)
    (hfresh : ∀ N ∈ cloud, ∀ p ∈ freshSet j N,
      p ∈ largePrimeInterval X N)
    (hsLo : ∀ q ∈ s, Y < q) :
    trackBSquarefreeFreshCloudGeometry freshSet (freshSignFlip s omega) j cloud =
      trackBSquarefreeFreshCloudGeometry freshSet omega j cloud := by
  apply TrackBLinearPrimeCloudGeometry.equals_of_fields
  · funext M
    exact
      trackBLinearPrimeVariance_sqfreeFreshCoeff_freshSignFlip_eq_of_screen
        s freshSet omega (hendpoint M.1 M.2) (hfresh M.1 M.2) hsLo
  · funext M N
    exact
      trackBLinearPrimeCovariance_sqfreeFreshCoeff_freshSignFlip_eq_of_screen
        s freshSet omega (hendpoint M.1 M.2) (hendpoint N.1 N.2)
        (hfresh M.1 M.2) (hfresh N.1 N.2) hsLo



theorem trackBSquarefreeFreshGeometrySelection_freshSignFlip_eq_of_screen
    (cloud : Finset ℕ) {α : Type*}
    (select : TrackBLinearPrimeCloudGeometry cloud → α)
    (s : Finset ℕ) (freshSet : ℕ → ℕ → Finset ℕ)
    (omega : Omega) (j : ℕ) {X Y : ℕ}
    (hendpoint : ∀ N ∈ cloud, N < X * Y)
    (hfresh : ∀ N ∈ cloud, ∀ p ∈ freshSet j N,
      p ∈ largePrimeInterval X N)
    (hsLo : ∀ q ∈ s, Y < q) :
    select (trackBSquarefreeFreshCloudGeometry
        freshSet (freshSignFlip s omega) j cloud) =
      select (trackBSquarefreeFreshCloudGeometry freshSet omega j cloud) := by
  rw [trackBSquarefreeFreshCloudGeometry_freshSignFlip_eq_of_screen
    s freshSet omega j cloud hendpoint hfresh hsLo]

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledVerticalMesh.lean.
section

open Finset Set

namespace Erdos.Problem520
















def harperScheduledVerticalMeshRefinement (m : ℕ) : ℕ :=
  2 ^ (2 * Nat.clog 2 m)

theorem harperScheduledVerticalMeshRefinement_pos (m : ℕ) :
    0 < harperScheduledVerticalMeshRefinement m := by
  unfold harperScheduledVerticalMeshRefinement
  positivity

theorem sq_le_harperScheduledVerticalMeshRefinement (m : ℕ) :
    m ^ 2 ≤ harperScheduledVerticalMeshRefinement m := by
  have hm := Nat.le_pow_clog (by norm_num : 1 < 2) m
  unfold harperScheduledVerticalMeshRefinement
  rw [show 2 * Nat.clog 2 m = Nat.clog 2 m * 2 by omega, pow_mul]
  exact Nat.pow_le_pow_left hm 2



def harperScheduledVerticalMeshDenominator (start n : ℕ) : ℕ :=
  2048 * harperScheduledVerticalMeshRefinement n * 2 ^ (start + n)

theorem harperScheduledVerticalMeshDenominator_pos (start n : ℕ) :
    0 < harperScheduledVerticalMeshDenominator start n := by
  unfold harperScheduledVerticalMeshDenominator
  exact Nat.mul_pos
    (Nat.mul_pos (by norm_num)
      (harperScheduledVerticalMeshRefinement_pos n))
    (pow_pos (by norm_num) _)


noncomputable def harperScheduledVerticalMeshFinestSpacing
    (start n : ℕ) : ℝ :=
  (harperScheduledVerticalMeshDenominator start n : ℝ)⁻¹

theorem harperScheduledVerticalMeshFinestSpacing_pos (start n : ℕ) :
    0 < harperScheduledVerticalMeshFinestSpacing start n := by
  unfold harperScheduledVerticalMeshFinestSpacing
  apply inv_pos.mpr
  exact_mod_cast harperScheduledVerticalMeshDenominator_pos start n




def harperScheduledVerticalReverseLevel {n : ℕ} (i : Fin n) : ℕ :=
  n - 1 - i.val +
    (2 * Nat.clog 2 n - 2 * Nat.clog 2 (i.val + 1))



def harperScheduledVerticalPrefixLevel (n m : ℕ) : ℕ :=
  n - m + (2 * Nat.clog 2 n - 2 * Nat.clog 2 m)


noncomputable def harperScheduledVerticalCheckpoint
    (start n : ℕ) (t : ℝ) (i : Fin n) : ℝ :=
  harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n)
    (harperScheduledVerticalReverseLevel i) t



noncomputable def harperScheduledVerticalFinestCheckpoint
    (start n : ℕ) (t : ℝ) : ℝ :=
  harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n) 0 t


theorem log_harperBlockEndpoint_eq_sixteen_mul_two_pow (j : ℕ) :
    Real.log (harperBlockEndpoint j : ℝ) =
      ((16 * 2 ^ j : ℕ) : ℝ) * Real.log 2 := by
  unfold harperBlockEndpoint
  rw [show ((2 ^ (16 * 2 ^ j) : ℕ) : ℝ) =
      (2 : ℝ) ^ (16 * 2 ^ j) by norm_cast,
    Real.log_pow]



theorem harperScheduledVerticalMeshSpacing_mul_log_endpoint
    (start n : ℕ) (i : Fin n) :
    harperVerticalMeshSpacing
        (harperScheduledVerticalMeshFinestSpacing start n)
        (harperScheduledVerticalReverseLevel i) *
      Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) =
        Real.log 2 /
          (128 * harperScheduledVerticalMeshRefinement (i.val + 1)) := by
  have hclog : Nat.clog 2 (i.val + 1) ≤ Nat.clog 2 n := by
    exact Nat.clog_mono_right 2 (by omega)
  have hexp : harperScheduledVerticalReverseLevel i +
        (start + i.val + 1) + 2 * Nat.clog 2 (i.val + 1) =
      start + n + 2 * Nat.clog 2 n := by
    unfold harperScheduledVerticalReverseLevel
    omega
  have hpow :
      ((2 ^ harperScheduledVerticalReverseLevel i : ℕ) : ℝ) *
          ((2 ^ (start + i.val + 1) : ℕ) : ℝ) *
          (harperScheduledVerticalMeshRefinement (i.val + 1) : ℝ) =
        (harperScheduledVerticalMeshRefinement n : ℝ) *
          ((2 ^ (start + n) : ℕ) : ℝ) := by
    norm_cast
    unfold harperScheduledVerticalMeshRefinement
    rw [← pow_add, ← pow_add, ← pow_add, hexp]
    ring
  have hrefineN0 :
      (harperScheduledVerticalMeshRefinement n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (harperScheduledVerticalMeshRefinement_pos n)
  have hrefineI0 :
      (harperScheduledVerticalMeshRefinement (i.val + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (harperScheduledVerticalMeshRefinement_pos (i.val + 1))
  have hblock0 : ((2 ^ (start + n) : ℕ) : ℝ) ≠ 0 := by
    positivity
  rw [log_harperBlockEndpoint_eq_sixteen_mul_two_pow]
  unfold harperVerticalMeshSpacing
    harperScheduledVerticalMeshFinestSpacing
    harperScheduledVerticalMeshDenominator
  push_cast
  rw [show (16 : ℝ) * (2 : ℝ) ^ (start + i.val + 1) =
      16 * ((2 ^ (start + i.val + 1) : ℕ) : ℝ) by norm_cast]
  rw [show (2 : ℝ) ^ harperScheduledVerticalReverseLevel i =
      ((2 ^ harperScheduledVerticalReverseLevel i : ℕ) : ℝ) by norm_cast]
  rw [show (2 : ℝ) ^ (start + n) =
      ((2 ^ (start + n) : ℕ) : ℝ) by norm_cast]
  field_simp [hrefineN0, hrefineI0, hblock0]
  nlinarith [hpow]



theorem harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
    (start n : ℕ) (t : ℝ) (i : Fin n) :
    |harperScheduledVerticalCheckpoint start n t i - t| *
        Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
      (1 : ℝ) / (64 * ((i.val + 1 : ℕ) : ℝ) ^ 2) := by
  have hδ := harperScheduledVerticalMeshFinestSpacing_pos start n
  have hmove :
      |harperScheduledVerticalCheckpoint start n t i - t| <
        harperVerticalMeshSpacing
          (harperScheduledVerticalMeshFinestSpacing start n)
          (harperScheduledVerticalReverseLevel i) := by
    simpa only [harperScheduledVerticalCheckpoint, abs_sub_comm] using
      abs_sub_harperVerticalMeshPoint_lt_spacing hδ
        (harperScheduledVerticalReverseLevel i) t
  have hlog : 0 <
      Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < harperBlockEndpoint (start + i.val + 1) by
      have := harperBlockEndpoint_ge_sixteen (start + i.val + 1)
      omega)
  calc
    |harperScheduledVerticalCheckpoint start n t i - t| *
          Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
        harperVerticalMeshSpacing
            (harperScheduledVerticalMeshFinestSpacing start n)
            (harperScheduledVerticalReverseLevel i) *
          Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hmove.le hlog.le
    _ = Real.log 2 /
          (128 * harperScheduledVerticalMeshRefinement (i.val + 1)) :=
      harperScheduledVerticalMeshSpacing_mul_log_endpoint start n i
    _ ≤ 1 / (64 * ((i.val + 1 : ℕ) : ℝ) ^ 2) := by
      have hrefineNat :=
        sq_le_harperScheduledVerticalMeshRefinement (i.val + 1)
      have hrefine : (((i.val + 1 : ℕ) : ℝ) ^ 2) ≤
          harperScheduledVerticalMeshRefinement (i.val + 1) := by
        exact_mod_cast hrefineNat
      have hsq : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hrefinePos : (0 : ℝ) <
          harperScheduledVerticalMeshRefinement (i.val + 1) := by
        exact_mod_cast
          harperScheduledVerticalMeshRefinement_pos (i.val + 1)
      rw [div_le_div_iff₀ (by positivity :
        (0 : ℝ) < 128 * harperScheduledVerticalMeshRefinement (i.val + 1))
        (by positivity :
          (0 : ℝ) < 64 * ((i.val + 1 : ℕ) : ℝ) ^ 2)]
      nlinarith [Real.log_two_lt_d9]



theorem harperScheduledVerticalCheckpoint_offDiagonalCondition
    (start n : ℕ) (t : ℝ) (i : Fin n) :
    |harperScheduledVerticalCheckpoint start n t i - t| *
        Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
      (1 / 64 : ℝ) := by
  have hrefined :=
    harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
      start n t i
  have hi : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (i.val + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.val)
    nlinarith
  calc
    |harperScheduledVerticalCheckpoint start n t i - t| *
          Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
        1 / (64 * ((i.val + 1 : ℕ) : ℝ) ^ 2) := hrefined
    _ ≤ 1 / 64 := by
      exact (div_le_div_iff₀ (by positivity :
        (0 : ℝ) < 64 * ((i.val + 1 : ℕ) : ℝ) ^ 2)
        (by norm_num : (0 : ℝ) < 64)).2
          (by nlinarith)









noncomputable def harperScheduledVerticalFinestGrid
    (start n M : ℕ) : Finset ℝ :=
  harperVerticalMeshGrid
    (harperScheduledVerticalMeshFinestSpacing start n) 0
    (M * harperScheduledVerticalMeshDenominator start n)






noncomputable def harperScheduledVerticalCheckpointFamily
    (start n M : ℕ) : Finset (Fin n → ℝ) :=
  (harperScheduledVerticalFinestGrid start n M).image
    (harperScheduledVerticalCheckpoint start n)






end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperQuarticBudget.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520









theorem harperCenteredLinearPrimeVariance_le_inv
    {p : ℕ} (hp : 0 < p) (t u : ℝ) :
    harperCenteredLinearPrimeVariance p t u ≤ (p : ℝ)⁻¹ := by
  unfold harperCenteredLinearPrimeVariance
  rw [harperPrimeCoefficient_sq hp]
  have hcos : Real.cos (u * Real.log (p : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [Real.neg_one_le_cos (u * Real.log (p : ℝ)),
      Real.cos_le_one (u * Real.log (p : ℝ))]
  have hcoeff :
      Real.cos (u * Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ (p : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hcos
  exact (mul_le_of_le_one_right (by positivity)
    (one_sub_harperTiltBias_sq_le_one p t)).trans hcoeff

theorem harperCenteredLinearPrimeVariance_div_two_sq_le_cubicScale
    {p : ℕ} (hp : 1 ≤ p) (t u : ℝ) :
    (harperCenteredLinearPrimeVariance p t u / 2) ^ 2 ≤
      (1 / 4 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hvar0 : 0 ≤ harperCenteredLinearPrimeVariance p t u :=
    harperCenteredLinearPrimeVariance_nonneg p t u
  have hvar := harperCenteredLinearPrimeVariance_le_inv hp0 t u
  have hsquare := pow_le_pow_left₀ hvar0 hvar 2
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hsqrtPos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hpR
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  have hinv : (p : ℝ)⁻¹ ^ 2 ≤
      (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
    rw [show (p : ℝ)⁻¹ ^ 2 = (Real.sqrt (p : ℝ))⁻¹ ^ 4 by
      rw [← hsqrtSq, inv_pow, ← pow_mul]
      norm_num]
    have hsqrtInvLe : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hsqrtPos]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hp)
    calc
      (Real.sqrt (p : ℝ))⁻¹ ^ 4 =
          (Real.sqrt (p : ℝ))⁻¹ ^ 3 *
            (Real.sqrt (p : ℝ))⁻¹ := by ring
      _ ≤ (Real.sqrt (p : ℝ))⁻¹ ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hsqrtInvLe (by positivity)
      _ = (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by ring
  calc
    (harperCenteredLinearPrimeVariance p t u / 2) ^ 2 =
        (1 / 4 : ℝ) * harperCenteredLinearPrimeVariance p t u ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) * (p : ℝ)⁻¹ ^ 2 := by gcongr
    _ ≤ (1 / 4 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by gcongr



theorem harperBlockGaussianQuarticBudget_scheduled_le
    (y j : ℕ) (t u : ℝ) :
    harperBlockGaussianQuarticBudget y
        (harperScheduledPrimeBlock y j) t u ≤
      (1 / 2 : ℝ) *
        (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ := by
  let S := harperScheduledPrimeBlock y j
  unfold harperBlockGaussianQuarticBudget
  calc
    (∑ p ∈ S, (harperCenteredLinearPrimeVariance p.1 t u / 2) ^ 2) ≤
        ∑ p ∈ S, (1 / 4 : ℝ) *
          (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3 := by
      apply Finset.sum_le_sum
      intro p hp
      exact harperCenteredLinearPrimeVariance_div_two_sq_le_cubicScale
        (by have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp; omega)
        t u
    _ = (3 / 8 : ℝ) * harperBlockCubicRemainder y S := by
      unfold harperBlockCubicRemainder
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ (3 / 8 : ℝ) *
        ((4 / 3 : ℝ) *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) := by
      gcongr
      exact harperBlockCubicRemainder_scheduled_le y j
    _ = (1 / 2 : ℝ) *
        (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ := by ring




theorem harperScheduledBlockEsseenIntegral_le_explicit
    (y j : ℕ) (t u T : ℝ) (hT : 0 ≤ T)
    (hfrequency : 2 * T ≤ Real.sqrt (harperBlockEndpoint j : ℝ)) :
    harperEsseenIntegral
        (fun v ↦ harperTiltedLinearPrimeBlockCharacteristic y
          (harperScheduledPrimeBlock y j) t u v)
        (fun v ↦ Complex.exp
          (-((v ^ 2 * harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t u / 2 : ℝ) : ℂ))) T ≤
      (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
        (32 * T ^ 3 + T ^ 4) := by
  have hbase := harperScheduledBlockEsseenIntegral_le y j t u T hT
    (fun v hv p hp ↦ by
      have hpA := (mem_harperScheduledPrimeBlock p).mp hp |>.1
      have hp0 : 0 < p.1 := by
        have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
        omega
      have hpR : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp0
      have hsqrtp : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.2 hpR
      have hsqrtMono : Real.sqrt (harperBlockEndpoint j : ℝ) ≤
          Real.sqrt (p.1 : ℝ) := by
        exact Real.sqrt_le_sqrt (by exact_mod_cast hpA.le)
      have htwo : 2 * |v| ≤ Real.sqrt (p.1 : ℝ) := by
        calc
          2 * |v| ≤ 2 * T := mul_le_mul_of_nonneg_left hv (by norm_num)
          _ ≤ Real.sqrt (harperBlockEndpoint j : ℝ) := hfrequency
          _ ≤ Real.sqrt (p.1 : ℝ) := hsqrtMono
      rw [show |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) =
          (2 * |v|) / Real.sqrt (p.1 : ℝ) by ring]
      exact (div_le_one hsqrtp).2 htwo)
    (fun v hv p hp ↦ by
      have hpA := (mem_harperScheduledPrimeBlock p).mp hp |>.1
      have hp0 : 0 < p.1 := by
        have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
        omega
      have hpR : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp0
      have hsqrtp : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.2 hpR
      have hsqrtMono : Real.sqrt (harperBlockEndpoint j : ℝ) ≤
          Real.sqrt (p.1 : ℝ) := by
        exact Real.sqrt_le_sqrt (by exact_mod_cast hpA.le)
      have hvroot : |v| ≤ Real.sqrt (p.1 : ℝ) := by
        calc
          |v| ≤ T := hv
          _ ≤ 2 * T := by linarith
          _ ≤ Real.sqrt (harperBlockEndpoint j : ℝ) := hfrequency
          _ ≤ Real.sqrt (p.1 : ℝ) := hsqrtMono
      have hvSq : v ^ 2 ≤ (p.1 : ℝ) := by
        rw [← Real.sq_sqrt hpR.le, ← sq_abs v]
        exact pow_le_pow_left₀ (abs_nonneg v) hvroot 2
      have hvar := harperCenteredLinearPrimeVariance_le_inv hp0 t u
      unfold harperPrimeGaussianQuadratic
      calc
        v ^ 2 * harperCenteredLinearPrimeVariance p.1 t u / 2 ≤
            v ^ 2 * (p.1 : ℝ)⁻¹ / 2 := by gcongr
        _ ≤ 1 / 2 := by
          rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
          rw [mul_inv_le_iff₀ hpR]
          simpa using hvSq)
  calc
    harperEsseenIntegral
        (fun v ↦ harperTiltedLinearPrimeBlockCharacteristic y
          (harperScheduledPrimeBlock y j) t u v)
        (fun v ↦ Complex.exp
          (-((v ^ 2 * harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t u / 2 : ℝ) : ℂ))) T ≤
        2 * T *
          ((16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * T ^ 2 +
            harperBlockGaussianQuarticBudget y
              (harperScheduledPrimeBlock y j) t u * T ^ 3) := hbase
    _ ≤ 2 * T *
          ((16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * T ^ 2 +
            ((1 / 2 : ℝ) *
              (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * T ^ 3) := by
      gcongr
      exact harperBlockGaussianQuarticBudget_scheduled_le y j t u
    _ = (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
        (32 * T ^ 3 + T ^ 4) := by ring

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperBlockIndependence.lean.
section

open Finset MeasureTheory Measure ProbabilityTheory
open scoped BigOperators

namespace Erdos
namespace Problem520














theorem iIndepFun_piCurry_of_iIndepFun
    {Ω ι : Type*} {β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : ι → Type*}
    (Z : (p : (i : ι) × κ i) → Ω → β)
    (hZmeas : ∀ p, Measurable (Z p))
    (hZ : iIndepFun Z P) :
    iIndepFun (fun i omega j ↦ Z ⟨i, j⟩ omega) P := by
  let jointZ : Ω → ((p : (i : ι) × κ i) → β) :=
    fun omega p ↦ Z p omega
  let groupedZ : (i : ι) → Ω → (κ i → β) :=
    fun i omega j ↦ Z ⟨i, j⟩ omega
  let jointGroupedZ : Ω → ((i : ι) → κ i → β) :=
    fun omega i j ↦ Z ⟨i, j⟩ omega
  let B : (i : ι) → κ i → Type := fun _i _j ↦ β
  let e := MeasurableEquiv.piCurry B
  let marginal : (p : (i : ι) × κ i) → Measure β :=
    fun p ↦ P.map (Z p)
  have hjointMeas : Measurable jointZ := by
    exact measurable_pi_iff.mpr hZmeas
  have hgroupMeas : ∀ i, Measurable (groupedZ i) := by
    intro i
    exact measurable_pi_iff.mpr fun j ↦ hZmeas ⟨i, j⟩
  have hmarginal : ∀ p, IsProbabilityMeasure (marginal p) := by
    intro p
    exact Measure.isProbabilityMeasure_map (hZmeas p).aemeasurable
  letI (p : (i : ι) × κ i) : IsProbabilityMeasure (marginal p) :=
    hmarginal p
  have hjointLaw : P.map jointZ = infinitePi marginal := by
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hZmeas).mp hZ
  have hgroupLaw (i : ι) :
      P.map (groupedZ i) =
        infinitePi (fun j : κ i ↦ marginal (Sigma.mk i j)) := by
    have hinj : Function.Injective (fun j : κ i ↦ Sigma.mk i j) := by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    have hi : iIndepFun (fun j : κ i ↦ Z (Sigma.mk i j)) P :=
      iIndepFun.precomp hinj hZ
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun j ↦ hZmeas (Sigma.mk i j))).mp hi
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hgroupMeas]
  change P.map jointGroupedZ = infinitePi (fun i ↦ P.map (groupedZ i))
  calc
    P.map jointGroupedZ = (P.map jointZ).map
        e := by
      rw [Measure.map_map e.measurable hjointMeas]
      apply Measure.map_congr
      exact ae_of_all P fun omega ↦ by
        ext i j
        rfl
    _ = (infinitePi marginal).map
        e := by
      rw [hjointLaw]
    _ = infinitePi (fun i ↦
          infinitePi (fun j : κ i ↦ marginal (Sigma.mk i j))) := by
      exact infinitePi_map_piCurry
        (X := B) (fun i j ↦ marginal (Sigma.mk i j))
    _ = infinitePi (fun i ↦ P.map (groupedZ i)) := by
      congr 1
      funext i
      exact (hgroupLaw i).symm




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperBlockFirstMoment.lean.
section

open MeasureTheory ProbabilityTheory

namespace Erdos
namespace Problem520










theorem integrable_id_harperCenteredLinearBlockLaw
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    Integrable id (harperCenteredLinearBlockLaw y S t u) := by
  unfold harperCenteredLinearBlockLaw
  rw [integrable_map_measure (by fun_prop)
    (measurable_of_finite _).aemeasurable]
  exact Integrable.of_finite




theorem integrable_id_harperGaussianBlockLaw
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ) :
    Integrable id (harperGaussianBlockLaw y S t u) := by
  unfold harperGaussianBlockLaw
  exact IsGaussian.integrable_id





theorem Integrable.abs_fst_sub_snd_prod
    {mu nu : Measure ℝ} [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hmu : Integrable id mu) (hnu : Integrable id nu) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (mu.prod nu) := by
  have hdiff : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (mu.prod nu) :=
    (hmu.comp_fst nu).sub (hnu.comp_snd mu)
  simpa only [Real.norm_eq_abs] using hdiff.norm

end Problem520
end Erdos

end
