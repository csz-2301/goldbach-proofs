import Conjectures.Erdos.P1144.Part25
import Conjectures.Erdos.P1144.Part24
import Conjectures.Erdos.P1144.Part21
import Mathlib.MeasureTheory.Group.IntegralConvolution

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperFejerInversion.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval FourierTransform Real

noncomputable section

namespace Erdos
namespace Problem520











noncomputable def harperFejerScaledDensity (T x : ℝ) : ℝ :=
  T * harperFejerDensity (T * x)




theorem integral_exp_neg_mul_harperFejerTriangle_scaled
    {T : ℝ} (hT : 0 < T) (s : ℝ) :
    ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ t in Icc (-T) T,
          Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I) *
            (harperFejerTriangle (T⁻¹ * t) : ℂ)) =
      (harperFejerScaledDensity T s : ℂ) := by
  let p : ℝ := 2 * Real.pi * T
  let c : ℝ := p⁻¹
  let g : ℝ → ℂ := fun xi ↦
    Complex.exp
        ((((2 * Real.pi * inner ℝ xi (-(T * s)) : ℝ) : ℂ) *
          Complex.I)) *
      harperFejerFourierProfile xi
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hInv : (∫ xi : ℝ, g xi) = (harperFejerDensity (T * s) : ℂ) := by
    have h := harperFejerFourierInv_eq_density (-(T * s))
    rw [Real.fourierInv_eq'] at h
    simp only [smul_eq_mul] at h
    rw [harperFejerDensity_neg] at h
    exact h
  let f : ℝ → ℂ := fun t ↦
    Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I) *
      (harperFejerTriangle (T⁻¹ * t) : ℂ)
  have hgc : ∀ t : ℝ, g (c * t) = f t := by
    intro t
    have hphase :
        2 * Real.pi * inner ℝ (c * t) (-(T * s)) = -t * s := by
      change 2 * Real.pi * (-(T * s) * (c * t)) = -t * s
      dsimp [c, p]
      field_simp [Real.pi_ne_zero, hT.ne']
    have hprofile : 2 * Real.pi * (c * t) = T⁻¹ * t := by
      dsimp [c, p]
      field_simp [Real.pi_ne_zero, hT.ne']
    unfold g f harperFejerFourierProfile
    rw [hphase, hprofile]
  have hscale : (∫ t : ℝ, f t) =
      (p : ℝ) • ∫ xi : ℝ, g xi := by
    calc
      (∫ t : ℝ, f t) = ∫ t : ℝ, g (c * t) := by
        apply integral_congr_ae
        exact ae_of_all _ fun t ↦ (hgc t).symm
      _ = |c⁻¹| • ∫ xi : ℝ, g xi :=
        Measure.integral_comp_mul_left g c
      _ = (p : ℝ) • ∫ xi : ℝ, g xi := by
        have hcInv : c⁻¹ = p := by simp [c]
        rw [hcInv, abs_of_pos hp]
  have hsupport : Function.support f ⊆ Icc (-T) T := by
    intro t ht
    by_contra htIcc
    have htCases : t < -T ∨ T < t := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using htIcc
    have htAbs : T < |t| := by
      rcases htCases with htLeft | htRight
      · have htNeg : t < 0 := htLeft.trans (neg_lt_zero.mpr hT)
        rw [abs_of_neg htNeg]
        linarith
      · have htPos : 0 < t := hT.trans htRight
        rw [abs_of_pos htPos]
        exact htRight
    have harg : 1 < |T⁻¹ * t| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hT)]
      rw [inv_mul_eq_div]
      exact (lt_div_iff₀ hT).2 (by simpa using htAbs)
    have htri : harperFejerTriangle (T⁻¹ * t) = 0 := by
      unfold harperFejerTriangle
      exact max_eq_right (by linarith)
    exact ht (by simp [f, htri])
  have hset : (∫ t in Icc (-T) T, f t) = ∫ t : ℝ, f t := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : t ∈ Icc (-T) T
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      by_contra hne
      exact ht (hsupport (fun hf ↦ hne hf.symm))
  rw [show (∫ t in Icc (-T) T,
      Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I) *
        (harperFejerTriangle (T⁻¹ * t) : ℂ)) =
      ∫ t in Icc (-T) T, f t by rfl,
    hset, hscale, hInv]
  unfold harperFejerScaledDensity
  push_cast
  dsimp [p]
  push_cast
  field_simp [Real.pi_ne_zero]



theorem intervalIntegral_exp_neg_mul_I
    {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    (∫ s in a..b, Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I)) =
      (Complex.exp (((-t * b : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-t * a : ℝ) : ℂ) * Complex.I)) /
          (-((t : ℂ) * Complex.I)) := by
  have hc : -((t : ℂ) * Complex.I) ≠ 0 := by
    simp [ht]
  calc
    (∫ s in a..b, Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I)) =
        ∫ s in a..b, Complex.exp (-((t : ℂ) * Complex.I) * (s : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro s _hs
      apply congrArg Complex.exp
      push_cast
      ring_nf
    _ = (Complex.exp (-((t : ℂ) * Complex.I) * (b : ℂ)) -
          Complex.exp (-((t : ℂ) * Complex.I) * (a : ℂ))) /
            (-((t : ℂ) * Complex.I)) :=
      integral_exp_mul_complex hc
    _ = _ := by
      congr 2 <;> push_cast <;> ring_nf



theorem cdf_harperFejerMeasureScaled_sub_eq_fourier
    {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    (((cdf (harperFejerMeasureScaled T) b -
        cdf (harperFejerMeasureScaled T) a : ℝ) : ℂ)) =
      ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ t in Icc (-T) T,
          if t = 0 then 0 else
            (Complex.exp (((-t * b : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((-t * a : ℝ) : ℂ) * Complex.I)) *
              (harperFejerTriangle (T⁻¹ * t) : ℂ) /
                (-((t : ℂ) * Complex.I))) := by
  let F : ℝ → ℝ → ℂ := fun s t ↦
    Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I) *
      (harperFejerTriangle (T⁻¹ * t) : ℂ)
  have hFcont : Continuous (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    apply Continuous.mul
    · exact Complex.continuous_exp.comp (by fun_prop)
    · exact Complex.continuous_ofReal.comp
        (continuous_harperFejerTriangle.comp (by fun_prop))
  have hFint : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc a b)).prod
        (volume.restrict (Icc (-T) T))) := by
    rw [Measure.prod_restrict]
    have hcompact : IsCompact (uIcc a b ×ˢ Icc (-T) T) :=
      isCompact_uIcc.prod isCompact_Icc
    refine (hFcont.continuousOn.integrableOn_compact
      hcompact).mono_set ?_
    exact prod_mono uIoc_subset_uIcc (Subset.rfl)
  have hswap :
      (∫ s in a..b, ∫ t in Icc (-T) T, F s t) =
        ∫ t in Icc (-T) T, ∫ s in a..b, F s t := by
    exact intervalIntegral_integral_swap hFint
  rw [cdf_harperFejerMeasureScaled_sub_eq_intervalIntegral hT]
  rw [← intervalIntegral.integral_ofReal]
  calc
    (∫ s in a..b, ((T * harperFejerDensity (T * s) : ℝ) : ℂ)) =
        ∫ s in a..b,
          (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ t in Icc (-T) T, F s t := by
      apply intervalIntegral.integral_congr
      intro s _hs
      exact (integral_exp_neg_mul_harperFejerTriangle_scaled hT s).symm
    _ = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ s in a..b, ∫ t in Icc (-T) T, F s t := by
      exact intervalIntegral.integral_const_mul
        ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ))
        (fun s ↦ ∫ t in Icc (-T) T, F s t)
    _ = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ t in Icc (-T) T, ∫ s in a..b, F s t := by rw [hswap]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with t ht
      rw [if_neg ht]
      dsimp [F]
      rw [show (∫ s in a..b,
          Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I) *
            (harperFejerTriangle (T⁻¹ * t) : ℂ)) =
          (∫ s in a..b,
            Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I)) *
              (harperFejerTriangle (T⁻¹ * t) : ℂ) by
            exact intervalIntegral.integral_mul_const
              (harperFejerTriangle (T⁻¹ * t) : ℂ)
              (fun s ↦ Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I)),
        intervalIntegral_exp_neg_mul_I ht]
      field_simp




theorem integral_cdf_sub_sub_eq_integral_prod
    (mu nu kappa : Measure ℝ)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    [IsProbabilityMeasure kappa] (x : ℝ) :
    (∫ z, cdf kappa (x - z) ∂mu) - (∫ w, cdf kappa (x - w) ∂nu) =
      ∫ p, (cdf kappa (x - p.1) - cdf kappa (x - p.2))
        ∂(mu.prod nu) := by
  let H : ℝ → ℝ := fun z ↦ cdf kappa (x - z)
  have hHmeas : Measurable H :=
    (monotone_cdf kappa).measurable.comp (measurable_const.sub measurable_id)
  have hHmu : Integrable H mu := by
    refine (integrable_const (μ := mu) (1 : ℝ)).mono'
      hHmeas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg kappa (x - z))]
    exact cdf_le_one kappa (x - z)
  have hHnu : Integrable H nu := by
    refine (integrable_const (μ := nu) (1 : ℝ)).mono'
      hHmeas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg kappa (x - z))]
    exact cdf_le_one kappa (x - z)
  change (∫ z, H z ∂mu) - (∫ w, H w ∂nu) =
    ∫ p, H p.1 - H p.2 ∂(mu.prod nu)
  rw [integral_sub (hHmu.comp_fst nu) (hHnu.comp_snd mu),
    integral_fun_fst, integral_fun_snd]
  simp



noncomputable def harperFejerCoupledKernel
    (T x : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℂ :=
  if t = 0 then 0 else
    (Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I)) *
      (harperFejerTriangle (T⁻¹ * t) : ℂ) /
        (-((t : ℂ) * Complex.I))



theorem norm_harperFejerCoupledKernel_le
    (T x : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    ‖harperFejerCoupledKernel T x p t‖ ≤ |p.1 - p.2| := by
  by_cases ht : t = 0
  · simp [harperFejerCoupledKernel, ht]
  have hIntBound :
      ‖∫ s in (x - p.2)..(x - p.1),
          Complex.exp (((-t * s : ℝ) : ℂ) * Complex.I)‖ ≤
        1 * |(x - p.1) - (x - p.2)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s _hs
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [intervalIntegral_exp_neg_mul_I ht] at hIntBound
  have hquot :
      ‖(Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I)) /
            (-((t : ℂ) * Complex.I))‖ ≤ |p.1 - p.2| := by
    calc
      ‖(Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I)) /
            (-((t : ℂ) * Complex.I))‖ ≤
          |(x - p.1) - (x - p.2)| := by
        simpa only [one_mul] using hIntBound
      _ = |p.2 - p.1| := by
        congr 1
        ring
      _ = |p.1 - p.2| := abs_sub_comm p.2 p.1
  have htri0 : 0 ≤ harperFejerTriangle (T⁻¹ * t) :=
    harperFejerTriangle_nonneg _
  have htri1 : harperFejerTriangle (T⁻¹ * t) ≤ 1 :=
    harperFejerTriangle_le_one _
  rw [harperFejerCoupledKernel, if_neg ht]
  rw [show
      (Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I)) *
            (harperFejerTriangle (T⁻¹ * t) : ℂ) /
              (-((t : ℂ) * Complex.I)) =
        ((Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I)) /
            (-((t : ℂ) * Complex.I))) *
              (harperFejerTriangle (T⁻¹ * t) : ℂ) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htri0]
  calc
    ‖(Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I)) /
            (-((t : ℂ) * Complex.I))‖ *
        harperFejerTriangle (T⁻¹ * t) ≤ |p.1 - p.2| * 1 := by
      exact mul_le_mul hquot htri1 htri0 (abs_nonneg _)
    _ = |p.1 - p.2| := mul_one _



theorem integrable_harperFejerCoupledKernel
    (mu nu : Measure ℝ) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (hmu : Integrable id mu) (hnu : Integrable id nu)
    (T x : ℝ) :
    Integrable (Function.uncurry (harperFejerCoupledKernel T x))
      ((mu.prod nu).prod (volume.restrict (Icc (-T) T))) := by
  have hkernelMeas : Measurable
      (Function.uncurry (harperFejerCoupledKernel T x)) := by
    have htri : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        (harperFejerTriangle (T⁻¹ * q.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (continuous_harperFejerTriangle.measurable.comp (by fun_prop))
    unfold Function.uncurry harperFejerCoupledKernel
    apply Measurable.ite
      (by
        exact measurableSet_eq_fun measurable_snd measurable_const)
      measurable_const
    exact (((Complex.measurable_exp.comp (by fun_prop)).sub
      (Complex.measurable_exp.comp (by fun_prop))).mul htri).div (by fun_prop)
  have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      |q.1.1 - q.1.2|)
      ((mu.prod nu).prod (volume.restrict (Icc (-T) T))) :=
    (Integrable.abs_fst_sub_snd_prod hmu hnu).comp_fst
      (volume.restrict (Icc (-T) T))
  exact hdom.mono' hkernelMeas.aestronglyMeasurable
    (ae_of_all _ fun q ↦ norm_harperFejerCoupledKernel_le T x q.1 q.2)




theorem harperFejerSmoothedCDFIdentity_of_integrable_id
    (mu nu : Measure ℝ) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (hmu : Integrable id mu) (hnu : Integrable id nu)
    {T : ℝ} (hT : 0 < T) :
    HarperFejerSmoothedCDFIdentity mu nu T := by
  intro x
  rw [harperSmooth_cdf_eq_integral_cdf_sub mu
      (harperFejerMeasureScaled T) x,
    harperSmooth_cdf_eq_integral_cdf_sub nu
      (harperFejerMeasureScaled T) x,
    integral_cdf_sub_sub_eq_integral_prod mu nu
      (harperFejerMeasureScaled T) x]
  let c : ℂ := (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)
  have hpoint (p : ℝ × ℝ) :
      ((cdf (harperFejerMeasureScaled T) (x - p.1) -
          cdf (harperFejerMeasureScaled T) (x - p.2) : ℝ) : ℂ) =
        c * ∫ t in Icc (-T) T, harperFejerCoupledKernel T x p t := by
    simpa only [c, harperFejerCoupledKernel] using
      cdf_harperFejerMeasureScaled_sub_eq_fourier hT
        (x - p.2) (x - p.1)
  have hKint := integrable_harperFejerCoupledKernel
    mu nu hmu hnu T x
  have hswap :
      (∫ p : ℝ × ℝ, (∫ t in Icc (-T) T,
          harperFejerCoupledKernel T x p t) ∂(mu.prod nu)) =
        ∫ t in Icc (-T) T, ∫ p : ℝ × ℝ,
          harperFejerCoupledKernel T x p t ∂(mu.prod nu) := by
    exact integral_integral_swap hKint
  have hinner (t : ℝ) :
      (∫ p : ℝ × ℝ, harperFejerCoupledKernel T x p t
          ∂(mu.prod nu)) =
        harperFejerCDFInversionIntegrand
          (charFun mu) (charFun nu) T x t := by
    by_cases ht : t = 0
    · simp [harperFejerCoupledKernel,
        harperFejerCDFInversionIntegrand, ht]
    let r : ℂ := (harperFejerTriangle (T⁻¹ * t) : ℂ) /
      (-((t : ℂ) * Complex.I))
    calc
      (∫ p : ℝ × ℝ, harperFejerCoupledKernel T x p t
          ∂(mu.prod nu)) =
          ∫ p : ℝ × ℝ,
            (Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I)) * r
              ∂(mu.prod nu) := by
        apply integral_congr_ae
        filter_upwards with p
        rw [harperFejerCoupledKernel, if_neg ht]
        dsimp [r]
        ring
      _ = (∫ p : ℝ × ℝ,
            (Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I))
              ∂(mu.prod nu)) * r := by
        exact integral_mul_const r _
      _ = (Complex.exp (((-t * x : ℝ) : ℂ) * Complex.I) *
            (charFun mu t - charFun nu t)) * r := by
        rw [integral_prod_exp_neg_translate_sub_eq_charFun_sub]
      _ = harperFejerCDFInversionIntegrand
          (charFun mu) (charFun nu) T x t := by
        rw [harperFejerCDFInversionIntegrand, if_neg ht]
        dsimp [r]
        ring
  calc
    (((∫ p : ℝ × ℝ,
      (cdf (harperFejerMeasureScaled T) (x - p.1) -
        cdf (harperFejerMeasureScaled T) (x - p.2) : ℝ)
        ∂(mu.prod nu)) : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ,
      ((cdf (harperFejerMeasureScaled T) (x - p.1) -
        cdf (harperFejerMeasureScaled T) (x - p.2) : ℝ) : ℂ)
          ∂(mu.prod nu) := by
      exact (@integral_ofReal (ℝ × ℝ) _ (mu.prod nu) ℂ _
        (fun p ↦ cdf (harperFejerMeasureScaled T) (x - p.1) -
          cdf (harperFejerMeasureScaled T) (x - p.2))).symm
    _ = ∫ p : ℝ × ℝ,
          c * (∫ t in Icc (-T) T,
            harperFejerCoupledKernel T x p t) ∂(mu.prod nu) := by
      apply integral_congr_ae
      filter_upwards with p
      exact hpoint p
    _ = c * (∫ p : ℝ × ℝ, (∫ t in Icc (-T) T,
          harperFejerCoupledKernel T x p t) ∂(mu.prod nu)) := by
      exact integral_const_mul c _
    _ = c * (∫ t in Icc (-T) T, ∫ p : ℝ × ℝ,
          harperFejerCoupledKernel T x p t ∂(mu.prod nu)) := by
      rw [hswap]
    _ = c * ∫ t in Icc (-T) T,
          harperFejerCDFInversionIntegrand
            (charFun mu) (charFun nu) T x t := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      exact hinner t
    _ = _ := rfl

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledCDFStrong.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520









noncomputable def harperScheduledStrongComparisonFrequency (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ j)

theorem harperScheduledStrongComparisonFrequency_pos (j : ℕ) :
    0 < harperScheduledStrongComparisonFrequency j := by
  unfold harperScheduledStrongComparisonFrequency
  positivity

theorem two_le_harperScheduledStrongComparisonFrequency (j : ℕ) :
    2 ≤ harperScheduledStrongComparisonFrequency j := by
  unfold harperScheduledStrongComparisonFrequency
  exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2)
    Nat.one_le_two_pow

theorem harperScheduledStrongComparisonFrequency_pow_five_le_sqrt_endpoint
    (j : ℕ) :
    harperScheduledStrongComparisonFrequency j ^ 5 ≤
      Real.sqrt (harperBlockEndpoint j : ℝ) := by
  have hexp : 10 * 2 ^ j ≤ 16 * 2 ^ j := by omega
  have hnat : 2 ^ (10 * 2 ^ j) ≤ 2 ^ (16 * 2 ^ j) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have hreal : ((2 ^ (10 * 2 ^ j) : ℕ) : ℝ) ≤
      ((2 ^ (16 * 2 ^ j) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hsq : (harperScheduledStrongComparisonFrequency j ^ 5) ^ 2 ≤
      (harperBlockEndpoint j : ℝ) := by
    have hexp' : 2 ^ j * 5 * 2 = 10 * 2 ^ j := by omega
    simpa only [harperScheduledStrongComparisonFrequency,
      harperBlockEndpoint, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      hexp'] using hreal
  exact Real.le_sqrt_of_sq_le hsq

theorem harperScheduledStrongComparisonFrequency_condition (j : ℕ) :
    2 * harperScheduledStrongComparisonFrequency j ≤
      Real.sqrt (harperBlockEndpoint j : ℝ) := by
  let T := harperScheduledStrongComparisonFrequency j
  have htwo : 2 ≤ T :=
    two_le_harperScheduledStrongComparisonFrequency j
  have hone : 1 ≤ T := htwo.trans' (by norm_num)
  have h2le5 : 2 * T ≤ T ^ 5 := by
    calc
      2 * T ≤ T * T := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = T ^ 2 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ hone (by norm_num)
  exact h2le5.trans
    (harperScheduledStrongComparisonFrequency_pow_five_le_sqrt_endpoint j)

theorem harperScheduledStrongComparisonFrequency_kernel_budget (j : ℕ) :
    (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
        (32 * harperScheduledStrongComparisonFrequency j ^ 3 +
          harperScheduledStrongComparisonFrequency j ^ 4) ≤
      33 / harperScheduledStrongComparisonFrequency j := by
  let T := harperScheduledStrongComparisonFrequency j
  let S := Real.sqrt (harperBlockEndpoint j : ℝ)
  have hT : 0 < T := harperScheduledStrongComparisonFrequency_pos j
  have hT1 : 1 ≤ T :=
    (two_le_harperScheduledStrongComparisonFrequency j).trans'
      (by norm_num)
  have hSbound : T ^ 5 ≤ S :=
    harperScheduledStrongComparisonFrequency_pow_five_le_sqrt_endpoint j
  have hS : 0 < S := (pow_pos hT 5).trans_le hSbound
  have h45 : T ^ 4 ≤ T ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
  have hnum : (32 * T ^ 3 + T ^ 4) * T ≤ 33 * S := by
    calc
      (32 * T ^ 3 + T ^ 4) * T = 32 * T ^ 4 + T ^ 5 := by ring
      _ ≤ 32 * T ^ 5 + T ^ 5 := by gcongr
      _ = 33 * T ^ 5 := by ring
      _ ≤ 33 * S := by gcongr
  change S⁻¹ * (32 * T ^ 3 + T ^ 4) ≤ 33 / T
  rw [show S⁻¹ * (32 * T ^ 3 + T ^ 4) =
      (32 * T ^ 3 + T ^ 4) / S by ring]
  exact (div_le_div_iff₀ hS hT).2 hnum


theorem harperScheduledStrongComparisonFrequency_succ (j : ℕ) :
    harperScheduledStrongComparisonFrequency (j + 1) =
      harperScheduledStrongComparisonFrequency j ^ 2 := by
  unfold harperScheduledStrongComparisonFrequency
  rw [pow_succ, pow_mul]

theorem inv_harperScheduledStrongComparisonFrequency_succ_le
    (j : ℕ) :
    1 / harperScheduledStrongComparisonFrequency (j + 1) ≤
      (1 / 2 : ℝ) *
        (1 / harperScheduledStrongComparisonFrequency j) := by
  let T := harperScheduledStrongComparisonFrequency j
  have hT : 0 < T := harperScheduledStrongComparisonFrequency_pos j
  have htwo : 2 ≤ T :=
    two_le_harperScheduledStrongComparisonFrequency j
  have htwoT : 2 * T ≤ T ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right htwo hT.le
  rw [harperScheduledStrongComparisonFrequency_succ]
  change 1 / T ^ 2 ≤ (1 / 2 : ℝ) * (1 / T)
  have hdenom : 0 < 2 * T := mul_pos (by norm_num) hT
  calc
    1 / T ^ 2 ≤ 1 / (2 * T) := by
      exact one_div_le_one_div_of_le hdenom htwoT
    _ = (1 / 2 : ℝ) * (1 / T) := by field_simp

theorem inv_harperScheduledStrongComparisonFrequency_add_le
    (start k : ℕ) :
    1 / harperScheduledStrongComparisonFrequency (start + k) ≤
      (1 / harperScheduledStrongComparisonFrequency start) *
        (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep :=
        inv_harperScheduledStrongComparisonFrequency_succ_le (start + k)
      rw [show start + (k + 1) = (start + k) + 1 by omega]
      calc
        1 / harperScheduledStrongComparisonFrequency (start + k + 1) ≤
            (1 / 2 : ℝ) *
              (1 / harperScheduledStrongComparisonFrequency (start + k)) :=
          hstep
        _ ≤ (1 / 2 : ℝ) *
              ((1 / harperScheduledStrongComparisonFrequency start) *
                (1 / 2 : ℝ) ^ k) := by gcongr
        _ = (1 / harperScheduledStrongComparisonFrequency start) *
              (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

theorem sum_harperScheduledStrongComparisonBudget_le
    (start n : ℕ) :
    (∑ k ∈ Finset.range n,
        130 / harperScheduledStrongComparisonFrequency (start + k)) ≤
      260 / harperScheduledStrongComparisonFrequency start := by
  have hpoint : ∀ k ∈ Finset.range n,
      130 / harperScheduledStrongComparisonFrequency (start + k) ≤
        (130 / harperScheduledStrongComparisonFrequency start) *
          (1 / 2 : ℝ) ^ k := by
    intro k hk
    have h := inv_harperScheduledStrongComparisonFrequency_add_le start k
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 130)
  calc
    (∑ k ∈ Finset.range n,
        130 / harperScheduledStrongComparisonFrequency (start + k)) ≤
      ∑ k ∈ Finset.range n,
        (130 / harperScheduledStrongComparisonFrequency start) *
          (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hpoint
    _ = (130 / harperScheduledStrongComparisonFrequency start) *
        (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum]
    _ ≤ (130 / harperScheduledStrongComparisonFrequency start) * 2 := by
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le n)
        (div_nonneg (by norm_num)
          (harperScheduledStrongComparisonFrequency_pos start).le)
    _ = 260 / harperScheduledStrongComparisonFrequency start := by ring



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledProduct.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520










end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledUnconditional.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520












theorem harperCenteredLinearBlock_fejerSmoothedCDFIdentity
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ)
    {T : ℝ} (hT : 0 < T) :
    HarperFejerSmoothedCDFIdentity
      (harperCenteredLinearBlockLaw y S t u)
      (harperGaussianBlockLaw y S t u) T := by
  exact harperFejerSmoothedCDFIdentity_of_integrable_id
    (harperCenteredLinearBlockLaw y S t u)
    (harperGaussianBlockLaw y S t u)
    (integrable_id_harperCenteredLinearBlockLaw y S t u)
    (integrable_id_harperGaussianBlockLaw y S t u) hT




theorem harperScheduledStrongFejerSmoothedCDFIdentity
    (y j : ℕ) (t u : ℝ) :
    HarperFejerSmoothedCDFIdentity
      (harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u)
      (harperGaussianBlockLaw y
        (harperScheduledPrimeBlock y j) t u)
      (harperScheduledStrongComparisonFrequency j) := by
  exact harperCenteredLinearBlock_fejerSmoothedCDFIdentity
    y (harperScheduledPrimeBlock y j) t u
      (harperScheduledStrongComparisonFrequency_pos j)








end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledRelativeInterval.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem520











noncomputable def harperScheduledRelativeIntervalWidth (j : ℕ) : ℝ :=
  (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹

theorem harperScheduledRelativeIntervalWidth_pos (j : ℕ) :
    0 < harperScheduledRelativeIntervalWidth j := by
  unfold harperScheduledRelativeIntervalWidth
  positivity

theorem harperScheduledRelativeIntervalWidth_le_one (j : ℕ) :
    harperScheduledRelativeIntervalWidth j ≤ 1 := by
  unfold harperScheduledRelativeIntervalWidth
  rw [inv_le_one₀]
  · norm_cast
    exact one_le_pow₀ (by omega : 1 ≤ j + 1)
  · positivity




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFiniteSlicing.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520














theorem measureReal_biUnion_finset_le_const_mul_of_cellwise
    {Ω ι : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : ℝ) (s : Finset ι) (cell : ι → Set Ω)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) cell)
    (hmeas : ∀ i ∈ s, MeasurableSet (cell i))
    (hcell : ∀ i ∈ s, P.real (cell i) ≤ C * Q.real (cell i)) :
    P.real (⋃ i ∈ s, cell i) ≤
      C * Q.real (⋃ i ∈ s, cell i) := by
  calc
    P.real (⋃ i ∈ s, cell i) ≤
        ∑ i ∈ s, P.real (cell i) :=
      measureReal_biUnion_finset_le s cell
    _ ≤ ∑ i ∈ s, C * Q.real (cell i) :=
      Finset.sum_le_sum hcell
    _ = C * ∑ i ∈ s, Q.real (cell i) := by
      rw [Finset.mul_sum]
    _ = C * Q.real (⋃ i ∈ s, cell i) := by
      rw [measureReal_biUnion_finset hdisj hmeas]



def harperCoordinateIocCell {n : ℕ}
    (a delta : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i ↦ Ioc (a i) (a i + delta i))

@[simp] theorem mem_harperCoordinateIocCell
    {n : ℕ} {a delta omega : Fin n → ℝ} :
    omega ∈ harperCoordinateIocCell a delta ↔
      ∀ i, a i < omega i ∧ omega i ≤ a i + delta i := by
  simp [harperCoordinateIocCell]

theorem measurableSet_harperCoordinateIocCell
    {n : ℕ} (a delta : Fin n → ℝ) :
    MeasurableSet (harperCoordinateIocCell a delta) := by
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc



theorem measureReal_pi_harperCoordinateIocCell
    {n : ℕ} (rho : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (rho i)] (a delta : Fin n → ℝ) :
    (Measure.pi rho).real (harperCoordinateIocCell a delta) =
      ∏ i : Fin n, (rho i).real (Ioc (a i) (a i + delta i)) := by
  rw [Measure.real, harperCoordinateIocCell, Measure.pi_pi,
    ENNReal.toReal_prod]
  rfl



theorem measureReal_pi_coordinateCell_le_prod_mul
    {n : ℕ} (rho nu : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (rho i)] [∀ i, SigmaFinite (nu i)]
    (C a delta : Fin n → ℝ)
    (hcoord : ∀ i,
      (rho i).real (Ioc (a i) (a i + delta i)) ≤
        C i * (nu i).real (Ioc (a i) (a i + delta i))) :
    (Measure.pi rho).real (harperCoordinateIocCell a delta) ≤
      (∏ i, C i) *
        (Measure.pi nu).real (harperCoordinateIocCell a delta) := by
  rw [measureReal_pi_harperCoordinateIocCell,
    measureReal_pi_harperCoordinateIocCell]
  calc
    (∏ i : Fin n, (rho i).real (Ioc (a i) (a i + delta i))) ≤
        ∏ i : Fin n,
          C i * (nu i).real (Ioc (a i) (a i + delta i)) := by
      exact Finset.prod_le_prod₀
        (fun i _hi ↦ measureReal_nonneg) (fun i _hi ↦ hcoord i)
    _ = (∏ i, C i) *
        ∏ i : Fin n, (nu i).real (Ioc (a i) (a i + delta i)) := by
      rw [Finset.prod_mul_distrib]


def harperLatticeIocCell {n : ℕ}
    (delta : Fin n → ℝ) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  harperCoordinateIocCell
    (fun i ↦ (z i : ℝ) * delta i) delta

@[simp] theorem mem_harperLatticeIocCell
    {n : ℕ} {delta : Fin n → ℝ} {z : Fin n → ℤ}
    {omega : Fin n → ℝ} :
    omega ∈ harperLatticeIocCell delta z ↔
      ∀ i, (z i : ℝ) * delta i < omega i ∧
        omega i ≤ (z i : ℝ) * delta i + delta i := by
  simp [harperLatticeIocCell]

theorem measurableSet_harperLatticeIocCell
    {n : ℕ} (delta : Fin n → ℝ) (z : Fin n → ℤ) :
    MeasurableSet (harperLatticeIocCell delta z) :=
  measurableSet_harperCoordinateIocCell _ _




noncomputable def harperLatticeIndex {n : ℕ}
    (delta omega : Fin n → ℝ) : Fin n → ℤ :=
  fun i ↦ ⌈omega i / delta i⌉ - 1

theorem mem_harperLatticeIocCell_harperLatticeIndex
    {n : ℕ} {delta omega : Fin n → ℝ}
    (hdelta : ∀ i, 0 < delta i) :
    omega ∈ harperLatticeIocCell delta
      (harperLatticeIndex delta omega) := by
  rw [mem_harperLatticeIocCell]
  intro i
  let q : ℝ := omega i / delta i
  have hleft : (((⌈q⌉ - 1 : ℤ) : ℝ)) < q := by
    simpa only [Int.cast_sub, Int.cast_one] using
      (Int.le_ceil_iff.mp (le_refl ⌈q⌉))
  have hright : q ≤ ((⌈q⌉ : ℤ) : ℝ) := Int.le_ceil q
  have hmulLeft := mul_lt_mul_of_pos_right hleft (hdelta i)
  have hmulRight := mul_le_mul_of_nonneg_right hright (hdelta i).le
  constructor
  · simpa only [harperLatticeIndex, q, div_mul_cancel₀ _ (hdelta i).ne']
      using hmulLeft
  · simpa only [harperLatticeIndex, q, Int.cast_sub, Int.cast_one,
      sub_mul, one_mul, sub_add_cancel, div_mul_cancel₀ _ (hdelta i).ne']
      using hmulRight


def harperCoordinateBox {n : ℕ} (R : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i ↦ Icc (-R i) (R i))

@[simp] theorem mem_harperCoordinateBox
    {n : ℕ} {R omega : Fin n → ℝ} :
    omega ∈ harperCoordinateBox R ↔ ∀ i, |omega i| ≤ R i := by
  simp only [harperCoordinateBox, Set.mem_pi, mem_univ, forall_const,
    Set.mem_Icc, abs_le, and_comm]

theorem measurableSet_harperCoordinateBox
    {n : ℕ} (R : Fin n → ℝ) :
    MeasurableSet (harperCoordinateBox R) := by
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_Icc



noncomputable def harperLatticeIndexFinset {n : ℕ}
    (delta R : Fin n → ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦
    Finset.Icc (⌈-R i / delta i⌉ - 1) (⌈R i / delta i⌉ - 1)

theorem harperLatticeIndex_mem_finset_of_mem_box
    {n : ℕ} {delta R omega : Fin n → ℝ}
    (hdelta : ∀ i, 0 < delta i) (homega : omega ∈ harperCoordinateBox R) :
    harperLatticeIndex delta omega ∈
      harperLatticeIndexFinset delta R := by
  rw [harperLatticeIndexFinset, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hbox := (mem_harperCoordinateBox.mp homega) i
  have hlow : -R i / delta i ≤ omega i / delta i := by
    exact (div_le_div_iff_of_pos_right (hdelta i)).2 (abs_le.mp hbox).1
  have hupp : omega i / delta i ≤ R i / delta i := by
    exact (div_le_div_iff_of_pos_right (hdelta i)).2 (abs_le.mp hbox).2
  constructor
  · exact sub_le_sub_right (Int.ceil_le_ceil hlow) 1
  · exact sub_le_sub_right (Int.ceil_le_ceil hupp) 1



theorem pairwiseDisjoint_harperLatticeIocCell
    {n : ℕ} {delta : Fin n → ℝ} (hdelta : ∀ i, 0 < delta i) :
    Pairwise (fun z w : Fin n → ℤ ↦
      Disjoint (harperLatticeIocCell delta z)
        (harperLatticeIocCell delta w)) := by
  intro z w hzw
  rw [harperLatticeIocCell, harperLatticeIocCell,
    harperCoordinateIocCell, harperCoordinateIocCell,
    disjoint_univ_pi]
  have hcoord : ∃ i, z i ≠ w i := Function.ne_iff.mp hzw
  obtain ⟨i, hi⟩ := hcoord
  refine ⟨i, ?_⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · apply Set.Ioc_disjoint_Ioc_of_le
    have hint : z i + 1 ≤ w i := by omega
    have hcast : ((z i + 1 : ℤ) : ℝ) ≤ (w i : ℝ) := by
      exact_mod_cast hint
    calc
      (z i : ℝ) * delta i + delta i =
          ((z i + 1 : ℤ) : ℝ) * delta i := by
        push_cast
        ring
      _ ≤ (w i : ℝ) * delta i :=
        mul_le_mul_of_nonneg_right hcast (hdelta i).le
  · apply Disjoint.symm
    apply Set.Ioc_disjoint_Ioc_of_le
    have hint : w i + 1 ≤ z i := by omega
    have hcast : ((w i + 1 : ℤ) : ℝ) ≤ (z i : ℝ) := by
      exact_mod_cast hint
    calc
      (w i : ℝ) * delta i + delta i =
          ((w i + 1 : ℤ) : ℝ) * delta i := by
        push_cast
        ring
      _ ≤ (z i : ℝ) * delta i :=
        mul_le_mul_of_nonneg_right hcast (hdelta i).le


def harperPathPartialSum {n : ℕ} (omega : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i ∈ Finset.Iic k, omega i

theorem harperPathPartialSum_zero
    (n : ℕ) (omega : Fin (n + 1) → ℝ) :
    harperPathPartialSum omega 0 = omega 0 := by
  have hset : Finset.Iic (0 : Fin (n + 1)) = {0} := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_singleton]
    constructor
    · intro hi
      apply Fin.eq_of_val_eq
      exact Nat.eq_zero_of_le_zero hi
    · rintro rfl
      exact le_rfl
  simp [harperPathPartialSum, hset]

theorem harperPathPartialSum_succ
    (n : ℕ) (omega : Fin (n + 1) → ℝ) (k : Fin n) :
    harperPathPartialSum omega k.succ =
      omega 0 + harperPathPartialSum (fun i ↦ omega i.succ) k := by
  have hset : Finset.Iic k.succ =
      insert 0 ((Finset.Iic k).map (Fin.succEmb n)) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  have hzero : (0 : Fin (n + 1)) ∉
      (Finset.Iic k).map (Fin.succEmb n) := by simp
  simp only [harperPathPartialSum, hset, Finset.sum_insert hzero,
    Finset.sum_map]
  congr 2



theorem gaussianWalkTimeBarrierSurvives_of_partialSum_le
    (n : ℕ) (s : ℝ) (b omega : Fin n → ℝ)
    (h : ∀ k, s + harperPathPartialSum omega k ≤ b k) :
    gaussianWalkTimeBarrierSurvives n s b omega := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
      constructor
      · simpa only [harperPathPartialSum_zero, zero_add] using h 0
      · apply ih (s := s + omega 0)
        intro k
        have hk := h k.succ
        rw [harperPathPartialSum_succ] at hk
        simpa only [add_assoc] using hk


def harperPartialSumBarrierSet {n : ℕ}
    (lower upper : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {omega | ∀ k,
    lower k ≤ harperPathPartialSum omega k ∧
      harperPathPartialSum omega k ≤ upper k}

@[simp] theorem mem_harperPartialSumBarrierSet
    {n : ℕ} {lower upper omega : Fin n → ℝ} :
    omega ∈ harperPartialSumBarrierSet lower upper ↔
      ∀ k, lower k ≤ harperPathPartialSum omega k ∧
        harperPathPartialSum omega k ≤ upper k := Iff.rfl


def harperCumulativeCellWidth {n : ℕ}
    (delta : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i ∈ Finset.Iic k, delta i


def harperExpandedPartialSumBarrierSet {n : ℕ}
    (lower upper delta : Fin n → ℝ) : Set (Fin n → ℝ) :=
  harperPartialSumBarrierSet
    (fun k ↦ lower k - harperCumulativeCellWidth delta k)
    (fun k ↦ upper k + harperCumulativeCellWidth delta k)

theorem harperPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet
    {n : ℕ} (lower upper : Fin n → ℝ) :
    harperPartialSumBarrierSet lower upper ⊆
      gaussianWalkTimeBarrierSet n 0 upper := by
  intro omega homega
  apply gaussianWalkTimeBarrierSurvives_of_partialSum_le
  intro k
  simpa only [zero_add] using
    (mem_harperPartialSumBarrierSet.mp homega k).2




theorem harperExpandedPartialSumBarrierSet_subset_gaussianWalkSurvivalSet
    {n : ℕ} {lower upper delta : Fin n → ℝ} {B : ℝ}
    (hB : ∀ k, upper k + harperCumulativeCellWidth delta k ≤ B) :
    harperExpandedPartialSumBarrierSet lower upper delta ⊆
      gaussianWalkSurvivalSet n B := by
  intro omega homega
  have htime : gaussianWalkTimeBarrierSurvives n 0
      (fun k ↦ upper k + harperCumulativeCellWidth delta k) omega :=
    harperPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet
      (fun k ↦ lower k - harperCumulativeCellWidth delta k)
      (fun k ↦ upper k + harperCumulativeCellWidth delta k) homega
  have hflat := gaussianWalkTimeBarrierSurvives_mono n 0 hB htime
  change gaussianWalkSurvives n B omega
  simpa only [sub_zero] using
    (gaussianWalkTimeBarrierSurvives_const_iff n 0 B omega).mp hflat




noncomputable def harperBarrierBoxLatticeSlice {n : ℕ}
    (delta R lower upper : Fin n → ℝ) : Finset (Fin n → ℤ) := by
  classical
  exact (harperLatticeIndexFinset delta R).filter fun z ↦
    ((harperLatticeIocCell delta z ∩
      harperPartialSumBarrierSet lower upper) ∩
        harperCoordinateBox R).Nonempty

theorem mem_harperBarrierBoxLatticeSlice
    {n : ℕ} {delta R lower upper : Fin n → ℝ} {z : Fin n → ℤ} :
    z ∈ harperBarrierBoxLatticeSlice delta R lower upper ↔
      z ∈ harperLatticeIndexFinset delta R ∧
        ((harperLatticeIocCell delta z ∩
          harperPartialSumBarrierSet lower upper) ∩
            harperCoordinateBox R).Nonempty := by
  classical
  simp only [harperBarrierBoxLatticeSlice, Finset.mem_filter]



theorem inter_barrier_box_subset_biUnion_activeLatticeSlice
    {n : ℕ} {delta R lower upper : Fin n → ℝ}
    (hdelta : ∀ i, 0 < delta i) :
    harperPartialSumBarrierSet lower upper ∩ harperCoordinateBox R ⊆
      ⋃ z ∈ harperBarrierBoxLatticeSlice delta R lower upper,
        harperLatticeIocCell delta z := by
  intro omega homega
  rcases homega with ⟨hbarrier, hbox⟩
  let z := harperLatticeIndex delta omega
  have hzcell : omega ∈ harperLatticeIocCell delta z :=
    mem_harperLatticeIocCell_harperLatticeIndex hdelta
  have hzfinite : z ∈ harperLatticeIndexFinset delta R :=
    harperLatticeIndex_mem_finset_of_mem_box hdelta hbox
  have hzactive : z ∈
      harperBarrierBoxLatticeSlice delta R lower upper := by
    rw [mem_harperBarrierBoxLatticeSlice]
    exact ⟨hzfinite, ⟨omega, ⟨hzcell, hbarrier⟩, hbox⟩⟩
  simp only [mem_iUnion]
  exact ⟨z, hzactive, hzcell⟩




theorem abs_latticeCell_lowerCorner_add_one_le_of_mem_activeSlice
    {n : ℕ} {delta R lower upper K : Fin n → ℝ}
    (hdeltaOne : ∀ i, delta i ≤ 1)
    (hRK : ∀ i, R i + 2 ≤ K i)
    {z : Fin n → ℤ}
    (hz : z ∈ harperBarrierBoxLatticeSlice delta R lower upper)
    (i : Fin n) :
    |(z i : ℝ) * delta i| + 1 ≤ K i := by
  obtain ⟨x, ⟨hxcell, _hxbarrier⟩, hxbox⟩ :=
    (mem_harperBarrierBoxLatticeSlice.mp hz).2
  have hcell := (mem_harperLatticeIocCell.mp hxcell) i
  have hbox := (mem_harperCoordinateBox.mp hxbox) i
  let a : ℝ := (z i : ℝ) * delta i
  have hdiffNonneg : 0 ≤ x i - a := by
    dsimp only [a]
    exact sub_nonneg.mpr hcell.1.le
  have hdiffLe : x i - a ≤ delta i := by
    dsimp only [a]
    linarith [hcell.2]
  have habsDiff : |x i - a| ≤ delta i := by
    rw [abs_of_nonneg hdiffNonneg]
    exact hdiffLe
  have ha : |a| ≤ |x i| + |x i - a| := by
    calc
      |a| = |x i - (x i - a)| := by congr 1; ring
      _ ≤ |x i| + |x i - a| := abs_sub _ _
  linarith [ha, habsDiff, hbox, hdeltaOne i, hRK i]

theorem harperCumulativeCellWidth_nonneg
    {n : ℕ} {delta : Fin n → ℝ} (hdelta : ∀ i, 0 ≤ delta i)
    (k : Fin n) :
    0 ≤ harperCumulativeCellWidth delta k := by
  exact Finset.sum_nonneg fun i _hi ↦ hdelta i



theorem abs_sub_le_of_mem_harperCoordinateIocCell
    {n : ℕ} {a delta x y : Fin n → ℝ}
    (hx : x ∈ harperCoordinateIocCell a delta)
    (hy : y ∈ harperCoordinateIocCell a delta) (i : Fin n) :
    |y i - x i| ≤ delta i := by
  have hxi := (mem_harperCoordinateIocCell.mp hx) i
  have hyi := (mem_harperCoordinateIocCell.mp hy) i
  rw [abs_sub_le_iff]
  constructor <;> linarith



theorem abs_harperPathPartialSum_sub_le_of_mem_coordinateCell
    {n : ℕ} {a delta x y : Fin n → ℝ}
    (hx : x ∈ harperCoordinateIocCell a delta)
    (hy : y ∈ harperCoordinateIocCell a delta) (k : Fin n) :
    |harperPathPartialSum y k - harperPathPartialSum x k| ≤
      harperCumulativeCellWidth delta k := by
  calc
    |harperPathPartialSum y k - harperPathPartialSum x k| =
        |∑ i ∈ Finset.Iic k, (y i - x i)| := by
      simp only [harperPathPartialSum, Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ Finset.Iic k, |y i - x i| :=
      Finset.abs_sum_le_sum_abs (fun i ↦ y i - x i) (Finset.Iic k)
    _ ≤ ∑ i ∈ Finset.Iic k, delta i := by
      exact Finset.sum_le_sum fun i _hi ↦
        abs_sub_le_of_mem_harperCoordinateIocCell hx hy i
    _ = harperCumulativeCellWidth delta k := rfl



theorem harperCoordinateIocCell_subset_expandedBarrier_of_intersects
    {n : ℕ} {a delta lower upper : Fin n → ℝ}
    (hintersects :
      (harperCoordinateIocCell a delta ∩
        harperPartialSumBarrierSet lower upper).Nonempty) :
    harperCoordinateIocCell a delta ⊆
      harperExpandedPartialSumBarrierSet lower upper delta := by
  obtain ⟨x, hxcell, hxbarrier⟩ := hintersects
  intro y hycell
  change ∀ k,
    lower k - harperCumulativeCellWidth delta k ≤
        harperPathPartialSum y k ∧
      harperPathPartialSum y k ≤
        upper k + harperCumulativeCellWidth delta k
  intro k
  have hclose :=
    abs_harperPathPartialSum_sub_le_of_mem_coordinateCell
      hxcell hycell k
  have hdiff := (abs_le.mp hclose)
  have hxbar := (mem_harperPartialSumBarrierSet.mp hxbarrier) k
  constructor <;> linarith


theorem harperLatticeIocCell_subset_expandedBarrier_of_intersects
    {n : ℕ} {delta : Fin n → ℝ} {z : Fin n → ℤ}
    {lower upper : Fin n → ℝ}
    (hintersects :
      (harperLatticeIocCell delta z ∩
        harperPartialSumBarrierSet lower upper).Nonempty) :
    harperLatticeIocCell delta z ⊆
      harperExpandedPartialSumBarrierSet lower upper delta := by
  exact harperCoordinateIocCell_subset_expandedBarrier_of_intersects
    hintersects



theorem biUnion_harperLatticeIocCell_subset_expandedBarrier
    {n : ℕ} (s : Finset (Fin n → ℤ))
    {delta lower upper : Fin n → ℝ}
    (hintersects : ∀ z ∈ s,
      (harperLatticeIocCell delta z ∩
        harperPartialSumBarrierSet lower upper).Nonempty) :
    (⋃ z ∈ s, harperLatticeIocCell delta z) ⊆
      harperExpandedPartialSumBarrierSet lower upper delta := by
  intro omega homega
  simp only [mem_iUnion] at homega
  obtain ⟨z, hz, hzcell⟩ := homega
  exact harperLatticeIocCell_subset_expandedBarrier_of_intersects
    (hintersects z hz) hzcell

theorem harperLatticeIocCell_intersects_barrier_of_mem_activeSlice
    {n : ℕ} {delta R lower upper : Fin n → ℝ} {z : Fin n → ℤ}
    (hz : z ∈ harperBarrierBoxLatticeSlice delta R lower upper) :
    (harperLatticeIocCell delta z ∩
      harperPartialSumBarrierSet lower upper).Nonempty := by
  obtain ⟨x, ⟨hxcell, hxbarrier⟩, _hxbox⟩ :=
    (mem_harperBarrierBoxLatticeSlice.mp hz).2
  exact ⟨x, hxcell, hxbarrier⟩


theorem biUnion_activeLatticeSlice_subset_expandedBarrier
    {n : ℕ} {delta R lower upper : Fin n → ℝ} :
    (⋃ z ∈ harperBarrierBoxLatticeSlice delta R lower upper,
      harperLatticeIocCell delta z) ⊆
        harperExpandedPartialSumBarrierSet lower upper delta := by
  apply biUnion_harperLatticeIocCell_subset_expandedBarrier
  intro z hz
  exact harperLatticeIocCell_intersects_barrier_of_mem_activeSlice hz




theorem measureReal_biUnion_harperLatticeIocCell_le_expandedBarrier
    {n : ℕ} (P Q : Measure (Fin n → ℝ))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : ℝ) (hC : 0 ≤ C) (s : Finset (Fin n → ℤ))
    {delta lower upper : Fin n → ℝ}
    (hdelta : ∀ i, 0 < delta i)
    (hintersects : ∀ z ∈ s,
      (harperLatticeIocCell delta z ∩
        harperPartialSumBarrierSet lower upper).Nonempty)
    (hcell : ∀ z ∈ s,
      P.real (harperLatticeIocCell delta z) ≤
        C * Q.real (harperLatticeIocCell delta z)) :
    P.real (⋃ z ∈ s, harperLatticeIocCell delta z) ≤
      C * Q.real
        (harperExpandedPartialSumBarrierSet lower upper delta) := by
  have hdisj : Set.PairwiseDisjoint (↑s : Set (Fin n → ℤ))
      (harperLatticeIocCell delta) := by
    intro z _hz w _hw hzw
    exact pairwiseDisjoint_harperLatticeIocCell hdelta hzw
  have hslice := measureReal_biUnion_finset_le_const_mul_of_cellwise
    P Q C s (harperLatticeIocCell delta) hdisj
      (fun z _hz ↦ measurableSet_harperLatticeIocCell delta z) hcell
  have hsubset :=
    biUnion_harperLatticeIocCell_subset_expandedBarrier s hintersects
  exact hslice.trans
    (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) hC)




theorem measureReal_inter_barrier_box_le_expandedBarrier
    {n : ℕ} (P Q : Measure (Fin n → ℝ))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : ℝ) (hC : 0 ≤ C)
    {delta R lower upper : Fin n → ℝ}
    (hdelta : ∀ i, 0 < delta i)
    (hcell : ∀ z ∈ harperBarrierBoxLatticeSlice delta R lower upper,
      P.real (harperLatticeIocCell delta z) ≤
        C * Q.real (harperLatticeIocCell delta z)) :
    P.real (harperPartialSumBarrierSet lower upper ∩
        harperCoordinateBox R) ≤
      C * Q.real
        (harperExpandedPartialSumBarrierSet lower upper delta) := by
  have hcover := inter_barrier_box_subset_biUnion_activeLatticeSlice
    (delta := delta) (R := R) (lower := lower) (upper := upper) hdelta
  exact (measureReal_mono hcover (measure_ne_top P _)).trans
    (measureReal_biUnion_harperLatticeIocCell_le_expandedBarrier
      P Q C hC (harperBarrierBoxLatticeSlice delta R lower upper)
      hdelta
      (fun z hz ↦
        harperLatticeIocCell_intersects_barrier_of_mem_activeSlice hz)
      hcell)






noncomputable def harperScheduledRelativeCellWidth
    (start n : ℕ) : Fin n → ℝ :=
  fun i ↦ harperScheduledRelativeIntervalWidth (start + (i : ℕ))

noncomputable def harperScheduledModerateThreshold
    (start n : ℕ) : Fin n → ℝ :=
  fun i ↦ (1 / 4 : ℝ) *
    Real.sqrt (((2 ^ (start + (i : ℕ)) : ℕ) : ℝ))



noncomputable def harperScheduledModerateRadius
    (start n : ℕ) : Fin n → ℝ :=
  fun i ↦ harperScheduledModerateThreshold start n i - 2

theorem harperScheduledRelativeCellWidth_pos
    (start n : ℕ) (i : Fin n) :
    0 < harperScheduledRelativeCellWidth start n i :=
  harperScheduledRelativeIntervalWidth_pos _

theorem harperScheduledRelativeCellWidth_le_one
    (start n : ℕ) (i : Fin n) :
    harperScheduledRelativeCellWidth start n i ≤ 1 :=
  harperScheduledRelativeIntervalWidth_le_one _

theorem abs_scheduledLatticeCell_lowerCorner_add_one_le_of_mem_activeSlice
    {start n : ℕ} {lower upper : Fin n → ℝ} {z : Fin n → ℤ}
    (hz : z ∈ harperBarrierBoxLatticeSlice
      (harperScheduledRelativeCellWidth start n)
      (harperScheduledModerateRadius start n) lower upper)
    (i : Fin n) :
    |(z i : ℝ) * harperScheduledRelativeCellWidth start n i| + 1 ≤
      harperScheduledModerateThreshold start n i := by
  apply abs_latticeCell_lowerCorner_add_one_le_of_mem_activeSlice
    (delta := harperScheduledRelativeCellWidth start n)
    (R := harperScheduledModerateRadius start n)
    (lower := lower) (upper := upper)
    (K := harperScheduledModerateThreshold start n)
  · exact harperScheduledRelativeCellWidth_le_one start n
  · intro k
    unfold harperScheduledModerateRadius
    linarith
  · exact hz



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFairEulerProduct.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520












noncomputable def harperFairCubeLaw (y : Nat) :
    Measure (HarperPrimeCube y) :=
  Measure.pi (fun _ : HarperPrimeIndex y => coin)

instance harperFairCubeLaw_isProbabilityMeasure (y : Nat) :
    IsProbabilityMeasure (harperFairCubeLaw y) := by
  unfold harperFairCubeLaw
  infer_instance



theorem integral_prod_harperFairCubeLaw
    (y : Nat) (g : HarperPrimeIndex y -> Bool -> Real) :
    (integral (harperFairCubeLaw y) fun eta =>
        ∏ p : HarperPrimeIndex y, g p (eta p)) =
      ∏ p : HarperPrimeIndex y, integral coin (g p) := by
  let X : HarperPrimeIndex y -> HarperPrimeCube y -> Real :=
    fun p eta => g p (eta p)
  have hbase : iIndepFun
      (fun p : HarperPrimeIndex y =>
        fun eta : HarperPrimeCube y => eta p)
      (harperFairCubeLaw y) := by
    unfold harperFairCubeLaw
    exact iIndepFun_pi
      (X := fun _ : HarperPrimeIndex y => id)
      (fun _ => aemeasurable_id)
  have hX : iIndepFun X (harperFairCubeLaw y) := by
    have hcomp := hbase.comp g (fun _ => measurable_of_finite _)
    exact hcomp
  have hprod := hX.integral_fun_prod_eq_prod_integral
    (fun p => (measurable_of_finite (X p)).aestronglyMeasurable)
  calc
    (integral (harperFairCubeLaw y) fun eta =>
        ∏ p : HarperPrimeIndex y, g p (eta p)) =
        ∏ p : HarperPrimeIndex y,
          integral (harperFairCubeLaw y) (fun eta => g p (eta p)) := by
      simpa only [X] using hprod
    _ = ∏ p : HarperPrimeIndex y, integral coin (g p) := by
      apply Finset.prod_congr rfl
      intro p _hp
      have hmp : MeasurePreserving
          (fun eta : HarperPrimeCube y => eta p)
          (harperFairCubeLaw y) coin := by
        unfold harperFairCubeLaw
        exact measurePreserving_eval
          (fun _ : HarperPrimeIndex y => coin) p
      calc
        integral (harperFairCubeLaw y) (fun eta => g p (eta p)) =
            integral (Measure.map
              (fun eta : HarperPrimeCube y => eta p)
              (harperFairCubeLaw y)) (g p) := by
          symm
          exact integral_map hmp.measurable.aemeasurable
            (measurable_of_finite (g p)).aestronglyMeasurable
        _ = integral coin (g p) := by rw [hmp.map_eq]

theorem integral_coin_harperCoordinateFactor
    (p : Nat) (u : Real) :
    integral coin (harperCoordinateFactor p u) =
      1 + (p : Real)⁻¹ := by
  rw [integral_coin_bool, harperCoordinateFactor_false_add_true]
  ring



noncomputable def harperVaryingEulerEnergy
    (y : Nat) (S : Finset (HarperPrimeIndex y))
    (u : HarperPrimeIndex y -> Real) (eta : HarperPrimeCube y) : Real :=
  ∏ p ∈ S, harperCoordinateFactor p.1 (u p) (eta p)



theorem integral_harperVaryingEulerEnergy
    (y : Nat) (S : Finset (HarperPrimeIndex y))
    (u : HarperPrimeIndex y -> Real) :
    integral (harperFairCubeLaw y)
        (harperVaryingEulerEnergy y S u) =
      ∏ p ∈ S, (1 + (p.1 : Real)⁻¹) := by
  let g : HarperPrimeIndex y -> Bool -> Real := fun p b =>
    if p ∈ S then harperCoordinateFactor p.1 (u p) b else 1
  have hfactor := integral_prod_harperFairCubeLaw y g
  have hleft : (fun eta => ∏ p : HarperPrimeIndex y, g p (eta p)) =
      harperVaryingEulerEnergy y S u := by
    funext eta
    simp only [g, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have hright : (∏ p : HarperPrimeIndex y, integral coin (g p)) =
      ∏ p ∈ S, (1 + (p.1 : Real)⁻¹) := by
    calc
      (∏ p : HarperPrimeIndex y, integral coin (g p)) =
          ∏ p : HarperPrimeIndex y,
            if p ∈ S then 1 + (p.1 : Real)⁻¹ else 1 := by
        apply Finset.prod_congr rfl
        intro p _hp
        by_cases hpS : p ∈ S
        · simp only [g, if_pos hpS]
          exact integral_coin_harperCoordinateFactor p.1 (u p)
        · simp only [g, if_neg hpS]
          rw [integral_coin_bool]
          norm_num
      _ = ∏ p ∈ S, (1 + (p.1 : Real)⁻¹) :=
        Fintype.prod_ite_mem S _
  rw [hleft, hright] at hfactor
  exact hfactor



noncomputable def harperScheduledPrimeHeight
    (y start n : Nat) (u : Fin n -> Real)
    (p : HarperPrimeIndex y) : Real :=
  if h : ∃ i : Fin n,
      p ∈ harperScheduledPrimeBlock y (start + (i : Nat)) then
    u (Classical.choose h)
  else 0

theorem harperScheduledPrimeHeight_eq
    (y start n : Nat) (u : Fin n -> Real) (i : Fin n)
    {p : HarperPrimeIndex y}
    (hp : p ∈ harperScheduledPrimeBlock y (start + (i : Nat))) :
    harperScheduledPrimeHeight y start n u p = u i := by
  unfold harperScheduledPrimeHeight
  let h : ∃ k : Fin n,
      p ∈ harperScheduledPrimeBlock y (start + (k : Nat)) := ⟨i, hp⟩
  rw [dif_pos h]
  let k : Fin n := Classical.choose h
  have hk : p ∈ harperScheduledPrimeBlock y (start + (k : Nat)) :=
    Classical.choose_spec h
  have hki : k = i := by
    by_contra hne
    have hblocks := disjoint_harperScheduledPrimeBlock y
      (show start + (k : Nat) ≠ start + (i : Nat) by
        intro heq
        apply hne
        apply Fin.ext
        omega)
    exact (Finset.disjoint_left.mp hblocks hk hp)
  exact congrArg u hki


noncomputable def harperScheduledVaryingEulerEnergy
    (y start n : Nat) (u : Fin n -> Real)
    (eta : HarperPrimeCube y) : Real :=
  ∏ i : Fin n, ∏ p ∈ harperScheduledPrimeBlock y (start + (i : Nat)),
    harperCoordinateFactor p.1 (u i) (eta p)

theorem harperScheduledVaryingEulerEnergy_nonneg
    (y start n : Nat) (u : Fin n -> Real) (eta : HarperPrimeCube y) :
    0 <= harperScheduledVaryingEulerEnergy y start n u eta := by
  unfold harperScheduledVaryingEulerEnergy
  exact Finset.prod_nonneg fun i _hi =>
    Finset.prod_nonneg fun p _hp =>
      harperCoordinateFactor_nonneg p.1 (u i) (eta p)

theorem harperScheduledVaryingEulerEnergy_eq_rangeFrom
    (y start n : Nat) (u : Fin n -> Real) (eta : HarperPrimeCube y) :
    harperScheduledVaryingEulerEnergy y start n u eta =
      harperVaryingEulerEnergy y
        (harperScheduledPrimeRangeFrom y start n)
        (harperScheduledPrimeHeight y start n u) eta := by
  unfold harperScheduledVaryingEulerEnergy harperVaryingEulerEnergy
    harperScheduledPrimeRangeFrom
  rw [Finset.prod_biUnion
    (pairwiseDisjoint_harperScheduledPrimeBlock_add y start n)]
  rw [Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro p hp
  rw [harperScheduledPrimeHeight_eq y start n u
    ⟨i, by simp⟩ hp]


theorem integral_harperScheduledVaryingEulerEnergy
    (y start n : Nat) (u : Fin n -> Real) :
    integral (harperFairCubeLaw y)
        (harperScheduledVaryingEulerEnergy y start n u) =
      ∏ p ∈ harperScheduledPrimeRangeFrom y start n,
        (1 + (p.1 : Real)⁻¹) := by
  apply Eq.trans _ (integral_harperVaryingEulerEnergy y
    (harperScheduledPrimeRangeFrom y start n)
    (harperScheduledPrimeHeight y start n u))
  apply integral_congr_ae
  exact ae_of_all (harperFairCubeLaw y) fun eta =>
    harperScheduledVaryingEulerEnergy_eq_rangeFrom y start n u eta


theorem harperFairCubeLaw_real_scheduledVaryingEulerEnergy_ge_le
    (y start n : Nat) (u : Fin n -> Real) {T : Real} (hT : 0 < T) :
    (harperFairCubeLaw y).real
        {eta | T <= harperScheduledVaryingEulerEnergy y start n u eta} <=
      (∏ p ∈ harperScheduledPrimeRangeFrom y start n,
        (1 + (p.1 : Real)⁻¹)) / T := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := harperFairCubeLaw y)
    (ae_of_all _ fun eta =>
      harperScheduledVaryingEulerEnergy_nonneg y start n u eta)
    (Integrable.of_finite : Integrable
      (harperScheduledVaryingEulerEnergy y start n u)
      (harperFairCubeLaw y)) T
  rw [integral_harperScheduledVaryingEulerEnergy] at hmarkov
  exact (le_div_iff₀ hT).2 (by simpa [mul_comm] using hmarkov)


end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledRelativeProduct.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem520











private theorem eventually_const_mul_pow_le_exp_quarter_nat_product
    (A : ℝ) (d : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      A * (j : ℝ) ^ d ≤ Real.exp ((j : ℝ) / 4) := by
  have ht : Tendsto
      (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x) / x ^ (d : ℝ))
      atTop atTop :=
    tendsto_exp_mul_div_rpow_atTop (d : ℝ) (1 / 4 : ℝ) (by norm_num)
  have htNat := ht.comp tendsto_natCast_atTop_atTop
  filter_upwards [htNat.eventually (eventually_ge_atTop A),
      eventually_ge_atTop (1 : ℕ)] with j hj hjOne
  have hjPos : (0 : ℝ) < j := by positivity
  have hden : 0 < (j : ℝ) ^ d := by positivity
  change A ≤ Real.exp ((1 / 4 : ℝ) * (j : ℝ)) /
    (j : ℝ) ^ (d : ℝ) at hj
  rw [Real.rpow_natCast] at hj
  rw [le_div_iff₀ hden] at hj
  calc
    A * (j : ℝ) ^ d ≤ Real.exp ((1 / 4 : ℝ) * (j : ℝ)) := hj
    _ = Real.exp ((j : ℝ) / 4) := by
      congr 1
      ring



theorem eventually_harperScheduledStrongBudget_le_width_mul_relativeGaussianMass :
    ∀ᶠ j : ℕ in atTop, ∀ a : ℝ,
      |a| + 1 ≤ (1 / 4 : ℝ) * Real.sqrt (((2 ^ j : ℕ) : ℝ)) →
        260 / harperScheduledStrongComparisonFrequency j ≤
          harperScheduledRelativeIntervalWidth j *
            ((harperScheduledRelativeIntervalWidth j / 2) *
              Real.exp (-2 * (|a| + 1) ^ 2)) := by
  have hpoly :=
    eventually_const_mul_pow_le_exp_quarter_nat_product (8320 : ℝ) 4
  filter_upwards [hpoly, eventually_ge_atTop (1 : ℕ)] with j hpolyJ hjOne
  intro a ha
  let n : ℝ := ((2 ^ j : ℕ) : ℝ)
  let D : ℝ := (((j + 1 : ℕ) : ℝ) ^ 2)
  let q : ℝ := 2 * (|a| + 1) ^ 2
  let T : ℝ := harperScheduledStrongComparisonFrequency j
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  have hnPos : 0 < n := by dsimp [n]; positivity
  have hDPos : 0 < D := by dsimp [D]; positivity
  have hTPos : 0 < T := by
    dsimp [T]
    exact harperScheduledStrongComparisonFrequency_pos j
  have hjCast : ((j : ℝ) + 1) ≤ 2 * (j : ℝ) := by
    exact_mod_cast (show j + 1 ≤ 2 * j by omega)
  have hpoly' : 520 * D ^ 2 ≤ Real.exp ((j : ℝ) / 4) := by
    calc
      520 * D ^ 2 = 520 * (((j : ℝ) + 1) ^ 4) := by
        dsimp [D]
        push_cast
        ring
      _ ≤ 520 * (2 * (j : ℝ)) ^ 4 := by gcongr
      _ = 8320 * (j : ℝ) ^ 4 := by ring
      _ ≤ Real.exp ((j : ℝ) / 4) := hpolyJ
  have hjnNat : j ≤ 2 ^ j := (Nat.lt_two_pow_self (n := j)).le
  have hjn : (j : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hjnNat
  have hpolyN : 520 * D ^ 2 ≤ Real.exp (n / 4) :=
    hpoly'.trans (Real.exp_le_exp.mpr (by linarith))
  have hsqrtSq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0
  have haNonneg : 0 ≤ |a| + 1 := by positivity
  have hrightNonneg : 0 ≤ (1 / 4 : ℝ) * Real.sqrt n := by positivity
  have haSq : (|a| + 1) ^ 2 ≤
      ((1 / 4 : ℝ) * Real.sqrt n) ^ 2 :=
    (sq_le_sq₀ haNonneg hrightNonneg).2 (by simpa only [n] using ha)
  have hq : q ≤ n / 8 := by
    dsimp [q]
    nlinarith
  have hexpQ : Real.exp q ≤ Real.exp (n / 8) :=
    Real.exp_le_exp.mpr hq
  have hlog : (3 / 8 : ℝ) ≤ Real.log 2 := by
    exact le_of_lt ((by norm_num : (3 / 8 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9)
  have hTexp : Real.exp (Real.log 2 * n) = T := by
    dsimp [n, T, harperScheduledStrongComparisonFrequency]
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hcross : 520 * D ^ 2 * Real.exp q ≤ T := by
    calc
      520 * D ^ 2 * Real.exp q ≤
          Real.exp (n / 4) * Real.exp q := by gcongr
      _ ≤ Real.exp (n / 4) * Real.exp (n / 8) := by gcongr
      _ = Real.exp ((3 / 8 : ℝ) * n) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (Real.log 2 * n) := by
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog hn0)
      _ = T := hTexp
  have hdenPos : 0 < 2 * D ^ 2 * Real.exp q := by positivity
  have hdiv : 260 / T ≤ 1 / (2 * D ^ 2 * Real.exp q) := by
    apply (div_le_div_iff₀ hTPos hdenPos).2
    convert hcross using 1 <;> ring
  calc
    260 / harperScheduledStrongComparisonFrequency j = 260 / T := rfl
    _ ≤ 1 / (2 * D ^ 2 * Real.exp q) := hdiv
    _ = harperScheduledRelativeIntervalWidth j *
        ((harperScheduledRelativeIntervalWidth j / 2) *
          Real.exp (-2 * (|a| + 1) ^ 2)) := by
      dsimp only [harperScheduledRelativeIntervalWidth, D, q]
      rw [show -2 * (|a| + 1) ^ 2 = -(2 * (|a| + 1) ^ 2) by ring,
        Real.exp_neg]
      field_simp [Real.exp_ne_zero]


theorem sum_range_harperScheduledRelativeIntervalWidth_le_two (n : ℕ) :
    (∑ j ∈ Finset.range n, harperScheduledRelativeIntervalWidth j) ≤ 2 := by
  have hstrong : ∀ m : ℕ, m ≠ 0 →
      (∑ j ∈ Finset.range m,
        harperScheduledRelativeIntervalWidth j) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => exact (hm rfl).elim
    | succ m ih =>
        by_cases hm0 : m = 0
        · subst m
          norm_num [harperScheduledRelativeIntervalWidth]
        · have ihm := ih hm0
          rw [Finset.sum_range_succ]
          have hmpos : (0 : ℝ) < m := by positivity
          have hsuccpos : (0 : ℝ) < m + 1 := by positivity
          have hcell : harperScheduledRelativeIntervalWidth m ≤
              1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            unfold harperScheduledRelativeIntervalWidth
            push_cast
            calc
              (((m : ℝ) + 1) ^ 2)⁻¹ ≤
                  ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
                simpa only [one_div] using
                  one_div_le_one_div_of_le (mul_pos hmpos hsuccpos)
                    (by nlinarith)
              _ = 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
                field_simp
                ring
          calc
            (∑ j ∈ Finset.range m,
                harperScheduledRelativeIntervalWidth j) +
                  harperScheduledRelativeIntervalWidth m ≤
                (2 - 1 / (m : ℝ)) +
                  (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
              (add_le_add) ihm hcell
            _ = 2 - 1 / (((m + 1 : ℕ) : ℝ)) := by ring
  by_cases hn : n = 0
  · subst n
    simp
  exact (hstrong n hn).trans (sub_le_self _ (by positivity))

theorem sum_fin_harperScheduledRelativeIntervalWidth_le_two
    (start n : ℕ) :
    (∑ i : Fin n, harperScheduledRelativeIntervalWidth (start + (i : ℕ))) ≤ 2 := by
  have hsplit := Finset.sum_range_add harperScheduledRelativeIntervalWidth start n
  have hfirst : 0 ≤ ∑ j ∈ Finset.range start,
      harperScheduledRelativeIntervalWidth j :=
    Finset.sum_nonneg fun j _ ↦ (harperScheduledRelativeIntervalWidth_pos j).le
  calc
    (∑ i : Fin n,
        harperScheduledRelativeIntervalWidth (start + (i : ℕ))) =
        ∑ i ∈ Finset.range n,
          harperScheduledRelativeIntervalWidth (start + i) :=
      Fin.sum_univ_eq_sum_range
        (fun i ↦ harperScheduledRelativeIntervalWidth (start + i)) n
    _ ≤ (∑ j ∈ Finset.range start,
          harperScheduledRelativeIntervalWidth j) +
          ∑ i ∈ Finset.range n,
            harperScheduledRelativeIntervalWidth (start + i) :=
      le_add_of_nonneg_left hfirst
    _ = ∑ j ∈ Finset.range (start + n),
        harperScheduledRelativeIntervalWidth j := hsplit.symm
    _ ≤ 2 := sum_range_harperScheduledRelativeIntervalWidth_le_two _



theorem prod_one_add_harperScheduledRelativeIntervalWidth_le_exp_two
    (start n : ℕ) :
    (∏ i : Fin n,
      (1 + harperScheduledRelativeIntervalWidth (start + (i : ℕ)))) ≤
        Real.exp 2 := by
  calc
    (∏ i : Fin n,
        (1 + harperScheduledRelativeIntervalWidth (start + (i : ℕ)))) ≤
        ∏ i : Fin n,
          Real.exp (harperScheduledRelativeIntervalWidth (start + (i : ℕ))) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact add_nonneg zero_le_one
          (harperScheduledRelativeIntervalWidth_pos
            (start + (i : ℕ))).le
      · intro i hi
        simpa only [add_comm] using
          Real.add_one_le_exp
            (harperScheduledRelativeIntervalWidth (start + (i : ℕ)))
    _ = Real.exp (∑ i : Fin n,
        harperScheduledRelativeIntervalWidth (start + (i : ℕ))) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr
      (sum_fin_harperScheduledRelativeIntervalWidth_le_two start n)


end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledGaussianSlicing.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem520

theorem harperCumulativeScheduledRelativeCellWidth_le_two
    (start n : ℕ) (k : Fin n) :
    harperCumulativeCellWidth (harperScheduledRelativeCellWidth start n) k ≤ 2 := by
  let e : Fin n ↪ ℕ :=
    ⟨fun i ↦ start + i.val + 1, by
      intro i j hij
      change start + i.val + 1 = start + j.val + 1 at hij
      apply Fin.ext
      change i.val = j.val
      omega⟩
  have hsum : harperCumulativeCellWidth
      (harperScheduledRelativeCellWidth start n) k =
        ∑ m ∈ (Finset.Iic k).map e, (((m : ℕ) : ℝ) ^ 2)⁻¹ := by
    unfold harperCumulativeCellWidth harperScheduledRelativeCellWidth
    rw [Finset.sum_map]
    rfl
  have hsubset : (Finset.Iic k).map e ⊆
      Finset.Ioo 0 (start + k.val + 2) := by
    intro m hm
    rw [Finset.mem_map] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [Finset.mem_Ioo]
    dsimp only [e]
    have hikFin : i ≤ k := by
      simpa only [Finset.mem_Iic] using hi
    have hik : i.val ≤ k.val := hikFin
    change 0 < start + i.val + 1 ∧
      start + i.val + 1 < start + k.val + 2
    constructor <;> omega
  rw [hsum]
  calc
    (∑ m ∈ (Finset.Iic k).map e, (((m : ℕ) : ℝ) ^ 2)⁻¹) ≤
        ∑ m ∈ Finset.Ioo 0 (start + k.val + 2),
          (((m : ℕ) : ℝ) ^ 2)⁻¹ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun m _hm _hnot ↦ by positivity)
    _ ≤ 2 := by
      have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (start + k.val + 2)
      norm_num at h
      exact h

theorem harperExpandedPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet
    {n : ℕ} (lower upper delta : Fin n → ℝ) :
    harperExpandedPartialSumBarrierSet lower upper delta ⊆
      gaussianWalkTimeBarrierSet n 0
        (fun k ↦ upper k + harperCumulativeCellWidth delta k) := by
  exact harperPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet
    (fun k ↦ lower k - harperCumulativeCellWidth delta k)
    (fun k ↦ upper k + harperCumulativeCellWidth delta k)

theorem harperExpandedLogBarrierSet_subset_gaussianWalkTimeBarrierSet
    {n : ℕ} (lower delta : Fin n → ℝ) (x c A : ℝ)
    (hwidth : ∀ k, harperCumulativeCellWidth delta k ≤ A) :
    harperExpandedPartialSumBarrierSet lower
        (fun k ↦ x + c * Real.log ((k.val + 2 : ℕ) : ℝ)) delta ⊆
      gaussianWalkTimeBarrierSet n 0
        (fun k ↦ x + A + c * Real.log ((k.val + 2 : ℕ) : ℝ)) := by
  refine (harperExpandedPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet lower
    (fun k ↦ x + c * Real.log ((k.val + 2 : ℕ) : ℝ)) delta).trans ?_
  intro omega homega
  exact gaussianWalkTimeBarrierSurvives_mono n 0
    (fun k ↦ by
      have := hwidth k
      linarith)
    homega


noncomputable def harperNormalizedReverseLogBarrier
    (n : ℕ) (x c : ℝ) (i : Fin n) : ℝ :=
  x + c * Real.log
    (((n + 1 - i.val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))

theorem harperNormalizedReverseLogBarrier_le
    (n : ℕ) (x : ℝ) {c : ℝ} (hc : 0 ≤ c) (i : Fin n) :
    harperNormalizedReverseLogBarrier n x c i ≤ x := by
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnum : (0 : ℝ) ≤ ((n + 1 - i.val : ℕ) : ℝ) := by positivity
  have hnumle : ((n + 1 - i.val : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (n + 1) i.val
  have hratio0 : 0 ≤
      ((n + 1 - i.val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    div_nonneg hnum hden.le
  have hratio1 :
      ((n + 1 - i.val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden).2 hnumle
  have hlog := Real.log_nonpos hratio0 hratio1
  unfold harperNormalizedReverseLogBarrier
  nlinarith



end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperGlobalSlicing.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem520












theorem iUnion_harperCoordinateBox_natCast_eq_univ (n : ℕ) :
    (⋃ m : ℕ, harperCoordinateBox (fun _ : Fin n ↦ (m : ℝ))) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro omega
  obtain ⟨m, hm⟩ := exists_nat_ge (∑ i : Fin n, |omega i|)
  rw [Set.mem_iUnion]
  refine ⟨m, mem_harperCoordinateBox.mpr (fun i ↦ ?_)⟩
  exact (Finset.single_le_sum (fun j _hj ↦ abs_nonneg (omega j))
    (Finset.mem_univ i)).trans hm



theorem iUnion_inter_harperCoordinateBox_natCast_eq
    {n : ℕ} (s : Set (Fin n → ℝ)) :
    (⋃ m : ℕ, s ∩ harperCoordinateBox (fun _ : Fin n ↦ (m : ℝ))) = s := by
  rw [← Set.inter_iUnion, iUnion_harperCoordinateBox_natCast_eq_univ,
    Set.inter_univ]




theorem measureReal_barrier_le_expandedBarrier_of_latticeCell
    {n : ℕ} (P Q : Measure (Fin n → ℝ))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : ℝ) (hC : 0 ≤ C)
    {delta lower upper : Fin n → ℝ}
    (hdelta : ∀ i, 0 < delta i)
    (hcell : ∀ z : Fin n → ℤ,
      P.real (harperLatticeIocCell delta z) ≤
        C * Q.real (harperLatticeIocCell delta z)) :
    P.real (harperPartialSumBarrierSet lower upper) ≤
      C * Q.real
        (harperExpandedPartialSumBarrierSet lower upper delta) := by
  let s : ℕ → Set (Fin n → ℝ) := fun m ↦
    harperPartialSumBarrierSet lower upper ∩
      harperCoordinateBox (fun _ : Fin n ↦ (m : ℝ))
  have hsMono : Monotone s := by
    intro a b hab omega homega
    refine ⟨homega.1, mem_harperCoordinateBox.mpr (fun i ↦ ?_)⟩
    exact (mem_harperCoordinateBox.mp homega.2 i).trans (by exact_mod_cast hab)
  have hsUnion : (⋃ m : ℕ, s m) =
      harperPartialSumBarrierSet lower upper := by
    simpa only [s] using
      iUnion_inter_harperCoordinateBox_natCast_eq
        (harperPartialSumBarrierSet lower upper)
  have hmeasure : Tendsto (fun m ↦ P (s m)) atTop
      (nhds (P (harperPartialSumBarrierSet lower upper))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hsMono
    rw [hsUnion] at ht
    exact ht
  have hreal : Tendsto (fun m ↦ P.real (s m)) atTop
      (nhds (P.real (harperPartialSumBarrierSet lower upper))) := by
    exact (ENNReal.tendsto_toReal
      (measure_ne_top P (harperPartialSumBarrierSet lower upper))).comp hmeasure
  apply le_of_tendsto hreal
  filter_upwards [] with m
  exact measureReal_inter_barrier_box_le_expandedBarrier
    P Q C hC hdelta (fun z _hz ↦ hcell z)

end Problem520
end Erdos

end
