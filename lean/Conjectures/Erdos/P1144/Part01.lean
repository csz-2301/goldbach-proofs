import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Algebra.Notation.Support
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Int.ModEq
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.
-- Upstream license at https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/LICENSE
-- Upstream notices at https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/THIRD_PARTY_NOTICES.md

-- Adapted from Erdos/Problem520/External/PNT/ZetaConj.lean.
section

open scoped Complex ComplexConjugate




theorem deriv_conj_conj' (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z ↦ conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp


theorem conj_riemannZeta_conj (s : ℂ) : conj (riemannZeta (conj s)) = riemannZeta s := by
  rw [riemannZeta_conj, Complex.conj_conj]

theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  simp [← deriv_conj_conj', conj_riemannZeta_conj]

theorem logDerivZeta_conj (s : ℂ) :
    (deriv riemannZeta / riemannZeta) (conj s) = conj ((deriv riemannZeta / riemannZeta) s) := by
  simp [deriv_riemannZeta_conj, riemannZeta_conj]

theorem logDerivZeta_conj' (s : ℂ) :
    (logDeriv riemannZeta) (conj s) = conj (logDeriv riemannZeta s) := logDerivZeta_conj s



theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ (x : ℝ) in a..b, conj (f x) = conj (∫ (x : ℝ) in a..b, f x) := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_conj, ← RCLike.conj_smul,
    ← intervalIntegral.intervalIntegral_eq_integral_uIoc]

end

-- Adapted from Erdos/Problem520/External/PNT/Auxiliary.lean.
section

/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/











namespace Complex


lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x

lemma deriv_ofReal (x : ℝ) : deriv ofReal x = 1 :=
  (hasDerivAt_ofReal x).deriv

lemma differentiableAt_ofReal (x : ℝ) : DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt

lemma Differentiable.ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) :=
  fun _ ↦ hf.differentiableAt.ofReal_comp

open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  simpa [Function.comp_def, comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]
    using (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt

lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂

lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff

lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]

end

-- Adapted from Erdos/Problem520/External/PNT/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean.
section

open Filter Real


theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

-- Adapted from Erdos/Problem520/External/PNT/Sobolev.lean.
section

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

private noncomputable def derivativeOfFunction (f : ℝ → E) : ℝ → E :=
  deriv f

@[simp] private theorem derivativeOfFunction_eq_deriv (f : ℝ → E) :
    derivativeOfFunction f = deriv f := rfl

namespace CS

theorem equals_of_toFun_eq {f g : CS n E} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := derivativeOfFunction f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_apply {f : CS (n + 1) E} {x : ℝ} : f.deriv x = derivativeOfFunction f x := rfl

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply CS.equals_of_toFun_eq
  funext x
  exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply CS.equals_of_toFun_eq
  funext v
  change (f.scale R).deriv v = (R⁻¹ • f.deriv.scale R) v
  by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by
        change HasDerivAt (fun x : ℝ ↦ R⁻¹ * x) R⁻¹ v
        simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • derivativeOfFunction f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := derivativeOfFunction f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f := by
  unfold norm
  exact add_nonneg (integral_nonneg (fun _ => by positivity))
    (mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

set_option maxHeartbeats 900000 in
lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by
        change (deriv fun v : ℝ ↦ g v) =ᶠ[𝓝 0] (0 : ℝ → ℝ)
        have hd : deriv (1 : ℝ → ℝ) = 0 := funext fun v ↦ deriv_const v 1
        simpa only [hd] using g.zero.deriv
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by
        change (deriv fun v : ℝ ↦ g' v) =ᶠ[𝓝 0] (0 : ℝ → ℝ)
        simpa only [deriv_zero] using evg'.deriv
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · change Tendsto (fun R ↦ (h R v : ℂ) * f'' v) atTop (𝓝 0)
        have hzero : g.toFun 0 = 1 := g.zero_at
        simpa only [h, hzero, sub_self, Complex.ofReal_zero, zero_mul]
          using ((g.tendsto_scale v).const_sub 1).ofReal.mul
            (tendsto_const_nhds (x := f'' v))
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end

-- Adapted from Erdos/Problem520/External/PNT/Rectangle.lean.
section

open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}



namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

lemma symm_re : Rectangle (w.re + z.im * I) (z.re + w.im * I) = Rectangle z w := by
  simp [Rectangle, uIcc_comm]

end Rectangle




def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

def Square (p : ℂ) (c : ℝ) : Set ℂ := Rectangle (-c - c * I + p) (c + c * I + p)

lemma Square_apply (p : ℂ) (cpos : c > 0) :
    Square p c = Icc (-c + p.re) (c + p.re) ×ℂ Icc (-c + p.im) (c + p.im) := by
  rw [Square, Rectangle, uIcc_of_le (by simp; linarith), uIcc_of_le (by simp; linarith)]
  simp


@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl



lemma segment_reProdIm_segment_eq_convexHull (z w : ℂ) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] =
      convexHull ℝ {z, z.re + w.im * I, w.re + z.im * I, w} := by
  simp_rw [← segment_eq_uIcc, ← convexHull_pair, ← convexHull_reProdIm, reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto



lemma rectangle_in_convex {U : Set ℂ} (U_convex : Convex ℝ U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) (hzw : (z.re + w.im * I) ∈ U) (hwz : (w.re + z.im * I) ∈ U) :
    Rectangle z w ⊆ U := by
  rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

lemma square_neg (p : ℂ) (c : ℝ) : Square p (-c) = Square p c := by
  simpa [Square, sub_eq_add_neg] using Rectangle.symm


theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma left_mem_rect (z w : ℂ) : z ∈ Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩

lemma right_mem_rect (z w : ℂ) : w ∈ Rectangle z w := ⟨right_mem_uIcc, right_mem_uIcc⟩

lemma rect_subset_iff {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w := by
  use fun h ↦ ⟨h (left_mem_rect z' w'), h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge, hz're_le⟩, ⟨hz'im_ge, hz'im_le⟩⟩,
    ⟨⟨hw're_ge, hw're_le⟩, ⟨hw'im_ge, hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge, hxre_le⟩, ⟨hxim_ge, hxim_le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)

lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ} (x₀_le_x₁ : x₀ ≤ x₁)
    (x₁_le_x₂ : x₁ ≤ x₂) (x₂_le_x₃ : x₂ ≤ x₃) (y₀_le_y₁ : y₀ ≤ y₁)
    (y₁_le_y₂ : y₁ ≤ y₂) (y₂_le_y₃ : y₂ ≤ y₃) :
    Rectangle (x₁ + y₁ * I) (x₂ + y₂ * I) ⊆
      Rectangle (x₀ + y₀ * I) (x₃ + y₃ * I) := by
  rw [rect_subset_iff, mem_Rect, mem_Rect]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simpa using by linarith

lemma RectSubRect' {z₀ z₁ z₂ z₃ : ℂ} (x₀_le_x₁ : z₀.re ≤ z₁.re)
    (x₁_le_x₂ : z₁.re ≤ z₂.re) (x₂_le_x₃ : z₂.re ≤ z₃.re)
    (y₀_le_y₁ : z₀.im ≤ z₁.im) (y₁_le_y₂ : z₁.im ≤ z₂.im)
    (y₂_le_y₃ : z₂.im ≤ z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ := by
  rw [← re_add_im z₀, ← re_add_im z₁, ← re_add_im z₂, ← re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩


lemma rectangle_disjoint_singleton {z w p : ℂ}
    (h : (p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p} := by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h := h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : (p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_diff.mpr ⟨by rcases hz with ⟨h1, h2, h3, h4, h5, h6⟩; exact RectSubRect' h1 h2 h3 h4 h5 h6, rectangle_disjoint_singleton hp⟩

lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_diff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by rcases hz with ⟨h1, h2, h3, h4, h5, h6⟩; exact RectSubRect' h1 h2 h3 h4 h5 h6),
    rectangleBorder_disjoint_singleton hp⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangle_left_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_diff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_re z w).mono_right (Set.subset_diff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_left_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_im z w).mono_right (Set.subset_diff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_im z w).mono_right (Set.subset_diff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

theorem Complex.nhds_hasBasis_square (p : ℂ) : (𝓝 p).HasBasis (0 < ·) (Square p ·) := by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by
      have hp : equivRealProdCLM.symm.toHomeomorph (p.re, p.im) = p :=
        equivRealProdCLM.symm_apply_apply p
      simpa only [← nhds_prod_eq, Homeomorph.map_nhds_eq, Homeomorph.image_preimage, hp]
        using this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith), ← uIcc_of_lt (by linarith)]
    simpa [Square, Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _

lemma square_mem_nhds (p : ℂ) {c : ℝ} (hc : c ≠ 0) :
    Square p c ∈ 𝓝 p := by
  wlog hc_pos : 0 < c generalizing c with h
  · rw [← square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos

lemma square_subset_square {p : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    Square p c₁ ⊆ Square p c₂ := by
  apply RectSubRect' <;> simpa using by linarith

lemma SmallSquareInRectangle {z w p : ℂ} (pInRectInterior : Rectangle z w ∈ nhds p) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0, Square p c ⊆ Rectangle z w := by
  obtain ⟨ε, hε0, hε⟩ := ((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0, hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε

end

-- Adapted from Erdos/Problem520/External/PNT/Mathlib/Algebra/Notation/Support.lean.
section

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

end

-- Adapted from Erdos/Problem520/MinkowskiIntegral.lean.
section

open MeasureTheory
open scoped ENNReal

namespace Erdos
namespace Problem520









namespace IntegralMinkowski

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {ν : Measure Z} {μ : Measure Ω} [SFinite ν] [SFinite μ]










theorem lintegral_Lp_lintegral_le
    {F : Z → Ω → ℝ≥0∞}
    (hF : Measurable (fun x : Z × Ω => F x.1 x.2))
    {p : ℝ} (hp : 1 ≤ p)
    (hfinite : (∫⁻ ω, (∫⁻ z, F z ω ∂ν) ^ p ∂μ) ≠ ⊤) :
    (∫⁻ ω, (∫⁻ z, F z ω ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ z, (∫⁻ ω, F z ω ^ p ∂μ) ^ (1 / p) ∂ν := by
  let H : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, F z ω ∂ν
  let I : ℝ≥0∞ := ∫⁻ ω, H ω ^ p ∂μ
  let B : ℝ≥0∞ := ∫⁻ z, (∫⁻ ω, F z ω ^ p ∂μ) ^ (1 / p) ∂ν
  have hH : Measurable H := hF.lintegral_prod_left
  have hFswap : Measurable (Function.uncurry (fun ω z => F z ω)) := by
    exact hF.comp measurable_swap
  change I ^ (1 / p) ≤ B
  rcases hp.eq_or_lt with rfl | hp
  · simpa only [I, B, H, one_div, inv_one, ENNReal.rpow_one] using
      (lintegral_lintegral_swap (μ := μ) (ν := ν) hFswap.aemeasurable).le
  have hpq : p.HolderConjugate p.conjExponent :=
    Real.HolderConjugate.conjExponent hp
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  by_cases hI0 : I = 0
  · simp [hI0, hp_pos]
  have hpow : ∀ ω, H ω ^ p = H ω * H ω ^ (p - 1) := by
    intro ω
    by_cases h0 : H ω = 0
    · simp [h0, hp_pos, sub_pos.mpr hp]
    by_cases htop : H ω = ⊤
    · simp [htop, hp_pos, sub_pos.mpr hp]
    calc
      H ω ^ p = H ω ^ (1 + (p - 1)) := by ring_nf
      _ = H ω ^ 1 * H ω ^ (p - 1) := ENNReal.rpow_add _ _ h0 htop
      _ = H ω * H ω ^ (p - 1) := by rw [ENNReal.rpow_one]
  have hmain : I ≤ B * I ^ (1 / p.conjExponent) := by
    calc
      I = ∫⁻ ω, ∫⁻ z, F z ω * H ω ^ (p - 1) ∂ν ∂μ := by
        simp_rw [I, hpow]
        congr 1
        funext ω
        exact (lintegral_mul_const (H ω ^ (p - 1))
          (hF.comp measurable_prodMk_right)).symm
      _ = ∫⁻ z, ∫⁻ ω, F z ω * H ω ^ (p - 1) ∂μ ∂ν := by
        rw [lintegral_lintegral_swap]
        exact hFswap.mul
          ((hH.comp measurable_fst).pow_const (p - 1)) |>.aemeasurable
      _ ≤ ∫⁻ z, (∫⁻ ω, F z ω ^ p ∂μ) ^ (1 / p) *
          I ^ (1 / p.conjExponent) ∂ν := by
        refine lintegral_mono fun z => ?_
        have hzF : AEMeasurable (F z) μ :=
          (hF.comp measurable_prodMk_left).aemeasurable
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hzF
          (hH.pow_const (p - 1)).aemeasurable
        simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj, I] using hholder
      _ = B * I ^ (1 / p.conjExponent) := by
        have hFp : Measurable
            (Function.uncurry (fun z ω => F z ω ^ p)) := by
          exact hF.pow_const p
        have hAz : Measurable fun z =>
            (∫⁻ ω, F z ω ^ p ∂μ) ^ (1 / p) :=
          hFp.lintegral_prod_right.pow_const (1 / p)
        simpa only [B] using
          (lintegral_mul_const (μ := ν) (I ^ (1 / p.conjExponent)) hAz)
  have hI_top : I ≠ ⊤ := by
    simpa only [I, H] using hfinite
  have hIroot0 : I ^ (1 / p) ≠ 0 := by
    simp [hI0, hI_top, hp_pos]
  have h_inv_conj : 1 / p.conjExponent = 1 - 1 / p := by
    nth_rw 2 [← hpq.inv_add_inv_eq_one]
    ring
  have hnormalized : 1 ≤ I ^ (-(1 / p)) * B := by
    rw [h_inv_conj, sub_eq_add_neg, ENNReal.rpow_add _ _ hI0 hI_top,
      ENNReal.rpow_one] at hmain
    conv_rhs at hmain => enter [2]; rw [mul_comm]
    conv_lhs at hmain => rw [← one_mul I]
    rwa [← mul_assoc, ENNReal.mul_le_mul_iff_left hI0 hI_top, mul_comm] at hmain
  rwa [← ENNReal.mul_le_mul_iff_right hIroot0
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_top), ← mul_assoc,
    ← ENNReal.rpow_add _ _ hI0 hI_top, ← sub_eq_add_neg, sub_self,
    ENNReal.rpow_zero, one_mul, mul_one] at hnormalized











theorem integral_Lp_integral_le
    {F : Z → Ω → ℝ}
    (hF : Measurable (fun x : Z × Ω ↦ F x.1 x.2))
    (hF_nonneg : ∀ z ω, 0 ≤ F z ω)
    {r : ℕ} (hr : 1 ≤ r)
    (hinner_integrable : ∀ ω, Integrable (fun z ↦ F z ω) ν)
    (hmoment_integrable :
      Integrable (fun ω ↦ (∫ z, F z ω ∂ν) ^ r) μ)
    (hsection_integrable : ∀ z,
      Integrable (fun ω ↦ F z ω ^ r) μ)
    (hroot_integrable : Integrable
      (fun z ↦ (∫ ω, F z ω ^ r ∂μ) ^ (1 / (r : ℝ))) ν) :
    (∫ ω, (∫ z, F z ω ∂ν) ^ r ∂μ) ^ (1 / (r : ℝ)) ≤
      ∫ z, (∫ ω, F z ω ^ r ∂μ) ^ (1 / (r : ℝ)) ∂ν := by
  let G : Z → Ω → ℝ≥0∞ := fun z ω ↦ ENNReal.ofReal (F z ω)
  let A : Ω → ℝ := fun ω ↦ ∫ z, F z ω ∂ν
  let B : Z → ℝ := fun z ↦ ∫ ω, F z ω ^ r ∂μ
  let L : ℝ := ∫ ω, A ω ^ r ∂μ
  let R : ℝ := ∫ z, B z ^ (1 / (r : ℝ)) ∂ν
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hrR_pos : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hexp_nonneg : 0 ≤ 1 / (r : ℝ) := by positivity
  have hA_nonneg : ∀ ω, 0 ≤ A ω := fun ω ↦
    integral_nonneg (fun z ↦ hF_nonneg z ω)
  have hB_nonneg : ∀ z, 0 ≤ B z := fun z ↦
    integral_nonneg (fun ω ↦ pow_nonneg (hF_nonneg z ω) r)
  have hL_nonneg : 0 ≤ L :=
    integral_nonneg (fun ω ↦ pow_nonneg (hA_nonneg ω) r)
  have hR_nonneg : 0 ≤ R :=
    integral_nonneg (fun z ↦ Real.rpow_nonneg (hB_nonneg z) _)
  have hG : Measurable (fun x : Z × Ω ↦ G x.1 x.2) := by
    exact ENNReal.measurable_ofReal.comp hF
  have hinner : ∀ ω, (∫⁻ z, G z ω ∂ν) = ENNReal.ofReal (A ω) := by
    intro ω
    exact (ofReal_integral_eq_lintegral_ofReal
      (hinner_integrable ω) (ae_of_all ν fun z ↦ hF_nonneg z ω)).symm
  have hsection : ∀ z, (∫⁻ ω, G z ω ^ (r : ℝ) ∂μ) =
      ENNReal.ofReal (B z) := by
    intro z
    rw [show (fun ω ↦ G z ω ^ (r : ℝ)) =
        fun ω ↦ ENNReal.ofReal (F z ω ^ r) by
      funext ω
      simp only [G]
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (hF_nonneg z ω)]]
    exact (ofReal_integral_eq_lintegral_ofReal
      (hsection_integrable z)
      (ae_of_all μ fun ω ↦ pow_nonneg (hF_nonneg z ω) r)).symm
  have hleft :
      (∫⁻ ω, (∫⁻ z, G z ω ∂ν) ^ (r : ℝ) ∂μ) =
        ENNReal.ofReal L := by
    simp_rw [hinner]
    rw [show (fun ω ↦ ENNReal.ofReal (A ω) ^ (r : ℝ)) =
        fun ω ↦ ENNReal.ofReal (A ω ^ r) by
      funext ω
      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hA_nonneg ω)]]
    exact (ofReal_integral_eq_lintegral_ofReal
      hmoment_integrable
      (ae_of_all μ fun ω ↦ pow_nonneg (hA_nonneg ω) r)).symm
  have hright :
      (∫⁻ z, (∫⁻ ω, G z ω ^ (r : ℝ) ∂μ) ^
          (1 / (r : ℝ)) ∂ν) = ENNReal.ofReal R := by
    simp_rw [hsection, ENNReal.ofReal_rpow_of_nonneg
      (hB_nonneg _) hexp_nonneg]
    exact (ofReal_integral_eq_lintegral_ofReal
      hroot_integrable
      (ae_of_all ν fun z ↦ Real.rpow_nonneg (hB_nonneg z) _)).symm
  have hfinite :
      (∫⁻ ω, (∫⁻ z, G z ω ∂ν) ^ (r : ℝ) ∂μ) ≠ ⊤ := by
    rw [hleft]
    exact ENNReal.ofReal_ne_top
  have hmain := lintegral_Lp_lintegral_le hG
    (p := (r : ℝ)) (by exact_mod_cast hr) hfinite
  rw [hleft, hright, ENNReal.ofReal_rpow_of_nonneg hL_nonneg hexp_nonneg]
    at hmain
  exact (ENNReal.ofReal_le_ofReal_iff hR_nonneg).mp hmain




theorem integral_natLp_integral_le
    {F : Z → Ω → ℝ} {μ' : Measure Ω} [SFinite μ']
    (hF : Measurable (fun x : Z × Ω ↦ F x.1 x.2))
    (hF_nonneg : ∀ z ω, 0 ≤ F z ω)
    (r : ℕ) (hr : 1 ≤ r)
    (hinner_integrable : ∀ ω, Integrable (fun z ↦ F z ω) ν)
    (hmoment_integrable :
      Integrable (fun ω ↦ (∫ z, F z ω ∂ν) ^ r) μ')
    (hsection_integrable : ∀ z,
      Integrable (fun ω ↦ F z ω ^ r) μ')
    (hroot_integrable : Integrable
      (fun z ↦ (∫ ω, F z ω ^ r ∂μ') ^ (1 / (r : ℝ))) ν) :
    (∫ ω, (∫ z, F z ω ∂ν) ^ r ∂μ') ^ (1 / (r : ℝ)) ≤
      ∫ z, (∫ ω, F z ω ^ r ∂μ') ^ (1 / (r : ℝ)) ∂ν := by
  exact integral_Lp_integral_le (μ := μ') hF hF_nonneg hr
    hinner_integrable hmoment_integrable hsection_integrable hroot_integrable




theorem integral_Lp_const_mul_integral_le
    {F : Z → Ω → ℝ}
    (hF : Measurable (fun x : Z × Ω ↦ F x.1 x.2))
    (hF_nonneg : ∀ z ω, 0 ≤ F z ω)
    {r : ℕ} (hr : 1 ≤ r)
    {c : ℝ} (hc : 0 ≤ c)
    (hinner_integrable : ∀ ω, Integrable (fun z ↦ F z ω) ν)
    (hmoment_integrable :
      Integrable (fun ω ↦ (∫ z, F z ω ∂ν) ^ r) μ)
    (hsection_integrable : ∀ z,
      Integrable (fun ω ↦ F z ω ^ r) μ)
    (hroot_integrable : Integrable
      (fun z ↦ (∫ ω, F z ω ^ r ∂μ) ^ (1 / (r : ℝ))) ν) :
    (∫ ω, (c * ∫ z, F z ω ∂ν) ^ r ∂μ) ^ (1 / (r : ℝ)) ≤
      c * ∫ z, (∫ ω, F z ω ^ r ∂μ) ^ (1 / (r : ℝ)) ∂ν := by
  let A : Ω → ℝ := fun ω ↦ ∫ z, F z ω ∂ν
  let L : ℝ := ∫ ω, A ω ^ r ∂μ
  let R : ℝ := ∫ z,
    (∫ ω, F z ω ^ r ∂μ) ^ (1 / (r : ℝ)) ∂ν
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hr_ne : r ≠ 0 := Nat.ne_of_gt hr_pos
  have hA_nonneg : ∀ ω, 0 ≤ A ω := fun ω ↦
    integral_nonneg (fun z ↦ hF_nonneg z ω)
  have hL_nonneg : 0 ≤ L :=
    integral_nonneg (fun ω ↦ pow_nonneg (hA_nonneg ω) r)
  have hbase : L ^ (1 / (r : ℝ)) ≤ R := by
    simpa only [A, L, R] using integral_Lp_integral_le
      hF hF_nonneg hr hinner_integrable hmoment_integrable
        hsection_integrable hroot_integrable
  have hscaled :
      (∫ ω, (c * A ω) ^ r ∂μ) ^ (1 / (r : ℝ)) =
        c * L ^ (1 / (r : ℝ)) := by
    simp_rw [mul_pow]
    rw [integral_const_mul]
    rw [Real.mul_rpow (pow_nonneg hc r) hL_nonneg]
    rw [show 1 / (r : ℝ) = ((r : ℝ))⁻¹ by rw [one_div]]
    rw [Real.pow_rpow_inv_natCast hc hr_ne]
  change (∫ ω, (c * A ω) ^ r ∂μ) ^ (1 / (r : ℝ)) ≤ c * R
  rw [hscaled]
  exact mul_le_mul_of_nonneg_left hbase hc









theorem integral_Lp_const_mul_weighted_integral_le
    {F : Z → Ω → ℝ} {w : Z → ℝ}
    (hF : Measurable (fun x : Z × Ω ↦ F x.1 x.2))
    (hw : Measurable w)
    (hF_nonneg : ∀ z ω, 0 ≤ F z ω)
    (hw_nonneg : ∀ z, 0 ≤ w z)
    {r : ℕ} (hr : 1 ≤ r)
    {c : ℝ} (hc : 0 ≤ c)
    (hinner_integrable : ∀ ω,
      Integrable (fun z ↦ w z * F z ω) ν)
    (hmoment_integrable : Integrable
      (fun ω ↦ (∫ z, w z * F z ω ∂ν) ^ r) μ)
    (hsection_integrable : ∀ z,
      Integrable (fun ω ↦ F z ω ^ r) μ)
    (hroot_integrable : Integrable
      (fun z ↦ w z *
        (∫ ω, F z ω ^ r ∂μ) ^ (1 / (r : ℝ))) ν) :
    (∫ ω, (c * ∫ z, w z * F z ω ∂ν) ^ r ∂μ) ^
        (1 / (r : ℝ)) ≤
      c * ∫ z, w z *
        (∫ ω, F z ω ^ r ∂μ) ^ (1 / (r : ℝ)) ∂ν := by
  let G : Z → Ω → ℝ := fun z ω ↦ w z * F z ω
  let B : Z → ℝ := fun z ↦ ∫ ω, F z ω ^ r ∂μ
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hr_ne : r ≠ 0 := Nat.ne_of_gt hr_pos
  have hB_nonneg : ∀ z, 0 ≤ B z := fun z ↦
    integral_nonneg (fun ω ↦ pow_nonneg (hF_nonneg z ω) r)
  have hG_meas : Measurable (fun x : Z × Ω ↦ G x.1 x.2) := by
    exact (hw.comp measurable_fst).mul hF
  have hG_nonneg : ∀ z ω, 0 ≤ G z ω := fun z ω ↦
    mul_nonneg (hw_nonneg z) (hF_nonneg z ω)
  have hG_section_integrable : ∀ z,
      Integrable (fun ω ↦ G z ω ^ r) μ := by
    intro z
    rw [show (fun ω ↦ G z ω ^ r) =
        fun ω ↦ (w z) ^ r * F z ω ^ r by
      funext ω
      simp only [G, mul_pow]]
    exact (hsection_integrable z).const_mul ((w z) ^ r)
  have hroot_eq : ∀ z,
      (∫ ω, G z ω ^ r ∂μ) ^ (1 / (r : ℝ)) =
        w z * B z ^ (1 / (r : ℝ)) := by
    intro z
    have hmoment_eq :
        (∫ ω, G z ω ^ r ∂μ) = (w z) ^ r * B z := by
      simp_rw [G, mul_pow]
      rw [integral_const_mul]
    rw [hmoment_eq, Real.mul_rpow
      (pow_nonneg (hw_nonneg z) r) (hB_nonneg z)]
    rw [show 1 / (r : ℝ) = ((r : ℝ))⁻¹ by rw [one_div]]
    rw [Real.pow_rpow_inv_natCast (hw_nonneg z) hr_ne]
  have hG_root_integrable : Integrable
      (fun z ↦ (∫ ω, G z ω ^ r ∂μ) ^ (1 / (r : ℝ))) ν := by
    rw [show (fun z ↦ (∫ ω, G z ω ^ r ∂μ) ^ (1 / (r : ℝ))) =
        fun z ↦ w z * B z ^ (1 / (r : ℝ)) by
      funext z
      exact hroot_eq z]
    exact hroot_integrable
  have hmain := integral_Lp_const_mul_integral_le
    hG_meas hG_nonneg hr hc hinner_integrable hmoment_integrable
      hG_section_integrable hG_root_integrable
  simpa only [G, B, hroot_eq] using hmain

end IntegralMinkowski

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/Bonami.lean.
section

open scoped BigOperators

namespace Erdos
namespace Problem520

lemma cast_choose_succ_right {n k : ℕ} :
    ((n.choose (k + 1) : ℕ) : ℝ) =
      (n.choose k : ℝ) * (n - k : ℕ) / (k + 1 : ℕ) := by
  have h := Nat.choose_succ_right_eq n k
  apply (eq_div_iff (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)).2
  exact_mod_cast h

lemma choose_even_le (r k : ℕ) (hk : k ≤ r) :
    ((Nat.choose (2 * r) (2 * k) : ℕ) : ℝ) ≤
      (Nat.choose r k : ℝ) * (2 * r - 1 : ℕ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkr : k ≤ r := le_trans (Nat.le_succ k) hk
      have hklt : k < r := Nat.lt_of_succ_le hk
      have h2k : 2 * k ≤ 2 * r := Nat.mul_le_mul_left 2 hkr
      have h2ks : 2 * k + 1 ≤ 2 * r := by omega
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        cast_choose_succ_right (n := 2 * r) (k := 2 * k + 1),
        cast_choose_succ_right (n := 2 * r) (k := 2 * k),
        cast_choose_succ_right (n := r) (k := k),
        pow_succ]
      push_cast
      rw [Nat.cast_sub h2k, Nat.cast_sub h2ks, Nat.cast_sub hklt.le]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      have ih' := ih hkr
      have hdodd : 0 < (2 * (k : ℝ) + 1) := by positivity
      have hdeven : 0 < (2 * (k : ℝ) + 2) := by positivity
      have hdk : 0 < ((k : ℝ) + 1) := by positivity
      have hx : 0 ≤ (r : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hkr)
      have hy : 0 ≤ (2 * r : ℝ) - (2 * k + 1) :=
        sub_nonneg.mpr (by exact_mod_cast h2ks)
      have hx2 : 0 ≤ (2 * r : ℝ) - 2 * k := by nlinarith
      have hfac_nonneg :
          0 ≤ ((2 * r : ℝ) - 2 * k) / (2 * k + 1) *
              (((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 2)) :=
        mul_nonneg (div_nonneg hx2 hdodd.le) (div_nonneg hy hdeven.le)
      have hfactor :
          ((2 * r : ℝ) - 2 * k) / (2 * k + 1) *
              (((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 2)) =
            ((r : ℝ) - k) / (k + 1) *
              (((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 1)) := by
        field_simp
      have hodd :
          ((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 1) ≤
            ((2 * r - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
        apply (div_le_iff₀ hdodd).2
        push_cast
        nlinarith
      have hfac_le :
          ((2 * r : ℝ) - 2 * k) / (2 * k + 1) *
              (((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 2)) ≤
            ((r : ℝ) - k) / (k + 1) * ((2 * r - 1 : ℕ) : ℝ) := by
        rw [hfactor]
        exact mul_le_mul_of_nonneg_left hodd (div_nonneg hx hdk.le)
      rw [show (2 * (k : ℝ) + 1 + 1) = 2 * k + 2 by ring]
      calc
        (Nat.choose (2 * r) (2 * k) : ℝ) * ((2 * r : ℝ) - 2 * k) /
              (2 * k + 1) * ((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 2) =
            (Nat.choose (2 * r) (2 * k) : ℝ) *
              (((2 * r : ℝ) - 2 * k) / (2 * k + 1) *
                (((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 2))) := by ring
        _ ≤ ((Nat.choose r k : ℝ) * ((2 * r - 1 : ℕ) : ℝ) ^ k) *
              (((2 * r : ℝ) - 2 * k) / (2 * k + 1) *
                (((2 * r : ℝ) - (2 * k + 1)) / (2 * k + 2))) :=
          mul_le_mul_of_nonneg_right ih' hfac_nonneg
        _ ≤ ((Nat.choose r k : ℝ) * ((2 * r - 1 : ℕ) : ℝ) ^ k) *
              (((r : ℝ) - k) / (k + 1) * ((2 * r - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac_le (by positivity)
        _ = (Nat.choose r k : ℝ) * ((r : ℝ) - k) / (k + 1) *
              (((2 * r - 1 : ℕ) : ℝ) ^ k * ((2 * r - 1 : ℕ) : ℝ)) := by ring

lemma average_signed_binomial_term (a b : ℝ) (n m : ℕ) :
    (b ^ m * a ^ (n - m) * (n.choose m : ℝ) +
          (-b) ^ m * a ^ (n - m) * (n.choose m : ℝ)) / 2 =
      if Even m then b ^ m * a ^ (n - m) * (n.choose m : ℝ) else 0 := by
  by_cases hm : Even m
  · rw [if_pos hm, hm.neg_pow]
    ring
  · have hm' : Odd m := Nat.not_even_iff_odd.mp hm
    rw [if_neg hm, hm'.neg_pow]
    ring

lemma average_even_powers_eq_sum (a b : ℝ) (r : ℕ) :
    ((a + b) ^ (2 * r) + (a - b) ^ (2 * r)) / 2 =
      ∑ k ∈ Finset.range (r + 1),
        b ^ (2 * k) * a ^ (2 * r - 2 * k) * ((2 * r).choose (2 * k) : ℝ) := by
  rw [show a + b = b + a by ring, show a - b = -b + a by ring, add_pow, add_pow]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  calc
    (∑ m ∈ Finset.range (2 * r + 1),
        (b ^ m * a ^ (2 * r - m) * ((2 * r).choose m : ℝ) +
          (-b) ^ m * a ^ (2 * r - m) * ((2 * r).choose m : ℝ)) / 2) =
      ∑ m ∈ Finset.range (2 * r + 1),
        if Even m then
          b ^ m * a ^ (2 * r - m) * ((2 * r).choose m : ℝ)
        else 0 := by
          apply Finset.sum_congr rfl
          intro m hm
          exact average_signed_binomial_term a b (2 * r) m
    _ = ∑ m ∈ (Finset.range (2 * r + 1)).filter Even,
          b ^ m * a ^ (2 * r - m) * ((2 * r).choose m : ℝ) := by
      rw [Finset.sum_filter]
    _ = ∑ k ∈ Finset.range (r + 1),
          b ^ (2 * k) * a ^ (2 * r - 2 * k) * ((2 * r).choose (2 * k) : ℝ) := by
      symm
      refine Finset.sum_bij (fun k _hk => 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · have : k ≤ r := by omega
          omega
        · exact even_two_mul k
      · intro k₁ hk₁ k₂ hk₂ h
        change 2 * k₁ = 2 * k₂ at h
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        rcases hm.2 with ⟨k, hk⟩
        have hmk : m = 2 * k := by omega
        subst m
        refine ⟨k, ?_, ?_⟩
        · simp only [Finset.mem_range]
          omega
        · exact hmk.symm
      · intro k hk
        rfl

lemma two_point_bonami (a b : ℝ) (r : ℕ) :
    ((a + b) ^ (2 * r) + (a - b) ^ (2 * r)) / 2 ≤
      (a ^ 2 + (2 * r - 1 : ℕ) * b ^ 2) ^ r := by
  rw [average_even_powers_eq_sum]
  rw [show a ^ 2 + (2 * r - 1 : ℕ) * b ^ 2 =
      ((2 * r - 1 : ℕ) : ℝ) * b ^ 2 + a ^ 2 by ring, add_pow]
  apply Finset.sum_le_sum
  intro k hk
  simp only [Finset.mem_range] at hk
  have hkr : k ≤ r := by omega
  have hc := choose_even_le r k hkr
  have ha : 0 ≤ a ^ (2 * r - 2 * k) := by
    rw [show 2 * r - 2 * k = 2 * (r - k) by omega, pow_mul]
    positivity
  have hb : 0 ≤ b ^ (2 * k) := by rw [pow_mul]; positivity
  calc
    b ^ (2 * k) * a ^ (2 * r - 2 * k) * ((2 * r).choose (2 * k) : ℝ) ≤
        b ^ (2 * k) * a ^ (2 * r - 2 * k) *
          ((r.choose k : ℝ) * ((2 * r - 1 : ℕ) : ℝ) ^ k) := by
      gcongr
    _ = (((2 * r - 1 : ℕ) : ℝ) * b ^ 2) ^ k *
          (a ^ 2) ^ (r - k) * (r.choose k : ℝ) := by
      rw [show 2 * r - 2 * k = 2 * (r - k) by omega]
      simp only [mul_pow, pow_mul]
      ring

noncomputable def fintypeAverage {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

noncomputable def fintypeLpNat {ι : Type*} [Fintype ι]
    (r : ℕ) (f : ι → ℝ) : ℝ :=
  (fintypeAverage fun i => |f i| ^ r) ^ (1 / (r : ℝ))

lemma fintypeLpNat_add_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ℕ) (hr : 1 ≤ r) (f g : ι → ℝ) :
    fintypeLpNat r (f + g) ≤ fintypeLpNat r f + fintypeLpNat r g := by
  have hp : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h := Real.Lp_add_le Finset.univ f g hp
  simp only [Real.rpow_natCast] at h
  have hcard : 0 < (Fintype.card ι : ℝ) := by positivity
  have hsumfg : 0 ≤ ∑ i, |f i + g i| ^ r := Finset.sum_nonneg fun _ _ => by positivity
  have hsumf : 0 ≤ ∑ i, |f i| ^ r := Finset.sum_nonneg fun _ _ => by positivity
  have hsumg : 0 ≤ ∑ i, |g i| ^ r := Finset.sum_nonneg fun _ _ => by positivity
  unfold fintypeLpNat fintypeAverage
  simp only [Pi.add_apply]
  rw [Real.div_rpow hsumfg hcard.le, Real.div_rpow hsumf hcard.le,
    Real.div_rpow hsumg hcard.le]
  rw [← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma fintypeAverage_fin_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    fintypeAverage f =
      fintypeAverage (fun omega : Fin n → Bool =>
        (f (Fin.cons false omega) + f (Fin.cons true omega)) / 2) := by
  unfold fintypeAverage
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [pow_succ]
  have hcons (b : Bool) (omega : Fin n → Bool) :
      (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (b, omega) =
        Fin.cons b omega := rfl
  simp_rw [hcons]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  push_cast
  ring

lemma fintypeAverage_mono {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    fintypeAverage f ≤ fintypeAverage g := by
  unfold fintypeAverage
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma average_pow_add_root_le_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ℕ) (hr : 1 ≤ r) (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (fintypeAverage fun i => (u i + v i) ^ r) ^ (1 / (r : ℝ)) ≤
      (fintypeAverage fun i => u i ^ r) ^ (1 / (r : ℝ)) +
        (fintypeAverage fun i => v i ^ r) ^ (1 / (r : ℝ)) := by
  have h := fintypeLpNat_add_le r hr u v
  unfold fintypeLpNat at h
  simpa only [Pi.add_apply, abs_of_nonneg (hu _), abs_of_nonneg (hv _),
    abs_of_nonneg (add_nonneg (hu _) (hv _))] using h

lemma average_const_mul_pow_root {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : 0 ≤ c) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) :
    (fintypeAverage fun i => (c * u i) ^ r) ^ (1 / (r : ℝ)) =
      c * (fintypeAverage fun i => u i ^ r) ^ (1 / (r : ℝ)) := by
  have hr0 : r ≠ 0 := by omega
  have havg_nonneg : 0 ≤ fintypeAverage (fun i => u i ^ r) := by
    unfold fintypeAverage
    exact div_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hu i) _) (by positivity)
  have havg :
      fintypeAverage (fun i => (c * u i) ^ r) =
        c ^ r * fintypeAverage (fun i => u i ^ r) := by
    unfold fintypeAverage
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [havg, Real.mul_rpow (pow_nonneg hc _) havg_nonneg]
  rw [one_div, Real.pow_rpow_inv_natCast hc hr0]

def cubeSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma cubeSign_false : cubeSign false = -1 := rfl
@[simp] lemma cubeSign_true : cubeSign true = 1 := rfl

inductive WalshCoeff : ℕ → Type
  | const (c : ℝ) : WalshCoeff 0
  | step {n : ℕ} (c0 c1 : WalshCoeff n) : WalshCoeff (n + 1)

def WalshCoeff.eval : {n : ℕ} → WalshCoeff n → (Fin n → Bool) → ℝ
  | 0, .const c, _omega => c
  | _n + 1, .step c0 c1, omega =>
      eval c0 (Fin.tail omega) + cubeSign (omega 0) * eval c1 (Fin.tail omega)

def WalshCoeff.energy (r : ℕ) : {n : ℕ} → WalshCoeff n → ℝ
  | 0, .const c => c ^ 2
  | _n + 1, .step c0 c1 => energy r c0 + (2 * r - 1 : ℕ) * energy r c1

@[simp] lemma WalshCoeff.eval_cons_false {n : ℕ} (c0 c1 : WalshCoeff n)
    (omega : Fin n → Bool) :
    (step c0 c1).eval (Fin.cons false omega) = c0.eval omega - c1.eval omega := by
  simp [WalshCoeff.eval]
  ring

@[simp] lemma WalshCoeff.eval_cons_true {n : ℕ} (c0 c1 : WalshCoeff n)
    (omega : Fin n → Bool) :
    (step c0 c1).eval (Fin.cons true omega) = c0.eval omega + c1.eval omega := by
  simp [WalshCoeff.eval]

noncomputable def evenNormSq {ι : Type*} [Fintype ι]
    (r : ℕ) (f : ι → ℝ) : ℝ :=
  (fintypeAverage fun i => |f i| ^ (2 * r)) ^ (1 / (r : ℝ))

lemma abs_pow_two_mul (x : ℝ) (r : ℕ) :
    |x| ^ (2 * r) = x ^ (2 * r) := by
  rw [← abs_pow]
  exact abs_of_nonneg ((even_two_mul r).pow_nonneg x)

lemma sq_pow_eq_abs_pow_two_mul (x : ℝ) (r : ℕ) :
    (x ^ 2) ^ r = |x| ^ (2 * r) := by
  rw [abs_pow_two_mul, pow_mul]

lemma fintypeAverage_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ fintypeAverage f := by
  unfold fintypeAverage
  exact div_nonneg (Finset.sum_nonneg fun i _ => hf i) (by positivity)

theorem WalshCoeff.bonami (r : ℕ) (hr : 1 ≤ r) :
    ∀ {n : ℕ} (c : WalshCoeff n), evenNormSq r c.eval ≤ c.energy r
  | 0, .const c => by
      have hr0 : r ≠ 0 := by omega
      unfold evenNormSq fintypeAverage
      simp only [WalshCoeff.eval, Fintype.card_unique, Nat.cast_one, div_one,
        WalshCoeff.energy]
      rw [Fintype.sum_unique]
      rw [show |c| ^ (2 * r) = (c ^ 2) ^ r by
        rw [pow_mul, sq_abs]]
      rw [one_div, Real.pow_rpow_inv_natCast (sq_nonneg c) hr0]
  | n + 1, .step c0 c1 => by
      rw [evenNormSq, fintypeAverage_fin_succ]
      simp_rw [WalshCoeff.eval_cons_false, WalshCoeff.eval_cons_true, abs_pow_two_mul]
      let w : ℝ := (2 * r - 1 : ℕ)
      have hw : 0 ≤ w := by positivity
      have hpoint (omega : Fin n → Bool) :
          ((c0.eval omega - c1.eval omega) ^ (2 * r) +
              (c0.eval omega + c1.eval omega) ^ (2 * r)) / 2 ≤
            (c0.eval omega ^ 2 + w * c1.eval omega ^ 2) ^ r := by
        simpa [w, add_comm] using
          two_point_bonami (c0.eval omega) (c1.eval omega) r
      have havg :
          fintypeAverage (fun omega : Fin n → Bool =>
              ((c0.eval omega - c1.eval omega) ^ (2 * r) +
                (c0.eval omega + c1.eval omega) ^ (2 * r)) / 2) ≤
            fintypeAverage (fun omega : Fin n → Bool =>
              (c0.eval omega ^ 2 + w * c1.eval omega ^ 2) ^ r) :=
        fintypeAverage_mono hpoint
      have hleft_nonneg :
          0 ≤ fintypeAverage (fun omega : Fin n → Bool =>
              ((c0.eval omega - c1.eval omega) ^ (2 * r) +
                (c0.eval omega + c1.eval omega) ^ (2 * r)) / 2) :=
        fintypeAverage_nonneg fun omega =>
          div_nonneg
            (add_nonneg ((even_two_mul r).pow_nonneg _)
              ((even_two_mul r).pow_nonneg _)) (by norm_num)
      calc
        (fintypeAverage fun omega : Fin n → Bool =>
            ((c0.eval omega - c1.eval omega) ^ (2 * r) +
              (c0.eval omega + c1.eval omega) ^ (2 * r)) / 2) ^ (1 / (r : ℝ)) ≤
            (fintypeAverage fun omega : Fin n → Bool =>
              (c0.eval omega ^ 2 + w * c1.eval omega ^ 2) ^ r) ^
                (1 / (r : ℝ)) :=
          Real.rpow_le_rpow hleft_nonneg havg (by positivity)
        _ ≤ (fintypeAverage fun omega : Fin n → Bool =>
                (c0.eval omega ^ 2) ^ r) ^ (1 / (r : ℝ)) +
              (fintypeAverage fun omega : Fin n → Bool =>
                (w * c1.eval omega ^ 2) ^ r) ^ (1 / (r : ℝ)) :=
          average_pow_add_root_le_of_nonneg r hr
            (fun omega : Fin n → Bool => c0.eval omega ^ 2)
            (fun omega : Fin n → Bool => w * c1.eval omega ^ 2)
            (fun _ => sq_nonneg _) (fun _ => mul_nonneg hw (sq_nonneg _))
        _ = evenNormSq r c0.eval + w * evenNormSq r c1.eval := by
          rw [average_const_mul_pow_root r hr w hw
            (fun omega : Fin n → Bool => c1.eval omega ^ 2) (fun _ => sq_nonneg _)]
          simp_rw [sq_pow_eq_abs_pow_two_mul]
          rfl
        _ ≤ c0.energy r + w * c1.energy r :=
          (add_le_add) (bonami r hr c0)
            (mul_le_mul_of_nonneg_left (bonami r hr c1) hw)
        _ = (step c0 c1).energy r := by rfl

def maskDegree : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _A => 0
  | _n + 1, A => (if A 0 then 1 else 0) + maskDegree (Fin.tail A)

def maskChar : {n : ℕ} → (Fin n → Bool) → (Fin n → Bool) → ℝ
  | 0, _A, _omega => 1
  | _n + 1, A, omega =>
      (if A 0 then cubeSign (omega 0) else 1) *
        maskChar (Fin.tail A) (Fin.tail omega)

noncomputable def maskEval {n : ℕ}
    (c : (Fin n → Bool) → ℝ) (omega : Fin n → Bool) : ℝ :=
  ∑ A, c A * maskChar A omega

noncomputable def maskEnergy {n : ℕ} (r : ℕ)
    (c : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A, ((2 * r - 1 : ℕ) : ℝ) ^ maskDegree A * c A ^ 2

def WalshCoeff.ofMask : {n : ℕ} → ((Fin n → Bool) → ℝ) → WalshCoeff n
  | 0, c => .const (c default)
  | _n + 1, c =>
      .step (ofMask fun A => c (Fin.cons false A))
        (ofMask fun A => c (Fin.cons true A))

lemma sum_fin_succ_masks {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : (Fin (n + 1) → Bool) → M) :
    ∑ A, f A = ∑ A : Fin n → Bool, (f (Fin.cons false A) + f (Fin.cons true A)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hcons (b : Bool) (A : Fin n → Bool) :
      (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (b, A) =
        Fin.cons b A := rfl
  simp_rw [hcons]
  rw [Finset.sum_add_distrib]
  exact add_comm _ _

@[simp] lemma maskDegree_cons_false {n : ℕ} (A : Fin n → Bool) :
    maskDegree (Fin.cons false A) = maskDegree A := by
  simp [maskDegree]

@[simp] lemma maskDegree_cons_true {n : ℕ} (A : Fin n → Bool) :
    maskDegree (Fin.cons true A) = maskDegree A + 1 := by
  simp [maskDegree, Nat.add_comm]

@[simp] lemma maskChar_cons_false {n : ℕ} (A omega : Fin n → Bool) (b : Bool) :
    maskChar (Fin.cons false A) (Fin.cons b omega) = maskChar A omega := by
  simp [maskChar]

@[simp] lemma maskChar_cons_true {n : ℕ} (A omega : Fin n → Bool) (b : Bool) :
    maskChar (Fin.cons true A) (Fin.cons b omega) =
      cubeSign b * maskChar A omega := by
  simp [maskChar]

@[simp] lemma maskChar_cons_false' {n : ℕ} (A : Fin n → Bool)
    (omega : Fin (n + 1) → Bool) :
    maskChar (Fin.cons false A) omega = maskChar A (Fin.tail omega) := by
  simp [maskChar]

@[simp] lemma maskChar_cons_true' {n : ℕ} (A : Fin n → Bool)
    (omega : Fin (n + 1) → Bool) :
    maskChar (Fin.cons true A) omega =
      cubeSign (omega 0) * maskChar A (Fin.tail omega) := by
  simp [maskChar]

theorem WalshCoeff.eval_ofMask :
    ∀ {n : ℕ} (c : (Fin n → Bool) → ℝ) (omega : Fin n → Bool),
      (ofMask c).eval omega = maskEval c omega
  | 0, c, omega => by
      unfold ofMask maskEval
      rw [Fintype.sum_unique]
      simp only [WalshCoeff.eval, maskChar, mul_one, Pi.default_def, Bool.default_bool]
      rw [Subsingleton.elim (fun _ : Fin 0 => false) default]
      exact congrArg c (Subsingleton.elim _ _)
  | n + 1, c, omega => by
      unfold ofMask WalshCoeff.eval maskEval
      rw [sum_fin_succ_masks]
      simp only [maskChar_cons_false', maskChar_cons_true']
      rw [eval_ofMask (fun A => c (Fin.cons false A)) (Fin.tail omega),
        eval_ofMask (fun A => c (Fin.cons true A)) (Fin.tail omega)]
      unfold maskEval
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro A hA
      ring

theorem WalshCoeff.energy_ofMask (r : ℕ) :
    ∀ {n : ℕ} (c : (Fin n → Bool) → ℝ),
      (ofMask c).energy r = maskEnergy r c
  | 0, c => by
      unfold ofMask maskEnergy WalshCoeff.energy
      rw [Fintype.sum_unique]
      simp only [maskDegree, pow_zero, one_mul, Pi.default_def, Bool.default_bool]
      rw [Subsingleton.elim (fun _ : Fin 0 => false) default]
      exact congrArg (fun x : ℝ => x ^ 2) (congrArg c (Subsingleton.elim _ _))
  | n + 1, c => by
      unfold ofMask WalshCoeff.energy maskEnergy
      rw [sum_fin_succ_masks]
      simp_rw [maskDegree_cons_false, maskDegree_cons_true]
      rw [energy_ofMask r (fun A => c (Fin.cons false A)),
        energy_ofMask r (fun A => c (Fin.cons true A))]
      unfold maskEnergy
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro A hA
      rw [pow_succ]
      ring

theorem mask_bonami (r : ℕ) (hr : 1 ≤ r) {n : ℕ}
    (c : (Fin n → Bool) → ℝ) :
    evenNormSq r (maskEval c) ≤ maskEnergy r c := by
  have heval : (WalshCoeff.ofMask c).eval = maskEval c := by
    funext omega
    exact WalshCoeff.eval_ofMask c omega
  rw [← heval, ← WalshCoeff.energy_ofMask r c]
  exact WalshCoeff.bonami r hr (WalshCoeff.ofMask c)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/Model.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520





abbrev Omega := ℕ → Bool


noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance coin_isProbabilityMeasure : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin, ENNReal.inv_two_add_inv_two]


noncomputable def μ : Measure Omega :=
  Measure.infinitePi fun _ : ℕ => coin

instance μ_isProbabilityMeasure : IsProbabilityMeasure μ := by
  dsimp [μ]
  infer_instance


theorem iIndepFun_coordinates :
    iIndepFun (fun p (omega : Omega) => omega p) μ := by
  simpa [μ] using
    (iIndepFun_infinitePi
      (P := fun _ : ℕ => coin)
      (X := fun _ : ℕ => id)
      (by fun_prop))


def ε (omega : Omega) (p : ℕ) : ℝ :=
  if omega p then 1 else -1

theorem measurable_ε (p : ℕ) : Measurable fun omega : Omega => ε omega p := by
  exact (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (measurable_pi_apply p)



theorem iIndepFun_ε : iIndepFun (fun p (omega : Omega) => ε omega p) μ := by
  simpa [ε, Function.comp_def] using
    iIndepFun_coordinates.comp
      (fun (_p : ℕ) (b : Bool) => if b then (1 : ℝ) else -1)
      (fun _p => measurable_of_finite _)

@[simp] theorem ε_sq (omega : Omega) (p : ℕ) : ε omega p ^ 2 = 1 := by
  simp [ε]

@[simp] theorem abs_ε (omega : Omega) (p : ℕ) : |ε omega p| = 1 := by
  simp only [ε]
  split <;> simp

theorem integrable_ε (p : ℕ) : Integrable (fun omega : Omega => ε omega p) μ := by
  apply Integrable.of_bound (measurable_ε p).aestronglyMeasurable 1
  exact ae_of_all μ fun omega => by simp


theorem integral_ε (p : ℕ) : ∫ omega, ε omega p ∂μ = 0 := by
  let g : Bool → ℝ := fun b => if b then 1 else -1
  have hmap : Measure.map (fun omega : Omega => omega p) μ = coin := by
    simpa [μ] using Measure.infinitePi_map_eval (fun _ : ℕ => coin) p
  calc
    (∫ omega, ε omega p ∂μ) = ∫ omega, g (omega p) ∂μ := by rfl
    _ = ∫ b, g b ∂Measure.map (fun omega : Omega => omega p) μ := by
      symm
      exact integral_map (measurable_pi_apply p).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ b, g b ∂coin := by rw [hmap]
    _ = 0 := by
      have hgfalse : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
        (integrable_dirac (f := g) (by simp)).smul_measure (by norm_num)
      have hgtrue : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
        (integrable_dirac (f := g) (by simp)).smul_measure (by norm_num)
      rw [coin, integral_add_measure hgfalse hgtrue,
        integral_smul_measure, integral_smul_measure]
      norm_num [g]






noncomputable def f (omega : Omega) (n : ℕ) : ℝ :=
  if Squarefree n then
    ∏ p ∈ n.primeFactors, ε omega p
  else
    0

@[simp] theorem f_eq_zero_of_not_squarefree (omega : Omega) {n : ℕ}
    (hn : ¬Squarefree n) :
    f omega n = 0 := by
  simp [f, hn]




@[simp] theorem f_eq_zero_of_prime_sq_dvd (omega : Omega) {n p : ℕ}
    (hp : p.Prime) (hdiv : p * p ∣ n) :
    f omega n = 0 := by
  apply f_eq_zero_of_not_squarefree
  intro hsquarefree
  exact (Nat.squarefree_iff_prime_squarefree.mp hsquarefree p hp) hdiv


theorem sum_f_eq_zero_of_prime_sq_dvd (omega : Omega) (s : Finset ℕ)
    (hs : ∀ n ∈ s, ∃ p, p.Prime ∧ p * p ∣ n) :
    ∑ n ∈ s, f omega n = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  rcases hs n hn with ⟨p, hp, hdiv⟩
  exact f_eq_zero_of_prime_sq_dvd omega hp hdiv

@[simp] theorem f_eq_prod_primeFactors_of_squarefree (omega : Omega) {n : ℕ}
    (hn : Squarefree n) :
    f omega n = ∏ p ∈ n.primeFactors, ε omega p := by
  simp [f, hn]

@[simp] theorem f_one (omega : Omega) : f omega 1 = 1 := by
  simp [f]


theorem f_mul_of_coprime (omega : Omega) {m n : ℕ} (hmn : m.Coprime n) :
    f omega (m * n) = f omega m * f omega n := by
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · simp only [f, if_pos ((Nat.squarefree_mul hmn).2 ⟨hm, hn⟩), if_pos hm, if_pos hn]
      rw [hmn.primeFactors_mul, Finset.prod_union hmn.disjoint_primeFactors]
    · simp [f, hm, hn, Nat.squarefree_mul hmn]
  · simp [f, hm, Nat.squarefree_mul hmn]


noncomputable def partialSum (omega : Omega) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, f omega (k + 1)

@[simp] theorem partialSum_zero (omega : Omega) : partialSum omega 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ (omega : Omega) (N : ℕ) :
    partialSum omega (N + 1) = partialSum omega N + f omega (N + 1) := by
  simp [partialSum, Finset.sum_range_succ]

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/Doob.lean.
section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520


noncomputable def finiteRunningMax (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ f k ω

section WeakToStrong

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {M : Ω → ℝ}






theorem weakMaximal_moment_mul_le (hM_nonneg : 0 ≤ M) (hM_meas : Measurable M)
    (hweak : ∀ t : ℝ≥0,
      (t : ℝ≥0∞) * μ {ω | (t : ℝ) ≤ M ω} ≤ ν {ω | (t : ℝ) ≤ M ω})
    {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (p - 1) * ∫⁻ ω, ENNReal.ofReal (M ω ^ p) ∂μ ≤
      ENNReal.ofReal p * ∫⁻ ω, ENNReal.ofReal (M ω ^ (p - 1)) ∂ν := by
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ
      (Eventually.of_forall hM_nonneg) hM_meas.aemeasurable (by linarith : 0 < p)]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ν
      (Eventually.of_forall hM_nonneg) hM_meas.aemeasurable (by linarith : 0 < p - 1)]
  calc
    _ = (ENNReal.ofReal (p - 1) * ENNReal.ofReal p) *
          ∫⁻ t in Ioi (0 : ℝ),
            μ {ω | t ≤ M ω} * ENNReal.ofReal (t ^ (p - 1)) := by ac_rfl
    _ ≤ (ENNReal.ofReal (p - 1) * ENNReal.ofReal p) *
          ∫⁻ t in Ioi (0 : ℝ),
            ν {ω | t ≤ M ω} * ENNReal.ofReal (t ^ (p - 2)) := by
      apply mul_le_mul_right
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have hw := hweak ⟨t, ht0.le⟩
      have hw' : ENNReal.ofReal t * μ {ω | t ≤ M ω} ≤ ν {ω | t ≤ M ω} := by
        let tN : ℝ≥0 := ⟨t, ht0.le⟩
        have heq : ENNReal.ofReal (tN : ℝ) = (tN : ℝ≥0∞) :=
          ENNReal.ofReal_coe_nnreal
        change ENNReal.ofReal t = _ at heq
        rw [heq]
        exact hw
      have hpow : ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 2)) := by
        rw [← ENNReal.ofReal_mul ht0.le]
        congr 1
        calc
          t ^ (p - 1) = t ^ (1 + (p - 2)) := by congr 1; ring
          _ = t ^ (1 : ℝ) * t ^ (p - 2) := Real.rpow_add ht0 1 (p - 2)
          _ = t * t ^ (p - 2) := by rw [Real.rpow_one]
      rw [hpow, mul_left_comm]
      calc
        _ = (ENNReal.ofReal t * μ {ω | t ≤ M ω}) *
            ENNReal.ofReal (t ^ (p - 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul_left hw' _
    _ = _ := by
      have hsub : p - 1 - 1 = p - 2 := by ring
      rw [hsub]
      ac_rfl

end WeakToStrong

section Doob

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝒜 : Filtration ℕ m₀} {f : ℕ → Ω → ℝ}


theorem memLp_finiteRunningMax {p : ℝ≥0∞} {n : ℕ}
    (hf : ∀ k ≤ n, MemLp (f k) p μ) : MemLp (finiteRunningMax f n) p μ := by
  unfold finiteRunningMax
  have hsup : MemLp ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f) p μ :=
    Finset.sup'_induction (p := fun g : Ω → ℝ ↦ MemLp g p μ)
      Finset.nonempty_range_add_one f
      (fun _ ha _ hb ↦ ha.sup hb) fun k hk ↦ hf k (by simpa using hk)
  refine hsup.ae_eq (Eventually.of_forall fun ω ↦ ?_)
  exact Finset.sup'_apply Finset.nonempty_range_add_one f ω


private theorem convexOn_univ_abs_pow (r : ℕ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ |x| ^ r) := by
  have habs : ConvexOn ℝ univ (fun x : ℝ ↦ |x|) := by
    have heq : (fun x : ℝ ↦ |x|) = (fun x : ℝ ↦ ‖x‖) :=
      funext fun x ↦ (Real.norm_eq_abs x).symm
    rw [heq]
    exact convexOn_univ_norm
  have himage : (fun x : ℝ ↦ |x|) '' univ = Ici 0 := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      exact abs_nonneg x
    · intro hy
      exact ⟨y, Set.mem_univ y, abs_of_nonneg hy⟩
  change ConvexOn ℝ univ ((fun y : ℝ ↦ y ^ r) ∘ fun x : ℝ ↦ |x|)
  apply ConvexOn.comp
  · rw [himage]
    exact convexOn_pow r
  · exact habs
  · rw [himage]
    exact pow_left_monotoneOn





theorem Martingale.abs_pow_submartingale [SigmaFiniteFiltration μ 𝒜]
    (hX : Martingale f 𝒜 μ) (r : ℕ)
    (hint : ∀ k, Integrable (fun ω ↦ |f k ω| ^ r) μ) :
    Submartingale (fun k ω ↦ |f k ω| ^ r) 𝒜 μ := by
  let φ : ℝ → ℝ := fun x ↦ |x| ^ r
  have hφ_cvx : ConvexOn ℝ univ φ := convexOn_univ_abs_pow r
  have hφ_cont : LowerSemicontinuous φ := by
    exact (continuous_abs.pow r).lowerSemicontinuous
  refine ⟨?_, ?_, hint⟩
  · intro k
    have heq : (fun ω ↦ |f k ω| ^ r) = (fun ω ↦ ‖f k ω‖ ^ r) :=
      funext fun ω ↦ by rw [Real.norm_eq_abs]
    change StronglyMeasurable[𝒜 k] (fun ω ↦ |f k ω| ^ r)
    rw [heq]
    exact (hX.stronglyAdapted k).norm.pow r
  · intro i j hij
    have hJensen := hφ_cvx.map_condExp_le_univ (𝒜.le i) hφ_cont
      (hX.integrable j) (hint j)
    filter_upwards [hX.condExp_ae_eq hij, hJensen] with ω hcond hJ
    change φ (μ[f j | 𝒜 i] ω) ≤ _ at hJ
    rw [hcond] at hJ
    exact hJ






theorem Submartingale.finiteRunningMax_moment_mul_le [IsFiniteMeasure μ]
    (hsub : Submartingale f 𝒜 μ) (hnonneg : 0 ≤ f) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ENNReal.ofReal (p - 1) *
        ∫⁻ ω, ENNReal.ofReal (finiteRunningMax f n ω ^ p) ∂μ ≤
      ENNReal.ofReal p *
        ∫⁻ ω, ENNReal.ofReal (finiteRunningMax f n ω ^ (p - 1))
          ∂μ.withDensity (fun ω ↦ ENNReal.ofReal (f n ω)) := by
  have hM_meas : Measurable (finiteRunningMax f n) := by
    exact Finset.measurable_range_sup'' fun k _ ↦
      (hsub.stronglyMeasurable k).measurable.le (𝒜.le k)
  have hM_nonneg : 0 ≤ finiteRunningMax f n := by
    intro ω
    exact (hnonneg 0 ω).trans (Finset.le_sup' (fun k ↦ f k ω) (by simp))
  refine weakMaximal_moment_mul_le hM_nonneg hM_meas ?_ hp
  intro t
  let s := {ω | (t : ℝ) ≤ finiteRunningMax f n ω}
  have hs : MeasurableSet s := measurableSet_le measurable_const hM_meas
  rw [withDensity_apply _ hs]
  rw [← ofReal_integral_eq_lintegral_ofReal (hsub.integrable n).integrableOn]
  · exact maximal_ineq hsub hnonneg n (ε := t)
  · exact ae_restrict_of_ae (Eventually.of_forall fun ω ↦ hnonneg n ω)


theorem Submartingale.finiteRunningMax_moment_mul_le' [IsFiniteMeasure μ]
    (hsub : Submartingale f 𝒜 μ) (hnonneg : 0 ≤ f) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ENNReal.ofReal (p - 1) *
        ∫⁻ ω, ENNReal.ofReal (finiteRunningMax f n ω ^ p) ∂μ ≤
      ENNReal.ofReal p * ∫⁻ ω,
        ENNReal.ofReal (f n ω) *
          ENNReal.ofReal (finiteRunningMax f n ω ^ (p - 1)) ∂μ := by
  have hfn_meas : Measurable (f n) :=
    (hsub.stronglyMeasurable n).measurable.le (𝒜.le n)
  have hM_meas : Measurable (finiteRunningMax f n) := by
    exact Finset.measurable_range_sup'' fun k _ ↦
      (hsub.stronglyMeasurable k).measurable.le (𝒜.le k)
  have hpow_meas : Measurable (fun ω ↦
      ENNReal.ofReal (finiteRunningMax f n ω ^ (p - 1))) := by
    apply Measurable.ennreal_ofReal
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).measurable.comp hM_meas
  have h := Submartingale.finiteRunningMax_moment_mul_le hsub hnonneg hp n
  rw [lintegral_withDensity_eq_lintegral_mul μ hfn_meas.ennreal_ofReal hpow_meas] at h
  simpa only [Pi.mul_apply] using h





theorem Submartingale.integral_sq_finiteRunningMax_le [IsFiniteMeasure μ]
    (hsub : Submartingale f 𝒜 μ) (hnonneg : 0 ≤ f) (n : ℕ)
    (hM : MemLp (finiteRunningMax f n) 2 μ) (hfn : MemLp (f n) 2 μ) :
    ∫ ω, finiteRunningMax f n ω ^ 2 ∂μ ≤
      4 * ∫ ω, f n ω ^ 2 ∂μ := by
  have hM_nonneg : 0 ≤ finiteRunningMax f n := by
    intro ω
    exact (hnonneg 0 ω).trans (Finset.le_sup' (fun k ↦ f k ω) (by simp))
  have hM_sq_nonneg : 0 ≤ᵐ[μ] fun ω ↦ finiteRunningMax f n ω ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hfn_sq_nonneg : 0 ≤ᵐ[μ] fun ω ↦ f n ω ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hprod_nonneg : 0 ≤ᵐ[μ] fun ω ↦ f n ω * finiteRunningMax f n ω :=
    Eventually.of_forall fun ω ↦ mul_nonneg (hnonneg n ω) (hM_nonneg ω)
  have hprod_int : Integrable (fun ω ↦ f n ω * finiteRunningMax f n ω) μ := by
    exact hfn.integrable_mul hM
  have hlin_prod :
      ∫⁻ ω, ENNReal.ofReal (f n ω) *
          ENNReal.ofReal (finiteRunningMax f n ω) ∂μ =
        ENNReal.ofReal (∫ ω, f n ω * finiteRunningMax f n ω ∂μ) := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (f n ω * finiteRunningMax f n ω) ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        exact (ENNReal.ofReal_mul (hnonneg n ω)).symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg).symm
  have hcore := Submartingale.finiteRunningMax_moment_mul_le'
    hsub hnonneg (p := (2 : ℝ)) (by norm_num) n
  norm_num [Real.rpow_two] at hcore
  rw [← ofReal_integral_eq_lintegral_ofReal hM.integrable_sq hM_sq_nonneg, hlin_prod] at hcore
  have hcore_real :
      ∫ ω, finiteRunningMax f n ω ^ 2 ∂μ ≤
        2 * ∫ ω, f n ω * finiteRunningMax f n ω ∂μ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hcore
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (integral_nonneg_of_ae hprod_nonneg))).mp hcore
  have hholder :
      ∫ ω, f n ω * finiteRunningMax f n ω ∂μ ≤
        (∫ ω, f n ω ^ 2 ∂μ).sqrt *
          (∫ ω, finiteRunningMax f n ω ^ 2 ∂μ).sqrt := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      (integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := μ)
      (Real.holderConjugate_iff.mpr (by norm_num))
      (Eventually.of_forall fun ω ↦ hnonneg n ω)
      (Eventually.of_forall hM_nonneg) (by simpa using hfn) (by simpa using hM))
  have hA_nonneg : 0 ≤ ∫ ω, finiteRunningMax f n ω ^ 2 ∂μ :=
    integral_nonneg_of_ae hM_sq_nonneg
  have hB_nonneg : 0 ≤ ∫ ω, f n ω ^ 2 ∂μ :=
    integral_nonneg_of_ae hfn_sq_nonneg
  nlinarith [sq_nonneg
    ((∫ ω, finiteRunningMax f n ω ^ 2 ∂μ).sqrt -
      2 * (∫ ω, f n ω ^ 2 ∂μ).sqrt),
    Real.sq_sqrt hA_nonneg, Real.sq_sqrt hB_nonneg,
    Real.sqrt_nonneg (∫ ω, finiteRunningMax f n ω ^ 2 ∂μ),
    Real.sqrt_nonneg (∫ ω, f n ω ^ 2 ∂μ)]


theorem Submartingale.integral_sq_finiteRunningMax_le_of_terminal [IsFiniteMeasure μ]
    (hsub : Submartingale f 𝒜 μ) (hnonneg : 0 ≤ f) (n : ℕ)
    (hfn : MemLp (f n) 2 μ) :
    ∫ ω, finiteRunningMax f n ω ^ 2 ∂μ ≤
      4 * ∫ ω, f n ω ^ 2 ∂μ := by
  apply Submartingale.integral_sq_finiteRunningMax_le hsub hnonneg n _ hfn
  apply memLp_finiteRunningMax
  intro k hk
  have hce : MemLp (μ[f n | 𝒜 k]) 2 μ := hfn.condExp (by norm_num)
  refine hce.mono' (hsub.integrable k).aestronglyMeasurable ?_
  filter_upwards [hsub.ae_le_condExp hk] with ω hle
  simpa only [Real.norm_of_nonneg (hnonneg k ω)] using hle






theorem Martingale.integral_sq_finiteRunningMax_abs_pow_le
    [IsFiniteMeasure μ] [SigmaFiniteFiltration μ 𝒜]
    (hX : Martingale f 𝒜 μ) (r n : ℕ)
    (hint : ∀ k, Integrable (fun ω ↦ |f k ω| ^ r) μ)
    (hterminal : MemLp (fun ω ↦ |f n ω| ^ r) 2 μ) :
    ∫ ω, finiteRunningMax (fun k ω ↦ |f k ω| ^ r) n ω ^ 2 ∂μ ≤
      4 * ∫ ω, |f n ω| ^ (2 * r) ∂μ := by
  have hY := Martingale.abs_pow_submartingale hX r hint
  have h := Submartingale.integral_sq_finiteRunningMax_le_of_terminal hY
    (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) n hterminal
  simpa only [← pow_mul, Nat.mul_comm r 2] using h

end Doob

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ScalingIntegral.lean.
section

open MeasureTheory Set

namespace Erdos
namespace Problem520



theorem integral_comp_div_Ioi (g : ℝ → ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ z in Ioi (0 : ℝ), g (z / d)) =
      d * ∫ w in Ioi (0 : ℝ), g w := by
  simpa only [div_eq_mul_inv, mul_comm, inv_inv, mul_zero,
      smul_eq_mul] using
    (integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hd))












theorem integral_comp_div_mul_inv_sq_Ioi (g : ℝ → ℝ) {d : ℝ}
    (hd : 0 < d) :
    (∫ z in Ioi (0 : ℝ), g (z / d) / z ^ 2) =
      d⁻¹ * ∫ w in Ioi (0 : ℝ), g w / w ^ 2 := by
  have hscale := integral_comp_div_Ioi (fun w : ℝ => g w / w ^ 2) hd
  calc
    (∫ z in Ioi (0 : ℝ), g (z / d) / z ^ 2)
        = ∫ z in Ioi (0 : ℝ), d⁻¹ ^ 2 * (g (z / d) / (z / d) ^ 2) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro z hz
            have hz0 : z ≠ 0 := ne_of_gt hz
            field_simp [hd.ne', hz0]
    _ = d⁻¹ ^ 2 * ∫ z in Ioi (0 : ℝ), g (z / d) / (z / d) ^ 2 := by
          rw [integral_const_mul]
    _ = d⁻¹ ^ 2 * (d * ∫ w in Ioi (0 : ℝ), g w / w ^ 2) := by
          rw [hscale]
    _ = d⁻¹ * ∫ w in Ioi (0 : ℝ), g w / w ^ 2 := by
          field_simp [hd.ne']

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ThinBlock.lean.
section

open Filter MeasureTheory
open scoped Topology

namespace Erdos
namespace Problem520








structure ThinBlockData (Ω : Type*) [MeasurableSpace Ω] where
  
  J : ℕ → ℕ
  
  filtration : ℕ → ℕ → MeasurableSpace Ω
  filtration_le : ∀ ell j, filtration ell j ≤ ‹MeasurableSpace Ω›
  
  U : ℕ → ℕ → Ω → ℝ
  
  I : ℕ → ℕ → Ω → ℝ








def ThinPrimeBlockMomentBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (d : ThinBlockData Ω) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ ell j omega, 0 ≤ d.U ell j omega) ∧
    ∀ ell : ℕ, 1 ≤ ell →
      ∀ j : ℕ, 1 ≤ j → j ≤ d.J ell →
        ∀ r : ℕ, 2 ≤ r →
          Integrable (fun omega => d.U ell j omega ^ r) μ ∧
          ∀ᵐ omega ∂μ,
            (μ[(fun omega => d.U ell j omega ^ r) |
                d.filtration ell (j - 1)] omega) ^ (1 / (r : ℝ))
              ≤ C * Real.exp (C * r / ell) * d.I ell (j - 1) omega





theorem summable_polynomial_mul_two_pow (K : ℕ) :
    Summable (fun ell : ℕ =>
      (ell : ℝ) ^ K * (1 / 2 : ℝ) ^ ell) := by
  exact summable_pow_mul_geometric_of_norm_lt_one K (by norm_num)



theorem summable_const_mul_polynomial_mul_two_pow (C : ℝ) (K : ℕ) :
    Summable (fun ell : ℕ =>
      C * ((ell : ℝ) ^ K * (1 / 2 : ℝ) ^ ell)) :=
  (summable_polynomial_mul_two_pow K).mul_left C

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/External/Sieve/AuxResults.lean.
section

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

-/









noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset


namespace ArithmeticFunction.IsMultiplicative

variable {R : Type*}

theorem prod_factors_of_mult (f : ArithmeticFunction ℝ)
    (h_mult : ArithmeticFunction.IsMultiplicative f) {l : ℕ} (hl : Squarefree l) :
    ∏ a ∈ l.primeFactors, f a = f l := by
  rw [←IsMultiplicative.map_prod_of_subset_primeFactors h_mult l _ Finset.Subset.rfl,
    Nat.prod_primeFactors_of_squarefree hl]

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)


theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  simpa only [sub_zero] using inv_sub_antitoneOn_gt (R := R) 0

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · rfl
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith


theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_ 
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP


end Aux

end

-- Adapted from Erdos/Problem520/HarperVerticalMesh.lean.
section

open Finset Set

namespace Erdos.Problem520















def harperVerticalMeshSpacing (δ : ℝ) (j : ℕ) : ℝ :=
  ((2 ^ j : ℕ) : ℝ) * δ

theorem harperVerticalMeshSpacing_pos {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    0 < harperVerticalMeshSpacing δ j := by
  unfold harperVerticalMeshSpacing
  positivity

theorem harperVerticalMeshSpacing_add (δ : ℝ) (j k : ℕ) :
    harperVerticalMeshSpacing δ (j + k) =
      ((2 ^ k : ℕ) : ℝ) * harperVerticalMeshSpacing δ j := by
  unfold harperVerticalMeshSpacing
  rw [pow_add]
  norm_num
  ring


noncomputable def harperRoundDown (spacing t : ℝ) : ℝ :=
  (⌊t / spacing⌋ : ℝ) * spacing


noncomputable def harperVerticalMeshPoint (δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  harperRoundDown (harperVerticalMeshSpacing δ j) t

theorem harperRoundDown_le {spacing : ℝ} (hspacing : 0 < spacing) (t : ℝ) :
    harperRoundDown spacing t ≤ t := by
  have h := Int.sub_floor_div_mul_nonneg t hspacing
  unfold harperRoundDown
  linarith

theorem sub_harperRoundDown_nonneg {spacing : ℝ}
    (hspacing : 0 < spacing) (t : ℝ) :
    0 ≤ t - harperRoundDown spacing t := by
  exact sub_nonneg.mpr (harperRoundDown_le hspacing t)

theorem sub_harperRoundDown_lt {spacing : ℝ}
    (hspacing : 0 < spacing) (t : ℝ) :
    t - harperRoundDown spacing t < spacing := by
  exact Int.sub_floor_div_mul_lt t hspacing

theorem harperVerticalMeshPoint_le {δ : ℝ} (hδ : 0 < δ)
    (j : ℕ) (t : ℝ) :
    harperVerticalMeshPoint δ j t ≤ t := by
  exact harperRoundDown_le (harperVerticalMeshSpacing_pos hδ j) t

theorem sub_harperVerticalMeshPoint_nonneg {δ : ℝ} (hδ : 0 < δ)
    (j : ℕ) (t : ℝ) :
    0 ≤ t - harperVerticalMeshPoint δ j t := by
  exact sub_harperRoundDown_nonneg (harperVerticalMeshSpacing_pos hδ j) t


theorem sub_harperVerticalMeshPoint_lt_spacing {δ : ℝ} (hδ : 0 < δ)
    (j : ℕ) (t : ℝ) :
    t - harperVerticalMeshPoint δ j t < harperVerticalMeshSpacing δ j := by
  exact sub_harperRoundDown_lt (harperVerticalMeshSpacing_pos hδ j) t

theorem abs_sub_harperVerticalMeshPoint_lt_spacing {δ : ℝ} (hδ : 0 < δ)
    (j : ℕ) (t : ℝ) :
    |t - harperVerticalMeshPoint δ j t| <
      harperVerticalMeshSpacing δ j := by
  rw [abs_of_nonneg (sub_harperVerticalMeshPoint_nonneg hδ j t)]
  exact sub_harperVerticalMeshPoint_lt_spacing hδ j t





theorem harperRoundDown_natMul (s : ℝ) (hs : s ≠ 0) (m : ℕ) (hm : 0 < m)
    (t : ℝ) :
    harperRoundDown ((m : ℝ) * s) (harperRoundDown s t) =
      harperRoundDown ((m : ℝ) * s) t := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hleft :
      ((⌊t / s⌋ : ℝ) * s) / ((m : ℝ) * s) =
        (⌊t / s⌋ : ℝ) / (m : ℝ) := by
    field_simp
  have hright :
      t / ((m : ℝ) * s) = (t / s) / (m : ℝ) := by
    field_simp
  unfold harperRoundDown
  rw [hleft, hright, Int.floor_div_natCast, Int.floor_intCast,
    Int.floor_div_natCast]


theorem harperVerticalMeshPoint_nested {δ : ℝ} (hδ : 0 < δ)
    {j k : ℕ} (hjk : j ≤ k) (t : ℝ) :
    harperVerticalMeshPoint δ k (harperVerticalMeshPoint δ j t) =
      harperVerticalMeshPoint δ k t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  unfold harperVerticalMeshPoint
  rw [harperVerticalMeshSpacing_add]
  apply harperRoundDown_natMul
  · exact ne_of_gt (harperVerticalMeshSpacing_pos hδ j)
  · positivity


theorem harperVerticalMeshPoint_eq_of_point_eq {δ : ℝ} (hδ : 0 < δ)
    {j k : ℕ} (hjk : j ≤ k) {t u : ℝ}
    (h : harperVerticalMeshPoint δ j t =
      harperVerticalMeshPoint δ j u) :
    harperVerticalMeshPoint δ k t = harperVerticalMeshPoint δ k u := by
  rw [← harperVerticalMeshPoint_nested hδ hjk t,
    ← harperVerticalMeshPoint_nested hδ hjk u, h]




noncomputable def harperVerticalMeshGrid
    (δ : ℝ) (j N : ℕ) : Finset ℝ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).image
    (fun z : ℤ ↦ (z : ℝ) * harperVerticalMeshSpacing δ j)


noncomputable def harperVerticalMeshGridOn
    (δ : ℝ) (j : ℕ) (R : ℝ) : Finset ℝ :=
  harperVerticalMeshGrid δ j
    ⌈R / harperVerticalMeshSpacing δ j⌉₊


theorem card_harperVerticalMeshGrid_le (δ : ℝ) (j N : ℕ) :
    (harperVerticalMeshGrid δ j N).card ≤ 2 * N + 1 := by
  unfold harperVerticalMeshGrid
  calc
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image
        (fun z : ℤ ↦ (z : ℝ) * harperVerticalMeshSpacing δ j)).card ≤
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).card :=
      Finset.card_image_le
    _ = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega


theorem card_harperVerticalMeshGridOn_le (δ : ℝ) (j : ℕ) (R : ℝ) :
    (harperVerticalMeshGridOn δ j R).card ≤
      2 * ⌈R / harperVerticalMeshSpacing δ j⌉₊ + 1 := by
  exact card_harperVerticalMeshGrid_le δ j _



theorem harperVerticalMeshPoint_mem_grid_of_abs_le {δ : ℝ} (hδ : 0 < δ)
    (j N : ℕ) {t : ℝ}
    (ht : |t| ≤ (N : ℝ) * harperVerticalMeshSpacing δ j) :
    harperVerticalMeshPoint δ j t ∈ harperVerticalMeshGrid δ j N := by
  let s := harperVerticalMeshSpacing δ j
  have hs : 0 < s := harperVerticalMeshSpacing_pos hδ j
  have htLower : -(N : ℝ) * s ≤ t := by
    have := neg_abs_le t
    linarith
  have htUpper : t ≤ (N : ℝ) * s := by
    exact (le_abs_self t).trans ht
  have hindexLower : (-(N : ℤ) : ℤ) ≤ ⌊t / s⌋ := by
    rw [Int.le_floor]
    have hdiv : -(N : ℝ) ≤ t / s := by
      rw [le_div_iff₀ hs]
      simpa only [neg_mul] using htLower
    exact_mod_cast hdiv
  have hindexUpper : ⌊t / s⌋ ≤ (N : ℤ) := by
    have hdiv : t / s ≤ (N : ℝ) := by
      rw [div_le_iff₀ hs]
      exact htUpper
    have hlt : t / s < ((N : ℤ) + 1 : ℤ) := by
      exact_mod_cast (lt_of_le_of_lt hdiv (by norm_num : (N : ℝ) < N + 1))
    have := (Int.floor_lt).2 hlt
    omega
  unfold harperVerticalMeshPoint harperVerticalMeshGrid harperRoundDown
  rw [Finset.mem_image]
  refine ⟨⌊t / s⌋, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    exact ⟨hindexLower, hindexUpper⟩
  · rfl


theorem harperVerticalMeshPoint_mem_gridOn_of_abs_le {δ : ℝ} (hδ : 0 < δ)
    (j : ℕ) {R t : ℝ} (ht : |t| ≤ R) :
    harperVerticalMeshPoint δ j t ∈ harperVerticalMeshGridOn δ j R := by
  have hs := harperVerticalMeshSpacing_pos hδ j
  have hcover : R ≤
      (⌈R / harperVerticalMeshSpacing δ j⌉₊ : ℝ) *
        harperVerticalMeshSpacing δ j := by
    exact (div_le_iff₀ hs).mp (Nat.le_ceil
      (R / harperVerticalMeshSpacing δ j))
  unfold harperVerticalMeshGridOn
  apply harperVerticalMeshPoint_mem_grid_of_abs_le hδ
  exact ht.trans hcover

end Erdos.Problem520

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapCoordinates.lean.
section

open MeasureTheory Set Finset
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section




def candidateGapCoordinates (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun t i := if h : i.val + 1 < n then t ⟨i.val + 1, h⟩ - t i else t i
  map_add' x y := by
    funext i
    dsimp
    split_ifs <;> ring
  map_smul' c x := by
    funext i
    dsimp
    split_ifs <;> ring

theorem candidateGapCoordinates_apply_gap (n : ℕ) (t : Fin (n + 1) → ℝ) (i : Fin n) :
    candidateGapCoordinates (n + 1) t i.castSucc = t i.succ - t i.castSucc := by
  change (if h : i.val + 1 < n + 1 then t ⟨i.val + 1, h⟩ - t i.castSucc
    else t i.castSucc) = _
  rw [dif_pos (by omega : i.val + 1 < n + 1)]
  rfl

theorem candidateGapCoordinates_apply_last (n : ℕ) (t : Fin (n + 1) → ℝ) :
    candidateGapCoordinates (n + 1) t (Fin.last n) = t (Fin.last n) := by
  simp [candidateGapCoordinates]

private theorem gapCoordinates_abs_det (n : ℕ) :
    |LinearMap.det (candidateGapCoordinates n)| = 1 := by
  let A := LinearMap.toMatrix' (candidateGapCoordinates n)
  have htri : A.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    change candidateGapCoordinates n (Pi.single j 1) i = 0
    dsimp [candidateGapCoordinates]
    split_ifs with h
    · have hji : j ≠ i := ne_of_lt hij
      have hjn : j ≠ (⟨i.val + 1, h⟩ : Fin n) := by
        intro he
        have he' : j.val = i.val + 1 := congrArg Fin.val he
        have hj' : j.val < i.val := hij
        omega
      simp [Ne.symm hji, Ne.symm hjn]
    · simp [ne_of_gt hij]
  have hdiag (i : Fin n) : |A i i| = 1 := by
    change |candidateGapCoordinates n (Pi.single i 1) i| = 1
    dsimp [candidateGapCoordinates]
    split_ifs with h
    · have hne : i ≠ (⟨i.val + 1, h⟩ : Fin n) := by
        intro he
        have he' : i.val = i.val + 1 := congrArg Fin.val he
        omega
      simp [Ne.symm hne]
    · simp
  rw [← LinearMap.det_toMatrix', Matrix.det_of_upperTriangular htri, Finset.abs_prod]
  simp_rw [hdiag]
  simp

private theorem gapCoordinates_continuous (n : ℕ) :
    Continuous (candidateGapCoordinates n) := LinearMap.continuous_on_pi _

private theorem gapCoordinates_det_ne_zero (n : ℕ) :
    LinearMap.det (candidateGapCoordinates n) ≠ 0 := by
  intro h
  have ha := gapCoordinates_abs_det n
  rw [h, abs_zero] at ha
  norm_num at ha



theorem candidate_measurePreserving_gapCoordinates (n : ℕ) :
    MeasurePreserving (candidateGapCoordinates n) volume volume := by
  refine ⟨(gapCoordinates_continuous n).measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (gapCoordinates_det_ne_zero n),
    abs_inv, gapCoordinates_abs_det, inv_one, ENNReal.ofReal_one, one_smul]

theorem candidate_measurableEmbedding_gapCoordinates (n : ℕ) :
    MeasurableEmbedding (candidateGapCoordinates n) := by
  apply (gapCoordinates_continuous n).measurableEmbedding
  apply LinearMap.ker_eq_bot.mp
  by_contra h
  exact gapCoordinates_det_ne_zero n (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)


theorem candidate_integral_gapCoordinates (n : ℕ) (F : (Fin n → ℝ) → ℝ) :
    (∫ t, F (candidateGapCoordinates n t)) = ∫ g, F g :=
  (candidate_measurePreserving_gapCoordinates n).integral_comp
    (candidate_measurableEmbedding_gapCoordinates n) F




theorem candidateGapCoordinates_mem_box (n : ℕ) {M : ℝ} (t : Fin n → ℝ)
    (ht : Monotone t) (hM : ∀ i, t i ∈ Icc (0 : ℝ) M) :
    candidateGapCoordinates n t ∈ Set.univ.pi (fun _ => Icc (0 : ℝ) M) := by
  intro i _
  dsimp [candidateGapCoordinates]
  split_ifs with h
  · have hij : i ≤ (⟨i.val + 1, h⟩ : Fin n) := by
      apply Fin.le_iff_val_le_val.mpr
      simp
    have hm := ht hij
    have hi := hM i
    have hj := hM ⟨i.val + 1, h⟩
    exact ⟨by linarith, by linarith [hi.1, hj.2]⟩
  · exact hM i


def candidateOrderedHeightBox (n : ℕ) (M : ℝ) : Set (Fin n → ℝ) :=
  {t | Monotone t ∧ ∀ i, t i ∈ Icc (0 : ℝ) M}

theorem candidate_measurableSet_orderedHeightBox (n : ℕ) (M : ℝ) :
    MeasurableSet (candidateOrderedHeightBox n M) := by
  have hm (i j : Fin n) :
      MeasurableSet {t : Fin n → ℝ | i ≤ j → t i ≤ t j} := by
    by_cases h : i ≤ j
    · simpa only [h, true_implies] using
        (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
    · simp [h]
  have hb (i : Fin n) : MeasurableSet {t : Fin n → ℝ | t i ∈ Icc (0 : ℝ) M} :=
    measurableSet_Icc.preimage (measurable_pi_apply i)
  simpa only [candidateOrderedHeightBox, Monotone, setOf_and, setOf_forall] using
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => hm i j).inter
      (MeasurableSet.iInter hb)




theorem candidate_integral_orderedHeightBox_le_gap_box (n : ℕ) (M : ℝ)
    (f F : (Fin n → ℝ) → ℝ)
    (hfi : IntegrableOn f (candidateOrderedHeightBox n M))
    (hFi : IntegrableOn F (Set.univ.pi (fun _ => Icc (0 : ℝ) M)))
    (hF : ∀ g ∈ Set.univ.pi (fun _ => Icc (0 : ℝ) M), 0 ≤ F g)
    (hbound : ∀ t ∈ candidateOrderedHeightBox n M, f t ≤ F (candidateGapCoordinates n t)) :
    (∫ t in candidateOrderedHeightBox n M, f t) ≤
      ∫ g in Set.univ.pi (fun _ => Icc (0 : ℝ) M), F g := by
  let Q : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Icc (0 : ℝ) M)
  have hD := candidate_measurableSet_orderedHeightBox n M
  have hQ : MeasurableSet Q := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Icc
  have hQi : Integrable (Q.indicator F) := (integrable_indicator_iff hQ).mpr hFi
  have hcomp := (candidate_measurePreserving_gapCoordinates n).integrable_comp_of_integrable hQi
  change (∫ t in candidateOrderedHeightBox n M, f t) ≤ ∫ g in Q, F g
  rw [← integral_indicator hD, ← integral_indicator hQ,
    ← candidate_integral_gapCoordinates n (Q.indicator F)]
  apply integral_mono ((integrable_indicator_iff hD).mpr hfi) hcomp
  intro t
  by_cases ht : t ∈ candidateOrderedHeightBox n M
  · have hg : candidateGapCoordinates n t ∈ Q := candidateGapCoordinates_mem_box n t ht.1 ht.2
    simpa only [Function.comp_apply, indicator_of_mem ht, indicator_of_mem hg] using hbound t ht
  · rw [indicator_of_notMem ht]
    exact indicator_nonneg (fun g hg => hF g hg) _

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceGap.lean.
section

open Finset
open scoped BigOperators

namespace Erdos.Problem1144



def candidateSignedGapCoefficient (ε : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1), ε i



theorem candidate_signedGapCoefficient_mod_two (ε : ℕ → ℤ) (j : ℕ)
    (hε : ∀ i < j + 1, ε i = 1 ∨ ε i = -1) :
    candidateSignedGapCoefficient ε j % 2 = ((j + 1 : ℕ) : ℤ) % 2 := by
  unfold candidateSignedGapCoefficient
  rw [Finset.sum_int_mod]
  have hsum : (∑ i ∈ Finset.range (j + 1), ε i % 2) =
      ∑ _i ∈ Finset.range (j + 1), (1 : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases hε i (Finset.mem_range.mp hi) with h | h <;> norm_num [h]
  rw [hsum]
  simp


theorem candidate_signedGapCoefficient_even_index_ne_zero
    (ε : ℕ → ℤ) (r : ℕ) (hε : ∀ i < 2 * r + 1, ε i = 1 ∨ ε i = -1) :
    candidateSignedGapCoefficient ε (2 * r) ≠ 0 := by
  have h := candidate_signedGapCoefficient_mod_two ε (2 * r) hε
  intro hz
  rw [hz] at h
  norm_num [Int.add_emod, Int.mul_emod] at h



theorem candidate_signedGapCoefficient_nonzero_card_ge
    (k : ℕ) (ε : ℕ → ℤ) (hε : ∀ i < 2 * k, ε i = 1 ∨ ε i = -1) :
    k ≤ ((Finset.range (2 * k - 1)).filter
      (fun j => candidateSignedGapCoefficient ε j ≠ 0)).card := by
  have hmap : Set.MapsTo (fun r : ℕ => 2 * r) (↑(Finset.range k))
      (↑((Finset.range (2 * k - 1)).filter
        (fun j => candidateSignedGapCoefficient ε j ≠ 0))) := by
    intro r hr
    have hrk := Finset.mem_range.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by change 2 * r < 2 * k - 1; omega), ?_⟩
    exact candidate_signedGapCoefficient_even_index_ne_zero ε r
      (fun i hi => hε i (by omega))
  have hcard := Finset.card_le_card_of_injOn (fun r : ℕ => 2 * r) hmap
    (by intro r hr s hs heq; change 2 * r = 2 * s at heq; omega)
  simpa only [Finset.card_range] using hcard



theorem candidate_signedGapCoefficient_zero_card_le
    (k : ℕ) (ε : ℕ → ℤ) (hε : ∀ i < 2 * k, ε i = 1 ∨ ε i = -1) :
    ((Finset.range (2 * k - 1)).filter
      (fun j => candidateSignedGapCoefficient ε j = 0)).card ≤ k - 1 := by
  have hnonzero := candidate_signedGapCoefficient_nonzero_card_ge k ε hε
  have htotal := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 * k - 1)) (fun j => candidateSignedGapCoefficient ε j = 0)
  change ((Finset.range (2 * k - 1)).filter
      (fun j => candidateSignedGapCoefficient ε j = 0)).card +
    ((Finset.range (2 * k - 1)).filter
      (fun j => candidateSignedGapCoefficient ε j ≠ 0)).card = _ at htotal
  rw [Finset.card_range] at htotal
  omega




theorem candidate_signedGap_dichotomy
    (k : ℕ) (ε : ℕ → ℤ) (hε : ∀ i < 2 * k, ε i = 1 ∨ ε i = -1)
    (S : Finset ℕ) :
    k ≤ S.card ∨ ∃ j ∈ Finset.range (2 * k - 1), j ∉ S ∧
      candidateSignedGapCoefficient ε j ≠ 0 := by
  classical
  by_cases hS : k ≤ S.card
  · exact Or.inl hS
  · right
    by_contra h
    push_neg at h
    have hsub : ((Finset.range (2 * k - 1)).filter
        (fun j => candidateSignedGapCoefficient ε j ≠ 0)) ⊆ S := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      by_contra hjS
      exact hj'.2 (h j hj'.1 hjS)
    have hcard := Finset.card_le_card hsub
    have hn := candidate_signedGapCoefficient_nonzero_card_ge k ε hε
    omega





theorem candidate_signedGap_small_or_nonzero_large
    (k : ℕ) (ε : ℕ → ℤ) (hε : ∀ i < 2 * k, ε i = 1 ∨ ε i = -1)
    (t : ℕ → ℝ) (δ : ℝ) :
    k ≤ ((Finset.range (2 * k - 1)).filter
      (fun j => t (j + 1) - t j ≤ δ)).card ∨
    ∃ j ∈ Finset.range (2 * k - 1), δ < t (j + 1) - t j ∧
      (1 : ℤ) ≤ |candidateSignedGapCoefficient ε j| := by
  classical
  rcases candidate_signedGap_dichotomy k ε hε
      ((Finset.range (2 * k - 1)).filter (fun j => t (j + 1) - t j ≤ δ)) with h | h
  · exact Or.inl h
  · obtain ⟨j, hj, hjS, hc⟩ := h
    right
    exact ⟨j, hj, lt_of_not_ge (fun hgap => hjS (Finset.mem_filter.mpr ⟨hj, hgap⟩)),
      Int.one_le_abs hc⟩




theorem candidate_signedHeights_eq_endpoint_sub_gaps
    (n : ℕ) (ε : ℕ → ℤ) (t : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (ε i : ℝ) * t i) =
      ((∑ i ∈ Finset.range n, ε i : ℤ) : ℝ) * t (n - 1) -
        ∑ j ∈ Finset.range (n - 1),
          (candidateSignedGapCoefficient ε j : ℝ) * (t (j + 1) - t j) := by
  have h := Finset.sum_range_by_parts t (fun i => (ε i : ℝ)) n
  simpa only [smul_eq_mul, ← Int.cast_sum, mul_comm, candidateSignedGapCoefficient] using h



theorem candidate_balanced_signedHeights_eq_neg_gaps
    (n : ℕ) (ε : ℕ → ℤ) (t : ℕ → ℝ)
    (hbalance : (∑ i ∈ Finset.range n, ε i) = 0) :
    (∑ i ∈ Finset.range n, (ε i : ℝ) * t i) =
      -∑ j ∈ Finset.range (n - 1),
        (candidateSignedGapCoefficient ε j : ℝ) * (t (j + 1) - t j) := by
  rw [candidate_signedHeights_eq_endpoint_sub_gaps, hbalance]
  simp

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceSlice.lean.
section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144


def candidateAffineResonanceSlice (a b : ℝ) (m : ℤ) (ε : ℝ) : Set ℝ :=
  {x | |a * x + b - (m : ℝ)| ≤ ε}

theorem candidate_measurableSet_affineResonanceSlice (a b : ℝ) (m : ℤ) (ε : ℝ) :
    MeasurableSet (candidateAffineResonanceSlice a b m ε) :=
  measurableSet_le (((measurable_const.mul measurable_id).add measurable_const).sub
    measurable_const).abs measurable_const


theorem candidate_volume_affineResonanceSlice {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) (m : ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (candidateAffineResonanceSlice a b m ε) = ENNReal.ofReal (2 * ε / |a|) := by
  have heq : candidateAffineResonanceSlice a b m ε =
      (fun x : ℝ => a * x) ⁻¹' Icc ((m : ℝ) - b - ε) ((m : ℝ) - b + ε) := by
    ext x
    simp only [candidateAffineResonanceSlice, mem_setOf_eq, mem_preimage, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [heq, Real.volume_preimage_mul_left ha, Real.volume_Icc,
    show (m : ℝ) - b + ε - ((m : ℝ) - b - ε) = 2 * ε by ring,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv]
  ring



theorem candidate_integrableOn_positiveGapWeight {δ l u : ℝ}
    (hδ : 0 < δ) (hδl : δ ≤ l) (w : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ x ∈ Icc l u, 0 ≤ w x) (hb : ∀ x ∈ Icc l u, w x ≤ 1 / x) :
    IntegrableOn w (Icc l u) := by
  apply Integrable.of_bound hw.aestronglyMeasurable (1 / δ)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx)]
  exact (hb x hx).trans (one_div_le_one_div_of_le hδ (hδl.trans hx.1))



theorem candidate_integral_boundedGap_resonanceSlice_le {a l u ε K : ℝ}
    (ha : a ≠ 0) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (b : ℝ) (m : ℤ) (w : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ x ∈ Icc l u, 0 ≤ w x) (hb : ∀ x ∈ Icc l u, w x ≤ K) :
    (∫ x in Icc l u, (candidateAffineResonanceSlice a b m ε).indicator w x) ≤
      (2 * ε / |a|) * K := by
  let S := candidateAffineResonanceSlice a b m ε
  have hS : MeasurableSet S := candidate_measurableSet_affineResonanceSlice a b m ε
  have hi : IntegrableOn w (Icc l u) := by
    apply Integrable.of_bound hw.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx)]
    exact hb x hx
  have hpoint : ∀ x ∈ Icc l u, S.indicator w x ≤ S.indicator (fun _ => K) x := by
    intro x hx
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
      exact hb x hx
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS]
  have h := setIntegral_mono_on (hi.indicator hS)
    ((integrableOn_const (s := Icc l u) (C := K)
      (by rw [Real.volume_Icc]; finiteness)).indicator hS) measurableSet_Icc hpoint
  apply h.trans
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, measureReal_restrict_apply hS]
  have hvol := candidate_volume_affineResonanceSlice ha b m hε
  have hfinite : volume S ≠ ⊤ := by rw [show S = _ from rfl, hvol]; finiteness
  have hmono := measureReal_mono (s₁ := S ∩ Icc l u) (s₂ := S) inter_subset_left hfinite
  calc
    _ ≤ volume.real S * K := mul_le_mul_of_nonneg_right hmono hK
    _ = _ := by rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]



theorem candidate_integral_reciprocalGapEnvelope_resonanceSlice_le {a δ l u ε A B : ℝ}
    (ha : a ≠ 0) (hδ : 0 < δ) (hδl : δ ≤ l) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (b : ℝ) (m : ℤ)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ x ∈ Icc l u, 0 ≤ w x) (hb : ∀ x ∈ Icc l u, w x ≤ A + B / x) :
    (∫ x in Icc l u, (candidateAffineResonanceSlice a b m ε).indicator w x) ≤
      (2 * ε / |a|) * (A + B / δ) := by
  apply candidate_integral_boundedGap_resonanceSlice_le ha hε (by positivity) b m w hw hn
  intro x hx
  apply (hb x hx).trans
  exact add_le_add (le_refl A)
    (div_le_div_of_nonneg_left hB hδ (hδl.trans hx.1))



theorem candidate_integral_positiveGap_resonanceSlice_le {a δ l u ε : ℝ}
    (ha : a ≠ 0) (hδ : 0 < δ) (hδl : δ ≤ l) (hε : 0 ≤ ε)
    (b : ℝ) (m : ℤ) (w : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ x ∈ Icc l u, 0 ≤ w x) (hb : ∀ x ∈ Icc l u, w x ≤ 1 / x) :
    (∫ x in Icc l u, (candidateAffineResonanceSlice a b m ε).indicator w x) ≤
      2 * ε / (|a| * δ) := by
  let S := candidateAffineResonanceSlice a b m ε
  have hS : MeasurableSet S := candidate_measurableSet_affineResonanceSlice a b m ε
  have hi := candidate_integrableOn_positiveGapWeight hδ hδl w hw hn hb
  have hpoint : ∀ x ∈ Icc l u, S.indicator w x ≤ S.indicator (fun _ => 1 / δ) x := by
    intro x hx
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
      exact (hb x hx).trans (one_div_le_one_div_of_le hδ (hδl.trans hx.1))
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS]
  have h := setIntegral_mono_on (hi.indicator hS)
    ((integrableOn_const (s := Icc l u) (C := 1 / δ) (by rw [Real.volume_Icc]; finiteness)).indicator hS) measurableSet_Icc hpoint
  apply h.trans
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul,
    measureReal_restrict_apply hS]
  have hvol := candidate_volume_affineResonanceSlice ha b m hε
  have hfinite : volume S ≠ ⊤ := by rw [show S = _ from rfl, hvol]; finiteness
  have hmono := measureReal_mono (s₁ := S ∩ Icc l u) (s₂ := S) inter_subset_left hfinite
  calc
    _ ≤ volume.real S * (1 / δ) := mul_le_mul_of_nonneg_right hmono (by positivity)
    _ = _ := by
      rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
      ring



theorem candidate_integral_positiveGap_integerResonanceSlice_le
    {a : ℤ} (ha : a ≠ 0) {δ l u ε : ℝ}
    (hδ : 0 < δ) (hδl : δ ≤ l) (hε : 0 ≤ ε)
    (b : ℝ) (m : ℤ) (w : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ x ∈ Icc l u, 0 ≤ w x) (hb : ∀ x ∈ Icc l u, w x ≤ 1 / x) :
    (∫ x in Icc l u, (candidateAffineResonanceSlice (a : ℝ) b m ε).indicator w x) ≤
      2 * ε / δ := by
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have habs : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  apply (candidate_integral_positiveGap_resonanceSlice_le haR hδ hδl hε b m w hw hn hb).trans
  exact div_le_div_of_nonneg_left (by positivity) hδ (by nlinarith)

end Erdos.Problem1144

end

-- Adapted from Erdos/Shared/Basic.lean.
section

namespace Erdos

theorem one_add_one : (1 : Nat) + 1 = 2 := by
  norm_num

theorem square_nonnegative (x : ℝ) : 0 ≤ x ^ 2 := by
  exact sq_nonneg x

theorem exists_positive_nat : ∃ n : Nat, n > 0 := by
  exact ⟨1, by norm_num⟩

end Erdos

end

-- Adapted from Erdos/Problem1144/PositiveProbabilityLimsup.lean.
section

open MeasureTheory Filter
open scoped ENNReal

namespace Erdos
namespace Problem1144













theorem measure_limsup_atTop_ge_of_uniform_lower
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (s : ℕ → Set α) (hs : ∀ n, MeasurableSet (s n)) {c : ℝ≥0∞}
    (hlower : ∀ n, c ≤ μ (s n)) :
    c ≤ μ (limsup s atTop) := by
  let U : ℕ → Set α := fun n => ⋃ i ≥ n, s i
  have hUmeas : ∀ n, MeasurableSet (U n) := by
    intro n
    exact MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun hi => hs i
  have hUanti : Antitone U := by
    intro n m hnm x hx
    simp only [U, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨i, hi, hxi⟩
    exact ⟨i, hnm.trans hi, hxi⟩
  have hUlower : ∀ n, c ≤ μ (U n) := by
    intro n
    refine (hlower n).trans (measure_mono ?_)
    intro x hx
    simp only [U, Set.mem_iUnion]
    exact ⟨n, le_rfl, hx⟩
  have htendsto := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hUmeas n).nullMeasurableSet) hUanti
    ⟨0, measure_ne_top μ (U 0)⟩
  have hinter : c ≤ μ (⋂ n, U n) :=
    ge_of_tendsto htendsto (Eventually.of_forall hUlower)
  simpa only [limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion, U] using hinter



theorem measure_limsup_atTop_eq_one_of_uniform_lower_of_zero_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ]
    (s : ℕ → Set α) (hs : ∀ n, MeasurableSet (s n)) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hlower : ∀ n, c ≤ μ (s n))
    (hzeroOne : μ (limsup s atTop) = 0 ∨ μ (limsup s atTop) = 1) :
    μ (limsup s atTop) = 1 := by
  rcases hzeroOne with hzero | hone
  · have hpositive := measure_limsup_atTop_ge_of_uniform_lower s hs hlower
    rw [hzero] at hpositive
    exact (hc (nonpos_iff_eq_zero.mp hpositive)).elim
  · exact hone




theorem ae_mem_limsup_atTop_of_condExp_indicator_uniform_lower
    {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) (s : ℕ → Set α)
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ n, ∀ᵐ omega ∂μ,
      c ≤ (μ[(s (n + 1)).indicator (1 : α → ℝ) | ℱ n]) omega) :
    ∀ᵐ omega ∂μ, omega ∈ limsup s atTop := by
  have hlevy := MeasureTheory.ae_mem_limsup_atTop_iff μ hs
  have hall : ∀ᵐ omega ∂μ, ∀ n,
      c ≤ (μ[(s (n + 1)).indicator (1 : α → ℝ) | ℱ n]) omega :=
    ae_all_iff.mpr hlower
  filter_upwards [hlevy, hall] with omega homega hlowerOmega
  apply homega.mpr
  refine Filter.tendsto_atTop_mono' atTop
    (f₁ := fun n : ℕ => (n : ℝ) * c) ?_ ?_
  · filter_upwards [] with n
    calc
      (n : ℝ) * c = ∑ _k ∈ Finset.range n, c := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n,
          (μ[(s (k + 1)).indicator (1 : α → ℝ) | ℱ k]) omega :=
        Finset.sum_le_sum fun k _hk => hlowerOmega k
  · simpa [mul_comm] using
      tendsto_natCast_atTop_atTop.const_mul_atTop hc

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianMaxima.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Erdos.Problem1144












theorem candidate_hasSubgaussianMGF_of_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 σ) P) (hσ : σ ≤ v) :
    HasSubgaussianMGF X v P where
  integrable_exp_mul t := by
    rw [← mgf_pos_iff, mgf_gaussianReal hX t]
    exact Real.exp_pos _
  mgf_le t := by
    rw [mgf_gaussianReal hX t, zero_mul, zero_add]
    apply Real.exp_le_exp.mpr
    gcongr


theorem candidate_gaussian_absolute_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ v : ℝ≥0} {r : ℝ}
    (hX : HasLaw X (gaussianReal 0 σ) P) (hσ : σ ≤ v) (hr : 0 ≤ r) :
    P.real {ω | r ≤ |X ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * v)) := by
  have h := candidate_hasSubgaussianMGF_of_gaussianReal hX hσ
  have heq : {ω | r ≤ |X ω|} = {ω | r ≤ X ω} ∪ {ω | r ≤ -X ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_union]
    exact le_abs
  rw [heq]
  calc
    _ ≤ P.real {ω | r ≤ X ω} + P.real {ω | r ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-r ^ 2 / (2 * v)) + Real.exp (-r ^ 2 / (2 * v)) :=
      by exact add_le_add (h.measure_ge_le hr) (h.neg.measure_ge_le hr)
    _ = 2 * Real.exp (-r ^ 2 / (2 * v)) := by ring



theorem candidate_gaussian_maximum_tail_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {σ : ι → ℝ≥0} {v : ℝ≥0} {r : ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (σ i)) P)
    (hσ : ∀ i, σ i ≤ v) (hr : 0 ≤ r) :
    P.real {ω | ∃ i, r ≤ |X i ω|} ≤
      2 * Fintype.card ι * Real.exp (-r ^ 2 / (2 * v)) := by
  classical
  rw [show {ω | ∃ i, r ≤ |X i ω|} = ⋃ i, {ω | r ≤ |X i ω|} by ext; simp]
  calc
    _ ≤ ∑ i, P.real {ω | r ≤ |X i ω|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * Real.exp (-r ^ 2 / (2 * v)) :=
      Finset.sum_le_sum fun i _ ↦ candidate_gaussian_absolute_tail_le (hX i) (hσ i) hr
    _ = 2 * Fintype.card ι * Real.exp (-r ^ 2 / (2 * v)) := by simp; ring

private theorem candidate_product_event_real_eq_integral
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {Q : Measure Ω} {P : Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {E : Set (Ω × Ξ)} (hE : MeasurableSet E) :
    (Q.prod P).real E = ∫ ω, P.real {ξ | (ω, ξ) ∈ E} ∂Q := by
  have hi : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) (Q.prod P) :=
    (integrable_const _).indicator hE
  calc
    _ = ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) z ∂Q.prod P := by
      simpa using (integral_indicator_const (μ := Q.prod P) (1 : ℝ) hE).symm
    _ = ∫ ω, ∫ ξ, E.indicator (fun _ ↦ (1 : ℝ)) (ω, ξ) ∂P ∂Q := integral_prod _ hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      let fiber : Set Ξ := (fun ξ : Ξ ↦ (ω, ξ)) ⁻¹' E
      have hfiber : MeasurableSet fiber := hE.preimage
        (measurable_const.prodMk measurable_id)
      change (∫ ξ, fiber.indicator (fun _ ↦ (1 : ℝ)) ξ ∂P) = P.real fiber
      simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := P) (1 : ℝ) hfiber




theorem candidate_gaussian_maximum_tail_le_random_variance
    {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
    {Q : Measure Ω} {P : Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {X : ι → Ω × Ξ → ℝ} {σ : Ω → ι → ℝ≥0} {V : Ω → ℝ≥0}
    {v : ℝ≥0} {r : ℝ}
    (hXmeas : ∀ i, Measurable (X i)) (hVmeas : Measurable V)
    (hX : ∀ ω i, P.map (fun ξ ↦ X i (ω, ξ)) = gaussianReal 0 (σ ω i))
    (hσ : ∀ ω i, σ ω i ≤ V ω)
    (hVi : Integrable (fun ω ↦ (V ω : ℝ)) Q) (hv : 0 < v) (hr : 0 ≤ r) :
    (Q.prod P).real {z | ∃ i, r ≤ |X i z|} ≤
      (∫ ω, (V ω : ℝ) ∂Q) / v +
        2 * Fintype.card ι * Real.exp (-r ^ 2 / (2 * v)) := by
  classical
  let E : Set (Ω × Ξ) := {z | ∃ i, r ≤ |X i z|}
  let B : Set Ω := {ω | v < V ω}
  let c : ℝ := 2 * Fintype.card ι * Real.exp (-r ^ 2 / (2 * v))
  have hE : MeasurableSet E := by
    change MeasurableSet {z | ∃ i, r ≤ |X i z|}
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_le measurable_const (continuous_abs.measurable.comp (hXmeas i))
  have hB : MeasurableSet B := measurableSet_lt measurable_const hVmeas
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hi : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) (Q.prod P) :=
    (integrable_const _).indicator hE
  have hfiber : ∀ ω, (∫ ξ, E.indicator (fun _ ↦ (1 : ℝ)) (ω, ξ) ∂P) =
      P.real {ξ | ∃ i, r ≤ |X i (ω, ξ)|} := by
    intro ω
    simpa [Set.indicator, E] using integral_indicator_const (μ := P) (1 : ℝ)
      (hE.preimage (show Measurable (fun ξ : Ξ ↦ (ω, ξ)) from
        measurable_const.prodMk measurable_id))
  have hfint : Integrable (fun ω ↦ P.real {ξ | ∃ i, r ≤ |X i (ω, ξ)|}) Q := by
    simpa only [hfiber] using hi.integral_prod_left
  have hfbound : ∀ ω, P.real {ξ | ∃ i, r ≤ |X i (ω, ξ)|} ≤
      B.indicator (fun _ ↦ (1 : ℝ)) ω + c := by
    intro ω
    by_cases hω : ω ∈ B
    · simpa only [Set.indicator_of_mem hω] using
        (measureReal_le_one (μ := P) (s := {ξ | ∃ i, r ≤ |X i (ω, ξ)|})).trans
          (le_add_of_nonneg_right hc)
    · have hV : V ω ≤ v := le_of_not_gt hω
      simpa only [Set.indicator_of_notMem hω, zero_add] using
        candidate_gaussian_maximum_tail_le (X := fun i ξ ↦ X i (ω, ξ))
          (fun i ↦ ⟨((hXmeas i).comp (measurable_const.prodMk measurable_id)).aemeasurable,
            hX ω i⟩) (fun i ↦ (hσ ω i).trans hV) hr
  have hint := integral_mono hfint
    (((integrable_const (μ := Q) (1 : ℝ)).indicator hB).add (integrable_const c)) hfbound
  simp only [Pi.add_apply] at hint
  rw [integral_add ((integrable_const (μ := Q) (1 : ℝ)).indicator hB)
    (integrable_const c), integral_indicator_const _ hB, integral_const,
    probReal_univ, one_smul] at hint
  simp only [smul_eq_mul, mul_one] at hint
  have hvR : 0 < (v : ℝ) := hv
  have hmark := (hVi.div_const (v : ℝ)).measure_le_integral
    (ae_of_all _ fun ω ↦ div_nonneg (V ω).coe_nonneg hvR.le)
    (s := B) (fun ω hω ↦ (one_le_div hvR).mpr (le_of_lt hω))
  have hmarkR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ div_nonneg (V ω).coe_nonneg hvR.le),
    integral_div] at hmarkR
  rw [candidate_product_event_real_eq_integral hE]
  exact hint.trans (add_le_add hmarkR (le_refl c))




theorem candidate_gaussian_maximum_tail_le_log_variance
    {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {Q : Measure Ω} {P : Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {X : ι → Ω × Ξ → ℝ} {σ : Ω → ι → ℝ≥0} {V : Ω → ℝ≥0} {r : ℝ}
    (hXmeas : ∀ i, Measurable (X i)) (hVmeas : Measurable V)
    (hX : ∀ ω i, P.map (fun ξ ↦ X i (ω, ξ)) = gaussianReal 0 (σ ω i))
    (hσ : ∀ ω i, σ ω i ≤ V ω)
    (hVi : Integrable (fun ω ↦ (V ω : ℝ)) Q) (hr : 0 < r) :
    (Q.prod P).real {z | ∃ i, r ≤ |X i z|} ≤
      4 * Real.log (2 * Fintype.card ι) * (∫ ω, (V ω : ℝ) ∂Q) / r ^ 2 +
        1 / (2 * Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hl : 0 < Real.log (2 * Fintype.card ι) := Real.log_pos (by linarith)
  let v : ℝ≥0 := ⟨r ^ 2 / (4 * Real.log (2 * Fintype.card ι)), by positivity⟩
  have hv : 0 < v := by change (0 : ℝ) < r ^ 2 / (4 * Real.log (2 * Fintype.card ι)); positivity
  have hvval : (v : ℝ) = r ^ 2 / (4 * Real.log (2 * Fintype.card ι)) := rfl
  have h := candidate_gaussian_maximum_tail_le_random_variance
    hXmeas hVmeas hX hσ hVi hv hr.le
  have he : -r ^ 2 / (2 * (v : ℝ)) = -(2 * Real.log (2 * Fintype.card ι)) := by
    rw [hvval]
    field_simp [hr.ne', hl.ne']
    ring
  rw [he, Real.exp_neg,
    show 2 * Real.log (2 * Fintype.card ι) =
      Real.log (2 * Fintype.card ι) + Real.log (2 * Fintype.card ι) by ring,
    Real.exp_add, Real.exp_log (by positivity)] at h
  convert h using 1
  rw [hvval]
  field_simp [hr.ne', hl.ne', hn.ne']



theorem candidate_gaussian_maximum_tendsto_zero_of_log_variance
    {Ω Ξ : Type*} {ι : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    {Q : Measure Ω} {P : Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {X : (n : ℕ) → ι n → Ω × Ξ → ℝ}
    {σ : (n : ℕ) → Ω → ι n → ℝ≥0} {V : ℕ → Ω → ℝ≥0} {r : ℝ}
    (hXmeas : ∀ n i, Measurable (X n i)) (hVmeas : ∀ n, Measurable (V n))
    (hX : ∀ n ω i, P.map (fun ξ ↦ X n i (ω, ξ)) = gaussianReal 0 (σ n ω i))
    (hσ : ∀ n ω i, σ n ω i ≤ V n ω)
    (hVi : ∀ n, Integrable (fun ω ↦ (V n ω : ℝ)) Q) (hr : 0 < r)
    (hcard : Filter.Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) Filter.atTop Filter.atTop)
    (hvar : Filter.Tendsto
      (fun n ↦ Real.log (2 * Fintype.card (ι n)) * ∫ ω, (V n ω : ℝ) ∂Q)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ (Q.prod P).real {z | ∃ i, r ≤ |X n i z|})
      Filter.atTop (nhds 0) := by
  have hmain := (hvar.const_mul 4).div_const (r ^ 2)
  have htail : Filter.Tendsto (fun n ↦ 1 / (2 * (Fintype.card (ι n) : ℝ)))
      Filter.atTop (nhds 0) := by
    exact Filter.Tendsto.const_div_atTop (hcard.const_mul_atTop (by norm_num)) 1
  have htotal := hmain.add htail
  simp only [mul_zero, zero_div, zero_add] at htotal
  apply Filter.Tendsto.squeeze (g := fun _ ↦ (0 : ℝ)) tendsto_const_nhds htotal
  · exact fun _ ↦ measureReal_nonneg
  · intro n
    simpa only [mul_assoc] using candidate_gaussian_maximum_tail_le_log_variance
      (hXmeas n) (hVmeas n) (hX n) (hσ n) (hVi n) hr

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/Basic.lean.
section

open Filter MeasureTheory
open scoped Topology

namespace Erdos
namespace Problem520


noncomputable def log₂ (N : ℕ) : ℝ :=
  Real.log (Real.log (N : ℝ))


noncomputable def criticalScale (η : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt N * log₂ N ^ (1 / 4 + η)



noncomputable def lilScale (N : ℕ) : ℝ :=
  Real.sqrt ((N : ℝ) * log₂ N)






def CriticalUpperBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ᵐ omega ∂μ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop,
        |M omega N| ≤ C * criticalScale η N


def ZeroLIL {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ → ℝ) : Prop :=
  ∀ᵐ omega ∂μ,
    Tendsto (fun N : ℕ => |M omega N| / lilScale N) atTop (𝓝 0)


def SignedZeroLIL {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ → ℝ) : Prop :=
  ∀ᵐ omega ∂μ,
    Tendsto (fun N : ℕ => M omega N / lilScale N) atTop (𝓝 0)




def NoPositiveLILConstant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ → ℝ) : Prop :=
  ∀ᵐ omega ∂μ, ∀ c : ℝ, 0 < c →
    limsup (fun N : ℕ => M omega N / lilScale N) atTop ≠ c

theorem tendsto_log₂_atTop :
    Tendsto log₂ atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_log₂_pos :
    ∀ᶠ N : ℕ in atTop, 0 < log₂ N :=
  tendsto_log₂_atTop.eventually (eventually_gt_atTop 0)

theorem eventually_lilScale_pos :
    ∀ᶠ N : ℕ in atTop, 0 < lilScale N := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_log₂_pos] with N hN hlog
  exact Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hN) hlog)




theorem criticalScale_div_lilScale_eventually :
    ∀ᶠ N : ℕ in atTop,
      criticalScale (1 / 8 : ℝ) N / lilScale N = log₂ N ^ (-1 / 8 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_log₂_pos] with N hN hlog
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  rw [criticalScale, lilScale, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow (log₂ N)]
  field_simp
  rw [← Real.rpow_add hlog]
  congr 1
  norm_num

theorem tendsto_log₂_rpow_neg_one_eighth :
    Tendsto (fun N : ℕ => log₂ N ^ (-1 / 8 : ℝ)) atTop (𝓝 0) := by
  have hexp : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [hexp]
  have hpow := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)
  exact hpow.comp tendsto_log₂_atTop





theorem zeroLIL_of_criticalUpperBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : Ω → ℕ → ℝ}
    (h : CriticalUpperBound μ M) :
    ZeroLIL μ M := by
  have hη := h (1 / 8 : ℝ) (by norm_num)
  filter_upwards [hη] with omega homega
  rcases homega with ⟨C, hC, hbound⟩
  have hmajorant :
      Tendsto (fun N : ℕ => C * log₂ N ^ (-1 / 8 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_log₂_rpow_neg_one_eighth.const_mul C
  apply squeeze_zero'
  · filter_upwards [eventually_lilScale_pos] with N hscale
    exact div_nonneg (abs_nonneg _) hscale.le
  · filter_upwards [hbound, eventually_lilScale_pos,
      criticalScale_div_lilScale_eventually] with N hMN hscale hscale_eq
    calc
      |M omega N| / lilScale N
          ≤ (C * criticalScale (1 / 8 : ℝ) N) / lilScale N :=
            div_le_div_of_nonneg_right hMN hscale.le
      _ = C * (criticalScale (1 / 8 : ℝ) N / lilScale N) := by ring
      _ = C * log₂ N ^ (-1 / 8 : ℝ) := by rw [hscale_eq]
  · exact hmajorant

theorem signedZeroLIL_of_zeroLIL {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : Ω → ℕ → ℝ}
    (h : ZeroLIL μ M) :
    SignedZeroLIL μ M := by
  filter_upwards [h] with omega homega
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply homega.congr'
  filter_upwards [eventually_lilScale_pos] with N hscale
  simp [Real.norm_eq_abs, abs_of_pos hscale]

theorem noPositiveLILConstant_of_zeroLIL {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : Ω → ℕ → ℝ}
    (h : ZeroLIL μ M) :
    NoPositiveLILConstant μ M := by
  have hsigned := signedZeroLIL_of_zeroLIL h
  filter_upwards [hsigned] with omega homega
  intro c hc hlimsup
  have hzero :
      limsup (fun N : ℕ => M omega N / lilScale N) atTop = 0 :=
    homega.limsup_eq
  rw [hzero] at hlimsup
  linarith

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichDivisorBounds.lean.
section

open Finset Nat
open scoped ArithmeticFunction.zeta BigOperators

namespace Erdos
namespace Problem520














open ArithmeticFunction




def orderedDivisorCount (m n : ℕ) : ℕ := (ζ ^ m) n


def orderedDivisorSummatory (m x : ℕ) : ℕ :=
  ∑ n ∈ Finset.Ioc 0 x, orderedDivisorCount m n

@[simp]
theorem orderedDivisorCount_one (n : ℕ) : orderedDivisorCount 1 n = ζ n := by
  simp [orderedDivisorCount]


theorem orderedDivisorCount_succ (m n : ℕ) :
    orderedDivisorCount (m + 1) n =
      ∑ d ∈ n.divisors, orderedDivisorCount m d := by
  unfold orderedDivisorCount
  rw [pow_succ, mul_zeta_apply]

@[simp]
theorem orderedDivisorSummatory_one (x : ℕ) : orderedDivisorSummatory 1 x = x := by
  unfold orderedDivisorSummatory orderedDivisorCount
  simpa only [pow_one] using sum_Ioc_zeta x


theorem orderedDivisorSummatory_succ (m x : ℕ) :
    orderedDivisorSummatory (m + 1) x =
      ∑ d ∈ Finset.Ioc 0 x, orderedDivisorSummatory m (x / d) := by
  unfold orderedDivisorSummatory orderedDivisorCount
  rw [pow_succ, mul_comm, sum_Ioc_mul_eq_sum_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpair : 0 < d ∧ d ≤ x := Finset.mem_Ioc.mp hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt hdpair.1
  simp [zeta_apply_ne hd0]


theorem sum_natDiv_cast_le_mul_one_add_log (x : ℕ) :
    (∑ d ∈ Finset.Ioc 0 x, ((x / d : ℕ) : ℝ)) ≤
      (x : ℝ) * (1 + Real.log (x : ℝ)) := by
  have hharmonic :
      (∑ d ∈ Finset.Ioc 0 x, ((d : ℝ)⁻¹)) = (harmonic x : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    rw [Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    · intro d hd
      rfl
  calc
    (∑ d ∈ Finset.Ioc 0 x, ((x / d : ℕ) : ℝ)) ≤
        ∑ d ∈ Finset.Ioc 0 x, (x : ℝ) / (d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.cast_div_le
    _ = (x : ℝ) * ∑ d ∈ Finset.Ioc 0 x, ((d : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [div_eq_mul_inv]
    _ = (x : ℝ) * (harmonic x : ℝ) := by rw [hharmonic]
    _ ≤ (x : ℝ) * (1 + Real.log (x : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log x) (by positivity)




theorem orderedDivisorSummatory_succ_le_ambient (k x X : ℕ)
    (hx : 1 ≤ x) (hxX : x ≤ X) :
    (orderedDivisorSummatory (k + 1) x : ℝ) ≤
      (x : ℝ) * (1 + Real.log (X : ℝ)) ^ k := by
  have hX : 1 ≤ X := hx.trans hxX
  have hlogX : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  have hbase : 0 ≤ 1 + Real.log (X : ℝ) := by linarith
  induction k generalizing x with
  | zero =>
      norm_num only [zero_add, pow_zero, mul_one]
      have hone := (orderedDivisorSummatory_one x).le
      exact_mod_cast hone
  | succ k ih =>
      have hrec := orderedDivisorSummatory_succ (k + 1) x
      rw [hrec]
      rw [Nat.cast_sum]
      have hterm :
          (∑ d ∈ Finset.Ioc 0 x,
              (orderedDivisorSummatory (k + 1) (x / d) : ℝ)) ≤
            ∑ d ∈ Finset.Ioc 0 x,
              ((x / d : ℕ) : ℝ) * (1 + Real.log (X : ℝ)) ^ k := by
        apply Finset.sum_le_sum
        intro d hd
        have hdpair : 0 < d ∧ d ≤ x := Finset.mem_Ioc.mp hd
        have hquot : 1 ≤ x / d := Nat.div_pos hdpair.2 hdpair.1
        exact ih (x / d) hquot ((Nat.div_le_self x d).trans hxX)
      calc
        (∑ d ∈ Finset.Ioc 0 x,
            (orderedDivisorSummatory (k + 1) (x / d) : ℝ)) ≤
            ∑ d ∈ Finset.Ioc 0 x,
              ((x / d : ℕ) : ℝ) * (1 + Real.log (X : ℝ)) ^ k := hterm
        _ = (∑ d ∈ Finset.Ioc 0 x, ((x / d : ℕ) : ℝ)) *
              (1 + Real.log (X : ℝ)) ^ k := by
            rw [Finset.sum_mul]
        _ ≤ ((x : ℝ) * (1 + Real.log (x : ℝ))) *
              (1 + Real.log (X : ℝ)) ^ k := by
            exact mul_le_mul_of_nonneg_right
              (sum_natDiv_cast_le_mul_one_add_log x) (pow_nonneg hbase k)
        _ ≤ ((x : ℝ) * (1 + Real.log (X : ℝ))) *
              (1 + Real.log (X : ℝ)) ^ k := by
            have hlog : Real.log (x : ℝ) ≤ Real.log (X : ℝ) :=
              Real.strictMonoOn_log.monotoneOn
                (show (0 : ℝ) < (x : ℝ) by exact_mod_cast (show 0 < x by omega))
                (show (0 : ℝ) < (X : ℝ) by exact_mod_cast (show 0 < X by omega))
                (by exact_mod_cast hxX)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (pow_nonneg hbase k)
        _ = (x : ℝ) * (1 + Real.log (X : ℝ)) ^ (k + 1) := by
            rw [pow_succ]
            ring



theorem orderedDivisorSummatory_le_one_add_log (m x : ℕ)
    (hm : 1 ≤ m) (hx : 1 ≤ x) :
    (orderedDivisorSummatory m x : ℝ) ≤
      (x : ℝ) * (1 + Real.log (x : ℝ)) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.succ_sub_one]
  exact orderedDivisorSummatory_succ_le_ambient k x x hx (le_refl x)


theorem orderedDivisorSummatory_le_two_log (m x : ℕ)
    (hm : 1 ≤ m) (hx : 3 ≤ x) :
    (orderedDivisorSummatory m x : ℝ) ≤
      (x : ℝ) * (2 * Real.log (x : ℝ)) ^ (m - 1) := by
  have hx1 : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hexp : Real.exp 1 ≤ (x : ℝ) :=
    Real.exp_one_lt_three.le.trans (by exact_mod_cast hx)
  have honeLog : (1 : ℝ) ≤ Real.log (x : ℝ) :=
    (Real.le_log_iff_exp_le hxpos).mpr hexp
  have hbase : 0 ≤ 1 + Real.log (x : ℝ) := by linarith
  have hbase_le : 1 + Real.log (x : ℝ) ≤ 2 * Real.log (x : ℝ) := by linarith
  calc
    (orderedDivisorSummatory m x : ℝ) ≤
        (x : ℝ) * (1 + Real.log (x : ℝ)) ^ (m - 1) :=
      orderedDivisorSummatory_le_one_add_log m x hm hx1
    _ ≤ (x : ℝ) * (2 * Real.log (x : ℝ)) ^ (m - 1) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hbase hbase_le (m - 1)) (by positivity)




theorem sum_orderedDivisorCount_le_two_log
    (m x : ℕ) (s : Finset ℕ) (hm : 1 ≤ m) (hx : 3 ≤ x)
    (hs : s ⊆ Finset.Ioc 0 x) :
    (∑ n ∈ s, orderedDivisorCount m n : ℕ) ≤
      (x : ℝ) * (2 * Real.log (x : ℝ)) ^ (m - 1) := by
  have hsub :
      (∑ n ∈ s, orderedDivisorCount m n) ≤ orderedDivisorSummatory m x := by
    exact Finset.sum_le_sum_of_subset hs
  exact (by exact_mod_cast hsub :
      (∑ n ∈ s, orderedDivisorCount m n : ℕ) ≤
        (orderedDivisorSummatory m x : ℝ)).trans
    (orderedDivisorSummatory_le_two_log m x hm hx)



theorem sum_Ioc_orderedDivisorCount_le_two_log
    (m a b : ℕ) (hm : 1 ≤ m) (hb : 3 ≤ b) :
    (∑ n ∈ Finset.Ioc a b, orderedDivisorCount m n : ℕ) ≤
      (b : ℝ) * (2 * Real.log (b : ℝ)) ^ (m - 1) := by
  apply sum_orderedDivisorCount_le_two_log m b (Finset.Ioc a b) hm hb
  intro n hn
  rw [Finset.mem_Ioc] at hn ⊢
  omega

end Problem520
end Erdos

end
