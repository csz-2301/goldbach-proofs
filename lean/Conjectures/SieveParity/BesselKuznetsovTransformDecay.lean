import Mathlib

/-
Gaussian moment computation and the transform cancellation are proved below.
The two-term cosh estimate follows Linghai Forge, ModifiedBesselKKit,
Crescent12138/goldbach-grh-circle-toolkit commit 81fc7a10bcd33d463d54ac27fdf7ef768f3d8c8c.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace ParityBessel

noncomputable def gaussian (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ)^2 + z*x)

lemma integrable_moment (z : ℂ) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ)^n * gaussian z x) := by
  have hg : Integrable (fun x : ℝ => x^n * Real.exp (-(1/2 : ℝ)*x^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))
        (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine (hg.norm.const_mul (Real.exp (z.re^2/2))).mono' (by fun_prop [gaussian]) ?_
  filter_upwards with x
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), gaussian, Complex.norm_exp]
  have he : (-(x : ℂ)^2 + z*x).re = -x^2 + z.re*x := by
    simp only [Complex.add_re, Complex.neg_re, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [he]
  calc
    |x|^n * Real.exp (-x^2 + z.re*x) ≤
        |x|^n * Real.exp (z.re^2/2 -(1/2 : ℝ)*x^2) := by
      gcongr
      nlinarith [sq_nonneg (x-z.re)]
    _ = Real.exp (z.re^2/2) * (|x|^n * Real.exp (-(1/2 : ℝ)*x^2)) := by
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      ring

lemma gaussian_deriv (z : ℂ) (x : ℝ) :
    HasDerivAt (gaussian z) ((z-2*x)*gaussian z x) x := by
  have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
    exact_mod_cast (hasDerivAt_id x).ofReal_comp
  have h := ((hc.pow 2).neg.add (hc.const_mul z)).cexp
  convert! h using 1
  simp only [gaussian, Pi.pow_apply, Pi.add_apply,
    Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma moment_recurrence (z : ℂ) (n : ℕ) :
    2 * (∫ x : ℝ, (x : ℂ)^(n+1) * gaussian z x) =
      z * (∫ x : ℝ, (x : ℂ)^n * gaussian z x) +
      n * (∫ x : ℝ, (x : ℂ)^(n-1) * gaussian z x) := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)^n)
      ((n : ℂ)*(x : ℂ)^(n-1)) x := by
    intro x
    have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
      exact_mod_cast (hasDerivAt_id x).ofReal_comp
    simpa using! hc.pow n
  have h0 := integrable_moment z n
  have h1 := integrable_moment z (n+1)
  have hm := integrable_moment z (n-1)
  have hleft : Integrable (fun x : ℝ => (x : ℂ)^n * ((z-2*x)*gaussian z x)) := by
    convert (h0.const_mul z).sub (h1.const_mul 2) using 1
    ext x
    simp only [Pi.sub_apply, pow_succ]
    ring
  have hright : Integrable (fun x : ℝ => ((n : ℂ)*(x : ℂ)^(n-1))*gaussian z x) := by
    convert hm.const_mul (n : ℂ) using 1
    ext x
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => (x : ℂ)^n) (v := gaussian z)
    (u' := fun x : ℝ => (n : ℂ)*(x : ℂ)^(n-1))
    (v' := fun x : ℝ => (z-2*x)*gaussian z x)
    (fun x _ => hp x) (fun x _ => gaussian_deriv z x) hleft hright h0
  have hL : (∫ x : ℝ, (x : ℂ)^n * ((z-2*x)*gaussian z x)) =
      z * (∫ x : ℝ, (x : ℂ)^n * gaussian z x) -
      2 * (∫ x : ℝ, (x : ℂ)^(n+1) * gaussian z x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
      (h0.const_mul z) (h1.const_mul 2)]
    congr 1
    ext x
    simp only [pow_succ]
    ring
  have hR : (∫ x : ℝ, ((n : ℂ)*(x : ℂ)^(n-1))*gaussian z x) =
      n * (∫ x : ℝ, (x : ℂ)^(n-1) * gaussian z x) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hL, hR] at h
  linear_combination -h

set_option maxHeartbeats 1600000 in
lemma moment_three_plus_quarter (z : ℂ) :
    (∫ x : ℝ, ((x : ℂ)^3 + (x : ℂ)/4) * gaussian z x) =
      ((z^3+7*z)/8) * ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp (z^2/4)) := by
  have h0 : (∫ x : ℝ, gaussian z x) =
      (Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp (z^2/4) := by
    simpa [gaussian, div_neg] using integral_cexp_quadratic (b := (-1 : ℂ))
      (by norm_num : (-1 : ℂ).re < 0) z 0
  have h1 := moment_recurrence z 0
  have h2 := moment_recurrence z 1
  have h3 := moment_recurrence z 2
  simp only [zero_add, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, pow_one] at h1 h2 h3
  have hi : (∫ x : ℝ, ((x : ℂ)^3 + (x : ℂ)/4) * gaussian z x) =
      (∫ x : ℝ, (x : ℂ)^3 * gaussian z x) +
        (∫ x : ℝ, (x : ℂ)^1 * gaussian z x)/4 := by
    rw [← integral_div, ← integral_add (integrable_moment z 3)
      ((integrable_moment z 1).div_const 4)]
    congr 1
    ext x
    simp only [pow_one]
    ring
  rw [hi]
  simp only [pow_one]
  linear_combination h3/2 + z*h2/4 + (z^2/8+5/8)*h1 +
    ((z^3+7*z)/8)*h0

end ParityBessel

open MeasureTheory Filter Set
open scoped Topology

namespace ParityBessel

noncomputable def model (z : ℂ) (x : ℝ) : ℂ :=
  ((x : ℂ)^3 + (x : ℂ)/4) * gaussian z x

noncomputable def weight (t : ℝ) : ℝ :=
  (t^2+1/4)*Real.exp (-t^2)*t*Real.sinh (Real.pi*t)

noncomputable def freq (a u : ℝ) : ℂ := a+2*u*Complex.I

lemma integrable_model (z : ℂ) : Integrable (model z) := by
  convert (integrable_moment z 3).add ((integrable_moment z 1).div_const 4) using 1
  ext x
  simp only [model, pow_one, Pi.add_apply]
  ring

lemma model_re (a u t : ℝ) :
    (model (freq a u) t).re =
      (t^3+t/4)*Real.exp (-t^2+a*t)*Real.cos (2*u*t) := by
  simp [model, gaussian, freq, ← Complex.ofReal_pow, Complex.exp_re,
    Complex.mul_re, Complex.mul_im, mul_assoc]

lemma model_pair (u t : ℝ) :
    (model (freq Real.pi u) t).re + (model (freq Real.pi u) (-t)).re =
      2 * (weight t * Real.cos (2*u*t)) := by
  rw [model_re, model_re]
  simp only [show (-t)^3 = -t^3 by ring, neg_sq, neg_mul, mul_neg,
    Real.cos_neg, neg_div]
  simp only [weight, Real.sinh_eq, Real.exp_add, Real.exp_sub]
  ring

lemma symmetrize {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ t in Ioi (0 : ℝ), f t + f (-t)) = ∫ t : ℝ, f t := by
  have hn : Integrable (fun t : ℝ => f (-t)) := hf.comp_neg
  rw [integral_add hf.integrableOn hn.integrableOn, integral_comp_neg_Ioi,
    neg_zero, ← compl_Ioi (a := (0 : ℝ)), integral_add_compl measurableSet_Ioi hf]

noncomputable def transform (u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), weight t * Real.cos (2*u*t)

lemma transform_formula (u : ℝ) :
    transform u = (((freq Real.pi u)^3+7*(freq Real.pi u))/16 *
      ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp ((freq Real.pi u)^2/4))).re := by
  have h := symmetrize (integrable_model (freq Real.pi u)).re
  change (∫ t in Ioi (0 : ℝ), (model (freq Real.pi u) t).re +
    (model (freq Real.pi u) (-t)).re) =
    ∫ t : ℝ, (model (freq Real.pi u) t).re at h
  simp_rw [model_pair] at h
  rw [integral_const_mul] at h
  have hre := integral_re (integrable_model (freq Real.pi u))
  change (∫ t : ℝ, (model (freq Real.pi u) t).re) =
    (∫ t : ℝ, model (freq Real.pi u) t).re at hre
  rw [hre] at h
  change 2*transform u = _ at h
  have hm := moment_three_plus_quarter (freq Real.pi u)
  change (∫ t : ℝ, model (freq Real.pi u) t) = _ at hm
  rw [hm] at h
  have hr : (((freq Real.pi u)^3+7*(freq Real.pi u))/16 *
      ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp ((freq Real.pi u)^2/4))).re =
      (((freq Real.pi u)^3+7*(freq Real.pi u))/8 *
      ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp ((freq Real.pi u)^2/4))).re / 2 := by
    have he : ((freq Real.pi u)^3+7*(freq Real.pi u))/16 *
        ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp ((freq Real.pi u)^2/4)) =
        (((freq Real.pi u)^3+7*(freq Real.pi u))/8 *
        ((Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp ((freq Real.pi u)^2/4))) / 2 := by ring
    rw [he]
    simp
  rw [hr]
  linarith

noncomputable def cubic (a : ℂ) (u : ℝ) : ℂ :=
  (a+2*Complex.I*u)^3+7*(a+2*Complex.I*u)

lemma cubic_expand (a : ℂ) (u : ℝ) :
    cubic a u = (a^3+7*a) + (6*a^2+14)*Complex.I*u -
      12*a*(u : ℂ)^2 - 8*Complex.I*(u : ℂ)^3 := by
  simp only [cubic]
  ring_nf
  norm_num [Complex.I_sq, pow_succ] at *
  ring

lemma integrable_cubic (a z : ℂ) :
    Integrable (fun u : ℝ => cubic a u * gaussian z u) := by
  convert ((((integrable_moment z 0).const_mul (a^3+7*a)).add
    ((integrable_moment z 1).const_mul ((6*a^2+14)*Complex.I))).sub
    ((integrable_moment z 2).const_mul (12*a))).sub
    ((integrable_moment z 3).const_mul (8*Complex.I)) using 1
  ext u
  simp only [cubic_expand, pow_zero, pow_one, Pi.add_apply, Pi.sub_apply]
  ring

lemma moments (z : ℂ) :
    (∫ x : ℝ, (x : ℂ)^1 * gaussian z x) = (z/2)*(∫ x : ℝ, gaussian z x) ∧
    (∫ x : ℝ, (x : ℂ)^2 * gaussian z x) = (z^2/4+1/2)*(∫ x : ℝ, gaussian z x) ∧
    (∫ x : ℝ, (x : ℂ)^3 * gaussian z x) = (z^3/8+3*z/4)*(∫ x : ℝ, gaussian z x) := by
  have h1 := moment_recurrence z 0
  have h2 := moment_recurrence z 1
  have h3 := moment_recurrence z 2
  simp only [zero_add, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, pow_one] at *
  constructor
  · linear_combination h1/2
  constructor
  · linear_combination h2/2 + z*h1/4
  · linear_combination h3/2 + z*h2/4 + (z^2/8+1/2)*h1

set_option maxHeartbeats 1600000 in
lemma cubic_gaussian_integral (a b : ℝ) :
    (∫ u : ℝ, cubic a u * gaussian (b+Complex.I*a) u) =
      (Complex.I*b*(1-(b : ℂ)^2)) * (∫ u : ℝ, gaussian (b+Complex.I*a) u) := by
  let z : ℂ := b+Complex.I*a
  have he : (∫ u : ℝ, cubic a u * gaussian z u) =
      ((a : ℂ)^3+7*a)*(∫ u : ℝ, gaussian z u) +
      ((6*(a : ℂ)^2+14)*Complex.I)*(∫ u : ℝ, (u : ℂ)^1*gaussian z u) -
      (12*(a : ℂ))*(∫ u : ℝ, (u : ℂ)^2*gaussian z u) -
      (8*Complex.I)*(∫ u : ℝ, (u : ℂ)^3*gaussian z u) := by
    have h0 := integrable_moment z 0
    have h1 := integrable_moment z 1
    have h2 := integrable_moment z 2
    have h3 := integrable_moment z 3
    simp only [pow_zero, one_mul] at h0
    calc
      _ = ∫ u : ℝ, (((a : ℂ)^3+7*a)*gaussian z u +
          ((6*(a : ℂ)^2+14)*Complex.I)*((u : ℂ)^1*gaussian z u) -
          (12*(a : ℂ))*((u : ℂ)^2*gaussian z u) -
          (8*Complex.I)*((u : ℂ)^3*gaussian z u)) := by
        congr 1
        ext u
        simp only [cubic_expand, pow_one]
        ring
      _ = _ := by
        have hc0 := h0.const_mul ((a : ℂ)^3+7*a)
        have hc1 := h1.const_mul ((6*(a : ℂ)^2+14)*Complex.I)
        have hc2 := h2.const_mul (12*(a : ℂ))
        have hc3 := h3.const_mul (8*Complex.I)
        have hs := integral_sub ((hc0.add hc1).sub hc2) hc3
        have hs2 := integral_sub (hc0.add hc1) hc2
        have ha := integral_add hc0 hc1
        simp only [Pi.sub_apply, Pi.add_apply] at hs hs2 ha
        rw [hs, hs2, ha]
        simp only [integral_const_mul]
  rw [he, (moments z).1, (moments z).2.1, (moments z).2.2]
  dsimp [z]
  ring_nf
  norm_num [Complex.I_sq, pow_succ]

end ParityBessel

open MeasureTheory Filter Set
open scoped Topology

namespace ParityBessel

noncomputable def amplitude : ℂ :=
  (Real.pi : ℂ)^(1/2 : ℂ) * Complex.exp ((Real.pi : ℂ)^2/4) / 16

lemma transform_gaussian (u : ℝ) :
    transform u = (amplitude*cubic Real.pi u*gaussian (Complex.I*Real.pi) u).re := by
  rw [transform_formula]
  have he : (freq Real.pi u)^2/4 =
      (Real.pi : ℂ)^2/4 + (-(u : ℂ)^2 + (Complex.I*Real.pi)*u) := by
    dsimp [freq]
    ring_nf
    norm_num [Complex.I_sq, pow_succ]
    ring
  rw [he, Complex.exp_add]
  congr 1
  dsimp [amplitude, cubic, gaussian, freq]
  ring

lemma exp_mul_gaussian (b : ℝ) (z : ℂ) (u : ℝ) :
    (Real.exp (b*u) : ℂ)*gaussian z u = gaussian (b+z) u := by
  rw [gaussian, gaussian, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp_transform_eq (b u : ℝ) :
    Real.exp (b*u)*transform u =
      (amplitude*cubic Real.pi u*gaussian (b+Complex.I*Real.pi) u).re := by
  rw [transform_gaussian, ← exp_mul_gaussian]
  have he : amplitude*cubic Real.pi u*((Real.exp (b*u) : ℂ)*
      gaussian (Complex.I*Real.pi) u) =
      (Real.exp (b*u) : ℂ)*(amplitude*cubic Real.pi u*
      gaussian (Complex.I*Real.pi) u) := by ring
  rw [he, Complex.re_ofReal_mul]

lemma integrable_exp_transform (b : ℝ) :
    Integrable (fun u : ℝ => Real.exp (b*u)*transform u) := by
  have hi := ((integrable_cubic Real.pi (b+Complex.I*Real.pi)).const_mul amplitude).re
  convert! hi using 1
  ext u
  rw [exp_transform_eq]
  congr 1 <;> ring

lemma exp_transform_integral (b : ℝ) :
    (∫ u : ℝ, Real.exp (b*u)*transform u) =
      (amplitude*(Complex.I*b*(1-(b : ℂ)^2))*
      (∫ u : ℝ, gaussian (b+Complex.I*Real.pi) u)).re := by
  simp_rw [exp_transform_eq, mul_assoc amplitude]
  have hi := (integrable_cubic Real.pi (b+Complex.I*Real.pi)).const_mul amplitude
  have hr := integral_re hi
  change (∫ u : ℝ, (amplitude*(cubic Real.pi u*
      gaussian (b+Complex.I*Real.pi) u)).re) = _ at hr
  rw [hr, integral_const_mul, cubic_gaussian_integral]
  congr 1 <;> ring

lemma transform_neg (u : ℝ) : transform (-u) = transform u := by
  simp only [transform, mul_neg, neg_mul, Real.cos_neg]

lemma integrable_transform : Integrable transform := by
  simpa using integrable_exp_transform 0

lemma transform_integral_zero : (∫ u : ℝ, transform u) = 0 := by
  simpa using exp_transform_integral 0

lemma integrable_cosh_transform :
    Integrable (fun u : ℝ => Real.cosh u*transform u) := by
  convert! ((integrable_exp_transform 1).add (integrable_exp_transform (-1))).div_const 2 using 1
  ext u
  simp only [Real.cosh_eq, one_mul, neg_one_mul, Pi.add_apply]
  ring

lemma cosh_transform_integral_zero : (∫ u : ℝ, Real.cosh u*transform u) = 0 := by
  have hp := exp_transform_integral 1
  have hn := exp_transform_integral (-1)
  norm_num at hp hn
  have ha := integral_add (integrable_exp_transform 1) (integrable_exp_transform (-1))
  simp only [one_mul, neg_one_mul, Pi.add_apply] at ha hp hn
  have he : (fun u : ℝ => Real.cosh u*transform u) =
      fun u : ℝ => (Real.exp u*transform u+Real.exp (-u)*transform u)/2 := by
    ext u
    rw [Real.cosh_eq]
    ring
  rw [he, integral_div, ha, hp, hn]
  norm_num

lemma integrable_cosh_sq_transform :
    Integrable (fun u : ℝ => Real.cosh u^2*transform u) := by
  convert! (((integrable_exp_transform 2).add
    (integrable_transform.const_mul 2)).add (integrable_exp_transform (-2))).div_const 4 using 1
  ext u
  have he1 : Real.exp (2*u) = Real.exp u^2 := by
    rw [two_mul, Real.exp_add, pow_two]
  have he2 : Real.exp (-2*u) = Real.exp (-u)^2 := by
    rw [show -2*u = -u + -u by ring, Real.exp_add, pow_two]
  have he3 : Real.exp u*Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  simp only [Pi.add_apply, Real.cosh_eq, he1, he2]
  linear_combination he3 * transform u / 2

lemma integrable_cosh_sq_abs_transform :
    Integrable (fun u : ℝ => Real.cosh u^2*|transform u|) := by
  convert! integrable_cosh_sq_transform.abs using 1
  ext u
  simp only [Real.norm_eq_abs, abs_mul, abs_sq]

lemma half_integral_zero {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x, f (-x) = f x) (hz : (∫ x : ℝ, f x) = 0) :
    (∫ x in Ioi (0 : ℝ), f x) = 0 := by
  have h := symmetrize hf
  simp_rw [heven, ← two_mul, integral_const_mul] at h
  rw [hz] at h
  linarith

lemma transform_half_zero : (∫ u in Ioi (0 : ℝ), transform u) = 0 :=
  half_integral_zero integrable_transform transform_neg transform_integral_zero

lemma cosh_transform_half_zero : (∫ u in Ioi (0 : ℝ), Real.cosh u*transform u) = 0 := by
  apply half_integral_zero integrable_cosh_transform _ cosh_transform_integral_zero
  intro u
  rw [Real.cosh_neg, transform_neg]

lemma exp_remainder (x : ℝ) (hx : 0 ≤ x) :
    |Real.exp (-x)-1+x| ≤ x^2 := by
  by_cases h : x ≤ 1
  · have hb := Real.norm_exp_sub_one_sub_id_le (x := -x)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using h)
    simpa only [Real.norm_eq_abs, sub_neg_eq_add, abs_neg, sq_abs, neg_sq] using hb
  · have hn : 0 ≤ Real.exp (-x)-1+x := by
      linarith [Real.add_one_le_exp (-x)]
    rw [abs_of_nonneg hn]
    have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : 1 ≤ x := by linarith
    nlinarith

end ParityBessel

open MeasureTheory Filter Set
open scoped Topology

namespace ParityBessel

-- The quadratic cosh estimate follows the first-two-terms argument in
-- Crescent12138/goldbach-grh-circle-toolkit, ModifiedBesselKKit.
lemma cosh_quadratic (t : ℝ) : 1+t^2/2 ≤ Real.cosh t := by
  rw [Real.cosh_eq_tsum]
  let f : ℕ → ℝ := fun n => t^(2*n)/(Nat.factorial (2*n) : ℝ)
  have hs : Summable f := (Real.hasSum_cosh t).summable.congr fun n => by simp [f]
  have h := hs.sum_le_tsum (Finset.range 2) (fun n _ => by
    dsimp [f]
    have hp : 0 ≤ t^(2*n) := by
      rw [show 2*n=n*2 by omega, pow_mul]
      exact sq_nonneg _
    exact div_nonneg hp (Nat.cast_nonneg _))
  have he : ∑ n ∈ Finset.range 2, f n = 1+t^2/2 := by
    rw [Finset.sum_range_succ]
    simp [f]
  rw [← he]
  exact h

noncomputable def kernel (y u : ℝ) : ℝ := Real.exp (-y*Real.cosh u)

lemma kernel_pos (y u : ℝ) : 0 < kernel y u := Real.exp_pos _

lemma kernel_le_one {y : ℝ} (hy : 0 ≤ y) (u : ℝ) : kernel y u ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (Real.cosh_pos u).le

lemma kernel_integrable {y : ℝ} (hy : 0 < y) : Integrable (kernel y) := by
  refine (integrable_exp_neg_mul_sq (by linarith : 0 < y/2)).mono'
    (by fun_prop [kernel]) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos y u)]
  apply Real.exp_le_exp.mpr
  have hc := cosh_quadratic u
  nlinarith

lemma weight_integrable : Integrable weight := by
  have hf := (integrable_model (freq Real.pi 0)).re
  have hi := (hf.add hf.comp_neg).div_const 2
  convert! hi using 1
  ext t
  have h : (model (freq Real.pi 0) t).re +
      (model (freq Real.pi 0) (-t)).re = 2*weight t := by
    simpa only [mul_zero, zero_mul, Real.cos_zero, mul_one] using model_pair 0 t
  change weight t = ((model (freq Real.pi 0) t).re +
    (model (freq Real.pi 0) (-t)).re)/2
  linarith

lemma transform_continuous : Continuous transform := by
  have he : transform = fun u : ℝ =>
      (amplitude*cubic Real.pi u*gaussian (Complex.I*Real.pi) u).re :=
    funext transform_gaussian
  rw [he]
  fun_prop [cubic, gaussian]

lemma transform_bound (u : ℝ) :
    |transform u| ≤ ∫ t in Ioi (0 : ℝ), |weight t| := by
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    weight_integrable.abs.integrableOn
    (f := fun t : ℝ => weight t*Real.cos (2*u*t)) (by
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  simpa only [Real.norm_eq_abs, transform] using h

lemma kernel_transform_integrable {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ => kernel y u*transform u) := by
  refine integrable_transform.abs.mono' ?_ ?_
  · exact ((by fun_prop [kernel] : Continuous (kernel y)).mul
      transform_continuous).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos y u)]
    exact mul_le_of_le_one_left (abs_nonneg _) (kernel_le_one hy.le u)

lemma double_integrable {y : ℝ} (hy : 0 < y) :
    Integrable (fun p : ℝ × ℝ => weight p.1*kernel y p.2*Real.cos (2*p.2*p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hi : Integrable (fun p : ℝ × ℝ => |weight p.1| * kernel y p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    weight_integrable.abs.integrableOn.mul_prod (kernel_integrable hy).integrableOn
  refine hi.mono' (by fun_prop [weight, kernel]) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (kernel_pos y p.2)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (kernel_pos y p.2).le)
    (Real.abs_cos_le_one _)

noncomputable def phi (y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), weight t *
    (∫ u in Ioi (0 : ℝ), kernel y u*Real.cos (2*t*u))

lemma phi_swap {y : ℝ} (hy : 0 < y) :
    phi y = ∫ u in Ioi (0 : ℝ), kernel y u*transform u := by
  calc
    phi y = ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
        weight t*kernel y u*Real.cos (2*u*t) := by
      unfold phi
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      rw [show 2*t*u = 2*u*t by ring]
      ring
    _ = ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        weight t*kernel y u*Real.cos (2*u*t) :=
      integral_integral_swap (double_integrable hy)
    _ = ∫ u in Ioi (0 : ℝ), kernel y u*transform u := by
      apply integral_congr_ae
      filter_upwards with u
      rw [transform, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring

end ParityBessel

open MeasureTheory Filter Set
open scoped Topology

namespace ParityBessel

noncomputable def lowMass : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.cosh u^2*|transform u|

lemma lowMass_nonneg : 0 ≤ lowMass :=
  integral_nonneg fun u => mul_nonneg (sq_nonneg _) (abs_nonneg _)

lemma phi_remainder {y : ℝ} (hy : 0 < y) :
    phi y = ∫ u in Ioi (0 : ℝ), (kernel y u-1+y*Real.cosh u)*transform u := by
  have hk := (kernel_transform_integrable hy).integrableOn (s := Ioi (0 : ℝ))
  have ht := integrable_transform.integrableOn (s := Ioi (0 : ℝ))
  have hc := integrable_cosh_transform.integrableOn (s := Ioi (0 : ℝ))
  have hs := integral_sub hk ht
  have ha := integral_add (hk.sub ht) (hc.const_mul y)
  simp only [Pi.sub_apply, Pi.add_apply] at hs ha
  rw [phi_swap hy]
  symm
  calc
    _ = ∫ u in Ioi (0 : ℝ), (kernel y u*transform u-transform u) +
        y*(Real.cosh u*transform u) := by
      apply integral_congr_ae
      filter_upwards with u
      ring
    _ = _ := by
      rw [ha, hs, integral_const_mul, transform_half_zero, cosh_transform_half_zero]
      ring

lemma phi_low {y : ℝ} (hy : 0 < y) : |phi y| ≤ (lowMass+1)*y^2 := by
  rw [phi_remainder hy]
  have hi := integrable_cosh_sq_abs_transform.integrableOn
    (s := Ioi (0 : ℝ)) |>.const_mul (y^2)
  have hb := norm_integral_le_of_norm_le hi
    (f := fun u : ℝ => (kernel y u-1+y*Real.cosh u)*transform u) (by
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |kernel y u-1+y*Real.cosh u| * |transform u| ≤
            (y*Real.cosh u)^2 * |transform u| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          simpa only [kernel, neg_mul] using
            exp_remainder (y*Real.cosh u) (mul_nonneg hy.le (Real.cosh_pos u).le)
        _ = y^2*(Real.cosh u^2*|transform u|) := by ring)
  rw [integral_const_mul, Real.norm_eq_abs] at hb
  change |∫ u in Ioi (0 : ℝ), (kernel y u-1+y*Real.cosh u)*transform u| ≤
    (lowMass+1)*y^2
  change _ ≤ y^2*lowMass at hb
  nlinarith [sq_nonneg y]

noncomputable def weightMass : ℝ := ∫ t in Ioi (0 : ℝ), |weight t|
noncomputable def gaussianMass : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-(1/2 : ℝ)*u^2)

lemma weightMass_nonneg : 0 ≤ weightMass := integral_nonneg fun _ => abs_nonneg _
lemma gaussianMass_nonneg : 0 ≤ gaussianMass := integral_nonneg fun _ => (Real.exp_pos _).le

lemma kernel_high {y : ℝ} (hy : 1 ≤ y) (u : ℝ) :
    kernel y u ≤ Real.exp (-y)*Real.exp (-(1/2 : ℝ)*u^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs := mul_le_mul_of_nonneg_left (cosh_quadratic u) (by linarith : 0 ≤ y)
  have hm := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg u)
  nlinarith

lemma exp_neg_le_rpow {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (-y) ≤ y^(-(1/2 : ℝ)) := by
  have hy0 : 0 < y := by linarith
  have he : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hi : Real.exp (-y) ≤ y⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hy0 he
  exact hi.trans (by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num))

lemma phi_high {y : ℝ} (hy : 1 ≤ y) :
    |phi y| ≤ (weightMass*gaussianMass+1)*y^(-(1/2 : ℝ)) := by
  have hy0 : 0 < y := by linarith
  rw [phi_swap hy0]
  have hi := (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))).integrableOn
    (s := Ioi (0 : ℝ)) |>.const_mul (weightMass*Real.exp (-y))
  have hb := norm_integral_le_of_norm_le hi
    (f := fun u : ℝ => kernel y u*transform u) (by
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos y u)]
      calc
        kernel y u*|transform u| ≤ kernel y u*weightMass :=
          mul_le_mul_of_nonneg_left (transform_bound u) (kernel_pos y u).le
        _ ≤ (Real.exp (-y)*Real.exp (-(1/2 : ℝ)*u^2))*weightMass :=
          mul_le_mul_of_nonneg_right (kernel_high hy u) weightMass_nonneg
        _ = (weightMass*Real.exp (-y))*Real.exp (-(1/2 : ℝ)*u^2) := by ring)
  rw [Real.norm_eq_abs, integral_const_mul] at hb
  change _ ≤ (weightMass*Real.exp (-y))*gaussianMass at hb
  calc
    _ ≤ (weightMass*gaussianMass)*Real.exp (-y) := by nlinarith [hb]
    _ ≤ (weightMass*gaussianMass)*y^(-(1/2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (exp_neg_le_rpow hy)
        (mul_nonneg weightMass_nonneg gaussianMass_nonneg)
    _ ≤ _ := by
      have hp := (Real.rpow_pos_of_pos hy0 (-(1/2 : ℝ))).le
      nlinarith

theorem decay : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ y : ℝ, 0 < y → (y ≤ 1 → |phi y| ≤ C₁*y^2) ∧
      (1 ≤ y → |phi y| ≤ C₂*y^(-(1/2 : ℝ))) := by
  refine ⟨lowMass+1, weightMass*gaussianMass+1, ?_, ?_, ?_⟩
  · linarith [lowMass_nonneg]
  · have h := mul_nonneg weightMass_nonneg gaussianMass_nonneg
    linarith
  · intro y hy
    exact ⟨fun _ => phi_low hy, phi_high⟩

end ParityBessel

theorem Conjectures.SieveParity.BesselKuznetsovTransformDecay : open MeasureTheory in ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ y : ℝ, 0 < y → let Φ (z : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1 / 4) * Real.exp (-t ^ 2) * t * Real.sinh (Real.pi * t) * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cos (2 * t * u)); (y ≤ 1 → |Φ y| ≤ C₁ * y ^ 2) ∧ (1 ≤ y → |Φ y| ≤ C₂ * y ^ (-(1 / 2 : ℝ))) := by
  exact ParityBessel.decay
