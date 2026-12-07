import Mathlib

open MeasureTheory Set Filter
open scoped Interval Topology

namespace LegendreCirclePeripheral

noncomputable def s (t : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * t * u)

theorem s_zero : s 0 = 2 := by
  norm_num [s]

theorem s_even (t : ℝ) : s (-t) = s t := by
  unfold s
  apply congrArg (fun r : ℝ => 2 * r)
  apply intervalIntegral.integral_congr
  intro u _
  change Real.cos (2 * Real.pi * -t * u) = _
  rw [show 2 * Real.pi * -t * u = -(2 * Real.pi * t * u) by ring, Real.cos_neg]

private theorem abs_difference_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem continuous_integrable {f : ℝ → ℝ} {a b : ℝ} (h : Continuous f) :
    IntervalIntegrable f volume a b := h.intervalIntegrable _ _

private theorem integral_abs_bound {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Icc a b, |f x| ≤ g x) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, g x :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab hf.abs hg h)

theorem s_abs_le (t : ℝ) : |s t| ≤ 2 := by
  have h := integral_abs_bound (a := 0) (b := 1)
    (f := fun u => Real.cos (2 * Real.pi * t * u)) (g := fun _ => 1)
    (by norm_num) (continuous_integrable (by fun_prop)) intervalIntegrable_const
    (fun u _ => Real.abs_cos_le_one _)
  norm_num at h
  rw [s, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

theorem s_eq_sin_div {t : ℝ} (ht : t ≠ 0) :
    s t = Real.sin (2 * Real.pi * t) / (Real.pi * t) := by
  rw [s, intervalIntegral.integral_comp_mul_left Real.cos
    (show 2 * Real.pi * t ≠ 0 by positivity), mul_zero, mul_one, integral_cos]
  simp [Real.sin_zero]
  field_simp

private noncomputable def kernelDeriv (n : ℕ) (t : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, (2 * Real.pi * u) ^ n *
    Real.cos (2 * Real.pi * t * u + n * (Real.pi / 2))

private theorem kernelDeriv_zero : kernelDeriv 0 = s := by
  funext t
  simp [kernelDeriv, s]

private theorem kernel_integrand_bound (n : ℕ) (t u : ℝ) (hu : 0 ≤ u) :
    |(2 * Real.pi * u) ^ n * Real.cos (2 * Real.pi * t * u + n * (Real.pi / 2))| ≤
      (2 * Real.pi * u) ^ n := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi * u) ^ n)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private theorem kernelDeriv_step (n : ℕ) (t : ℝ) :
    HasDerivAt (kernelDeriv n) (kernelDeriv (n + 1) t) t := by
  let F (z u : ℝ) :=
    (2 * Real.pi * u) ^ n * Real.cos (2 * Real.pi * z * u + n * (Real.pi / 2))
  let D (z u : ℝ) :=
    (2 * Real.pi * u) ^ (n + 1) *
      Real.cos (2 * Real.pi * z * u + (↑(n + 1) : ℝ) * (Real.pi / 2))
  have hF (z : ℝ) : Continuous (F z) := by unfold F; fun_prop
  have hD (z : ℝ) : Continuous (D z) := by unfold D; fun_prop
  have hd (z u : ℝ) : HasDerivAt (fun y => F y u) (D z u) z := by
    have hlinear : HasDerivAt (fun y : ℝ => 2 * Real.pi * y * u + n * (Real.pi / 2))
        (2 * Real.pi * u) z := by
      simpa using (((hasDerivAt_id z).const_mul (2 * Real.pi)).mul_const u).add_const
        ((n : ℝ) * (Real.pi / 2))
    convert hlinear.cos.const_mul ((2 * Real.pi * u) ^ n) using 1
    unfold D
    rw [Nat.cast_succ, show 2 * Real.pi * z * u + ((n : ℝ) + 1) * (Real.pi / 2) =
      (2 * Real.pi * z * u + n * (Real.pi / 2)) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, pow_succ]
    ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume) (a := 0) (b := 1) (x₀ := t)
    (s := univ) (bound := fun u => (2 * Real.pi * u) ^ (n + 1)) univ_mem
    (Eventually.of_forall fun z => (hF z).aestronglyMeasurable)
    ((hF t).intervalIntegrable _ _) (hD t).aestronglyMeasurable
    (Eventually.of_forall fun u hu z _ => by
      rw [Real.norm_eq_abs]
      exact kernel_integrand_bound (n + 1) z u
        (by have := (uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hu; exact this.1.le))
    (continuous_integrable (by fun_prop)) (Eventually.of_forall fun u _ z _ => hd z u)
  exact h.2.const_mul 2

private theorem kernelDeriv_bound (n : ℕ) (t : ℝ) :
    |kernelDeriv n t| ≤ 2 * (2 * Real.pi) ^ n / (n + 1) := by
  have h := integral_abs_bound (a := 0) (b := 1)
    (f := fun u => (2 * Real.pi * u) ^ n * Real.cos (2 * Real.pi * t * u + n * (Real.pi / 2)))
    (g := fun u => (2 * Real.pi) ^ n * u ^ n)
    (by norm_num) (continuous_integrable (by fun_prop)) (continuous_integrable (by fun_prop))
    (fun u hu => by rw [← mul_pow]; exact kernel_integrand_bound n t u hu.1)
  rw [intervalIntegral.integral_const_mul] at h
  rw [integral_pow] at h
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at h
  rw [kernelDeriv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [div_eq_mul_inv, one_mul] using h) (by norm_num)

private theorem hasDerivAt_s (t : ℝ) : HasDerivAt s (kernelDeriv 1 t) t := by
  rw [← kernelDeriv_zero]
  exact kernelDeriv_step 0 t

theorem s_differentiable : Differentiable ℝ s := fun t =>
  (hasDerivAt_s t).differentiableAt

theorem s_continuous : Continuous s := s_differentiable.continuous

theorem s_deriv_abs_le (t : ℝ) : |deriv s t| ≤ 2 * Real.pi := by
  rw [(hasDerivAt_s t).deriv]
  simpa only [pow_one, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, mul_comm (2 : ℝ),
    mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using kernelDeriv_bound 1 t

private theorem lipschitz_of_deriv {f f' : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t, |f' t| ≤ C) (x y : ℝ) :
    |f x - f y| ≤ C * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (fun t _ => (hd t).hasDerivWithinAt)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hb t)
      (mem_univ y) (mem_univ x)

theorem s_lipschitz (x y : ℝ) : |s x - s y| ≤ 2 * Real.pi * |x - y| :=
  lipschitz_of_deriv (fun t => (s_differentiable t).hasDerivAt) s_deriv_abs_le x y

theorem s_deriv_abs_le_pos {t : ℝ} (ht : 0 < t) :
    |deriv s t| ≤ 2 / t + 1 / (Real.pi * t ^ 2) := by
  have harg : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hden : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hd := harg.sin.div hden (ne_of_gt (mul_pos Real.pi_pos ht))
  have he : s =ᶠ[𝓝 t] fun x => Real.sin (2 * Real.pi * x) / (Real.pi * x) := by
    filter_upwards [eventually_ne_nhds ht.ne'] with x hx using s_eq_sin_div hx
  rw [(hd.congr_of_eventuallyEq he).deriv]
  have heq : (Real.cos (2 * Real.pi * t) * (2 * Real.pi) * (Real.pi * t) -
      Real.sin (2 * Real.pi * t) * Real.pi) / (Real.pi * t) ^ 2 =
      2 / t * Real.cos (2 * Real.pi * t) -
        1 / (Real.pi * t ^ 2) * Real.sin (2 * Real.pi * t) := by
    field_simp
  rw [heq]
  refine (abs_difference_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / t),
    abs_of_nonneg (by positivity : 0 ≤ 1 / (Real.pi * t ^ 2))]
  exact add_le_add (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))

theorem s_deriv_abs_le_large {x : ℝ} (hx : 1 ≤ x) :
    |deriv s x| ≤ 232 / (100 * x) := by
  have hp := Real.pi_gt_d2
  have hx0 : 0 < x := by linarith
  refine (s_deriv_abs_le_pos hx0).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < 100 * x)).2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]

noncomputable def S (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, s t

theorem S_zero : S 0 = 0 := by simp [S]

theorem S_odd (x : ℝ) : S (-x) = -S x := by
  unfold S
  rw [intervalIntegral.integral_symm (-x) 0]
  congr 1
  simpa only [s_even, neg_neg, neg_zero] using
    (intervalIntegral.integral_comp_neg (a := 0) (b := x) s).symm

theorem hasDerivAt_S (x : ℝ) : HasDerivAt S (s x) x :=
  intervalIntegral.integral_hasDerivAt_right (s_continuous.intervalIntegrable _ _)
    s_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter s_continuous.continuousAt

theorem S_continuous : Continuous S :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_S x).continuousAt

noncomputable def G (v : ℝ) : ℝ := S v - S (v - 2)

theorem G_in_eq (v : ℝ) : G v - 1 = S v + S (2 - v) - 1 := by
  rw [G, show v - 2 = -(2 - v) by ring, S_odd, sub_neg_eq_add]

theorem G_out_pos_eq (x : ℝ) : G (2 + x) = S (x + 2) - S x := by
  unfold G
  ring_nf

theorem G_out_neg_eq (x : ℝ) : G (-x) = S (x + 2) - S x := by
  rw [G, show -x - 2 = -(x + 2) by ring, S_odd, S_odd]
  ring

private theorem translate_deriv {f : ℝ → ℝ} {d x c : ℝ}
    (h : HasDerivAt f d (x - c)) : HasDerivAt (fun y => f (y - c)) d x := by
  have hshift : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
  simpa only [Function.comp_def, mul_one] using h.comp x hshift

theorem hasDerivAt_G (v : ℝ) : HasDerivAt G (s v - s (v - 2)) v :=
  (hasDerivAt_S v).sub (translate_deriv (hasDerivAt_S (v - 2)))

theorem G_lipschitz (x y : ℝ) : |G x - G y| ≤ 4 * |x - y| :=
  lipschitz_of_deriv hasDerivAt_G
    (fun v => (abs_difference_le _ _).trans (by linarith [s_abs_le v, s_abs_le (v - 2)])) x y

private theorem hasDerivAt_deriv_G (v : ℝ) :
    HasDerivAt (deriv G) (deriv s v - deriv s (v - 2)) v := by
  have he : deriv G = fun y => s y - s (y - 2) :=
    funext fun y => (hasDerivAt_G y).deriv
  rw [he]
  exact (s_differentiable v).hasDerivAt.sub
    (translate_deriv (s_differentiable (v - 2)).hasDerivAt)

theorem G_second_abs_le (v : ℝ) : |deriv (deriv G) v| ≤ 4 * Real.pi := by
  rw [(hasDerivAt_deriv_G v).deriv]
  exact (abs_difference_le _ _).trans (by linarith [s_deriv_abs_le v, s_deriv_abs_le (v - 2)])

theorem G_second_abs_le_large {x : ℝ} (hx : 1 ≤ x) :
    |deriv (deriv G) (2 + x)| ≤ 232 / (100 * x) + 232 / (100 * (x + 2)) := by
  rw [(hasDerivAt_deriv_G (2 + x)).deriv, show 2 + x - 2 = x by ring, add_comm 2 x]
  exact (abs_difference_le _ _).trans (by
    linarith [s_deriv_abs_le_large hx, s_deriv_abs_le_large (x := x + 2) (by linarith)])

private theorem continuousOn_pos_interval {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ContinuousOn f (Ioi 0)) : ContinuousOn f [[a, b]] := by
  rw [uIcc_of_le hab]
  exact h.mono (fun _ hx => ha.trans_le hx.1)

private theorem linear_angle_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)

private noncomputable def tailBoundary (t : ℝ) : ℝ :=
  -(Real.cos (2 * Real.pi * t) / (2 * Real.pi ^ 2)) * t⁻¹ -
    Real.sin (2 * Real.pi * t) / (4 * Real.pi ^ 3) * (t⁻¹) ^ 2

-- The two boundary terms come from differentiating the two successive products.
theorem tail_expansion {x : ℝ} (hx : 0 < x) :
    S (x + 2) - S x =
      (Real.cos (2 * Real.pi * x) / (2 * Real.pi ^ 2)) * (x⁻¹ - (x + 2)⁻¹) -
      (Real.sin (2 * Real.pi * x) / (4 * Real.pi ^ 3)) * ((x + 2)⁻¹ ^ 2 - x⁻¹ ^ 2) -
      (1 / (2 * Real.pi ^ 3)) *
        ∫ t in x..(x + 2), Real.sin (2 * Real.pi * t) / t ^ 3 := by
  let r (t : ℝ) := Real.sin (2 * Real.pi * t) / t ^ 3
  have hr : ContinuousOn r (Ioi 0) := by
    unfold r
    exact (by fun_prop : Continuous fun t : ℝ => Real.sin (2 * Real.pi * t)).continuousOn.div
      (by fun_prop)
      (fun t ht => pow_ne_zero _ (ne_of_gt ht))
  have hi : IntervalIntegrable r volume x (x + 2) :=
    (continuousOn_pos_interval hx (by linarith) hr).intervalIntegrable
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt tailBoundary (s t + (1 / (2 * Real.pi ^ 3)) * r t) t := by
    have hId : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id t
    have hv := hId.inv ht.ne'
    have hc := ((linear_angle_deriv t).cos.div_const (2 * Real.pi ^ 2)).neg.mul hv
    have hs := ((linear_angle_deriv t).sin.div_const (4 * Real.pi ^ 3)).mul (hv.pow 2)
    convert hc.sub hs using 1
    · rfl
    · rw [s_eq_sin_div ht.ne']
      unfold r
      simp only [Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]
      norm_num
      field_simp
      ring
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := x + 2)
    (fun t ht => hd t (hx.trans_le ((uIcc_of_le (by linarith : x ≤ x + 2)) ▸ ht).1))
    ((s_continuous.intervalIntegrable x (x + 2)).add (hi.const_mul _))
  rw [intervalIntegral.integral_add (s_continuous.intervalIntegrable _ _) (hi.const_mul _),
    intervalIntegral.integral_const_mul] at hf
  rw [S, S, intervalIntegral.integral_interval_sub_left (s_continuous.intervalIntegrable _ _)
    (s_continuous.intervalIntegrable _ _)]
  unfold tailBoundary at hf
  have arg : 2 * Real.pi * (x + 2) = 2 * Real.pi * x + 2 * Real.pi + 2 * Real.pi := by ring
  rw [arg, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi] at hf
  change (∫ t in x..x + 2, s t) + _ * (∫ t in x..x + 2, r t) = _ at hf
  change _ = _ - (1 / (2 * Real.pi ^ 3)) * (∫ t in x..x + 2, r t)
  linear_combination hf

private theorem inv_power_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (∫ t in a..b, (t⁻¹) ^ (n + 2)) = (a⁻¹ ^ (n + 1) - b⁻¹ ^ (n + 1)) / (n + 1) := by
  have hd (t : ℝ) (ht : t ≠ 0) :
      HasDerivAt (fun t : ℝ => -(t⁻¹ ^ (n + 1)) / (n + 1)) (t⁻¹ ^ (n + 2)) t := by
    have hId : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    convert ((hId.inv ht).pow (n + 1)).neg.div_const ((n : ℝ) + 1) using 1
    simp only [Pi.inv_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [pow_succ (t⁻¹) (n + 1), pow_succ (t⁻¹) n]
    field_simp
  have hc : ContinuousOn (fun t : ℝ => (t⁻¹) ^ (n + 2)) (Ioi 0) :=
    (continuousOn_id.inv₀ fun _ ht => (mem_Ioi.mp ht).ne').pow _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (ha.trans_le ((uIcc_of_le hab) ▸ ht).1).ne')
    (continuousOn_pos_interval ha hab hc).intervalIntegrable]
  ring

private noncomputable def positiveCos (t : ℝ) : ℝ :=
  max 0 (Real.cos (2 * Real.pi * t))

private theorem positiveCos_cont : Continuous positiveCos := by
  unfold positiveCos
  fun_prop

private theorem integral_positiveCos (k : ℕ) :
    (∫ t in (k : ℝ)..(k + 1 : ℝ), positiveCos t) = Real.pi⁻¹ := by
  have hshift := intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := 1) positiveCos (k : ℝ)
  rw [zero_add, add_comm 1 (k : ℝ)] at hshift
  rw [← hshift]
  have hperiod (t : ℝ) : positiveCos (t + k) = positiveCos t := by
    unfold positiveCos
    rw [show 2 * Real.pi * (t + k) = 2 * Real.pi * t + k * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  simp only [hperiod]
  have hc (a b : ℝ) :
      (∫ t in a..b, Real.cos (2 * Real.pi * t)) =
        (2 * Real.pi)⁻¹ * (Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)) := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos
      (show 2 * Real.pi ≠ 0 by positivity), integral_cos]
    rfl
  have hfirst : (∫ t in (0 : ℝ)..(1 / 4), positiveCos t) =
      ∫ t in (0 : ℝ)..(1 / 4), Real.cos (2 * Real.pi * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
    unfold positiveCos
    apply max_eq_right
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  have hmiddle : (∫ t in (1 / 4 : ℝ)..(3 / 4), positiveCos t) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at ht
    unfold positiveCos
    apply max_eq_left
    exact Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
  have hlast : (∫ t in (3 / 4 : ℝ)..1, positiveCos t) =
      ∫ t in (3 / 4 : ℝ)..1, Real.cos (2 * Real.pi * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)] at ht
    unfold positiveCos
    apply max_eq_right
    rw [show 2 * Real.pi * t = (2 * Real.pi * t - 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (positiveCos_cont.intervalIntegrable 0 (3 / 4)) (positiveCos_cont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (positiveCos_cont.intervalIntegrable _ (1 / 4)) (positiveCos_cont.intervalIntegrable _ _),
    hfirst, hmiddle, hlast, hc, hc]
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    show 2 * Real.pi * (3 / 4) = -(Real.pi / 2) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  simp only [mul_zero, mul_one, Real.sin_zero, sub_zero, add_zero, Real.sin_two_pi, zero_sub, neg_neg]
  field_simp
  norm_num

private noncomputable def outer (x : ℝ) : ℝ := max 0 (S (x + 2) - S x)

private theorem outer_cont : Continuous outer := by
  unfold outer
  exact continuous_const.max ((S_continuous.comp (continuous_id.add_const 2)).sub S_continuous)

private noncomputable def invDiff (x : ℝ) : ℝ := x⁻¹ - (x + 2)⁻¹

private theorem invDiff_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    invDiff y ≤ invDiff x := by
  have he (t : ℝ) (ht : 0 < t) : invDiff t = 2 / (t * (t + 2)) := by
    unfold invDiff
    field_simp
    ring
  have hy := hx.trans_le hxy
  rw [he x hx, he y hy]
  gcongr

private theorem invDiff_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ invDiff x := by
  exact sub_nonneg.mpr (inv_le_inv₀ (by positivity) hx |>.mpr (by linarith))

private theorem tail_pointwise {x : ℝ} (hx : 0 < x) :
    outer x ≤ invDiff x * positiveCos x / (2 * Real.pi ^ 2) +
      (x⁻¹ ^ 2 - (x + 2)⁻¹ ^ 2) / (2 * Real.pi ^ 3) := by
  have hpow : (x + 2)⁻¹ ^ 2 ≤ x⁻¹ ^ 2 := by
    have hi : (x + 2)⁻¹ ≤ x⁻¹ := sub_nonneg.mp (invDiff_nonneg hx)
    gcongr
  have hr : ContinuousOn (fun t : ℝ => Real.sin (2 * Real.pi * t) / t ^ 3) (Ioi 0) := by
    exact (by fun_prop : Continuous fun t : ℝ => Real.sin (2 * Real.pi * t)).continuousOn.div
      (by fun_prop) (fun t ht => pow_ne_zero _ (mem_Ioi.mp ht).ne')
  have hi : |∫ t in x..x + 2, Real.sin (2 * Real.pi * t) / t ^ 3| ≤
      (x⁻¹ ^ 2 - (x + 2)⁻¹ ^ 2) / 2 := by
    have hc : ContinuousOn (fun t : ℝ => t⁻¹ ^ 3) (Ioi 0) :=
      (continuousOn_id.inv₀ fun _ ht => (mem_Ioi.mp ht).ne').pow _
    have hb := integral_abs_bound (by linarith : x ≤ x + 2)
      (continuousOn_pos_interval hx (by linarith) hr).intervalIntegrable
      (continuousOn_pos_interval hx (by linarith) hc).intervalIntegrable
      (fun t ht => by
        have hp : 0 < t := hx.trans_le ht.1
        rw [abs_div, abs_of_pos (pow_pos hp _), inv_pow]
        rw [← one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (pow_nonneg hp.le _))
    simpa only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using
      hb.trans_eq (inv_power_integral hx (by linarith) 1)
  have hcos : Real.cos (2 * Real.pi * x) * invDiff x ≤ positiveCos x * invDiff x :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (invDiff_nonneg hx)
  have hs := mul_le_mul_of_nonneg_right (Real.sin_le_one (2 * Real.pi * x)) (sub_nonneg.mpr hpow)
  have hremain := neg_le_of_abs_le hi
  unfold outer
  apply max_le
  · exact add_nonneg (div_nonneg (mul_nonneg (invDiff_nonneg hx) (le_max_left _ _)) (by positivity))
      (div_nonneg (sub_nonneg.mpr hpow) (by positivity))
  · rw [tail_expansion hx]
    have hc := div_le_div_of_nonneg_right hcos (by positivity : 0 ≤ 2 * Real.pi ^ 2)
    have hs' := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 4 * Real.pi ^ 3)
    have hr' := div_le_div_of_nonneg_right hremain (by positivity : 0 ≤ 2 * Real.pi ^ 3)
    calc
      _ ≤ positiveCos x * invDiff x / (2 * Real.pi ^ 2) +
          (x⁻¹ ^ 2 - (x + 2)⁻¹ ^ 2) / (4 * Real.pi ^ 3) +
          ((x⁻¹ ^ 2 - (x + 2)⁻¹ ^ 2) / 2) / (2 * Real.pi ^ 3) := by
        change Real.cos (2 * Real.pi * x) / (2 * Real.pi ^ 2) * invDiff x - _ - _ ≤ _
        have he : Real.cos (2 * Real.pi * x) / (2 * Real.pi ^ 2) * invDiff x -
            Real.sin (2 * Real.pi * x) / (4 * Real.pi ^ 3) * ((x + 2)⁻¹ ^ 2 - x⁻¹ ^ 2) -
            1 / (2 * Real.pi ^ 3) * (∫ t in x..x + 2, Real.sin (2 * Real.pi * t) / t ^ 3) =
            Real.cos (2 * Real.pi * x) * invDiff x / (2 * Real.pi ^ 2) +
            Real.sin (2 * Real.pi * x) * (x⁻¹ ^ 2 - (x + 2)⁻¹ ^ 2) / (4 * Real.pi ^ 3) -
            (∫ t in x..x + 2, Real.sin (2 * Real.pi * t) / t ^ 3) / (2 * Real.pi ^ 3) := by ring
        rw [he]
        simpa only [one_mul, neg_div, sub_neg_eq_add] using
          sub_le_sub (add_le_add hc hs') hr'
      _ = _ := by ring

private theorem integral_weightedCos {n : ℕ} (hn : 16 ≤ n) :
    (∫ x in (16 : ℝ)..(n : ℝ), invDiff x * positiveCos x) ≤
      ((16 : ℝ)⁻¹ + (17 : ℝ)⁻¹ - ((n : ℝ)⁻¹ + ((n : ℝ) + 1)⁻¹)) * Real.pi⁻¹ := by
  have hc : ContinuousOn (fun x => invDiff x * positiveCos x) (Ioi (0 : ℝ)) := by
    unfold invDiff
    exact ((continuousOn_id.inv₀ fun _ hx => (mem_Ioi.mp hx).ne').sub
      ((continuous_id.add_const 2).continuousOn.inv₀ fun x hx =>
        ne_of_gt (by change 0 < x + 2; linarith [mem_Ioi.mp hx]))).mul positiveCos_cont.continuousOn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hint : IntervalIntegrable (fun x => invDiff x * positiveCos x) volume (n : ℝ) (n + 1 : ℝ) :=
      (continuousOn_pos_interval hpos (by linarith) hc).intervalIntegrable
    have hstep : (∫ x in (n : ℝ)..(n + 1 : ℝ), invDiff x * positiveCos x) ≤
        invDiff n * Real.pi⁻¹ := by
      rw [← integral_positiveCos, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith) hint
        ((positiveCos_cont.const_mul _).intervalIntegrable _ _)
      exact fun x hx => mul_le_mul_of_nonneg_right (invDiff_mono hpos hx.1) (le_max_left _ _)
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (continuousOn_pos_interval (by norm_num) h16 hc).intervalIntegrable hint]
    change (∫ x in (n : ℝ)..(n + 1 : ℝ), invDiff x * positiveCos x) ≤
      ((n : ℝ)⁻¹ - ((n : ℝ) + 2)⁻¹) * Real.pi⁻¹ at hstep
    have he : (n : ℝ) + 1 + 1 = n + 2 := by ring
    rw [he]
    linarith only [ih, hstep]

private theorem integral_inv_sq_diff {b : ℝ} (hb : 16 ≤ b) :
    (∫ x in (16 : ℝ)..b, x⁻¹ ^ 2 - (x + 2)⁻¹ ^ 2) ≤ (16 : ℝ)⁻¹ - (18 : ℝ)⁻¹ := by
  have hpos : 0 < b := by linarith
  have hc : ContinuousOn (fun x : ℝ => x⁻¹ ^ 2) (Ioi 0) :=
    (continuousOn_id.inv₀ fun _ ht => (mem_Ioi.mp ht).ne').pow _
  have hc' : ContinuousOn (fun x : ℝ => (x + 2)⁻¹ ^ 2) (Ioi 0) :=
    hc.comp (continuous_id.add_const 2).continuousOn
      (fun x hx => mem_Ioi.mpr (by change 0 < x + 2; linarith [mem_Ioi.mp hx]))
  rw [intervalIntegral.integral_sub
    (continuousOn_pos_interval (by norm_num) hb hc).intervalIntegrable
    (continuousOn_pos_interval (by norm_num) hb hc').intervalIntegrable,
    intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹ ^ 2)]
  rw [inv_power_integral (n := 0) (by norm_num) hb,
    inv_power_integral (n := 0) (by norm_num) (by linarith : (16 : ℝ) + 2 ≤ b + 2)]
  norm_num
  have := invDiff_nonneg hpos
  unfold invDiff at this
  linarith

theorem tail_overshoot_le (b : ℝ) (hb : 16 ≤ b) :
    (∫ x in (16 : ℝ)..b, max 0 (S (x + 2) - S x)) ≤ (21 / 10000 : ℝ) := by
  let n := ⌈b⌉₊
  have hbn : b ≤ n := Nat.le_ceil _
  have h16 : (16 : ℝ) ≤ n := hb.trans hbn
  have hn : 16 ≤ n := by exact_mod_cast h16
  change (∫ x in (16 : ℝ)..b, outer x) ≤ _
  refine (intervalIntegral.integral_mono_interval le_rfl hb hbn
    (Eventually.of_forall fun x => le_max_left _ _) (outer_cont.intervalIntegrable _ _)).trans ?_
  let f (x : ℝ) := invDiff x * positiveCos x
  let g (x : ℝ) := x⁻¹ ^ 2 - (x + 2)⁻¹ ^ 2
  have hci : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ fun _ ht => (mem_Ioi.mp ht).ne'
  have hcj : ContinuousOn (fun x : ℝ => (x + 2)⁻¹) (Ioi 0) :=
    hci.comp (by fun_prop) (fun x hx => mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]))
  have hf : IntervalIntegrable f volume 16 n :=
    (continuousOn_pos_interval (by norm_num) h16
      ((hci.sub hcj).mul positiveCos_cont.continuousOn)).intervalIntegrable
  have hg : IntervalIntegrable g volume 16 n :=
    (continuousOn_pos_interval (by norm_num) h16 ((hci.pow 2).sub (hcj.pow 2))).intervalIntegrable
  have hbound := intervalIntegral.integral_mono_on h16 (outer_cont.intervalIntegrable _ _)
    ((hf.div_const (2 * Real.pi ^ 2)).add (hg.div_const (2 * Real.pi ^ 3)))
    (fun x hx => tail_pointwise (by linarith [hx.1]))
  rw [intervalIntegral.integral_add (hf.div_const _) (hg.div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_div] at hbound
  refine hbound.trans ?_
  have hw := (integral_weightedCos hn).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity : 0 ≤ Real.pi⁻¹))
  have hr := integral_inv_sq_diff h16
  refine (add_le_add (div_le_div_of_nonneg_right hw (by positivity))
    (div_le_div_of_nonneg_right hr (by positivity))).trans ?_
  have hp : (314 / 100 : ℝ) ^ 3 ≤ Real.pi ^ 3 := by
    gcongr
    convert Real.pi_gt_d2.le using 1; norm_num
  have he : ((16 : ℝ)⁻¹ + (17 : ℝ)⁻¹) * Real.pi⁻¹ / (2 * Real.pi ^ 2) +
      ((16 : ℝ)⁻¹ - (18 : ℝ)⁻¹) / (2 * Real.pi ^ 3) =
      ((16 : ℝ)⁻¹ + (17 : ℝ)⁻¹ + (16 : ℝ)⁻¹ - (18 : ℝ)⁻¹) / (2 * Real.pi ^ 3) := by
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity)).2
  norm_num at hp ⊢
  linarith


private theorem kernelDeriv_iterated (n : ℕ) : iteratedDeriv n s = kernelDeriv n := by
  induction n with
  | zero => simpa using kernelDeriv_zero.symm
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (kernelDeriv_step n x).deriv

private theorem s_contDiff_nat (n : ℕ) : ContDiff ℝ n s := by
  apply contDiff_nat_iff_iteratedDeriv.2
  constructor
  · intro m _
    rw [kernelDeriv_iterated]
    exact continuous_iff_continuousAt.2 fun x => (kernelDeriv_step m x).continuousAt
  · intro m _
    rw [kernelDeriv_iterated]
    exact fun x => (kernelDeriv_step m x).differentiableAt

private theorem s_fourth_bound (t : ℝ) : |iteratedDeriv 4 s t| ≤ 625 := by
  rw [kernelDeriv_iterated]
  refine (kernelDeriv_bound 4 t).trans ?_
  have hpi : 2 * Real.pi ≤ (6284 / 1000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hp : (2 * Real.pi) ^ 4 ≤ (6284 / 1000 : ℝ) ^ 4 := by gcongr
  norm_num
  linarith

private noncomputable def taylorAt (f : ℝ → ℝ) (a x : ℝ) : ℕ → ℝ
  | 0 => f a
  | n + 1 => taylorAt f a x n + iteratedDeriv (n + 1) f a * (x - a) ^ (n + 1) / (n + 1).factorial

private theorem taylorWithin_eq_at {f : ℝ → ℝ} {a x : ℝ} (hne : a ≠ x)
    (n : ℕ) (hf : ContDiff ℝ n f) :
    taylorWithinEval f n [[a, x]] a x = taylorAt f a x n := by
  induction n with
  | zero => simp [taylorAt]
  | succ n ih =>
    have hd := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      hf.contDiffAt (left_mem_uIcc (a := a) (b := x))
    rw [taylorWithinEval_succ, ih (hf.of_le (by exact_mod_cast n.le_succ)), hd, taylorAt]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, smul_eq_mul]
    ring

private theorem taylorAt_error {f : ℝ → ℝ} {a x M : ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) (_hM : 0 ≤ M)
    (hb : ∀ t, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f x - taylorAt f a x n| ≤ M * |x - a| ^ (n + 1) / (n + 1).factorial := by
  by_cases h : a = x
  · subst x
    have he (m : ℕ) : taylorAt f a a m = f a := by
      induction m with
      | zero => rfl
      | succ m ih => simp [taylorAt, ih]
    simp [he]
  · obtain ⟨t, _, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) h hf.contDiffOn
    rw [taylorWithin_eq_at h n (hf.of_le (by exact_mod_cast n.le_succ))] at ht
    rw [ht, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    gcongr
    exact hb t

private theorem integral_shift_pow (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, (x - a) ^ n) = (b - a) ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ n), sub_self, integral_pow]
  simp

private noncomputable def simpson (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)

private theorem simpson_s_error {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, s x) - simpson s a b| ≤ 11 * (b - a) ^ 5 := by
  let p (x : ℝ) := taylorAt s a x 3
  let c (m : ℕ) := iteratedDeriv m s a
  have he (x : ℝ) :
      p x = s a + c 1 * (x - a) + (c 2 / 2) * (x - a) ^ 2 + (c 3 / 6) * (x - a) ^ 3 := by
    unfold p c
    norm_num [taylorAt, Nat.factorial]
    ring
  have hp : Continuous p := by
    rw [show p = _ from funext he]
    fun_prop
  have hquad : (∫ x in a..b, p x) = simpson p a b := by
    unfold simpson
    simp_rw [he]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      have h1 : (∫ x in a..b, x - a) = (b - a) ^ 2 / 2 := by
        simpa only [pow_one, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using
          integral_shift_pow a b 1
      rw [h1, integral_shift_pow, integral_shift_pow]
      norm_num
      ring
    all_goals exact continuous_integrable (by fun_prop)
  have ht (x : ℝ) (hx : a ≤ x) : |s x - p x| ≤ (625 / 24) * (x - a) ^ 4 := by
    have h := taylorAt_error (n := 3) (a := a) (x := x) (s_contDiff_nat 4)
      (by norm_num : (0 : ℝ) ≤ 625) s_fourth_bound
    rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h
    norm_num [Nat.factorial] at h
    unfold p
    linarith
  have hi : |∫ x in a..b, s x - p x| ≤ (625 / 120) * (b - a) ^ 5 := by
    refine (integral_abs_bound hab ((s_continuous.sub hp).intervalIntegrable _ _)
      (continuous_integrable (by fun_prop)) (fun x hx => ht x hx.1)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_shift_pow]
    norm_num
    ring
  have hmid : a ≤ (a + b) / 2 := by linarith
  have hs : |simpson s a b - simpson p a b| ≤ (3125 / 576) * (b - a) ^ 5 := by
    have ha : s a - p a = 0 := by simp [he]
    rw [simpson, simpson, ← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (b - a) / 6),
      show s a + 4 * s ((a + b) / 2) + s b - (p a + 4 * p ((a + b) / 2) + p b) =
        4 * (s ((a + b) / 2) - p ((a + b) / 2)) + (s b - p b) by linarith only [ha] ]
    have he' : |4 * (s ((a + b) / 2) - p ((a + b) / 2)) + (s b - p b)| ≤
        4 * ((625 / 24) * ((a + b) / 2 - a) ^ 4) + (625 / 24) * (b - a) ^ 4 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ht _ hmid) (by norm_num)) (ht _ hab)
    exact (mul_le_mul_of_nonneg_left he' (by linarith : 0 ≤ (b - a) / 6)).trans_eq (by ring)
  have hs' : |simpson p a b - simpson s a b| ≤ (3125 / 576) * (b - a) ^ 5 := by
    rwa [abs_sub_comm]
  calc
    _ ≤ |(∫ x in a..b, s x - p x)| + |simpson p a b - simpson s a b| := by
      rw [intervalIntegral.integral_sub (s_continuous.intervalIntegrable _ _)
        (hp.intervalIntegrable _ _), hquad]
      exact abs_sub_le _ _ _
    _ ≤ _ := by linarith [pow_nonneg (sub_nonneg.mpr hab) 5]

private theorem quadratic_deriv (C x : ℝ) :
    HasDerivAt (fun t : ℝ => C / 2 * t ^ 2) (C * x) x := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h : HasDerivAt (fun t : ℝ => C / 2 * t ^ 2) (C / 2 * (2 * x)) x := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_one] using
      (hi.pow 2).const_mul (C / 2)
  convert h using 1
  ring

private theorem positive_trapezoid_cell {f f' f'' : ℝ → ℝ} {a b C : ℝ}
    (hab : a < b) (hC : 0 ≤ C)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hcurv : ∀ t ∈ Icc a b, -C ≤ f'' t) :
    (∫ x in a..b, max 0 (f x)) ≤
      (b - a) / 2 * (max 0 (f a) + max 0 (f b)) + C * (b - a) ^ 3 / 12 := by
  let q (x : ℝ) := C / 2 * x ^ 2
  let u (x : ℝ) := f x + q x
  have hu (x : ℝ) : HasDerivAt u (f' x + C * x) x :=
    (hf x).add (quadratic_deriv C x)
  have hu' (x : ℝ) : HasDerivAt (deriv u) (f'' x + C) x := by
    rw [show deriv u = fun t => f' t + C * t from funext fun t => (hu t).deriv]
    have hi : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h : HasDerivAt (f' + fun y : ℝ => C * y) (f'' x + C * 1) x :=
      (hf' x).add (hi.const_mul C)
    rw [mul_one] at h
    exact h
  have hconv : ConvexOn ℝ (Icc a b) u := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun x => (hu x).continuousAt).continuousOn
      (fun x _ => (hu x).differentiableAt.differentiableWithinAt)
      (fun x _ => (hu' x).differentiableAt.differentiableWithinAt)
    intro x hx
    change 0 ≤ deriv (deriv u) x
    rw [(hu' x).deriv]
    linarith [hcurv x (interior_subset hx)]
  let L (x : ℝ) := (b - x) / (b - a)
  let R (x : ℝ) := (x - a) / (b - a)
  let e (x : ℝ) := C / 2 * (x - a) * (b - x)
  let m (x : ℝ) := max 0 (f x)
  have hm : Continuous m := continuous_const.max
    (continuous_iff_continuousAt.2 fun x => (hf x).continuousAt)
  have pointwise (x : ℝ) (hx : x ∈ Icc a b) : m x ≤ L x * m a + R x * m b + e x := by
    have hd : 0 < b - a := sub_pos.mpr hab
    have hL : 0 ≤ L x := div_nonneg (sub_nonneg.mpr hx.2) hd.le
    have hR : 0 ≤ R x := div_nonneg (sub_nonneg.mpr hx.1) hd.le
    have hadd : L x + R x = 1 := by dsimp [L, R]; field_simp; ring
    have hmix : L x * a + R x * b = x := by dsimp [L, R]; field_simp; ring
    have h := hconv.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hL hR hadd
    change u (L x * a + R x * b) ≤ L x * u a + R x * u b at h
    rw [hmix] at h
    have he : L x * q a + R x * q b - q x = e x := by
      dsimp [L, R, q, e]
      field_simp
      ring
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (f a)) hL
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (f b)) hR
    change max 0 (f x) ≤ _
    apply max_le
    · dsimp [e, m]
      exact add_nonneg (add_nonneg (mul_nonneg hL (le_max_left _ _))
        (mul_nonneg hR (le_max_left _ _)))
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx.1)) (sub_nonneg.mpr hx.2))
    · dsimp [u] at h
      dsimp [m]
      linarith only [h, he, h1, h2]
  have hcont : Continuous (fun x => L x * m a + R x * m b + e x) := by
    unfold L R e
    fun_prop
  refine (intervalIntegral.integral_mono_on hab.le (hm.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) pointwise).trans_eq ?_
  let P (x : ℝ) := m a * (x - a) + ((m b - m a) / (2 * (b - a)) + C / 4 * (b - a)) *
      (x - a) ^ 2 - C / 6 * (x - a) ^ 3
  have hP (x : ℝ) : HasDerivAt P (L x * m a + R x * m b + e x) x := by
    have hv : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
    convert ((hv.const_mul (m a)).add ((hv.pow 2).const_mul
      ((m b - m a) / (2 * (b - a)) + C / 4 * (b - a)))).sub ((hv.pow 3).const_mul (C / 6)) using 1
    dsimp [L, R, e]
    norm_num
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP x)
    (hcont.intervalIntegrable _ _)]
  dsimp [P]
  field_simp
  ring


private def sinPoly {K : Type*} [Field K] (z : K) : K :=
  z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 -
    z ^ 11 / 39916800 + z ^ 13 / 6227020800 - z ^ 15 / 1307674368000

private def piRat : ℚ := 3141592653589793 / 1000000000000000

private theorem piRat_close : |(piRat : ℝ) - Real.pi| ≤ 1 / 1000000000000000 := by
  rw [abs_le]
  norm_num [piRat]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem piRat_gt_three : (3 : ℝ) < (piRat : ℝ) := by norm_num [piRat]

private theorem sinPoly_taylor (z : ℝ) : taylorAt Real.sin 0 z 16 = sinPoly z := by
  have hsin (n : ℕ) : iteratedDeriv (n + 2) Real.sin = -iteratedDeriv n Real.sin := by simp
  have h2 : iteratedDeriv 2 Real.sin = -iteratedDeriv 0 Real.sin := hsin 0
  have h3 : iteratedDeriv 3 Real.sin = -iteratedDeriv 1 Real.sin := hsin 1
  have h4 : iteratedDeriv 4 Real.sin = -iteratedDeriv 2 Real.sin := hsin 2
  have h5 : iteratedDeriv 5 Real.sin = -iteratedDeriv 3 Real.sin := hsin 3
  have h6 : iteratedDeriv 6 Real.sin = -iteratedDeriv 4 Real.sin := hsin 4
  have h7 : iteratedDeriv 7 Real.sin = -iteratedDeriv 5 Real.sin := hsin 5
  have h8 : iteratedDeriv 8 Real.sin = -iteratedDeriv 6 Real.sin := hsin 6
  have h9 : iteratedDeriv 9 Real.sin = -iteratedDeriv 7 Real.sin := hsin 7
  have h10 : iteratedDeriv 10 Real.sin = -iteratedDeriv 8 Real.sin := hsin 8
  have h11 : iteratedDeriv 11 Real.sin = -iteratedDeriv 9 Real.sin := hsin 9
  have h12 : iteratedDeriv 12 Real.sin = -iteratedDeriv 10 Real.sin := hsin 10
  have h13 : iteratedDeriv 13 Real.sin = -iteratedDeriv 11 Real.sin := hsin 11
  have h14 : iteratedDeriv 14 Real.sin = -iteratedDeriv 12 Real.sin := hsin 12
  have h15 : iteratedDeriv 15 Real.sin = -iteratedDeriv 13 Real.sin := hsin 13
  have h16 : iteratedDeriv 16 Real.sin = -iteratedDeriv 14 Real.sin := hsin 14
  norm_num [taylorAt, sinPoly, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    Nat.factorial]
  ring

-- The 65 rounded sine values occupy consecutive 34-bit fields.
-- The lowest field corresponds to angle zero.
private def sinQuarterData : ℕ :=
  0x2540be3ff94f77bc6a53541782949b9c9da512d236293e416f464d985b6b92d15bf9e4897f5049164151d2422f05d38f9d23a463a6181dd8d7da02363134390b8b06d9cd226acd43d883a55a561ad1d1c38519cd90e0daa816381a72f45dff3effd47de49b191ef9831bb79d462b0ddebfbe32757907951ccc008d570d539a45b9a42b556bebd56b5a577eea366bfe261d9047c3ac6154910b57a20bba95bad390056310801455cd56de94b254a3a4fb88a219326dda71497292e8918f96f0842ff4fa40fed7bad63c62bab50e418db9335a0e7f74c8cd4fe52ebe023ecad05ed3427be48c5890d3d54720a60c8c474486bb41979adb1c57754b28123d98bfc3a6c3a8b0af643f0c1d3f220703a82c6f400000000

private def sinQuarter (n : ℕ) : ℤ :=
  Int.ofNat (Nat.land (Nat.shiftRight sinQuarterData (34 * n)) (2 ^ 34 - 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem sinQuarter_check :
    ∀ i : Fin 65, |sinPoly (piRat * (i.val : ℚ) / 128) - (sinQuarter i.val : ℚ) / 10000000000|
      ≤ (1 / 10000000000 : ℚ) := by decide +kernel

private theorem sinQuarter_error (i : ℕ) (hi : i ≤ 64) :
    |Real.sin (Real.pi * (i : ℝ) / 128) - (sinQuarter i : ℝ) / 10000000000| ≤ 2 / 10000000000 := by
  let z : ℝ := (piRat : ℝ) * (i : ℝ) / 128
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h64 : (i : ℝ) ≤ 64 := by exact_mod_cast hi
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (by linarith [piRat_gt_three]) h0) (by norm_num)
  have hz' : z ≤ 8 / 5 := by
    dsimp [z]
    calc
      _ ≤ (piRat : ℝ) * 64 / 128 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h64 (by linarith [piRat_gt_three])) (by norm_num)
      _ ≤ _ := by norm_num [piRat]
  have htrig : |Real.sin z - sinPoly z| ≤ 1 / 20000000000 := by
    have ht := taylorAt_error (n := 16) (a := 0) (x := z)
      (Real.contDiff_sin : ContDiff ℝ 17 Real.sin) (by norm_num : (0 : ℝ) ≤ 1)
      (Real.abs_iteratedDeriv_sin_le_one 17)
    rw [sinPoly_taylor, sub_zero, abs_of_nonneg hz] at ht
    refine ht.trans ?_
    calc
      _ ≤ 1 * (8 / 5 : ℝ) ^ 17 / ((17 : ℕ).factorial : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have hpi : |Real.sin (Real.pi * (i : ℝ) / 128) - Real.sin z| ≤ 1 / 20000000000 := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    have he : Real.pi * (i : ℝ) / 128 - z = -((piRat : ℝ) - Real.pi) * ((i : ℝ) / 128) := by
      dsimp [z]
      ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) / 128)]
    calc
      _ ≤ (1 / 1000000000000000 : ℝ) * (64 / 128) := by gcongr; exact piRat_close
      _ ≤ _ := by norm_num
  have hrat := (Rat.cast_le (K := ℝ)).2 (sinQuarter_check ⟨i, by omega⟩)
  push_cast [sinPoly] at hrat
  change |sinPoly z - (sinQuarter i : ℝ) / 10000000000| ≤ 1 / 10000000000 at hrat
  calc
    _ ≤ |Real.sin (Real.pi * (i : ℝ) / 128) - Real.sin z| +
        |Real.sin z - sinPoly z| + |sinPoly z - (sinQuarter i : ℝ) / 10000000000| := by
      exact (abs_sub_le _ (sinPoly z) _).trans (add_le_add (abs_sub_le _ (Real.sin z) _) le_rfl)
    _ ≤ _ := by linarith

private def sinHalf (r : ℕ) : ℤ := sinQuarter (min r (128 - r))

private theorem sinHalf_error (r : ℕ) (hr : r ≤ 128) :
    |Real.sin (Real.pi * (r : ℝ) / 128) - (sinHalf r : ℝ) / 10000000000| ≤ 2 / 10000000000 := by
  have hr' : (r : ℝ) ≤ 128 := by exact_mod_cast hr
  by_cases h : r ≤ 64
  · simpa only [sinHalf, min_eq_left (show r ≤ 128 - r by omega)] using sinQuarter_error r h
  · rw [sinHalf, min_eq_right (show 128 - r ≤ r by omega)]
    have hrw : Real.pi * ((128 - r : ℕ) : ℝ) / 128 = Real.pi - Real.pi * (r : ℝ) / 128 := by
      rw [Nat.cast_sub hr, Nat.cast_ofNat]
      ring
    simpa only [hrw, Real.sin_pi_sub] using sinQuarter_error (128 - r) (by omega)

private def sinFixed (n : ℕ) : ℤ :=
  let r := Nat.mod n 256
  if r < 128 then sinHalf r else -sinHalf (r - 128)

private theorem sinFixed_error (n : ℕ) :
    |Real.sin (Real.pi * (n : ℝ) / 128) - (sinFixed n : ℝ) / 10000000000| ≤ 2 / 10000000000 := by
  let r := Nat.mod n 256
  have hr : r < 256 := Nat.mod_lt _ (by decide)
  have hn : (n : ℝ) = (r : ℝ) + 256 * (n / 256 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n 256).symm
  have hang : Real.pi * (n : ℝ) / 128 = Real.pi * (r : ℝ) / 128 +
      (n / 256 : ℕ) * (2 * Real.pi) := by
    rw [hn]
    ring
  rw [hang, Real.sin_add_nat_mul_two_pi]
  unfold sinFixed
  change |Real.sin (Real.pi * (r : ℝ) / 128) -
      ((if r < 128 then sinHalf r else -sinHalf (r - 128)) : ℤ) / (10000000000 : ℝ)| ≤ _
  split_ifs with h
  · exact sinHalf_error r h.le
  · have h' : 128 ≤ r := by omega
    have he : Real.pi * (r : ℝ) / 128 = Real.pi * ((r - 128 : ℕ) : ℝ) / 128 + Real.pi := by
      rw [Nat.cast_sub h', Nat.cast_ofNat]
      ring
    rw [he, Real.sin_add_pi, Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm]
    have hb : r - 128 ≤ 128 := by omega
    exact sinHalf_error (r - 128) hb

private def sincFixed (n : ℕ) : ℤ :=
  if n = 0 then 20000000000
  else sinFixed n * (256 * 1000000000000000) / (3141592653589793 * (n : ℤ))

private theorem ediv_real_error (a b : ℤ) (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ) - ((a / b : ℤ) : ℝ)| ≤ 1 := by
  have hbp : (0 : ℝ) < b := by exact_mod_cast hb
  have hlo : ((a / b : ℤ) : ℝ) * (b : ℝ) ≤ a := by
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  have hhi : (a : ℝ) < (((a / b : ℤ) : ℝ) + 1) * (b : ℝ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hbp).2 hlo))]
  linarith [(div_lt_iff₀ hbp).2 hhi]

private theorem sincFixed_error (n : ℕ) :
    |s ((n : ℝ) / 256) - (sincFixed n : ℝ) / 10000000000| ≤ 1 / 50000000 := by
  by_cases h : n = 0
  · subst n
    norm_num [sincFixed, s_zero]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let t : ℝ := (n : ℝ) / 256
  let p : ℝ := (piRat : ℝ)
  let r : ℝ := (sinFixed n : ℝ) / 10000000000
  have ht : (1 / 256 : ℝ) ≤ t := by dsimp [t]; linarith
  have ht0 : 0 < t := by linarith
  have hp : 3 < p := piRat_gt_three
  have hd : 0 < p * t := mul_pos (by linarith) ht0
  have hsin : |s t * (Real.pi * t) - r| ≤ 2 / 10000000000 := by
    rw [s_eq_sin_div ht0.ne', div_mul_cancel₀ _ (show Real.pi * t ≠ 0 by positivity)]
    have he : 2 * Real.pi * t = Real.pi * (n : ℝ) / 128 := by dsimp [t]; ring
    rw [he]
    exact sinFixed_error n
  have hdiff : |s t * ((p - Real.pi) * t)| ≤ 2 / 1000000000000000 * t := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht0.le]
    have he : |s t| * |p - Real.pi| ≤ (2 / 1000000000000000 : ℝ) := by
      simpa only [← mul_div_assoc, mul_one] using
        mul_le_mul (s_abs_le t) piRat_close (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he ht0.le
  have hscaled : |s t - r / (p * t)| ≤ 19 / 1000000000 := by
    have he : s t - r / (p * t) = (s t * (p * t) - r) / (p * t) := by
      rw [sub_div, mul_div_cancel_right₀ _ hd.ne']
    rw [he, abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    rw [show s t * (p * t) - r = s t * (Real.pi * t) - r + s t * ((p - Real.pi) * t) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hsin hdiff).trans ?_)
    have hh : 3 * t ≤ p * t := mul_le_mul_of_nonneg_right hp.le ht0.le
    linarith
  have hquant : |r / (p * t) - (sincFixed n : ℝ) / 10000000000| ≤ 1 / 10000000000 := by
    have hn' : (0 : ℤ) < n := by exact_mod_cast (Nat.pos_of_ne_zero h)
    have hl := ediv_real_error (sinFixed n * (256 * 1000000000000000))
      (3141592653589793 * (n : ℤ)) (by positivity)
    have he : r / (p * t) -
          (sincFixed n : ℝ) / 10000000000 =
        (((sinFixed n * (256 * 1000000000000000) : ℤ) : ℝ) /
          ((3141592653589793 * (n : ℤ) : ℤ) : ℝ) - (sincFixed n : ℝ)) / 10000000000 := by
      dsimp [r, p, t, piRat]
      push_cast
      ring
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000000000)]
    rw [sincFixed, ite_eq_right h]
    exact div_le_div_of_nonneg_right hl (by norm_num)
  exact (abs_sub_le (s t) (r / (p * t)) _).trans (by linarith)


-- Each block holds 32 cumulative Simpson numerators in 44-bit fields.
-- Bisection selects a block. The recurrence checks every decoded entry.
private def simpsonBlock (block : ℕ) : ℕ :=
  if block < 37 then
    if block < 18 then
      if block < 9 then
        if block < 4 then
          if block < 2 then
            if block < 1 then
              0x2fa267729852e78a1bd0402d46403fcb62c0b6be7cf42ac850a052f297d1d45e47282a0397fe826cf38296d3256cf24f79324036c0fe2b2292e20dae2211b9374d361f9dc1e4cf11e19b15a23e1c8fa816d541affee89e32196acf35d2717d096964df16319304ea0148e149d15412e66d1f48f113aefd378f0f8bf16ae080dd9c7e128a0c24ca5d0460a6d511043408b3b51770606f850590e5053b7d64759037d975069c01bef99971f00000000000
            else
              0x41dde9769c841d32f2509041c10c9a96641a74e8574a4185c392937415c3c866ed412a8c551d040f0883993a40ae07cc1634062e517c38400efcaf3763fb22dc036e3f4c5a265983edd667cac53e653a2e3e83de3bf859353d58e3baf163cc497018303c26cc9347a3b7f7abbc863ace9ae18f23a14298e57d39502675f803882947bf8437ab79b7dbb36cadf7812835e0d24394034ed61da20f33f0a1332a032eaa67b5ba31db8b10cdb30c36b7dd9e
          else
            if block < 3 then
              0x3996a4a248239f6be105a23a57669d62d3ab8651fb443b197eff02a3b7a7849e593bdb13cc2e03c3b13260753c9a36e3d9f3cf83e96e723d54e8ee9203daff3d249b3e091c7c0db3e601f937d03eb4b9496553f06a573c753f559faa41b3fa16362d853fe9ac0f08a402e3539201406ebaa1c5540aaf85da8640e2aaf34b841158f78d63414363b1e67416be62d50e418ed662c1c41abf4d032641c3031723441d3c4198e141ddfc1683341e170c6612
            else
              0x3274bf142fa327a0b533f73282edb1139328f6f67835329f97b492c32b36bceb3632caeed9e8932e621ddd63330503bcc253327912b8e1334dc4aaaf4337796802ca33a4fcb2a4933d5eb05621340a52f5852344223b83fc347d4a3a2e434bbb11fca834fd40c6fe53541df49d55358970824fd35d3d60f5723620ef5ad28367099a0de736c2aff821137170b5b3df376d82b364037c5eae3f4d382016d73fa387bd78c4df38d8fc25bc5393751f999a
        else
          if block < 6 then
            if block < 5 then
              0x371fc0b1eae36e67508e5536ad13788e13673bf56a03363a9c64c2b3601cebd3d835c97abf43c3591c4fadfb355ad21c8813524c6d867d34efc7d565a34bbf997f2e3489806cae834588052e5334291ce6fad33fb794cc9033cfb819fb733a5fb40788337e63f8df1335912ad261333626e369a3315bf28efd32f7f8fd72432dcf0beb5932c4c1947cc32af855ce1b329d54991d8328e465ace332827031c143279e61a5083274ba6c5863272fdcad56
            else
              0x3b92c07bd973b8f3c03b4b3b8959e91e93b811764da13b7673188ed3b696d135a03b5a06d59843b484353e503b3426f94c13b1db7a8aa83b04fcbd3a53ae9ff0a49c3accc8da1983aad65ebe1d3a8be370fe83a6850093ee3a42bbbe5c83a1b37fe97039f1d79676d39c6aea9b8a3999d2ab62e396b5a55073393b5d9d33d3909f5ad17e38d73cd55d438a34e823d2386e472ed4638384457bb73801646ce8937c9c6c2e1737918b834333758d39ca73
          else
            if block < 7 then
              0x3851e84a469387ab8ed39338a386181b538cc367bd2e38f4b09fe53391cdaf153a39449bd1a80396bd9a629f39927ae732b39b8662f99239dd824c2bb3a01b64b3073a24e98be153a4703cddcb3a67ed4080b3a878e922833aa5d0ff4153ac29e6133f3adde13d0eb3af784d1f1e3b0f752730f3b259f1a2013b39f06b8593b4c57cca6f3b5cc4ebea03b6b2880fff3b77745895c3b819b5f7da3b8991ad4eb3b8f4c8e7003b92c28d8b23b93eb7c5ba
            else
              if block < 8 then
                0x3515ddd0fe535187fcaa24351ce59af303523101d132352aff193913534b142a713540243646c354d5479e4b355c3d7c11a356cd994a93357f2205ff335930efeb3d35a8979c2e435bfb1edc0435d852f86e635f26ebb5e3360df834e9b362ae16853336491b641b636689648f3c368941514d536ab0ad97e536cde0687c036f1aeb925e371661c41b7373be4ca1963762225edb13789047476d37b0746732837d85b09ca23800a0b221838292d4659c
              else
                0x3795232fdc8377570a11863755c8efcdf37363fc6e1a3716e8e1f8836f7d801a1536d920df64b36bad721c53369d0e50352367fd9c70aa36634cab770364779df8a7362c73f64a436124d27e0f35f91745ef935e0e3b007d35c9c34854235b3c668780359efcd6abc358b75bb1e435793f959fe35686833a093558fca684f354b093a5a1353e996ced73533b7e5500352a6e6bc923522c5e23f1351cc63d1a23518767ca963515dca70a83514fdc29c6
      else
        if block < 13 then
          if block < 11 then
            if block < 10 then
              0x3a1faf7dcfb3a1d94f850a3a1a121db633a1526d33123a0ed3daee13a071ad502f39fdfe3fd8d39f381780e539e7a8b7d6439da7915ce839cbf88350039bc2dca38c39ab208a2f03998d93560e3985610cbe13970c21baf5395b07334ea39443be51de392c6c7d4383913a5fc4b938f9f61073038df6b0e7ef38c413ea23a38a8002dff7388b3ff32e6386de3d8783384ffcf920638319ce35bf3812d58e71c37f3b9508a837d45ad436a37b4cd0dafd
            else
              0x3818f08d82d3832d96bdeb384cb52d031386673bf5f53880050bac3389958feb3638b25f9323b38cb08db6ba38e3450b92738fb04830b9391237d67f33928cfd97f8393ebda82793953f2b09b1396860bc634397bf9f9a29398eb10418339a078edeff39b1454856d39c10a2bd0239cfbc4044739dd50c4c7b39e9bd970d339f4f93a89e39fefadf3aa3a07ba680e53a0f3070ed73a1556545a73a1a2630a7e3a1d9aecc0f3a1fb03c7fa3a2062a48e0
          else
            if block < 12 then
              0x360131f3fbf3602f25b1643605de67de63609f5defac360f37ccac23615a2846ab361d33a0f443625e804c9a362fbbdb1cb363aaa992f23646af0022a3653c31f36c3661e0567793670ff59da036811834c403692224e01436a4146c1ff36b6e4ba35536ca88cd06e36def5a896836f41fc60d23709fb1a03137207b1b1f6373792c90f7374f34b3ce7376753033b4377fdf7ef8a3798cb9692637b20869e2e37cb86d1b5e37e53768a1837ff0a94120
            else
              0x37b5aa9ac9f379fc1ded9f3789e6b26e9377426a96c2375e8f57e4537492e49c6a373410fa8b3371f44ccdde370ad7024dd36f6d4b307536e34ac59b636d045e6dda36bdd281d8b36abfcb7e28369ad058d23368a58db5ec367aa155aa5366bb475fdf365d9c7bbcb36506330901364411e1d443638b15a476362e49dbffd3624e31aaeb361c843630f361533b5734360ef781ad93609d4e1f683605d07735b3602ee387403601316f8fa36009cb6546
        else
          if block < 15 then
            if block < 14 then
              0x397d0f66a1a397b8f4768639790eb379939758e0f61d39710e5dbed396b913f56b396518f2ce8395da854004395542daf0c394bec9a6433941aa3e1353936810880d392a76d0705391d91fe003390fd98766d390154ed56638f20c3706738e207ede8738d1511907038bff13812c38adf23e20b389b5e8c1b8388840eaeb43874a48556d386094e1a26384c1ddaef138374b9a5e038222a8ffc5380cc76b7b137f72f14b8637e16ea41bc37cb935acd4
            else
              0x380455113e538174fa038c382a3cdeddf383d110c68b384fc06adf638623f464a4387481fbecd38867d017af389824ec48238a96e786ab38ba4e8fce238caba5132038daa71710338ea0a7e65538f8da6d58739070d19bd73914990f6d439217536709392d98d8f9c3938fba9285394395c6936394d5fc3988395652aa68a395e6801d28396599d1c60396be2a78da39713d99bb13975a64bc4a397918f1508397b92512bf397d0fc7eb8397d8f4a328
          else
            if block < 16 then
              0x367853513643679a34711b367bd362937367ee32b4f33682d19e98936879d2f974368d43c7ae93693c2c73b4369b1706a5036a33cd7c4836ac30079ce36b5ebe069036c06b2bf9e36cba83666636d79cd10b236e44255d7736f191aae8436ff83466b9370e0f32ce0371d2d132e6372cd42813f373cfb54669374d9922a55375ea3ca59037701135bd83781d707a1c3793eaa178c37a6412999a37b8cf91a9637cb8a9d2bf37de66e838b37f158ee4dc
            else
              if block < 17 then
                0x37c3b2e130837b2f57f2a537a244e99003791ab7c65a3781338f3d73770e76ed883760d156c913750fb6b18837416fb1f713732380d76437235e355423714ebb0dac3706e9d0d7e36f961a9ae836ec5c0d8a736dfe186b4236d3fa520d736c8ae59b6f36be052fe3036b40609da636aab7bb34136a220b1457369a46eecad36933007cf3368ce11dd2036875edc3063682ad74d1e367ed09d1e9367bcb8b3c43679a0f397336785306b933677e36f6d8
              else
                0x3922060801f3920db803d0391ee9e7101391c31bdde13918b400dac39147226dda390f6e20e863909aa59644390329b312238fbef87b0f38f3ffa659f38eb5e5193238e2103d19838d81a8b63c38cd82cadf538c24ef2e7e38b685607cf38aa2cd2b4a389d4c66f0d388feb94d5a3882122a05d3873c845a6438651653aad38560507f1938469d592ad3836e87b95d3826efdb9223816bd1808f380659fcb3237f5d07c3e437e52aaa53e37d472b5882
    else
      if block < 27 then
        if block < 22 then
          if block < 20 then
            if block < 19 then
              0x37fa419817938093ac4b90381827c01733826ff477863835b81d8193844490feab3852a8fd2f13860ceda393386eb1b8054387c48c937838898b67a2938967119ba538a2f197f0138af04d1f5138baa2f3dea38c5c46b2ab38d061eba0538da747408238e3f552bc638ecde2a0bc38f528f46b938fcd0087873903ce1cc1c390a1e4b5d0390fbc154023914a3655ef3918d0938ab391c406710d391ef01918d3920dd56bc439220642dc539226977ae8
            else
              0x36c0299bba336c136367f836c2f5da88236c5680356b36c88bbdf8136cc5fa93f336d0e1f646736d6106933236dbe85a3d936e266b6fc236e98803f0336f1485e55636f9a37e319370294b8a4b370c170276a371624f2e373720b8c6a21372bcc632553737595a162374358ed02f374fc411430375c93740d33769bf7ebd43777405b46037850df8ceb3793201078c37a16e2a49737afefa236837be9bad51437cd695f0f837dc4faeab937eb457c9ad
          else
            if block < 21 then
              0x37cb3bece5b37bdb0a1c7437b030e96c837a2c5231f1379575a846e37884ac7439377b4cbe468376e83b63493761f7bd9033755b0c36fc3749b69283a373e10cc2f03732c6e3b593727e019826371d63768a8371357c7cd03709c399f603700ad3524036f81a98d5536f01177fee36e897354e436e1b0df9a436db632e85236d5b27f4ff36d0a2d1e4f36cc37c617536c874991d036c55c2341c36c2f0d5d7d36c134b964a36c0296c0e136bfd020466
            else
              0x38e7e3a8aac38e6ef86e7138e558ba51238e31fc741a38e045966c538dccb7499c38d8b31223738d3fe8232f38ceb039c3a38c8cb0e67538c25234cee38bb493f16938b3b41ad9238ab970f08138a2f6b98c43899d80caea3890404c4bc3886350ad26387bbc261073870dbc3cf738659a4e4083859fe703de384e0f116053841d351ed3383552869de3828943444f381ba00b511380e7de332d380135b5a7637f3cf99e9437e653bfcbb37d8ca6ac4b
        else
          if block < 24 then
            if block < 23 then
              0x37f46fee33b3800cd1abc2380d1f4d97238195ee329e3825843dfc0383187cb6c0383d620860538490b85f2538547cee103385faf08124386a9abd4223875391d4f2387f8362afc388972f6ea938930176c61389c28b65b138a4e2c509b38ad29f14a038b4f8cc5bd38bc4a2dccf38c31936d9638c961559e938cf1e4823238d44c1f2ef38d8e740f2538dcec6b7ae38e058b6f4738e32997b3538e55ce008a38e6f0c1dc538e7e3d010338e834ffa5e
            else
              0x36f02cb0e0536f10c6fec836f2813968336f48a8aeec36f727862ca36fa56f129e36fe1736cf037026667a063707423ab33370ca80ed90371294ec03437190584dc5371ff63896437276314ee3372f47d863f37379ff4a22374066911883749968dc5e37532a862e4375d1cd47ee37676794db6377204a8d40377cedbb02737881c42c953793898837d379f2ea80b937ab0497d0f37b7042a1da37c32612e3537cf62ebd9537dbb338f8237e80f6d069
          else
            if block < 25 then
              0x37cfd88607737c4790a06337b923f7a2e37ade054f9337a2b521e853797a953bfd378cc3d0efb37820b6cbee377786e30a9376d3cd411c376333c04e3375972045f2374ffdd50703746dd3b3f2373e16106373735adfa79f372daa689613726108f5c9371ee565a8637182da153e3711edb4272370c29c8ef43706e5c0be73702253057d36fdeb5dc8e36fa3b3e31936f71773bbe36f4824bc6f36f27dbd43536f10b6744336f02c8fc5236efe222a68
            else
              if block < 26 then
                0x38bf9117cf038bec29718c38bd6a9112a38bb89852d338b92047a8b38b6300147c38b2ba2ecc638aec0a041138aa45780f838a54b29e29389fd4795643899e47875638937e86072388ca64baab38855fbbc4c387daf0f3e9387598c3188386d2195d1038644e84a1a385b24c89393851a9d36e43847e34c801383dd70d45638338b1decf382905b1bf0381e4d23674381367f122d38085cb8d8337fd323417537f1ef3407637e69a9d42737db3b63a35
              else
                0x37f0b4097c037fb3b7b1b93805b908f4a38102632f78381a7c7f5133824b57e6d8382ecacef2b3838b621b983842713dba5384bf603f0138553e732cc385e44abdee386702f3c3b386f73b9846387791983d2387f575aeab3886bfffbc8388dc6bb486389466fba0a389a9c6b46c38a062f3fbd38a5b6c16b538aa9443aed38aef831a9c38b2df8b39f38b6479b3e238b92df96db38bb908c04238bd6d893bf38bec37899238bf913403d38bfd5e8af4
      else
        if block < 32 then
          if block < 29 then
            if block < 28 then
              0x371284b35b63713446d739371483ceec73716425bd0337187f49725371b397ebfc371e6f94bed37221fd73f237264845ba9372ae69464f372ff82d6a437357a325c3373b697dcc93741c2a5148374881fa468374fa38e4c8375723332e8375efc7e81137672acbfa0376fa9402bd377872cb62c3781822ca4c378ad1f4d1637945c89e00379e1c2a39c37a80af02ea37b222d581c37bc5db70cf37c6b55877337d12367fde37dba1824c037e62936606
            else
              0x37d2ec7c0a037c91f3bfb637bf5b641d937b5a70109737ac081929737a284a8ffc3799229f702378fe7da1113786da2184c377dff25dce37755c7b0b7376cf7956393764d5c62bd375cfc3843437556fecdd1374e35b853d3747523f1623740c9f2b02373aa10ef1b3734db97344372f7d53c24372a89cf60b37260454fe63721efed886371e4f5de57371b25251b23718737a9c837163c4cc3f3714813f78d371343ab0243712849b088371244cdc3e
          else
            if block < 30 then
              0x38a1f6a700f38a143ba5c738a019b213e389e7906647389c6278f993899d7149c83896d82cb6c3893675ca86388f8686f0e388b37d42c938867db1e4c38815ad1372387bd2255093875e6e1bfa386f9c789eb3868f6989613861f92ab7a385aa8503583853085ff5e384b1de402c3842ed96d9a383a7c609d13831cf542613828ebabfbe381fd6c730f3816962626d380d2f673d43803a8436be37fa068aca337f0502107137e68af9d3237dcbd153dc
            else
              if block < 31 then
                0x37ee208850c37f74ba684638006dce59938098157b5f381280a094e381b661083f38242c1c1a3382ccd4869d3835442e69b383d8b7e53738459e02f65384d76a4fa13855106e121385c668c1d338637454321386a35459283870a50c8983876bf852d1387c80be03c3881e4fa8e73886e8b5b12388b88a3fb1388fc1b5cdb389391195eb3896f43c9543899e8cec23389c6cc22e9389e7e4d84138a01bed0a938a14463bcd38a1f6bc30c38a2324954a
              else
                0x372c4ca91fa372cf4629f4372e0bbe903372f92487fd373187472c53733e9bcd4a3736b867b273739f1c29e6373d9405ddb37419d2819e37460adf80c374adaa30cf375009abf5f375594f746f375b79479c23761b32703237683ee9019376f18acbbf37763c5f3fc377da5bdec537855058fa9378d3796230379556b35cd379da8c9b9637a628d056837aed19f66d37b79df350537c0886fdc137c98ba377637d2a20a83837dbc612b3437e4f21e714
        else
          if block < 34 then
            if block < 33 then
              0x37d51bbfdf737cc7f155bd37c3eaf870937bb64b8f7037b2f1a0d0837aa96f0a1d37a259dc913379a3f890af37924d078f1378a875387d3782f34f2ca377b95c07373774734e11d376d907c8f43766f1ab6c037609b125c6375a90be9bd3754d690592374f70383c3374a613508a3745acd15d23741562192e373d6001bce3739cd13c8737369fbdc0f3733da2837e37317e3cd23372f8da4fab372e09c8bb8372cf3cdc04372c4c96802372c14c1902
            else
              0x388b4f21425388ab1491d03889aa65cfb38883ae80aa388663813943884252334a388180ffcbe387e7888266387b0d6bfdf38774198b2c38731738380386e90afdb43869b09ee70386479dd203385eef79205385914b68db3852ed0c30d384c7c21eb63845c5ce8d7383ece158f138379924abf38302b5164d382889166573820b710d4f3818b9fd8db381096b640d3808522e87437fff170e0337f7799ba1637eeefddd8737e6597421337ddbba571f
          else
            if block < 35 then
              0x37ec40d8ca037f45f5cf1337fc75b401b38047edc41c380c75d9ccf381455b9aa0381c1994dc03823bc936ce382b39ef71638328cf80293839b1142b43840a1c5c9238475aac5dd384dd787cf63854143b168385a0cced72385fbd73e3f38652285aab386a388c869386efc3ff8138736a88c1038778082e38387b3b7f81f387e99069e9388196d8bbd388432f058638866b8349e38883f03f323889ac22550388ab1ccfaf388b4f31c0d388b83be724
            else
              if block < 36 then
                0x37405d0e0a23740f21e40e3741ea5e77737434561a8c3745027db35374720cba5837499f28323374c7c34484374fb655d0a37534bb890e37573a4f31c375b7fd4693376019cc48337650585a96376a401bc31376fc677d7a37759553072377ba9383e93781fe8644937889171e2a378f5e0828d37966030ca6379d93b094037a4f42bf7737ac7d29abe37b42a1563b37bbf64291b37c3dcef40b37cbd946f7a37d3e665ac937dbff5ac0237e41f2c048
              else
                0x37d6bb4bd5d37cf0d4655d37c76714e9d37bfcd73a8837b84518f6637b0d2b29b537a97ae2dd237a2423d9e8379b2d4586d37944069324378d80006e03786f0498063780956680d377a735abe937748e0839e376ee92d30c37698861c1037646f159fa375fa08de8b375b1fe30963756effec2e3753139a4ad374f8d3c876374c5f386b037498bab6e03747147c2a03744fb59152374341b75fd3741e8d1f563740f1a8a0b37405cff53437402b5d92c
  else
    if block < 55 then
      if block < 46 then
        if block < 41 then
          if block < 39 then
            if block < 38 then
              0x38796a437ad3878dd0e4583877f1e5e573876a933d463875039b6c5387301f99b53870a56473e386def2a998386ae0d28a138677c19c4e3863c2f3cf6385fb789186385b5c35b993856b3881973851c03f6c7384c854a192384705c3fd0384144f4957383b464d0d338350d662e3382e9dfe3b13827fbf6b0938212b51f03381a3030d5038130ed035a380bcb8653638046ac038b37fcf0ff07f37f562d53d937edc4e3e6037e61bd7c9337de6c668dd
            else
              0x37ead5aed6837f21ec2f3437f96055384380095e80623807bb034b0380ecb374683815c21f495381c9b646e7382352c04f53829e3ffabb38304b050a0383683cb48d383c8a6824338425b0eaa43847f2119f3384d4be5cf0385265244b338573a8c920385bc906a0738600da4eb3386405a63e53867ae7782d386b05b5682386e092df073870b6e1e0d38730d0610b38750a049b23876ac7deff3877f349c213878dd77d6838796a50af538799956148
          else
            if block < 40 then
              0x37506be75fc3750f20aec93751d16b501375309a276937549a13558375681ea3623758c01d224375b536c725375e3a637ce376173596723764fc7215e3768d39f3e6376cf6a19693771630a2403776163ba8c377b0d6c2d6378045a6a693785bbccb73378b6c988ba3791549ecde37977050b27379dbbfe1b337a433d7d0637aad3f1ccc37b198459d837b87cb4d2237bf7d0b7d637c69502c3637cdc04375837d4fa68b8137dc3f02b3037e38999491
            else
              0x37d7fb2b48337d10d2c90637ca266390637c34b158f237bc7f826a737b5c7e1f6037af28615ef37a8a52093737a2422fb33379c038c8803795ed2007a379002bbe34378a48182363784c0d0d22377f7063b75377a5a2e24e3775816ad713770e92fe8c376c946cde2376885e8c643764c040743376145e4d1d375e19194dc375b3bf26343758b0543f7375677f18423754944a277375306aa7363751d02a23b3750f1aba5337506bdb74737503f2f9de
        else
          if block < 43 then
            if block < 42 then
              0x386aec9d416386a6cded1838699826a3a38686ed78cd3866f188b67386521055563862fe4c40f38608a8f692385dc7332d6385ab5cd949385758256543853b031201384fc015dcb384b8a2608b384710e00a6384256ecc86383d5f1e16538382c6d0673832c1f824d382d230198e382752ed30a3821553e56c381b2d95f463814dfb03f4380e6f627773807e09893438013752dde37fa77a386937f3a5ac25c37ecc59b37237e5dba989e37deec17ab0
            else
              0x37e9b9f6a8e37f0555b69d37f6e9d10f437fd73456773803edab860380a54fe4463810a542c063816da8ad3d381cf0f785d3822e4bb7333828b21d2e2382e55799053833cb4602d38391012b51383e208cc683842f9805dc384797daad3384bf8abe59385019291233853f6addfc38578ebe4c1385adf083d6385de56500938609fdaad338630c9d6e238652a10aed3866f6c82b538687188e4138699949f19386a6d353ba386aeca8104386b17339be
          else
            if block < 44 then
              0x375d905bac8375e0a49fe6375ed5526e6375ff1153f637615d00c3b37631851a54376522134bf37677920621376a1c23781376d0997c4737703fca0383773bcd971637777eb8e2f377b832ff8e377fc7dc6e237844a338133789078375f378dfcf531a3793278dec637988430fb2379e0fa1ae437a3c68544c37a9a564f2637afa8aff8737b5ccbdcef37bc0dd05d537c2681641737c8d7ad22937cf58a411237d5e6fdee437dc7eb3de537e31bb7bfa
            else
              if block < 45 then
                0x37d8f8681be37d2a843b8a37cc5ecccef37c61fe70a937bfef70f5237b9d14192037b3c925fd237addadf0f837a80a1f0a837a25a874a6379ccfa604537976cf40d1379235d2ae1378d2d8986d378857447e93783b611c53377f4cdfe60377b1e7bee437772d8fa6737737c9fe1137700e0ae01376ce406d0a376a00a0604376765b969337651507bb037631013fbd37615838a68375feea1238375ed448ffe375e09fb403375d9051d2a375d67b51d6
              else
                0x385ef34f2c7385e7eaf6f8385dbc7ebd8385cad19e34385b510d6e83859a9156823857b61cf0c3855793dc023852f3bf87638502717376384d14e62ad3849bef933a384627478ee38424ff1bce383e3b403f93839eba2411383563ac1fb3830a615e54382bb5b9a5438269591c6e382148b73ab381bd25f9c2381635db40f38107693377380a980734d38049dcb75637fe8b868dc37f864ef32437f22dc9f1537ebe9e6e6037e59d1f62237df4b53923
      else
        if block < 50 then
          if block < 48 then
            if block < 47 then
              0x37e8d6a4d8037eee1f206737f4e6cedc937fae1823b73800ce580363806a9a35f2380c6fc109a38121d199023817ae238d5381d1f65dbe38226d79c123827950d0ba382c92e4272383163dc220383604eca5b383a7329ddd383eabc64f83842ac149e2384671893db3849f9bc0f4384d4269e9a385049760b638530ceb75438558afe2ce3857c20c6703859b09f975385b556d66e385caf588e4385dbd7195f385e7ef779b385ef3582f3385f1a31114
            else
              0x376884b73873768f479b5d3769ae8f9f9376ab29ef3b376c001ff00376d965d557376f7474c9237719957513377403c9ecd3776b26646e3779a39b859377cd5af32e378046be3f13783f4be1de3787dd7dfa9378bfea8054379055c2d773794e032ee037999b3c3a0379e8403c4b37a3979168b37a8d2d19c537ae32974e437b3b39dd1f37b9528adc437bf0bf08d037c4dc4f85837cac0190b337d0b3b134137d6b3711b537dcbba91f337e2c8a3233
          else
            if block < 49 then
              0x37d9c583cf937d3f96dd4f37ce338f25737c87779d0137c2c8bb05237bd2ad8e4b37b7a1504f937b22f92bd137acd90418b37a7a0f8a5e37a28ab2ed3379d9961b3e3798d01dff3379431e9242378fc1aae49378b822f9ce378776268123783a01feb23780028bbb8377c9fb7cef377979ce86a377692d56673773ecabca137718909b0c376f697ea02376d8f70a19376bfc1b570376ab08f29f3769adb095a3768f4378b2376884aef1637685f74406
            else
              0x3854e3ef2fa385478a63b63853c604dbe3852cc626c038518c4230638500653142384e3b6f4b7384c2c9bdab3849db080363847480c9693844752b2e13841640d4af383e16835ca383a8e83aea3836ce293f23832d7b27ea382ead7ff90382a5212e8e3825c80bb7838211228674381c3342ed438172e4f7763812065aa33380cbe87a3938075a0e59a3801dc395ea37fc486402937f6a1f840737f0ec6ca6d37eb2b423a637e562024ee37df943c5c7
        else
          if block < 52 then
            if block < 51 then
              0x37e81cb3fc737edae8934337f33a5c7a437f8bcbfbcc37fe3249a7d38039797c243808e95085e380e2425730381344d51dc3818482d34f381d2b0c7eb3821ea64ccb3826833ce42382af2b259a382f35fb60738334a6889b38372d66758383adc7f71f383e555d092384195c97c038449bb129538476523e113849f056215384c3ba23d3384e45896d438500cb4c7d38518ff620e3852ce48d1c3853c6d266f385478e33473854e3f6cff385507b46fc
            else
              0x3771ca0ddba377231357b23772dcf559f3773ccf8a22377500c046d377677a3457377830cf013377a2b47b7d377c65e9109377edf66c323781964d5973784890307b3787b5c89d4378b1aba8d6378eb5d20dd379284e64b9379685adb61379ab5bf5d4379f129464b37a3998989537a847e0b8e37ad1ac2baa37b20f40e7e37b72256f3b37bc50ecc0a37c197d842c37c6f3df6da37cc61ba2d437d1de1467137d7659003f37dcf4c700c37e2884d851
          else
            if block < 53 then
              0x37da6ece38237d512d347337cfbca84ca37ca6f9a16f37c52ef0d5b37bffdee11337badfcaa6a37b5d7b4c8b37b0e8ce06337ac162958337a762c937637a2d19dbd4379e6582cd3379a213e4c13796077e62d37921ad7d10378e5dc44d1378ad2a0f4e37877bacd0a37845b07667378172af620377ec4814ed377c523668b377a1d6380237782777f66377671bcce83774fd53d723773cb36ebd3772dc374e9377230fd1a13771ca06cdc3771a7a8f30
            else
              if block < 54 then
                0x384c51c0a67384bee6bf85384b490aee4384a61effa23849399631c3847d0a10ff384627dc1ba3844403a75c38421ad64f7383fb8f047a383d1beeb0d383a455cbf1383736e99f73833f26778c383079ca568382ccf26feb3828f4b1b303824ecbcddd3820b9b7ad8381c5e2c9be3817dcbfe5a3813382df0e380e7349a48380990fab0f3804943bcbd37ff8018df137fa57ad2dd37f51e216dc37efd6a9d8c37ea848436837e52af5df437dfcd49baa
              else
                0x37e781f5aab37ecac01d3c37f1d06cf0737f6ec0907637fbfbaca193800fc34bde3805ea86c32380ac3926ba380f8453ace381429d49693818b12f2a8381d178f2b138215a33de338257671c72382969b450d382d317f6d13830cb712373834354311038376ccbd82383a70007e3383d3cf5b68383fd1e11b938422d1a52638444d1c1b3384630854b73847d619b1f38493cc2e58384a6390fb6384b49bb264384beea03e4384c51c7300384c72df52c
    else
      if block < 64 then
        if block < 59 then
          if block < 57 then
            if block < 56 then
              0x3779bca0a12377a1c685ae377abbdf37a377b9ab50c0377cb8727d6377e1479407377fae046ff37818428fa3378395d62863785e1d63ab378866cf1d9378b2343344378e15923a337913bfa39c3794949898137981d6b34f379bd4519f7379fb70e5c137a3c3483f337a7f68bd7437ac4e4ce7d37b0c7e7f5537b560a3dea37ba15b384837bee4377e937c3c93fdb437c8c1cdeb337cdcad614e37d2e141b2c37d801f0f7137dd29bcd6e37e25578f94
            else
              0x37dafcc455737d601252e437d10afaf7937cc1d5700b37c73b4633637c267cf31337bda5f074337b8f89e73937b462c1ce337afe7357c937ab88c509737a74a2ad4d37a32e0e5fd379f3702a47379b678479b3797c1f9042379448ac34e3790fdcf589378de377b4b378afb9d377378848193863785caa54bd378384da2973781782ea6b377fa5f6c63377e0f62dc6377cb57ec94377b993148a377abb3b5a0377a1c37be03779bc9a8c237799cb0e08
          else
            if block < 58 then
              0x3844edfb37138449181b543843f78c74a3843206977638420c8c9353840bc8f342383f3130084383d6b5294e383b6bfeb423839345ffc23836c5c51073834219edd33831497fbd0382e3f1a8a6382b04419c738279ae5afa38240514bcb382044f8bb6381c5cd655938184f0b87638141e0e321380fcc6a9cc380b5cc1e8e3806d1c879838022e444c637fd750b4a637f8a9018b037f3cd1790937eee4487b737e9f19836837e4f8119d737dffac49da
            else
              0x37e6ff48a0a37ebcfa12df37f09aae55637f55d797ec37fa15105ba37febe86ba2380356f853d3807db8a982380c496e72a38109de20863814d6326ff3818efbd5f0381ce7f2ce93820bc5695638246a81f4f3827f0251ab382b4b0893c382e790eb1338317834dcf38344694df23836e266111383949fe7fd383b7bd3fad383d767d0f5383f38b1f163840c14d4e538420f4d0bc384321d2efd3843f82534d384491af0513844ee00e1b38450cd0f12
        else
          if block < 61 then
            if block < 60 then
              0x3780a01eebc3780f982ac337818e546a637825e4832a378368ed8233784adaf82d37862bd55cb3787e2829f73789d0b7bfd378bf552ac4378e4f0f7683790dc8912237939c3a28a37968c7dff73799ab91749379cf7940bd37a06e890f037a40e58c0f37a7d4d1a0137abbfa9b9f37afcc800de37b3f8ddfe937b84238d1637bca5f339a37c1215ef1537c5b1be5ab37ca54462d937cf061f2d237d3c467e4437d88c366a037dd5a9a2be37e22c9dbb7
            else
              0x37db756df2837d6cd84f9b37d22ac036837cd8ffd4c737c90015af537c47ddcdfd37c00c1eac837bbad9d75637b7651076a37b3352218437af206e46637ab2980d0837a752d3d4537a39ece31637a00fc208e379ca7eb49c3799696e49d379656566dd37937094dfa3790b9ff549378e344ee4e378be11ef3e3789c1ec2a43787d813830378624d16c43784a940fb43783665b34837825cf669a37818dc5abb3780f9585373780a0199f93780825068a
          else
            if block < 62 then
              0x383e7e24f20383e27a3f5c383d97a0bfd383cce654e9383bcc5f007383a921e59138392056b17383777ddd26383599ab796383386d8c913831409fa43382ec859f42382c1f80dcb382947abdac3826428fd18382311fe042381fb7e2fe9381c36456cc38188f44e133814c5188c83810da0de5c380cd08744c3808aafa6e938046bef16f380015fd54937fbabcc0cd37f7300f53e37f2a586c5f37ee0efbd8537e96f4023a37e4c92ba9137e01f9b132
            else
              if block < 63 then
                0x37e68f8ac3f37eb1195e4c37ef8ea1d5a37f403e851437f86ea728d37fccc21f8d380119a3da1380554810fa38097a18ae8380d87d63f538117b3358e381551b932c381909022dd381c9ebb540382010a5caf38235c983c33826808030838297a635bc382c4860dc2382ee8b269a383159ad73c383399c43153835a7869c0383781a35b4383926e89c8383a9644d7d383bcec780f383ccfa1a3b383d98266cc383e27cb9cf383e7e29e79383e9afd3a6
              else
                0x3786a7512f33786fb1d9d43787869f4c83788498e1c43789437fa7c378a73e780a378bda177b8378d7540145378f4470e4c3791469931337937a888843795deef76c379872604f2379b335002a379e20170e337a136f278837a47604e1137a7db579fc37ab64dbf5337af106c48837b2dbcd75637b6c4b026b37bac8b23e137bee56047637c31836f7237c75ea4b4237cbb60b28937d01bc0dc437d48d12d6f37d9074647137dd879a2f937e20b49186
      else
        if block < 69 then
          if block < 66 then
            if block < 65 then
              0x37dbdd3047137d77eae05737d32507ec637ced2ee54737ca8b0d97a37c6500c6a737c2248a38037be0b1d82537ba065246937b618a869637b2449228737ae8c7295737aaf29c18c37a7794eff837a422b812e37a0f0ef3c8379de5f6362379b03b747737984c041233795c0946ca379363054c0379134d7be7378f376ff7c378d6c146d4378bd3ed05f378a70025bf3789413d11c378848653a937878621d6e3786faf86523786a74c87137868b5fbbe
            else
              0x3838d5ed1f8383884ab3f33837fd6518a3837406105438364e06970383526de6073833cb91a8a38323cea0a838307bd1003382e894f5b7382c668ca90382a14ce82838279577ccd3824ea07e4438221419b71381f1562cea381befb247f3818a4efbc53815371a1b63811a846744380dfa9eb37380a306051738064bdaf6738024f6f11037fe3d8c63e37fa18b088b37f5e36569a37f1a03fb3f37ed51dd43737e8fae387037e49dfde1137e03ddc032
          else
            if block < 67 then
              0x37e62ef342637ea6c0c1f737eea46a04837f2d57135a37f6fc89de637fb1721abd37ff22ad63d38031caa78b380702a0979380ad22330e380e88d2f983812245f6513815a28816a3819011e485381c3e06281381f573829138224ac2490382516c948c3827b989d6f382a3159ab5382c7ca8953382e9a0176d3830880b33b383245898b03833d15de2038352a87fc438365026a08383741782b93837fddb0f5383884ce3d83838d5f17ff3838f105bba
            else
              if block < 68 then
                0x378bf90ffd6378c47ed9c3378ccb380a9378d82aaa1d378e6de07d6378f8c54b2d3790dd629b3379260463173794141c8473795f7e43ac37980a7e2ad379a4aae04f379cb71b0f4379f4e50f3c37a20ec09f537a4f6c131f37a80490fdf37ab365698637ae8a21f6737b1fded9ac37b58f9fcf337b93d0beb937bd03f3a8c37c0e2087ec37c4d4ed0cc37c8da368b737ccef6e46d37d1121320f37d53f9b1a937d97574e2737ddb10967f37e1efbd73f
              else
                0x37dc3751cb837d819b224237d400adf7d37cfeecd98b37cbe69587537c7ea84e5637c3fd13e9637c020b257a37bc57c5ff737b8a4a93da37b509a987537b18905fad37ae24edf9237aadf7fca337a7bac749937a4b8bc9fa37a1db4305c379f2427973379c95202fc379a2fca5883797f5aa4253795e829d1637940897b6c379258269cf3790d7ec62b378f88e16a2378e6bdff83378d81a3a64378ccac8e83378c47cca3f378bf90bdd9378bdec375c
        else
          if block < 71 then
            if block < 70 then
              0x3833d321af838338685505383306fc44c383254c994e3831704f99238305a0fc4a382f12aa5cc382d9ade1d0382bf387c8c382a1da1a9e38281a42fca3825ea9f4ae38239005b4538210be0262381e5fb2826381b8d19b65381895cac1638157b91adb38124050793380ee5fdf14380b6ea48243807dc60f893804316138638006fe2e8b37fc9a3215e37f8b2a7c9d37f4bba89be37f0b7a33af37eca90eee237e8926a12c37e4763893137e057025ba
            else
              0x37e5daa8f9f37e9da95a6837edd604c1837f1ca804a037f5b595fb137f994d8ce837fd65e27cb38012654f993804d3dbec538086c2e210380bed0ef42380f544fb6c38129fd10a93815cd8433e3818db6c62d381bc79ff0a381e9049932382133a98183823b0168e0382603ff31b38282dea88b382a2c7940c382bfe66777382da288893382f17d1ce838305d51489383172333cb383255c1bdc3833076522e383386a46c03833d3259383833ecadccc
          else
            if block < 72 then
              0x3790b393f603790fe0f2d637917a0c4ed37922749de737930567f0a379413e85ca3795522f0513796bf8230937985b0af66379a23d5bc0379c18d2c52379e38d6d5537a0829be1d37a2f4c1d4f37a58dcf61e37a84c32e6e37ab2e4360737ae324169837b156584b137b4989f17a37b7f719d5337bb6fbab1937bf006343137c2a6e5d3437c66106b3d37ca2c7d9ba37ce06f70c237d1ee15be937d5df7417237d9d8a59d137ddd73878737e1d8b6f2c
            else
              if block < 73 then
                0x37909abd916
              else
                0

private def simpsonNumerator (k : ℕ) : ℤ :=
  Int.ofNat (Nat.land (Nat.shiftRight (simpsonBlock (k / 32)) (44 * Nat.mod k 32)) (2 ^ 44 - 1))

private def simpsonStep (k : ℕ) : ℤ :=
  sincFixed (2 * k) + 4 * sincFixed (2 * k + 1) + sincFixed (2 * k + 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem simpson_table_check :
    ∀ b : Fin 72, ∀ j : Fin 32,
      simpsonNumerator (32 * b.val + j.val + 1) =
        simpsonNumerator (32 * b.val + j.val) + simpsonStep (32 * b.val + j.val) := by decide +kernel

private theorem simpson_table_step (k : ℕ) (hk : k < 2304) :
    simpsonNumerator (k + 1) = simpsonNumerator k + simpsonStep k := by
  have hb : k / 32 < 72 := by omega
  have hr : Nat.mod k 32 < 32 := Nat.mod_lt _ (by decide)
  have he : 32 * (k / 32) + Nat.mod k 32 = k := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div k 32
  simpa only [he] using simpson_table_check ⟨k / 32, hb⟩ ⟨Nat.mod k 32, hr⟩

private noncomputable def grid (k : ℕ) : ℝ := (k : ℝ) / 128

private theorem grid_mono : Monotone grid := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem grid_step (k : ℕ) : grid (k + 1) - grid k = 1 / 128 := by
  unfold grid
  push_cast
  ring

private noncomputable def approxS (k : ℕ) : ℝ := (simpsonNumerator k : ℝ) / 7680000000000

private theorem simpson_sample_error (k : ℕ) :
    |(∫ x in grid k..grid (k + 1), s x) - (simpsonStep k : ℝ) / 7680000000000| ≤
      1 / 2000000000 := by
  let a := grid k
  let b := grid (k + 1)
  have hab : a ≤ b := grid_mono (Nat.le_succ _)
  have hd : b - a = 1 / 128 := grid_step k
  have h0 : a = ((2 * k : ℕ) : ℝ) / 256 := by dsimp [a, grid]; push_cast; ring
  have h1 : (a + b) / 2 = ((2 * k + 1 : ℕ) : ℝ) / 256 := by dsimp [a, b, grid]; push_cast; ring
  have h2 : b = ((2 * k + 2 : ℕ) : ℝ) / 256 := by dsimp [b, grid]; push_cast; ring
  have hs0 := sincFixed_error (2 * k)
  have hs1 := sincFixed_error (2 * k + 1)
  have hs2 := sincFixed_error (2 * k + 2)
  have hS : |simpson s a b - (simpsonStep k : ℝ) / 7680000000000| ≤ 1 / 6400000000 := by
    rw [simpson, hd, h1, h0, h2, simpsonStep]
    push_cast
    let e0 := s (((2 * k : ℕ) : ℝ) / 256) - (sincFixed (2 * k) : ℝ) / 10000000000
    let e1 := s (((2 * k + 1 : ℕ) : ℝ) / 256) - (sincFixed (2 * k + 1) : ℝ) / 10000000000
    let e2 := s (((2 * k + 2 : ℕ) : ℝ) / 256) - (sincFixed (2 * k + 2) : ℝ) / 10000000000
    have he : (1 / 128 : ℝ) / 6 *
          (s (((2 * k : ℕ) : ℝ) / 256) + 4 * s (((2 * k + 1 : ℕ) : ℝ) / 256) +
            s (((2 * k + 2 : ℕ) : ℝ) / 256)) -
          ((sincFixed (2 * k) : ℝ) + 4 * (sincFixed (2 * k + 1) : ℝ) +
            (sincFixed (2 * k + 2) : ℝ)) / 7680000000000 =
        (e0 + 4 * e1 + e2) / 768 := by
      dsimp [e0, e1, e2]
      ring
    push_cast at he
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 768)]
    apply (div_le_iff₀ (by norm_num)).2
    have h := (abs_add_le (e0 + 4 * e1) e2).trans
      (add_le_add (abs_add_le e0 (4 * e1)) (le_rfl : |e2| ≤ |e2|))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
    change |e0| ≤ _ at hs0
    change |e1| ≤ _ at hs1
    change |e2| ≤ _ at hs2
    linarith
  have hq := simpson_s_error hab
  rw [hd] at hq
  exact (abs_sub_le _ (simpson s a b) _).trans (by linarith)

private theorem approxS_error (k : ℕ) (hk : k ≤ 2304) :
    |S (grid k) - approxS k| ≤ (k : ℝ) / 2000000000 := by
  induction k with
  | zero =>
    have ht : simpsonNumerator 0 = 0 := by decide
    norm_num [grid, approxS, ht, S_zero]
  | succ k ih =>
    have hk' : k < 2304 := by omega
    have hs : S (grid (k + 1)) - S (grid k) = ∫ x in grid k..grid (k + 1), s x :=
      intervalIntegral.integral_interval_sub_left (s_continuous.intervalIntegrable _ _)
        (s_continuous.intervalIntegrable _ _)
    have ha : approxS (k + 1) - approxS k = (simpsonStep k : ℝ) / 7680000000000 := by
      rw [approxS, approxS, simpson_table_step k hk', Int.cast_add]
      ring
    have he : S (grid (k + 1)) - approxS (k + 1) =
        (S (grid k) - approxS k) +
          ((∫ x in grid k..grid (k + 1), s x) - (simpsonStep k : ℝ) / 7680000000000) := by
      rw [← hs, ← ha]
      ring
    rw [he]
    push_cast
    exact (abs_add_le _ _).trans (by linarith [ih (by omega), simpson_sample_error k])

private noncomputable def innerProfile (v : ℝ) : ℝ := G v - 1
private noncomputable def outerProfile (x : ℝ) : ℝ := S (x + 2) - S x

private def innerNode (k : ℕ) : ℤ :=
  max 0 (simpsonNumerator k + simpsonNumerator (256 - k) - 7680000000000)

private def outerNode (k : ℕ) : ℤ :=
  max 0 (simpsonNumerator (k + 256) - simpsonNumerator k)

private theorem pospart_approx {x y ε : ℝ} (he : 0 ≤ ε) (h : |x - y| ≤ ε) :
    max 0 x ≤ max 0 y + ε := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) he
  · linarith [le_of_abs_le h, le_max_right 0 y]

private theorem inner_grid (k : ℕ) (hk : k ≤ 256) :
    max 0 (innerProfile (grid k)) ≤ (innerNode k : ℝ) / 7680000000000 + 1 / 400000 := by
  have he : 2 - grid k = grid (256 - k) := by
    unfold grid
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
    ring
  rw [innerProfile, G_in_eq, he]
  have h1 := approxS_error k (by omega)
  have h2 := approxS_error (256 - k) (by omega)
  have hk1 : (k : ℝ) ≤ 2304 := by exact_mod_cast (show k ≤ 2304 by omega)
  have hk2 : ((256 - k : ℕ) : ℝ) ≤ 2304 := by
    exact_mod_cast (show 256 - k ≤ 2304 by omega)
  have h := pospart_approx (x := S (grid k) + S (grid (256 - k)) - 1)
    (y := approxS k + approxS (256 - k) - 1) (by norm_num : (0 : ℝ) ≤ 1 / 400000)
  convert h (by
    rw [show S (grid k) + S (grid (256 - k)) - 1 - (approxS k + approxS (256 - k) - 1) =
      (S (grid k) - approxS k) + (S (grid (256 - k)) - approxS (256 - k)) by ring]
    exact (abs_add_le _ _).trans (by linarith)) using 1
  rw [innerNode, Int.cast_max, Int.cast_zero, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 7680000000000),
    zero_div, approxS, approxS]
  push_cast
  congr 2
  ring

private theorem outer_grid (k : ℕ) (hk : k ≤ 2048) :
    max 0 (outerProfile (grid k)) ≤ (outerNode k : ℝ) / 7680000000000 + 1 / 400000 := by
  have he : grid k + 2 = grid (k + 256) := by unfold grid; push_cast; ring
  rw [outerProfile, he]
  have h1 := approxS_error k (by omega)
  have h2 := approxS_error (k + 256) (by omega)
  have hk1 : (k : ℝ) ≤ 2304 := by exact_mod_cast (show k ≤ 2304 by omega)
  have hk2 : ((k + 256 : ℕ) : ℝ) ≤ 2304 := by
    exact_mod_cast (show k + 256 ≤ 2304 by omega)
  have h := pospart_approx (x := S (grid (k + 256)) - S (grid k))
    (y := approxS (k + 256) - approxS k) (by norm_num : (0 : ℝ) ≤ 1 / 400000)
  convert h (by
    rw [show S (grid (k + 256)) - S (grid k) - (approxS (k + 256) - approxS k) =
      (S (grid (k + 256)) - approxS (k + 256)) - (S (grid k) - approxS k) by ring]
    exact (abs_difference_le _ _).trans (by linarith)) using 1
  rw [outerNode, Int.cast_max, Int.cast_zero, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 7680000000000),
    zero_div, approxS, approxS]
  push_cast
  congr 2
  ring


private def intSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => intSum f n + f n

private theorem intSum_eq_sum (f : ℕ → ℤ) (n : ℕ) :
    intSum f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, Finset.sum_range_succ, ih]

private theorem intSum_append (f : ℕ → ℤ) (a b : ℕ) :
    intSum f (a + b) = intSum f a + intSum (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [intSum]
  | succ b ih => rw [Nat.add_succ, intSum, intSum, ih, add_assoc]

private theorem intSum_trapezoid (f : ℕ → ℤ) (n : ℕ) :
    intSum (fun j => f j + f (j + 1)) n = 2 * intSum f n + f n - f 0 := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    ring

private def trapNumerator (p : ℕ → ℤ) (a blocks : ℕ) : ℤ :=
  intSum (fun i =>
    let node (j : ℕ) := p (a + (32 * i + j))
    2 * intSum node 32 + node 32 - node 0) blocks

private theorem trapNumerator_eq_sum (p : ℕ → ℤ) (a blocks : ℕ) :
    trapNumerator p a blocks = ∑ k ∈ Finset.range (32 * blocks), (p (a + k) + p (a + k + 1)) := by
  rw [← intSum_eq_sum]
  induction blocks with
  | zero => rfl
  | succ b ih =>
    change trapNumerator p a b + _ = _
    dsimp only
    rw [Nat.mul_succ, intSum_append, ← ih]
    have h := intSum_trapezoid (fun j => p (a + (32 * b + j))) 32
    simp only [← Nat.add_assoc] at h ⊢
    rw [← h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem trapezoid_check :
    trapNumerator innerNode 0 8 ≤ 144100000000000 ∧
    trapNumerator outerNode 0 4 ≤ 135424000000000 ∧
    trapNumerator outerNode 128 4 ≤ 14182700000000 ∧
    trapNumerator outerNode 256 8 ≤ 9474850000000 ∧
    trapNumerator outerNode 512 16 ≤ 5852620000000 ∧
    trapNumerator outerNode 1024 32 ≤ 3352950000000 := by decide +kernel

private theorem positive_trapezoid_grid {f f' f'' : ℝ → ℝ} {p : ℕ → ℤ} {a q : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hcurv : ∀ t ∈ Icc (grid a) (grid (a + 32 * q)), -C ≤ f'' t)
    (happrox : ∀ k, a ≤ k → k ≤ a + 32 * q →
      max 0 (f (grid k)) ≤ (p k : ℝ) / 7680000000000 + 1 / 400000) :
    (∫ x in grid a..grid (a + 32 * q), max 0 (f x)) ≤
      (trapNumerator p a q : ℝ) / 1966080000000000 +
        ((32 * q : ℕ) : ℝ) * (1 / 51200000 + C / 25165824) := by
  let nodes (k : ℕ) := grid (a + k)
  have hcont : Continuous (fun x => max 0 (f x)) :=
    continuous_const.max (continuous_iff_continuousAt.2 fun x => (hf x).continuousAt)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := nodes) (n := 32 * q) (μ := volume) (fun k _ => hcont.intervalIntegrable (nodes k) (nodes (k + 1)))
  rw [show nodes 0 = grid a by simp [nodes], show nodes (32 * q) = grid (a + 32 * q) from rfl] at hsum
  rw [← hsum]
  have hp (k : ℕ) (hk : k ∈ Finset.range (32 * q)) :
      (∫ x in nodes k..nodes (k + 1), max 0 (f x)) ≤
        ((p (a + k) + p (a + k + 1) : ℤ) : ℝ) / 1966080000000000 +
          (1 / 51200000 + C / 25165824) := by
    have hkle : k < 32 * q := Finset.mem_range.mp hk
    have hd : nodes (k + 1) - nodes k = 1 / 128 := by
      simpa only [nodes, Nat.add_assoc] using grid_step (a + k)
    have ha : grid a ≤ nodes k := grid_mono (by omega)
    have hb : nodes (k + 1) ≤ grid (a + 32 * q) := grid_mono (by omega)
    have h := positive_trapezoid_cell (a := nodes k) (b := nodes (k + 1))
      (by linarith) hC hf hf' (fun t ht => hcurv t ⟨ha.trans ht.1, ht.2.trans hb⟩)
    rw [hd] at h
    have h0 := happrox (a + k) (by omega) (by omega)
    have h1 := happrox (a + k + 1) (by omega) (by omega)
    simp only [nodes, ← Nat.add_assoc] at h ⊢
    push_cast
    linarith
  refine (Finset.sum_le_sum hp).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, trapNumerator_eq_sum, Int.cast_sum]

private theorem inner_hasDeriv (v : ℝ) :
    HasDerivAt innerProfile (deriv G v) v := by
  rw [(hasDerivAt_G v).deriv]
  exact (hasDerivAt_G v).sub_const 1

private theorem outer_hasDeriv (x : ℝ) :
    HasDerivAt outerProfile (deriv G (x + 2)) x := by
  have h : HasDerivAt (fun y => G (y + 2)) (deriv G (x + 2)) x := by
    have hG : HasDerivAt G (deriv G (x - -2)) (x - -2) := by
      rw [(hasDerivAt_G _).deriv]
      exact hasDerivAt_G _
    simpa only [sub_neg_eq_add] using translate_deriv hG
  have he : (fun y => G (y + 2)) = outerProfile := by
    funext y
    rw [add_comm y 2, G_out_pos_eq, outerProfile]
  rwa [he] at h

private theorem outer_deriv_hasDeriv (x : ℝ) :
    HasDerivAt (fun y => deriv G (y + 2)) (deriv (deriv G) (x + 2)) x := by
  have h : HasDerivAt (deriv G) (deriv (deriv G) (x - -2)) (x - -2) := by
    rw [(hasDerivAt_deriv_G _).deriv]
    exact hasDerivAt_deriv_G _
  simpa only [sub_neg_eq_add] using translate_deriv h

private theorem second_global (v : ℝ) : -13 ≤ deriv (deriv G) v := by
  linarith [neg_le_of_abs_le (G_second_abs_le v), Real.pi_lt_d6]

private theorem inner_bound_strong :
    (∫ v in (0 : ℝ)..2, max 0 (G v - 1)) ≤ (735 / 10000 : ℝ) := by
  have hi := positive_trapezoid_grid (f'' := deriv (deriv G)) (a := 0) (q := 8) (p := innerNode)
    (C := 13) (by norm_num) inner_hasDeriv
    (fun v => by rw [(hasDerivAt_deriv_G v).deriv]; exact hasDerivAt_deriv_G v)
    (fun v _ => second_global v) (fun k _ hk => inner_grid k (by omega))
  have hi' : (∫ v in (0 : ℝ)..2, max 0 (G v - 1)) ≤
      (trapNumerator innerNode 0 8 : ℝ) / 1966080000000000 + 256 * (1 / 51200000 + 13 / 25165824) := by
    simpa only [grid, innerProfile, Nat.zero_add, Nat.cast_zero, zero_div,
      show 32 * (8 : ℕ) = 256 by decide, Nat.cast_ofNat, show (256 : ℝ) / 128 = 2 by norm_num] using hi
  have hc : (trapNumerator innerNode 0 8 : ℝ) ≤ 144100000000000 := by
    exact_mod_cast trapezoid_check.1
  linarith

theorem overshoot_in_le :
    (∫ v in (0 : ℝ)..2, max 0 (G v - 1)) ≤ (736 / 10000 : ℝ) :=
  inner_bound_strong.trans (by norm_num)

private theorem outer_range_grid (a q : ℕ) (C : ℝ) (hC : 0 ≤ C) (hend : a + 32 * q ≤ 2048)
    (hcurv : ∀ x ∈ Icc (grid a) (grid (a + 32 * q)), -C ≤ deriv (deriv G) (x + 2)) :
    (∫ x in grid a..grid (a + 32 * q), outer x) ≤
      (trapNumerator outerNode a q : ℝ) / 1966080000000000 +
        ((32 * q : ℕ) : ℝ) * (1 / 51200000 + C / 25165824) :=
  positive_trapezoid_grid hC outer_hasDeriv outer_deriv_hasDeriv hcurv
    (fun k _ hk => outer_grid k (hk.trans hend))

private theorem outer_second_mono {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    -(232 / (100 * a) + 232 / (100 * (a + 2))) ≤ deriv (deriv G) (x + 2) := by
  have h := neg_le_of_abs_le (G_second_abs_le_large (ha.trans hax))
  rw [add_comm 2 x] at h
  have h1 : (232 : ℝ) / (100 * x) ≤ 232 / (100 * a) := by
    gcongr
  have h2 : (232 : ℝ) / (100 * (x + 2)) ≤ 232 / (100 * (a + 2)) := by
    gcongr
  linarith

private theorem outer_mid_bound : (∫ x in (0 : ℝ)..16, outer x) ≤ (8579 / 100000 : ℝ) := by
  have h0 := outer_range_grid 0 4 13 (by norm_num) (by decide)
    (fun x _ => second_global (x + 2))
  have h1 := outer_range_grid 128 4 (31 / 10) (by norm_num) (by decide) (fun x hx => by
    have h := outer_second_mono (a := 1) (by norm_num) (by norm_num [grid] at hx ⊢; exact hx.1)
    norm_num at h
    linarith)
  have h2 := outer_range_grid 256 8 (7 / 4) (by norm_num) (by decide) (fun x hx => by
    have h := outer_second_mono (a := 2) (by norm_num) (by norm_num [grid] at hx ⊢; exact hx.1)
    norm_num at h
    linarith)
  have h4 := outer_range_grid 512 16 (49 / 50) (by norm_num) (by decide) (fun x hx => by
    have h := outer_second_mono (a := 4) (by norm_num) (by norm_num [grid] at hx ⊢; exact hx.1)
    norm_num at h
    linarith)
  have h8 := outer_range_grid 1024 32 (53 / 100) (by norm_num) (by decide) (fun x hx => by
    have h := outer_second_mono (a := 8) (by norm_num) (by norm_num [grid] at hx ⊢; exact hx.1)
    norm_num at h
    linarith)
  norm_num [grid] at h0 h1 h2 h4 h8
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (outer_cont.intervalIntegrable 0 8) (outer_cont.intervalIntegrable 8 16),
    ← intervalIntegral.integral_add_adjacent_intervals
      (outer_cont.intervalIntegrable 0 4) (outer_cont.intervalIntegrable 4 8),
    ← intervalIntegral.integral_add_adjacent_intervals
      (outer_cont.intervalIntegrable 0 2) (outer_cont.intervalIntegrable 2 4),
    ← intervalIntegral.integral_add_adjacent_intervals
      (outer_cont.intervalIntegrable 0 1) (outer_cont.intervalIntegrable 1 2)]
  have hc0 : (trapNumerator outerNode 0 4 : ℝ) ≤ 135424000000000 := by
    exact_mod_cast trapezoid_check.2.1
  have hc1 : (trapNumerator outerNode 128 4 : ℝ) ≤ 14182700000000 := by
    exact_mod_cast trapezoid_check.2.2.1
  have hc2 : (trapNumerator outerNode 256 8 : ℝ) ≤ 9474850000000 := by
    exact_mod_cast trapezoid_check.2.2.2.1
  have hc4 : (trapNumerator outerNode 512 16 : ℝ) ≤ 5852620000000 := by
    exact_mod_cast trapezoid_check.2.2.2.2.1
  have hc8 : (trapNumerator outerNode 1024 32 : ℝ) ≤ 3352950000000 := by
    exact_mod_cast trapezoid_check.2.2.2.2.2
  linarith

private theorem outer_bound_strong (B : ℝ) (hB : 16 ≤ B) :
    (∫ x in (0 : ℝ)..B, outer x) ≤ (8789 / 100000 : ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (outer_cont.intervalIntegrable 0 16) (outer_cont.intervalIntegrable 16 B)]
  have ht : (∫ x in (16 : ℝ)..B, outer x) ≤ (21 / 10000 : ℝ) := tail_overshoot_le B hB
  linarith [outer_mid_bound]

theorem overshoot_out_le (B : ℝ) (hB : 16 ≤ B) :
    (∫ x in (0 : ℝ)..B, max 0 (S (x + 2) - S x)) ≤ (880 / 10000 : ℝ) :=
  (outer_bound_strong B hB).trans (by norm_num)

theorem overshoot_total_le (B : ℝ) (hB : 18 ≤ B) :
    (∫ v in (-B)..B, max 0 (G v - if (0 < v ∧ v < 2) then 1 else 0)) ≤ (2494 / 10000 : ℝ) := by
  let f (v : ℝ) := max 0 (G v - if (0 < v ∧ v < 2) then 1 else 0)
  have hG : Continuous G := continuous_iff_continuousAt.2 fun x => (hasDerivAt_G x).continuousAt
  have houter : Continuous (fun v => max 0 (G v)) := continuous_const.max hG
  have hinner : Continuous (fun v => max 0 (G v - 1)) := continuous_const.max (hG.sub continuous_const)
  have hf₀ : f =ᵐ[volume.restrict (Ι (-B) 0)] (fun v => max 0 (G v)) := by
    rw [uIoc_of_le (by linarith : -B ≤ 0)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    simp [f, not_lt.mpr hv.2]
  have hf₁ : f =ᵐ[volume.restrict (Ι (0 : ℝ) 2)] (fun v => max 0 (G v - 1)) := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (2 : ℝ))] with v hv hne
    simp [f, hv.1, lt_of_le_of_ne hv.2 hne]
  have hf₂ : f =ᵐ[volume.restrict (Ι (2 : ℝ) B)] (fun v => max 0 (G v)) := by
    rw [uIoc_of_le (by linarith : 2 ≤ B)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hh : ¬v < 2 := not_lt.mpr hv.1.le
    simp [f, hh]
  have hi₀ := (intervalIntegrable_congr_ae hf₀).mpr (houter.intervalIntegrable _ _)
  have hi₁ := (intervalIntegrable_congr_ae hf₁).mpr (hinner.intervalIntegrable _ _)
  have hi₂ := (intervalIntegrable_congr_ae hf₂).mpr (houter.intervalIntegrable _ _)
  have hneg : (∫ v in (-B)..(0 : ℝ), max 0 (G v)) = ∫ x in (0 : ℝ)..B, outer x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := B) (fun v => max 0 (G v))
    simpa only [neg_zero, G_out_neg_eq, outer] using h.symm
  have hpos : (∫ v in (2 : ℝ)..B, max 0 (G v)) = ∫ x in (0 : ℝ)..(B - 2), outer x := by
    have hh := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := B - 2)
      (fun v => max 0 (G v)) 2
    simpa only [add_zero, add_sub_cancel, G_out_pos_eq, outer] using hh.symm
  change (∫ v in (-B)..B, f v) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi₀.trans hi₁) hi₂,
    ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
    intervalIntegral.integral_congr_ae_restrict hf₀,
    intervalIntegral.integral_congr_ae_restrict hf₁,
    intervalIntegral.integral_congr_ae_restrict hf₂, hneg, hpos]
  linarith [inner_bound_strong, outer_bound_strong B (by linarith),
    outer_bound_strong (B - 2) (by linarith)]

end LegendreCirclePeripheral

namespace LegendreCirclePeripheral

open scoped BigOperators

section SelbergBasis

def S_sieve (z : ℕ) : Finset ℕ := (Finset.Icc 1 z).filter Squarefree

noncomputable def G_sieve (z : ℕ) : ℝ :=
  ∑ d ∈ S_sieve z, (1 : ℝ) / (Nat.totient d : ℝ)

private theorem mem_sieve {z d : ℕ} :
    d ∈ S_sieve z ↔ 1 ≤ d ∧ d ≤ z ∧ Squarefree d := by
  simp only [S_sieve, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private theorem sieve_one {z : ℕ} (hz : 1 ≤ z) : 1 ∈ S_sieve z :=
  mem_sieve.mpr ⟨le_rfl, hz, squarefree_one⟩

private theorem sieve_dvd {z d a : ℕ} (hd : d ∈ S_sieve z) (ha : a ∣ d) :
    a ∈ S_sieve z := by
  have ⟨hd₁, hd₂, hsq⟩ := mem_sieve.mp hd
  exact mem_sieve.mpr ⟨Nat.pos_of_dvd_of_pos ha hd₁,
    (Nat.le_of_dvd hd₁ ha).trans hd₂, hsq.squarefree_of_dvd ha⟩

private theorem totient_real_pos {d : ℕ} (hd : 0 < d) : 0 < (Nat.totient d : ℝ) :=
  Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)

theorem G_sieve_pos {z : ℕ} (hz : 1 ≤ z) : 0 < G_sieve z := by
  unfold G_sieve
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨1, sieve_one hz, by simp⟩

private theorem reciprocal_prime_powers_le {p : ℕ} (hp : p.Prime) (z : ℕ) :
    (∑ k ∈ Finset.range (z + 1), ((p : ℝ)⁻¹) ^ (k + 1)) ≤
      1 / (p - 1 : ℕ) := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ : (0 : ℝ) < p := by positivity
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, le_div_iff₀ (by linarith)]
  have hgeom := geom_sum_mul_neg ((p : ℝ)⁻¹) (z + 1)
  have hfactor : (p : ℝ)⁻¹ * ((p : ℝ) - 1) = 1 - (p : ℝ)⁻¹ := by
    field_simp
  simp_rw [pow_succ]
  rw [← Finset.sum_mul, mul_assoc, hfactor, hgeom]
  have hnonneg : 0 ≤ ((p : ℝ)⁻¹) ^ (z + 1) := by positivity
  linarith

set_option maxHeartbeats 800000 in
private theorem radical_fiber_bound {z d : ℕ} (hd : d ∈ S_sieve z) :
    (∑ m ∈ (Finset.Icc 1 z).filter (fun m => UniqueFactorizationMonoid.radical m = d), (1 : ℝ) / (m : ℝ)) ≤
      1 / (Nat.totient d : ℝ) := by
  classical
  let P := d.primeFactors
  let fiber := (Finset.Icc 1 z).filter (fun m => UniqueFactorizationMonoid.radical m = d)
  -- Each prime contributes one copy to the radical and the remaining copies to the quotient.
  let exponents (m : ℕ) (p : P) := m.factorization p - 1
  have hprod {m : ℕ} (hm : m ∈ fiber) :
      (∏ p : P, (p : ℕ) ^ (exponents m p + 1)) = m := by
    have ⟨hmI, hmR⟩ := Finset.mem_filter.mp hm
    have hm₀ : m ≠ 0 := by have := (Finset.mem_Icc.mp hmI).1; omega
    have hP : d.primeFactors = m.primeFactors := by
      rw [← hmR, Nat.primeFactors_radical]
    change (∏ p : P, (p : ℕ) ^ (m.factorization p - 1 + 1)) = m
    rw [Finset.prod_coe_sort P (fun p => p ^ (m.factorization p - 1 + 1))]
    change (∏ p ∈ d.primeFactors, p ^ (m.factorization p - 1 + 1)) = m
    rw [hP]
    refine (Finset.prod_congr rfl ?_).trans (Nat.prod_factorization_pow_eq_self hm₀)
    intro p hp
    have hpos : 0 < m.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      exact Nat.pos_of_ne_zero hp
    rw [Nat.sub_add_cancel hpos]
  have hφ : Nat.totient d = ∏ p ∈ P, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree (mem_sieve.mp hd).2.2,
      Nat.div_self (mem_sieve.mp hd).1, one_mul]
  change (∑ m ∈ fiber, (1 : ℝ) / (m : ℝ)) ≤ _
  calc
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : P => Finset.range (z + 1)),
        ∏ p : P, ((p : ℕ) : ℝ)⁻¹ ^ (e p + 1) := by
      apply Finset.sum_le_sum_of_injOn exponents
      · intro m hm n hn h
        exact (hprod hm).symm.trans
          ((congrArg (fun e : P → ℕ => ∏ p : P, (p : ℕ) ^ (e p + 1)) h).trans (hprod hn))
      · intro e he
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        refine Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr ?_
        have := Nat.factorization_lt (p : ℕ) (by omega : m ≠ 0)
        change m.factorization p - 1 < z + 1
        omega
      · intro m hm
        have hcast := congrArg (fun n : ℕ => (n : ℝ)) (hprod hm)
        simp only [Nat.cast_prod, Nat.cast_pow] at hcast
        simp only [one_div, ← hcast, inv_pow, Finset.prod_inv_distrib, le_refl]
      · intro e _ _
        positivity
    _ = ∏ p : P, ∑ k ∈ Finset.range (z + 1), ((p : ℕ) : ℝ)⁻¹ ^ (k + 1) :=
      Finset.sum_prod_piFinset (Finset.range (z + 1)) (fun (p : P) k => ((p : ℕ) : ℝ)⁻¹ ^ (k + 1))
    _ ≤ ∏ p : P, (1 : ℝ) / ((p : ℕ) - 1 : ℕ) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ =>
        reciprocal_prime_powers_le (Nat.prime_of_mem_primeFactors p.2) z
    _ = _ := by
      rw [Finset.prod_coe_sort P (fun p => (1 : ℝ) / (p - 1 : ℕ)), hφ, Nat.cast_prod,
        Finset.prod_div_distrib]
      simp

theorem G_sieve_ge_harmonic {z : ℕ} (hz : 1 ≤ z) :
    (∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ)) ≤ G_sieve z := by
  classical
  have hmaps : ∀ m ∈ Finset.Icc 1 z, UniqueFactorizationMonoid.radical m ∈ S_sieve z := by
    intro m hm
    have ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
    by_cases he : m = 1
    · simpa [he] using sieve_one hz
    exact mem_sieve.mpr ⟨Nat.radical_pos m,
      (Nat.radical_le_self_iff.mpr (by omega)).trans hm₂, UniqueFactorizationMonoid.squarefree_radical⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m => (1 : ℝ) / (m : ℝ))]
  exact Finset.sum_le_sum fun _ hd => radical_fiber_bound hd

theorem G_sieve_ge_log {z : ℕ} (hz : 1 ≤ z) :
    Real.log ((z : ℝ) + 1) ≤ G_sieve z := by
  refine le_trans ?_ (G_sieve_ge_harmonic hz)
  simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div] using log_add_one_le_harmonic z

end SelbergBasis

section SelbergWeights

private def sieveCoprime (z d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (z / d)).filter (fun r => Squarefree r ∧ Nat.Coprime d r)

noncomputable def U_sieve (z d : ℕ) : ℝ :=
  ∑ r ∈ sieveCoprime z d, (1 : ℝ) / (Nat.totient r : ℝ)

noncomputable def lam (z d : ℕ) : ℝ :=
  if d ∈ S_sieve z then
    ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) /
      ((Nat.totient d : ℝ) * G_sieve z)) * U_sieve z d
  else 0

theorem lam_one {z : ℕ} (hz : 1 ≤ z) : lam z 1 = 1 := by
  have hU : U_sieve z 1 = G_sieve z := by simp [U_sieve, sieveCoprime, G_sieve, S_sieve]
  rw [lam, ite_eq_left (sieve_one hz), hU]
  simpa [one_div] using inv_mul_cancel₀ (G_sieve_pos hz).ne'

private theorem one_div_totient_mul {a b : ℕ} (hab : Nat.Coprime a b) :
    (1 : ℝ) / (Nat.totient (a * b) : ℝ) =
      (1 / (Nat.totient a : ℝ)) * (1 / (Nat.totient b : ℝ)) := by
  rw [Nat.totient_mul hab, Nat.cast_mul]
  simp only [one_div, mul_inv_rev, mul_comm]

private theorem sum_totient_real (d : ℕ) :
    (∑ a ∈ d.divisors, (Nat.totient a : ℝ)) = (d : ℝ) := by
  exact_mod_cast Nat.sum_totient d

private theorem div_totient_eq {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) =
      ∑ a ∈ d.divisors, (1 : ℝ) / (Nat.totient a : ℝ) := by
  rw [← sum_totient_real d, Finset.sum_div]
  have hs := Nat.sum_div_divisors d (fun a => (1 : ℝ) / (Nat.totient a : ℝ))
  rw [← hs]
  apply Finset.sum_congr rfl
  intro a ha
  have had := Nat.dvd_of_mem_divisors ha
  have hmul := Nat.mul_div_cancel_left' had
  have hcop : Nat.Coprime a (d / a) :=
    Nat.coprime_of_squarefree_mul (hmul.symm ▸ hd)
  have hφ : (Nat.totient d : ℝ) = (Nat.totient a : ℝ) * (Nat.totient (d / a) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.totient_mul hcop, hmul]
  -- The complementary divisor replaces the numerator in each summand.
  rw [hφ]
  have haφ := (totient_real_pos (Nat.pos_of_mem_divisors ha)).ne'
  field_simp

private theorem sieveCoprime_maps {z d r : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hr : r ∈ sieveCoprime z d) : d * r ∈ S_sieve z := by
  rcases Finset.mem_filter.mp hr with ⟨hrI, hsr, hc⟩
  rcases Finset.mem_Icc.mp hrI with ⟨hr₁, hr₂⟩
  exact mem_sieve.mpr ⟨Nat.mul_pos hd hr₁,
    by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hr₂,
    Nat.squarefree_mul_iff.mpr ⟨hc, hsq, hsr⟩⟩

private theorem sieveCoprime_mul_sum_le {z d : ℕ} (hd : d ∈ S_sieve z) :
    ((d : ℝ) / (Nat.totient d : ℝ)) * U_sieve z d ≤ G_sieve z := by
  have ⟨hd₁, _, hsq⟩ := mem_sieve.mp hd
  rw [div_totient_eq hsq, U_sieve, G_sieve]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_product' d.divisors (sieveCoprime z d)
    (fun a r => (1 : ℝ) / (Nat.totient a : ℝ) * (1 / (Nat.totient r : ℝ)))]
  apply Finset.sum_le_sum_of_injOn (fun ar : ℕ × ℕ => ar.1 * ar.2)
  · intro a ha b hb hab
    have hrecover (x : ℕ × ℕ) (hx : x ∈ d.divisors.product (sieveCoprime z d)) :
        Nat.gcd (x.1 * x.2) d = x.1 := by
      have ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
      rw [mul_comm]
      exact Nat.gcd_mul_of_coprime_of_dvd (Finset.mem_filter.mp hx₂).2.2.symm
        (Nat.dvd_of_mem_divisors hx₁)
    have hfirst : a.1 = b.1 := (hrecover a ha).symm.trans ((congrArg (fun m => m.gcd d) hab).trans
      (hrecover b hb))
    have hpos := Nat.pos_of_mem_divisors (Finset.mem_product.mp ha).1
    exact Prod.ext hfirst (Nat.mul_left_cancel hpos (by simpa only [← hfirst] using hab))
  · intro m hm
    obtain ⟨⟨a, r⟩, har, rfl⟩ := Finset.mem_image.mp hm
    have ⟨ha, hr⟩ := Finset.mem_product.mp har
    have had := Nat.dvd_of_mem_divisors ha
    have hm := sieveCoprime_maps hd₁ hsq hr
    exact sieve_dvd hm (mul_dvd_mul_right had r)
  · intro ar har
    have ⟨ha, hr⟩ := Finset.mem_product.mp har
    rw [one_div_totient_mul ((Finset.mem_filter.mp hr).2.2.coprime_dvd_left
      (Nat.dvd_of_mem_divisors ha))]
  · intro _ _ _
    positivity

private theorem abs_moebius_real {d : ℕ} (hd : Squarefree d) :
    |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd

theorem lam_abs_le_one (z d : ℕ) : |lam z d| ≤ 1 := by
  by_cases hd : d ∈ S_sieve z
  · have ⟨hd₁, hd₂, hsq⟩ := mem_sieve.mp hd
    have hG := G_sieve_pos (hd₁.trans hd₂)
    have hφ := totient_real_pos hd₁
    have hU : 0 ≤ U_sieve z d := Finset.sum_nonneg fun _ _ => by positivity
    rw [lam, ite_eq_left hd, abs_mul, abs_div, abs_mul, abs_moebius_real hsq,
      abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos (mul_pos hφ hG), abs_of_nonneg hU,
      one_mul, ← div_div, div_mul_eq_mul_div, div_le_iff₀ hG, one_mul]
    exact sieveCoprime_mul_sum_le hd
  · simp [lam, hd]

private theorem sieveCoprime_sum {z d : ℕ} (hd : d ∈ S_sieve z) :
    (1 : ℝ) / (Nat.totient d : ℝ) * U_sieve z d =
      ∑ m ∈ S_sieve z, if d ∣ m then (1 : ℝ) / (Nat.totient m : ℝ) else 0 := by
  have ⟨hd₁, _, hsq⟩ := mem_sieve.mp hd
  rw [U_sieve, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_filter.mpr ⟨sieveCoprime_maps hd₁ hsq hr, Nat.dvd_mul_right d r⟩
  · intro r _ s _ hrs
    exact Nat.mul_left_cancel hd₁ hrs
  · intro m hm
    have ⟨hmS, hdm⟩ := Finset.mem_filter.mp hm
    have ⟨hm₁, hm₂, hsqM⟩ := mem_sieve.mp hmS
    have hmul := Nat.mul_div_cancel_left' hdm
    have ⟨hc, _, hsqR⟩ := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsqM)
    refine ⟨m / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsqR, hc⟩, hmul⟩
    · exact (Nat.le_div_iff_mul_le hd₁).mpr (by simpa using Nat.le_of_dvd hm₁ hdm)
    · exact Nat.div_le_div_right hm₂
  · intro r hr
    exact (one_div_totient_mul (Finset.mem_filter.mp hr).2.2).symm

private theorem lam_div_eq {z d : ℕ} (hd : d ∈ S_sieve z) :
    lam z d / (d : ℝ) =
      ((ArithmeticFunction.moebius d : ℝ) / G_sieve z) *
        ∑ m ∈ S_sieve z, if d ∣ m then (1 : ℝ) / (Nat.totient m : ℝ) else 0 := by
  rw [← sieveCoprime_sum hd, lam, ite_eq_left hd]
  have ⟨hd₁, _, _⟩ := mem_sieve.mp hd
  have hd₀ : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd₁).ne'
  field_simp

private theorem sum_moebius_real (m : ℕ) :
    (∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) = if m = 1 then 1 else 0 := by
  open scoped ArithmeticFunction in
  have h := congrFun (congrArg DFunLike.coe
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))) m
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using h

private theorem sum_moebius_multiples {l m : ℕ} (hm : Squarefree m) (hlm : l ∣ m) :
    (∑ d ∈ m.divisors.filter (fun d => l ∣ d), (ArithmeticFunction.moebius d : ℝ)) =
      if m = l then (ArithmeticFunction.moebius l : ℝ) else 0 := by
  have hl := Nat.pos_of_dvd_of_pos hlm hm.ne_zero.bot_lt
  have hmul := Nat.mul_div_cancel_left' hlm
  have hq : m / l ≠ 0 := by
    intro h
    exact hm.ne_zero (by simpa [h] using hmul.symm)
  have hsum :
      (∑ k ∈ (m / l).divisors, (ArithmeticFunction.moebius (l * k) : ℝ)) =
        ∑ d ∈ m.divisors.filter (fun d => l ∣ d), (ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_bij (fun k _ => l * k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hd : l * k ∣ m := hmul ▸ Nat.mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hm.ne_zero⟩, Nat.dvd_mul_right l k⟩
    · intro a _ b _ hab
      exact Nat.mul_left_cancel hl hab
    · intro d hd
      have ⟨hdm, hld⟩ := Finset.mem_filter.mp hd
      have hld' := Nat.mul_div_cancel_left' hld
      have hdiv : l * (d / l) ∣ l * (m / l) := by
        rw [hld', hmul]
        exact Nat.dvd_of_mem_divisors hdm
      exact ⟨d / l, Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mul_dvd_mul_left hl hdiv), hq⟩, hld'⟩
  have heq : m / l = 1 ↔ m = l := by
    constructor
    · intro h
      simpa [h] using hmul.symm
    · intro h
      simp [h, Nat.div_self hl]
  rw [← hsum]
  calc
    _ = (ArithmeticFunction.moebius l : ℝ) *
        ∑ k ∈ (m / l).divisors, (ArithmeticFunction.moebius k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : l * k ∣ m := hmul ▸ Nat.mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk)
      have hc := Nat.coprime_of_squarefree_mul (hm.squarefree_of_dvd hk')
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
    _ = _ := by
      rw [sum_moebius_real]
      simp [heq, mul_ite]

private theorem lam_div_sum {z l : ℕ} (hl : l ∈ S_sieve z) :
    (∑ d ∈ S_sieve z, if l ∣ d then lam z d / (d : ℝ) else 0) =
      (ArithmeticFunction.moebius l : ℝ) / ((Nat.totient l : ℝ) * G_sieve z) := by
  classical
  have hdiv (m : ℕ) (hm : m ∈ S_sieve z) :
      (S_sieve z).filter (fun d => l ∣ d ∧ d ∣ m) =
        m.divisors.filter (fun d => l ∣ d) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2.2, (mem_sieve.mp hm).2.2.ne_zero⟩, h.2.1⟩,
      fun h => ⟨sieve_dvd hm h.1.1, h.2, h.1.1⟩⟩
  calc
    _ = ∑ d ∈ S_sieve z, ∑ m ∈ S_sieve z,
        (if l ∣ d ∧ d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) *
          ((1 : ℝ) / (Nat.totient m : ℝ) / G_sieve z) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hld : l ∣ d
      · rw [ite_eq_left hld, lam_div_eq hd, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hdm : d ∣ m
        · simp only [hld, hdm, and_self, ite_true]
          ring
        · simp [hld, hdm]
      · simp [hld]
    _ = ∑ m ∈ S_sieve z,
        (if m = l then (ArithmeticFunction.moebius l : ℝ) else 0) *
          ((1 : ℝ) / (Nat.totient m : ℝ) / G_sieve z) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.sum_mul, ← Finset.sum_filter, hdiv m hm]
      by_cases hlm : l ∣ m
      · rw [sum_moebius_multiples (mem_sieve.mp hm).2.2 hlm]
      · have hne : m ≠ l := fun h => hlm (h ▸ dvd_rfl)
        have hempty : m.divisors.filter (fun d => l ∣ d) = ∅ :=
          Finset.filter_false_of_mem fun d hd hld => hlm (hld.trans (Nat.dvd_of_mem_divisors hd))
        simp [hempty, hne]
    _ = _ := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', ite_eq_left hl]
      ring

private theorem gcd_totient_sum {z a b : ℕ} (ha : a ∈ S_sieve z) :
    (Nat.gcd a b : ℝ) =
      ∑ l ∈ S_sieve z, if l ∣ a ∧ l ∣ b then (Nat.totient l : ℝ) else 0 := by
  rw [← sum_totient_real, ← Finset.sum_filter]
  congr 1
  ext l
  have hpos := Nat.gcd_pos_of_pos_left b (mem_sieve.mp ha).1
  simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.mem_filter]
  exact ⟨fun h => ⟨sieve_dvd ha h.1.1, h.1⟩, fun h => ⟨h.2, hpos.ne'⟩⟩

theorem selberg_diagonalization {z : ℕ} (hz : 1 ≤ z) :
    (∑ d₁ ∈ S_sieve z, ∑ d₂ ∈ S_sieve z,
      lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) = (G_sieve z)⁻¹ := by
  let W (l d : ℕ) : ℝ := if l ∣ d then lam z d / (d : ℝ) else 0
  have hG := (G_sieve_pos hz).ne'
  calc
    _ = ∑ a ∈ S_sieve z, ∑ b ∈ S_sieve z, ∑ l ∈ S_sieve z,
        (Nat.totient l : ℝ) * W l a * W l b := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      have hlcm : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha₀ := (Nat.cast_pos.mpr (mem_sieve.mp ha).1 : (0 : ℝ) < a).ne'
      have hb₀ := (Nat.cast_pos.mpr (mem_sieve.mp hb).1 : (0 : ℝ) < b).ne'
      have hlcm₀ := (Nat.cast_pos.mpr (Nat.lcm_pos (mem_sieve.mp ha).1
        (mem_sieve.mp hb).1) : (0 : ℝ) < Nat.lcm a b).ne'
      calc
        _ = (Nat.gcd a b : ℝ) * (lam z a / (a : ℝ)) * (lam z b / (b : ℝ)) := by
          field_simp
          linear_combination -lam z a * lam z b * hlcm
        _ = _ := by
          rw [gcd_totient_sum (b := b) ha, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro l _
          by_cases hla : l ∣ a <;> by_cases hlb : l ∣ b <;> simp [W, hla, hlb]
    _ = ∑ l ∈ S_sieve z, (Nat.totient l : ℝ) *
        ((ArithmeticFunction.moebius l : ℝ) / ((Nat.totient l : ℝ) * G_sieve z)) ^ 2 := by
      rw [Finset.sum_comm]
      conv_lhs => enter [2, b]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      have hW : (∑ d ∈ S_sieve z, W l d) =
          (ArithmeticFunction.moebius l : ℝ) / ((Nat.totient l : ℝ) * G_sieve z) :=
        lam_div_sum hl
      rw [← hW, pow_two]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (∑ l ∈ S_sieve z, (1 : ℝ) / (Nat.totient l : ℝ)) * (G_sieve z)⁻¹ ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      have hφ := (totient_real_pos (mem_sieve.mp hl).1).ne'
      have hμ : (ArithmeticFunction.moebius l : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (mem_sieve.mp hl).2.2
      rw [div_pow, hμ]
      field_simp
    _ = _ := by
      change G_sieve z * (G_sieve z)⁻¹ ^ 2 = _
      field_simp

end SelbergWeights

section SelbergPrimeCount

private def intervalMultiples (X y k : ℕ) : Finset ℕ :=
  (Finset.Ioc X (X + y)).filter (fun m => k ∣ m)

private theorem intervalMultiples_card {X y k : ℕ} (hk : 0 < k) :
    (intervalMultiples X y k).card = (X + y) / k - X / k := by
  rw [← Nat.card_Ioc]
  symm
  refine Finset.card_bij (fun m _ => k * m) ?_ ?_ ?_
  · intro m hm
    have ⟨hm₁, hm₂⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hk).mp hm₁,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le hk).mp hm₂⟩,
      Nat.dvd_mul_right k m⟩
  · intro a _ b _ hab
    exact Nat.mul_left_cancel hk hab
  · intro m hm
    have ⟨hmI, hkm⟩ := Finset.mem_filter.mp hm
    have ⟨hm₁, hm₂⟩ := Finset.mem_Ioc.mp hmI
    refine ⟨m / k, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel_left' hkm⟩
    · exact (Nat.div_lt_iff_lt_mul hk).mpr (by rwa [Nat.div_mul_cancel hkm])
    · exact Nat.div_le_div_right hm₂

private theorem intervalMultiples_error {X y k : ℕ} (hk : 0 < k) :
    |((intervalMultiples X y k).card : ℝ) - (y : ℝ) / (k : ℝ)| ≤ 1 := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfloor (m : ℕ) :
      ((m / k : ℕ) : ℝ) ≤ (m : ℝ) / (k : ℝ) ∧
        (m : ℝ) / (k : ℝ) < ((m / k : ℕ) : ℝ) + 1 := by
    constructor
    · apply (le_div_iff₀ hkR).mpr
      exact_mod_cast (Nat.le_div_iff_mul_le hk).mp (le_refl (m / k))
    · apply (div_lt_iff₀ hkR).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (m / k))
  rw [intervalMultiples_card hk, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right X y))]
  have hX := hfloor X
  have hY := hfloor (X + y)
  rw [Nat.cast_add, add_div] at hY
  exact abs_le.mpr ⟨by linarith [hX.1, hY.2], by linarith [hX.2, hY.1]⟩

private theorem sieve_card_le (z : ℕ) : (S_sieve z).card ≤ z := by
  calc
    _ ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
    _ = z := by simp [Nat.card_Icc]

private theorem sieve_squares_sum (X y z : ℕ) :
    (∑ m ∈ Finset.Ioc X (X + y),
      (∑ d ∈ S_sieve z, if d ∣ m then lam z d else 0) ^ 2) =
      ∑ a ∈ S_sieve z, ∑ b ∈ S_sieve z,
        lam z a * lam z b * ((intervalMultiples X y (Nat.lcm a b)).card : ℝ) := by
  let I := Finset.Ioc X (X + y)
  let W (m d : ℕ) : ℝ := if d ∣ m then lam z d else 0
  change (∑ m ∈ I, (∑ d ∈ S_sieve z, W m d) ^ 2) = _
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ m ∈ I, if Nat.lcm a b ∣ m then lam z a * lam z b else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;> simp [W, Nat.lcm_dvd_iff, ha, hb]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [I, intervalMultiples, mul_comm]

private theorem sieve_prime_square_one {z p : ℕ} (hz : 1 ≤ z) (hp : p.Prime) (hpz : z < p) :
    (∑ d ∈ S_sieve z, if d ∣ p then lam z d else 0) ^ 2 = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [lam_one hz]
  · intro d hd hd₁
    have hndvd : ¬ d ∣ p := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with h | h
      · exact hd₁ h
      · exact (not_le.mpr hpz) (h ▸ (mem_sieve.mp hd).2.1)
    simp [hndvd]
  · exact fun h => (h (sieve_one hz)).elim

set_option maxHeartbeats 500000 in
theorem selberg_prime_count_upper (X y z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Ioc X (X + y)).filter (fun p => p.Prime ∧ z < p)).card : ℝ) ≤
      (y : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 := by
  let I := Finset.Ioc X (X + y)
  let P := I.filter (fun p => p.Prime ∧ z < p)
  let F (m : ℕ) : ℝ := (∑ d ∈ S_sieve z, if d ∣ m then lam z d else 0) ^ 2
  have hmajor : (P.card : ℝ) ≤ ∑ m ∈ I, F m := by
    calc
      _ = ∑ m ∈ P, F m := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have h := (Finset.mem_filter.mp hm).2
        simpa only [Nat.cast_one, F] using (sieve_prime_square_one hz h.1 h.2).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
  have hzR : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hlog : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by linarith)
  have hmain : (y : ℝ) * (G_sieve z)⁻¹ ≤ (y : ℝ) / Real.log ((z : ℝ) + 1) := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg y) hlog (G_sieve_ge_log hz)
  have habs : (∑ d ∈ S_sieve z, |lam z d|) ≤ (z : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ S_sieve z, (1 : ℝ) := Finset.sum_le_sum (fun d _ => lam_abs_le_one z d)
      _ = ((S_sieve z).card : ℝ) := by simp
      _ ≤ (z : ℝ) := Nat.cast_le.mpr (sieve_card_le z)
  change (P.card : ℝ) ≤ _
  calc
    _ ≤ ∑ m ∈ I, F m := hmajor
    _ = ∑ a ∈ S_sieve z, ∑ b ∈ S_sieve z,
        lam z a * lam z b * ((intervalMultiples X y (Nat.lcm a b)).card : ℝ) :=
      sieve_squares_sum X y z
    _ ≤ ∑ a ∈ S_sieve z, ∑ b ∈ S_sieve z,
        ((y : ℝ) * (lam z a * lam z b / (Nat.lcm a b : ℝ)) + |lam z a| * |lam z b|) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have hk := Nat.lcm_pos (mem_sieve.mp ha).1 (mem_sieve.mp hb).1
      have he := intervalMultiples_error (X := X) (y := y) hk
      have hbound :
          lam z a * lam z b *
              (((intervalMultiples X y (Nat.lcm a b)).card : ℝ) - (y : ℝ) / (Nat.lcm a b : ℝ)) ≤
            |lam z a| * |lam z b| := by
        refine (le_abs_self _).trans ?_
        simp only [abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he
          (show 0 ≤ |lam z a| * |lam z b| by positivity)
      rw [mul_sub, div_eq_mul_inv] at hbound
      calc
        _ ≤ lam z a * lam z b * ((y : ℝ) * (Nat.lcm a b : ℝ)⁻¹) +
            |lam z a| * |lam z b| := by linarith only [hbound]
        _ = _ := by ring
    _ = (y : ℝ) * (G_sieve z)⁻¹ + (∑ d ∈ S_sieve z, |lam z d|) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have hprincipal :
          (∑ a ∈ S_sieve z, ∑ b ∈ S_sieve z,
            (y : ℝ) * (lam z a * lam z b / (Nat.lcm a b : ℝ))) =
            (y : ℝ) * (G_sieve z)⁻¹ := by
        rw [← selberg_diagonalization hz]
        simp only [Finset.mul_sum]
      have herror :
          (∑ a ∈ S_sieve z, ∑ b ∈ S_sieve z, |lam z a| * |lam z b|) =
            (∑ a ∈ S_sieve z, |lam z a|) ^ 2 := by
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ =>
          (Finset.mul_sum (S_sieve z) (fun b => |lam z b|) |lam z a|).symm
      exact congrArg₂ (· + ·) hprincipal herror
    _ ≤ _ := add_le_add hmain (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) habs 2)

end SelbergPrimeCount

section ShortInterval

private theorem interval_log_primes_le {X y z : ℕ} {M : ℝ} (hz : 1 ≤ z) (hM : 0 ≤ M)
    (hlog : ∀ p ∈ (Finset.Ioc X (X + y)).filter Nat.Prime, Real.log (p : ℝ) ≤ M) :
    (∑ p ∈ (Finset.Ioc X (X + y)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      ((y : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 + (z : ℝ)) * M := by
  let P := (Finset.Ioc X (X + y)).filter Nat.Prime
  have hbig : P.filter (fun p => z < p) =
      (Finset.Ioc X (X + y)).filter (fun p => p.Prime ∧ z < p) := by
    ext p
    simp [P, and_assoc]
  have hsmall : (P.filter (fun p => ¬ z < p)).card ≤ z := by
    calc
      _ ≤ (Finset.Icc 1 z).card := by
        apply Finset.card_le_card
        intro p hp
        have ⟨hpP, hpz⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpP).2.pos, le_of_not_gt hpz⟩
      _ = z := by simp [Nat.card_Icc]
  have hcount : (P.card : ℝ) ≤
      (y : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 + (z : ℝ) := by
    rw [← Finset.card_filter_add_card_filter_not (s := P) (fun p => z < p), Nat.cast_add, hbig]
    exact add_le_add (selberg_prime_count_upper X y z hz) (Nat.cast_le.mpr hsmall)
  calc
    _ ≤ ∑ _ ∈ P, M := Finset.sum_le_sum hlog
    _ = (P.card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hM

set_option maxHeartbeats 800000 in
theorem short_interval_log_prime_bound (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ X : ℕ, X ≤ 2 * n ^ 2 →
      ∑ m ∈ (Finset.Ioc X (X + ⌊δ * (n : ℝ)⌋₊)).filter Nat.Prime, Real.log (m : ℝ) ≤
        (4 + ε) * δ * (n : ℝ) := by
  let η : ℝ := min (1 / 8) (ε / 32)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 / 8 := min_le_left _ _
  have hηε : η ≤ ε / 32 := min_le_right _ _
  let C : ℝ := 2 / δ ^ 2 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hT : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hT
  have hLittle := Real.isLittleO_log_id_atTop.def (show 0 < η / 2 by positivity)
  have hLarge : ∀ᶠ n : ℕ in atTop,
      let L := Real.log (δ * (n : ℝ))
      1 ≤ δ * (n : ℝ) ∧ 1 ≤ L ∧ 1 / η ≤ L ∧ Real.log C / η ≤ L ∧
        Real.log L ≤ (η / 2) * L := by
    filter_upwards [hT.eventually_ge_atTop 1, hL.eventually_ge_atTop 1,
      hL.eventually_ge_atTop (1 / η), hL.eventually_ge_atTop (Real.log C / η),
      hL.eventually hLittle] with n hn hLn hInv hCL hlogL
    change 1 ≤ Real.log (δ * (n : ℝ)) at hLn
    refine ⟨hn, hLn, hInv, hCL, ?_⟩
    exact (le_abs_self _).trans (by
      simpa only [Function.comp_apply, Real.norm_eq_abs, id,
        abs_of_nonneg (zero_le_one.trans hLn)] using hlogL)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hLarge
  refine ⟨max 3 N₀, le_max_left _ _, ?_⟩
  intro n hn X hX
  let t : ℝ := δ * (n : ℝ)
  let L : ℝ := Real.log t
  obtain ⟨ht₁, hL₁, hInv, hCL, hlogL⟩ := hN₀ n ((le_max_right 3 N₀).trans hn)
  change 1 ≤ t at ht₁
  change 1 ≤ L at hL₁
  change 1 / η ≤ L at hInv
  change Real.log C / η ≤ L at hCL
  change Real.log L ≤ (η / 2) * L at hlogL
  have ht : 0 < t := by linarith
  have hL₀ : 0 < L := by linarith
  let y : ℕ := ⌊t⌋₊
  -- The logarithmic factor keeps the squared sieve cutoff below the main scale.
  let w : ℝ := Real.sqrt t / L ^ 2
  let z : ℕ := ⌊w⌋₊
  have hw : 0 < w := by dsimp [w]; positivity
  have hLogw : Real.log w = L / 2 - 2 * Real.log L := by
    change Real.log (Real.sqrt t / L ^ 2) = _
    rw [Real.log_div (Real.sqrt_pos_of_pos ht).ne' (pow_ne_zero _ hL₀.ne'),
      Real.log_sqrt ht.le, Real.log_pow]
    norm_num [L]
  have hηhalf : 0 < 1 / 2 - η := by linarith
  have hLogwLower : (1 / 2 - η) * L ≤ Real.log w := by rw [hLogw]; linarith
  have hwOne : 1 < w := (Real.log_pos_iff hw.le).mp ((mul_pos hηhalf hL₀).trans_le hLogwLower)
  have hz : 1 ≤ z := Nat.le_floor (by exact_mod_cast hwOne.le)
  have hzCast : (z : ℝ) ≤ w := Nat.floor_le hw.le
  have hLogLower : (1 / 2 - η) * L ≤ Real.log ((z : ℝ) + 1) :=
    hLogwLower.trans (Real.log_le_log hw (Nat.lt_floor_add_one w).le)
  have hLogPos : 0 < Real.log ((z : ℝ) + 1) := (mul_pos hηhalf hL₀).trans_le hLogLower
  have hy : (y : ℝ) ≤ t := Nat.floor_le ht.le
  have hηL : 1 ≤ η * L := by
    simpa [mul_comm] using (div_le_iff₀ hη).mp hInv
  have hlogC : Real.log C ≤ η * L := by
    simpa [mul_comm] using (div_le_iff₀ hη).mp hCL
  have hCLarge : 2 * (n : ℝ) ^ 2 + t ≤ C * t ^ 2 := by
    have hCeq : C * t ^ 2 = 2 * (n : ℝ) ^ 2 + t ^ 2 := by
      dsimp [C, t]
      field_simp
    rw [hCeq]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have hLogUpper : ∀ p ∈ (Finset.Ioc X (X + y)).filter Nat.Prime,
      Real.log (p : ℝ) ≤ (2 + η) * L := by
    intro p hp
    have ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp hp
    have hpCast : (p : ℝ) ≤ (X : ℝ) + (y : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hpI).2
    have hXCast : (X : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hX
    calc
      _ ≤ Real.log (C * t ^ 2) :=
        Real.log_le_log (Nat.cast_pos.mpr hpPrime.pos)
          (hpCast.trans ((add_le_add hXCast hy).trans hCLarge))
      _ = Real.log C + 2 * L := by
        rw [Real.log_mul hC.ne' (pow_ne_zero _ ht.ne'), Real.log_pow]
        norm_num [L]
      _ ≤ _ := by linarith
  have hM : 0 ≤ (2 + η) * L := by positivity
  have hratio : (2 + η) * L ≤ (4 + 16 * η) * Real.log ((z : ℝ) + 1) := by
    have hcoef : 2 + η ≤ (4 + 16 * η) * (1 / 2 - η) := by
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
    calc
      _ ≤ ((4 + 16 * η) * (1 / 2 - η)) * L := mul_le_mul_of_nonneg_right hcoef hL₀.le
      _ = (4 + 16 * η) * ((1 / 2 - η) * L) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hLogLower (by positivity)
  have hmain :
      ((y : ℝ) / Real.log ((z : ℝ) + 1)) * ((2 + η) * L) ≤ (4 + 16 * η) * t := by
    calc
      _ = (((2 + η) * L) / Real.log ((z : ℝ) + 1)) * (y : ℝ) := by ring
      _ ≤ (4 + 16 * η) * (y : ℝ) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hLogPos).mpr hratio) (Nat.cast_nonneg y)
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
  have hz₁ : (1 : ℝ) ≤ z := Nat.cast_le.mpr hz
  have hzSq : (z : ℝ) ^ 2 ≤ t / L ^ 4 := by
    calc
      _ ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hzCast 2
      _ = _ := by
        change (Real.sqrt t / L ^ 2) ^ 2 = _
        rw [div_pow, Real.sq_sqrt ht.le, ← pow_mul]
  have hDecay : (t / L ^ 4) * L ≤ η * t := by
    calc
      _ = t / L ^ 3 := by field_simp
      _ ≤ t / L := div_le_div_of_nonneg_left ht.le hL₀
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hL₁) (sq_nonneg L),
          mul_nonneg hL₀.le (sub_nonneg.mpr hL₁)])
      _ ≤ η * t := (div_le_iff₀ hL₀).mpr (by nlinarith [mul_le_mul_of_nonneg_right hηL ht.le])
  have hError : ((z : ℝ) ^ 2 + (z : ℝ)) * ((2 + η) * L) ≤ 5 * η * t := by
    have hzBound : (z : ℝ) ^ 2 + (z : ℝ) ≤ 2 * (t / L ^ 4) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (sub_nonneg.mpr hz₁)]
    calc
      _ ≤ (2 * (t / L ^ 4)) * ((2 + η) * L) := mul_le_mul_of_nonneg_right hzBound hM
      _ = (2 * (2 + η)) * ((t / L ^ 4) * L) := by ring
      _ ≤ (2 * (2 + η)) * (η * t) := mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ ≤ 5 * (η * t) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη.le ht.le)
      _ = _ := by ring
  change (∑ m ∈ (Finset.Ioc X (X + y)).filter Nat.Prime, Real.log (m : ℝ)) ≤ _
  calc
    _ ≤ ((y : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 + (z : ℝ)) * ((2 + η) * L) :=
      interval_log_primes_le hz hM hLogUpper
    _ ≤ (4 + 16 * η) * t + 5 * η * t := by linarith only [hmain, hError]
    _ ≤ (4 + ε) * t := by
      nlinarith [mul_le_mul_of_nonneg_right (show 21 * η ≤ ε by linarith) ht.le]
    _ = _ := by dsimp [t]; ring

theorem unit_interval_log_prime_bound :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ X : ℕ, X ≤ 2 * n ^ 2 →
      ∑ m ∈ (Finset.Ioc X (X + n)).filter Nat.Prime, Real.log (m : ℝ) ≤ 5 * (n : ℝ) := by
  obtain ⟨N, hN, h⟩ := short_interval_log_prime_bound 1 (by norm_num) 1 (by norm_num)
  refine ⟨N, hN, ?_⟩
  intro n hn X hX
  simpa only [one_mul, mul_one, Nat.floor_natCast, show (4 : ℝ) + 1 = 5 by norm_num]
    using h n hn X hX

end ShortInterval

end LegendreCirclePeripheral

namespace LegendreCirclePeripheral

open scoped BigOperators

noncomputable def Gn (n : ℕ) (v : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ r ∈ Finset.Ioc 0 (2 * n), s (v - (r : ℝ) / (n : ℝ))

private noncomputable def circleWeight (m : ℕ) : ℝ :=
  if m.Prime then Real.log (m : ℝ) else 0

private theorem circleWeight_nonneg (m : ℕ) : 0 ≤ circleWeight m := by
  unfold circleWeight
  split
  · exact Real.log_nonneg (by exact_mod_cast ‹m.Prime›.one_le)
  · exact le_rfl

private theorem sum_circleWeight (a b : ℕ) :
    ∑ m ∈ Finset.Ioc a b, circleWeight m =
      ∑ m ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (m : ℝ) := by
  classical
  rw [Finset.sum_filter]
  rfl

private def squareWindow (n : ℕ) : Finset ℕ := Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)

private noncomputable def circleCoordinate (n m : ℕ) : ℝ :=
  ((m : ℝ) - (n : ℝ) ^ 2) / (n : ℝ)

private noncomputable def circleIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  ((∑ m ∈ Finset.Icc 1 (2 * n ^ 2),
      (circleWeight m : ℂ) * Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) *
    (∑ m ∈ squareWindow n,
      Complex.exp (((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I))).re

private theorem circleIntegrand_eq (n : ℕ) (t : ℝ) :
    circleIntegrand n t =
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2), ∑ j ∈ squareWindow n,
        circleWeight m * Real.cos (2 * Real.pi * ((m : ℝ) - (j : ℝ)) * t) := by
  unfold circleIntegrand
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  congr 2
  ring

private theorem circleIntegrand_continuous (n : ℕ) : Continuous (circleIntegrand n) := by
  simp only [funext (circleIntegrand_eq n)]
  fun_prop

private theorem integral_circleIntegrand (n : ℕ) (a b : ℝ) :
    (∫ t in a..b, circleIntegrand n t) =
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2), circleWeight m *
        ∑ j ∈ squareWindow n, ∫ t in a..b,
          Real.cos (2 * Real.pi * ((m : ℝ) - (j : ℝ)) * t) := by
  simp only [circleIntegrand_eq]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    · intro j _
      exact continuous_integrable (by fun_prop)
  · intro m _
    exact continuous_integrable (by fun_prop)

private theorem integral_cos_symmetric (k a : ℝ) :
    (∫ t in (-a)..a, Real.cos (2 * Real.pi * k * t)) = a * s (k * a) := by
  rcases eq_or_ne (2 * Real.pi * k) 0 with hk | hk
  · have hk' : k = 0 := by
      rcases mul_eq_zero.mp hk with h | h
      · exact False.elim ((show 2 * Real.pi ≠ 0 by positivity) h)
      · exact h
    simp [hk', s_zero]
    ring
  · have hleft := intervalIntegral.integral_comp_mul_left Real.cos (a := -a) (b := a) hk
    have hangle : 2 * Real.pi * (k * a) = (2 * Real.pi * k) * a := by ring
    by_cases ha : a = 0
    · simp [ha]
    have hka : k * a ≠ 0 := mul_ne_zero (fun h => hk (by simp [h])) ha
    rw [hleft, integral_cos, mul_neg, Real.sin_neg, s_eq_sin_div hka, hangle, smul_eq_mul]
    field_simp
    ring

private theorem integral_cos_orthogonal (m j : ℕ) :
    (∫ t in (-1/2 : ℝ)..(1/2 : ℝ),
      Real.cos (2 * Real.pi * ((m : ℝ) - (j : ℝ)) * t)) =
        if m = j then 1 else 0 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  rw [integral_cos_symmetric]
  split_ifs with hm
  · norm_num [hm, s_zero]
  · have h : (m : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
    rw [s_eq_sin_div (mul_ne_zero h (by norm_num))]
    have heq : 2 * Real.pi * (((m : ℝ) - (j : ℝ)) * (1 / 2)) =
        (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [heq, Real.sin_int_mul_pi, zero_div, mul_zero]

private theorem squareWindow_subset {n : ℕ} (hn : 3 ≤ n) :
    squareWindow n ⊆ Finset.Icc 1 (2 * n ^ 2) := by
  intro m hm
  have hm' := Finset.mem_Ioc.mp hm
  have hb : n ^ 2 + 2 * n ≤ 2 * n ^ 2 := by nlinarith
  exact Finset.mem_Icc.mpr ⟨by omega, hm'.2.trans hb⟩

private theorem integral_circle_full {n : ℕ} (hn : 3 ≤ n) :
    (∫ t in (-1/2 : ℝ)..(1/2 : ℝ), circleIntegrand n t) =
      ∑ m ∈ squareWindow n, circleWeight m := by
  rw [integral_circleIntegrand]
  simp only [integral_cos_orthogonal]
  simp only [Finset.sum_ite_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun hm => ⟨squareWindow_subset hn hm, hm⟩⟩

private theorem integral_circle_full_nonneg {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ ∫ t in (-1/2 : ℝ)..(1/2 : ℝ), circleIntegrand n t := by
  rw [integral_circle_full hn]
  exact Finset.sum_nonneg fun m _ => circleWeight_nonneg m

private theorem integral_circle_central {n : ℕ} (hn : 0 < n) :
    (∫ t in (-(1 / (n : ℝ)))..(1 / (n : ℝ)), circleIntegrand n t) =
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2), circleWeight m * Gn n (circleCoordinate n m) := by
  rw [integral_circleIntegrand]
  refine Finset.sum_congr rfl fun m _ => congrArg (circleWeight m * ·) ?_
  simp only [integral_cos_symmetric, Gn, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => j - n ^ 2) ?_ ?_ ?_ ?_
  · intro j hj
    have h := Finset.mem_Ioc.mp hj
    exact Finset.mem_Ioc.mpr (by omega)
  · intro j hj k hk hjk
    have h₁ := (Finset.mem_Ioc.mp hj).1
    have h₂ := (Finset.mem_Ioc.mp hk).1
    omega
  · intro r hr
    have h := Finset.mem_Ioc.mp hr
    exact ⟨n ^ 2 + r, Finset.mem_Ioc.mpr (by omega), by omega⟩
  · intro j hj
    have h := (Finset.mem_Ioc.mp hj).1
    have hn' : (n : ℝ) ≠ 0 := by positivity
    congr 2
    rw [circleCoordinate, Nat.cast_sub h.le]
    push_cast
    field_simp
    ring

private noncomputable def discreteExcess (n m : ℕ) : ℝ :=
  max 0 (Gn n (circleCoordinate n m) - if m ∈ squareWindow n then 1 else 0)

private theorem circle_loss_le_sum {n : ℕ} (hn : 3 ≤ n) :
    -((∫ t in (-1/2 : ℝ)..(-(1 / (n : ℝ))), circleIntegrand n t) +
      (∫ t in (1 / (n : ℝ))..(1/2 : ℝ), circleIntegrand n t)) ≤
      ∑ m ∈ Finset.Ioc 0 (2 * n ^ 2), circleWeight m * discreteExcess n m := by
  have hi (a b : ℝ) : IntervalIntegrable (circleIntegrand n) volume a b :=
    (circleIntegrand_continuous n).intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hi (-1/2) (-(1 / (n : ℝ)))).trans (hi (-(1 / (n : ℝ))) (1 / (n : ℝ)))) (hi (1 / (n : ℝ)) (1/2))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi (-1/2) (-(1 / (n : ℝ)))) (hi (-(1 / (n : ℝ))) (1 / (n : ℝ)))] at hsplit
  rw [integral_circle_full hn, integral_circle_central (by omega : 0 < n)] at hsplit
  have hw :
      ∑ m ∈ squareWindow n, circleWeight m =
        ∑ m ∈ Finset.Icc 1 (2 * n ^ 2), circleWeight m *
          (if m ∈ squareWindow n then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro m hm
      exact (Finset.mem_filter.mp hm).2
    · intro m hm hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨squareWindow_subset hn hm, hm⟩))
  have hset : Finset.Icc 1 (2 * n ^ 2) = Finset.Ioc 0 (2 * n ^ 2) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hset]
  calc
    _ = (∑ m ∈ Finset.Icc 1 (2 * n ^ 2), circleWeight m * Gn n (circleCoordinate n m)) -
        ∑ m ∈ squareWindow n, circleWeight m := by linarith only [hsplit]
    _ = ∑ m ∈ Finset.Icc 1 (2 * n ^ 2), circleWeight m *
        (Gn n (circleCoordinate n m) - if m ∈ squareWindow n then 1 else 0) := by
      simp only [hw, mul_sub, Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (circleWeight_nonneg m)

private theorem sum_interval_blocks {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (a : ℕ → ℕ) (ha : Monotone a) (q : ℕ) :
    ∑ m ∈ Finset.Ioc (a 0) (a q), f m =
      ∑ j ∈ Finset.range q, ∑ m ∈ Finset.Ioc (a j) (a (j + 1)), f m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive f (ha (Nat.zero_le q)) (ha (Nat.le_succ q))]

private theorem sum_Ioc_as_range {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (q : ℕ) :
    ∑ r ∈ Finset.Ioc 0 q, f r = ∑ j ∈ Finset.range q, f (j + 1) := by
  change (∑ r ∈ Finset.Ioc (id 0) (id q), f r) = _
  rw [sum_interval_blocks f id monotone_id q]
  simp [Nat.Ioc_succ_singleton]

private theorem sin_period_sum {n : ℕ} (hn : 3 ≤ n) (k : ℝ) :
    ∑ r ∈ Finset.Ioc 0 (2 * n), Real.sin (2 * Real.pi * (k - (r : ℝ)) / n) = 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  let a := Real.pi / (n : ℝ)
  let c := fun j : ℕ => Real.cos (2 * Real.pi * (k - (j : ℝ)) / n - a)
  have ha : 0 < Real.sin a := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp [a]; positivity
    · exact (div_lt_iff₀ hn₀).mpr (by nlinarith [Real.pi_pos])
  have hstep (j : ℕ) :
      2 * Real.sin a * Real.sin (2 * Real.pi * (k - ((j + 1 : ℕ) : ℝ)) / n) =
        c (j + 1) - c j := by
    have hangle : 2 * Real.pi * (k - (j : ℝ)) / n - a =
        2 * Real.pi * (k - ((j + 1 : ℕ) : ℝ)) / n + a := by
      simp only [a, Nat.cast_add, Nat.cast_one]; ring
    change _ = Real.cos (_ - a) - Real.cos (2 * Real.pi * (k - (j : ℝ)) / n - a)
    rw [hangle, Real.cos_sub, Real.cos_add]
    ring
  have hcycle : c (2 * n) = c 0 := by
    have hangle : 2 * Real.pi * (k - ((2 * n : ℕ) : ℝ)) / n - a =
        (2 * Real.pi * (k - ((0 : ℕ) : ℝ)) / n - a) + (-2 : ℤ) * (2 * Real.pi) := by
      push_cast
      field_simp
      ring
    dsimp [c]
    rw [hangle, Real.cos_add_int_mul_two_pi]
  rw [sum_Ioc_as_range]
  apply (mul_left_cancel₀ (show 2 * Real.sin a ≠ 0 by positivity))
  rw [mul_zero, Finset.mul_sum]
  simp_rw [hstep]
  rw [Finset.sum_range_sub, hcycle, sub_self]

private theorem sum_midpoint_distances (n : ℕ) :
    ∑ r ∈ Finset.Ioc 0 (2 * n), |(r : ℝ) - n| = (n : ℝ) ^ 2 := by
  rw [sum_Ioc_as_range, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ Finset.range n, (n : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.mp hj)
      push_cast
      rw [abs_of_nonpos (by linarith : (j : ℝ) + 1 - n ≤ 0),
        abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j] :
          0 ≤ (n : ℝ) + j + 1 - n)]
      ring
    _ = _ := by simp [pow_two]

private theorem Gn_far_real {n : ℕ} (hn : 3 ≤ n) (k M : ℝ) (hM : 0 < M)
    (hfar : ∀ r ∈ Finset.Ioc 0 (2 * n), M ≤ |k - (r : ℝ)|) :
    |Gn n (k / n)| ≤ (n : ℝ) ^ 2 / (Real.pi * M ^ 2) := by
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hmid := hfar n (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hk₀ : k - (n : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero] at hmid
    linarith
  let b := fun r : ℕ => Real.sin (2 * Real.pi * (k - (r : ℝ)) / n)
  have hsum : ∑ r ∈ Finset.Ioc 0 (2 * n), b r = 0 := sin_period_sum hn k
  have hrepr : Gn n (k / n) = ∑ r ∈ Finset.Ioc 0 (2 * n),
      b r * (1 / (Real.pi * (k - (r : ℝ)))) := by
    rw [Gn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hkr : k - (r : ℝ) ≠ 0 := by
      have h := hfar r hr
      intro he
      rw [he, abs_zero] at h
      linarith
    rw [← sub_div, s_eq_sin_div (div_ne_zero hkr hn₀)]
    simp only [b]
    rw [mul_div_assoc]
    field_simp
  have hcenter : Gn n (k / n) = ∑ r ∈ Finset.Ioc 0 (2 * n),
      b r * (1 / (Real.pi * (k - (r : ℝ))) - 1 / (Real.pi * (k - (n : ℝ)))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero, hrepr]
  rw [hcenter]
  calc
    _ ≤ ∑ r ∈ Finset.Ioc 0 (2 * n),
        |b r * (1 / (Real.pi * (k - (r : ℝ))) - 1 / (Real.pi * (k - (n : ℝ))))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Ioc 0 (2 * n), |(r : ℝ) - n| / (Real.pi * M ^ 2) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have h := hfar r hr
      have hkr : k - (r : ℝ) ≠ 0 := by
        intro he
        rw [he, abs_zero] at h
        linarith
      have hd : 1 / (Real.pi * (k - (r : ℝ))) - 1 / (Real.pi * (k - (n : ℝ))) =
          ((r : ℝ) - n) / (Real.pi * ((k - (r : ℝ)) * (k - (n : ℝ)))) := by
        field_simp
        ring
      rw [hd, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      calc
        _ ≤ 1 * (|(r : ℝ) - n| / (Real.pi * (|k - (r : ℝ)| * |k - (n : ℝ)|))) :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
          rw [pow_two]
          exact mul_le_mul h hmid hM.le (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_div, sum_midpoint_distances]

theorem Gn_far {n : ℕ} (hn : 3 ≤ n) (k : ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hfar : ∀ r ∈ Finset.Ioc 0 (2 * n), M ≤ Int.natAbs (k - (r : ℤ))) :
    |Gn n ((k : ℝ) / n)| ≤ (n : ℝ) ^ 2 / (Real.pi * (M : ℝ) ^ 2) := by
  refine Gn_far_real hn _ _ (by positivity) fun r hr => ?_
  have h : (M : ℝ) ≤ ((Int.natAbs (k - (r : ℤ)) : ℕ) : ℝ) := by
    exact_mod_cast hfar r hr
  simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using h

private theorem G_as_integral (v : ℝ) : G v = ∫ y in (0 : ℝ)..2, s (v - y) := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero, G, S, S]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (s_continuous.intervalIntegrable 0 (v - 2)) (s_continuous.intervalIntegrable (v - 2) v)]
  ring

private theorem G_abs_le (v : ℝ) : |G v| ≤ 4 := by
  rw [G_as_integral]
  calc
    _ ≤ ∫ y in (0 : ℝ)..2, (2 : ℝ) := integral_abs_bound (by norm_num)
      (continuous_integrable (s_continuous.comp (by fun_prop))) intervalIntegrable_const
      (fun y _ => s_abs_le (v - y))
    _ = _ := by norm_num

theorem Gn_sub_G_le {n : ℕ} (hn : 0 < n) (v : ℝ) :
    |Gn n v - G v| ≤ 4 * Real.pi / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let a := fun j : ℕ => (j : ℝ) / (n : ℝ)
  have hf : Continuous (fun y => s (v - y)) := s_continuous.comp (by fun_prop)
  have hab (j : ℕ) : a j ≤ a (j + 1) := by
    apply div_le_div_of_nonneg_right _ hn'.le
    exact_mod_cast Nat.le_succ j
  have hwidth (j : ℕ) : a (j + 1) - a j = 1 / (n : ℝ) := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have hG : G v = ∑ j ∈ Finset.range (2 * n),
      ∫ y in a j..a (j + 1), s (v - y) := by
    rw [G_as_integral, intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => hf.intervalIntegrable (a j) (a (j + 1)))]
    simp [a, hn'.ne']
  have hcell (j : ℕ) :
      |(1 / (n : ℝ)) * s (v - a (j + 1)) -
        ∫ y in a j..a (j + 1), s (v - y)| ≤ 2 * Real.pi / (n : ℝ) ^ 2 := by
    have heq : (1 / (n : ℝ)) * s (v - a (j + 1)) =
        ∫ _y in a j..a (j + 1), s (v - a (j + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]
    rw [heq, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable _ _)]
    calc
      _ ≤ ∫ _y in a j..a (j + 1), 2 * Real.pi / (n : ℝ) :=
        integral_abs_bound (hab j) (intervalIntegrable_const.sub (hf.intervalIntegrable _ _))
          intervalIntegrable_const (fun y hy => by
            have he : v - a (j + 1) - (v - y) = y - a (j + 1) := by ring
            refine (s_lipschitz _ _).trans ?_
            rw [he, abs_of_nonpos (sub_nonpos.mpr hy.2), div_eq_mul_one_div]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [hy.1, hwidth j])
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]; ring
  rw [Gn, sum_Ioc_as_range, Finset.mul_sum, hG, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (2 * n),
        |(1 / (n : ℝ)) * s (v - a (j + 1)) - ∫ y in a j..a (j + 1), s (v - y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * n), 2 * Real.pi / (n : ℝ) ^ 2 :=
      Finset.sum_le_sum fun j _ => hcell j
    _ = _ := by simp; field_simp; norm_num

private theorem excess_far {n m d : ℕ} (hn : 3 ≤ n) (hd : 0 < d)
    (hout : m ∉ squareWindow n)
    (hfar : ∀ r ∈ Finset.Ioc 0 (2 * n),
      (d : ℝ) * n ≤ |(m : ℝ) - (n : ℝ) ^ 2 - (r : ℝ)|) :
    discreteExcess n m ≤ 1 / (Real.pi * (d : ℝ) ^ 2) := by
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hd₀ : (d : ℝ) ≠ 0 := by positivity
  have hb := Gn_far_real (n := n) hn ((m : ℝ) - (n : ℝ) ^ 2) ((d : ℝ) * n)
    (by positivity) hfar
  have hcancel : (n : ℝ) ^ 2 / (Real.pi * ((d : ℝ) * n) ^ 2) =
      1 / (Real.pi * (d : ℝ) ^ 2) := by
    field_simp
  rw [discreteExcess, ite_eq_right hout, sub_zero, max_le_iff]
  exact ⟨by positivity, (le_abs_self _).trans (hb.trans_eq hcancel)⟩

private theorem excess_nonneg (n m : ℕ) : 0 ≤ discreteExcess n m := le_max_left _ _

private theorem weighted_bound {S : Finset ℕ} {f : ℕ → ℝ} {B C : ℝ}
    (hB : 0 ≤ B) (hf : ∀ m ∈ S, f m ≤ B)
    (hw : ∑ m ∈ S, circleWeight m ≤ C) :
    ∑ m ∈ S, circleWeight m * f m ≤ C * B := by
  calc
    _ ≤ ∑ m ∈ S, circleWeight m * B :=
      Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hf m hm) (circleWeight_nonneg m)
    _ = (∑ m ∈ S, circleWeight m) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hw hB

private theorem reciprocal_square_le (x : ℝ) (hx : 1 < x) :
    1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hx₀ : 0 < x := by linarith
  have hxm : 0 < x - 1 := by linarith
  calc
    _ ≤ 1 / (x * (x - 1)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith) hx₀.le
    _ = _ := by field_simp; ring

private theorem tail_block_le {n a d : ℕ} (hn : 3 ≤ n) (hd : 4000 ≤ d)
    (hweight : ∑ m ∈ Finset.Ioc a (a + n), circleWeight m ≤ 5 * (n : ℝ))
    (hout : ∀ m ∈ Finset.Ioc a (a + n), m ∉ squareWindow n)
    (hfar : ∀ m ∈ Finset.Ioc a (a + n), ∀ r ∈ Finset.Ioc 0 (2 * n),
      (d : ℝ) * n ≤ |(m : ℝ) - (n : ℝ) ^ 2 - (r : ℝ)|) :
    ∑ m ∈ Finset.Ioc a (a + n), circleWeight m * discreteExcess n m ≤
      (5 * (n : ℝ) / Real.pi) * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  calc
    _ ≤ (5 * (n : ℝ)) * (1 / (Real.pi * (d : ℝ) ^ 2)) :=
      weighted_bound (by positivity)
        (fun m hm => excess_far hn (by omega : 0 < d) (hout m hm) (hfar m hm)) hweight
    _ = (5 * (n : ℝ) / Real.pi) * (1 / (d : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_square_le _ hd') (by positivity)

private theorem unit_blocks_mass {n a q : ℕ} (hab : a + q * n ≤ 2 * n ^ 2)
    (hunit : ∀ X ≤ 2 * n ^ 2, ∑ m ∈ Finset.Ioc X (X + n), circleWeight m ≤ 5 * (n : ℝ)) :
    ∑ m ∈ Finset.Ioc a (a + q * n), circleWeight m ≤ (q : ℝ) * (5 * (n : ℝ)) := by
  let p := fun j : ℕ => a + j * n
  have hp : Monotone p := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right n h) a
  have hpstep (j : ℕ) : p (j + 1) = p j + n := by simp [p, add_mul, add_assoc]
  have hstart : p 0 = a := by simp [p]
  rw [show (∑ m ∈ Finset.Ioc a (a + q * n), circleWeight m) =
    ∑ m ∈ Finset.Ioc (p 0) (p q), circleWeight m by rw [hstart] ]
  rw [sum_interval_blocks _ p hp]
  calc
    _ ≤ ∑ _j ∈ Finset.range q, 5 * (n : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [hpstep]
      exact hunit (p j) ((hp (Finset.mem_range.mp hj).le).trans hab)
    _ = _ := by simp

private theorem left_tail_le {n : ℕ} (hn : 4002 ≤ n)
    (hunit : ∀ X ≤ 2 * n ^ 2, ∑ m ∈ Finset.Ioc X (X + n), circleWeight m ≤ 5 * (n : ℝ)) :
    ∑ m ∈ Finset.Ioc 0 ((n - 4000) * n), circleWeight m * discreteExcess n m ≤
      5 * (n : ℝ) / Real.pi / 3999 := by
  let p := fun j : ℕ => j * n
  let P := fun j : ℕ => 1 / ((n : ℝ) - (j : ℝ) - 1)
  let q := n - 4000
  have hp : Monotone p := fun _ _ h => Nat.mul_le_mul_right n h
  have hpstep (j : ℕ) : p (j + 1) = p j + n := by simp [p, add_mul]
  have htop : p q ≤ n ^ 2 := by
    simpa [p, q, pow_two] using Nat.mul_le_mul_right n (Nat.sub_le n 4000)
  have hstart : p 0 = 0 := by simp [p]
  rw [show (∑ m ∈ Finset.Ioc 0 ((n - 4000) * n), circleWeight m * discreteExcess n m) =
    ∑ m ∈ Finset.Ioc (p 0) (p q), circleWeight m * discreteExcess n m by rw [hstart] ]
  rw [sum_interval_blocks _ p hp]
  calc
    _ ≤ ∑ j ∈ Finset.range q, (5 * (n : ℝ) / Real.pi) * (P (j + 1) - P j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      let d : ℕ := n - (j + 1)
      have hd : 4000 ≤ d := by dsimp [d, q] at *; omega
      have hcast : (d : ℝ) = (n : ℝ) - ((j : ℝ) + 1) := by
        have h : j + 1 ≤ n := by dsimp [q] at hj'; omega
        simp [d, Nat.cast_sub h]
      have hdiff : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = P (j + 1) - P j := by
        simp only [P, hcast, Nat.cast_add, Nat.cast_one]
        ring
      rw [hpstep, ← hdiff]
      apply tail_block_le (by omega : 3 ≤ n) hd
      · exact hunit (p j) ((hp hj'.le).trans (htop.trans (by omega)))
      · intro m hm hmem
        have hm' := (Finset.mem_Ioc.mp hm).2
        have hw := (Finset.mem_Ioc.mp hmem).1
        rw [← hpstep] at hm'
        exact (not_lt_of_ge (hm'.trans ((hp (by omega : j + 1 ≤ q)).trans htop))) hw
      · intro m hm r _
        have hm' := (Finset.mem_Ioc.mp hm).2
        rw [← hpstep] at hm'
        have hmr : (m : ℝ) ≤ ((j : ℝ) + 1) * n := by
          simpa only [p, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
            (Nat.cast_le (α := ℝ)).mpr hm'
        refine (show (d : ℝ) * n ≤ -((m : ℝ) - (n : ℝ) ^ 2 - (r : ℝ)) by
          rw [hcast]
          nlinarith only [hmr, Nat.cast_nonneg (α := ℝ) r]).trans (neg_le_abs _)
    _ = (5 * (n : ℝ) / Real.pi) * (P q - P 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ (5 * (n : ℝ) / Real.pi) * (1 / 3999) := by
      have hq : (q : ℝ) = (n : ℝ) - 4000 := by
        change ((n - 4000 : ℕ) : ℝ) = _
        rw [Nat.cast_sub (by omega : 4000 ≤ n)]
        norm_num
      have he : P q = 1 / 3999 := by
        dsimp only [P]
        rw [hq, show (n : ℝ) - ((n : ℝ) - 4000) - 1 = 3999 by ring]
      have hn' : (4002 : ℝ) ≤ n := by exact_mod_cast hn
      have hP : 0 ≤ P 0 := by
        simp only [P, Nat.cast_zero, sub_zero]
        exact one_div_nonneg.mpr (by linarith only [hn'])
      rw [he]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hP) (by positivity)
    _ = _ := by ring

private theorem right_tail_le {n : ℕ} (hn : 4002 ≤ n)
    (hunit : ∀ X ≤ 2 * n ^ 2, ∑ m ∈ Finset.Ioc X (X + n), circleWeight m ≤ 5 * (n : ℝ)) :
    ∑ m ∈ Finset.Ioc ((n + 4002) * n) (2 * n ^ 2), circleWeight m * discreteExcess n m ≤
      5 * (n : ℝ) / Real.pi / 3999 := by
  let p := fun j : ℕ => (n + 4002 + j) * n
  let P := fun j : ℕ => -(1 / (3999 + (j : ℝ)))
  let q := n - 4002
  have hp : Monotone p := fun _ _ h => Nat.mul_le_mul_right n (Nat.add_le_add_left h _)
  have hpstep (j : ℕ) : p (j + 1) = p j + n := by simp [p, ← add_assoc, add_mul]
  have htop : p q = 2 * n ^ 2 := by
    dsimp [p, q]
    rw [show n + 4002 + (n - 4002) = n + n by omega]
    ring
  change (∑ m ∈ Finset.Ioc (p 0) (2 * n ^ 2), circleWeight m * discreteExcess n m) ≤ _
  rw [← htop, sum_interval_blocks _ p hp]
  calc
    _ ≤ ∑ j ∈ Finset.range q, (5 * (n : ℝ) / Real.pi) * (P (j + 1) - P j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      let d : ℕ := 4000 + j
      have hdiff : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = P (j + 1) - P j := by
        simp only [P, d, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring_nf
      rw [hpstep, ← hdiff]
      apply tail_block_le (by omega : 3 ≤ n) (by dsimp [d]; omega)
      · exact hunit (p j) ((hp hj'.le).trans htop.le)
      · intro m hm hmem
        have hm' := (Finset.mem_Ioc.mp hm).1
        have hw := (Finset.mem_Ioc.mp hmem).2
        have hbase : n ^ 2 + 2 * n ≤ p j := by
          simp only [p, add_mul, pow_two]
          nlinarith only [Nat.zero_le (j * n)]
        exact (not_lt_of_ge (hw.trans hbase)) hm'
      · intro m hm r hr
        have hm' := (Finset.mem_Ioc.mp hm).1
        have hmr : ((n : ℝ) + 4002 + (j : ℝ)) * n ≤ m := by
          simpa only [p, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
            (Nat.cast_le (α := ℝ)).mpr hm'.le
        have hrr : (r : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast (Finset.mem_Ioc.mp hr).2
        refine (show (d : ℝ) * n ≤ (m : ℝ) - (n : ℝ) ^ 2 - (r : ℝ) by
          push_cast [d]
          nlinarith only [hmr, hrr]).trans (le_abs_self _)
    _ = (5 * (n : ℝ) / Real.pi) * (P q - P 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ (5 * (n : ℝ) / Real.pi) * (1 / 3999) := by
      have hP : P q ≤ 0 := neg_nonpos.mpr (by positivity)
      rw [show P 0 = (-(1 / 3999) : ℝ) by norm_num [P] ]
      exact mul_le_mul_of_nonneg_left (by linarith only [hP]) (by positivity)
    _ = _ := by ring

private noncomputable def circleExcess (c v : ℝ) : ℝ := max 0 (G v - c)

private theorem circleExcess_cont (c : ℝ) : Continuous (circleExcess c) :=
  continuous_const.max ((S_continuous.sub (S_continuous.comp (by fun_prop))).sub continuous_const)

private theorem circleExcess_nonneg (c v : ℝ) : 0 ≤ circleExcess c v := le_max_left _ _

private theorem circleExcess_le_four {c : ℝ} (hc : 0 ≤ c) (v : ℝ) : circleExcess c v ≤ 4 := by
  apply max_le (by norm_num)
  linarith [(le_abs_self (G v)).trans (G_abs_le v)]

private theorem circleExcess_lipschitz (c x y : ℝ) :
    |circleExcess c x - circleExcess c y| ≤ 4 * |x - y| := by
  have h := abs_max_sub_max_le_abs (G x - c) (G y - c) 0
  rw [max_comm (G x - c) 0, max_comm (G y - c) 0, sub_sub_sub_cancel_right] at h
  exact h.trans (G_lipschitz x y)

private theorem discreteExcess_le {n m : ℕ} (hn : 0 < n) (c : ℝ)
    (hc : (if m ∈ squareWindow n then (1 : ℝ) else 0) = c) :
    discreteExcess n m ≤ circleExcess c (circleCoordinate n m) + 4 * Real.pi / (n : ℝ) := by
  rw [discreteExcess, hc]
  have h := abs_max_sub_max_le_abs (Gn n (circleCoordinate n m) - c)
    (G (circleCoordinate n m) - c) 0
  rw [max_comm _ 0, max_comm _ 0, sub_sub_sub_cancel_right] at h
  unfold circleExcess
  linarith only [(le_abs_self _).trans (h.trans (Gn_sub_G_le hn (circleCoordinate n m)))]

private theorem coordinate_mono {n : ℕ} (_hn : 0 < n) : Monotone (circleCoordinate n) := by
  intro a b hab
  exact div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hab) _)
    (Nat.cast_nonneg n)

private theorem coordinate_block_width (n a y j : ℕ) :
    circleCoordinate n (a + (j + 1) * y) - circleCoordinate n (a + j * y) =
      (y : ℝ) / n := by
  unfold circleCoordinate
  push_cast
  ring

private theorem excess_cell_bound {c a b z δ : ℝ} (hz : z ∈ Set.Icc a b)
    (hab : a < b) (hδ : b - a ≤ δ) :
    circleExcess c z ≤ (∫ v in a..b, circleExcess c v) / (b - a) + 4 * δ := by
  have hw := sub_pos.mpr hab
  have hm : (circleExcess c z - 4 * δ) * (b - a) ≤ ∫ v in a..b, circleExcess c v := by
    have hpoint (v : ℝ) (hv : v ∈ Set.Icc a b) : circleExcess c z - 4 * δ ≤ circleExcess c v := by
      have hx : |z - v| ≤ δ := abs_le.mpr (by
        constructor <;> linarith only [hz.1, hz.2, hv.1, hv.2, hδ])
      have hh := (le_abs_self (circleExcess c z - circleExcess c v)).trans
        ((circleExcess_lipschitz c z v).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
      linarith only [hh]
    have h := intervalIntegral.integral_mono_on (μ := volume) hab.le intervalIntegrable_const
      ((circleExcess_cont c).intervalIntegrable a b) hpoint
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  linarith only [(le_div_iff₀ hw).mpr hm]

private theorem short_segment_le {n a b y : ℕ} (hn : 0 < n) (hy : 0 < y)
    (hab : a ≤ b) (hcap : b ≤ 2 * n ^ 2) {c δ ε : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hmesh : (y : ℝ) / n ≤ δ) (hround : δ ≤ (1 + ε) * ((y : ℝ) / n))
    (hshort : ∀ X ≤ 2 * n ^ 2, ∑ m ∈ Finset.Ioc X (X + y), circleWeight m ≤
      (4 + ε) * δ * (n : ℝ)) :
    ∑ m ∈ Finset.Ioc a b, circleWeight m * circleExcess c (circleCoordinate n m) ≤
      (4 + ε) * (1 + ε) * (n : ℝ) *
        (∫ v in circleCoordinate n a..circleCoordinate n b, circleExcess c v) +
      (4 + ε) * 4 * δ * (2 * ((b : ℝ) - a) + (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let q := (b - a) / y
  let p := fun j : ℕ => a + j * y
  let x := fun j => circleCoordinate n (p j)
  let φ := circleExcess c
  let ℓ := (y : ℝ) / (n : ℝ)
  let B := (4 + ε) * δ * (n : ℝ)
  let K := (4 + ε) * (1 + ε) * (n : ℝ)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp : Monotone p := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right y h) a
  have hx : Monotone x := (coordinate_mono hn).comp hp
  have hpstep (j : ℕ) : p (j + 1) = p j + y := by simp [p, add_mul, add_assoc]
  have hxstep (j : ℕ) : x (j + 1) - x j = ℓ := coordinate_block_width n a y j
  have hqy : q * y ≤ b - a := Nat.div_mul_le_self _ _
  have hpzero : p 0 = a := by simp [p]
  have hpq : p q ≤ b := by dsimp [p]; omega
  have hrem : b ≤ p q + y := by
    have hdecomp := Nat.div_add_mod (b - a) y
    rw [Nat.mul_comm y] at hdecomp
    change q * y + Nat.mod (b - a) y = b - a at hdecomp
    have hr : Nat.mod (b - a) y < y := Nat.mod_lt (b - a) hy
    dsimp only [p]
    omega
  have hcoef : B / ℓ ≤ K := by
    apply (div_le_iff₀ hℓ).mpr
    calc
      B ≤ ((4 + ε) * (n : ℝ)) * ((1 + ε) * ℓ) := by
        convert mul_le_mul_of_nonneg_left hround (show 0 ≤ (4 + ε) * (n : ℝ) by positivity) using 1
        dsimp [B]
        ring
      _ = K * ℓ := by dsimp [K]; ring
  have hcell (j : ℕ) (hj : j < q) :
      ∑ m ∈ Finset.Ioc (p j) (p (j + 1)), circleWeight m * φ (circleCoordinate n m) ≤
        K * (∫ v in x j..x (j + 1), φ v) + B * (4 * δ) := by
    let J := ∫ v in x j..x (j + 1), φ v
    have hJ : 0 ≤ J := intervalIntegral.integral_nonneg (hx (Nat.le_succ j))
      (fun v _ => circleExcess_nonneg c v)
    have hφ : ∀ m ∈ Finset.Ioc (p j) (p (j + 1)), φ (circleCoordinate n m) ≤ J / ℓ + 4 * δ := by
      intro m hm
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ioc.mp hm
      have hb : x j < x (j + 1) := sub_pos.mp ((hxstep j).symm ▸ hℓ)
      have hz : circleCoordinate n m ∈ Set.Icc (x j) (x (j + 1)) :=
        ⟨coordinate_mono hn hm₁.le, coordinate_mono hn hm₂⟩
      have hh := excess_cell_bound (c := c) hz hb ((hxstep j).trans_le hmesh)
      rw [hxstep j] at hh
      exact hh
    have hmass : ∑ m ∈ Finset.Ioc (p j) (p (j + 1)), circleWeight m ≤ B := by
      rw [hpstep]
      exact hshort (p j) (((hp hj.le).trans hpq).trans hcap)
    calc
      _ ≤ B * (J / ℓ + 4 * δ) := weighted_bound (by positivity) hφ hmass
      _ = (B / ℓ) * J + B * (4 * δ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcoef hJ) le_rfl
  have hfull :
      ∑ m ∈ Finset.Ioc a (p q), circleWeight m * φ (circleCoordinate n m) ≤
        K * (∫ v in circleCoordinate n a..circleCoordinate n b, φ v) +
        (q : ℝ) * (B * (4 * δ)) := by
    rw [show (∑ m ∈ Finset.Ioc a (p q), circleWeight m * φ (circleCoordinate n m)) =
      ∑ m ∈ Finset.Ioc (p 0) (p q), circleWeight m * φ (circleCoordinate n m) by rw [hpzero] ]
    rw [sum_interval_blocks _ p hp]
    calc
      _ ≤ ∑ j ∈ Finset.range q, (K * (∫ v in x j..x (j + 1), φ v) + B * (4 * δ)) :=
        Finset.sum_le_sum fun j hj => hcell j (Finset.mem_range.mp hj)
      _ = K * (∫ v in x 0..x q, φ v) + (q : ℝ) * (B * (4 * δ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          intervalIntegral.sum_integral_adjacent_intervals
            (fun _ _ => (circleExcess_cont c).intervalIntegrable _ _)]
        simp [φ]
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        apply mul_le_mul_of_nonneg_left _ hK
        have hxzero : circleCoordinate n a ≤ x 0 := by
          change circleCoordinate n a ≤ circleCoordinate n (p 0)
          rw [hpzero]
        exact intervalIntegral.integral_mono_interval hxzero (hx (Nat.zero_le q))
          (coordinate_mono hn hpq) (Filter.Eventually.of_forall (circleExcess_nonneg c))
          ((circleExcess_cont c).intervalIntegrable _ _)
  have hlast :
      ∑ m ∈ Finset.Ioc (p q) b, circleWeight m * φ (circleCoordinate n m) ≤ B * 4 := by
    apply weighted_bound (by norm_num) (fun m _ => circleExcess_le_four hc _)
    calc
      _ ≤ ∑ m ∈ Finset.Ioc (p q) (p q + y), circleWeight m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hrem)
          fun m _ _ => circleWeight_nonneg m
      _ ≤ B := hshort (p q) (hpq.trans hcap)
  have hqδ : (q : ℝ) * δ * n ≤ 2 * ((b : ℝ) - a) := by
    have hqy' : (q : ℝ) * y ≤ (b : ℝ) - a := by exact_mod_cast hqy
    have hδ' : δ * (n : ℝ) ≤ 2 * (y : ℝ) := by
      have hh : δ ≤ ((1 + ε) * (y : ℝ)) / n := by
        rw [mul_div_assoc]
        exact hround
      exact ((le_div_iff₀ hn').mp hh).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg y))
    calc
      _ = (q : ℝ) * (δ * n) := by ring
      _ ≤ (q : ℝ) * (2 * (y : ℝ)) := mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg q)
      _ = 2 * ((q : ℝ) * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqy' (by norm_num)
  have hbudget : (q : ℝ) * (B * (4 * δ)) + B * 4 ≤
      (4 + ε) * 4 * δ * (2 * ((b : ℝ) - a) + (n : ℝ)) := by
    calc
      _ = ((4 + ε) * 4 * δ) * ((q : ℝ) * δ * (n : ℝ) + (n : ℝ)) := by
        dsimp [B]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hqδ le_rfl) (by positivity)
  have hpa : a ≤ p q := by simpa only [hpzero] using hp (Nat.zero_le q)
  rw [← Finset.sum_Ioc_consecutive _ hpa hpq]
  exact (add_le_add hfull hlast).trans (by
    dsimp only [K]
    linarith only [hbudget])

private theorem middle_integrals_le :
    (∫ v in (-4000 : ℝ)..(0 : ℝ), circleExcess 0 v) +
      (∫ v in (0 : ℝ)..2, circleExcess 1 v) +
      (∫ v in (2 : ℝ)..4002, circleExcess 0 v) ≤ (2494 / 10000 : ℝ) := by
  let f (v : ℝ) := max 0 (G v - if (0 < v ∧ v < 2) then 1 else 0)
  have h₀ : f =ᵐ[volume.restrict (Ι (-4002 : ℝ) 0)] circleExcess 0 := by
    rw [uIoc_of_le (by norm_num : (-4002 : ℝ) ≤ 0)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    simp [f, circleExcess, not_lt.mpr hv.2]
  have h₁ : f =ᵐ[volume.restrict (Ι (0 : ℝ) 2)] circleExcess 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (2 : ℝ))] with v hv hne
    simp [f, circleExcess, hv.1, lt_of_le_of_ne hv.2 hne]
  have h₂ : f =ᵐ[volume.restrict (Ι (2 : ℝ) 4002)] circleExcess 0 := by
    rw [uIoc_of_le (by norm_num : (2 : ℝ) ≤ 4002)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    simp [f, circleExcess, not_lt.mpr hv.1.le]
  have hi₀ := (intervalIntegrable_congr_ae h₀).mpr ((circleExcess_cont 0).intervalIntegrable _ _)
  have hi₁ := (intervalIntegrable_congr_ae h₁).mpr ((circleExcess_cont 1).intervalIntegrable _ _)
  have hi₂ := (intervalIntegrable_congr_ae h₂).mpr ((circleExcess_cont 0).intervalIntegrable _ _)
  have h := overshoot_total_le 4002 (by norm_num)
  change (∫ v in (-4002 : ℝ)..4002, f v) ≤ _ at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi₀.trans hi₁) hi₂,
    ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
    intervalIntegral.integral_congr_ae_restrict h₀,
    intervalIntegral.integral_congr_ae_restrict h₁,
    intervalIntegral.integral_congr_ae_restrict h₂] at h
  have hl : (∫ v in (-4000 : ℝ)..(0 : ℝ), circleExcess 0 v) ≤
      ∫ v in (-4002 : ℝ)..(0 : ℝ), circleExcess 0 v :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl
      (Filter.Eventually.of_forall (circleExcess_nonneg 0)) ((circleExcess_cont 0).intervalIntegrable _ _)
  linarith only [h, hl]

private def middleLeft (n : ℕ) : ℕ := (n - 4000) * n

private def middleRight (n : ℕ) : ℕ := (n + 4002) * n

private theorem middle_endpoints {n : ℕ} (hn : 4002 ≤ n) :
    middleLeft n ≤ n ^ 2 ∧ n ^ 2 + 2 * n ≤ middleRight n ∧ middleRight n ≤ 2 * n ^ 2 := by
  constructor
  · simpa [middleLeft, pow_two] using Nat.mul_le_mul_right n (Nat.sub_le n 4000)
  constructor
  · simpa [middleRight, add_mul, pow_two] using Nat.mul_le_mul_right n
      (show n + 2 ≤ n + 4002 by omega)
  · simpa [middleRight, add_mul, pow_two, two_mul] using Nat.mul_le_mul_right n
      (show n + 4002 ≤ n + n by omega)

private theorem middle_length {n : ℕ} (hn : 4002 ≤ n) :
    middleLeft n + 8002 * n = middleRight n := by
  unfold middleLeft middleRight
  rw [← add_mul, show n - 4000 + 8002 = n + 4002 by omega]

private theorem middle_coordinates {n : ℕ} (hn : 4002 ≤ n) :
    circleCoordinate n (middleLeft n) = -4000 ∧ circleCoordinate n (n ^ 2) = 0 ∧
    circleCoordinate n (n ^ 2 + 2 * n) = 2 ∧ circleCoordinate n (middleRight n) = 4002 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold circleCoordinate middleLeft middleRight
  push_cast [Nat.cast_sub (by omega : 4000 ≤ n)]
  refine ⟨(div_eq_iff hn'.ne').mpr (by ring), by simp, (div_eq_iff hn'.ne').mpr (by ring),
    (div_eq_iff hn'.ne').mpr (by ring)⟩

private noncomputable def continuousExcess (n m : ℕ) : ℝ :=
  circleExcess (if m ∈ squareWindow n then 1 else 0) (circleCoordinate n m)

private theorem middle_discrete_error {n : ℕ} (hn : 100000000000000 ≤ n)
    (hunit : ∀ X ≤ 2 * n ^ 2, ∑ m ∈ Finset.Ioc X (X + n), circleWeight m ≤ 5 * (n : ℝ)) :
    ∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n), circleWeight m * discreteExcess n m ≤
      (∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n), circleWeight m * continuousExcess n m) +
        (1 / 10000 : ℝ) * (n : ℝ) := by
  have hn' : (100000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hN : 4002 ≤ n := by omega
  have hmass :
      ∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n), circleWeight m ≤ 8002 * (5 * (n : ℝ)) := by
    rw [← middle_length hN]
    exact unit_blocks_mass ((middle_length hN).trans_le (middle_endpoints hN).2.2) hunit
  calc
    _ ≤ ∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n),
        circleWeight m * (continuousExcess n m + 4 * Real.pi / (n : ℝ)) :=
      Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left (discreteExcess_le (by omega) _ rfl) (circleWeight_nonneg m)
    _ = (∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n), circleWeight m * continuousExcess n m) +
        (∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n), circleWeight m) *
          (4 * Real.pi / (n : ℝ)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (8002 * (5 * (n : ℝ))) * (4 * Real.pi / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = 160040 * Real.pi := by field_simp; ring
        _ ≤ _ := by linarith only [Real.pi_lt_four, hn']

private theorem middle_continuous_le {n y : ℕ} (hn : 4002 ≤ n) (hy : 0 < y)
    (hmesh : (y : ℝ) / n ≤ (1 / 1000000000 : ℝ))
    (hround : (1 / 1000000000 : ℝ) ≤ (1 + 1 / 10000) * ((y : ℝ) / n))
    (hshort : ∀ X ≤ 2 * n ^ 2, ∑ m ∈ Finset.Ioc X (X + y), circleWeight m ≤
      (4 + 1 / 10000 : ℝ) * (1 / 1000000000) * (n : ℝ)) :
    ∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n), circleWeight m * continuousExcess n m ≤
      (998 / 1000 : ℝ) * (n : ℝ) := by
  obtain ⟨ha, hd, hcap⟩ := middle_endpoints hn
  obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ := middle_coordinates hn
  let A := middleLeft n
  let B := n ^ 2
  let C := n ^ 2 + 2 * n
  let D := middleRight n
  have hAB : A ≤ B := ha
  have hBC : B ≤ C := by dsimp [B, C]; omega
  have hCD : C ≤ D := hd
  have hn₀ : 0 < n := by omega
  have hleft : (∑ m ∈ Finset.Ioc A B, circleWeight m * continuousExcess n m) =
      ∑ m ∈ Finset.Ioc A B, circleWeight m * circleExcess 0 (circleCoordinate n m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hnot : m ∉ squareWindow n := fun hh =>
      (not_lt_of_ge (Finset.mem_Ioc.mp hm).2) (Finset.mem_Ioc.mp hh).1
    simp [continuousExcess, hnot]
  have hmid : (∑ m ∈ Finset.Ioc B C, circleWeight m * continuousExcess n m) =
      ∑ m ∈ Finset.Ioc B C, circleWeight m * circleExcess 1 (circleCoordinate n m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hh : m ∈ squareWindow n := hm
    simp [continuousExcess, hh]
  have hright : (∑ m ∈ Finset.Ioc C D, circleWeight m * continuousExcess n m) =
      ∑ m ∈ Finset.Ioc C D, circleWeight m * circleExcess 0 (circleCoordinate n m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hnot : m ∉ squareWindow n := fun hh =>
      (not_lt_of_ge (Finset.mem_Ioc.mp hh).2) (Finset.mem_Ioc.mp hm).1
    simp [continuousExcess, hnot]
  have hxA : circleCoordinate n A = -4000 := hx₀
  have hxB : circleCoordinate n B = 0 := hx₁
  have hxC : circleCoordinate n C = 2 := hx₂
  have hxD : circleCoordinate n D = 4002 := hx₃
  have h₁ := short_segment_le hn₀ hy hAB (hBC.trans (hCD.trans hcap)) (c := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmesh hround hshort
  have h₂ := short_segment_le hn₀ hy hBC (hCD.trans hcap) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmesh hround hshort
  have h₃ := short_segment_le hn₀ hy hCD hcap (c := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmesh hround hshort
  rw [hxA, hxB] at h₁
  rw [hxB, hxC] at h₂
  rw [hxC, hxD] at h₃
  let K := (4 + 1 / 10000 : ℝ) * (1 + 1 / 10000) * (n : ℝ)
  let E := (4 + 1 / 10000 : ℝ) * 4 * (1 / 1000000000)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hwidth : (A : ℝ) + 8002 * (n : ℝ) = (D : ℝ) := by exact_mod_cast middle_length hn
  change (∑ m ∈ Finset.Ioc A D, _) ≤ _
  rw [← Finset.sum_Ioc_consecutive _ (hAB.trans hBC) hCD,
    ← Finset.sum_Ioc_consecutive _ hAB hBC, hleft, hmid, hright]
  calc
    _ ≤ K * ((∫ v in (-4000 : ℝ)..(0 : ℝ), circleExcess 0 v) +
          (∫ v in (0 : ℝ)..2, circleExcess 1 v) +
          (∫ v in (2 : ℝ)..4002, circleExcess 0 v)) +
        E * (2 * ((D : ℝ) - A) + 3 * (n : ℝ)) := by
      dsimp only [K, E]
      linarith only [h₁, h₂, h₃]
    _ ≤ K * (2494 / 10000) + E * (2 * ((D : ℝ) - A) + 3 * (n : ℝ)) :=
      (add_le_add (mul_le_mul_of_nonneg_left middle_integrals_le hK) le_rfl)
    _ = ((4 + 1 / 10000) * (1 + 1 / 10000) * (2494 / 10000) +
        E * (2 * 8002 + 3)) * (n : ℝ) := by
      rw [show (D : ℝ) - A = 8002 * (n : ℝ) by linarith only [hwidth] ]
      dsimp only [K]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [E]) (Nat.cast_nonneg n)

private theorem eventual_circle_loss :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, -(n : ℝ) ≤
      (∫ t in (-1/2 : ℝ)..(-(1 / (n : ℝ))), circleIntegrand n t) +
      (∫ t in (1 / (n : ℝ))..(1/2 : ℝ), circleIntegrand n t) := by
  obtain ⟨Nu, _, hu⟩ := unit_interval_log_prime_bound
  obtain ⟨Ns, _, hs⟩ := short_interval_log_prime_bound (1 / 1000000000) (by norm_num)
    (1 / 10000) (by norm_num)
  refine ⟨max (max Nu Ns) 100000000000000, by omega, ?_⟩
  intro n hn
  have hnL : 100000000000000 ≤ n := by omega
  have hnA : 4002 ≤ n := by omega
  have hn₃ : 3 ≤ n := by omega
  have hn' : (100000000000000 : ℝ) ≤ n := by exact_mod_cast hnL
  have hn₀ : (0 : ℝ) < n := by linarith
  let δ : ℝ := 1 / 1000000000
  let ε : ℝ := 1 / 10000
  let y := ⌊δ * (n : ℝ)⌋₊
  have hyupper : (y : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by dsimp [δ]; positivity)
  have hylower : δ * (n : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hylarge : (10000 : ℝ) ≤ y := by dsimp [δ] at hylower; linarith only [hylower, hn']
  have hy : 0 < y := by exact_mod_cast (show (0 : ℝ) < y by linarith only [hylarge])
  have hround : δ ≤ (1 + ε) * ((y : ℝ) / n) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hn₀).mpr
    calc
      _ ≤ (y : ℝ) + 1 := hylower.le
      _ ≤ _ := by
        dsimp only [ε]
        nlinarith only [hylarge]
  have hunit (X : ℕ) (hX : X ≤ 2 * n ^ 2) :
      ∑ m ∈ Finset.Ioc X (X + n), circleWeight m ≤ 5 * (n : ℝ) := by
    rw [sum_circleWeight]
    exact hu n (by omega) X hX
  have hshort (X : ℕ) (hX : X ≤ 2 * n ^ 2) :
      ∑ m ∈ Finset.Ioc X (X + y), circleWeight m ≤ (4 + ε) * δ * (n : ℝ) := by
    rw [sum_circleWeight]
    exact hs n (by omega) X hX
  obtain ⟨hA, hD, hcap⟩ := middle_endpoints hnA
  have hL := left_tail_le hnA hunit
  have hR := right_tail_le hnA hunit
  have hM := (middle_discrete_error hnL hunit).trans
    (add_le_add (middle_continuous_le hnA hy ((div_le_iff₀ hn₀).mpr hyupper) hround hshort) le_rfl)
  have htcoef : 10 / Real.pi / 3999 ≤ (1 / 1000 : ℝ) := by
    calc
      _ ≤ (10 / 3 : ℝ) / 3999 := by
        gcongr
        exact Real.pi_gt_three.le
      _ ≤ _ := by norm_num
  have ht : 5 * (n : ℝ) / Real.pi / 3999 + 5 * (n : ℝ) / Real.pi / 3999 ≤
      (1 / 1000 : ℝ) * (n : ℝ) := by
    calc
      _ = (10 / Real.pi / 3999) * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htcoef hn₀.le
  have hAD := hA.trans ((show n ^ 2 ≤ n ^ 2 + 2 * n by omega).trans hD)
  have hsum : ∑ m ∈ Finset.Ioc 0 (2 * n ^ 2), circleWeight m * discreteExcess n m ≤ (n : ℝ) := by
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (middleRight n)) hcap,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (middleLeft n)) hAD]
    change (∑ m ∈ Finset.Ioc 0 ((n - 4000) * n), _) +
      (∑ m ∈ Finset.Ioc (middleLeft n) (middleRight n), _) +
      (∑ m ∈ Finset.Ioc ((n + 4002) * n) (2 * n ^ 2), _) ≤ _
    linarith only [hL, hR, hM, ht, hn₀]
  linarith only [(circle_loss_le_sum hn₃).trans hsum]

end LegendreCirclePeripheral

theorem Conjectures.Legendre.CirclePeripheralLoss : (by
  classical
  exact
    let w : ℕ → ℝ := fun m : ℕ => if m.Prime then Real.log (m : ℝ) else 0
    let F (n : ℕ) (t : ℝ) : ℂ :=
      ∑ m ∈ Finset.Icc 1 (2 * n ^ 2),
        (w m : ℂ) * Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)
    let D (n : ℕ) (t : ℝ) : ℂ :=
      ∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n),
        Complex.exp (((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)
    let f (n : ℕ) (t : ℝ) : ℝ := (F n t * D n t).re
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, -(n : ℝ) ≤ (∫ t in (-1/2 : ℝ)..(-(1 / (n : ℝ))), f n t) + (∫ t in (1 / (n : ℝ))..(1/2 : ℝ), f n t)) := by
  exact LegendreCirclePeripheral.eventual_circle_loss
