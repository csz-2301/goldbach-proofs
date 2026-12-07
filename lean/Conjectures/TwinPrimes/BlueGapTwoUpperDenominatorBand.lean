import Mathlib
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.FrontierSqrtModulusArcBand

section
open Finset
open scoped BigOperators
namespace TwinBandAux

theorem projected_model (z u : ℂ) (hz : z ^ 2 + z + 1 = 0) :
    (u - z * u / 2 - z ^ 2 * u / 2) / 3 = u / 2 := by
  linear_combination (-u/6) * hz

theorem orbit_phase_cancel (z u a : ℂ) (hz : z ^ 3 = 1)
    (hconj : star z = z ^ 2) (hu : star u = u) :
    (u/2*z) * star (u/2*z^2) * (a*z) = u^2/4*a := by
  have hu2 : star (u/2) = u/2 := by
    change (starRingEnd ℂ) (u/2) = u/2
    rw [map_div₀, show (starRingEnd ℂ) u = u from hu]
    rw [map_ofNat]
  simp only [star_mul, star_pow, hconj, hu2]
  linear_combination (u^2*a/4*(z^3+1)) * hz

theorem weighted_sq_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, (w i : ℂ) * f i‖ ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖f i‖ ^ 2 := by
  have h₁ : ‖∑ i ∈ s, (w i : ℂ) * f i‖ ≤ ∑ i ∈ s, w i * ‖f i‖ := by
    apply (norm_sum_le s _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * ‖f i‖)
  have he : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖f i‖) = w i * ‖f i‖ := by
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have he' : ∀ i ∈ s, (Real.sqrt (w i) * ‖f i‖)^2 = w i * ‖f i‖^2 := by
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl he, Finset.sum_congr rfl he',
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))] at h₂
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂

theorem finite_abel (n : ℕ) (w : ℕ → ℂ) (f : ℕ → ℂ) :
    ∑ k ∈ range (n+1), w k * f k =
      (∑ m ∈ range n, (w m-w (m+1)) * ∑ k ∈ range (m+1), f k) +
      w n * ∑ k ∈ range (n+1), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ k ∈ range (n+1), w k * f k) + w (n+1) * f (n+1) := by rw [Finset.sum_range_succ]
      _ = _ := by
        rw [ih]
        have h1 := Finset.sum_range_succ (f := fun m => (w m-w (m+1)) * ∑ k ∈ range (m+1), f k) n
        have h2 := Finset.sum_range_succ (f := f) (n+1)
        rw [h1, h2]
        ring

end TwinBandAux

namespace TwinBandAux
open MeasureTheory

theorem complex_weighted_sq {ι : Type*} (s : Finset ι) (c f : ι → ℂ) :
    ‖∑ i ∈ s, c i * f i‖^2 ≤ (∑ i ∈ s, ‖c i‖) *
      ∑ i ∈ s, ‖c i‖ * ‖f i‖^2 := by
  let g := fun i => if c i = 0 then 0 else c i / (‖c i‖:ℂ) * f i
  have he : ∑ i ∈ s, c i * f i = ∑ i ∈ s, (‖c i‖:ℂ) * g i := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : c i = 0
    · simp [g,h]
    · have hn : (‖c i‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      simp only [g,if_neg h]
      field_simp
  rw [he]
  apply (weighted_sq_bound s (fun i => ‖c i‖) g (fun i _ => norm_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun i _ => norm_nonneg _))
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : c i = 0
  · simp [g,h]
  · simp [g,h,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (c i)), div_self (norm_ne_zero_iff.mpr h)]

theorem integrated_prefix_budget {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ → ℂ) (a b E : ℝ) (hab : a ≤ b)
    (hc : ∀ i ∈ s, Continuous (F i))
    (hE : ∀ i ∈ s, c i ≠ 0 → (∫ t in a..b, ‖F i t‖^2) ≤ E) :
    (∫ t in a..b, ‖∑ i ∈ s, c i * F i t‖^2) ≤
      (∑ i ∈ s, ‖c i‖)^2 * E := by
  let W := ∑ i ∈ s, ‖c i‖
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have h1 : Continuous (fun t => ‖∑ i ∈ s, c i * F i t‖^2) :=
    (continuous_finsetSum s (fun i hi => continuous_const.mul (hc i hi))).norm.pow 2
  have h2 : ∀ i ∈ s, Continuous (fun t => ‖c i‖ * ‖F i t‖^2) :=
    fun i hi => continuous_const.mul ((hc i hi).norm.pow 2)
  have h3 : Continuous (fun t => W * ∑ i ∈ s, ‖c i‖ * ‖F i t‖^2) :=
    continuous_const.mul (continuous_finsetSum s h2)
  calc
    _ ≤ ∫ t in a..b, W * ∑ i ∈ s, ‖c i‖ * ‖F i t‖^2 :=
      intervalIntegral.integral_mono_on hab (h1.intervalIntegrable a b)
        (h3.intervalIntegrable a b) (fun t _ => complex_weighted_sq s c (fun i => F i t))
    _ = W * ∑ i ∈ s, ‖c i‖ * (∫ t in a..b, ‖F i t‖^2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        (fun i hi => (h2 i hi).intervalIntegrable a b)]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ W * ∑ i ∈ s, ‖c i‖ * E := by
      apply mul_le_mul_of_nonneg_left _ hW
      apply Finset.sum_le_sum
      intro i hi
      by_cases hz : c i = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hE i hi hz) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold W; ring

end TwinBandAux

namespace TwinBandAux
open MeasureTheory


theorem integrated_family_prefix_budget {ι κ : Type*} (s : Finset ι) (T : Finset κ)
    (c : ι → ℂ) (F : ι → κ → ℝ → ℂ) (a b E : ℝ) (hab : a ≤ b)
    (hc : ∀ i ∈ s, ∀ j ∈ T, Continuous (F i j))
    (hE : ∀ i ∈ s, c i ≠ 0 →
      (∑ j ∈ T, ∫ t in a..b, ‖F i j t‖^2) ≤ E) :
    (∑ j ∈ T, ∫ t in a..b, ‖∑ i ∈ s, c i * F i j t‖^2) ≤
      (∑ i ∈ s, ‖c i‖)^2 * E := by
  let W := ∑ i ∈ s, ‖c i‖
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hj (j : κ) (hj : j ∈ T) :
      (∫ t in a..b, ‖∑ i ∈ s, c i * F i j t‖^2) ≤
        W * ∑ i ∈ s, ‖c i‖ * (∫ t in a..b, ‖F i j t‖^2) := by
    have h1 : Continuous (fun t => ‖∑ i ∈ s, c i * F i j t‖^2) :=
      (continuous_finsetSum s (fun i hi => continuous_const.mul (hc i hi j hj))).norm.pow 2
    have h2 : ∀ i ∈ s, Continuous (fun t => ‖c i‖ * ‖F i j t‖^2) :=
      fun i hi => continuous_const.mul ((hc i hi j hj).norm.pow 2)
    have h3 : Continuous (fun t => W * ∑ i ∈ s, ‖c i‖ * ‖F i j t‖^2) :=
      continuous_const.mul (continuous_finsetSum s h2)
    calc
      _ ≤ ∫ t in a..b, W * ∑ i ∈ s, ‖c i‖ * ‖F i j t‖^2 :=
        intervalIntegral.integral_mono_on hab (h1.intervalIntegrable a b)
          (h3.intervalIntegrable a b) (fun t _ => complex_weighted_sq s c (fun i => F i j t))
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun i hi => (h2 i hi).intervalIntegrable a b)]
        simp only [intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∑ j ∈ T, W * ∑ i ∈ s, ‖c i‖ * (∫ t in a..b, ‖F i j t‖^2) :=
      Finset.sum_le_sum hj
    _ = W * ∑ i ∈ s, ‖c i‖ * ∑ j ∈ T, ∫ t in a..b, ‖F i j t‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ W * ∑ i ∈ s, ‖c i‖ * E := by
      apply mul_le_mul_of_nonneg_left _ hW
      apply Finset.sum_le_sum
      intro i hi
      by_cases hz : c i = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hE i hi hz) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold W; ring

theorem abel_family_budget {κ : Type*} (T : Finset κ) (n : ℕ)
    (w : ℕ → ℂ) (f : κ → ℕ → ℝ → ℂ) (a b E : ℝ) (hab : a ≤ b)
    (hw : w n = 0)
    (hf : ∀ j ∈ T, ∀ k, Continuous (f j k))
    (hE : ∀ i<n, w i-w (i+1) ≠ 0 →
      (∑ j ∈ T, ∫ t in a..b, ‖∑ k ∈ range (i+1), f j k t‖^2) ≤ E) :
    (∑ j ∈ T, ∫ t in a..b, ‖∑ k ∈ range (n+1), w k * f j k t‖^2) ≤
      (∑ i ∈ range n, ‖w i-w (i+1)‖)^2 * E := by
  have he (j : κ) (t : ℝ) :
      ∑ k ∈ range (n+1), w k * f j k t =
        ∑ i ∈ range n, (w i-w (i+1)) * ∑ k ∈ range (i+1), f j k t := by
    rw [finite_abel,hw,zero_mul,add_zero]
  simp_rw [he]
  apply integrated_family_prefix_budget _ _ _ _ _ _ E hab
  · intro i hi j hj
    exact continuous_finsetSum _ (fun k hk => hf j hj k)
  · intro i hi hn
    exact hE i (mem_range.mp hi) hn

end TwinBandAux
end

section
open MeasureTheory
open scoped ContDiff Convolution

namespace TwinBandSmooth
noncomputable def b (a c t : ℝ) := expNegInvGlue ((t-a)*(c-t))

theorem b_smooth (a c : ℝ) : ContDiff ℝ 1 (b a c) :=
  (expNegInvGlue.contDiff (n := 1)).comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))

theorem b_support (a c : ℝ) (hac : a ≤ c) : HasCompactSupport (b a c) := by
  apply HasCompactSupport.intro (K := Set.Icc a c) isCompact_Icc
  intro t ht
  unfold b
  apply expNegInvGlue.zero_of_nonpos
  simp only [Set.mem_Icc, not_and_or, not_le] at ht
  rcases ht with h | h <;> nlinarith

theorem b_nonneg (a c t : ℝ) : 0 ≤ b a c t := by
  unfold b expNegInvGlue
  split <;> positivity

theorem b_pos {a c t : ℝ} (ha : a < t) (hc : t < c) : 0 < b a c t := by
  unfold b expNegInvGlue
  rw [if_neg (not_le.mpr (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc)))]
  positivity

noncomputable def K (v : ℝ) := ∫ u : ℝ, b (-1/40) (1/40) u * b (-1/40) (1/40) (v-u)

theorem K_smooth : ContDiff ℝ 1 K := by
  let B := b (-1/40) (1/40)
  have hB : ContDiff ℝ 1 B := b_smooth _ _
  have hS : HasCompactSupport B := b_support _ _ (by norm_num)
  have hI : LocallyIntegrable B volume := hB.continuous.locallyIntegrable
  have h := hS.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hB hI
  exact h

theorem K_pos (v : ℝ) (hv : |v| < 1/20) : 0 < K v := by
  unfold K
  let B := b (-1/40) (1/40)
  have hC : Continuous B := (b_smooth _ _).continuous
  have hS : HasCompactSupport B := b_support _ _ (by norm_num)
  have hcont : Continuous (fun u : ℝ => B u * B (v-u)) :=
    hC.mul (hC.comp (continuous_const.sub continuous_id))
  have hsupp : HasCompactSupport (fun u : ℝ => B u * B (v-u)) :=
    hS.mul_right
  apply integral_pos_of_integrable_nonneg_nonzero hcont (hcont.integrable_of_hasCompactSupport hsupp)
    (fun u => mul_nonneg (b_nonneg _ _ _) (b_nonneg _ _ _)) (x := v/2)
  apply ne_of_gt
  have h1 := abs_lt.mp hv
  apply mul_pos <;> apply b_pos <;> linarith

end TwinBandSmooth

namespace TwinBandSmooth
noncomputable def weight (v : ℝ) :=
  b 1 (51/50) v * Real.sqrt (K (2/v-2)/(2*v))

theorem weight_smoothAt (v : ℝ) (hv : v ∈ Set.Icc (1:ℝ) (51/50)) :
    ContDiffAt ℝ 1 weight v := by
  have h0 : 0 < v := by linarith [hv.1]
  have h1 : |2/v-2| < (1:ℝ)/20 := by
    apply abs_lt.mpr
    constructor
    · apply lt_sub_iff_add_lt.mpr
      apply (lt_div_iff₀ h0).mpr
      nlinarith [hv.2]
    · apply sub_lt_iff_lt_add.mpr
      apply (div_lt_iff₀ h0).mpr
      nlinarith [hv.1]
  have h2 : 0 < K (2/v-2)/(2*v) := div_pos (K_pos _ h1) (by positivity)
  have hd : ContDiffAt ℝ 1 (fun t : ℝ => 2/t-2) v :=
    (contDiffAt_const.div contDiffAt_id h0.ne').sub contDiffAt_const
  have hk : ContDiffAt ℝ 1 (fun t : ℝ => K (2/t-2)) v :=
    K_smooth.contDiffAt.comp v hd
  have hq : ContDiffAt ℝ 1 (fun t : ℝ => K (2/t-2)/(2*t)) v :=
    hk.div (contDiffAt_const.mul contDiffAt_id) (by positivity)
  exact (b_smooth 1 (51/50)).contDiffAt.mul
    ((Real.contDiffAt_sqrt h2.ne').comp v hq)

end TwinBandSmooth

namespace TwinBandSmooth

theorem weight_zero_of_outside (v : ℝ) (hv : v ∉ Set.Icc (1:ℝ) (51/50)) :
    weight v = 0 := by
  unfold weight b
  rw [expNegInvGlue.zero_of_nonpos]
  · exact zero_mul _
  · simp only [Set.mem_Icc, not_and_or, not_le] at hv
    rcases hv with h | h <;> nlinarith

theorem weight_global_smooth : ContDiff ℝ 1 weight := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v ∈ Set.Icc (1:ℝ) (51/50)
  · exact weight_smoothAt v hv
  · have hmem : (Set.Icc (1:ℝ) (51/50))ᶜ ∈ nhds v :=
      isClosed_Icc.isOpen_compl.mem_nhds hv
    have he : weight =ᶠ[nhds v] (fun _ : ℝ => (0:ℝ)) :=
      Filter.mem_of_superset hmem (fun x hx => weight_zero_of_outside x hx)
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem weight_deriv_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ v, ‖deriv weight v‖ ≤ L := by
  have hc : Continuous (deriv weight) :=
    weight_global_smooth.continuous_deriv (by norm_num)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1:ℝ) (51/50)) hc.continuousOn
  refine ⟨max 0 C, le_max_left .., fun v => ?_⟩
  by_cases hv : v ∈ Set.Icc (1:ℝ) (51/50)
  · exact (hC v hv).trans (le_max_right ..)
  · have hmem : (Set.Icc (1:ℝ) (51/50))ᶜ ∈ nhds v :=
      isClosed_Icc.isOpen_compl.mem_nhds hv
    have he : weight =ᶠ[nhds v] (fun _ : ℝ => (0:ℝ)) :=
      Filter.mem_of_superset hmem (fun x hx => weight_zero_of_outside x hx)
    rw [he.deriv_eq, deriv_const, norm_zero]
    exact le_max_left .. 

theorem weight_lipschitz : ∃ L : NNReal, LipschitzWith L weight := by
  obtain ⟨C,hC,h⟩ := weight_deriv_bound
  let L : NNReal := ⟨C,hC⟩
  refine ⟨L, ?_⟩
  rw [← lipschitzOnWith_univ]
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
    (fun x _ => weight_global_smooth.differentiable (by norm_num) x)
    (fun x _ => ?_) convex_univ
  exact_mod_cast h x

theorem weight_discrete_variation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 0 < X →
      (∑ k ∈ Finset.range (2*X), |weight ((k:ℝ)/X)-weight ((k+1:ℝ)/X)|) ≤ C := by
  obtain ⟨L,hL⟩ := weight_lipschitz
  refine ⟨2*(L:ℝ), by positivity, fun X hX => ?_⟩
  have hXR : 0 < (X:ℝ) := by exact_mod_cast hX
  calc
    _ ≤ ∑ _k ∈ Finset.range (2*X), (L:ℝ)/X := by
      apply Finset.sum_le_sum
      intro k hk
      have h := hL.dist_le_mul ((k:ℝ)/X) ((k+1:ℝ)/X)
      rw [Real.dist_eq, Real.dist_eq] at h
      have he : (k:ℝ)/X - ((k:ℝ)+1)/X = -(1/(X:ℝ)) := by ring
      rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/X)] at h
      simpa [div_eq_mul_inv, mul_assoc] using h
    _ = 2*(L:ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp

end TwinBandSmooth
end

section
open Finset
namespace BandGeometry


theorem rational_separation (a b q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hab : a*r ≠ b*q) :
    1 / ((q:ℝ)*(r:ℝ)) ≤ |(a:ℝ)/q-(b:ℝ)/r| := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have he : (a:ℝ)/q-(b:ℝ)/r = ((a:ℝ)*r-(b:ℝ)*q)/((q:ℝ)*r) := by
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hq' hr')]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 : a*r+1 ≤ b*q := by omega
    have h2 : (a:ℝ)*r+1 ≤ (b:ℝ)*q := by exact_mod_cast h1
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h1 : b*q+1 ≤ a*r := by omega
    have h2 : (b:ℝ)*q+1 ≤ (a:ℝ)*r := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)]
    linarith


theorem reduced_arcs_disjoint (a b q r U : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hqU : q ≤ U) (hrU : r ≤ U) (L s t : ℝ)
    (hL : 0 ≤ L) (hbudget : 2*L*(U:ℝ)<1)
    (hs : s ≤ L/q) (ht : t ≤ L/r)
    (hneq : a*r ≠ b*q) :
    Disjoint (Set.Icc ((a:ℝ)/q-s) ((a:ℝ)/q+s))
      (Set.Icc ((b:ℝ)/r-t) ((b:ℝ)/r+t)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hqr : 0 < (q:ℝ)*(r:ℝ) := by positivity
  have hx' : |x-(a:ℝ)/q| ≤ s := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : |x-(b:ℝ)/r| ≤ t := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hdist : |(a:ℝ)/q-(b:ℝ)/r| ≤ s+t := by
    have H := abs_add_le ((a:ℝ)/q-x) (x-(b:ℝ)/r)
    rw [show (a:ℝ)/q-x+(x-(b:ℝ)/r) = (a:ℝ)/q-(b:ℝ)/r by ring,
      abs_sub_comm ((a:ℝ)/q) x] at H
    linarith
  have hsum : L/(q:ℝ)+L/(r:ℝ) < 1/((q:ℝ)*r) := by
    rw [show L/(q:ℝ)+L/(r:ℝ) = (L*((q:ℝ)+r))/((q:ℝ)*r) by field_simp; ring]
    apply div_lt_div_of_pos_right _ hqr
    have h1 : (q:ℝ) ≤ U := by exact_mod_cast hqU
    have h2 : (r:ℝ) ≤ U := by exact_mod_cast hrU
    nlinarith only [mul_le_mul_of_nonneg_left h1 hL,mul_le_mul_of_nonneg_left h2 hL,hbudget]
  linarith [rational_separation a b q r hq hr hneq]


theorem arc_interior (a q : ℕ) (ha : 0 < a) (haq : a < q)
    (w : ℝ) (hw : w < 1/(q:ℝ)) :
    Set.Icc ((a:ℝ)/q-w) ((a:ℝ)/q+w) ⊆ Set.Ioo 0 1 := by
  intro x hx
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a:ℝ)+1 ≤ q := by exact_mod_cast haq
  have h3 := div_le_div_of_nonneg_right h1 hq.le
  have h4 : (a:ℝ)/q+1/q ≤ 1 := by
    rw [← add_div]
    exact (div_le_one hq).mpr h2
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
end BandGeometry

namespace BandGeometry

theorem shifted_coprime_not_three (a r j : ℕ) (ha : a.Coprime r)
    (hr : (3 : ℕ).Coprime r) (hj : 0<j) (hj3 : j<3) :
    (3*a+j*r).Coprime (3*r) := by
  rw [Nat.coprime_mul_iff_right]
  constructor
  · rw [Nat.add_comm, Nat.coprime_add_mul_left_left]
    apply Nat.Coprime.mul_left
    · interval_cases j <;> decide
    · exact hr.symm
  · rw [show j*r=r*j by ring, Nat.coprime_add_mul_left_left]
    exact hr.mul_left ha

theorem shifted_coprime_factor (a r j : ℕ) (ha : a.Coprime (3*r)) :
    (a+j*r).Coprime r := by
  rw [show j*r=r*j by ring, Nat.coprime_add_mul_left_left]
  exact (Nat.coprime_mul_iff_right.mp ha).2

theorem shifted_coprime_nine (a r j : ℕ) (ha : a.Coprime (3*r))
    (hr : 3 ∣ r) : (a+j*r).Coprime (3*r) := by
  rw [Nat.coprime_mul_iff_right]
  refine ⟨?_,shifted_coprime_factor a r j ha⟩
  obtain ⟨k,rfl⟩ := hr
  rw [show j*(3*k)=3*(j*k) by ring, Nat.coprime_add_mul_left_left]
  exact (Nat.coprime_mul_iff_right.mp ha).1

theorem unique_third_cancellation (a r : ℕ) (hr : (3 : ℕ).Coprime r) :
    ∃ j : ℕ, j<3 ∧ 3 ∣ a+j*r ∧
      ∀ k : ℕ, k<3 → 3 ∣ a+k*r → k=j := by
  have hn : ¬ 3 ∣ r := Nat.prime_three.coprime_iff_not_dvd.mp hr
  have h0 : r % 3 ≠ 0 := by
    intro h
    exact hn (Nat.dvd_of_mod_eq_zero h)
  have h1 : r % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : a % 3 < 3 := Nat.mod_lt _ (by decide)
  have h : ∀ j : ℕ, (3 ∣ a+j*r) ↔ (a % 3+j*(r % 3)) % 3=0 := by
    intro j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod a (j*r) 3, Nat.mul_mod j r 3,
      Nat.add_mod (a % 3) (j*(r % 3)) 3, Nat.mul_mod j (r % 3) 3]
    simp only [Nat.mod_mod]
  rcases (show r % 3=1 ∨ r % 3=2 by omega) with hr1 | hr2 <;>
    rcases (show a % 3=0 ∨ a % 3=1 ∨ a % 3=2 by omega) with ha0 | ha1 | ha2
  · refine ⟨0,by decide,(h 0).mpr (by simp [hr1,ha0]),?_⟩
    intro k hk hd
    have H := (h k).mp hd
    simp [hr1,ha0] at H
    omega
  · refine ⟨2,by decide,(h 2).mpr (by simp [hr1,ha1]),?_⟩
    intro k hk hd
    have H := (h k).mp hd
    simp [hr1,ha1] at H
    omega
  · refine ⟨1,by decide,(h 1).mpr (by simp [hr1,ha2]),?_⟩
    intro k hk hd
    have H := (h k).mp hd
    simp [hr1,ha2] at H
    omega
  · refine ⟨0,by decide,(h 0).mpr (by simp [hr2,ha0]),?_⟩
    intro k hk hd
    have H := (h k).mp hd
    simp [hr2,ha0] at H
    omega
  · refine ⟨1,by decide,(h 1).mpr (by simp [hr2,ha1]),?_⟩
    intro k hk hd
    have H := (h k).mp hd
    simp [hr2,ha1] at H
    omega
  · refine ⟨2,by decide,(h 2).mpr (by simp [hr2,ha2]),?_⟩
    intro k hk hd
    have H := (h k).mp hd
    simp [hr2,ha2] at H
    omega

theorem reduced_third_division (a r j : ℕ) (ha : a.Coprime (3*r))
    (hd : 3 ∣ a+j*r) : ((a+j*r)/3).Coprime r := by
  have h := shifted_coprime_factor a r j ha
  apply Nat.Coprime.of_dvd_left _ h
  exact Nat.div_dvd_of_dvd hd

end BandGeometry

namespace BandGeometry

def centers (q : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℕ, a<q ∧ a.Coprime q ∧ ∃ j : ℤ, x=(a:ℝ)/q+j

def foldedCenters (q : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℕ, a<q ∧ a.Coprime q ∧ ∃ j : ℤ, x=3*(a:ℝ)/q+j

theorem mod_coprime {n r : ℕ} (h : n.Coprime r) : (n % r).Coprime r := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
  exact h.gcd_eq_one

theorem folded_coprime_three (r : ℕ) (hr : 0<r) (h3 : (3:ℕ).Coprime r)
    (x : ℝ) : foldedCenters r x ↔ centers r x := by
  have hR : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  constructor
  · rintro ⟨a,ha,hc,j,rfl⟩
    refine ⟨(3*a) % r,Nat.mod_lt _ hr,mod_coprime (h3.mul_left hc),j+((3*a)/r:ℕ),?_⟩
    have he : (((3*a) % r:ℕ):ℝ)+(r:ℝ)*(((3*a)/r:ℕ):ℝ)=3*(a:ℝ) := by
      exact_mod_cast Nat.mod_add_div (3*a) r
    simp only [Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  · rintro ⟨a,ha,hc,j,rfl⟩
    obtain ⟨k,hk,hd,_⟩ := unique_third_cancellation a r h3
    let b := (a+k*r)/3
    have he : 3*b=a+k*r := by
      dsimp [b]
      have h := Nat.div_mul_cancel hd
      omega
    have hb : b<r := by
      have H := Nat.mul_le_mul_right r (show k≤2 by omega)
      omega
    have hcp : b.Coprime r := by
      apply Nat.Coprime.of_dvd_left (show b ∣ 3*b from dvd_mul_left b 3)
      rw [he,show k*r=r*k by ring,Nat.coprime_add_mul_left_left]
      exact hc
    refine ⟨b,hb,hcp,j-(k:ℤ),?_⟩
    have heR : 3*(b:ℝ)=(a:ℝ)+(k:ℝ)*r := by exact_mod_cast he
    push_cast
    field_simp
    linarith

theorem folded_three_times (r : ℕ) (hr : 0<r) (x : ℝ) :
    foldedCenters (3*r) x ↔ centers r x := by
  have hR : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  constructor
  · rintro ⟨a,ha,hc,j,rfl⟩
    have hcr := (Nat.coprime_mul_iff_right.mp hc).2
    refine ⟨a % r,Nat.mod_lt _ hr,mod_coprime hcr,j+(a/r:ℕ),?_⟩
    have he : ((a % r:ℕ):ℝ)+(r:ℝ)*((a/r:ℕ):ℝ)=a := by
      exact_mod_cast Nat.mod_add_div a r
    simp only [Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  · rintro ⟨a,ha,hc,j,rfl⟩
    by_cases hd : 3 ∣ a
    · have hnr : ¬ 3 ∣ r := by
        intro h
        have H := Nat.dvd_gcd hd h
        rw [hc.gcd_eq_one] at H
        norm_num at H
      have hcp3 : (a+r).Coprime 3 := by
        rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
        exact fun h => hnr ((Nat.dvd_add_iff_right hd).mpr h)
      have hcp : (a+r).Coprime (3*r) :=
        hcp3.mul_right (by simpa using (Nat.coprime_add_mul_left_left a r 1).mpr hc)
      refine ⟨a+r,by omega,hcp,j-1,?_⟩
      push_cast
      field_simp
      ring
    · have hcp3 : a.Coprime 3 := by
        rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
        exact hd
      refine ⟨a,by omega,hcp3.mul_right hc,j,?_⟩
      push_cast
      field_simp

theorem folded_neighborhood (r : ℕ) (hr : 0<r) (q : ℕ) (W : ℝ)
    (he : ∀ x, foldedCenters q x ↔ centers r x) (t : ℝ) :
    (∃ a<q, a.Coprime q ∧ ∃ j : ℤ, |t-(a:ℝ)/q-(j:ℝ)/3|≤W) ↔
      ∃ b<r, b.Coprime r ∧ ∃ j : ℤ, |3*t-(b:ℝ)/r-j|≤3*W := by
  constructor
  · rintro ⟨a,ha,hc,j,h⟩
    have hmem : foldedCenters q (3*(a:ℝ)/q+j) := ⟨a,ha,hc,j,rfl⟩
    obtain ⟨b,hb,hbc,k,hk⟩ := (he _).mp hmem
    refine ⟨b,hb,hbc,k,?_⟩
    have H : |3*(t-(a:ℝ)/q-(j:ℝ)/3)| ≤ 3*W := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    rw [show 3*(t-(a:ℝ)/q-(j:ℝ)/3)=3*t-(3*(a:ℝ)/q+j) by ring,hk] at H
    simpa only [sub_sub] using H
  · rintro ⟨b,hb,hbc,k,h⟩
    obtain ⟨a,ha,hac,j,hj⟩ := (he _).mpr (show centers r ((b:ℝ)/r+k) from ⟨b,hb,hbc,k,rfl⟩)
    refine ⟨a,ha,hac,j,?_⟩
    have H : |3*(t-(a:ℝ)/q-(j:ℝ)/3)| ≤ 3*W := by
      rw [show 3*(t-(a:ℝ)/q-(j:ℝ)/3)=3*t-(3*(a:ℝ)/q+j) by ring,←hj,←sub_sub]
      exact h
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)] at H
    linarith

end BandGeometry
end

section
namespace TwinBandArithmetic

def cost (q : ℕ) : ℕ := (if 2 ∣ q then 4 else 1) * (if 3 ∣ q then 2 else 1)

theorem cost_mul {a b : ℕ} (h : a.Coprime b) :
    cost (a*b) = cost a * cost b := by
  have h2 : ¬(2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha,hb⟩
    have H := Nat.dvd_gcd ha hb
    rw [h.gcd_eq_one] at H
    norm_num at H
  have h3 : ¬(3 ∣ a ∧ 3 ∣ b) := by
    rintro ⟨ha,hb⟩
    have H := Nat.dvd_gcd ha hb
    rw [h.gcd_eq_one] at H
    norm_num at H
  unfold cost
  simp only [Nat.prime_two.dvd_mul, Nat.prime_three.dvd_mul]
  by_cases ha : 2 ∣ a <;> by_cases hb : 2 ∣ b <;>
    by_cases hc : 3 ∣ a <;> by_cases hd : 3 ∣ b <;>
    simp only [ha,hb,hc,hd,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,ite_true,ite_false] at h2 h3 ⊢ <;> try decide

theorem cost_le (q : ℕ) : cost q ≤ 8 := by
  unfold cost
  split <;> split <;> decide

theorem prime_cost_bound (p : ℕ) (hp : p.Prime) :
    p^2 ≤ cost p * (p-1)^3 := by
  by_cases h2 : p=2
  · subst p; decide
  by_cases h3 : p=3
  · subst p; decide
  have hp5 : 5 ≤ p := by
    have h4 : p≠4 := by intro h; subst p; exact (by decide : ¬Nat.Prime 4) hp
    have := hp.two_le
    omega
  have h1 : 1 ≤ cost p := by unfold cost; split <;> split <;> decide
  have hc : (p-1+1) = p := by omega
  have h : p^2 ≤ (p-1)^3 := by
    have ht : 4 ≤ p-1 := by omega
    have h2 : (p-1)^2 ≥ 4*(p-1) := by nlinarith only [Nat.mul_le_mul_right (p-1) ht]
    have h3 : (p-1)^3 ≥ 4*(p-1)^2 := by
      nlinarith only [Nat.mul_le_mul_right ((p-1)^2) ht]
    nlinarith only [h2,h3,ht,hc]
  exact h.trans (by simpa using Nat.mul_le_mul_right ((p-1)^3) h1)

theorem prime_pow_cost_bound (p n : ℕ) (hp : p.Prime) :
    (p^n)^2 ≤ cost (p^n) * (p^n).totient^3 := by
  cases n with
  | zero => simp [cost]
  | succ n =>
    have hcp : cost (p^(n+1)) = cost p := by
      unfold cost
      have h2 : 2 ∣ p^(n+1) ↔ 2 ∣ p := ⟨fun h => Nat.Prime.dvd_of_dvd_pow Nat.prime_two h, fun h => h.trans (dvd_pow_self p (Nat.succ_ne_zero n))⟩
      have h3 : 3 ∣ p^(n+1) ↔ 3 ∣ p := ⟨fun h => Nat.Prime.dvd_of_dvd_pow Nat.prime_three h, fun h => h.trans (dvd_pow_self p (Nat.succ_ne_zero n))⟩
      simp only [h2,h3]
    rw [Nat.totient_prime_pow_succ hp, hcp, show p^(n+1) = p^n*p from pow_succ p n]
    simp only [mul_pow]
    have ha : (p^n)^2 ≤ (p^n)^3 := by
      have h1 : 1 ≤ p^n := Nat.one_le_pow _ _ hp.pos
      calc
        _ = (p^n)^2 * 1 := by ring
        _ ≤ (p^n)^2 * (p^n) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have hb := Nat.mul_le_mul ha (prime_cost_bound p hp)
    nlinarith only [hb]

theorem totient_cube_lower (q : ℕ) : q^2 ≤ cost q * q.totient^3 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp => exact prime_pow_cost_bound p n hp
  | coprime a b ha hb hc ha' hb' =>
    rw [cost_mul hc, Nat.totient_mul hc, mul_pow, mul_pow]
    have h := Nat.mul_le_mul ha' hb'
    nlinarith only [h]

theorem totient_cube_lower_uniform (q : ℕ) :
    q^2 ≤ 8*q.totient^3 :=
  (totient_cube_lower q).trans (Nat.mul_le_mul_right _ (cost_le q))

end TwinBandArithmetic

namespace TwinBandArithmetic
open Finset

theorem totient_inverse_square (q : ℕ) (hq : 0<q) :
    1/((q.totient:ℝ)^2) ≤ 4*(q:ℝ)^(-4/3:ℝ) := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have h : (q:ℝ)^2 ≤ (2:ℝ)^3*(q.totient:ℝ)^3 := by
    exact_mod_cast totient_cube_lower_uniform q
  have H := Real.rpow_le_rpow (show 0 ≤ (q:ℝ)^2 by positivity) h (by norm_num : 0≤(2/3:ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hqR.le,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_natCast_mul hφ.le] at H
  norm_num at H
  have hqP : 0 < (q:ℝ)^(4/3:ℝ) := Real.rpow_pos_of_pos hqR _
  have hneg : (q:ℝ)^(-4/3:ℝ) = ((q:ℝ)^(4/3:ℝ))⁻¹ := by
    rw [show (-4/3:ℝ) = -(4/3) by ring, Real.rpow_neg hqR.le]
  rw [hneg, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) hqP).mpr (by simpa using H)

theorem totient_inverse_square_band (s : Finset ℕ) (Q : ℝ) (U : ℕ)
    (hQ : 0<Q) (hs : ∀ q∈s, Q≤q ∧ q≤U) :
    (∑ q ∈ s, 1/((q.totient:ℝ)^2)) ≤ 4*(U+1:ℝ)*Q^(-4/3:ℝ) := by
  have hcard : s.card ≤ U+1 := by
    have h : s ⊆ range (U+1) := fun q hq => mem_range.mpr (by have := (hs q hq).2; omega)
    simpa using card_le_card h
  calc
    _ ≤ ∑ q ∈ s, 4*Q^(-4/3:ℝ) := by
      apply sum_le_sum
      intro q hq
      have h1 := (hs q hq).1
      have hq0 : 0<q := by
        have : (0:ℝ)<q := hQ.trans_le h1
        exact_mod_cast this
      exact (totient_inverse_square q hq0).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hQ h1 (by norm_num)) (by norm_num))
    _ = (s.card:ℝ)*(4*Q^(-4/3:ℝ)) := by simp
    _ ≤ _ := by
      have hc : (s.card:ℝ) ≤ (U:ℝ)+1 := by exact_mod_cast hcard
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0≤4*Q^(-4/3:ℝ) by positivity)]
end TwinBandArithmetic
end

section
open Finset MeasureTheory
namespace TwinBandCross

theorem cross_error_point (f g m n : ℂ) (η : ℝ) (hη : 0<η) :
    ‖f*star g-m*star n‖ ≤
      (1+η⁻¹)*(‖f-m‖^2+‖g-n‖^2)+η*(‖f‖^2+‖g‖^2) := by
  have he : f*star g-m*star n =
      (f-m)*star g+f*star (g-n)-(f-m)*star (g-n) := by
    simp only [star_sub]
    ring
  rw [he]
  have h1 : ‖(f-m)*star g+f*star (g-n)-(f-m)*star (g-n)‖ ≤
      ‖f-m‖*‖g‖+‖f‖*‖g-n‖+‖f-m‖*‖g-n‖ := by
    calc
      _ ≤ ‖(f-m)*star g+f*star (g-n)‖+‖(f-m)*star (g-n)‖ := norm_sub_le _ _
      _ ≤ (‖(f-m)*star g‖+‖f*star (g-n)‖)+‖(f-m)*star (g-n)‖ :=
        by gcongr; exact norm_add_le _ _
      _ = _ := by simp only [norm_mul,norm_star]
  have hf : ‖f-m‖*‖g‖ ≤ η⁻¹*‖f-m‖^2+η*‖g‖^2 := by
    have H := sq_nonneg (‖f-m‖-η*‖g‖)
    apply (le_of_mul_le_mul_right ?_ hη)
    have hI : η⁻¹*η=1 := inv_mul_cancel₀ hη.ne'
    nlinarith only [H,hI,mul_nonneg (norm_nonneg (f-m)) (mul_nonneg hη.le (norm_nonneg g))]
  have hg : ‖f‖*‖g-n‖ ≤ η⁻¹*‖g-n‖^2+η*‖f‖^2 := by
    have H := sq_nonneg (‖g-n‖-η*‖f‖)
    apply (le_of_mul_le_mul_right ?_ hη)
    have hI : η⁻¹*η=1 := inv_mul_cancel₀ hη.ne'
    nlinarith only [H,hI,mul_nonneg (norm_nonneg (g-n)) (mul_nonneg hη.le (norm_nonneg f))]
  have hh : ‖f-m‖*‖g-n‖ ≤ ‖f-m‖^2+‖g-n‖^2 := by
    nlinarith [sq_nonneg (‖f-m‖-‖g-n‖),mul_nonneg (norm_nonneg (f-m)) (norm_nonneg (g-n))]
  linarith

theorem cross_integral_budget {ι : Type*} (s : Finset ι)
    (D : ι → Set ℝ) (hD : ∀ i∈s, MeasurableSet (D i))
    (hsub : ∀ i∈s, D i ⊆ Set.Ioc 0 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint D)
    (F G : ℝ → ℂ) (M N : ι → ℝ → ℂ) (osc : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (hM : ∀ i∈s, Continuous (M i)) (hN : ∀ i∈s, Continuous (N i))
    (ho : Continuous osc) (hnorm : ∀ t, ‖osc t‖ ≤ 1)
    (η : ℝ) (hη : 0<η) :
    (∑ i∈s, ‖∫ t in D i, (F t*star (G t)-M i t*star (N i t))*osc t‖) ≤
      (1+η⁻¹)*(∑ i∈s, ∫ t in D i, ‖F t-M i t‖^2+‖G t-N i t‖^2) +
      η*(∫ t in (0:ℝ)..1, ‖F t‖^2+‖G t‖^2) := by
  let A := fun t => ‖F t‖^2+‖G t‖^2
  let C := fun i t => ‖F t-M i t‖^2+‖G t-N i t‖^2
  have hA : Continuous A := (hF.norm.pow 2).add (hG.norm.pow 2)
  have hAI : IntegrableOn A (Set.Ioc 0 1) volume := (hA.intervalIntegrable 0 1).1
  have hAi (i : ι) (hi : i∈s) : IntegrableOn A (D i) volume := hAI.mono_set (hsub i hi)
  have hUsed : (⋃ i∈s,D i) ⊆ Set.Ioc 0 1 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i,hi,ht⟩ := ht
    exact hsub i hi ht
  have htotal : (∑ i∈s, ∫ t in D i,A t) ≤ ∫ t in (0:ℝ)..1,A t := by
    rw [← integral_biUnion_finset s hD hdisj hAi,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    exact setIntegral_mono_set hAI (Filter.Eventually.of_forall (fun _ => by dsimp [A]; positivity))
      hUsed.eventuallySubset
  have hlocal (i : ι) (hi : i∈s) :
      ‖∫ t in D i,(F t*star (G t)-M i t*star (N i t))*osc t‖ ≤
        (1+η⁻¹)*(∫ t in D i,C i t)+η*(∫ t in D i,A t) := by
    have hCt : Continuous (C i) := ((hF.sub (hM i hi)).norm.pow 2).add
      ((hG.sub (hN i hi)).norm.pow 2)
    have hCi : IntegrableOn (C i) (D i) volume :=
      (hCt.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hCont : Continuous fun t => (F t*star (G t)-M i t*star (N i t))*osc t :=
      ((hF.mul hG.star).sub ((hM i hi).mul (hN i hi).star)).mul ho
    have hFi : IntegrableOn (fun t => ‖(F t*star (G t)-M i t*star (N i t))*osc t‖) (D i) volume :=
      (hCont.norm.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    calc
      _ ≤ ∫ t in D i,‖(F t*star (G t)-M i t*star (N i t))*osc t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in D i,(1+η⁻¹)*C i t+η*A t := by
        apply integral_mono hFi ((hCi.const_mul _).add ((hAi i hi).const_mul _))
        intro t
        change ‖(F t*star (G t)-M i t*star (N i t))*osc t‖ ≤ _
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm t)).trans
          (cross_error_point (F t) (G t) (M i t) (N i t) η hη)
      _ = _ := by rw [integral_add (hCi.const_mul _) ((hAi i hi).const_mul _),
        integral_const_mul,integral_const_mul]
  change _ ≤ (1+η⁻¹)*(∑ i∈s,∫ t in D i,C i t)+η*(∫ t in (0:ℝ)..1,A t)
  calc
    _ ≤ ∑ i∈s,((1+η⁻¹)*(∫ t in D i,C i t)+η*(∫ t in D i,A t)) := sum_le_sum hlocal
    _ = (1+η⁻¹)*(∑ i∈s,∫ t in D i,C i t)+η*(∑ i∈s,∫ t in D i,A t) := by
      rw [sum_add_distrib,mul_sum,mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal hη.le)

end TwinBandCross
end

section
open Finset

namespace TwinBandProjection
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  push_cast
  rw [show (2*(Real.pi:ℂ)*((x:ℂ)+(y:ℂ)))*Complex.I =
    2*(Real.pi:ℂ)*x*Complex.I+2*(Real.pi:ℂ)*y*Complex.I by ring,
    Complex.exp_add]

theorem e_norm (x : ℝ) : ‖e x‖=1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

theorem e_nat_mul (x : ℝ) (k : ℕ) : e ((k:ℝ)*x) = (e x)^k := by
  unfold e
  push_cast
  rw [show 2*(Real.pi:ℂ)*((k:ℂ)*(x:ℂ))*Complex.I =
    (k:ℂ)*(2*(Real.pi:ℂ)*x*Complex.I) by ring, Complex.exp_nat_mul]

noncomputable def z : ℂ := e (1/3)

theorem z_primitive : IsPrimitiveRoot z 3 := by
  have H := Complex.isPrimitiveRoot_exp 3 (by decide)
  unfold z e
  push_cast
  convert H using 1
  congr 1
  ring

theorem z_cube : z^3=1 := z_primitive.pow_eq_one

theorem z_geom : z^2+z+1=0 := by
  have h := z_primitive.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at h
  linear_combination h

theorem z_pow_mod (n : ℕ) : z^n=z^(n % 3) := by
  nth_rw 1 [← Nat.mod_add_div n 3]
  rw [pow_add,pow_mul,z_cube,one_pow,mul_one]

theorem filter_sum (k c : ℕ) (hc : c<3) :
    (∑ j ∈ range 3, z^(j*(k+3-c))) = if k % 3=c then 3 else 0 := by
  let r := (k+3-c) % 3
  have hr : r<3 := Nat.mod_lt _ (by decide)
  have hiff : r=0 ↔ k % 3=c := by dsimp [r]; omega
  have he (j : ℕ) : z^(j*(k+3-c)) = (z^r)^j := by
    rw [Nat.mul_comm j (k+3-c), pow_mul, z_pow_mod (k+3-c)]
  simp_rw [he]
  simp only [← hiff]
  interval_cases r
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]
    linear_combination z_geom
  · norm_num [Finset.sum_range_succ]
    have h4 : z^2*z^2=z := by
      calc
        _ = z^3*z := by ring
        _ = _ := by rw [z_cube,one_mul]
    rw [pow_two (z^2),h4]
    linear_combination z_geom

theorem projection (s : Finset ℕ) (v : ℕ → ℂ) (c : ℕ) (hc : c<3) :
    (∑ j∈range 3, z^(j*(3-c))*(∑ k∈s,v k*z^(j*k)))/3 =
      ∑ k∈s.filter (fun k => k % 3=c),v k := by
  rw [Finset.sum_filter]
  apply (div_eq_iff (by norm_num : (3:ℂ)≠0)).mpr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have he (j : ℕ) : z^(j*(3-c))*(v k*z^(j*k)) = v k*z^(j*(k+3-c)) := by
    have hh : j*(3-c)+j*k = j*(k+3-c) := by
      have h : 3-c+k=k+3-c := by omega
      rw [← Nat.mul_add,h]
    rw [←hh,pow_add]
    ring
  simp_rw [he,← Finset.mul_sum]
  rw [filter_sum k c hc]
  split <;> ring

theorem phase_projection (s : Finset ℕ) (v : ℕ → ℂ) (c : ℕ) (hc : c<3)
    (t : ℝ) :
    (∑ j∈range 3, z^(j*(3-c))*(∑ k∈s,v k*e ((k:ℝ)*(t+(j:ℝ)/3))))/3 =
      ∑ k∈s.filter (fun k => k % 3=c),v k*e ((k:ℝ)*t) := by
  have h (k j : ℕ) :
      e ((k:ℝ)*(t+(j:ℝ)/3)) = e ((k:ℝ)*t)*z^(j*k) := by
    rw [show (k:ℝ)*(t+(j:ℝ)/3) = (k:ℝ)*t+((j*k:ℕ):ℝ)*(1/3) by push_cast; ring,
      e_add,e_nat_mul (1/3) (j*k)]
    rfl
  simp_rw [h,←mul_assoc]
  exact projection s (fun k => v k*e ((k:ℝ)*t)) c hc

end TwinBandProjection

namespace TwinBandProjection

theorem e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp [map_ofNat]

theorem z_norm : ‖z‖=1 := e_norm _

theorem star_z : star z = z^2 := by
  have hz := Complex.mul_conj z
  change z * star z = _ at hz
  rw [Complex.normSq_eq_norm_sq,z_norm] at hz
  norm_num at hz
  have h0 : z≠0 := by
    intro h
    
    have H := z_norm
    simp [h] at H
  apply mul_left_cancel₀ h0
  change z * (starRingEnd ℂ) z = z * z^2
  rw [hz,←pow_succ',z_cube]

noncomputable def resPoly (s : Finset ℕ) (v : ℕ → ℂ) (c : ℕ) (t : ℝ) :=
  ∑ k ∈ s.filter (fun k => k % 3=c), v k*e ((k:ℝ)*t)

theorem resPoly_translate (s : Finset ℕ) (v : ℕ → ℂ) (c : ℕ) (hc : c<3)
    (t : ℝ) :
    resPoly s v c (t+1/3) = z^c * resPoly s v c t := by
  unfold resPoly
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkc := (mem_filter.mp hk).2
  rw [show (k:ℝ)*(t+1/3)=(k:ℝ)*t+(k:ℝ)*(1/3) by ring,
    e_add,e_nat_mul (1/3) k,←show z=e (1/3) from rfl,z_pow_mod k,hkc]
  ring

theorem cross_periodic (s : Finset ℕ) (v : ℕ → ℂ) :
    Function.Periodic (fun t => resPoly s v 1 t * star (resPoly s v 2 t) * e (-2*t)) (1/3) := by
  intro t
  dsimp only
  rw [resPoly_translate s v 1 (by decide),resPoly_translate s v 2 (by decide),
    star_mul,star_pow,star_z,
    show -2*(t+1/3)= -2*t+2*(-(1/3)) by ring,e_add]
  have he : e (2 * -(1/3)) = (star z)^2 := by
    simpa only [Nat.cast_ofNat,e_neg,z] using e_nat_mul (-(1/3)) 2
  rw [he]
  rw [star_z]
  calc
    _ = z^9*(resPoly s v 1 t*star (resPoly s v 2 t)*e (-2*t)) := by ring
    _ = _ := by rw [show z^9=(z^3)^3 by ring,z_cube,one_pow,one_mul]

end TwinBandProjection
end

section
open MeasureTheory Finset
namespace TwinBandPeriodic

theorem integral_three_periods (g : ℝ → ℂ) (hp : Function.Periodic g 1)
    (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0:ℝ)..3,g t) = 3 • (∫ t in (0:ℝ)..1,g t) := by
  have h01 : (∫ t in (1:ℝ)..2,g t) = ∫ t in (0:ℝ)..1,g t := by
    convert hp.intervalIntegral_add_eq 1 0 using 1 <;> norm_num
  have h02 : (∫ t in (2:ℝ)..3,g t) = ∫ t in (0:ℝ)..1,g t := by
    convert hp.intervalIntegral_add_eq 2 0 using 1 <;> norm_num
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    hp.intervalIntegrable (t := 0) (by norm_num) (by simpa using hg) a b
  calc
    _ = (∫ t in (0:ℝ)..2,g t)+(∫ t in (2:ℝ)..3,g t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 2) (hi 2 3)).symm
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2),h01,h02]
      norm_num [← Nat.cast_smul_eq_nsmul ℝ]; ring


theorem fold_period (g : ℝ → ℂ) (hp : Function.Periodic g 1)
    (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0:ℝ)..1,g (3*t)) = ∫ t in (0:ℝ)..1,g t := by
  have h := intervalIntegral.integral_comp_mul_right (a:=0) (b:=1) g (c:=3) (by norm_num)
  simp only [zero_mul,one_mul] at h
  simp_rw [mul_comm (3:ℝ) _]
  rw [h,integral_three_periods g hp hg]
  norm_num [← Nat.cast_smul_eq_nsmul ℝ]
  ring

theorem indicator_fold_period (D : Set ℝ) (f : ℝ → ℂ)
    (hD : MeasurableSet D) (hpD : ∀ t, t+1 ∈ D ↔ t∈D)
    (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in (0:ℝ)..1,D.indicator f (3*t)) =
      ∫ t in (0:ℝ)..1,D.indicator f t := by
  apply fold_period
  · intro t
    by_cases h : t∈D
    · rw [Set.indicator_of_mem ((hpD t).mpr h),Set.indicator_of_mem h,hp t]
    · rw [Set.indicator_of_notMem (fun h' => h ((hpD t).mp h')),Set.indicator_of_notMem h]
  · have H := (hf.intervalIntegrable (μ := volume) 0 1)
    exact ⟨H.1.indicator hD,H.2.indicator hD⟩

end TwinBandPeriodic
end

section
open Finset GoldbachExplicitModeledMajor
namespace TwinBandRamanujan

def cap (q : ℕ) : ℝ := if 2 ∣ q then 2 else 1

theorem cap_mul {a b : ℕ} (hc : a.Coprime b) : cap (a*b)=cap a*cap b := by
  have hn : ¬(2∣a ∧ 2∣b) := by
    rintro ⟨ha,hb⟩
    have h := Nat.dvd_gcd ha hb
    rw [hc.gcd_eq_one] at h
    norm_num at h
  unfold cap
  simp only [Nat.prime_two.dvd_mul]
  by_cases ha : 2∣a <;> by_cases hb : 2∣b <;>
    simp only [ha,hb,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,
      not_true_eq_false,ite_true,ite_false] at hn ⊢ <;> norm_num

theorem prime_pow_ram (p j : ℕ) (hp : p.Prime) :
    ‖ram (p^j) 2‖ ≤ cap (p^j) := by
  cases j with
  | zero => simp [ram_one,cap]
  | succ j =>
    rw [ram_primePower p j 2 hp]
    by_cases hp2 : p=2
    · subst p
      have hd : 2∣(2:ℕ)^(j+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
      rw [cap,if_pos hd]
      cases j with
      | zero => norm_num
      | succ k =>
        have hn : ¬(2:ℕ)^(k+1+1)∣2 := by
          intro h
          have hl := Nat.le_of_dvd (by decide : 0<2) h
          have h4 : 4≤(2:ℕ)^(k+1+1) := by
            rw [show k+1+1=k+2 by omega,pow_add]
            have h1 := Nat.one_le_pow k 2 (by decide)
            norm_num
            omega
          omega
        rw [ite_eq_right hn]
        cases k with
        | zero => norm_num
        | succ l =>
          have hn' : ¬(2:ℕ)^(l+1+1)∣2 := by
            intro h
            have hl := Nat.le_of_dvd (by decide : 0<2) h
            have h4 : 4≤(2:ℕ)^(l+1+1) := by
              rw [show l+1+1=l+2 by omega,pow_add]
              have h1 := Nat.one_le_pow l 2 (by decide)
              norm_num
              omega
            omega
          simp [hn']
    · have hnd : ¬p∣2 := by
        intro h
        have := Nat.le_of_dvd (by decide : 0<2) h
        have := hp.two_le
        omega
      have hn (j : ℕ) : ¬p^(j+1)∣2 := fun h => hnd ((dvd_pow_self p (Nat.succ_ne_zero _)).trans h)
      rw [ite_eq_right (hn j)]
      cases j with
      | zero =>
        norm_num
        unfold cap
        split <;> norm_num
      | succ j =>
        simp only [hn j,ite_false,sub_zero,norm_zero]
        unfold cap
        split <;> norm_num

theorem fixed_shift_ram_bound (q : ℕ) : ‖ram q 2‖ ≤ cap q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => norm_num [ram,cap]
  | prime_pow p j hp => exact prime_pow_ram p j hp
  | coprime a b ha hb hc ih1 ih2 =>
    rw [ram_mul (by omega) (by omega) hc,norm_mul,cap_mul hc]
    exact mul_le_mul ih1 ih2 (norm_nonneg _) (le_trans (norm_nonneg _) ih1)

theorem fixed_shift_ram_uniform (q : ℕ) : ‖ram q 2‖ ≤ 2 :=
  (fixed_shift_ram_bound q).trans (by unfold cap; split <;> norm_num)

end TwinBandRamanujan
end

section
open Finset MeasureTheory
open GoldbachFourthMoment (phase phase_add primeWeight)
open GoldbachWindow (poly)
open GoldbachGRHAnalytic (errorCoeff)
namespace TwinBandAdapter

noncomputable def modelCoeff (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ)/(q.totient:ℂ)

noncomputable def weightedPrime (n : ℕ) (w : ℕ → ℂ) (t : ℝ) :=
  poly (n+1) (fun k => w k*(primeWeight k:ℂ)) t

noncomputable def weightedError {q : ℕ} [NeZero q] (n : ℕ)
    (w : ℕ → ℂ) (a : ZMod q) (β : ℝ) :=
  poly (n+1) (fun k => w k * errorCoeff a k) β

theorem modelCoeff_three (r : ℕ) (hc : (3:ℕ).Coprime r) :
    modelCoeff (3*r) = -modelCoeff r / 2 := by
  unfold modelCoeff
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      Nat.totient_mul hc,ArithmeticFunction.moebius_apply_prime Nat.prime_three,
      Int.cast_mul,Nat.cast_mul]
  rw [show Nat.totient 3 = 2 by decide]
  push_cast
  ring

theorem modelCoeff_nine (r : ℕ) (hr : 3 ∣ r) : modelCoeff (3*r)=0 := by
  have hn : ¬Squarefree (3*r) := by
    intro h
    have hd : (3:ℕ)*3 ∣ 3*r := Nat.mul_dvd_mul_left 3 hr
    have H := h 3 hd
    norm_num at H
  unfold modelCoeff
  have hμ : ArithmeticFunction.moebius (3*r)=0 := by
    by_contra h
    exact hn (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp h)
  simp [hμ]

theorem weighted_error_model {q : ℕ} [NeZero q] (n a : ℕ)
    (ha : a.Coprime q) (w : ℕ → ℂ) (β : ℝ) :
    weightedError n w (a:ZMod q) β =
      weightedPrime n w ((a:ℝ)/q+β)-modelCoeff q * poly (n+1) w β := by
  have hμ : GoldbachGRHWindow.additiveModel q (a:ZMod q) = modelCoeff q :=
    GoldbachGRHWindow.additiveModel_eq_moebius _ ((ZMod.isUnit_iff_coprime a q).mpr ha)
  unfold weightedError weightedPrime poly errorCoeff
  rw [hμ,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  rw [GoldbachGRHWindow.stdAddChar_nat_pair a k]
  change w k * ((primeWeight k:ℂ)*phase ((a:ℝ)*k/q)-modelCoeff q) *
    phase ((k:ℝ)*β) = w k*(primeWeight k:ℂ)*phase ((k:ℝ)*((a:ℝ)/q+β)) -
    modelCoeff q*(w k*phase ((k:ℝ)*β))
  rw [show (k:ℝ)*((a:ℝ)/q+β)=(a:ℝ)*k/q+(k:ℝ)*β by ring,phase_add]
  ring


theorem weighted_full_family {q : ℕ} [NeZero q] (n : ℕ)
    (w : ℕ → ℂ) (a b E : ℝ) (hab : a≤b) (hw : w n=0)
    (hE : ∀ i<n, w i-w (i+1)≠0 →
      (∑ j : ZMod q, ∫ t in a..b, ‖poly (i+1) (errorCoeff j) t‖^2) ≤ E) :
    (∑ j : ZMod q, ∫ t in a..b, ‖weightedError n w j t‖^2) ≤
      (∑ i∈range n, ‖w i-w (i+1)‖)^2 * E := by
  unfold weightedError poly
  simp only [mul_assoc]
  apply TwinBandAux.abel_family_budget Finset.univ n w
    (fun j k t => errorCoeff j k * phase ((k:ℝ)*t)) a b E hab hw
  · intro j hj k
    unfold phase
    fun_prop
  · exact hE

theorem weighted_reduced_family {q : ℕ} [NeZero q] (n : ℕ)
    (w : ℕ → ℂ) (a b E : ℝ) (hab : a≤b) (hw : w n=0)
    (hE : ∀ i<n, w i-w (i+1)≠0 →
      (∑ j : ZMod q, ∫ t in a..b, ‖poly (i+1) (errorCoeff j) t‖^2) ≤ E) :
    (∑ j ∈ (range q).filter (fun j => j.Coprime q), ∫ t in a..b,
       ‖weightedPrime n w ((j:ℝ)/q+t)-modelCoeff q * poly (n+1) w t‖^2) ≤
      (∑ i∈range n, ‖w i-w (i+1)‖)^2 * E := by
  classical
  let T := (range q).filter (fun j => j.Coprime q)
  have h : ∑ j∈T, ∫ t in a..b,
      ‖weightedPrime n w ((j:ℝ)/q+t)-modelCoeff q * poly (n+1) w t‖^2 =
      ∑ j∈T, ∫ t in a..b, ‖weightedError n w (j:ZMod q) t‖^2 := by
    apply sum_congr rfl
    intro j hj
    have hjc := (mem_filter.mp hj).2
    simp_rw [weighted_error_model n j hjc]
  rw [h]
  have hinj : Set.InjOn (fun j : ℕ => (j:ZMod q)) ↑T := by
    intro j hj k hk h
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have hk' := mem_range.mp (mem_filter.mp hk).1
    have H := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt hj',ZMod.val_natCast_of_lt hk'] using H
  have he := Finset.sum_image (f := fun j : ZMod q => ∫ t in a..b, ‖weightedError n w j t‖^2) hinj
  rw [←he]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j hj _ =>
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _))).trans
    (weighted_full_family n w a b E hab hw hE)

end TwinBandAdapter

namespace TwinBandAdapter
open TwinBandAux

theorem modelCoeff_norm (q : ℕ) (hq : 0<q) :
    ‖modelCoeff q‖ ≤ 1/(q.totient:ℝ) := by
  unfold modelCoeff
  rw [norm_div,Complex.norm_intCast,Complex.norm_natCast]
  have h : (|ArithmeticFunction.moebius q|:ℤ) ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem kernel_energy (n : ℕ) (w : ℕ → ℂ) (W : ℝ) (hW : 0≤W)
    (hw : ∀ k≤n, ‖w k‖≤W) :
    (∫ t in (0:ℝ)..1, ‖poly (n+1) w t‖^2) ≤ (n+1:ℝ)*W^2 := by
  rw [GoldbachWindow.parseval]
  calc
    _ ≤ ∑ _k∈range (n+1), W^2 := by
      apply sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (norm_nonneg _) (hw k (Nat.le_of_lt_succ (mem_range.mp hk))) 2
    _ = _ := by simp [Nat.cast_add]

theorem residue_energy (n c : ℕ) (hn : 2≤n) (w : ℕ → ℂ)
    (W : ℝ) (hW : 0≤W) (hw : ∀ k≤n, ‖w k‖≤W) :
    (∫ t in (0:ℝ)..1, ‖poly (n+1)
      (fun k => if k % 3=c then w k*(primeWeight k:ℂ) else 0) t‖^2) ≤
        (n+1:ℝ)*(W*Real.log n)^2 := by
  rw [GoldbachWindow.parseval]
  have hlog : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  calc
    _ ≤ ∑ _k∈range (n+1), (W*Real.log n)^2 := by
      apply sum_le_sum
      intro k hk
      apply pow_le_pow_left₀ (norm_nonneg _)
      split
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        apply mul_le_mul (hw k (Nat.le_of_lt_succ (mem_range.mp hk))) _ (abs_nonneg _) hW
        unfold primeWeight
        split
        · rename_i hp
          rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
          exact Real.log_le_log (by exact_mod_cast hp.pos)
            (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
        · rw [abs_zero]; exact hlog
      · simpa using mul_nonneg hW hlog
    _ = _ := by simp [Nat.cast_add]

end TwinBandAdapter
end

section
open Finset MeasureTheory
open TwinBandProjection
namespace TwinBandOrbit

noncomputable def project (c : ℕ) (v : ℕ → ℂ) : ℂ :=
  (∑ j∈range 3, z^(j*(3-c))*v j)/3

theorem project_sub (c : ℕ) (v w : ℕ → ℂ) :
    project c v-project c w = project c (fun j => v j-w j) := by
  unfold project
  rw [←sub_div,←Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  ring

theorem project_sq (c : ℕ) (v : ℕ → ℂ) :
    ‖project c v‖^2 ≤ (∑ j∈range 3, ‖v j‖^2)/3 := by
  unfold project
  have h := TwinBandAux.complex_weighted_sq (range 3) (fun j => z^(j*(3-c))) v
  simp only [norm_pow,z_norm,one_pow,one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one] at h
  rw [norm_div,Complex.norm_ofNat,div_pow]
  norm_num
  linarith

theorem project_model_one_two (u : ℂ) (c : ℕ) (hc : c=1 ∨ c=2) :
    project c (fun j => if j=0 then u else -u/2) = u/2 := by
  rcases hc with rfl | rfl <;>
    unfold project <;> norm_num [Finset.sum_range_succ]
  · have h4 : z^4=z := by rw [show 4=3+1 by decide,pow_add,z_cube,one_mul,pow_one]
    rw [h4]
    linear_combination (-u/6)*z_geom
  · linear_combination (-u/6)*z_geom

theorem project_integral_sq (c : ℕ) (F : ℕ → ℝ → ℂ)
    (a b : ℝ) (hab : a≤b) (hF : ∀ j, Continuous (F j)) :
    (∫ t in a..b, ‖project c (fun j=>F j t)‖^2) ≤
      (∑ j∈range 3, ∫ t in a..b, ‖F j t‖^2)/3 := by
  have h1 : Continuous (fun t => ‖project c (fun j=>F j t)‖^2) := by
    unfold project
    exact ((continuous_finsetSum _ (fun j hj => continuous_const.mul (hF j))).div_const _).norm.pow 2
  have h2 : Continuous (fun t => (∑ j∈range 3, ‖F j t‖^2)/3) :=
    (continuous_finsetSum _ (fun j hj => (hF j).norm.pow 2)).div_const _
  calc
    _ ≤ ∫ t in a..b,(∑ j∈range 3, ‖F j t‖^2)/3 :=
      intervalIntegral.integral_mono_on hab (h1.intervalIntegrable a b)
        (h2.intervalIntegrable a b) (fun t _=>project_sq c (fun j=>F j t))
    _ = _ := by
      rw [intervalIntegral.integral_div]
      have H := intervalIntegral.integral_finsetSum (μ := volume) (s := range 3)
        (f := fun j t => ‖F j t‖^2) (fun j hj => ((hF j).norm.pow 2).intervalIntegrable a b)
      rw [H]


theorem signed_model_sum (q : ℕ) (R : ℝ) (u : ℂ) (K : ℝ → ℂ) :
    (∑ a∈(range q).filter (fun a=>a.Coprime q),
       ∫ t in -R..R, (u/2*K t)*star (u/2*K t)*e (-2*((a:ℝ)/q+t))) =
      star (GoldbachExplicitModeledMajor.ram q 2) *
        (∫ t in -R..R, (u/2*K t)*star (u/2*K t)*e (-2*t)) := by
  classical
  have he (a : ℕ) (t : ℝ) :
      (u/2*K t)*star (u/2*K t)*e (-2*((a:ℝ)/q+t)) =
        star (e (2*(a:ℝ)/q)) * ((u/2*K t)*star (u/2*K t)*e (-2*t)) := by
    rw [show -2*((a:ℝ)/q+t)= -(2*(a:ℝ)/q)+(-2*t) by ring,e_add,e_neg]
    ring
  simp_rw [he,intervalIntegral.integral_const_mul,←Finset.sum_mul]
  congr 1
  unfold GoldbachExplicitModeledMajor.ram
  rw [star_sum]
  apply sum_congr rfl
  intro a ha
  rfl

end TwinBandOrbit
end

section
open Finset MeasureTheory
namespace TwinBandSet

def rootDen (q : ℕ) := if 3 ∣ q then q/3 else q

noncomputable def width (T : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  max (if r∈T ∧ (3:ℕ).Coprime r then w r else -1)
      (if 3*r∈T then w (3*r) else -1)

def near (q : ℕ) (R : ℝ) (x : ℝ) : Prop :=
  ∃ a<q, a.Coprime q ∧ ∃ j : ℤ, |x-(a:ℝ)/q-j|≤R

def source (T : Finset ℕ) (w : ℕ→ℝ) (t : ℝ) : Prop :=
  ∃ q∈T, ∃ a<q, a.Coprime q ∧ ∃ j : ℤ, |t-(a:ℝ)/q-(j:ℝ)/3|≤w q

def folded (T : Finset ℕ) (w : ℕ→ℝ) (x : ℝ) : Prop :=
  ∃ r∈T.image rootDen, near r (3*width T w r) x

theorem rootDen_pos (q : ℕ) (hq : 0<q) : 0<rootDen q := by
  unfold rootDen
  split
  · rename_i hd
    have H := Nat.div_mul_cancel hd
    omega
  · exact hq

theorem fold_source (T : Finset ℕ) (w : ℕ→ℝ) (hT : ∀ q∈T, 0<q)
    (t : ℝ) : source T w t ↔ folded T w (3*t) := by
  classical
  constructor
  · rintro ⟨q,hq,a,ha,hac,j,h⟩
    let r := rootDen q
    have hr : 0<r := rootDen_pos q (hT q hq)
    have hmem : r∈T.image rootDen := mem_image.mpr ⟨q,hq,rfl⟩
    refine ⟨r,hmem,?_⟩
    by_cases hd : 3∣q
    · have he : q=3*r := by
        dsimp [r,rootDen]
        rw [if_pos hd]
        have H := Nat.div_mul_cancel hd
        omega
      have heq : ∀ x, BandGeometry.foldedCenters q x ↔ BandGeometry.centers r x := by
        rw [he]; exact BandGeometry.folded_three_times r hr
      obtain ⟨b,hb,hbc,k,hk⟩ := (BandGeometry.folded_neighborhood r hr q (w q) heq t).mp ⟨a,ha,hac,j,h⟩
      refine ⟨b,hb,hbc,k,hk.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold width
      have hh : 3*r∈T := by rw [←he]; exact hq
      rw [if_pos hh,←he]
      exact le_max_right _ _
    · have he : r=q := by simp [r,rootDen,hd]
      have hc : (3:ℕ).Coprime q := Nat.prime_three.coprime_iff_not_dvd.mpr hd
      have heq : ∀ x, BandGeometry.foldedCenters q x ↔ BandGeometry.centers r x := by
        rw [he]; exact BandGeometry.folded_coprime_three q (hT q hq) hc
      obtain ⟨b,hb,hbc,k,hk⟩ := (BandGeometry.folded_neighborhood r hr q (w q) heq t).mp ⟨a,ha,hac,j,h⟩
      refine ⟨b,hb,hbc,k,hk.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold width
      rw [he,if_pos ⟨hq,hc⟩]
      exact le_max_left _ _
  · rintro ⟨r,hr, b,hb,hbc,j,h⟩
    have hr0 : 0<r := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      exact rootDen_pos q (hT q hq)
    have hmax : 0≤width T w r := by
      have hh := abs_nonneg (3*t-(b:ℝ)/r-j)
      linarith
    unfold width at h hmax
    rcases le_total
      (if r∈T ∧ (3:ℕ).Coprime r then w r else -1)
      (if 3*r∈T then w (3*r) else -1) with hle | hle
    · rw [max_eq_right hle] at h hmax
      by_cases hq : 3*r∈T
      · rw [if_pos hq] at h
        obtain ⟨a,ha,hac,k,hk⟩ :=
          (BandGeometry.folded_neighborhood r hr0 (3*r) (w (3*r))
            (BandGeometry.folded_three_times r hr0) t).mpr ⟨b,hb,hbc,j,h⟩
        exact ⟨3*r,hq,a,ha,hac,k,hk⟩
      · simp [hq] at hmax; linarith
    · rw [max_eq_left hle] at h hmax
      by_cases hq : r∈T ∧ (3:ℕ).Coprime r
      · rw [if_pos hq] at h
        obtain ⟨a,ha,hac,k,hk⟩ :=
          (BandGeometry.folded_neighborhood r hr0 r (w r)
            (BandGeometry.folded_coprime_three r hr0 hq.2) t).mpr ⟨b,hb,hbc,j,h⟩
        exact ⟨r,hq.1,a,ha,hac,k,hk⟩
      · simp [hq] at hmax; linarith

theorem near_no_wrap (r : ℕ) (hr : 2≤r) (R x : ℝ)
    (hR : R<1/(r:ℝ)) (hx : x∈Set.Icc (0:ℝ) 1) :
    near r R x ↔ ∃ a<r, a.Coprime r ∧ |x-(a:ℝ)/r|≤R := by
  constructor
  · rintro ⟨a,ha,hac,j,h⟩
    have ha0 : 0<a := by
      by_contra! H
      have he : a=0 := by omega
      subst a
      simp at hac
      omega
    have haR : (1:ℝ)≤a := by exact_mod_cast ha0
    have hrR : 0<(r:ℝ) := by positivity
    have harR : (a:ℝ)+1≤r := by exact_mod_cast ha
    have hlow : 1/(r:ℝ)≤(a:ℝ)/r := div_le_div_of_nonneg_right haR hrR.le
    have hhigh : (a:ℝ)/r+1/r≤1 := by rw [←add_div]; exact (div_le_one hrR).mpr harR
    have hJ : j=0 := by
      have hh := abs_le.mp h
      by_contra hn
      rcases lt_or_gt_of_ne hn with hj | hj
      · have hj' : (j:ℝ)≤-1 := by exact_mod_cast (show j≤-1 by omega)
        linarith [hx.1,hx.2,hh.2]
      · have hj' : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
        linarith [hx.1,hx.2,hh.1]
    refine ⟨a,ha,hac,?_⟩
    simpa [hJ] using h
  · rintro ⟨a,ha,hc,h⟩
    exact ⟨a,ha,hc,0,by simpa using h⟩

end TwinBandSet

namespace TwinBandSet
def indices (T : Finset ℕ) (U : ℕ) : Finset (ℕ×ℕ) :=
  ((T.image rootDen).product (range U)).filter
    (fun i => i.2 < i.1 ∧ Nat.Coprime i.2 i.1)

noncomputable def arc (T : Finset ℕ) (w : ℕ→ℝ) (i : ℕ×ℕ) : Set ℝ :=
  Set.Icc ((i.2:ℝ)/i.1-3*width T w i.1) ((i.2:ℝ)/i.1+3*width T w i.1)

theorem reduced_unique (q a r b : ℕ) (hq : 0<q)
    (hac : a.Coprime q) (hbc : b.Coprime r) (he : a*r=b*q) : q=r ∧ a=b := by
  have hqD : q∣r := by
    apply hac.symm.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_left q b
  have hrD : r∣q := by
    apply hbc.symm.dvd_of_dvd_mul_left
    rw [←he]
    exact dvd_mul_left r a
  have h := Nat.dvd_antisymm hqD hrD
  subst r
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hq he⟩

theorem arc_partition (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ) (L : ℝ)
    (hT : ∀ r∈T.image rootDen, 2≤r ∧ r≤U)
    (hL : 0≤L) (hbudget : 2*L*(U:ℝ)<1)
    (hw : ∀ r∈T.image rootDen, 3*width T w r≤L/r)
    (hinterior : ∀ r∈T.image rootDen, 3*width T w r<1/(r:ℝ)) :
    Set.Icc (0:ℝ) 1 ∩ {x | folded T w x} =
      ⋃ i∈indices T U, arc T w i := by
  ext x
  constructor
  · rintro ⟨hx,r,hr,hn⟩
    obtain ⟨a,ha,hac,hh⟩ := (near_no_wrap r (hT r hr).1 _ x (hinterior r hr) hx).mp hn
    have hI : (r,a)∈indices T U := by
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨hr,mem_range.mpr (lt_of_lt_of_le ha (hT r hr).2)⟩,ha,hac⟩
    refine Set.mem_iUnion.mpr ⟨(r,a),Set.mem_iUnion.mpr ⟨hI,?_⟩⟩
    unfold arc
    exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
  · intro hx
    obtain ⟨⟨r,a⟩,h⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi,ha⟩ := Set.mem_iUnion.mp h
    obtain ⟨hr0,hal,hac⟩ := mem_filter.mp hi
    obtain ⟨hr,haU⟩ := mem_product.mp hr0
    have hpos : 0<a := by
      by_contra! hz
      have he : a=0 := by omega
      subst a
      simp at hac
      have := (hT r hr).1
      omega
    have hsub := BandGeometry.arc_interior a r hpos hal _ (hinterior r hr) ha
    have habs : |x-(a:ℝ)/r|≤3*width T w r := by
      apply abs_le.mpr
      change (a:ℝ)/r-3*width T w r≤x ∧ x≤(a:ℝ)/r+3*width T w r at ha
      exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
    exact ⟨⟨hsub.1.le,hsub.2.le⟩,r,hr,a,hal,hac,0,by simpa using habs⟩

theorem arc_pairwise (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ) (L : ℝ)
    (hT : ∀ r∈T.image rootDen, 2≤r ∧ r≤U)
    (hL : 0≤L) (hbudget : 2*L*(U:ℝ)<1)
    (hw : ∀ r∈T.image rootDen, 3*width T w r≤L/r) :
    (↑(indices T U) : Set (ℕ×ℕ)).PairwiseDisjoint (arc T w) := by
  intro i hi j hj hij
  obtain ⟨q,a⟩ := i
  obtain ⟨r,b⟩ := j
  obtain ⟨hqp,ha,hac⟩ := mem_filter.mp hi
  obtain ⟨hrp,hb,hbc⟩ := mem_filter.mp hj
  have hq := (mem_product.mp hqp).1
  have hr := (mem_product.mp hrp).1
  have hq0 : 0<q := by have := (hT q hq).1; omega
  have hr0 : 0<r := by have := (hT r hr).1; omega
  have hneq : a*r≠b*q := by
    intro he
    obtain ⟨h1,h2⟩ := reduced_unique q a r b hq0 hac hbc he
    exact hij (Prod.ext h1 h2)
  exact BandGeometry.reduced_arcs_disjoint a b q r U hq0 hr0 (hT q hq).2 (hT r hr).2
    L _ _ hL hbudget (hw q hq) (hw r hr) hneq

theorem folded_integral_partition (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ) (L : ℝ)
    (hT : ∀ r∈T.image rootDen, 2≤r ∧ r≤U)
    (hL : 0≤L) (hbudget : 2*L*(U:ℝ)<1)
    (hw : ∀ r∈T.image rootDen, 3*width T w r≤L/r)
    (hinterior : ∀ r∈T.image rootDen, 3*width T w r<1/(r:ℝ))
    (f : ℝ→ℂ) (hf : Continuous f) :
    (∫ x in Set.Icc (0:ℝ) 1 ∩ {x | folded T w x}, f x) =
      ∑ i∈indices T U, ∫ x in arc T w i, f x := by
  rw [arc_partition T w U L hT hL hbudget hw hinterior]
  apply integral_biUnion_finset
  · intro i hi
    exact measurableSet_Icc
  · exact arc_pairwise T w U L hT hL hbudget hw
  · intro i hi
    exact hf.integrableOn_Icc
end TwinBandSet
end

section
open Finset MeasureTheory
namespace TwinBandBudget

noncomputable def H (X : ℕ) := ⌈6*Real.sqrt (X:ℝ)⌉₊
noncomputable def R (X n q : ℕ) : ℝ := (H X:ℝ)/((q:ℝ)*n)

theorem prefix_radius (X n q : ℕ) (hX : 112896≤X)
    (hn : X≤2*n) (hn' : n≤2*X) (hq : 0<q)
    (hq' : (q:ℝ)≤3*Real.sqrt X) :
    2≤n ∧ q≤n ∧ 0<R X n q ∧ R X n q≤1/24 ∧
    1≤(n+1:ℝ)*R X n q ∧
    3/((q:ℝ)*Real.sqrt X)≤R X n q ∧ (H X:ℝ)≤7*Real.sqrt X := by
  have hXR : (112896:ℝ)≤X := by exact_mod_cast hX
  have hNR : (X:ℝ)≤2*n := by exact_mod_cast hn
  have hNR' : (n:ℝ)≤2*X := by exact_mod_cast hn'
  have hs : 336≤Real.sqrt (X:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hX
  have hs0 : 0<Real.sqrt (X:ℝ) := by linarith
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg X)
  have hn0 : 0<(n:ℝ) := by linarith
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hHlo : 6*Real.sqrt (X:ℝ)≤(H X:ℝ) := Nat.le_ceil _
  have hHhi : (H X:ℝ)≤7*Real.sqrt X := by
    have hh := Nat.ceil_lt_add_one (show 0≤6*Real.sqrt (X:ℝ) by positivity)
    change (H X:ℝ)<6*Real.sqrt X+1 at hh
    linarith
  have hqN : (q:ℝ)≤n := by
    have hh := mul_le_mul_of_nonneg_right (show (6:ℝ)≤Real.sqrt X by linarith) hs0.le
    nlinarith only [hh,hs2,hq',hNR]
  have hH0 : 0<(H X:ℝ) := by linarith
  refine ⟨by omega,by exact_mod_cast hqN,div_pos hH0 (by positivity),?_,?_,?_,hHhi⟩
  · unfold R
    apply (div_le_iff₀ (by positivity : 0<(q:ℝ)*n)).mpr
    have h1 := mul_le_mul_of_nonneg_right hq1 hn0.le
    have h2 := mul_le_mul_of_nonneg_right hs hs0.le
    nlinarith only [h1,h2,hs2,hNR,hHhi]
  · unfold R
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0<(q:ℝ)*n)).mpr
    have h1 : (q:ℝ)≤H X := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hn0.le
    linarith only [h2,show (0:ℝ)≤H X by positivity]
  · unfold R
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h1 := mul_le_mul_of_nonneg_right hHlo hs0.le
    have h2 : 3*(n:ℝ)≤(H X:ℝ)*Real.sqrt X := by nlinarith only [h1,hs2,hNR']
    calc
      3*((q:ℝ)*n) = (q:ℝ)*(3*n) := by ring
      _ ≤ (q:ℝ)*((H X:ℝ)*Real.sqrt X) := mul_le_mul_of_nonneg_left h2 hq0.le
      _ = _ := by ring

theorem log_small (x : ℝ) (hx : 1≤x) (d : ℝ) (hd : 0<d) :
    Real.log x≤x^d/d := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 d)
  rw [Real.log_rpow hx0] at h
  apply (le_div_iff₀ hd).mpr
  linarith

theorem final_budget (x A B D : ℝ) (hx : 1≤x)
    (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) :
    A*x^(53/60:ℝ) + (1+x^(1/24:ℝ))*(B*x^(11/12:ℝ)*Real.log (2*x)^4)
      + x^(-1/24:ℝ)*(D*x*Real.log (2*x)^2) ≤
    (A+2*B*320^4+D*320^2)*x^(119/120:ℝ) := by
  have hx0 : 0<x := by linarith
  have hlog : 0≤Real.log (2*x) := Real.log_nonneg (by linarith)
  have hlogb : Real.log (2*x)≤320*x^(1/160:ℝ) := by
    have hh := log_small (2*x) (by linarith) (1/160) (by norm_num)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx0.le] at hh
    have h2 : (2:ℝ)^(1/160:ℝ)≤2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by norm_num : (1/160:ℝ)≤1)
    have H := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le (1/160:ℝ))
    linarith
  have hL4 : Real.log (2*x)^4≤320^4*x^(1/40:ℝ) := by
    have hh := pow_le_pow_left₀ hlog hlogb 4
    rw [mul_pow,←Real.rpow_natCast (x^(1/160:ℝ)) 4,←Real.rpow_mul hx0.le] at hh
    norm_num at hh ⊢
    exact hh
  have hL2 : Real.log (2*x)^2≤320^2*x^(1/40:ℝ) := by
    have hh := pow_le_pow_left₀ hlog hlogb 2
    rw [mul_pow,←Real.rpow_natCast (x^(1/160:ℝ)) 2,←Real.rpow_mul hx0.le] at hh
    norm_num at hh
    have H : x^(1/80:ℝ) ≤ x^(1/40:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    calc
      _ ≤ 102400*x^(1/80:ℝ) := hh
      _ ≤ 320^2*x^(1/40:ℝ) := by norm_num; exact H
  have hp : 1≤x^(1/24:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0:ℝ)≤1/24)
  have h1 : A*x^(53/60:ℝ)≤A*x^(119/120:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hA
  have h2 : (1+x^(1/24:ℝ))*(B*x^(11/12:ℝ)*Real.log (2*x)^4)≤
      2*B*320^4*x^(119/120:ℝ) := by
    calc
      _ ≤ (2*x^(1/24:ℝ))*(B*x^(11/12:ℝ)*(320^4*x^(1/40:ℝ))) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hL4 (by positivity)) <;> positivity
      _ = 2*B*320^4*(x^(1/24:ℝ)*x^(11/12:ℝ)*x^(1/40:ℝ)) := by ring
      _ ≤ _ := by
        rw [←Real.rpow_add hx0,←Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)
  have h3 : x^(-1/24:ℝ)*(D*x*Real.log (2*x)^2)≤
      D*320^2*x^(119/120:ℝ) := by
    calc
      _ ≤ x^(-1/24:ℝ)*(D*x*(320^2*x^(1/40:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 (by positivity)) (by positivity)
      _ = D*320^2*(x^(-1/24:ℝ)*x^(1:ℝ)*x^(1/40:ℝ)) := by rw [Real.rpow_one]; ring
      _ ≤ _ := by
        rw [←Real.rpow_add hx0,←Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)
  linarith only [h1,h2,h3]

end TwinBandBudget
end

section
open Finset MeasureTheory
open GoldbachWindow (poly)
open GoldbachGRHAnalytic (errorCoeff)
open TwinBandAdapter TwinBandBudget

namespace TwinBandPrefix

noncomputable def W (X k : ℕ) : ℂ := (TwinBandSmooth.weight ((k:ℝ)/X):ℂ)


def PrefixInput (C : ℝ) : Prop :=
  ∀ (n q h : ℕ) [NeZero q], 2≤n → q≤n →
    0<(h:ℝ)/((q:ℝ)*n) → (h:ℝ)/((q:ℝ)*n)≤1/24 →
    1≤(n+1:ℝ)*((h:ℝ)/((q:ℝ)*n)) →
    (∑ j : ZMod q, ∫ t in -((h:ℝ)/((q:ℝ)*n))..((h:ℝ)/((q:ℝ)*n)),
      ‖poly (n+1) (errorCoeff j) t‖^2) ≤ C*(h:ℝ)*Real.log (n:ℝ)^4

theorem W_final (X : ℕ) (hX : 0<X) : W X (2*X)=0 := by
  unfold W
  have hXR : (X:ℝ)≠0 := by exact_mod_cast hX.ne'
  have h : ((2*X:ℕ):ℝ)/(X:ℝ)=2 := by push_cast; field_simp
  rw [h,TwinBandSmooth.weight_zero_of_outside]
  · simp
  · norm_num [Set.mem_Icc]

theorem W_diff_support (X n : ℕ) (hX : 2≤X) (h : W X n-W X (n+1)≠0) :
    X≤2*n := by
  by_contra! hn
  have h1 : n+1<X := by omega
  have hXR : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hz (k : ℕ) (hk : k<X) : W X k=0 := by
    unfold W
    rw [TwinBandSmooth.weight_zero_of_outside]
    · simp
    · have hlt : (k:ℝ)/(X:ℝ)<1 := (div_lt_one hXR).mpr (by exact_mod_cast hk)
      simp only [Set.mem_Icc,not_and_or,not_le]
      exact Or.inl hlt
  exact h (by rw [hz n (by omega),hz (n+1) h1,sub_zero])

theorem W_variation :
    ∃ V : ℝ, 0<V ∧ ∀ X : ℕ, 0<X →
      (∑ i∈range (2*X), ‖W X i-W X (i+1)‖) ≤ V := by
  obtain ⟨C,hC,h⟩ := TwinBandSmooth.weight_discrete_variation
  refine ⟨C+1,by linarith,fun X hX => ?_⟩
  have he : (∑ i∈range (2*X), ‖W X i-W X (i+1)‖)=
      ∑ i∈range (2*X), |TwinBandSmooth.weight ((i:ℝ)/X)-TwinBandSmooth.weight ((i+1:ℝ)/X)| := by
    apply sum_congr rfl
    intro i hi
    unfold W
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    push_cast
    rfl
  rw [he]
  exact (h X hX).trans (by linarith)

theorem actual_weighted_family (C : ℝ) (hC : 0<C) (hInput : PrefixInput C) :
    ∃ D : ℝ, 0<D ∧ ∀ (X q : ℕ) [NeZero q], 112896≤X →
      (q:ℝ)≤3*Real.sqrt X →
      ∀ ρ : ℝ, 0≤ρ → ρ≤3/((q:ℝ)*Real.sqrt X) →
      (∑ a∈(range q).filter (fun a=>a.Coprime q), ∫ t in -ρ..ρ,
        ‖weightedPrime (2*X) (W X) ((a:ℝ)/q+t) -
          modelCoeff q*poly (2*X+1) (W X) t‖^2) ≤
            D*Real.sqrt X*Real.log (2*(X:ℝ))^4 := by
  obtain ⟨V,hV,hvar⟩ := W_variation
  refine ⟨V^2*7*C,by positivity,?_⟩
  intro X q inst hX hq ρ hρ hρ'
  have hX0 : 0<X := by omega
  let E := C*(7*Real.sqrt (X:ℝ))*Real.log (2*(X:ℝ))^4
  have hE : 0≤E := by dsimp [E]; positivity
  have hprefix (i : ℕ) (hi : i<2*X) (hd : W X i-W X (i+1)≠0) :
      (∑ j : ZMod q, ∫ t in -ρ..ρ, ‖poly (i+1) (errorCoeff j) t‖^2) ≤ E := by
    obtain ⟨hi2,hqi,hR0,hR24,hRi,hR,hH⟩ := prefix_radius X i q hX
      (W_diff_support X i (by omega) hd) (by omega) (NeZero.pos q) hq
    have hbound := hInput i q (H X) hi2 hqi hR0 hR24 hRi
    have hlog0 : 0≤Real.log (i:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ i by omega))
    have hlog : Real.log (i:ℝ)≤Real.log (2*(X:ℝ)) := Real.log_le_log
      (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast (show i ≤ 2*X by omega))
    calc
      _ ≤ ∑ j : ZMod q, ∫ t in -(R X i q)..(R X i q),
          ‖poly (i+1) (errorCoeff j) t‖^2 := by
        apply sum_le_sum
        intro j hj
        apply intervalIntegral.integral_mono_interval (by linarith [hρ'.trans hR])
          (by linarith) (hρ'.trans hR) (Filter.Eventually.of_forall (fun t=>sq_nonneg _))
        have hc : Continuous (fun t=> ‖poly (i+1) (errorCoeff j) t‖^2) := by
          unfold poly GoldbachFourthMoment.phase
          fun_prop
        exact hc.intervalIntegrable _ _
      _ ≤ C*(H X:ℝ)*Real.log (i:ℝ)^4 := hbound
      _ ≤ E := by
        unfold E
        exact mul_le_mul (mul_le_mul_of_nonneg_left hH hC.le)
          (pow_le_pow_left₀ hlog0 hlog 4) (by positivity) (by positivity)
  have hb := weighted_reduced_family (q:=q) (2*X) (W X) (-ρ) ρ E
    (by linarith) (W_final X hX0) hprefix
  calc
    _ ≤ (∑ i∈range (2*X), ‖W X i-W X (i+1)‖)^2*E := hb
    _ ≤ V^2*E := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun _ _=>norm_nonneg _)) (hvar X hX0) 2) hE
    _ = _ := by unfold E; ring

end TwinBandPrefix
end

section
open Finset MeasureTheory
open TwinBandSet
namespace TwinBandTransport

theorem near_periodic (q : ℕ) (R x : ℝ) : near q R (x+1) ↔ near q R x := by
  constructor
  · rintro ⟨a,ha,hc,j,h⟩
    refine ⟨a,ha,hc,j-1,?_⟩
    push_cast
    convert h using 2 <;> ring
  · rintro ⟨a,ha,hc,j,h⟩
    refine ⟨a,ha,hc,j+1,?_⟩
    push_cast
    convert h using 2 <;> ring

theorem folded_periodic (T : Finset ℕ) (w : ℕ→ℝ) (x : ℝ) :
    folded T w (x+1) ↔ folded T w x := by
  unfold folded
  simp only [near_periodic]

theorem near_measurable (q : ℕ) (R : ℝ) : MeasurableSet {x : ℝ | near q R x} := by
  classical
  have he : {x : ℝ | near q R x} =
    ⋃ a : ℕ, ⋃ (_ : a<q), ⋃ (_ : a.Coprime q), ⋃ j : ℤ,
      {x : ℝ | |x-(a:ℝ)/q-j|≤R} := by
    ext x
    simp [near, and_left_comm]
  rw [he]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro ha
  apply MeasurableSet.iUnion
  intro hc
  apply MeasurableSet.iUnion
  intro j
  apply measurableSet_le (g := fun _ => R) _ measurable_const
  fun_prop

theorem folded_measurable (T : Finset ℕ) (w : ℕ→ℝ) : MeasurableSet {x | folded T w x} := by
  classical
  have he : {x | folded T w x} =
    ⋃ r : ℕ, ⋃ (_ : r∈T.image rootDen), {x | near r (3*width T w r) x} := by
    ext x
    simp [folded]
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  apply MeasurableSet.iUnion
  intro hr
  exact near_measurable _ _

theorem original_fold_integral (T : Finset ℕ) (w : ℕ→ℝ) (hT : ∀ q∈T, 0<q)
    (f : ℝ→ℂ) (hf : Continuous f) (hp : Function.Periodic f (1/3)) :
    (∫ t in Set.Icc (0:ℝ) 1 ∩ {x | source T w x}, f t) =
    ∫ x in Set.Icc (0:ℝ) 1 ∩ {x | folded T w x}, f (x/3) := by
  let D := {x | folded T w x}
  let g := fun x : ℝ => f (x/3)
  have hD : MeasurableSet D := folded_measurable _ _
  have hS : {x | source T w x} = (fun x : ℝ => 3*x) ⁻¹' D := by
    ext x
    exact fold_source T w hT x
  have hSm : MeasurableSet {x | source T w x} := by
    rw [hS]
    exact (show Measurable (fun x : ℝ => 3*x) by fun_prop) hD
  have hg : Continuous g := hf.comp (continuous_id.div_const _)
  have hgp : Function.Periodic g 1 := by
    intro x
    change f ((x+1)/3)=f (x/3)
    rw [add_div,hp]
  rw [←setIntegral_indicator hSm,←setIntegral_indicator hD,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have he : (fun t => ({x | source T w x} : Set ℝ).indicator f t) =
    fun t => D.indicator g (3*t) := by
    funext t
    rw [hS]
    by_cases ht : 3*t∈D
    · rw [Set.indicator_of_mem (show t∈(fun x : ℝ=>3*x)⁻¹' D from ht),Set.indicator_of_mem ht]
      dsimp [g]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (show t∉(fun x : ℝ=>3*x)⁻¹' D from ht),Set.indicator_of_notMem ht]
  rw [he]
  exact TwinBandPeriodic.indicator_fold_period D g hD (folded_periodic T w) hg hgp

theorem folded_cell_to_lift (f : ℝ→ℂ) (c W : ℝ) (hW : 0≤W) :
    (∫ x in Set.Icc (c-3*W) (c+3*W), f (x/3)) =
      3 • (∫ β in -W..W, f (c/3+β)) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_div _ (by norm_num : (3:ℝ)≠0)]
  have h1 : (c-3*W)/3=c/3+(-W) := by ring
  have h2 : (c+3*W)/3=c/3+W := by ring
  rw [h1,h2,←intervalIntegral.integral_comp_add_left f (c/3)]
  norm_num [←Nat.cast_smul_eq_nsmul ℝ]

end TwinBandTransport

namespace TwinBandTransport
def red (r : ℕ) : Finset ℕ := (range r).filter (fun a => a.Coprime r)

theorem red_three_perm {M : Type*} [AddCommMonoid M] (r : ℕ)
    (hr : 0 < r) (hc : (3:ℕ).Coprime r) (f : ℕ → M) :
    (∑ a∈red r,f ((3*a) % r)) = ∑ b∈red r,f b := by
  apply Finset.sum_bij (fun a _ => (3*a) % r)
  · intro a ha
    obtain ⟨ha,hac⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr),BandGeometry.mod_coprime (hc.mul_left hac)⟩
  · intro a ha b hb he
    have ham := mem_range.mp (mem_filter.mp ha).1
    have hbm := mem_range.mp (mem_filter.mp hb).1
    have h : 3*a ≡ 3*b [MOD r] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one h).eq_of_lt_of_lt ham hbm
  · intro b hb
    obtain ⟨hb,hbc⟩ := mem_filter.mp hb
    have hb' := mem_range.mp hb
    obtain ⟨k,hk,hd,_⟩ := BandGeometry.unique_third_cancellation b r hc
    let a := (b+k*r)/3
    have he : 3*a=b+k*r := by
      dsimp [a]
      have H := Nat.div_mul_cancel hd
      omega
    have ha : a<r := by
      have H := Nat.mul_le_mul_right r (show k≤2 by omega)
      omega
    have hac : a.Coprime r := by
      apply Nat.Coprime.of_dvd_left (show a ∣ 3*a from dvd_mul_left a 3)
      rw [he,show k*r=r*k by ring,Nat.coprime_add_mul_left_left]
      exact hbc
    refine ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,hac⟩,?_⟩
    rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb']
  · intro a ha; rfl

noncomputable def base (r a : ℕ) : ℝ := if 3 ∣ r then (a:ℝ)/(3*(r:ℝ)) else (a:ℝ)/r

theorem reindex_lifts (r : ℕ) (hr : 0 < r) (f : ℝ→ℂ)
    (hp : Function.Periodic f (1/3)) (W : ℝ) :
    (∑ b∈red r, ∫ β in -W..W, f ((b:ℝ)/r/3+β)) =
      ∑ a∈red r, ∫ β in -W..W, f (base r a+β) := by
  by_cases hd : 3∣r
  · apply sum_congr rfl
    intro a ha
    unfold base
    rw [if_pos hd]
    congr 1
    funext β
    congr 1
    ring
  · have hc := Nat.prime_three.coprime_iff_not_dvd.mpr hd
    rw [←red_three_perm r hr hc]
    apply sum_congr rfl
    intro a ha
    have hR : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
    have he : (a:ℝ)/r = (((3*a) % r:ℕ):ℝ)/r/3 + (((3*a)/r:ℕ):ℝ)/3 := by
      have H : (((3*a) % r:ℕ):ℝ)+(r:ℝ)*(((3*a)/r:ℕ):ℝ)=3*(a:ℝ) := by
        exact_mod_cast Nat.mod_add_div (3*a) r
      field_simp
      linarith
    apply intervalIntegral.integral_congr
    intro β hβ
    rw [base,if_neg hd,he]
    have H := hp.nat_mul ((3*a)/r)
    have h := H ((((3*a) % r:ℕ):ℝ)/r/3+β)
    convert h.symm using 1
    congr 1
    ring

end TwinBandTransport
end

section
open Finset MeasureTheory
open TwinBandTransport TwinBandAdapter TwinBandOrbit
namespace TwinBandShift

def den (r j : ℕ) : ℕ := if 3∣r ∨ j≠0 then 3*r else r

def num (r a j : ℕ) : ℕ :=
  if 3∣r then a+j*r else if j=0 then a else (3*a+j*r) % (3*r)

theorem shift_mem (r a j : ℕ) (hr : 0 < r) (ha : a∈red r) (hj : j < 3) :
    num r a j ∈ red (den r j) := by
  obtain ⟨ha,hac⟩ := mem_filter.mp ha
  have hal := mem_range.mp ha
  by_cases hd : 3∣r
  · simp only [num,den,hd,true_or,if_true]
    have h3 := hac.of_dvd_right hd
    have hc := h3.mul_right hac
    refine mem_filter.mpr ⟨mem_range.mpr ?_,BandGeometry.shifted_coprime_nine a r j hc hd⟩
    have H := Nat.mul_le_mul_right r (show j≤2 by omega)
    omega
  · by_cases hj0 : j=0
    · simp [num,den,hd,hj0,red,hal]; exact hac
    · simp only [num,den,hd,false_or,hj0,if_pos hj0,if_true,if_false]
      have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr hd
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
        BandGeometry.mod_coprime (BandGeometry.shifted_coprime_not_three a r j hac h3 (by omega) hj)⟩

theorem shift_inj (r j : ℕ) : Set.InjOn (fun a=>num r a j) ↑(red r) := by
  intro a ha b hb he
  have hal := mem_range.mp (mem_filter.mp ha).1
  have hbl := mem_range.mp (mem_filter.mp hb).1
  by_cases hd : 3∣r
  · simp [num,hd] at he
    exact he
  · by_cases hj0 : j=0
    · simpa [num,hd,hj0] using he
    · simp only [num,hd,hj0,if_false] at he
      have h : 3*a+j*r ≡ 3*b+j*r [MOD 3*r] := he
      exact ((Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0))
        (Nat.ModEq.add_right_cancel' (j*r) h)).eq_of_lt_of_lt hal hbl

theorem shift_period (P : ℝ→ℂ) (hp : Function.Periodic P 1)
    (r a j : ℕ) (hr : 0 < r) (β : ℝ) :
    P (base r a+β+(j:ℝ)/3)=P ((num r a j:ℝ)/den r j+β) := by
  have hR : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  by_cases hd : 3∣r
  · simp only [base,num,den,hd,true_or,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    field_simp
    ring
  · by_cases hj0 : j=0
    · simp [base,num,den,hd,hj0]
    · simp only [base,num,den,hd,false_or,hj0,if_pos hj0,if_true,if_false,Nat.cast_mul,Nat.cast_ofNat]
      let k := (3*a+j*r)/(3*r)
      have he : (((3*a+j*r) % (3*r):ℕ):ℝ)+(3*(r:ℝ))*(k:ℝ)=3*(a:ℝ)+(j:ℝ)*r := by
        dsimp [k]
        exact_mod_cast Nat.mod_add_div (3*a+j*r) (3*r)
      have h := (hp.nat_mul k) ((((3*a+j*r) % (3*r):ℕ):ℝ)/(3*(r:ℝ))+β)
      convert h using 1
      congr 1
      field_simp
      nlinarith only [he]

theorem shift_model (r j : ℕ) :
    modelCoeff (den r j) =
      if 3∣r then 0 else if j=0 then modelCoeff r else -modelCoeff r/2 := by
  by_cases hd : 3∣r
  · simp [den,hd,modelCoeff_nine r hd]
  · by_cases hj : j=0
    · simp [den,hd,hj]
    · simp [den,hd,hj,modelCoeff_three r (Nat.prime_three.coprime_iff_not_dvd.mpr hd)]

theorem shifted_family (P K : ℝ→ℂ) (hp : Function.Periodic P 1)
    (r j : ℕ) (hr : 0 < r) (hj : j < 3) (W B : ℝ) (hW : 0≤W)
    (hE : ∀ q : ℕ, q=r ∨ q=3*r →
      (∑ a∈red q, ∫ β in -W..W, ‖P ((a:ℝ)/q+β)-modelCoeff q*K β‖^2) ≤ B) :
    (∑ a∈red r, ∫ β in -W..W,
      ‖P (base r a+β+(j:ℝ)/3)-modelCoeff (den r j)*K β‖^2) ≤ B := by
  simp_rw [shift_period P hp r _ j hr]
  let q := den r j
  have he := Finset.sum_image (f := fun a : ℕ =>
    ∫ β in -W..W, ‖P ((a:ℝ)/q+β)-modelCoeff q*K β‖^2) (shift_inj r j)
  change (∑ a∈red r, ∫ β in -W..W, ‖P ((num r a j:ℝ)/q+β)-modelCoeff q*K β‖^2) ≤ B
  rw [←he]
  have hs : (red r).image (fun a=>num r a j) ⊆ red q := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact shift_mem r b j hr hb hj
  apply (sum_le_sum_of_subset_of_nonneg hs (fun a ha hna =>
    intervalIntegral.integral_nonneg (by linarith) (fun t _=>sq_nonneg _))).trans
  apply hE q
  unfold q den
  split <;> simp

end TwinBandShift

namespace TwinBandShift

noncomputable def Pclass (P : ℝ→ℂ) (c : ℕ) (t : ℝ) :=
  project c (fun j => P (t+(j:ℝ)/3))

noncomputable def baseModel (r : ℕ) (K : ℝ→ℂ) (β : ℝ) :=
  if 3∣r then 0 else modelCoeff r/2*K β

theorem model_projection (r c : ℕ) (hc : c=1 ∨ c=2) (K : ℂ) :
    project c (fun j => modelCoeff (den r j)*K) =
      if 3∣r then 0 else modelCoeff r/2*K := by
  have he : project c (fun j => modelCoeff (den r j)*K) =
      project c (fun j => modelCoeff (den r j))*K := by
    unfold project
    simp_rw [←mul_assoc,←Finset.sum_mul]
    ring
  rw [he]
  simp_rw [shift_model]
  by_cases hd : 3∣r
  · simp [hd,project]
  · simp only [hd,if_false]
    rw [project_model_one_two (modelCoeff r) c hc]

theorem projected_family (P K : ℝ→ℂ) (hp : Function.Periodic P 1)
    (hP : Continuous P) (hK : Continuous K)
    (r c : ℕ) (hr : 0 < r) (hc : c=1 ∨ c=2) (W B : ℝ) (hW : 0≤W)
    (hE : ∀ q : ℕ, q=r ∨ q=3*r →
      (∑ a∈red q, ∫ β in -W..W, ‖P ((a:ℝ)/q+β)-modelCoeff q*K β‖^2) ≤ B) :
    (∑ a∈red r, ∫ β in -W..W,
      ‖Pclass P c (base r a+β)-baseModel r K β‖^2) ≤ B := by
  have hl (a : ℕ) :
      (∫ β in -W..W, ‖Pclass P c (base r a+β)-baseModel r K β‖^2) ≤
        (∑ j∈range 3, ∫ β in -W..W,
          ‖P (base r a+β+(j:ℝ)/3)-modelCoeff (den r j)*K β‖^2)/3 := by
    have he (β : ℝ) :
        Pclass P c (base r a+β)-baseModel r K β =
          project c (fun j => P (base r a+β+(j:ℝ)/3)-modelCoeff (den r j)*K β) := by
      unfold Pclass baseModel
      rw [←model_projection r c hc,project_sub]
    simp_rw [he]
    apply project_integral_sq c _ _ _ (by linarith)
    intro j
    exact (hP.comp ((continuous_const.add continuous_id).add continuous_const)).sub
      (continuous_const.mul hK)
  calc
    _ ≤ ∑ a∈red r, (∑ j∈range 3, ∫ β in -W..W,
        ‖P (base r a+β+(j:ℝ)/3)-modelCoeff (den r j)*K β‖^2)/3 :=
      sum_le_sum fun a ha=>hl a
    _ = (∑ j∈range 3, ∑ a∈red r, ∫ β in -W..W,
        ‖P (base r a+β+(j:ℝ)/3)-modelCoeff (den r j)*K β‖^2)/3 := by
      rw [←Finset.sum_div,Finset.sum_comm]
    _ ≤ (∑ _j∈range 3,B)/3 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply sum_le_sum
      intro j hj
      exact shifted_family P K hp r j hr (mem_range.mp hj) W B hW hE
    _ = B := by simp

end TwinBandShift
end

section
open Finset MeasureTheory
open TwinBandSet TwinBandTransport TwinBandShift TwinBandProjection TwinBandAdapter
namespace TwinBandAggregate

def baseDen (r : ℕ) : ℕ := if 3∣r then 3*r else r

theorem baseDen_root (r : ℕ) : rootDen (baseDen r)=r := by
  by_cases h : 3∣r
  · simp [baseDen,rootDen,h,Nat.dvd_mul_right]
  · simp [baseDen,rootDen,h]

theorem baseDen_le (r U : ℕ) (hr : r≤U) : baseDen r≤3*U := by
  unfold baseDen
  split <;> omega

theorem base_eq (r a : ℕ) : base r a=(a:ℝ)/baseDen r := by
  by_cases h : 3∣r <;> simp [base,baseDen,h]

theorem base_coprime (r a : ℕ) (hc : a.Coprime r) :
    a.Coprime (baseDen r) := by
  by_cases h : 3∣r
  · rw [baseDen,if_pos h]
    exact (hc.of_dvd_right h).mul_right hc
  · simpa only [baseDen,if_neg h] using hc

theorem sum_indices {M : Type*} [AddCommMonoid M] (T : Finset ℕ) (U : ℕ)
    (hU : ∀ r∈T.image rootDen,r≤U) (f : ℕ×ℕ→M) :
    (∑ i∈indices T U,f i)=∑ r∈T.image rootDen,∑ a∈red r,f (r,a) := by
  classical
  unfold indices
  rw [Finset.sum_filter]
  refine (Finset.sum_product (T.image rootDen) (range U) (fun a => if a.2 < a.1 ∧ Nat.Coprime a.2 a.1 then f a else 0)).trans ?_
  apply sum_congr rfl
  intro r hr
  simp only
  rw [←Finset.sum_filter]
  have he : (range U).filter (fun a=>a<r ∧ a.Coprime r)=red r := by
    ext a
    simp [red]
    intro h1 h2
    exact lt_of_lt_of_le h1 (hU r hr)
  rw [he]

noncomputable def baseArc (T : Finset ℕ) (w : ℕ→ℝ) (i : ℕ×ℕ) : Set ℝ :=
  Set.Icc (base i.1 i.2-width T w i.1) (base i.1 i.2+width T w i.1)

theorem baseArc_interior (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ)
    (hT : ∀ r∈T.image rootDen,2≤r)
    (hW : ∀ r∈T.image rootDen,width T w r<1/(baseDen r:ℝ))
    (i : ℕ×ℕ) (hi : i∈indices T U) :
    baseArc T w i ⊆ Set.Ioo 0 1 := by
  obtain ⟨r,a⟩ := i
  obtain ⟨hp,ha,hc⟩ := mem_filter.mp hi
  have hr := (mem_product.mp hp).1
  have hpos : 0<a := by
    by_contra! h
    have he : a=0 := by omega
    subst a
    simp at hc
    have := hT r hr
    omega
  have hden : r≤baseDen r := by unfold baseDen; split <;> omega
  unfold baseArc
  rw [base_eq]
  exact BandGeometry.arc_interior a (baseDen r) hpos (ha.trans_le hden) _ (hW r hr)

theorem baseArc_disjoint (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ) (L : ℝ)
    (hT : ∀ r∈T.image rootDen,2≤r ∧ r≤U)
    (hL : 0≤L) (hbudget : 2*L*(3*U:ℕ)<1)
    (hW : ∀ r∈T.image rootDen,width T w r≤L/baseDen r) :
    (↑(indices T U) : Set (ℕ×ℕ)).PairwiseDisjoint (baseArc T w) := by
  intro i hi j hj hij
  obtain ⟨r,a⟩ := i
  obtain ⟨s,b⟩ := j
  obtain ⟨hiP,ha,hac⟩ := mem_filter.mp hi
  obtain ⟨hjP,hb,hbc⟩ := mem_filter.mp hj
  have hr := (mem_product.mp hiP).1
  have hs := (mem_product.mp hjP).1
  have hr0 : 0<baseDen r := by
    have := (hT r hr).1
    unfold baseDen; split <;> omega
  have hs0 : 0<baseDen s := by
    have := (hT s hs).1
    unfold baseDen; split <;> omega
  have hn : a*baseDen s ≠ b*baseDen r := by
    intro he
    obtain ⟨hd,hab⟩ := reduced_unique (baseDen r) a (baseDen s) b hr0
      (base_coprime r a hac) (base_coprime s b hbc) he
    have H := congrArg rootDen hd
    rw [baseDen_root,baseDen_root] at H
    exact hij (Prod.ext H hab)
  unfold baseArc
  simp only [base_eq]
  exact BandGeometry.reduced_arcs_disjoint a b (baseDen r) (baseDen s) (3*U)
    hr0 hs0 (baseDen_le r U (hT r hr).2) (baseDen_le s U (hT s hs).2)
    L _ _ hL hbudget (hW r hr) (hW s hs) hn

theorem baseArc_integral (T : Finset ℕ) (w : ℕ→ℝ) (i : ℕ×ℕ) (f : ℝ→ℂ)
    (hW : 0≤width T w i.1) :
    (∫ t in baseArc T w i,f t) =
      ∫ β in -(width T w i.1)..(width T w i.1),f (base i.1 i.2+β) := by
  unfold baseArc
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left]
  congr 1 <;> ring

theorem original_base_integral (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ) (L : ℝ)
    (hT0 : ∀ q∈T,0<q) (hT : ∀ r∈T.image rootDen,2≤r ∧ r≤U)
    (hL : 0≤L) (hbudget : 2*L*(U:ℝ)<1)
    (hw : ∀ r∈T.image rootDen,3*width T w r≤L/r)
    (hinterior : ∀ r∈T.image rootDen,3*width T w r<1/(r:ℝ))
    (hW : ∀ r∈T.image rootDen,0≤width T w r)
    (f : ℝ→ℂ) (hf : Continuous f) (hp : Function.Periodic f (1/3)) :
    (∫ t in Set.Icc (0:ℝ) 1 ∩ {x | source T w x}, f t) =
      3 • (∑ i∈indices T U,∫ t in baseArc T w i,f t) := by
  rw [original_fold_integral T w hT0 f hf hp,
    folded_integral_partition T w U L hT hL hbudget hw hinterior (fun x=>f (x/3)) (by fun_prop)]
  have he : (∑ i∈indices T U,∫ x in arc T w i,f (x/3)) =
      ∑ i∈indices T U, 3 • (∫ β in -(width T w i.1)..(width T w i.1),
        f ((i.2:ℝ)/i.1/3+β)) := by
    apply sum_congr rfl
    intro i hi
    have hr := (mem_product.mp (mem_filter.mp hi).1).1
    exact folded_cell_to_lift f _ _ (hW i.1 hr)
  rw [he,←Finset.smul_sum,
    sum_indices T U (fun r hr=>(hT r hr).2),
    sum_indices T U (fun r hr=>(hT r hr).2)]
  congr 1
  apply sum_congr rfl
  intro r hr
  simp only [Prod.fst,Prod.snd]
  rw [reindex_lifts r (by have := (hT r hr).1; omega) f hp]
  apply sum_congr rfl
  intro a ha
  exact (baseArc_integral T w (r,a) f (hW r hr)).symm

end TwinBandAggregate
end

section
open Finset MeasureTheory
open TwinBandSet TwinBandTransport TwinBandShift TwinBandProjection TwinBandAdapter TwinBandAggregate
namespace TwinBandFinal

theorem kernel_local (K : ℝ→ℂ) (hK : Continuous K) (hp : Function.Periodic K 1)
    (W D : ℝ) (hW : 0≤W) (hW2 : 2*W≤1)
    (hD : (∫ t in (0:ℝ)..1, ‖K t‖^2)≤D) :
    (∫ t in -W..W, ‖K t‖^2)≤D := by
  have hper : Function.Periodic (fun t=>‖K t‖^2) 1 := by intro t; change ‖K (t+1)‖^2=‖K t‖^2; rw [hp t]
  calc
    _ ≤ ∫ t in -W..(-W+1), ‖K t‖^2 := by
      apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Filter.Eventually.of_forall (fun t=>sq_nonneg _))
      exact (hK.norm.pow 2).intervalIntegrable _ _
    _ = ∫ t in (0:ℝ)..1, ‖K t‖^2 := by simpa using hper.intervalIntegral_add_eq (-W) 0
    _ ≤ _ := hD

noncomputable def modelFun (T : Finset ℕ) (w : ℕ→ℝ) (K : ℝ→ℂ)
    (i : ℕ×ℕ) (t : ℝ) := baseModel i.1 K (t-base i.1 i.2)

theorem modelFun_cont (T : Finset ℕ) (w : ℕ→ℝ) (K : ℝ→ℂ)
    (hK : Continuous K) (i : ℕ×ℕ) : Continuous (modelFun T w K i) := by
  unfold modelFun baseModel
  split
  · exact continuous_const
  · exact continuous_const.mul (hK.comp (continuous_id.sub continuous_const))

theorem model_tail_one (K : ℝ→ℂ) (hK : Continuous K)
    (hp : Function.Periodic K 1) (D : ℝ) (hD0 : 0≤D)
    (hD : (∫ t in (0:ℝ)..1, ‖K t‖^2)≤D)
    (r : ℕ) (hr : 0<r) (W : ℝ) (hW : 0≤W) (hW2 : 2*W≤1) :
    ‖∑ a∈red r, ∫ β in -W..W,
       baseModel r K β*star (baseModel r K β)*e (-2*(base r a+β))‖ ≤
      D/(2*(r.totient:ℝ)^2) := by
  by_cases hd : 3∣r
  · simp [baseModel,hd]
    positivity
  · simp only [baseModel,base,hd,if_false]
    change ‖∑ a∈(range r).filter (fun a=>a.Coprime r), ∫ β in -W..W,
      (modelCoeff r/2*K β)*star (modelCoeff r/2*K β)*e (-2*((a:ℝ)/r+β))‖ ≤ _
    rw [TwinBandOrbit.signed_model_sum, norm_mul,norm_star]
    have hRam := TwinBandRamanujan.fixed_shift_ram_uniform r
    have hφ : 0<(r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
    have hμ := modelCoeff_norm r hr
    have hI := kernel_local K hK hp W D hW hW2 hD
    let A := ‖modelCoeff r‖^2/4
    have hA : 0≤A := by dsimp [A]; positivity
    have hnorm (t : ℝ) : ‖(modelCoeff r/2*K t)*star (modelCoeff r/2*K t)*e (-2*t)‖ =
        A*‖K t‖^2 := by
      simp only [norm_mul,norm_star,e_norm,norm_div,Complex.norm_ofNat,mul_one]
      dsimp [A]
      ring
    have hI' : ‖∫ β in -W..W,(modelCoeff r/2*K β)*star (modelCoeff r/2*K β)*e (-2*β)‖≤A*D := by
      calc
        _ ≤ ∫ β in -W..W,‖(modelCoeff r/2*K β)*star (modelCoeff r/2*K β)*e (-2*β)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = A*(∫ β in -W..W,‖K β‖^2) := by simp_rw [hnorm,intervalIntegral.integral_const_mul]
        _ ≤ A*D := mul_le_mul_of_nonneg_left hI hA
    have hA' : A≤1/(4*(r.totient:ℝ)^2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hμ 2
      dsimp [A]
      rw [div_pow,one_pow] at h
      apply (le_div_iff₀ (by positivity)).mpr
      have H := (le_div_iff₀ (by positivity : 0<(r.totient:ℝ)^2)).mp h
      calc
        ‖modelCoeff r‖^2/4*(4*(r.totient:ℝ)^2) = ‖modelCoeff r‖^2*(r.totient:ℝ)^2 := by ring
        _ ≤ 1 := H
    calc
      _ ≤ 2*(A*D) := mul_le_mul hRam hI' (norm_nonneg _) (by norm_num)
      _ ≤ 2*(1/(4*(r.totient:ℝ)^2)*D) := by gcongr
      _ = _ := by field_simp; ring

theorem baseArc_integral_real (T : Finset ℕ) (w : ℕ→ℝ) (i : ℕ×ℕ)
    (f : ℝ→ℝ) (hW : 0≤width T w i.1) :
    (∫ t in baseArc T w i,f t) =
      ∫ β in -(width T w i.1)..(width T w i.1),f (base i.1 i.2+β) := by
  unfold baseArc
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left]
  congr 1

theorem model_total (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ) (Q : ℝ)
    (hQ : 0<Q) (hT : ∀ r∈T.image rootDen,Q≤r ∧ r≤U)
    (hW : ∀ r∈T.image rootDen,0≤width T w r ∧ 2*width T w r≤1)
    (K : ℝ→ℂ) (hK : Continuous K) (hp : Function.Periodic K 1)
    (D : ℝ) (hD0 : 0≤D)
    (hD : (∫ t in (0:ℝ)..1, ‖K t‖^2)≤D) :
    ‖∑ i∈indices T U,∫ t in baseArc T w i,
      modelFun T w K i t*star (modelFun T w K i t)*e (-2*t)‖ ≤
        2*D*(U+1:ℝ)*Q^(-4/3:ℝ) := by
  rw [sum_indices T U (fun r hr=>(hT r hr).2)]
  calc
    _ ≤ ∑ r∈T.image rootDen, ‖∑ a∈red r, ∫ t in baseArc T w (r,a),
        modelFun T w K (r,a) t*star (modelFun T w K (r,a) t)*e (-2*t)‖ := norm_sum_le _ _
    _ ≤ ∑ r∈T.image rootDen, D/(2*(r.totient:ℝ)^2) := by
      apply sum_le_sum
      intro r hr
      have hr0 : 0<r := by
        have H : (0:ℝ)<r := hQ.trans_le (hT r hr).1
        exact_mod_cast H
      have he : (∑ a∈red r, ∫ t in baseArc T w (r,a),
        modelFun T w K (r,a) t*star (modelFun T w K (r,a) t)*e (-2*t)) =
        ∑ a∈red r, ∫ β in -(width T w r)..(width T w r),
          baseModel r K β*star (baseModel r K β)*e (-2*(base r a+β)) := by
        apply sum_congr rfl
        intro a ha
        rw [baseArc_integral T w (r,a) _ (hW r hr).1]
        apply intervalIntegral.integral_congr
        intro β hβ
        simp [modelFun]
      rw [he]
      exact model_tail_one K hK hp D hD0 hD r hr0 _ (hW r hr).1 (hW r hr).2
    _ = (D/2)*(∑ r∈T.image rootDen,1/((r.totient:ℝ)^2)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro r hr
      ring
    _ ≤ (D/2)*(4*(U+1:ℝ)*Q^(-4/3:ℝ)) :=
      mul_le_mul_of_nonneg_left (TwinBandArithmetic.totient_inverse_square_band _ Q U hQ hT) (by positivity)
    _ = _ := by ring

end TwinBandFinal

namespace TwinBandFinal

theorem class_cont (P : ℝ→ℂ) (hP : Continuous P) (c : ℕ) : Continuous (Pclass P c) := by
  unfold Pclass TwinBandOrbit.project
  exact (continuous_finsetSum _ (fun j hj=>continuous_const.mul
    (hP.comp (continuous_id.add continuous_const)))).div_const _

theorem total_error (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ)
    (hT : ∀ r∈T.image rootDen,2≤r ∧ r≤U)
    (hW : ∀ r∈T.image rootDen,0≤width T w r)
    (P K : ℝ→ℂ) (hP : Continuous P) (hK : Continuous K) (hp : Function.Periodic P 1)
    (B : ℝ) (hB : 0≤B) (c : ℕ) (hc : c=1 ∨ c=2)
    (hE : ∀ r∈T.image rootDen, ∀ q : ℕ, q=r ∨ q=3*r →
      (∑ a∈red q, ∫ β in -(width T w r)..(width T w r),
        ‖P ((a:ℝ)/q+β)-modelCoeff q*K β‖^2) ≤ B) :
    (∑ i∈indices T U,∫ t in baseArc T w i,
      ‖Pclass P c t-modelFun T w K i t‖^2) ≤ (U+1:ℝ)*B := by
  rw [sum_indices T U (fun r hr=>(hT r hr).2)]
  calc
    _ ≤ ∑ _r∈T.image rootDen,B := by
      apply sum_le_sum
      intro r hr
      have h := projected_family P K hp hP hK r c (by have := (hT r hr).1; omega)
        hc (width T w r) B (hW r hr) (hE r hr)
      have he : (∑ a∈red r,∫ t in baseArc T w (r,a),
        ‖Pclass P c t-modelFun T w K (r,a) t‖^2) =
        ∑ a∈red r, ∫ β in -(width T w r)..(width T w r),
          ‖Pclass P c (base r a+β)-baseModel r K β‖^2 := by
        apply sum_congr rfl
        intro a ha
        rw [baseArc_integral_real T w (r,a) _ (hW r hr)]
        apply intervalIntegral.integral_congr
        intro β hβ
        simp [modelFun]
      rw [he]
      exact h
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hcard : (T.image rootDen).card≤U+1 := by
        have hs : T.image rootDen ⊆ range (U+1) :=
          fun r hr=>mem_range.mpr (by have := (hT r hr).2; omega)
        simpa using card_le_card hs
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast hcard


theorem band_bound (T : Finset ℕ) (w : ℕ→ℝ) (U : ℕ) (L Q : ℝ)
    (hT0 : ∀ q∈T,0<q)
    (hT : ∀ r∈T.image rootDen,2≤r ∧ r≤U)
    (hQ : 0<Q) (hQle : ∀ r∈T.image rootDen,Q≤r)
    (hL : 0≤L) (hbudget : 2*L*(U:ℝ)<1)
    (hbudget' : 2*L*(3*U:ℕ)<1)
    (hW : ∀ r∈T.image rootDen,0≤width T w r ∧ 2*width T w r≤1)
    (hfold : ∀ r∈T.image rootDen,3*width T w r≤L/r)
    (hfold' : ∀ r∈T.image rootDen,3*width T w r<1/(r:ℝ))
    (hbase : ∀ r∈T.image rootDen,width T w r≤L/baseDen r)
    (hbase' : ∀ r∈T.image rootDen,width T w r<1/(baseDen r:ℝ))
    (P K : ℝ→ℂ) (hP : Continuous P) (hK : Continuous K)
    (hp : Function.Periodic P 1) (hk : Function.Periodic K 1)
    (hperiod : Function.Periodic (fun t=>Pclass P 1 t*star (Pclass P 2 t)*e (-2*t)) (1/3))
    (B D G η : ℝ) (hB : 0≤B) (hD0 : 0≤D) (hη : 0<η)
    (hD : (∫ t in (0:ℝ)..1,‖K t‖^2)≤D)
    (hG : (∫ t in (0:ℝ)..1,‖Pclass P 1 t‖^2+‖Pclass P 2 t‖^2)≤G)
    (hE : ∀ r∈T.image rootDen, ∀ q : ℕ, q=r ∨ q=3*r →
      (∑ a∈red q, ∫ β in -(width T w r)..(width T w r),
        ‖P ((a:ℝ)/q+β)-modelCoeff q*K β‖^2) ≤ B) :
    ‖∫ t in Set.Icc (0:ℝ) 1 ∩ {x | source T w x},
        Pclass P 1 t*star (Pclass P 2 t)*e (-2*t)‖ ≤
      3*(2*D*(U+1:ℝ)*Q^(-4/3:ℝ) + (1+η⁻¹)*(2*(U+1:ℝ)*B)+η*G) := by
  let I := indices T U
  let A := baseArc T w
  let F := Pclass P 1
  let G₂ := Pclass P 2
  let M := modelFun T w K
  let osc := fun t : ℝ=>e (-2*t)
  let actual := fun t=>F t*star (G₂ t)*osc t
  let modeled := fun i t=>M i t*star (M i t)*osc t
  let diff := fun i t=>(F t*star (G₂ t)-M i t*star (M i t))*osc t
  have hF : Continuous F := class_cont P hP 1
  have hG₂ : Continuous G₂ := class_cont P hP 2
  have ho : Continuous osc := by unfold osc e; fun_prop
  have ha : Continuous actual := (hF.mul hG₂.star).mul ho
  have hm (i : ℕ×ℕ) : Continuous (M i) := modelFun_cont T w K hK i
  have hms (i : ℕ×ℕ) : Continuous (modeled i) := ((hm i).mul (hm i).star).mul ho
  have hsub : ∀ i∈I,A i ⊆ Set.Ioc 0 1 := by
    intro i hi t ht
    have h := baseArc_interior T w U (fun r hr=>(hT r hr).1) hbase' i hi ht
    exact ⟨h.1,h.2.le⟩
  have hdisj := baseArc_disjoint T w U L hT hL hbudget' hbase
  have hcross := TwinBandCross.cross_integral_budget I A (fun i hi=>measurableSet_Icc)
    hsub hdisj F G₂ M M osc hF hG₂ (fun i _=>hm i) (fun i _=>hm i) ho
    (fun t=>le_of_eq (e_norm _)) η hη
  have hE1 := total_error T w U hT (fun r hr=>(hW r hr).1) P K hP hK hp B hB 1 (Or.inl rfl) hE
  have hE2 := total_error T w U hT (fun r hr=>(hW r hr).1) P K hP hK hp B hB 2 (Or.inr rfl) hE
  have hErr : (∑ i∈I, ∫ t in A i,‖F t-M i t‖^2+‖G₂ t-M i t‖^2)≤
      2*(U+1:ℝ)*B := by
    have he : (∑ i∈I, ∫ t in A i,‖F t-M i t‖^2+‖G₂ t-M i t‖^2)=
        (∑ i∈I, ∫ t in A i,‖F t-M i t‖^2)+(∑ i∈I, ∫ t in A i,‖G₂ t-M i t‖^2) := by
      rw [←Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      exact integral_add ((hF.sub (hm i)).norm.pow 2).integrableOn_Icc
        ((hG₂.sub (hm i)).norm.pow 2).integrableOn_Icc
    rw [he]
    change (∑ i∈indices T U,∫ t in baseArc T w i,‖Pclass P 1 t-modelFun T w K i t‖^2)+
      (∑ i∈indices T U,∫ t in baseArc T w i,‖Pclass P 2 t-modelFun T w K i t‖^2)≤_
    linarith only [hE1,hE2]
  have hDiff : (∑ i∈I,‖∫ t in A i,diff i t‖)≤
      (1+η⁻¹)*(2*(U+1:ℝ)*B)+η*G :=
    hcross.trans (add_le_add (mul_le_mul_of_nonneg_left hErr (by positivity))
      (mul_le_mul_of_nonneg_left hG hη.le))
  have hModel := model_total T w U Q hQ (fun r hr=>⟨hQle r hr,(hT r hr).2⟩)
    hW K hK hk D hD0 hD
  have hsplit : (∑ i∈I,∫ t in A i,actual t) =
      (∑ i∈I,∫ t in A i,modeled i t)+(∑ i∈I,∫ t in A i,diff i t) := by
    rw [←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hc : Continuous (diff i) :=
      ((hF.mul hG₂.star).sub ((hm i).mul (hm i).star)).mul ho
    have hmI : IntegrableOn (modeled i) (A i) volume := (hms i).integrableOn_Icc
    have hdI : IntegrableOn (diff i) (A i) volume := hc.integrableOn_Icc
    rw [←integral_add hmI hdI]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [actual,modeled,diff]
    ring
  change ‖∫ t in Set.Icc (0:ℝ) 1 ∩ {x | source T w x},actual t‖≤_
  rw [original_base_integral T w U L hT0 hT hL hbudget hfold hfold'
    (fun r hr=>(hW r hr).1) actual ha hperiod]
  change ‖3 • (∑ i∈I,∫ t in A i,actual t)‖≤_
  rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul]
  norm_num
  rw [hsplit]
  have h := (norm_add_le _ _).trans (add_le_add hModel ((norm_sum_le _ _).trans hDiff))
  linarith only [h]

end TwinBandFinal
end

section
open Finset MeasureTheory
open GoldbachWindow (poly)
open GoldbachFourthMoment (phase phase_add primeWeight)
open TwinBandPrefix TwinBandProjection TwinBandAdapter TwinBandShift

namespace TwinBandPoly

theorem poly_cont (n : ℕ) (v : ℕ→ℂ) : Continuous (poly n v) := by
  unfold poly phase
  fun_prop

theorem poly_periodic (n : ℕ) (v : ℕ→ℂ) : Function.Periodic (poly n v) 1 := by
  intro t
  simp only [poly,mul_add,mul_one,phase_add,GoldbachGRHKernel.phase_nat,mul_one]

theorem poly_project (n : ℕ) (v : ℕ→ℂ) (c : ℕ) (hc : c<3) (t : ℝ) :
    Pclass (poly n v) c t = resPoly (range n) v c t := by
  exact phase_projection (range n) v c hc t

theorem poly_project_coeff (n : ℕ) (v : ℕ→ℂ) (c : ℕ) (hc : c<3) :
    Pclass (poly n v) c = poly n (fun k=>if k % 3=c then v k else 0) := by
  funext t
  rw [poly_project n v c hc]
  unfold resPoly poly
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro k hk
  split <;> simp [* ,e,phase]

theorem poly_cross_periodic (n : ℕ) (v : ℕ→ℂ) :
    Function.Periodic (fun t=>Pclass (poly n v) 1 t*
      star (Pclass (poly n v) 2 t)*e (-2*t)) (1/3) := by
  simp_rw [poly_project n v 1 (by decide),poly_project n v 2 (by decide)]
  exact cross_periodic (range n) v

theorem weight_uniform : ∃ M : ℝ, 0<M ∧ ∀ v : ℝ, |TwinBandSmooth.weight v|≤M := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Set.Icc (1:ℝ) (51/50)) TwinBandSmooth.weight_global_smooth.continuous.continuousOn
  refine ⟨max 1 C,by positivity,fun v=>?_⟩
  by_cases hv : v∈Set.Icc (1:ℝ) (51/50)
  · exact (by simpa [Real.norm_eq_abs] using hC v hv : |TwinBandSmooth.weight v|≤C).trans (le_max_right _ _)
  · rw [TwinBandSmooth.weight_zero_of_outside v hv,abs_zero]
    exact (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)

theorem weight_poly_budgets :
    ∃ M : ℝ, 0<M ∧ ∀ X : ℕ, 1≤X →
      (∫ t in (0:ℝ)..1, ‖poly (2*X+1) (W X) t‖^2) ≤ 3*M^2*(X:ℝ) ∧
      (∫ t in (0:ℝ)..1, ‖Pclass (weightedPrime (2*X) (W X)) 1 t‖^2+
        ‖Pclass (weightedPrime (2*X) (W X)) 2 t‖^2) ≤ 6*M^2*(X:ℝ)*Real.log (2*(X:ℝ))^2 := by
  obtain ⟨M,hM,hw⟩ := weight_uniform
  refine ⟨M,hM,fun X hX=>?_⟩
  have hW : ∀ k≤2*X, ‖W X k‖≤M := by
    intro k hk
    unfold W
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hw _
  have hXr : (1:ℝ)≤X := by exact_mod_cast hX
  constructor
  · have h := kernel_energy (2*X) (W X) M hM.le hW
    push_cast at h
    nlinarith only [h,mul_le_mul_of_nonneg_right hXr (sq_nonneg M)]
  · unfold weightedPrime
    rw [poly_project_coeff _ _ 1 (by decide),poly_project_coeff _ _ 2 (by decide)]
    let f₁ := fun t => ‖poly (2*X+1) (fun k=>if k % 3=1 then W X k*(primeWeight k:ℂ) else 0) t‖^2
    let f₂ := fun t => ‖poly (2*X+1) (fun k=>if k % 3=2 then W X k*(primeWeight k:ℂ) else 0) t‖^2
    have h₁ : IntervalIntegrable f₁ volume 0 1 := ((poly_cont _ _).norm.pow 2).intervalIntegrable _ _
    have h₂ : IntervalIntegrable f₂ volume 0 1 := ((poly_cont _ _).norm.pow 2).intervalIntegrable _ _
    change (∫ t in (0:ℝ)..1,f₁ t+f₂ t)≤_
    rw [intervalIntegral.integral_add h₁ h₂]
    dsimp [f₁,f₂]
    have h1 := residue_energy (2*X) 1 (by omega) (W X) M hM.le hW
    have h2 := residue_energy (2*X) 2 (by omega) (W X) M hM.le hW
    push_cast at h1 h2
    have H := mul_le_mul_of_nonneg_right hXr (sq_nonneg (M*Real.log (2*(X:ℝ))))
    nlinarith only [h1,h2,H]

theorem bump_eq (a b v : ℝ) (hab : a≤b) :
    TwinBandSmooth.b a b v = if a<v ∧ v<b then Real.exp (-1/((v-a)*(b-v))) else 0 := by
  unfold TwinBandSmooth.b expNegInvGlue
  by_cases h : a<v ∧ v<b
  · rw [if_pos h,if_neg (not_le.mpr (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)))]
    congr 1
    rw [neg_div,one_div]
  · rw [if_neg h]
    have hz : (v-a)*(b-v)≤0 := by
      push_neg at h
      by_cases ha : a<v
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr (h ha))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt ha)) (sub_nonneg.mpr (le_trans (le_of_not_gt ha) hab))
    rw [if_pos hz]

end TwinBandPoly
end

section
open Finset
open TwinBandSet TwinBandAggregate

namespace TwinBandParameters

noncomputable def widths (s : ℝ) (q : ℕ) : ℝ := 1/((q:ℝ)*s)

theorem root_le (q : ℕ) : rootDen q≤q := by
  unfold rootDen
  split <;> omega

theorem root_times (q : ℕ) : q≤3*rootDen q := by
  unfold rootDen
  split
  · rename_i h
    have H := Nat.div_mul_cancel h
    omega
  · omega

theorem width_nonnegative (T : Finset ℕ) (s : ℝ) (hs : 0<s)
    (r : ℕ) (hr : r∈T.image rootDen) : 0≤width T (widths s) r := by
  obtain ⟨q,hq,hqr⟩ := mem_image.mp hr
  by_cases hd : 3∣q
  · have he : 3*r=q := by
      rw [←hqr,rootDen,if_pos hd]
      have H := Nat.div_mul_cancel hd
      omega
    unfold width
    have hh : 3*r∈T := by rw [he]; exact hq
    rw [if_pos hh]
    exact le_trans (by unfold widths; positivity) (le_max_right _ _)
  · have he : r=q := by rw [←hqr,rootDen,if_neg hd]
    unfold width
    rw [he,if_pos ⟨hq,Nat.prime_three.coprime_iff_not_dvd.mpr hd⟩]
    exact le_trans (by unfold widths; positivity) (le_max_left _ _)

theorem width_upper (T : Finset ℕ) (s : ℝ) (hs : 0<s)
    (r : ℕ) (hr : 0<r) : width T (widths s) r ≤ 1/((r:ℝ)*s) := by
  unfold width
  apply max_le
  · split
    · rfl
    · exact (by norm_num : (-1:ℝ)≤0).trans (by positivity)
  · split
    · unfold widths
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      have h : (0:ℝ)≤(r:ℝ)*s := by positivity
      nlinarith
    · exact (by norm_num : (-1:ℝ)≤0).trans (by positivity)


theorem band_geometry (T : Finset ℕ) (s Q : ℝ) (U : ℕ)
    (hs : 3<s) (hQ : 2≤Q)
    (hT : ∀ q∈T,3*Q≤q ∧ q≤U)
    (hbudget : 2*(3/s)*(3*U:ℕ)<1) :
    (∀ q∈T,0<q) ∧
    (∀ r∈T.image rootDen,2≤r ∧ r≤U) ∧
    (∀ r∈T.image rootDen,Q≤r) ∧
    0≤3/s ∧ 2*(3/s)*(U:ℝ)<1 ∧
    (∀ r∈T.image rootDen,0≤width T (widths s) r ∧ 2*width T (widths s) r≤1) ∧
    (∀ r∈T.image rootDen,3*width T (widths s) r≤(3/s)/r) ∧
    (∀ r∈T.image rootDen,3*width T (widths s) r<1/(r:ℝ)) ∧
    (∀ r∈T.image rootDen,width T (widths s) r≤(3/s)/baseDen r) ∧
    (∀ r∈T.image rootDen,width T (widths s) r<1/(baseDen r:ℝ)) ∧
    (∀ r∈T.image rootDen,∀ q : ℕ,q=r ∨ q=3*r →
      width T (widths s) r≤3/((q:ℝ)*s)) := by
  have hs0 : 0<s := by linarith
  have hq0 (q : ℕ) (hq : q∈T) : 0<q := by
    have H : (0:ℝ)<q := by linarith [(hT q hq).1]
    exact_mod_cast H
  have hrQ (r : ℕ) (hr : r∈T.image rootDen) : Q≤r := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    have H : (q:ℝ)≤3*(rootDen q:ℝ) := by exact_mod_cast root_times q
    linarith [(hT q hq).1]
  have hrU (r : ℕ) (hr : r∈T.image rootDen) : r≤U := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact (root_le q).trans (hT q hq).2
  have hr2 (r : ℕ) (hr : r∈T.image rootDen) : 2≤r := by
    have H : (2:ℝ)≤r := hQ.trans (hrQ r hr)
    exact_mod_cast H
  have hr0 (r : ℕ) (hr : r∈T.image rootDen) : 0<r := by have := hr2 r hr; omega
  have hL : 0≤(3:ℝ)/s := by positivity
  refine ⟨hq0,fun r hr=>⟨hr2 r hr,hrU r hr⟩,hrQ,hL,?_,?_,?_,?_,?_,?_,?_⟩
  · apply lt_of_le_of_lt _ hbudget
    push_cast
    have H := mul_le_mul_of_nonneg_left (show (U:ℝ)≤3*(U:ℝ) by nlinarith [Nat.cast_nonneg (α:=ℝ) U]) (show 0≤2*(3/s) by positivity)
    linarith
  · intro r hr
    refine ⟨width_nonnegative T s hs0 r hr,?_⟩
    have H := width_upper T s hs0 r (hr0 r hr)
    have hrR : (2:ℝ)≤r := by exact_mod_cast hr2 r hr
    have hb : 1/((r:ℝ)*s)≤1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hrR hs0.le,hs]
    linarith
  · intro r hr
    have H := mul_le_mul_of_nonneg_left (width_upper T s hs0 r (hr0 r hr)) (by norm_num : (0:ℝ)≤3)
    convert H using 1
    field_simp
  · intro r hr
    have H := width_upper T s hs0 r (hr0 r hr)
    have hrR : 0<(r:ℝ) := by exact_mod_cast hr0 r hr
    have hb : 3*(1/((r:ℝ)*s))<1/(r:ℝ) := by
      rw [show 3*(1/((r:ℝ)*s))=3/((r:ℝ)*s) by ring]
      apply (div_lt_div_iff₀ (by positivity) hrR).mpr
      nlinarith only [mul_lt_mul_of_pos_right hs hrR]
    linarith
  · intro r hr
    have H := width_upper T s hs0 r (hr0 r hr)
    have hrR : 0<(r:ℝ) := by exact_mod_cast hr0 r hr
    have hb : (baseDen r:ℝ)≤3*(r:ℝ) := by exact_mod_cast baseDen_le r r le_rfl
    have hb0 : 0<(baseDen r:ℝ) := by
      have h := hr0 r hr
      unfold baseDen; split <;> positivity
    apply H.trans
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb hs0.le]
  · intro r hr
    have H := width_upper T s hs0 r (hr0 r hr)
    have hrR : 0<(r:ℝ) := by exact_mod_cast hr0 r hr
    have hb : (baseDen r:ℝ)≤3*(r:ℝ) := by exact_mod_cast baseDen_le r r le_rfl
    have hb0 : 0<(baseDen r:ℝ) := by
      have h := hr0 r hr
      unfold baseDen; split <;> positivity
    apply H.trans_lt
    apply (div_lt_div_iff₀ (by positivity) hb0).mpr
    nlinarith only [hb,mul_lt_mul_of_pos_right hs hrR]
  · intro r hr q hq
    have H := width_upper T s hs0 r (hr0 r hr)
    have hrR : 0<(r:ℝ) := by exact_mod_cast hr0 r hr
    apply H.trans
    rcases hq with rfl | rfl
    · apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · push_cast
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      ring_nf
      exact le_rfl

end TwinBandParameters
end

section
open Finset MeasureTheory Filter
open TwinBandTransport TwinBandSet TwinBandAggregate TwinBandParameters TwinBandPrefix TwinBandAdapter TwinBandProjection TwinBandShift TwinBandPoly
open GoldbachWindow (poly)
open GoldbachFourthMoment (primeWeight)
namespace TwinBandPower

noncomputable def U (X : ℕ) : ℕ := ⌊(X:ℝ)^(5/12:ℝ)⌋₊
noncomputable def Q (X : ℕ) : ℝ := (X:ℝ)^(2/5:ℝ)/3

theorem large_params : ∃ N : ℕ, 112896≤N ∧ ∀ X≥N,
    112896≤X ∧ 36≤(X:ℝ)^(1/12:ℝ) ∧ 6≤(X:ℝ)^(2/5:ℝ) := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp ht).eventually (eventually_ge_atTop (36:ℝ))
  have h2 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).comp ht).eventually (eventually_ge_atTop (6:ℝ))
  have h : ∀ᶠ X : ℕ in atTop,112896≤X ∧ 36≤(X:ℝ)^(1/12:ℝ) ∧ 6≤(X:ℝ)^(2/5:ℝ) :=
    (eventually_ge_atTop 112896).and (h1.and h2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ⟨max 112896 N,le_max_left _ _,fun X hX=>hN X ((le_max_right _ _).trans hX)⟩

theorem scale_inputs (X : ℕ) (hX : 112896≤X)
    (h12 : 36≤(X:ℝ)^(1/12:ℝ)) (h25 : 6≤(X:ℝ)^(2/5:ℝ)) :
    3<Real.sqrt (X:ℝ) ∧ 2≤Q X ∧
    2*(3/Real.sqrt (X:ℝ))*(3*U X:ℕ)<1 ∧
    (U X:ℝ)≤Real.sqrt (X:ℝ) ∧
    (U X+1:ℝ)≤2*(X:ℝ)^(5/12:ℝ) ∧
    (Q X)^(-4/3:ℝ)≤9*(X:ℝ)^(-8/15:ℝ) := by
  have hx : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hx0 : 0<(X:ℝ) := by linarith
  have hS : 3<Real.sqrt (X:ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    exact (by omega : 9<X)
  have hQ : 2≤Q X := by unfold Q; linarith
  have hU : (U X:ℝ)≤(X:ℝ)^(5/12:ℝ) := Nat.floor_le (by positivity)
  have hhalf : (X:ℝ)^(5/12:ℝ)≤Real.sqrt (X:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  refine ⟨hS,hQ,?_,hU.trans hhalf,?_,?_⟩
  · have he : (X:ℝ)^(5/12:ℝ)*(X:ℝ)^(1/12:ℝ)=Real.sqrt (X:ℝ) := by
      rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow]; norm_num
    have H := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hx0.le (5/12:ℝ))
    have hh : 36*(U X:ℝ)≤Real.sqrt (X:ℝ) := by
      nlinarith only [H,he,mul_le_mul_of_nonneg_left hU (show (0:ℝ)≤36 by norm_num)]
    push_cast
    have hS0 : 0<Real.sqrt (X:ℝ) := by linarith
    have H' : 2*(3/Real.sqrt (X:ℝ))*(3*(U X:ℝ)) =
      18*(U X:ℝ)/Real.sqrt (X:ℝ) := by ring
    rw [H']
    apply (div_lt_iff₀ hS0).mpr
    linarith
  · have hpow : 1≤(X:ℝ)^(5/12:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0:ℝ)≤5/12)
    linarith
  · unfold Q
    rw [div_eq_mul_inv,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hx0.le]
    have he : (2/5:ℝ)*(-4/3) = -8/15 := by ring
    rw [he]
    have h3 : ((3:ℝ)⁻¹)^(-4/3:ℝ)≤9 := by
      rw [show (3:ℝ)⁻¹=(3:ℝ)^(-1:ℝ) by rw [Real.rpow_neg (by norm_num : (0:ℝ)≤3)]; simp,
        ←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
      norm_num
      calc
        _ ≤ (3:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (by ring_nf; exact le_rfl)

end TwinBandPower

namespace TwinBandPower

theorem power_band_budget (C : ℝ) (hC : 0<C) (hInput : PrefixInput C) :
    ∃ A : ℝ, 0<A ∧ ∃ N : ℕ, 112896≤N ∧ ∀ X≥N, ∀ T : Finset ℕ,
      (∀ q∈T,3*Q X≤q ∧ q≤U X) →
      ‖∫ t in Set.Icc (0:ℝ) 1 ∩ {x | source T (widths (Real.sqrt (X:ℝ))) x},
        Pclass (weightedPrime (2*X) (W X)) 1 t *
        star (Pclass (weightedPrime (2*X) (W X)) 2 t)*e (-2*t)‖ ≤
          A*(X:ℝ)^(119/120:ℝ) := by
  obtain ⟨M,hM,hbud⟩ := weight_poly_budgets
  obtain ⟨D₀,hD₀,hfam⟩ := actual_weighted_family C hC hInput
  obtain ⟨N,hN,hlarge⟩ := large_params
  refine ⟨3*(108*M^2+2*(4*D₀)*320^4+6*M^2*320^2),by positivity,N,hN,?_⟩
  intro X hXN T hT
  obtain ⟨hX,h12,h25⟩ := hlarge X hXN
  obtain ⟨hs,hQ,hsep,hU,hU1,hQpow⟩ := scale_inputs X hX h12 h25
  let s := Real.sqrt (X:ℝ)
  let L := 3/s
  let B := D₀*s*Real.log (2*(X:ℝ))^4
  let D := 3*M^2*(X:ℝ)
  let G := 6*M^2*(X:ℝ)*Real.log (2*(X:ℝ))^2
  let η := (X:ℝ)^(-1/24:ℝ)
  let P := weightedPrime (2*X) (W X)
  let K := poly (2*X+1) (W X)
  have hx : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hx0 : 0<(X:ℝ) := by linarith
  obtain ⟨hT0,hR,hRlo,hL,hsep₁,hW,hfold,hfold',hbase,hbase',hradius⟩ :=
    band_geometry T s (Q X) (U X) hs hQ hT hsep
  obtain ⟨hD,hG⟩ := hbud X (by omega)
  have hE : ∀ r∈T.image rootDen, ∀ q : ℕ, q=r ∨ q=3*r →
      (∑ a∈red q, ∫ β in -(width T (widths s) r)..(width T (widths s) r),
        ‖P ((a:ℝ)/q+β)-modelCoeff q*K β‖^2) ≤ B := by
    intro r hr q hq
    have hr2 := (hR r hr).1
    have hrU := (hR r hr).2
    have hq0 : 0<q := by rcases hq with rfl|rfl <;> omega
    letI : NeZero q := ⟨hq0.ne'⟩
    have hqU : q≤3*U X := by rcases hq with rfl|rfl <;> omega
    have hqS : (q:ℝ)≤3*s := by
      have H : (q:ℝ)≤3*(U X:ℝ) := by exact_mod_cast hqU
      linarith
    exact hfam X q hX hqS _ (hW r hr).1 (hradius r hr q hq)
  have hB : 0≤B := by dsimp [B,s]; positivity
  have hD0 : 0≤D := by dsimp [D]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  have hQ0 : 0<Q X := by linarith
  have hb := TwinBandFinal.band_bound T (widths s) (U X) L (Q X) hT0 hR hQ0 hRlo hL hsep₁ hsep
    hW hfold hfold' hbase hbase' P K (poly_cont _ _) (poly_cont _ _)
    (poly_periodic _ _) (poly_periodic _ _) (poly_cross_periodic _ _) B D G η hB hD0 hη hD hG hE
  have hm : 2*D*(U X+1:ℝ)*(Q X)^(-4/3:ℝ) ≤ (108*M^2)*(X:ℝ)^(53/60:ℝ) := by
    calc
      _ ≤ 2*D*(2*(X:ℝ)^(5/12:ℝ))*(9*(X:ℝ)^(-8/15:ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hU1 (by positivity)) hQpow <;> positivity
      _ = _ := by
        unfold D
        
        calc
          _ = (108*M^2)*((X:ℝ)^(1:ℝ)*(X:ℝ)^(5/12:ℝ)*(X:ℝ)^(-8/15:ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
  have he : 2*(U X+1:ℝ)*B ≤ 4*D₀*(X:ℝ)^(11/12:ℝ)*Real.log (2*(X:ℝ))^4 := by
    calc
      _ ≤ 2*(2*(X:ℝ)^(5/12:ℝ))*B := by gcongr
      _ = _ := by
        dsimp [B,s]
        rw [Real.sqrt_eq_rpow]
        calc
          _ = 4*D₀*((X:ℝ)^(5/12:ℝ)*(X:ℝ)^(1/2:ℝ))*Real.log (2*(X:ℝ))^4 := by ring
          _ = _ := by rw [←Real.rpow_add hx0]; norm_num
  have hInv : η⁻¹=(X:ℝ)^(1/24:ℝ) := by
    dsimp [η]
    rw [show (-1/24:ℝ)=-(1/24) by ring,Real.rpow_neg hx0.le,inv_inv]
  have hsum := TwinBandBudget.final_budget (X:ℝ) (108*M^2) (4*D₀) (6*M^2) hx
    (by positivity) (by positivity) (by positivity)
  refine hb.trans ?_
  rw [hInv]
  have hcross := mul_le_mul_of_nonneg_left he (show 0≤1+(X:ℝ)^(1/24:ℝ) by positivity)
  dsimp [η,G] at *
  linarith only [hm,hcross,hsum]

end TwinBandPower
end

section
open Finset MeasureTheory
open scoped BigOperators
namespace TwinBandDelivery
noncomputable def origBump (a b v : ℝ) := if a<v ∧ v<b then Real.exp (-1/((v-a)*(b-v))) else 0
noncomputable def origK (v : ℝ) := ∫ u : ℝ, origBump (-1/40) (1/40) u*origBump (-1/40) (1/40) (v-u)
noncomputable def origWeight (v : ℝ) := origBump 1 (51/50) v*Real.sqrt (origK (2/v-2)/(2*v))
noncomputable def origF (X c : ℕ) (α : ℝ) :=
  ∑ p ∈ (Finset.range (2*X+1)).filter (fun p => p.Prime ∧ p % 3=c),
    ((Real.log (p : ℝ)*origWeight ((p : ℝ)/X) : ℝ) : ℂ)*TwinBandProjection.e ((p : ℝ)*α)
def origBand (X : ℕ) : Set ℝ := {t : ℝ | ∃ q a : ℕ, ∃ j : ℤ, 0<q ∧ a≤q ∧ Nat.Coprime a q ∧
      X^2<q^5 ∧ q^12≤X^5 ∧ |t-(a : ℝ)/q-(j : ℝ)/3| ≤
        1/((q : ℝ)*Real.sqrt (X : ℝ))}
noncomputable def denoms (X : ℕ) : Finset ℕ :=
  (Finset.range (TwinBandPower.U X+1)).filter (fun q => 0<q ∧ X^2<q^5 ∧ q^12≤X^5)
theorem upperBound (X q : ℕ) (h : q^12≤X^5) : q≤TwinBandPower.U X := by
  have hR : (q:ℝ)^12 ≤ (X:ℝ)^5 := by exact_mod_cast h
  have H := Real.rpow_le_rpow (show 0≤(q:ℝ)^12 by positivity) hR (by norm_num : 0≤(1/12:ℝ))
  rw [←Real.rpow_natCast_mul (Nat.cast_nonneg q),←Real.rpow_natCast_mul (Nat.cast_nonneg X)] at H
  norm_num at H
  exact Nat.le_floor H
theorem lowerBound (X q : ℕ) (h : X^2<q^5) : 3*TwinBandPower.Q X≤q := by
  have hR : (X:ℝ)^2 ≤ (q:ℝ)^5 := by exact_mod_cast h.le
  have H := Real.rpow_le_rpow (show 0≤(X:ℝ)^2 by positivity) hR (by norm_num : 0≤(1/5:ℝ))
  rw [←Real.rpow_natCast_mul (Nat.cast_nonneg X),←Real.rpow_natCast_mul (Nat.cast_nonneg q)] at H
  norm_num at H
  unfold TwinBandPower.Q
  linarith
theorem denoms_range (X : ℕ) : ∀ q∈denoms X,3*TwinBandPower.Q X≤q ∧ q≤TwinBandPower.U X := by
  intro q h
  obtain ⟨hm, h0, hlo, hhi⟩ := Finset.mem_filter.mp h
  exact ⟨lowerBound X q hlo, upperBound X q hhi⟩
theorem band_eq (X : ℕ) (hX : 16≤X) :
    origBand X={t | TwinBandSet.source (denoms X) (TwinBandParameters.widths (Real.sqrt (X:ℝ))) t} := by
  ext t
  constructor
  · rintro ⟨q,a,j,hq,ha,hc,hlo,hhi,hnear⟩
    have ha' : a<q := by
      by_contra hn
      have he : a=q := by omega
      subst a
      have h1 : q=1 := by simpa using hc
      subst q
      norm_num at hlo
      omega
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have hh:=upperBound X q hhi; omega),hq,hlo,hhi⟩,a,ha',hc,j,?_⟩
    exact hnear
  · rintro ⟨q,hq,a,ha,hc,j,hnear⟩
    obtain ⟨hm,hq0,hlo,hhi⟩ := Finset.mem_filter.mp hq
    exact ⟨q,a,j,hq0,ha.le,hc,hlo,hhi,hnear⟩
theorem weight_eq (v : ℝ) : origWeight v=TwinBandSmooth.weight v := by
  unfold origWeight TwinBandSmooth.weight origK TwinBandSmooth.K
  simp_rw [TwinBandPoly.bump_eq _ _ _ (by norm_num : (-(1:ℝ)/40)≤1/40),
    TwinBandPoly.bump_eq _ _ _ (by norm_num : (1:ℝ)≤51/50)]
  rfl
theorem F_eq (X c : ℕ) (hc : c<3) (t : ℝ) :
    origF X c t=TwinBandShift.Pclass (TwinBandAdapter.weightedPrime (2*X) (TwinBandPrefix.W X)) c t := by
  classical
  unfold origF TwinBandAdapter.weightedPrime
  rw [TwinBandPoly.poly_project _ _ _ hc]
  unfold TwinBandProjection.resPoly
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hp : k.Prime <;> by_cases hm : k % 3=c <;>
    simp [hp,hm,weight_eq,TwinBandPrefix.W,GoldbachFourthMoment.primeWeight] <;> push_cast <;> ring <;> simp
theorem frozen_from_prefix (C : ℝ) (hC : 0<C) (hInput : TwinBandPrefix.PrefixInput C) :
    ∃ A : ℝ, 0<A ∧ ∃ N : ℕ, 16≤N ∧ ∀ X≥N,
      ‖∫ t in (Set.Icc (0 : ℝ) 1 ∩ origBand X),
        origF X 1 t * star (origF X 2 t) * TwinBandProjection.e (-2*t)‖ ≤ A*(X : ℝ)^(119/120 : ℝ) := by
  obtain ⟨A,hA,N,hN,h⟩ := TwinBandPower.power_band_budget C hC hInput
  refine ⟨A,hA,N,by omega,?_⟩
  intro X hX
  have hh := h X hX (denoms X) (denoms_range X)
  rw [band_eq X (by omega)]
  simp_rw [F_eq X 1 (by decide),F_eq X 2 (by decide)]
  exact hh
end TwinBandDelivery

end

section
open Finset MeasureTheory
theorem Conjectures.TwinPrimes.BlueGapTwoUpperDenominatorBand : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let bump := fun a b v : ℝ => if a<v ∧ v<b then Real.exp (-1/((v-a)*(b-v))) else 0
    let B := fun v : ℝ => bump (-1/40) (1/40) v
    let K := fun v : ℝ => ∫ u : ℝ, B u*B (v-u)
    let w := fun v : ℝ => bump 1 (51/50) v*Real.sqrt (K (2/v-2)/(2*v))
    let F := fun X c : ℕ => fun α : ℝ =>
      ∑ p ∈ (Finset.range (2*X+1)).filter (fun p => p.Prime ∧ p % 3=c),
        ((Real.log (p : ℝ)*w ((p : ℝ)/X) : ℝ) : ℂ)*e ((p : ℝ)*α)
    let band := fun X : ℕ => {t : ℝ | ∃ q a : ℕ, ∃ j : ℤ, 0<q ∧ a≤q ∧ Nat.Coprime a q ∧
      X^2<q^5 ∧ q^12≤X^5 ∧ |t-(a : ℝ)/q-(j : ℝ)/3| ≤
        1/((q : ℝ)*Real.sqrt (X : ℝ))}
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, 16≤X₀ ∧ ∀ X≥X₀,
      ‖∫ t in (Set.Icc (0 : ℝ) 1 ∩ band X),
        F X 1 t * star (F X 2 t) * e (-2*t)‖ ≤ C*(X : ℝ)^(119/120 : ℝ)) := by
  obtain ⟨C,hC,hE⟩ := SqrtBandGRH.per_denominator_energy_l2
  have hP : TwinBandPrefix.PrefixInput C := by
    simpa only [TwinBandPrefix.PrefixInput, GoldbachGRHArcs.radius, Nat.cast_add, Nat.cast_one] using hE
  exact TwinBandDelivery.frozen_from_prefix C hC hP
end
