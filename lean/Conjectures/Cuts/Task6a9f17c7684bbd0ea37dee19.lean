import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Cuts.Taskce118ba595c8acdefcfb4802

noncomputable section

namespace Conjectures.Cuts.Task6a9f17c7Aux

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

/-! ### Part 1: Even-entire Hadamard zero-sum inequality -/

private lemma remove_prescribed_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (Z : Finset ℂ)
    (hZ : ∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hR := hr.trans hrR
  have hcenter : c ∈ closedBall c R := by simpa using hR
  have hfinite := (hf.exists_analyticOrderAt_ne_top_iff_forall (isConnected_closedBall hR)).mp
    ⟨⟨c, hcenter⟩, by rw [(hf c hcenter).analyticOrderAt_eq_zero.mpr hc]; simp⟩
  let m (z : ℂ) := analyticOrderNatAt f z
  let P (w : ℂ) := ∏ z ∈ Z, (w - z) ^ m z
  let Q (z w : ℂ) := ∏ a ∈ Z.erase z, (w - a) ^ m a
  have hsplit {z : ℂ} (hz : z ∈ Z) (w : ℂ) : P w = (w - z) ^ m z * Q z w :=
    (Z.mul_prod_erase (fun a => (w - a) ^ m a) hz).symm
  have hprod {F : Finset ℂ} {w : ℂ} (hw : w ∉ F) :
      (∏ a ∈ F, (w - a) ^ m a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hw (he ▸ ha)))
  have hprodAn (F : Finset ℂ) (w : ℂ) : AnalyticAt ℂ (fun b => ∏ a ∈ F, (b - a) ^ m a) w := by
    fun_prop
  have hlocal (z : ℂ) (hz : z ∈ Z) :
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, f w = (w - z) ^ m z * u w := by
    have hzR := closedBall_subset_closedBall hrR ((hZ z).mp hz).1
    exact (hf z hzR).analyticOrderAt_ne_top.mp (hfinite ⟨z, hzR⟩)
  choose u hu hune hfac using hlocal
  let g (w : ℂ) := if hw : w ∈ Z then u w hw w / Q w w else f w / P w
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hzR
    by_cases hz : z ∈ Z
    · have hQ : Q z z ≠ 0 := hprod (Finset.notMem_erase _ _)
      apply ((hu z hz).div (hprodAn (Z.erase z) z) hQ).congr
      have havoid : ∀ᶠ w in 𝓝 z, w ∉ Z.erase z :=
        (Z.erase z).isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase _ _)
      filter_upwards [havoid, hfac z hz] with w hw hfw
      change u z hz w / Q z w = g w
      by_cases hwz : w = z
      · subst w
        simp [g, hz]
      · have hwZ : w ∉ Z := fun h => hw (Finset.mem_erase.mpr ⟨hwz, h⟩)
        have hpow := pow_ne_zero (m z) (sub_ne_zero.mpr hwz)
        simp only [g, dite_eq_right hwZ, hfw, hsplit hz w]
        field_simp
    · apply ((hf z hzR).div (hprodAn Z z) (hprod hz)).congr
      filter_upwards [Z.isClosed.isOpen_compl.mem_nhds (show z ∉ Z from hz)] with w hw
      change w ∉ Z at hw
      simp [g, hw, P]
  · intro z hzr
    by_cases hz : z ∈ Z
    · simp only [g, dite_eq_left hz]
      exact div_ne_zero (hune z hz) (hprod (Finset.notMem_erase _ _))
    · simp only [g, dite_eq_right hz]
      exact div_ne_zero (fun he => hz ((hZ z).mpr ⟨hzr, he⟩)) (hprod hz)
  · intro w
    change f w = P w * g w
    by_cases hw : w ∈ Z
    · have h := (hfac w hw).self_of_nhds
      rw [h, hsplit hw w]
      simp only [g, dite_eq_left hw]
      have hQ : Q w w ≠ 0 := hprod (Finset.notMem_erase _ _)
      field_simp
    · simp only [g, dite_eq_right hw]
      have hP : P w ≠ 0 := hprod hw
      field_simp

private lemma remove_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ), (∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hrAn : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR)
  have hd := hrAn.preimage_zero_mem_codiscreteWithin hc (mem_closedBall_self hr)
    (isConnected_closedBall hr)
  have hfinite : {z ∈ closedBall c r | f z = 0}.Finite :=
    ((isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin hd).subset
      (fun z hz => ⟨hz.1, by simp [hz.2]⟩)
  let Z := hfinite.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0 := hfinite.mem_toFinset
  obtain ⟨g, han, hnz, hfac⟩ := remove_prescribed_disk_zeros f c r R hr hrR hf hc Z hZ
  exact ⟨Z, g, hZ, han, hnz, hfac⟩

private lemma logDeriv_oscillation_on_disk {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hn : ∀ w ∈ ball (0 : ℂ) R, g w ≠ 0)
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ ‖g 0‖ * Real.exp M) {z : ℂ} (hz : ‖z‖ < R / 2) :
    ‖logDeriv g z - logDeriv g 0‖ ≤ 96 * ‖z‖ * (M / R ^ 2) := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hh : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := (hd.deriv isOpen_ball).div hd hn
  obtain ⟨u, hu0, hu⟩ := hh.isExactOn_ball.with_val_at (0 : ℂ) 0
  have hud : DifferentiableOn ℂ u (ball 0 R) := fun w hw =>
    (hu w hw).differentiableAt.differentiableWithinAt
  have heud : DifferentiableOn ℂ (fun w => Complex.exp (u w)) (ball 0 R) := fun w hw =>
    (hu w hw).cexp.differentiableAt.differentiableWithinAt
  obtain ⟨k, _, heq⟩ := (logDeriv_eqOn_iff hd heud isOpen_ball (convex_ball _ _).isPreconnected
    (fun w _ => Complex.exp_ne_zero _) hn).mp (by
      intro w hw
      rw [logDeriv_apply (fun w => Complex.exp (u w)), (hu w hw).cexp.deriv]
      field_simp)
  have hk : g 0 = k := by simpa [hu0] using heq h0
  have hre (w : ℂ) (hw : w ∈ ball 0 R) : (u w).re ≤ M := by
    apply Real.exp_le_exp.mp
    have h := hb w hw
    rw [show g w = g 0 * Complex.exp (u w) by simpa [hk] using heq hw,
      norm_mul, Complex.norm_exp] at h
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn 0 h0))).mp h
  have hder (w : ℂ) (hw : w ∈ ball (0 : ℂ) (R / 2)) : ‖logDeriv g w‖ ≤ 24 * M / R := by
    have hw' := mem_ball_zero_iff.mp hw
    have geo (v : ℂ) (hv : v ∈ closedBall w (R / 4)) : ‖v‖ ≤ 3 * R / 4 := by
      have hh : ‖v - w‖ ≤ R / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hv
      linarith [norm_le_norm_sub_add v w]
    have inc : closedBall w (R / 4) ⊆ ball (0 : ℂ) R :=
      fun v hv => mem_ball_zero_iff.mpr (by linarith [geo v hv])
    have hC (v : ℂ) (hv : v ∈ sphere w (R / 4)) : ‖u v‖ ≤ 6 * M := by
      have hv' := sphere_subset_closedBall hv
      have hvr := geo v hv'
      apply (Complex.borelCaratheodory_zero hM hud (fun v hv => hre v hv) hR (inc hv') hu0).trans
      apply (div_le_iff₀ (by linarith)).2
      nlinarith only [mul_le_mul_of_nonneg_left hvr hM.le]
    rw [← (hu w (mem_ball_zero_iff.mpr (by linarith))).deriv]
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 4)
      (hud.diffContOnCl_ball inc) hC).trans_eq
    ring
  have hmap : MapsTo (logDeriv g) (ball 0 (R / 2)) (closedBall (logDeriv g 0) (48 * M / R)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc
      _ ≤ ‖logDeriv g w‖ + ‖logDeriv g 0‖ := norm_sub_le ..
      _ ≤ 24 * M / R + 24 * M / R := add_le_add (hder w hw) (hder 0 (mem_ball_self (by positivity)))
      _ = _ := by ring
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (hh.mono (ball_subset_ball (by linarith : R / 2 ≤ R))) hmap (mem_ball_zero_iff.mpr hz)
  rw [dist_eq_norm, dist_zero_right] at hs
  exact hs.trans_eq (by ring)

private lemma quotient_relative_growth {f g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (Z : Finset ℂ) (m : ℂ → ℕ) (hZ : ∀ ρ ∈ Z, ‖ρ‖ ≤ R)
    (hfac : ∀ w, f w = (∏ ρ ∈ Z, (w - ρ) ^ (m ρ)) * g w)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 (2 * R)))
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 * R), ‖f w‖ ≤ ‖f 0‖ * Real.exp M) :
    ∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ ‖g 0‖ * Real.exp M := by
  let P (w : ℂ) := ∏ ρ ∈ Z, (w - ρ) ^ (m ρ)
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 (2 * R)) : ‖g w‖ ≤ ‖g 0‖ * Real.exp M := by
    have hnw : ‖w‖ = 2 * R := by simpa only [mem_sphere, dist_zero_right] using hw
    have hcmp : ‖P 0‖ ≤ ‖P w‖ := by
      simp only [P, norm_prod, norm_pow, zero_sub, norm_neg]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro ρ hr
      apply pow_le_pow_left₀ (norm_nonneg _)
      linarith [norm_le_norm_sub_add w ρ, hZ ρ hr]
    have hpos : 0 < ‖P w‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (sub_ne_zero.mpr (fun he => by have hh := hZ ρ hρ; rw [← he] at hh; linarith)))
    have h := hb w hw
    rw [hfac w, hfac 0, norm_mul, norm_mul] at h
    change ‖P w‖ * ‖g w‖ ≤ ‖P 0‖ * ‖g 0‖ * Real.exp M at h
    apply (mul_le_mul_iff_right₀ hpos).mp
    exact h.trans (by rw [← mul_assoc]; gcongr)
  intro w hw
  have hd : DiffContOnCl ℂ g (ball 0 (2 * R)) :=
    hg.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    (fun v hv => hboundary v (by rwa [frontier_ball (0 : ℂ) (by positivity : 2 * R ≠ 0)] at hv))
  exact subset_closure (ball_subset_ball (by linarith : R ≤ 2 * R) hw)

private lemma logDeriv_finite_factorization {f g : ℂ → ℂ} (Z : Finset ℂ) (m : ℂ → ℕ)
    (hfac : ∀ w, f w = (∏ ρ ∈ Z, (w - ρ) ^ (m ρ)) * g w)
    {w : ℂ} (hw : w ∉ Z) (hgd : DifferentiableAt ℂ g w) (hgn : g w ≠ 0) :
    logDeriv f w = (∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)) + logDeriv g w := by
  let P (w : ℂ) := ∏ ρ ∈ Z, (w - ρ) ^ (m ρ)
  have hn (ρ : ℂ) (hr : ρ ∈ Z) : w - ρ ≠ 0 := sub_ne_zero.mpr (fun he => hw (he ▸ hr))
  have hz : P w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hn ρ hρ)
  have hd : DifferentiableAt ℂ P w := by dsimp [P]; fun_prop
  have heq : f = fun w => P w * g w := funext hfac
  rw [heq, logDeriv_fun_mul w hz hgn hd hgd]
  congr 1
  rw [show logDeriv P w = _ from logDeriv_fun_prod (f := fun ρ (v : ℂ) => (v - ρ) ^ (m ρ))
    (fun ρ hρ => pow_ne_zero _ (hn ρ hρ)) (fun _ _ => by fun_prop)]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [logDeriv_fun_pow (f := fun v : ℂ => v - ρ) (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

private lemma imaginary_axis_zeros_logDeriv_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₀ : f 0 ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 * R), ‖f w‖ ≤ ‖f 0‖ * Real.exp M)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ‖ρ‖ ≤ R ∧ f ρ = 0)
    {z : ℂ} (hz : 0 < z.re) (hzR : ‖z‖ < R / 2) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤
      (logDeriv f z).re + 96 * ‖z‖ * (M / R ^ 2) := by
  obtain ⟨Z, g, hZ, hg, hgn, hfac⟩ := remove_disk_zeros f 0 R (2 * R) hR.le (by linarith)
    (fun w _ => hf.analyticAt w) h₀
  let m := analyticOrderNatAt f
  have hroot (ρ : ℂ) (hρ : ρ ∈ Z) := (hZ ρ).1 hρ
  have hax (ρ : ℂ) (hρ : ρ ∈ Z) := haxis ρ (hroot ρ hρ).2
  have hle (ρ : ℂ) (hρ : ρ ∈ Z) := mem_closedBall_zero_iff.mp (hroot ρ hρ).1
  have hzr : z ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  have hzr' := ball_subset_closedBall hzr
  have hinc : closedBall (0 : ℂ) R ⊆ closedBall 0 (2 * R) := closedBall_subset_closedBall (by linarith)
  have hzZ : z ∉ Z := fun h => hz.ne' (hax z h)
  have h0Z : (0 : ℂ) ∉ Z := fun h => h₀ (hroot 0 h).2
  have hsum := logDeriv_finite_factorization Z m hfac hzZ
    (hg z (hinc hzr')).differentiableAt (hgn z hzr')
  have hsum₀ := logDeriv_finite_factorization Z m hfac h0Z
    (hg 0 (mem_closedBall_self (by linarith))).differentiableAt (hgn 0 (mem_closedBall_self hR.le))
  have hld : logDeriv f 0 = 0 := by
    have hf' := deriv_comp_neg f (0 : ℂ)
    rw [show (fun w => f (-w)) = f from funext heven, neg_zero] at hf'
    simp only [logDeriv_apply]
    have h : deriv f 0 = 0 := by linear_combination (norm := ring_nf) (1 / 2 : ℂ) * hf'
    rw [h, zero_div]
  have hc : (logDeriv g 0).re = 0 := by
    have H := congrArg Complex.re hsum₀
    rw [hld, zero_re, add_re, Complex.re_sum] at H
    have hh : (∑ ρ ∈ Z, ((m ρ : ℂ) / (0 - ρ)).re) = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [Complex.div_re, hax ρ hρ]
    linarith
  have hosc := logDeriv_oscillation_on_disk hR hM
    (hg.differentiableOn.mono (Set.Subset.trans ball_subset_closedBall hinc))
    (fun w hw => hgn w (ball_subset_closedBall hw))
    (quotient_relative_growth hR Z m hle hfac hg hb) hzR
  have hreal := (Complex.abs_re_le_norm (logDeriv g z - logDeriv g 0)).trans hosc
  rw [sub_re, hc, sub_zero] at hreal
  have hsub : S ⊆ Z := fun ρ hρ => (hZ ρ).2 ⟨mem_closedBall_zero_iff.mpr (hS ρ hρ).1, (hS ρ hρ).2⟩
  have hnonnegative (ρ : ℂ) (hρ : ρ ∈ Z) : 0 ≤ ((m ρ : ℂ) / (z - ρ)).re := by
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero,
      sub_re, hax ρ hρ, sub_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.le) (Complex.normSq_nonneg _)
  have hcmp := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => ((m ρ : ℂ) / (z - ρ)).re)
    hsub (fun ρ hρ _ => hnonnegative ρ hρ)
  have hrealSum := congrArg Complex.re hsum
  rw [add_re, Complex.re_sum] at hrealSum
  change (∑ ρ ∈ S, ((m ρ : ℂ) / (z - ρ)).re) ≤ _
  linarith only [hcmp, (abs_le.mp hreal).1, hrealSum]

private lemma even_entire_zero_sum_le_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf₀ : f 0 ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    (L : ℝ → ℝ) (hbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ Real.exp (L R))
    (hsmall : Tendsto (fun R : ℝ => L R / R ^ 2) atTop (𝓝 0))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, f ρ = 0) {z : ℂ} (hz : 0 < z.re) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤ (logDeriv f z).re := by
  let c := Real.log ‖f 0‖
  let M (R : ℝ) := L R - c + 1
  have hpos := norm_pos_iff.mpr hf₀
  have ec : Real.exp c = ‖f 0‖ := Real.exp_log hpos
  have hSbound : ∀ᶠ R : ℝ in atTop, ∀ ρ ∈ S, 2 * ‖ρ‖ ≤ R :=
    S.eventually_all.mpr (fun ρ _ => eventually_ge_atTop _)
  have hrem : Tendsto (fun R : ℝ => 96 * ‖z‖ * (M R / (R / 2) ^ 2)) atTop (𝓝 0) := by
    have hdec : Tendsto (fun R : ℝ => (1 - c) * (R⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (1 - c)
    have H := (hsmall.add hdec).const_mul (384 * ‖z‖)
    apply Tendsto.congr' _ (by simpa only [zero_add, mul_zero] using H)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp only [M]
    field_simp [hR.ne']
    ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [add_zero] using hrem.const_add (logDeriv f z).re)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (4 * ‖z‖), hSbound] with R hR hzR hSR
  have hRp : 0 < R := by linarith
  have hc : c ≤ L R := by
    apply Real.exp_le_exp.mp
    rw [ec]
    exact hbound R hR 0 (by simpa using hRp.le)
  apply imaginary_axis_zeros_logDeriv_disk hf hf₀ heven haxis (R := R / 2) (M := M R)
    (by linarith) (by dsimp [M]; linarith) _ S (fun ρ hρ => ⟨by linarith [hSR ρ hρ], hS ρ hρ⟩) hz
    (by linarith)
  intro w hw
  have hn : ‖w‖ = R := by simpa [mem_sphere, show 2 * (R / 2) = R by ring] using hw
  apply (hbound R hR w hn.le).trans
  rw [← ec, ← Real.exp_add, Real.exp_le_exp]
  dsimp only [M]
  linarith

private lemma even_entire_zero_sum_le_logDeriv_any {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ z₀, f z₀ ≠ 0) (heven : ∀ w, f (-w) = f w) (haxis : ∀ w, f w = 0 → w.re = 0)
    (L : ℝ → ℝ) (hbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ Real.exp (L R))
    (hsmall : Tendsto (fun R : ℝ => L R / R ^ 2) atTop (𝓝 0))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, f ρ = 0) {z : ℂ} (hz : 0 < z.re) :
    (∑ ρ ∈ S, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) ≤ (logDeriv f z).re := by
  classical
  have hfan : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  obtain ⟨z₀, hz₀⟩ := hne
  have hfin : analyticOrderAt f 0 ≠ ⊤ := by
    have h := (hfan.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
      ⟨⟨z₀, mem_univ _⟩, by rw [(hf.analyticAt z₀).analyticOrderAt_eq_zero.mpr hz₀]; simp⟩
    exact h ⟨0, mem_univ _⟩
  let k := analyticOrderNatAt f 0
  obtain ⟨u, hu, hu0, hfac0⟩ := (hf.analyticAt 0).analyticOrderAt_ne_top.mp hfin
  have hfac0' : ∀ᶠ w in 𝓝 (0 : ℂ), f w = w ^ k * u w :=
    hfac0.mono fun w hw => by simpa only [sub_zero, smul_eq_mul, k] using hw
  let g (w : ℂ) : ℂ := if w = 0 then u 0 else f w / w ^ k
  have hgf : ∀ w : ℂ, f w = w ^ k * g w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      have h0 := hfac0'.self_of_nhds
      simp [g, h0]
    · simp only [g, ite_eq_right hw]
      exact (mul_div_cancel₀ _ (pow_ne_zero k hw)).symm
  have hgu : ∀ᶠ w in 𝓝 (0 : ℂ), g w = u w := by
    filter_upwards [hfac0'] with w hw
    by_cases h0 : w = 0
    · subst h0; simp [g]
    · simp only [g, ite_eq_right h0, hw, mul_div_cancel_left₀ _ (pow_ne_zero k h0)]
  have hgd : Differentiable ℂ g := by
    intro w
    by_cases hw : w = 0
    · subst hw
      exact (hu.congr (hgu.mono fun _ h => h.symm)).differentiableAt
    · have hne_nhds : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_ne.mem_nhds hw
      have hloc : g =ᶠ[𝓝 w] fun v => f v / v ^ k := by
        filter_upwards [hne_nhds] with v hv; simp [g, hv]
      exact (((hf w).div ((differentiableAt_id).pow k) (pow_ne_zero k hw)).congr_of_eventuallyEq hloc)
  have hg0 : g 0 ≠ 0 := by simpa [g] using hu0
  have hneg_pow : ((-1 : ℂ) ^ k) = 1 := by
    have hcont : ContinuousAt u 0 := hu.continuousAt
    have hneg_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), f (-w) = (-w) ^ k * u (-w) :=
      (continuous_neg.continuousAt (x := (0 : ℂ))).eventually (by simpa only [neg_zero] using hfac0')
    have hconst : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ((-1 : ℂ) ^ k) * u (-w) = u w := by
      filter_upwards [nhdsWithin_le_nhds hfac0', nhdsWithin_le_nhds hneg_nhds,
        self_mem_nhdsWithin] with w h1 h2 hne0
      have h3 : (-w) ^ k * u (-w) = w ^ k * u w := by rw [← h2, heven, h1]
      have h4 : (-w) ^ k = (-1 : ℂ) ^ k * w ^ k := by rw [← mul_pow]; ring_nf
      rw [h4, mul_assoc] at h3
      have h5 : w ^ k * ((-1 : ℂ) ^ k * u (-w)) = w ^ k * u w := by linear_combination h3
      exact mul_left_cancel₀ (pow_ne_zero k hne0) h5
    have ht1 : Tendsto (fun w : ℂ => ((-1 : ℂ) ^ k) * u (-w)) (𝓝[≠] (0 : ℂ)) (𝓝 (((-1 : ℂ) ^ k) * u 0)) := by
      have hcn : Tendsto (fun w : ℂ => u (-w)) (𝓝[≠] (0 : ℂ)) (𝓝 (u 0)) :=
        (hcont.tendsto.comp (by simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto)).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul hcn
    have ht2 : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (u 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : ((-1 : ℂ) ^ k) * u 0 = u 0 := tendsto_nhds_unique (ht1.congr' hconst) ht2
    have heq' : ((-1 : ℂ) ^ k) * u 0 = 1 * u 0 := by simpa using heq
    exact mul_right_cancel₀ hu0 heq'
  have hgeven : ∀ w : ℂ, g (-w) = g w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [g]
    · have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
      simp only [g, ite_eq_right hnw, ite_eq_right hw, heven]
      have hpow : (-w) ^ k = w ^ k := by
        calc (-w) ^ k = ((-1 : ℂ) * w) ^ k := by ring_nf
          _ = (-1 : ℂ) ^ k * w ^ k := mul_pow _ _ _
          _ = w ^ k := by rw [hneg_pow, one_mul]
      rw [hpow]
  have hgaxis : ∀ w : ℂ, g w = 0 → w.re = 0 := by
    intro w hw
    exact haxis w (by rw [hgf w, hw, mul_zero])
  have hcomp : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closedBall (0 : ℂ) 1, ‖g w‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgd.continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩
  obtain ⟨Cg, hCg0, hCg⟩ := hcomp
  let Lg (R : ℝ) : ℝ := max (L R) (Real.log (Cg + 1))
  have hgbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖g w‖ ≤ Real.exp (Lg R) := by
    intro R hR w hw
    by_cases hw1 : ‖w‖ ≤ 1
    · have h1 : ‖g w‖ ≤ Cg := hCg w (mem_closedBall_zero_iff.mpr hw1)
      have h2 : Cg ≤ Cg + 1 := by linarith
      have h3 : Cg + 1 = Real.exp (Real.log (Cg + 1)) := (Real.exp_log (by linarith)).symm
      exact (h1.trans h2).trans (h3.le.trans (Real.exp_le_exp.mpr (le_max_right _ _)))
    · have hw1' : 1 < ‖w‖ := lt_of_not_ge hw1
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw1'; linarith
      have hpow1 : (1 : ℝ) ≤ ‖w‖ ^ k := one_le_pow₀ hw1'.le
      have hgw : ‖g w‖ ≤ ‖f w‖ := by
        simp only [g, ite_eq_right hw0, norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) hpow1
      exact hgw.trans ((hbound R hR w hw).trans (Real.exp_le_exp.mpr (le_max_left _ _)))
  have hgsmall : Tendsto (fun R : ℝ => Lg R / R ^ 2) atTop (𝓝 0) := by
    have hconst : Tendsto (fun R : ℝ => Real.log (Cg + 1) / R ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 2).const_mul (Real.log (Cg + 1))
    have hmax : Tendsto (fun R : ℝ => max (L R / R ^ 2) (Real.log (Cg + 1) / R ^ 2)) atTop (𝓝 (max 0 0)) :=
      hsmall.max hconst
    rw [max_self] at hmax
    refine hmax.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [Lg]
    rcases le_total (L R) (Real.log (Cg + 1)) with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (sq_nonneg R))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (sq_nonneg R))]
  let S' := S.erase 0
  have hS' : ∀ ρ ∈ S', g ρ = 0 := by
    intro ρ hρ
    have hne0 : ρ ≠ 0 := (Finset.mem_erase.mp hρ).1
    have hf0 : f ρ = 0 := hS ρ (Finset.mem_erase.mp hρ).2
    simp [g, hne0, hf0]
  have hmain := even_entire_zero_sum_le_logDeriv hgd hg0 hgeven hgaxis Lg hgbound hgsmall S' hS' hz
  have hord_eq : ∀ ρ ∈ S', analyticOrderNatAt g ρ = analyticOrderNatAt f ρ := by
    intro ρ hρ
    have hne0 : ρ ≠ 0 := (Finset.mem_erase.mp hρ).1
    have hpow_ne : ρ ^ k ≠ 0 := pow_ne_zero k hne0
    have hpow_an : AnalyticAt ℂ (fun w : ℂ => w ^ k) ρ := (analyticAt_id).pow k
    have hpow_ord : analyticOrderAt (fun w : ℂ => w ^ k) ρ = 0 :=
      hpow_an.analyticOrderAt_eq_zero.mpr hpow_ne
    have hmul := analyticOrderAt_mul hpow_an (hgd.analyticAt ρ)
    have hfeq : (fun w : ℂ => w ^ k) * g = f := funext (fun w => (hgf w).symm)
    rw [hfeq, hpow_ord, zero_add] at hmul
    simp only [analyticOrderNatAt, hmul]
  have hsum_S' : (∑ ρ ∈ S', ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) =
      (∑ ρ ∈ S', ((analyticOrderNatAt g ρ : ℂ) / (z - ρ)).re) :=
    Finset.sum_congr rfl fun ρ hρ => by rw [hord_eq ρ hρ]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hfz : f z ≠ 0 := fun h => hz.ne' (haxis z h)
  have hgz : g z ≠ 0 := fun h => hfz (by rw [hgf z, h, mul_zero])
  have hld : logDeriv f z = (k : ℂ) / z + logDeriv g z := by
    have hfeq : f = fun w => w ^ k * g w := funext hgf
    rw [hfeq, logDeriv_fun_mul (f := fun w : ℂ => w ^ k) (g := g) z (pow_ne_zero k hz0) hgz
      ((differentiableAt_id).pow k) (hgd z),
      logDeriv_fun_pow (f := fun w : ℂ => w) differentiableAt_id]
    simp [logDeriv_apply, div_eq_mul_inv]
  have hld_re : (logDeriv f z).re = ((k : ℂ) / z).re + (logDeriv g z).re := by
    rw [hld, Complex.add_re]
  have hk_nn : 0 ≤ ((k : ℂ) / z).re := by
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.le) (Complex.normSq_nonneg _)
  by_cases h0S : (0 : ℂ) ∈ S
  · have hsplit := Finset.add_sum_erase S (fun ρ => ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re) h0S
    rw [← hsplit, sub_zero]
    change ((k : ℂ) / z).re + ∑ ρ ∈ S', ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)).re ≤ (logDeriv f z).re
    linarith only [hmain, hsum_S', hld_re]
  · have hS'_eq : S' = S := Finset.erase_eq_of_notMem h0S
    rw [← hS'_eq]
    linarith only [hmain, hsum_S', hld_re, hk_nn]

/-! ### Part 2: Gamma growth and Hadamard bounds for primitive L-functions and zeta -/

private lemma norm_Gamma_le_exp_RlogR {w : ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hw_re : 1 ≤ w.re) (hw_n : ‖w‖ ≤ R) :
    ‖Complex.Gamma w‖ ≤ Real.exp (R * Real.log (R + 1)) := by
  have hw0 : 0 < w.re := by linarith
  have hnorm : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
    rw [Complex.Gamma_eq_integral hw0]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    rw [Real.Gamma_eq_integral hw0]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  let n : ℕ := ⌊R⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor hR
  have hre_le_R : w.re ≤ R := (Complex.re_le_norm w).trans hw_n
  have hre_le_n1 : w.re ≤ (n : ℝ) + 1 := hre_le_R.trans (Nat.lt_floor_add_one R).le
  have hconv : Real.Gamma w.re ≤ max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by
    let t : ℝ := (w.re - 1) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hn_pos.le
    have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    let a₁ : ℝ := 1 - t
    have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; linarith
    have hpt : a₁ • (1 : ℝ) + t • ((n : ℝ) + 1) = w.re := by
      simp only [smul_eq_mul, a₁, t]; field_simp [hn_pos.ne']; ring
    have hc := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show ((n : ℝ) + 1) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
      ha₁ ht0 (show a₁ + t = 1 by dsimp [a₁]; ring)
    rw [hpt] at hc
    simp only [smul_eq_mul, a₁] at hc
    calc Real.Gamma w.re
        ≤ (1 - t) * Real.Gamma 1 + t * Real.Gamma ((n : ℝ) + 1) := hc
      _ ≤ (1 - t) * max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) +
            t * max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) := by ring
  have hgn : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hfac_ge1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hmax : max (Real.Gamma 1) (Real.Gamma ((n : ℝ) + 1)) = (n.factorial : ℝ) := by
    rw [Real.Gamma_one, hgn]; exact max_eq_right hfac_ge1
  have hfac_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hn_le_R : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hpow_le : (n : ℝ) ^ n ≤ Real.exp (R * Real.log (R + 1)) := by
    have h1 : (n : ℝ) ^ n ≤ (R + 1) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) n
    have h2 : (R + 1) ^ n = Real.exp ((n : ℝ) * Real.log (R + 1)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
    have h3 : (n : ℝ) * Real.log (R + 1) ≤ R * Real.log (R + 1) :=
      mul_le_mul_of_nonneg_right hn_le_R (Real.log_nonneg (by linarith))
    exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr h3))
  exact hnorm.trans (hconv.trans (hmax.le.trans (hfac_pow.trans hpow_le)))

private lemma tendsto_log_div_sq (C A B : ℝ) :
    Tendsto (fun R : ℝ => (C + A * R * Real.log (R + B)) / R ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 2).const_mul C
  have h2 : Tendsto (fun R : ℝ => A * (Real.log (R + B) / R)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun R : ℝ => R + B) atTop atTop :=
      tendsto_atTop_add_const_right _ B tendsto_id
    have hlogB : Tendsto (fun R : ℝ => Real.log (R + B) / (R + B)) atTop (𝓝 0) :=
      hlog.comp hshift
    have hratio : Tendsto (fun R : ℝ => (R + B) / R) atTop (𝓝 1) := by
      have hB : Tendsto (fun R : ℝ => B / R) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul B).congr fun R => (div_eq_mul_inv B R).symm
      have h0 : Tendsto (fun R : ℝ => 1 + B / R) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hB
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']
    have hmul := (hlogB.mul hratio).const_mul A
    rw [zero_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-B))] with R hR
    have hRB : R + B ≠ 0 := by linarith [le_max_right (0 : ℝ) (-B)]
    have hR0 : R ≠ 0 := by linarith [le_max_left (0 : ℝ) (-B)]
    field_simp [hRB, hR0]
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  field_simp [hR.ne']

private lemma norm_zeta_real_le_two {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta (2 : ℂ)‖ := by
  have h1 : 1 < ((σ : ℂ)).re := by simp; linarith
  have h2 : 1 < ((2 : ℂ)).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_cpow h1, zeta_eq_tsum_one_div_nat_cpow h2]
  have hpos2 : ∀ n : ℕ, 0 ≤ (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
    intro n; split_ifs <;> positivity
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsum_σ : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (σ : ℂ)‖) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ))
    refine h.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      simp [hσc, Real.zero_rpow (by linarith : σ ≠ 0)]
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [norm_div, norm_one, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, one_div]
  have hsum_2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hval2 : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (2 : ℂ)) =
      ((∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [one_div, h2c, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le, ← Complex.ofReal_inv]
  rw [hval2, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
  refine (norm_tsum_le_tsum_norm hsum_σ).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_σ hsum_2
  by_cases hn : n = 0
  · subst hn
    simp [hσc]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [norm_div, norm_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn0 2) (Real.rpow_le_rpow_of_exponent_le hn1 hσ)

private lemma norm_completedLFunction_right_half_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ1 : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ R →
      ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤
        Real.exp (C + 2 * R * Real.log (R + 3)) := by
  obtain ⟨Cs, hCs⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.GammaRatioAllT.norm_completedLFunction_strip_bounded
    χ (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  have hcomp : IsCompact (closedBall (0 : ℂ) 3) := isCompact_closedBall 0 3
  have hcont : Continuous (fun z : ℂ => DirichletCharacter.completedLFunction χ (1 / 2 + z)) :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp (continuous_const.add continuous_id)
  obtain ⟨Cc, hCc⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) + 1
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hMpos : 0 < M := by linarith
  refine ⟨Real.log M, Real.log_nonneg hM1, fun R hR z hzre hzR => ?_⟩
  by_cases hre2 : z.re ≤ 3 / 2
  · by_cases him1 : |z.im| ≤ 1
    · have hball : z ∈ closedBall (0 : ℂ) 3 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1 : z.re * z.re ≤ (3 / 2) ^ 2 := by nlinarith
          have h2 : z.im * z.im ≤ 1 := by
            have := sq_le_sq.mpr (show |z.im| ≤ |1| by simpa using him1)
            nlinarith
          nlinarith
        nlinarith [norm_nonneg z]
      have hb : ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤ Cc := hCc z hball
      have hCcM : Cc ≤ M := by
        have : Cc ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have hexp : M ≤ Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by
        rw [Real.exp_add, Real.exp_log hMpos]
        exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
      exact hb.trans (hCcM.trans hexp)
    · have him1' : 1 ≤ |(1 / 2 + z).im| := by
        have : (1 / 2 + z).im = z.im := by simp
        rw [this]; linarith
      have hs1 : (1 / 2 : ℝ) ≤ (1 / 2 + z).re := by simp; linarith
      have hs2 : (1 / 2 + z).re ≤ 2 := by simp; linarith
      have hb : ‖DirichletCharacter.completedLFunction χ (1 / 2 + z)‖ ≤ Cs := hCs (1 / 2 + z) hs1 hs2 him1'
      have hCsM : Cs ≤ M := by
        have : Cs ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hexp : M ≤ Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by
        rw [Real.exp_add, Real.exp_log hMpos]
        exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
      exact hb.trans (hCsM.trans hexp)
  · set s : ℂ := 1 / 2 + z
    have hs_re : 2 ≤ s.re := by simp [s]; linarith
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
    have hγne : χ.gammaFactor s ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hfac : DirichletCharacter.completedLFunction χ s = χ.LFunction s * χ.gammaFactor s :=
      ((eq_div_iff hγne).mp (χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0))).symm
    rw [hfac, norm_mul]
    have hL : ‖χ.LFunction s‖ ≤ ‖riemannZeta (2 : ℂ)‖ :=
      (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.norm_LFunction_le_zeta χ (by linarith)).trans
        (norm_zeta_real_le_two hs_re)
    have hLM : ‖χ.LFunction s‖ ≤ M := by
      have : ‖riemannZeta (2 : ℂ)‖ ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hG : ‖χ.gammaFactor s‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hG_gen : ∀ u : ℂ, 2 ≤ u.re → ‖u‖ ≤ R + 2 →
          ‖Complex.Gammaℝ u‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
        intro u hu_re hu_n
        rw [Complex.Gammaℝ_def, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hpi_le : Real.pi ^ ((-u / 2).re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hpi1 (by simp; linarith)
        have hu2_re : 1 ≤ (u / 2).re := by simp; linarith
        have hu2_n' : ‖u / 2‖ ≤ (R + 2) / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
        have h1 : ‖Complex.Gamma (u / 2)‖ ≤ Real.exp (((R + 2) / 2) * Real.log ((R + 2) / 2 + 1)) :=
          norm_Gamma_le_exp_RlogR (R := (R + 2) / 2) (by linarith) hu2_re hu2_n'
        have hlog_le : Real.log ((R + 2) / 2 + 1) ≤ Real.log (R + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        have hmul : ((R + 2) / 2) * Real.log ((R + 2) / 2 + 1) ≤ 2 * R * Real.log (R + 3) :=
          mul_le_mul (by linarith) hlog_le (Real.log_nonneg (by linarith)) (by linarith)
        exact (mul_le_of_le_one_left (norm_nonneg _) hpi_le).trans (h1.trans (Real.exp_le_exp.mpr hmul))
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · refine hG_gen s hs_re ?_
        calc ‖s‖ = ‖(1 / 2 : ℂ) + z‖ := rfl
          _ ≤ ‖(1 / 2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 / 2 + R := by norm_num; linarith
          _ ≤ R + 2 := by linarith
      · refine hG_gen (s + 1) (by simp; linarith) ?_
        calc ‖s + 1‖ = ‖(3 / 2 : ℂ) + z‖ := by congr 1; dsimp [s]; ring
          _ ≤ ‖(3 / 2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 3 / 2 + R := by norm_num; linarith
          _ ≤ R + 2 := by linarith
    calc ‖χ.LFunction s‖ * ‖χ.gammaFactor s‖
        ≤ M * Real.exp (2 * R * Real.log (R + 3)) := mul_le_mul hLM hG (norm_nonneg _) hMpos.le
      _ = Real.exp (Real.log M + 2 * R * Real.log (R + 3)) := by rw [Real.exp_add, Real.exp_log hMpos]

private lemma differentiableAt_gammaFactor_aux {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hΓ : χ.gammaFactor z ≠ 0) : DifferentiableAt ℂ χ.gammaFactor z := by
  rcases χ.even_or_odd with he | ho
  · rw [funext he.gammaFactor_def] at hΓ ⊢
    have h := (differentiable_Gammaℝ_inv z).inv (inv_ne_zero hΓ)
    change DifferentiableAt ℂ (fun w => ((Complex.Gammaℝ w)⁻¹)⁻¹) z at h
    simpa only [inv_inv] using h
  · rw [funext ho.gammaFactor_def] at hΓ ⊢
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gammaℝ (w + 1))⁻¹) z := by
      have h0 : DifferentiableAt ℂ ((fun s : ℂ => s.Gammaℝ⁻¹) ∘ (fun w : ℂ => w + 1)) z :=
        DifferentiableAt.comp z (differentiable_Gammaℝ_inv (z + 1)) (differentiableAt_id.add_const (1 : ℂ))
      exact h0
    have h := h1.inv (inv_ne_zero hΓ)
    change DifferentiableAt ℂ (fun w => ((Complex.Gammaℝ (w + 1))⁻¹)⁻¹) z at h
    simpa only [inv_inv] using h

private lemma analyticOrderAt_comp_affine {f : ℂ → ℂ} {c b z : ℂ} (hc : c ≠ 0)
    (hf : AnalyticAt ℂ f (c * z + b)) :
    analyticOrderAt (fun w : ℂ => f (c * w + b)) z = analyticOrderAt f (c * z + b) := by
  let φ : ℂ → ℂ := fun w => c * w + b
  have hφ_an : AnalyticAt ℂ φ z := (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hf' : AnalyticAt ℂ f (φ z) := hf
  have hcomp_an : AnalyticAt ℂ (fun w => f (φ w)) z := hf'.comp hφ_an
  have hcont : ContinuousAt φ z := hφ_an.continuousAt
  by_cases htop : analyticOrderAt f (c * z + b) = ⊤
  · rw [htop]
    have h0 : f =ᶠ[𝓝 (φ z)] 0 := analyticOrderAt_eq_top.mp htop
    have h0' : (fun w : ℂ => f (φ w)) =ᶠ[𝓝 z] 0 := hcont.eventually h0
    exact analyticOrderAt_eq_top.mpr h0'
  · obtain ⟨g, hg, hg0, hfac⟩ := hf.analyticOrderAt_ne_top.mp htop
    set n := analyticOrderNatAt f (c * z + b)
    have hn_eq : (n : ENat) = analyticOrderAt f (c * z + b) := ENat.natCast_toNat htop
    rw [← hn_eq]
    have hpull : (fun w : ℂ => f (φ w)) =ᶠ[𝓝 z]
        fun w : ℂ => (w - z) ^ n • (c ^ n * g (φ w)) := by
      filter_upwards [hcont.eventually hfac] with w hw
      have hsub : φ w - (c * z + b) = c * (w - z) := by dsimp [φ]; ring
      change f (φ w) = (φ w - (c * z + b)) ^ n • g (φ w) at hw
      rw [hw, smul_eq_mul, smul_eq_mul, hsub, mul_pow]
      ring
    have hg' : AnalyticAt ℂ g (φ z) := hg
    have hg'_an : AnalyticAt ℂ (fun w : ℂ => c ^ n * g (φ w)) z :=
      analyticAt_const.mul (hg'.comp hφ_an)
    have hg'_ne : c ^ n * g (φ z) ≠ 0 := mul_ne_zero (pow_ne_zero n hc) hg0
    exact (hcomp_an.analyticOrderAt_eq_natCast (n := n)).mpr ⟨fun w => c ^ n * g (φ w), hg'_an, hg'_ne, hpull⟩

private lemma hadamard_primitive_dirichlet (hGRH : GRHHyp) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {a : ℝ} (ha : 1 / 2 < a)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ χ.LFunction s = 0) :
    ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) ≤
      (1 / 2) * Real.log ((q : ℝ) / Real.pi) +
      (1 / 2) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
      (logDeriv χ.LFunction ((1 / 2 + a : ℝ) : ℂ)).re := by
  classical
  have hχ1 : χ ≠ 1 := by
    intro h; have hq1 : q = 1 := by simpa [h, DirichletCharacter.conductor_one] using hχ.symm
    omega
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hχinv : χ⁻¹.IsPrimitive := hχ.inv
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Λ₁ (z : ℂ) : ℂ := DirichletCharacter.completedLFunction χ (1 / 2 + z)
  let Λ₂ (z : ℂ) : ℂ := DirichletCharacter.completedLFunction χ⁻¹ (1 / 2 + z)
  let F (z : ℂ) : ℂ := (q : ℂ) ^ z * Λ₁ z * Λ₂ z
  have hΛ₁d : Differentiable ℂ Λ₁ :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).comp (differentiable_id.const_add _)
  have hΛ₂d : Differentiable ℂ Λ₂ :=
    (DirichletCharacter.differentiable_completedLFunction hχ1').comp (differentiable_id.const_add _)
  have hFd : Differentiable ℂ F :=
    (((differentiable_id.const_cpow (.inl hq0)).mul hΛ₁d).mul hΛ₂d)
  have hfe1 : ∀ w : ℂ, Λ₁ w = (q : ℂ) ^ (-w) * DirichletCharacter.rootNumber χ * Λ₂ (-w) := by
    intro w
    have h := hχ.completedLFunction_one_sub (1 / 2 - w)
    have h1 : (1 : ℂ) - (1 / 2 - w) = 1 / 2 + w := by ring
    have h2 : (1 / 2 : ℂ) - w - 1 / 2 = -w := by ring
    have h3 : (1 / 2 : ℂ) + (-w) = 1 / 2 - w := by ring
    dsimp [Λ₁, Λ₂]
    rw [← h1, h, h2, h3]
  have hfe2 : ∀ w : ℂ, Λ₂ w = (q : ℂ) ^ (-w) * DirichletCharacter.rootNumber χ⁻¹ * Λ₁ (-w) := by
    intro w
    have h := hχinv.completedLFunction_one_sub (1 / 2 - w)
    have h1 : (1 : ℂ) - (1 / 2 - w) = 1 / 2 + w := by ring
    have h2 : (1 / 2 : ℂ) - w - 1 / 2 = -w := by ring
    have h3 : (1 / 2 : ℂ) + (-w) = 1 / 2 - w := by ring
    dsimp [Λ₁, Λ₂]
    rw [inv_inv] at h
    rw [← h1, h, h2, h3]
  have hΛ₁_2 : Λ₁ 2 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by norm_num)
  have hΛ₂_2 : Λ₂ 2 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1') (by norm_num)
  have hroot_mul : DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ = 1 := by
    have h1 := hfe1 2
    have h2 := hfe2 (-2)
    rw [neg_neg] at h2
    rw [h2] at h1
    have hqpow : (q : ℂ) ^ (-2 : ℂ) * (q : ℂ) ^ (2 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hq0]; simp
    have h3 : (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ 2 = 1 * Λ₁ 2 := by
      calc (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ 2
          = ((q : ℂ) ^ (-2 : ℂ) * (q : ℂ) ^ (2 : ℂ)) *
              (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ 2 := by
                rw [hqpow, one_mul]
        _ = (q : ℂ) ^ (-2 : ℂ) * DirichletCharacter.rootNumber χ *
              ((q : ℂ) ^ (-(-2 : ℂ)) * DirichletCharacter.rootNumber χ⁻¹ * Λ₁ 2) := by
                rw [neg_neg]; ring
        _ = Λ₁ 2 := h1.symm
        _ = 1 * Λ₁ 2 := (one_mul _).symm
    exact mul_right_cancel₀ hΛ₁_2 h3
  have hFeven : ∀ w : ℂ, F (-w) = F w := by
    intro w
    dsimp [F]
    rw [hfe1 (-w), hfe2 (-w), neg_neg]
    have hqmul : (q : ℂ) ^ (-w) * (q : ℂ) ^ w * (q : ℂ) ^ w = (q : ℂ) ^ w := by
      rw [← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero, one_mul]
    calc (q : ℂ) ^ (-w) * ((q : ℂ) ^ w * DirichletCharacter.rootNumber χ * Λ₂ w) *
            ((q : ℂ) ^ w * DirichletCharacter.rootNumber χ⁻¹ * Λ₁ w)
        = ((q : ℂ) ^ (-w) * (q : ℂ) ^ w * (q : ℂ) ^ w) *
            (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Λ₁ w * Λ₂ w := by ring
      _ = (q : ℂ) ^ w * Λ₁ w * Λ₂ w := by rw [hqmul, hroot_mul, mul_one]
  have hFne : ∃ z₀ : ℂ, F z₀ ≠ 0 :=
    ⟨2, mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hq0)) hΛ₁_2) hΛ₂_2⟩
  have haxis_char : ∀ {ψ : DirichletCharacter ℂ q}, ψ.IsPrimitive → ψ ≠ 1 →
      ∀ w : ℂ, DirichletCharacter.completedLFunction ψ (1 / 2 + w) = 0 → w.re = 0 := by
    intro ψ hψ hψ1 w hw
    have hlt1 : (1 / 2 + w).re < 1 := by
      by_contra h
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re ψ (.inl hψ1) (not_lt.mp h) hw
    have hgt0 : 0 < (1 / 2 + w).re := by
      by_contra h
      exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
        hψ hψ1 (not_lt.mp h) hw
    have hγne : ψ.gammaFactor (1 / 2 + w) ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hgt0
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by
          have h1 : (1 / 2 + w + 1).re = (1 / 2 + w).re + 1 := by simp
          linarith [hgt0, h1])
    have hs0 : (1 / 2 : ℂ) + w ≠ 0 := fun h => by rw [h] at hgt0; simp at hgt0
    have hL0 : ψ.LFunction (1 / 2 + w) = 0 := by
      rw [ψ.LFunction_eq_completed_div_gammaFactor _ (.inl hs0), hw, zero_div]
    have hre := zero_re_eq_half hGRH ψ hψ hgt0 hlt1 hL0
    have hre' : (1 / 2 + w).re = 1 / 2 + w.re := by simp
    linarith only [hre, hre']
  have hFaxis : ∀ w : ℂ, F w = 0 → w.re = 0 := by
    intro w hw
    dsimp [F] at hw
    have hqne : (q : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
    rcases mul_eq_zero.mp hw with h12 | h2
    · rcases mul_eq_zero.mp h12 with hq0' | h1
      · exact absurd hq0' hqne
      · exact haxis_char hχ hχ1 w h1
    · exact haxis_char hχinv hχ1' w h2
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_completedLFunction_right_half_le χ hχ1
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_completedLFunction_right_half_le χ⁻¹ hχ1'
  let LF (R : ℝ) : ℝ := (C₁ + C₂) + (4 + Real.log (q : ℝ)) * R * Real.log (R + 3)
  have hFbound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R → ‖F w‖ ≤ Real.exp (LF R) := by
    intro R hR w hw
    have hlog3 : 1 ≤ Real.log (R + 3) := by
      have h1 : Real.exp 1 ≤ R + 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (R + 3) := Real.log_le_log (Real.exp_pos 1) h1
    have hpos_half : ∀ v : ℂ, 0 ≤ v.re → ‖v‖ ≤ R → ‖F v‖ ≤ Real.exp (LF R) := by
      intro v hvre hvR
      dsimp [F, Λ₁, Λ₂]
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0R]
      have hq_le : (q : ℝ) ^ v.re ≤ Real.exp (Real.log (q : ℝ) * R * Real.log (R + 3)) := by
        rw [Real.rpow_def_of_pos hq0R]
        apply Real.exp_le_exp.mpr
        have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
        have hv_le : v.re ≤ R := (Complex.re_le_norm v).trans hvR
        calc Real.log (q : ℝ) * v.re ≤ Real.log (q : ℝ) * R := mul_le_mul_of_nonneg_left hv_le hqlog
          _ ≤ Real.log (q : ℝ) * R * Real.log (R + 3) := le_mul_of_one_le_right (by positivity) hlog3
      have h1 := hC₁ R hR v hvre hvR
      have h2 := hC₂ R hR v hvre hvR
      calc (q : ℝ) ^ v.re * ‖DirichletCharacter.completedLFunction χ (1 / 2 + v)‖ *
              ‖DirichletCharacter.completedLFunction χ⁻¹ (1 / 2 + v)‖
          ≤ Real.exp (Real.log (q : ℝ) * R * Real.log (R + 3)) *
              Real.exp (C₁ + 2 * R * Real.log (R + 3)) *
              Real.exp (C₂ + 2 * R * Real.log (R + 3)) := by gcongr
        _ = Real.exp (LF R) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [LF]; ring
    rcases le_total 0 w.re with hge | hle
    · exact hpos_half w hge hw
    · rw [← hFeven w]
      exact hpos_half (-w) (by simp; linarith) (by simpa using hw)
  have hFsmall : Tendsto (fun R : ℝ => LF R / R ^ 2) atTop (𝓝 0) :=
    tendsto_log_div_sq (C₁ + C₂) (4 + Real.log (q : ℝ)) 3
  let S₁ : Finset ℂ := Z.image (fun s => s - 1 / 2)
  let S₂ : Finset ℂ := Z.image (fun s => 1 / 2 - s)
  let S : Finset ℂ := S₁ ∪ S₂
  have hS : ∀ ρ ∈ S, F ρ = 0 := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h1 | h2
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
      have hsZ := hZ s hs
      have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
      have hγne : χ.gammaFactor s ≠ 0 := by
        rw [DirichletCharacter.gammaFactor]
        split_ifs
        · exact Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
        · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hsZ.1])
      have hΛ0 : Λ₁ (s - 1 / 2) = 0 := by
        dsimp [Λ₁]
        rw [show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring]
        have h := χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0)
        rw [hsZ.2.2] at h
        exact (div_eq_zero_iff.mp h.symm).resolve_right hγne
      dsimp [F]; rw [hΛ0, mul_zero, zero_mul]
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
      have hsZ := hZ s hs
      have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
      have hγne : χ.gammaFactor s ≠ 0 := by
        rw [DirichletCharacter.gammaFactor]
        split_ifs
        · exact Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
        · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hsZ.1])
      have hΛ₁0 : Λ₁ (s - 1 / 2) = 0 := by
        dsimp [Λ₁]
        rw [show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring]
        have h := χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0)
        rw [hsZ.2.2] at h
        exact (div_eq_zero_iff.mp h.symm).resolve_right hγne
      have hΛ₂0 : Λ₂ (1 / 2 - s) = 0 := by
        rw [hfe2 (1 / 2 - s), show -(1 / 2 - s) = s - 1 / 2 by ring, hΛ₁0, mul_zero]
      dsimp [F]; rw [hΛ₂0, mul_zero]
  have hmain := even_entire_zero_sum_le_logDeriv_any hFd hFne hFeven hFaxis LF hFbound hFsmall S hS
    (z := (a : ℂ)) (by simp; linarith)
  have hord_F : ∀ ρ ∈ S, analyticOrderNatAt F ρ = analyticOrderNatAt Λ₁ ρ + analyticOrderNatAt Λ₂ ρ := by
    intro ρ _
    have hq_an : AnalyticAt ℂ (fun w : ℂ => (q : ℂ) ^ w) ρ :=
      (differentiable_id.const_cpow (.inl hq0)).analyticAt ρ
    have hq_ord : analyticOrderAt (fun w : ℂ => (q : ℂ) ^ w) ρ = 0 :=
      hq_an.analyticOrderAt_eq_zero.mpr (Complex.cpow_ne_zero_iff.mpr (.inl hq0))
    have hΛ₁_an : AnalyticOnNhd ℂ Λ₁ Set.univ := fun w _ => hΛ₁d.analyticAt w
    have hΛ₂_an : AnalyticOnNhd ℂ Λ₂ Set.univ := fun w _ => hΛ₂d.analyticAt w
    have hΛ₁_fin : analyticOrderAt Λ₁ ρ ≠ ⊤ := by
      have h := (hΛ₁_an.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
        ⟨⟨2, mem_univ _⟩, by rw [(hΛ₁d.analyticAt 2).analyticOrderAt_eq_zero.mpr hΛ₁_2]; simp⟩
      exact h ⟨ρ, mem_univ _⟩
    have hΛ₂_fin : analyticOrderAt Λ₂ ρ ≠ ⊤ := by
      have h := (hΛ₂_an.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
        ⟨⟨2, mem_univ _⟩, by rw [(hΛ₂d.analyticAt 2).analyticOrderAt_eq_zero.mpr hΛ₂_2]; simp⟩
      exact h ⟨ρ, mem_univ _⟩
    have hm1 := analyticOrderAt_mul (hq_an.mul (hΛ₁d.analyticAt ρ)) (hΛ₂d.analyticAt ρ)
    have hm2 := analyticOrderAt_mul hq_an (hΛ₁d.analyticAt ρ)
    have hFeq : ((fun w : ℂ => (q : ℂ) ^ w) * Λ₁) * Λ₂ = F := by ext w; rfl
    rw [hFeq, hm2, hq_ord, zero_add] at hm1
    have hn1 := ENat.natCast_toNat hΛ₁_fin
    have hn2 := ENat.natCast_toNat hΛ₂_fin
    have hF_fin : analyticOrderAt F ρ ≠ ⊤ := by rw [hm1]; exact WithTop.add_ne_top.mpr ⟨hΛ₁_fin, hΛ₂_fin⟩
    have hcoe : ((analyticOrderNatAt F ρ : ℕ) : ENat) = ((analyticOrderNatAt Λ₁ ρ + analyticOrderNatAt Λ₂ ρ : ℕ) : ENat) := by
      simp only [analyticOrderNatAt, Nat.cast_add, hn1, hn2]
      rw [ENat.natCast_toNat hF_fin, hm1]
    exact Nat.cast_injective hcoe
  have hterm_eq : ∀ ρ ∈ S, ((analyticOrderNatAt F ρ : ℂ) / ((a : ℂ) - ρ)).re =
      (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) +
      (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) := by
    intro ρ hρ
    have hax : ρ.re = 0 := hFaxis ρ (hS ρ hρ)
    rw [hord_F ρ hρ, Nat.cast_add]
    simp only [Complex.div_re, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, add_zero,
      zero_mul, zero_div, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, hax, sub_zero, zero_sub, Complex.normSq_apply]
    ring
  have hsum_split : (∑ ρ ∈ S, ((analyticOrderNatAt F ρ : ℂ) / ((a : ℂ) - ρ)).re) =
      (∑ ρ ∈ S, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2))) +
      (∑ ρ ∈ S, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm_eq
  have hsub1 : ∑ ρ ∈ S₁, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity
  have hsub2 : ∑ ρ ∈ S₂, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => by positivity
  have hord_Λ₁ : ∀ s ∈ Z, analyticOrderNatAt Λ₁ (s - 1 / 2) = analyticOrderNatAt χ.LFunction s := by
    intro s hs
    have hsZ := hZ s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
    have hγne : χ.gammaFactor s ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hsZ.1])
    have hγan : AnalyticAt ℂ χ.gammaFactor s := by
      have hd : DifferentiableOn ℂ χ.gammaFactor {w : ℂ | 0 < w.re} := by
        intro w hw
        have hne : χ.gammaFactor w ≠ 0 := by
          rw [DirichletCharacter.gammaFactor]
          split_ifs
          · exact Complex.Gammaℝ_ne_zero_of_re_pos hw
          · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [Set.mem_ofPred.mp hw])
        exact (differentiableAt_gammaFactor_aux χ hne).differentiableWithinAt
      exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsZ.1)
    have hγord : analyticOrderAt χ.gammaFactor s = 0 := hγan.analyticOrderAt_eq_zero.mpr hγne
    have hLan : AnalyticAt ℂ χ.LFunction s := (DirichletCharacter.differentiable_LFunction hχ1).analyticAt s
    have hloc : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s] fun w => χ.LFunction w * χ.gammaFactor w := by
      filter_upwards [isOpen_ne.mem_nhds hs0, hγan.continuousAt.eventually_ne hγne] with w hw0 hwγ
      exact ((eq_div_iff hwγ).mp (χ.LFunction_eq_completed_div_gammaFactor w (.inl hw0))).symm
    have hord_comp : analyticOrderAt (DirichletCharacter.completedLFunction χ) s = analyticOrderAt χ.LFunction s := by
      rw [analyticOrderAt_congr hloc, show (fun w => χ.LFunction w * χ.gammaFactor w) = χ.LFunction * χ.gammaFactor from rfl,
        analyticOrderAt_mul hLan hγan, hγord, add_zero]
    have hshift : analyticOrderAt Λ₁ (s - 1 / 2) = analyticOrderAt (DirichletCharacter.completedLFunction χ) s := by
      have h1 := analyticOrderAt_comp_affine (f := DirichletCharacter.completedLFunction χ)
        (c := 1) (b := 1 / 2) (z := s - 1 / 2) one_ne_zero
        ((DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt _)
      have heq1 : (fun w : ℂ => DirichletCharacter.completedLFunction χ (1 * w + 1 / 2)) = Λ₁ := by
        ext w; dsimp [Λ₁]; ring_nf
      rw [heq1, show (1 : ℂ) * (s - 1 / 2) + 1 / 2 = s by ring] at h1
      exact h1
    simp only [analyticOrderNatAt, hshift, hord_comp]
  have hord_Λ₂ : ∀ s ∈ Z, analyticOrderNatAt Λ₂ (1 / 2 - s) = analyticOrderNatAt χ.LFunction s := by
    intro s hs
    let c (w : ℂ) : ℂ := (q : ℂ) ^ (-w) * DirichletCharacter.rootNumber χ⁻¹
    have hcan : AnalyticAt ℂ c (1 / 2 - s) :=
      (((differentiable_id.neg).const_cpow (.inl hq0)).mul_const _).analyticAt _
    have hcne : c (1 / 2 - s) ≠ 0 := by
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hq0)) ?_
      intro h0
      rw [h0, mul_zero] at hroot_mul
      exact zero_ne_one hroot_mul
    have hcord : analyticOrderAt c (1 / 2 - s) = 0 := hcan.analyticOrderAt_eq_zero.mpr hcne
    have hfe_eq : Λ₂ = c * (fun w => Λ₁ (-w)) := funext hfe2
    have hneg_an : AnalyticAt ℂ (fun w => Λ₁ (-w)) (1 / 2 - s) :=
      (hΛ₁d.analyticAt _).comp (differentiable_neg.analyticAt _)
    have hneg_ord : analyticOrderAt (fun w => Λ₁ (-w)) (1 / 2 - s) = analyticOrderAt Λ₁ (s - 1 / 2) := by
      have h1 := analyticOrderAt_comp_affine (f := Λ₁) (c := -1) (b := 0) (z := 1 / 2 - s)
        (by norm_num) (hΛ₁d.analyticAt _)
      have heq1 : (fun w : ℂ => Λ₁ ((-1 : ℂ) * w + 0)) = fun w => Λ₁ (-w) := by ext w; ring_nf
      rw [heq1, show (-1 : ℂ) * (1 / 2 - s) + 0 = s - 1 / 2 by ring] at h1
      exact h1
    have hord_eq : analyticOrderAt Λ₂ (1 / 2 - s) = analyticOrderAt Λ₁ (s - 1 / 2) := by
      rw [hfe_eq, analyticOrderAt_mul hcan hneg_an, hcord, zero_add, hneg_ord]
    simp only [analyticOrderNatAt, hord_eq]
    exact hord_Λ₁ s hs
  have hS1_eq : ∑ ρ ∈ S₁, (analyticOrderNatAt Λ₁ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) =
      ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) := by
    rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hord_Λ₁ s hs]
    have him : (s - 1 / 2).im = s.im := by simp
    rw [him]
  have hS2_eq : ∑ ρ ∈ S₂, (analyticOrderNatAt Λ₂ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) =
      ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) := by
    rw [Finset.sum_image (fun x _ y _ h => sub_right_injective h)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hord_Λ₂ s hs]
    have him : (1 / 2 - s).im = -s.im := by simp
    rw [him, neg_sq]
  -- Now evaluate (logDeriv F a).re
  set σ : ℝ := 1 / 2 + a
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσc : (1 / 2 : ℂ) + (a : ℂ) = (σ : ℂ) := by dsimp [σ]; push_cast; ring
  have hΛ₁a : Λ₁ (a : ℂ) ≠ 0 := by
    dsimp [Λ₁]; rw [hσc]
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; linarith)
  have hΛ₂a : Λ₂ (a : ℂ) ≠ 0 := by
    dsimp [Λ₂]; rw [hσc]
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1') (by simp; linarith)
  have hqpow_ne : (q : ℂ) ^ (a : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
  have hldF : logDeriv F (a : ℂ) = Complex.log (q : ℂ) +
      logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ) +
      logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (σ : ℂ) := by
    have h1 := logDeriv_fun_mul (f := fun w => (q : ℂ) ^ w * Λ₁ w) (g := Λ₂) (a : ℂ)
      (mul_ne_zero hqpow_ne hΛ₁a) hΛ₂a ((differentiable_id.const_cpow (.inl hq0) |>.mul hΛ₁d) _) (hΛ₂d _)
    have h2 := logDeriv_fun_mul (f := fun w => (q : ℂ) ^ w) (g := Λ₁) (a : ℂ)
      hqpow_ne hΛ₁a ((differentiable_id.const_cpow (.inl hq0)) _) (hΛ₁d _)
    have h3 : logDeriv (fun w : ℂ => (q : ℂ) ^ w) (a : ℂ) = Complex.log (q : ℂ) := by
      have hd : HasDerivAt (fun w : ℂ => (q : ℂ) ^ w) ((q : ℂ) ^ (a : ℂ) * Complex.log (q : ℂ)) (a : ℂ) := by
        simpa using (hasDerivAt_id (a : ℂ)).const_cpow (.inl hq0)
      rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hqpow_ne]
    have h4 : logDeriv Λ₁ (a : ℂ) = logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ) := by
      have hc := logDeriv_fun_comp (f := DirichletCharacter.completedLFunction χ)
        (g := fun w : ℂ => (1 / 2 : ℂ) + w) (x := (a : ℂ))
        ((DirichletCharacter.differentiable_completedLFunction hχ1) _) (differentiableAt_id.const_add _)
      have hd1 : deriv (fun w : ℂ => (1 / 2 : ℂ) + w) (a : ℂ) = 1 := ((hasDerivAt_id (a : ℂ)).const_add _).deriv
      change logDeriv (fun x => DirichletCharacter.completedLFunction χ (1 / 2 + x)) (a : ℂ) = _
      rw [hc, hd1, mul_one, hσc]
    have h5 : logDeriv Λ₂ (a : ℂ) = logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (σ : ℂ) := by
      have hc := logDeriv_fun_comp (f := DirichletCharacter.completedLFunction χ⁻¹)
        (g := fun w : ℂ => (1 / 2 : ℂ) + w) (x := (a : ℂ))
        ((DirichletCharacter.differentiable_completedLFunction hχ1') _) (differentiableAt_id.const_add _)
      have hd1 : deriv (fun w : ℂ => (1 / 2 : ℂ) + w) (a : ℂ) = 1 := ((hasDerivAt_id (a : ℂ)).const_add _).deriv
      change logDeriv (fun x => DirichletCharacter.completedLFunction χ⁻¹ (1 / 2 + x)) (a : ℂ) = _
      rw [hc, hd1, mul_one, hσc]
    change logDeriv (fun w => (q : ℂ) ^ w * Λ₁ w * Λ₂ w) (a : ℂ) = _
    rw [h1, h2, h3, h4, h5]
  have hconj : (logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (σ : ℂ)).re =
      (logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ)).re := by
    have h := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completedLFunction_conj
      χ hχ1 (σ : ℂ)
    rw [Complex.conj_ofReal] at h
    have hre := congrArg Complex.re h
    simpa [Complex.conj_re] using hre.symm
  have hLσ : χ.LFunction (σ : ℂ) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hχ1) (by simp; linarith)
  have hγσ : χ.gammaFactor (σ : ℂ) ≠ 0 := by
    rw [DirichletCharacter.gammaFactor]
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hldΛ : logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ) =
      logDeriv χ.LFunction (σ : ℂ) + logDeriv χ.gammaFactor (σ : ℂ) := by
    have hγd := differentiableAt_gammaFactor_aux χ hγσ
    have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hloc : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 (σ : ℂ)] fun w => χ.LFunction w * χ.gammaFactor w := by
      filter_upwards [isOpen_ne.mem_nhds hσ0, hγd.continuousAt.eventually_ne hγσ] with w hw0 hwγ
      exact ((eq_div_iff hwγ).mp (χ.LFunction_eq_completed_div_gammaFactor w (.inl hw0))).symm
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
      logDeriv_fun_mul (σ : ℂ) hLσ hγσ ((DirichletCharacter.differentiable_LFunction hχ1) _) hγd]
  have hldγ := GoldbachR581.logDeriv_gammaFactor_eq_digamma hγσ
  have hdig_arg : (((σ : ℂ) + if χ.Even then (0 : ℂ) else 1) / 2) =
      (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ) := by
    split_ifs <;> simp [σ]
  have hldF_re : (logDeriv F (a : ℂ)).re =
      Real.log ((q : ℝ) / Real.pi) +
      (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
      2 * (logDeriv χ.LFunction (σ : ℂ)).re := by
    rw [hldF, Complex.add_re, Complex.add_re, hconj, hldΛ, Complex.add_re, hldγ, hdig_arg]
    rw [← Complex.ofReal_natCast, Complex.log_ofReal_re,
      show ((Real.pi : ℂ)) = ((Real.pi : ℝ) : ℂ) from rfl,
      Real.log_div hq0R.ne' Real.pi_pos.ne']
    have hpi_re : (Complex.log (Real.pi : ℂ)).re = Real.log Real.pi := by
      simpa using Complex.log_ofReal_re Real.pi
    have h2re : ((-Complex.log (Real.pi : ℂ) +
        Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)) / 2).re =
        (-Real.log Real.pi +
          (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re) / 2 := by
      simp [hpi_re]
    rw [h2re]
    ring
  linarith only [hmain, hsum_split, hsub1, hsub2, hS1_eq, hS2_eq, hldF_re]

private def xiEntire (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma xiEntire_eq_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiEntire s = s * (s - 1) * completedRiemannZeta s := by
  dsimp [xiEntire]
  rw [completedRiemannZeta_eq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

private lemma differentiable_xiEntire : Differentiable ℂ xiEntire :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

private lemma norm_xiEntire_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R →
      ‖xiEntire (1 / 2 + w)‖ ≤ Real.exp (C + 4 * R * Real.log (R + 3)) := by
  have hFeven : ∀ w : ℂ, xiEntire (1 / 2 + (-w)) = xiEntire (1 / 2 + w) := by
    intro w; dsimp [xiEntire]
    have h1 : (1 / 2 : ℂ) + -w = 1 - (1 / 2 + w) := by ring
    rw [h1, completedRiemannZeta₀_one_sub]; ring
  obtain ⟨Cs, hCs⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.GammaRatioAllT.norm_completedLFunction_strip_bounded
    (1 : DirichletCharacter ℂ 1) (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  have hFd : Differentiable ℂ (fun z : ℂ => xiEntire (1 / 2 + z)) :=
    differentiable_xiEntire.comp (differentiable_id.const_add _)
  obtain ⟨Cc, hCc⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hFd.continuous.continuousOn
  let M : ℝ := max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) + 1
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hMpos : 0 < M := by linarith
  refine ⟨Real.log M, Real.log_nonneg hM1, fun R hR w hw => ?_⟩
  have hpoly_le : ∀ v : ℂ, ‖v‖ ≤ R → ‖((1 / 2 : ℂ) + v) * (((1 / 2 : ℂ) + v) - 1)‖ ≤
      Real.exp (2 * R * Real.log (R + 3)) := by
    intro v hv
    have h1 : ‖(1 / 2 : ℂ) + v‖ ≤ R + 3 := by
      calc ‖(1 / 2 : ℂ) + v‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 1 / 2 + R := by norm_num; linarith
        _ ≤ R + 3 := by linarith
    have h2 : ‖((1 / 2 : ℂ) + v) - 1‖ ≤ R + 3 := by
      calc ‖((1 / 2 : ℂ) + v) - 1‖ = ‖v - (1 / 2 : ℂ)‖ := by congr 1; ring
        _ ≤ ‖v‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ R + 1 / 2 := by norm_num; linarith
        _ ≤ R + 3 := by linarith
    rw [norm_mul]
    calc ‖(1 / 2 : ℂ) + v‖ * ‖((1 / 2 : ℂ) + v) - 1‖
        ≤ (R + 3) * (R + 3) := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      _ = Real.exp (2 * Real.log (R + 3)) := by
          rw [show (2 : ℝ) * Real.log (R + 3) = Real.log (R + 3) + Real.log (R + 3) by ring,
            Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp (2 * R * Real.log (R + 3)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ R + 3 by linarith)])
  have hpos_half : ∀ v : ℂ, 0 ≤ v.re → ‖v‖ ≤ R →
      ‖xiEntire (1 / 2 + v)‖ ≤ Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
    intro v hvre hvR
    by_cases hre2 : v.re ≤ 3 / 2
    · by_cases him1 : |v.im| ≤ 1
      · have hball : v ∈ closedBall (0 : ℂ) 3 := by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖v‖ ^ 2 ≤ 3 ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            have h1 : v.re * v.re ≤ (3 / 2) ^ 2 := by nlinarith
            have h2 : v.im * v.im ≤ 1 := by
              have := sq_le_sq.mpr (show |v.im| ≤ |1| by simpa using him1)
              nlinarith
            nlinarith
          nlinarith [norm_nonneg v]
        have hCcM : Cc ≤ M := by
          have : Cc ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
            le_trans (le_max_right _ _) (le_max_left _ _)
          linarith
        have hexp : M ≤ Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
          rw [Real.exp_add, Real.exp_log hMpos]
          exact le_mul_of_one_le_right hMpos.le (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
        exact (hCc v hball).trans (hCcM.trans hexp)
      · have him1' : 1 ≤ |(1 / 2 + v).im| := by simp; linarith
        have hs0 : (1 / 2 : ℂ) + v ≠ 0 := fun h => by rw [h] at him1'; simp at him1'; linarith
        have hs1 : (1 / 2 : ℂ) + v ≠ 1 := fun h => by rw [h] at him1'; simp at him1'; linarith
        rw [xiEntire_eq_mul hs0 hs1, norm_mul]
        have hcomp_eq : completedRiemannZeta (1 / 2 + v) =
            DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 / 2 + v) := by
          have hΓ : Complex.Gammaℝ (1 / 2 + v) ≠ 0 :=
            Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
          have h1 : (1 : DirichletCharacter ℂ 1).LFunction (1 / 2 + v) = riemannZeta (1 / 2 + v) := by
            rw [DirichletCharacter.LFunction_modOne_eq]
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inl hs0),
            riemannZeta_def_of_ne_zero hs0] at h1
          have hγ1 : (1 : DirichletCharacter ℂ 1).gammaFactor (1 / 2 + v) = Complex.Gammaℝ (1 / 2 + v) := by
            rw [DirichletCharacter.gammaFactor, ite_eq_left (by simp [DirichletCharacter.Even])]
          rw [hγ1] at h1
          exact (div_left_inj₀ hΓ).mp h1.symm
        rw [hcomp_eq]
        have hCsb := hCs (1 / 2 + v) (by simp; linarith) (by simp; linarith) him1'
        have hCsM : Cs ≤ M := by
          have : Cs ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          linarith
        have hp := hpoly_le v hvR
        calc ‖((1 / 2 : ℂ) + v) * (((1 / 2 : ℂ) + v) - 1)‖ *
                ‖DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 / 2 + v)‖
            ≤ Real.exp (2 * R * Real.log (R + 3)) * M :=
              mul_le_mul hp (hCsb.trans hCsM) (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (2 * R * Real.log (R + 3)) * (M * Real.exp (2 * R * Real.log (R + 3))) := by
              gcongr; exact le_mul_of_one_le_right hMpos.le
                (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
          _ = Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
              rw [Real.exp_add, Real.exp_log hMpos,
                show 4 * R * Real.log (R + 3) = 2 * R * Real.log (R + 3) + 2 * R * Real.log (R + 3) by ring,
                Real.exp_add]; ring
    · set s : ℂ := 1 / 2 + v
      have hs_re : 2 ≤ s.re := by simp [s]; linarith
      have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
      have hs1 : s ≠ 1 := fun h => by rw [h] at hs_re; norm_num at hs_re
      rw [xiEntire_eq_mul hs0 hs1]
      have hΛeq : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
        have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
        exact ((eq_div_iff hΓ).mp (riemannZeta_def_of_ne_zero hs0)).symm
      rw [hΛeq, norm_mul (s * (s - 1)), norm_mul (riemannZeta s)]
      have hζb : ‖riemannZeta s‖ ≤ M := by
        have h1 : ‖riemannZeta s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
          have := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.norm_LFunction_le_zeta
            (1 : DirichletCharacter ℂ 1) (by linarith : 1 < s.re)
          rwa [DirichletCharacter.LFunction_modOne_eq] at this
        have h2 : ‖riemannZeta (s.re : ℂ)‖ ≤ ‖riemannZeta (2 : ℂ)‖ := norm_zeta_real_le_two hs_re
        have h3 : ‖riemannZeta (2 : ℂ)‖ ≤ M := by
          have : ‖riemannZeta (2 : ℂ)‖ ≤ max (max Cs Cc) (max ‖riemannZeta (2 : ℂ)‖ 1) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        exact h1.trans (h2.trans h3)
      have hΓb : ‖Complex.Gammaℝ s‖ ≤ Real.exp (2 * R * Real.log (R + 3)) := by
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hpi_le : Real.pi ^ ((-s / 2).re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hpi1 (by simp; linarith)
        have hs2_n : ‖s / 2‖ ≤ (R + 2) / 2 := by
          rw [norm_div, Complex.norm_ofNat]
          have : ‖s‖ ≤ R + 2 := by
            calc ‖s‖ = ‖(1 / 2 : ℂ) + v‖ := rfl
              _ ≤ ‖(1 / 2 : ℂ)‖ + ‖v‖ := norm_add_le _ _
              _ ≤ 1 / 2 + R := by norm_num; linarith
              _ ≤ R + 2 := by linarith
          linarith
        have h1 := norm_Gamma_le_exp_RlogR (R := (R + 2) / 2) (by linarith) (by simp; linarith) hs2_n
        have hlog_le : Real.log ((R + 2) / 2 + 1) ≤ Real.log (R + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        have hmul : ((R + 2) / 2) * Real.log ((R + 2) / 2 + 1) ≤ 2 * R * Real.log (R + 3) :=
          mul_le_mul (by linarith) hlog_le (Real.log_nonneg (by linarith)) (by linarith)
        exact (mul_le_of_le_one_left (norm_nonneg _) hpi_le).trans (h1.trans (Real.exp_le_exp.mpr hmul))
      have hp := hpoly_le v hvR
      calc ‖s * (s - 1)‖ * (‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖)
          ≤ Real.exp (2 * R * Real.log (R + 3)) * (M * Real.exp (2 * R * Real.log (R + 3))) :=
            mul_le_mul hp (mul_le_mul hζb hΓb (norm_nonneg _) hMpos.le) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (Real.log M + 4 * R * Real.log (R + 3)) := by
            rw [Real.exp_add, Real.exp_log hMpos,
              show 4 * R * Real.log (R + 3) = 2 * R * Real.log (R + 3) + 2 * R * Real.log (R + 3) by ring,
              Real.exp_add]; ring
  rcases le_total 0 w.re with hge | hle
  · exact hpos_half w hge hw
  · rw [← hFeven w]
    exact hpos_half (-w) (by simp; linarith) (by simpa using hw)

private lemma hadamard_riemannZeta (hGRH : GRHHyp) {a : ℝ} (ha : 1 / 2 < a)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) :
    ∑ s ∈ Z, (analyticOrderNatAt riemannZeta s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) ≤
      1 / (a - 1 / 2) + 1 / (a + 1 / 2) - (1 / 2) * Real.log Real.pi +
      (1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
      (logDeriv riemannZeta ((1 / 2 + a : ℝ) : ℂ)).re := by
  classical
  let F (z : ℂ) : ℂ := xiEntire (1 / 2 + z)
  have hFd : Differentiable ℂ F := differentiable_xiEntire.comp (differentiable_id.const_add _)
  have hFeven : ∀ w : ℂ, F (-w) = F w := by
    intro w; dsimp [F, xiEntire]
    have h1 : (1 / 2 : ℂ) + -w = 1 - (1 / 2 + w) := by ring
    rw [h1, completedRiemannZeta₀_one_sub]; ring
  have hFne : ∃ z₀ : ℂ, F z₀ ≠ 0 := by
    refine ⟨2, ?_⟩
    dsimp [F]
    have hs0 : (1 / 2 : ℂ) + 2 ≠ 0 := by norm_num
    have hs1 : (1 / 2 : ℂ) + 2 ≠ 1 := by norm_num
    rw [xiEntire_eq_mul hs0 hs1]
    have hζ : riemannZeta ((1 / 2 : ℂ) + 2) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    have hΛ : completedRiemannZeta ((1 / 2 : ℂ) + 2) ≠ 0 := by
      intro h0
      rw [riemannZeta_def_of_ne_zero hs0, h0, zero_div] at hζ
      exact hζ rfl
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hΛ
  have hFaxis : ∀ w : ℂ, F w = 0 → w.re = 0 := by
    intro w hw
    have hre_lt : (1 / 2 + w).re < 1 := by
      by_contra h
      have hge1 : 1 ≤ (1 / 2 + w).re := not_lt.mp h
      by_cases hs1 : (1 / 2 : ℂ) + w = 1
      · dsimp [F, xiEntire] at hw; rw [hs1] at hw; norm_num at hw
      · have hs0 : (1 / 2 : ℂ) + w ≠ 0 := fun h0 => by rw [h0] at hge1; norm_num at hge1
        dsimp [F] at hw; rw [xiEntire_eq_mul hs0 hs1] at hw
        have hΛ0 : completedRiemannZeta (1 / 2 + w) = 0 :=
          (mul_eq_zero.mp hw).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
        exact riemannZeta_ne_zero_of_one_le_re hge1 (by rw [riemannZeta_def_of_ne_zero hs0, hΛ0, zero_div])
    have hre_gt : 0 < (1 / 2 + w).re := by
      by_contra h
      have hle0 : (1 / 2 + w).re ≤ 0 := not_lt.mp h
      have hge1 : 1 ≤ (1 / 2 + (-w)).re := by simp at hle0 ⊢; linarith
      have hw' : F (-w) = 0 := by rw [hFeven, hw]
      by_cases hs1 : (1 / 2 : ℂ) + -w = 1
      · dsimp [F, xiEntire] at hw'; rw [hs1] at hw'; norm_num at hw'
      · have hs0 : (1 / 2 : ℂ) + -w ≠ 0 := fun h0 => by rw [h0] at hge1; norm_num at hge1
        dsimp [F] at hw'; rw [xiEntire_eq_mul hs0 hs1] at hw'
        have hΛ0 : completedRiemannZeta (1 / 2 + -w) = 0 :=
          (mul_eq_zero.mp hw').resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
        exact riemannZeta_ne_zero_of_one_le_re hge1 (by rw [riemannZeta_def_of_ne_zero hs0, hΛ0, zero_div])
    have hs0 : (1 / 2 : ℂ) + w ≠ 0 := fun h => by rw [h] at hre_gt; simp at hre_gt
    have hs1 : (1 / 2 : ℂ) + w ≠ 1 := fun h => by rw [h] at hre_lt; simp at hre_lt
    dsimp [F] at hw; rw [xiEntire_eq_mul hs0 hs1] at hw
    have hΛ0 : completedRiemannZeta (1 / 2 + w) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
    have hL0 : (1 : DirichletCharacter ℂ 1).LFunction (1 / 2 + w) = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_def_of_ne_zero hs0, hΛ0, zero_div]
    have hre := zero_re_eq_half hGRH (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one hre_gt hre_lt hL0
    have hre' : (1 / 2 + w).re = 1 / 2 + w.re := by simp
    linarith only [hre, hre']
  obtain ⟨C, _, hC⟩ := norm_xiEntire_bound
  let LF (R : ℝ) : ℝ := C + 4 * R * Real.log (R + 3)
  have hFsmall : Tendsto (fun R : ℝ => LF R / R ^ 2) atTop (𝓝 0) := tendsto_log_div_sq C 4 3
  let S : Finset ℂ := Z.image (fun s => s - 1 / 2)
  have hS : ∀ ρ ∈ S, F ρ = 0 := by
    intro ρ hρ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    have hsZ := hZ s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
    have hs1 : s ≠ 1 := fun h => by rw [h] at hsZ; simp at hsZ
    dsimp [F]
    rw [show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring, xiEntire_eq_mul hs0 hs1]
    have hΛ0 : completedRiemannZeta s = 0 := by
      have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
      have h := riemannZeta_def_of_ne_zero hs0
      rw [hsZ.2.2] at h
      exact (div_eq_zero_iff.mp h.symm).resolve_right hΓ
    rw [hΛ0, mul_zero]
  have hmain := even_entire_zero_sum_le_logDeriv_any hFd hFne hFeven hFaxis LF hC hFsmall S hS
    (z := (a : ℂ)) (by simp; linarith)
  have hord_F : ∀ s ∈ Z, analyticOrderNatAt F (s - 1 / 2) = analyticOrderNatAt riemannZeta s := by
    intro s hs
    have hsZ := hZ s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsZ; simp at hsZ
    have hs1 : s ≠ 1 := fun h => by rw [h] at hsZ; simp at hsZ
    have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsZ.1
    have hΓan : AnalyticAt ℂ Complex.Gammaℝ s := by
      have hd : DifferentiableOn ℂ Complex.Gammaℝ {w : ℂ | 0 < w.re} := fun w hw => by
        have hne := Complex.Gammaℝ_ne_zero_of_re_pos hw
        have h1 := (differentiable_Gammaℝ_inv w).inv (inv_ne_zero hne)
        change DifferentiableAt ℂ (fun u => ((Complex.Gammaℝ u)⁻¹)⁻¹) w at h1
        simpa only [inv_inv] using h1.differentiableWithinAt
      exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsZ.1)
    have hζd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} := fun w hw =>
      (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hζan : AnalyticAt ℂ riemannZeta s := hζd.analyticAt (isOpen_ne.mem_nhds hs1)
    let fac : ℂ → ℂ := fun w => w * (w - 1) * Complex.Gammaℝ w
    have hpoly_an : AnalyticAt ℂ (fun w : ℂ => w * (w - 1)) s :=
      (differentiable_id.mul (differentiable_id.sub (differentiable_const (1 : ℂ)))).analyticAt s
    have hfac_an : AnalyticAt ℂ fac s := hpoly_an.mul hΓan
    have hfac_ne : fac s ≠ 0 := mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hΓne
    have hfac_ord : analyticOrderAt fac s = 0 := hfac_an.analyticOrderAt_eq_zero.mpr hfac_ne
    have hloc : xiEntire =ᶠ[𝓝 s] fun w => fac w * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1,
        hΓan.continuousAt.eventually_ne hΓne] with w hw0 hw1 hwΓ
      rw [xiEntire_eq_mul hw0 hw1]
      have hΛ : completedRiemannZeta w = riemannZeta w * Complex.Gammaℝ w :=
        ((eq_div_iff hwΓ).mp (riemannZeta_def_of_ne_zero hw0)).symm
      rw [hΛ]; dsimp [fac]; ring
    have hxi_ord : analyticOrderAt xiEntire s = analyticOrderAt riemannZeta s := by
      rw [analyticOrderAt_congr hloc, show (fun w => fac w * riemannZeta w) = fac * riemannZeta from rfl,
        analyticOrderAt_mul hfac_an hζan, hfac_ord, zero_add]
    have hshift : analyticOrderAt F (s - 1 / 2) = analyticOrderAt xiEntire s := by
      have h1 := analyticOrderAt_comp_affine (f := xiEntire) (c := 1) (b := 1 / 2) (z := s - 1 / 2)
        one_ne_zero (differentiable_xiEntire.analyticAt _)
      have heq1 : (fun w : ℂ => xiEntire (1 * w + 1 / 2)) = F := by ext w; dsimp [F]; ring_nf
      rw [heq1, show (1 : ℂ) * (s - 1 / 2) + 1 / 2 = s by ring] at h1
      exact h1
    simp only [analyticOrderNatAt, hshift, hxi_ord]
  have hsum_eq : ∑ ρ ∈ S, ((analyticOrderNatAt F ρ : ℂ) / ((a : ℂ) - ρ)).re =
      ∑ s ∈ Z, (analyticOrderNatAt riemannZeta s : ℝ) * (a / (a ^ 2 + s.im ^ 2)) := by
    rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hax : (s - 1 / 2).re = 0 := hFaxis (s - 1 / 2) (hS _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    rw [hord_F s hs]
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hax, sub_zero, zero_sub,
      Complex.normSq_apply]
    have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
    rw [him]
    ring
  set σ : ℝ := 1 / 2 + a
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσc : (1 / 2 : ℂ) + (a : ℂ) = (σ : ℂ) := by dsimp [σ]; push_cast; ring
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hσ1c : (σ : ℂ) ≠ 1 := by
    intro h
    have h1 : σ = 1 := by exact_mod_cast h
    linarith
  have hΓσ : Complex.Gammaℝ (σ : ℂ) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hζσ : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hldF : logDeriv F (a : ℂ) = 1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) +
      logDeriv Complex.Gammaℝ (σ : ℂ) + logDeriv riemannZeta (σ : ℂ) := by
    have hcomp : logDeriv F (a : ℂ) = logDeriv xiEntire (σ : ℂ) := by
      have hc := logDeriv_fun_comp (f := xiEntire) (g := fun w : ℂ => (1 / 2 : ℂ) + w) (x := (a : ℂ))
        (differentiable_xiEntire _) (differentiableAt_id.const_add _)
      have hd1 : deriv (fun w : ℂ => (1 / 2 : ℂ) + w) (a : ℂ) = 1 := ((hasDerivAt_id (a : ℂ)).const_add _).deriv
      change logDeriv (fun x => xiEntire (1 / 2 + x)) (a : ℂ) = _
      rw [hc, hd1, mul_one, hσc]
    have hΓd : DifferentiableAt ℂ Complex.Gammaℝ (σ : ℂ) := by
      have h1 := (differentiable_Gammaℝ_inv (σ : ℂ)).inv (inv_ne_zero hΓσ)
      change DifferentiableAt ℂ (fun u => ((Complex.Gammaℝ u)⁻¹)⁻¹) (σ : ℂ) at h1
      simpa only [inv_inv] using h1
    have hζd : DifferentiableAt ℂ riemannZeta (σ : ℂ) := differentiableAt_riemannZeta hσ1c
    have hloc : xiEntire =ᶠ[𝓝 (σ : ℂ)] fun w => w * (w - 1) * Complex.Gammaℝ w * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hσ0, isOpen_ne.mem_nhds hσ1c,
        hΓd.continuousAt.eventually_ne hΓσ] with w hw0 hw1 hwΓ
      rw [xiEntire_eq_mul hw0 hw1]
      have hΛ : completedRiemannZeta w = riemannZeta w * Complex.Gammaℝ w :=
        ((eq_div_iff hwΓ).mp (riemannZeta_def_of_ne_zero hw0)).symm
      rw [hΛ]; ring
    rw [hcomp, (logDeriv_congr_nhds hloc).eq_of_nhds]
    have h1 := logDeriv_fun_mul (f := fun w => w * (w - 1) * Complex.Gammaℝ w) (g := riemannZeta) (σ : ℂ)
      (mul_ne_zero (mul_ne_zero hσ0 (sub_ne_zero.mpr hσ1c)) hΓσ) hζσ
      (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hΓd)) hζd
    have h2 := logDeriv_fun_mul (f := fun w => w * (w - 1)) (g := Complex.Gammaℝ) (σ : ℂ)
      (mul_ne_zero hσ0 (sub_ne_zero.mpr hσ1c)) hΓσ
      (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) hΓd
    have h3 := logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1) (σ : ℂ)
      hσ0 (sub_ne_zero.mpr hσ1c) differentiableAt_id (differentiableAt_id.sub_const 1)
    rw [h1, h2, h3]
    simp [logDeriv_apply]
  have hldΓ : logDeriv Complex.Gammaℝ (σ : ℂ) = (-Complex.log (Real.pi : ℂ) + Complex.digamma ((σ : ℂ) / 2)) / 2 := by
    have hγ1 : (1 : DirichletCharacter ℂ 1).gammaFactor = Complex.Gammaℝ := by
      ext w; rw [DirichletCharacter.gammaFactor, ite_eq_left (by simp [DirichletCharacter.Even])]
    have h := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := (1 : DirichletCharacter ℂ 1))
      (z := (σ : ℂ)) (by rw [hγ1]; exact hΓσ)
    simpa [hγ1, DirichletCharacter.Even] using h
  have hldF_re : (logDeriv F (a : ℂ)).re =
      1 / (a - 1 / 2) + 1 / (a + 1 / 2) - (1 / 2) * Real.log Real.pi +
      (1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
      (logDeriv riemannZeta (σ : ℂ)).re := by
    rw [hldF, hldΓ]
    have hpi_re : (Complex.log (Real.pi : ℂ)).re = Real.log Real.pi := by
      simpa using Complex.log_ofReal_re Real.pi
    have h1r : (1 / (σ : ℂ)).re = 1 / (a + 1 / 2) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]; dsimp [σ]; ring
    have h2r : (1 / ((σ : ℂ) - 1)).re = 1 / (a - 1 / 2) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      dsimp [σ]; ring_nf
    have h3r : ((-Complex.log (Real.pi : ℂ) + Complex.digamma ((σ : ℂ) / 2)) / 2).re =
        -(1 / 2) * Real.log Real.pi + (1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re := by
      have harg : (σ : ℂ) / 2 = (((1 / 2 + a) / 2 : ℝ) : ℂ) := by dsimp [σ]; push_cast; ring
      rw [harg]
      simp [hpi_re]; ring
    simp only [Complex.add_re, h1r, h2r, h3r]
    ring
  linarith only [hmain, hsum_eq, hldF_re]

/-! ### Part 3: Digamma shift bound and all-character averaging -/

private lemma digamma_re_le_shift {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log (x + (N : ℝ)) - ∑ j ∈ Finset.range N, 1 / (x + (j : ℝ)) := by
  have hshift : ∀ n : ℕ, deriv (fun t => Real.log (Real.Gamma t)) (x + (n : ℝ)) =
      deriv (fun t => Real.log (Real.Gamma t)) x + ∑ j ∈ Finset.range n, 1 / (x + (j : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc,
        Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.deriv_log_Gamma_add_one (by positivity),
        ih, Finset.sum_range_succ]
      ring
  have hle := (Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.deriv_log_Gamma_le_log_le
    (x := x + (N : ℝ)) (by positivity)).1
  have hdig := Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.digamma_ofReal hx
  have hre : (Complex.digamma (x : ℂ)).re = deriv (fun t => Real.log (Real.Gamma t)) x := by
    rw [hdig, Complex.ofReal_re]
  linarith [hshift N]

private lemma card_even_odd_char {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even)).card = d.totient / 2 ∧
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even)).card = d.totient / 2 ∧
    2 * (d.totient / 2) = d.totient := by
  classical
  have hex_odd : ∃ ψ : DirichletCharacter ℂ d, ψ (-1 : ZMod d) = -1 := by
    by_contra hall
    have hall1 : ∀ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) = 1 := by
      intro χ
      rcases χ.even_or_odd with he | ho
      · exact he
      · exact absurd ⟨χ, ho⟩ hall
    have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod d)) (-1 : ZMod d)
    have hne : (1 : ZMod d) ≠ (-1 : ZMod d) := by
      intro h
      have h2 : (2 : ZMod d) = 0 := by linear_combination h
      have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using h2)
      have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    rw [ite_eq_right hne] at hsum
    have hcard : (∑ χ : DirichletCharacter ℂ d, χ (1 : ZMod d)⁻¹ * χ (-1 : ZMod d)) = (d.totient : ℂ) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d, χ (1 : ZMod d)⁻¹ * χ (-1 : ZMod d) = 1 := by
        intro χ; simp [hall1 χ]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul, mul_one]
    rw [hcard] at hsum
    have hφ0 : (d.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
    exact hφ0 hsum
  obtain ⟨ψ, hψ⟩ := hex_odd
  let E := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even)
  let O := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even)
  have hbij : E.card = O.card := by
    refine Finset.card_bij (fun χ _ => ψ * χ) ?_ ?_ ?_
    · intro χ hχ
      have hE : χ (-1 : ZMod d) = 1 := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hev
      have h1 : (ψ * χ) (-1 : ZMod d) = -1 := by simp [hψ, hE]
      have h2 : (ψ * χ) (-1 : ZMod d) = 1 := hev
      norm_num [h1] at h2
    · intro χ₁ _ χ₂ _ h; exact mul_left_cancel h
    · intro χ hχ
      refine ⟨ψ⁻¹ * χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      have hO : ¬ χ.Even := (Finset.mem_filter.mp hχ).2
      have hχneg : χ (-1 : ZMod d) = -1 := (χ.even_or_odd).resolve_left hO
      have hψinv : ψ⁻¹ (-1 : ZMod d) = -1 := by
        have h1 : (ψ⁻¹ * ψ) (-1 : ZMod d) = 1 := by
          rw [inv_mul_cancel]; exact MulChar.one_apply isUnit_one.neg
        rw [MulChar.mul_apply, hψ, mul_neg, mul_one] at h1
        linear_combination -h1
      change (ψ⁻¹ * χ) (-1 : ZMod d) = 1
      simp [hψinv, hχneg]
  have htot : E.card + O.card = d.totient := by
    have h1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ.Even) (s := Finset.univ)
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hE : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even) = E := rfl
    have hO : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even) = O := rfl
    rw [hE, hO, h2] at h1
    exact h1
  dsimp only [E, O] at hbij htot
  exact ⟨by omega, by omega, by omega⟩

private lemma card_conductor_dvd {d m : ℕ} [NeZero d] [NeZero m] (hm : m ∣ d) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m)).card = m.totient := by
  classical
  have hset : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m) =
      Finset.univ.image (DirichletCharacter.changeLevel hm) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hdvd
      have hmem := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hm).mpr hdvd
      obtain ⟨_, ψ, hψ⟩ := hmem
      exact ⟨ψ, hψ.symm⟩
    · rintro ⟨ψ, rfl⟩
      rw [ψ.conductor_changeLevel hm]
      exact DirichletCharacter.conductor_dvd_level ψ
  rw [hset, Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm),
    Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

private def phiPrimInt (f : ℕ) : ℤ :=
  ∑ k ∈ f.divisors, (ArithmeticFunction.moebius (f / k) : ℤ) * (k.totient : ℤ)

private lemma sum_log_conductor_eq {d : ℕ} [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) =
      ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) ∧
    (∑ f ∈ d.divisors, phiPrimInt f = (d.totient : ℤ)) := by
  classical
  let c (f : ℕ) : ℤ := ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card : ℤ)
  have hsum_dvd : ∀ m ∈ d.divisors, ∑ f ∈ m.divisors, c f = (m.totient : ℤ) := by
    intro m hm
    have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm
    have hm_ne : m ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hm)
    have : NeZero m := ⟨hm_ne⟩
    have hfib : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m)).card =
        ∑ f ∈ m.divisors, (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m))
        (t := m.divisors) (f := fun χ : DirichletCharacter ℂ d => χ.conductor)
        (fun χ hχ => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hχ).2, hm_ne⟩)
      rw [h1]
      refine Finset.sum_congr rfl fun f hf => ?_
      congr 1; ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.dvd_of_mem_divisors hf, h⟩⟩
    have htot := card_conductor_dvd hm_dvd
    rw [hfib] at htot
    dsimp [c]
    exact_mod_cast htot
  have hc_eq : ∀ f ∈ d.divisors, c f = phiPrimInt f := by
    intro f hf
    have hf_dvd : f ∣ d := Nat.dvd_of_mem_divisors hf
    have hf_pos : 0 < f := Nat.pos_of_mem_divisors hf
    -- Apply Möbius inversion directly on f.divisors
    have h1 : phiPrimInt f = ∑ k ∈ f.divisors, (ArithmeticFunction.moebius (f / k) : ℤ) * ∑ g ∈ k.divisors, c g := by
      dsimp [phiPrimInt]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ∈ d.divisors := Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hk).trans hf_dvd, NeZero.ne d⟩
      rw [hsum_dvd k hkd]
    rw [h1]
    have hswap : (∑ k ∈ f.divisors, (ArithmeticFunction.moebius (f / k) : ℤ) * ∑ g ∈ k.divisors, c g) =
        ∑ g ∈ f.divisors, c g * ∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, f / p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have h1d : p.1 ∣ f := Nat.dvd_of_mem_divisors h1
        have h2d : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors h2
        have hfg_ne : f / p.2 ≠ 0 := by
          have := Nat.le_of_dvd hf_pos (h2d.trans h1d)
          exact Nat.ne_of_gt (Nat.div_pos this (Nat.pos_of_mem_divisors h2))
        refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨h2d.trans h1d, hf_pos.ne'⟩,
          Nat.mem_divisors.mpr ⟨?_, hfg_ne⟩⟩
        obtain ⟨a, ha⟩ := h1d
        obtain ⟨b, hb⟩ := h2d
        have hp10 : p.1 ≠ 0 := (Nat.pos_of_mem_divisors h1).ne'
        have hp20 : p.2 ≠ 0 := (Nat.pos_of_mem_divisors h2).ne'
        refine ⟨b, ?_⟩
        dsimp only
        have hdiv1 : p.2 * b * a / p.2 = b * a := by
          rw [mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp20)]
        have hdiv2 : p.2 * b * a / (p.2 * b) = a :=
          Nat.mul_div_cancel_left _ (by rw [← hb]; exact Nat.pos_of_ne_zero hp10)
        rw [ha, hb, hdiv1, hdiv2, mul_comm]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
        have hdiv : f / p₁.1 = f / p₂.1 := by simpa [h2] using congrArg Sigma.snd heq
        have hd1 : p₁.1 ∣ f := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₁).1
        have hd2 : p₂.1 ∣ f := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₂).1
        have h1 : p₁.1 = p₂.1 := by
          have he1 := Nat.mul_div_cancel' hd1
          have he2 := Nat.mul_div_cancel' hd2
          rw [hdiv] at he1
          have hq0 : f / p₂.1 ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hf_pos hd2)
            (Nat.pos_of_mem_divisors (Finset.mem_sigma.mp hp₂).1))
          exact mul_right_cancel₀ hq0 (he1.trans he2.symm)
        cases p₁; cases p₂; simp at h1 h2; subst h1; subst h2; rfl
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
        have hgd : q.1 ∣ f := Nat.dvd_of_mem_divisors hq1
        have hjd : q.2 ∣ f / q.1 := Nat.dvd_of_mem_divisors hq2
        have hq1_pos : 0 < q.1 := Nat.pos_of_mem_divisors hq1
        have hq2_pos : 0 < q.2 := Nat.pos_of_mem_divisors hq2
        obtain ⟨a, ha⟩ := hjd
        have hf_eq : f = q.1 * q.2 * a := by
          calc f = q.1 * (f / q.1) := (Nat.mul_div_cancel' hgd).symm
            _ = q.1 * (q.2 * a) := by rw [ha]
            _ = q.1 * q.2 * a := by ring
        have ha_pos : 0 < a := by
          by_contra h; have ha0 : a = 0 := by omega
          rw [ha0, mul_zero] at hf_eq; omega
        refine ⟨⟨q.1 * a, q.1⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q.2, by linarith⟩, hf_pos.ne'⟩,
          Nat.mem_divisors.mpr ⟨⟨a, rfl⟩, (mul_pos hq1_pos ha_pos).ne'⟩⟩, ?_⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        show f / (q.1 * a) = q.2
        rw [show f = (q.1 * a) * q.2 by linarith, Nat.mul_div_cancel_left _ (mul_pos hq1_pos ha_pos)]
      · intro p _; ring
    rw [hswap]
    have hmoeb : ∀ g ∈ f.divisors, (∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ)) =
        if g = f then 1 else 0 := by
      intro g hg
      have hgd : g ∣ f := Nat.dvd_of_mem_divisors hg
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
      have hfg_pos : 0 < f / g := Nat.div_pos (Nat.le_of_dvd hf_pos hgd) hg_pos
      have hsum_m' : (∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ)) =
          if f / g = 1 then 1 else 0 := by
        have h0 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (f / g) =
            (1 : ArithmeticFunction ℤ) (f / g) := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta]
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h0
        have heq_s : ∑ x ∈ Nat.divisorsAntidiagonal (f / g),
            (ArithmeticFunction.moebius x.1 : ℤ) * ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
            ∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ) := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjd : j ∣ f / g := Nat.dvd_of_mem_divisors hj
          have hne : (f / g) / j ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hfg_pos hjd) (Nat.pos_of_mem_divisors hj))
          rw [ite_eq_right hne]
          simp
        rw [heq_s] at h0
        exact h0
      rw [hsum_m']
      have hiff : f / g = 1 ↔ g = f := by
        constructor
        · intro h; have := Nat.mul_div_cancel' hgd; rw [h, mul_one] at this; exact this
        · intro h; subst h; exact Nat.div_self hf_pos
      by_cases hgf : g = f
      · rw [ite_eq_left hgf, ite_eq_left (hiff.mpr hgf)]
      · rw [ite_eq_right hgf, ite_eq_right (fun h => hgf (hiff.mp h))]
    have hff : f ∈ f.divisors := Nat.mem_divisors.mpr ⟨dvd_refl f, hf_pos.ne'⟩
    calc c f = ∑ g ∈ f.divisors, c g * (if g = f then 1 else 0) := by
            simp [Finset.sum_ite_eq', hff]
      _ = ∑ g ∈ f.divisors, c g * ∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ) :=
            Finset.sum_congr rfl fun g hg => by rw [hmoeb g hg]
  have hsum_phi : ∑ f ∈ d.divisors, phiPrimInt f = (d.totient : ℤ) := by
    rw [← hsum_dvd d (Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne d⟩)]
    exact Finset.sum_congr rfl fun f hf => (hc_eq f hf).symm
  refine ⟨?_, hsum_phi⟩
  have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (DirichletCharacter ℂ d)))
    (t := d.divisors) (g := fun χ : DirichletCharacter ℂ d => χ.conductor)
    (fun χ _ => Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, NeZero.ne d⟩)
    (f := fun χ : DirichletCharacter ℂ d => Real.log (χ.conductor : ℝ))
  rw [← hfib_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hconst : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f),
      Real.log (χ.conductor : ℝ) =
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card : ℝ) * Real.log (f : ℝ) := by
    calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f),
            Real.log (χ.conductor : ℝ)
        = ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f), Real.log (f : ℝ) :=
            Finset.sum_congr rfl fun χ hχ => by rw [(Finset.mem_filter.mp hχ).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcast : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card : ℝ) =
      (phiPrimInt f : ℝ) := by
    have h := hc_eq f hf
    dsimp [c] at h
    exact_mod_cast h
  rw [hcast]

private lemma sum_logDeriv_prim_le {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (logDeriv χ.primitiveCharacter.LFunction (σ : ℂ)).re) ≤
      ∑ p ∈ d.primeFactors,
        (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
  classical
  have hσc : 1 < ((σ : ℂ)).re := by simpa using hσ
  -- Step 1: sum over all χ of (logDeriv χ.LFunction σ).re ≤ 0
  have hneg_eq : ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q),
      logDeriv ψ.LFunction (σ : ℂ) =
        -LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod q)) (σ : ℂ) := by
    intro q _ ψ
    have h1 := ψ.LSeries_twist_vonMangoldt_eq hσc
    have h2 : logDeriv ψ.LFunction (σ : ℂ) = deriv ψ.LFunction (σ : ℂ) / ψ.LFunction (σ : ℂ) :=
      logDeriv_apply _ _
    rw [h2, ψ.deriv_LFunction_eq_deriv_LSeries hσc, ψ.LFunction_eq_LSeries hσc]
    have h3 : -LSeries (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
        deriv (LSeries (fun n => ψ n)) (σ : ℂ) / LSeries (fun n => ψ n) (σ : ℂ) := by
      change LSeries (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
          -deriv (LSeries (fun n => ψ n)) (σ : ℂ) / LSeries (fun n => ψ n) (σ : ℂ) at h1
      rw [h1, neg_div, neg_neg]
    rw [← h3]
    congr 1
    exact LSeries_congr (fun {n} _ => by ring) (σ : ℂ)
  have hsum_nonpos : ∑ χ : DirichletCharacter ℂ d, (logDeriv χ.LFunction (σ : ℂ)).re ≤ 0 := by
    have hterm_sum : ∀ χ : DirichletCharacter ℂ d,
        Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d)) (σ : ℂ)) := by
      intro χ
      have hs := χ.LSeriesSummable_twist_vonMangoldt hσc
      refine hs.congr fun n => ?_
      simp [LSeries.term]; split_ifs <;> ring
    have heq : ∑ χ : DirichletCharacter ℂ d, (logDeriv χ.LFunction (σ : ℂ)).re =
        -(∑' n : ℕ, ∑ χ : DirichletCharacter ℂ d,
          (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d,
          (logDeriv χ.LFunction (σ : ℂ)).re =
          -(∑' n : ℕ, (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) := by
        intro χ
        rw [hneg_eq χ, Complex.neg_re]
        congr 1
        unfold LSeries
        exact Complex.re_tsum (hterm_sum χ)
      have hre_sum : ∀ χ : DirichletCharacter ℂ d,
          Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) :=
        fun χ => (hterm_sum χ).map Complex.reCLM Complex.reCLM.continuous
      simp_rw [h1, Finset.sum_neg_distrib]
      congr 1
      exact (Summable.tsum_finsetSum (fun χ _ => hre_sum χ)).symm
    rw [heq]
    refine neg_nonpos.mpr (tsum_nonneg fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod d)) (n : ZMod d)
      have hchar_sum : (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)) =
          if (1 : ZMod d) = (n : ZMod d) then (d.totient : ℂ) else 0 := by
        simpa [inv_one, map_one] using horth
      have hfactor : (∑ χ : DirichletCharacter ℂ d,
          (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) =
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
            (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)).re := by
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp only [LSeries.term, ite_eq_right hn]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
          show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
            (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * χ (n : ZMod d) by
              push_cast; ring]
        simp [Complex.mul_re]
      rw [hfactor, hchar_sum]
      refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_pos_of_pos hn0 σ).le) ?_
      split_ifs <;> simp
  -- Step 2: bound (logDeriv χ*.LFunction σ - logDeriv χ.LFunction σ).re per character χ
  have hgeom : ∀ p : ℕ, p.Prime →
      ∑' k : ℕ, (Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) = Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hr_gt1 : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 (by linarith)
    have hr_pos : 0 < (p : ℝ) ^ σ := by linarith
    let r : ℝ := ((p : ℝ) ^ σ)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr hr_pos.le
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hts : (∑' k : ℕ, (Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1))) =
        (Real.log (p : ℝ) * r) * ∑' k : ℕ, r ^ k := by
      rw [← tsum_mul_left]
      congr 1; ext k
      dsimp [r]; rw [pow_succ, inv_pow]; ring
    rw [hts, tsum_geometric_of_lt_one hr0 hr1]
    dsimp [r]
    field_simp [hr_pos.ne', (show (p : ℝ) ^ σ - 1 ≠ 0 by linarith)]
  have hdiff_char : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (logDeriv χ.primitiveCharacter.LFunction (σ : ℂ)).re) - (logDeriv χ.LFunction (σ : ℂ)).re ≤
        ∑ p ∈ d.primeFactors,
          (if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
           else if p ∣ χ.conductor then 0
           else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
    intro χ
    set q := χ.conductor
    have : NeZero q := ⟨χ.conductor_ne_zero⟩
    let χq := χ.primitiveCharacter
    have hs1 : Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χq (n : ZMod q)) (σ : ℂ)) :=
      (χq.LSeriesSummable_twist_vonMangoldt hσc).congr fun n => by simp [LSeries.term]; split_ifs <;> ring
    have hs2 : Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d)) (σ : ℂ)) :=
      (χ.LSeriesSummable_twist_vonMangoldt hσc).congr fun n => by simp [LSeries.term]; split_ifs <;> ring
    have hs1r : Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χq (k : ZMod q)) (σ : ℂ) n).re) :=
      hs1.map Complex.reCLM Complex.reCLM.continuous
    have hs2r : Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) :=
      hs2.map Complex.reCLM Complex.reCLM.continuous
    have hdiff_eq : (logDeriv χq.LFunction (σ : ℂ)).re - (logDeriv χ.LFunction (σ : ℂ)).re =
        ∑' n : ℕ, (-(ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
          (χq (n : ZMod q) - χ (n : ZMod d)).re) := by
      rw [hneg_eq χq, hneg_eq χ, Complex.neg_re, Complex.neg_re]
      unfold LSeries
      rw [Complex.re_tsum hs1, Complex.re_tsum hs2, neg_sub_neg, ← Summable.tsum_sub hs2r hs1r]
      congr 1; ext n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        simp only [LSeries.term, ite_eq_right hn]
        have hre_f : ∀ z : ℂ, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (n : ℂ) ^ (σ : ℂ)).re =
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re := by
          intro z
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
            show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (((n : ℝ) ^ σ : ℝ) : ℂ) =
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z by push_cast; ring]
          simp [Complex.mul_re]
        rw [hre_f, hre_f, Complex.sub_re]
        ring
    let F (n : ℕ) : ℝ := -(ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (χq (n : ZMod q) - χ (n : ZMod d)).re
    have hFsum : Summable F := by
      have := hs2r.sub hs1r
      refine this.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [F, LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        dsimp only [F]
        simp only [LSeries.term, ite_eq_right hn]
        have hre_f : ∀ z : ℂ, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (n : ℂ) ^ (σ : ℂ)).re =
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re := by
          intro z
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
            show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (((n : ℝ) ^ σ : ℝ) : ℂ) =
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z by push_cast; ring]
          simp [Complex.mul_re]
        rw [hre_f, hre_f, Complex.sub_re]; ring
    -- Split F into disjoint prime-power families for p ∈ d.primeFactors!
    let G (p : ℕ) (n : ℕ) : ℝ := if ∃ k : ℕ, n = p ^ (k + 1) then F n else 0
    have hF_eq : ∀ n : ℕ, F n = ∑ p ∈ d.primeFactors, G p n := by
      intro n
      by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · have hFn0 : F n = 0 := by simp [F, hΛ]
        rw [hFn0]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        dsimp [G]; split_ifs
        · exact hFn0
        · rfl
      · have hpp : IsPrimePow n := by
          by_contra h; exact hΛ (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
        obtain ⟨p, k, hp, hk, rfl⟩ := hpp
        have hp' : p.Prime := hp.nat_prime
        by_cases hpd : p ∣ d
        · have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hpd, NeZero.ne d⟩
          rw [Finset.sum_eq_single p]
          · dsimp [G]
            have hex : ∃ m : ℕ, p ^ k = p ^ (m + 1) := ⟨k - 1, by congr 1; omega⟩
            rw [ite_eq_left hex]
          · intro r hr hne
            dsimp [G]
            rw [ite_eq_right]
            rintro ⟨m, hm⟩
            have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
            have hdvd : r ∣ p ^ k := hm ▸ dvd_pow_self r (Nat.succ_ne_zero m)
            have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp').mp (hrp.dvd_of_dvd_pow hdvd)
            exact hne hreq
          · intro hnot; exact absurd hp_mem hnot
        · have hcop : Nat.Coprime (p ^ k) d := (hp'.coprime_iff_not_dvd.mpr hpd).pow_left k
          have hagree : χq ((p ^ k : ℕ) : ZMod q) = χ ((p ^ k : ℕ) : ZMod d) := by
            simpa [χq, q] using χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
          have hFn0 : F (p ^ k) = 0 := by dsimp [F]; rw [hagree, sub_self]; simp
          rw [hFn0]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          dsimp [G]; split_ifs
          · exact hFn0
          · rfl
    have hGsum : ∀ p ∈ d.primeFactors, Summable (G p) := by
      intro p _
      have hFn : Summable (fun n => ‖F n‖) := hFsum.norm
      exact Summable.of_norm_bounded hFn fun n => by
        dsimp [G]; split_ifs
        · exact le_rfl
        · simp
    rw [hdiff_eq, show (∑' n, F n) = ∑' n, ∑ p ∈ d.primeFactors, G p n from tsum_congr hF_eq,
      Summable.tsum_finsetSum hGsum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hp_inj : Function.Injective (fun k : ℕ => p ^ (k + 1)) := fun k₁ k₂ h => by
      have := Nat.pow_right_injective hp_prime.two_le h; omega
    have hGp_eq : ∑' n : ℕ, G p n = ∑' k : ℕ, F (p ^ (k + 1)) := by
      have hsupp : Function.support (G p) ⊆ Set.range (fun k : ℕ => p ^ (k + 1)) := by
        intro n hn
        by_contra hnot
        have hnex : ¬ ∃ k : ℕ, n = p ^ (k + 1) := fun ⟨k, hk⟩ => hnot ⟨k, hk.symm⟩
        have hzero : G p n = 0 := by dsimp [G]; rw [ite_eq_right hnex]
        exact hn hzero
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let e : ℕ ≃ Set.range (fun k : ℕ => p ^ (k + 1)) := Equiv.ofInjective _ hp_inj
      rw [← e.tsum_eq]
      congr 1; ext k
      simp only [e, G, Equiv.ofInjective_apply]
      exact ite_eq_left (show ∃ k_1 : ℕ, p ^ (k + 1) = p ^ (k_1 + 1) from ⟨k, rfl⟩)
    rw [hGp_eq]
    have hFk_simp : ∀ k : ℕ, F (p ^ (k + 1)) =
        -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) * (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re := by
      intro k
      have hχ0 : χ ((p ^ (k + 1) : ℕ) : ZMod d) = 0 := by
        have hcast : ((p ^ (k + 1) : ℕ) : ZMod d) = (((p ^ (k + 1) : ℕ) : ℤ) : ZMod d) := by push_cast; rfl
        rw [hcast, DirichletCharacter.apply_eq_zero_iff]
        intro hcop
        have hdvd1 : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
        have h1 : p ∣ Nat.gcd (p ^ (k + 1)) d := Nat.dvd_gcd hdvd1 hp_dvd
        have hcopN : Nat.Coprime (p ^ (k + 1)) d := by
          have h1' : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (d : ℤ) := by simpa using hcop
          exact Nat.isCoprime_iff_coprime.mp h1'
        rw [hcopN.gcd_eq_one] at h1
        exact hp_prime.not_dvd_one h1
      have hΛ : ArithmeticFunction.vonMangoldt (p ^ (k + 1)) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      have hpow : ((p ^ (k + 1) : ℕ) : ℝ) ^ σ = ((p : ℝ) ^ σ) ^ (k + 1) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((p : ℝ) ^ σ),
          ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      dsimp [F]
      rw [hχ0, Complex.zero_re, sub_zero, hΛ, hpow]
    simp_rw [hFk_simp]
    have hterm_summ : Summable (fun k : ℕ => Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
      have hr1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 (by linarith))
      have hr0 : 0 ≤ ((p : ℝ) ^ σ)⁻¹ := by positivity
      have h := (summable_geometric_of_lt_one hr0 hr1).mul_left (Real.log (p : ℝ) * ((p : ℝ) ^ σ)⁻¹)
      refine h.congr fun k => ?_; rw [pow_succ, inv_pow]; ring
    by_cases hχ1 : χ = 1
    · rw [ite_eq_left hχ1]
      have hq1 : q = 1 := by simp [q, hχ1, DirichletCharacter.conductor_one]
      have hχq1 : ∀ k : ℕ, χq ((p ^ (k + 1) : ℕ) : ZMod q) = 1 := by
        intro k
        have heq1 : ((p ^ (k + 1) : ℕ) : ZMod q) = (1 : ZMod q) := by
          apply ZMod.val_injective
          have hlt1 := ZMod.val_lt ((p ^ (k + 1) : ℕ) : ZMod q)
          have hlt2 := ZMod.val_lt (1 : ZMod q)
          omega
        rw [heq1, map_one]
      simp_rw [hχq1, Complex.one_re, mul_one, tsum_neg, hgeom p hp_prime]
      exact le_rfl
    · rw [ite_eq_right hχ1]
      by_cases hpq : p ∣ q
      · rw [ite_eq_left hpq]
        have hχq0 : ∀ k : ℕ, χq ((p ^ (k + 1) : ℕ) : ZMod q) = 0 := by
          intro k
          have hcast : ((p ^ (k + 1) : ℕ) : ZMod q) = (((p ^ (k + 1) : ℕ) : ℤ) : ZMod q) := by push_cast; rfl
          rw [hcast, DirichletCharacter.apply_eq_zero_iff]
          intro hcop
          have h1 : p ∣ Nat.gcd (p ^ (k + 1)) q := Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero k)) hpq
          have hcopN : Nat.Coprime (p ^ (k + 1)) q := by
            have h1' : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (q : ℤ) := by simpa using hcop
            exact Nat.isCoprime_iff_coprime.mp h1'
          rw [hcopN.gcd_eq_one] at h1
          exact hp_prime.not_dvd_one h1
        have hzero_term : ∀ k : ℕ, -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) * (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re = 0 := by
          intro k; rw [hχq0 k, Complex.zero_re, mul_zero]
        simp_rw [hzero_term, tsum_zero]
        exact le_rfl
      · rw [ite_eq_right hpq, ← hgeom p hp_prime]
        have hs_lhs : Summable (fun k : ℕ => -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) *
            (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re) := by
          refine Summable.of_norm_bounded hterm_summ fun k => ?_
          rw [norm_mul, norm_neg, Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity))]
          have hre1 : |(χq ((p ^ (k + 1) : ℕ) : ZMod q)).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans (χq.norm_le_one _)
          exact mul_le_of_le_one_right (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)) hre1
        refine Summable.tsum_le_tsum (fun k => ?_) hs_lhs hterm_summ
        have hre_ge : -1 ≤ (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re :=
          (abs_le.mp ((Complex.abs_re_le_norm _).trans (χq.norm_le_one _))).1
        have hnn : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)
        nlinarith only [hre_ge, hnn]
  -- Step 3: sum hdiff_char over all χ and combine with hsum_nonpos!
  have hsum_diff := Finset.sum_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ d)))
    (fun χ _ => hdiff_char χ)
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hsum_diff
  have hinner_eq : ∀ p ∈ d.primeFactors,
      (∑ χ : DirichletCharacter ℂ d,
        if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
        else if p ∣ χ.conductor then 0
        else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) =
      (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    set m := d / p ^ d.factorization p
    have hpow_dvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
    have hm_dvd : m ∣ d := Nat.div_dvd_of_dvd hpow_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hpow_dvd)
      (pow_pos hp_prime.pos _)
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_cop : Nat.Coprime p m :=
      hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_prime (NeZero.ne d))
    have hiff_dvd : ∀ χ : DirichletCharacter ℂ d, ¬ (p ∣ χ.conductor) ↔ χ.conductor ∣ m := by
      intro χ
      constructor
      · intro hnd
        have hcop_pow : Nat.Coprime χ.conductor (p ^ d.factorization p) :=
          ((hp_prime.coprime_iff_not_dvd.mpr hnd).symm).pow_right _
        have hmul : d = p ^ d.factorization p * m := (Nat.mul_div_cancel' hpow_dvd).symm
        have hdvd_mul : χ.conductor ∣ p ^ d.factorization p * m := hmul ▸ DirichletCharacter.conductor_dvd_level χ
        exact hcop_pow.dvd_of_dvd_mul_left hdvd_mul
      · intro hdm hpd
        exact (Nat.not_dvd_ordCompl hp_prime (NeZero.ne d)) (hpd.trans hdm)
    have h1_mem : (1 : DirichletCharacter ℂ d) ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m) := by
      simp [DirichletCharacter.conductor_one]
    have hcard_ne1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card + 1 = m.totient := by
      have hfilt : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor) =
          (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m)).erase 1 := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hiff_dvd]
      rw [hfilt, Finset.card_erase_add_one h1_mem, card_conductor_dvd hm_dvd]
    set val : ℝ := Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ d))
      (fun χ => if χ = 1 then -val else if p ∣ χ.conductor then 0 else val) (Finset.mem_univ 1)
    rw [← hsplit, ite_eq_left rfl]
    have hrest : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
        if χ = 1 then -val else if p ∣ χ.conductor then 0 else val) =
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) * val := by
      calc ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              (if χ = 1 then -val else if p ∣ χ.conductor then 0 else val)
          = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              (if ¬ p ∣ χ.conductor then val else 0) := by
            refine Finset.sum_congr rfl fun χ hχ => ?_
            have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            rw [ite_eq_right hne]
            by_cases h : p ∣ χ.conductor <;> simp [h]
        _ = ∑ _χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => ¬ p ∣ χ.conductor), val := by
            rw [Finset.sum_filter]
        _ = (((Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => ¬ p ∣ χ.conductor)).card : ℝ) * val := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) * val := by
            congr 1; congr 1; congr 1; ext χ; simp [and_comm]
    rw [hrest]
    have hcardR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) =
        (m.totient : ℝ) - 1 := by
      have h : (((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card + 1 : ℕ) : ℝ) =
          (m.totient : ℝ) := by exact_mod_cast hcard_ne1
      push_cast at h; linarith
    rw [hcardR]; ring
  have hrhs_eq : (∑ p ∈ d.primeFactors, ∑ χ : DirichletCharacter ℂ d,
      if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
      else if p ∣ χ.conductor then 0
      else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) =
      ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) :=
    Finset.sum_congr rfl hinner_eq
  linarith only [hsum_nonpos, hsum_diff, hrhs_eq]

/-! ### Part 4: Stieltjes IBP, optionD Mellin kernel, and q=1 smoothed explicit formula -/

private lemma stieltjes_ibp_sum (Z : Finset ℂ) (m : ℂ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hZb : ∀ ρ ∈ Z, |ρ.im| ≤ b) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Set.Icc a b)) :
    let S : ℝ → ℝ := fun t => ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ t), m ρ
    ∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im|), m ρ * g |ρ.im| =
      g b * S b - g a * S a + ∫ t in a..b, (-g' t) * S t := by
  classical
  intro S
  have hS_eq : ∀ t : ℝ, S t = ∑ ρ ∈ Z, if |ρ.im| ≤ t then m ρ else 0 := fun t => by
    dsimp [S]; rw [Finset.sum_filter]
  have hint_single : ∀ ρ ∈ Z,
      IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a b := by
    intro ρ hρ
    have hγb : |ρ.im| ≤ b := hZb ρ hρ
    let c : ℝ := max a |ρ.im|
    have hac : a ≤ c := le_max_left _ _
    have hcb : c ≤ b := max_le hab hγb
    have h1 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a c := by
      rcases le_or_gt |ρ.im| a with hle | hlt
      · have hca : c = a := max_eq_left hle
        rw [hca]
      · have hca : c = |ρ.im| := max_eq_right hlt.le
        rw [hca]
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a |ρ.im| →
            (0 : ℝ) = (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
          have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by
            rw [ae_iff]; simp
          filter_upwards [hne] with t ht hmem
          rw [Set.uIoc_of_le hlt.le] at hmem
          have hlt' : ¬ |ρ.im| ≤ t := not_le.mpr (lt_of_le_of_ne hmem.2 ht)
          simp [hlt']
        exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
    have h2 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume c b := by
      have hcont : ContinuousOn (fun t : ℝ => (-g' t) * m ρ) (Set.Icc c b) :=
        (hg'.mono (Set.Icc_subset_Icc_left hac)).neg.mul continuousOn_const
      have hEq : Set.EqOn (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0))
          (fun t : ℝ => (-g' t) * m ρ) (Set.Icc c b) := by
        intro t ht
        dsimp only
        have hγt : |ρ.im| ≤ t := (le_max_right a |ρ.im|).trans ht.1
        rw [ite_eq_left hγt]
      exact (hcont.intervalIntegrable_of_Icc hcb).congr (by
        intro t ht; rw [Set.uIoc_of_le hcb] at ht
        exact (hEq ⟨ht.1.le, ht.2⟩).symm)
    exact h1.trans h2
  have hint_eq : (∫ t in a..b, (-g' t) * S t) =
      ∑ ρ ∈ Z, ∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
    have hfn : (fun t : ℝ => (-g' t) * S t) =
        fun t : ℝ => ∑ ρ ∈ Z, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
      ext t; rw [hS_eq t, Finset.mul_sum]
    rw [hfn]
    have hsum_int : ∀ (U : Finset ℂ), (∀ ρ ∈ U, IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a b) →
        (∫ t in a..b, ∑ ρ ∈ U, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        ∑ ρ ∈ U, ∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
      intro U
      refine Finset.induction_on U ?_ ?_
      · intro _; simp
      · intro ρ₀ U₀ hnot ih hU
        simp_rw [Finset.sum_insert hnot]
        have h1 := hU ρ₀ (Finset.mem_insert_self _ _)
        have h2 : IntervalIntegrable (fun t => ∑ ρ ∈ U₀, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a b := by
          have h2' := IntervalIntegrable.sum U₀ fun ρ hρ => hU ρ (Finset.mem_insert_of_mem hρ)
          refine h2'.congr fun t _ => by simp [Finset.sum_apply]
        rw [intervalIntegral.integral_add h1 h2, ih (fun ρ hρ => hU ρ (Finset.mem_insert_of_mem hρ))]
    exact hsum_int Z hint_single
  rw [hint_eq, hS_eq b, hS_eq a, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hγb : |ρ.im| ≤ b := hZb ρ hρ
  rcases le_or_gt |ρ.im| a with hle | hlt
  · rw [ite_eq_right (not_lt.mpr hle), ite_eq_left hγb, ite_eq_left hle]
    have hI : (∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        m ρ * ∫ t in a..b, (-g' t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      rw [ite_eq_left (hle.trans ht.1)]; ring
    have hftc : (∫ t in a..b, (-g' t)) = -(g b - g a) := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hg t (by rwa [Set.uIcc_of_le hab] at ht))
          (hg'.intervalIntegrable_of_Icc hab)]
    rw [hI, hftc]; ring
  · rw [ite_eq_left hlt, ite_eq_left hγb, ite_eq_right (not_le.mpr hlt), mul_zero, sub_zero]
    have hsplit_int : (∫ t in a..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        (∫ t in a..|ρ.im|, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) +
        (∫ t in |ρ.im|..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) := by
      have h1 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a |ρ.im| := by
        have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a |ρ.im| →
            (0 : ℝ) = (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
          filter_upwards [hne] with t ht hmem
          rw [Set.uIoc_of_le hlt.le] at hmem
          simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
        exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
      have h2 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume |ρ.im| b := by
        have hcont : ContinuousOn (fun t : ℝ => (-g' t) * m ρ) (Set.Icc |ρ.im| b) :=
          (hg'.mono (Set.Icc_subset_Icc_left hlt.le)).neg.mul continuousOn_const
        exact (hcont.intervalIntegrable_of_Icc hγb).congr fun t ht => by
          rw [Set.uIoc_of_le hγb] at ht; rw [ite_eq_left ht.1.le]
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hI1 : (∫ t in a..|ρ.im|, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) = 0 := by
      have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
      have hzero : (∫ t in a..|ρ.im|, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) = ∫ _ in a..|ρ.im|, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with t ht hmem
        rw [Set.uIoc_of_le hlt.le] at hmem
        simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
      rw [hzero, intervalIntegral.integral_zero]
    have hI2 : (∫ t in |ρ.im|..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
        m ρ * (-(g b - g |ρ.im|)) := by
      have heq : (∫ t in |ρ.im|..b, (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) =
          m ρ * ∫ t in |ρ.im|..b, (-g' t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hγb] at ht
        rw [ite_eq_left ht.1]; ring
      rw [heq, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hg t (Set.Icc_subset_Icc_left hlt.le (by rwa [Set.uIcc_of_le hγb] at ht)))
          ((hg'.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hγb)]
    rw [hsplit_int, hI1, zero_add, hI2]; ring

private lemma sin_sq_le_poly6 {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ^ 2 ≤ u ^ 2 - u ^ 4 / 3 + (2 / 45 : ℝ) * u ^ 6 := by
  have hchain : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 := by
    intro t ht
    have h1 : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s := fun s hs => Real.sin_le hs
    have h2 : ∀ s : ℝ, 0 ≤ s → 1 - Real.cos s ≤ s ^ 2 / 2 := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => r ^ 2 / 2 - (1 - Real.cos r)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)) (r - Real.sin r) r := by
            have := ((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_const r (1 : ℝ)).sub (Real.hasDerivAt_cos r))
            convert this using 1; ring
          rw [hd.deriv]; linarith [h1 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have h3 : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ Real.sin s := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => Real.sin r - (r - r ^ 3 / 6)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6)) (Real.cos r - (1 - r ^ 2 / 2)) r := by
            have := (Real.hasDerivAt_sin r).sub ((hasDerivAt_id' r).sub ((hasDerivAt_pow 3 r).div_const 6))
            convert this using 1; norm_num; ring
          rw [hd.deriv]; linarith [h2 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have h4 : ∀ s : ℝ, 0 ≤ s → s ^ 2 / 2 - s ^ 4 / 24 ≤ 1 - Real.cos s := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => (1 - Real.cos r) - (r ^ 2 / 2 - r ^ 4 / 24)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24))
              (Real.sin r - (r - r ^ 3 / 6)) r := by
            have := ((hasDerivAt_const r (1 : ℝ)).sub (Real.hasDerivAt_cos r)).sub
              (((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 4 r).div_const 24))
            convert this using 1; ring
          rw [hd.deriv]; linarith [h3 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have h5 : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s - s ^ 3 / 6 + s ^ 5 / 120 := by
      intro s hs
      have hm : MonotoneOn (fun r : ℝ => (r - r ^ 3 / 6 + r ^ 5 / 120) - Real.sin r) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
          rw [interior_Ici, Set.mem_Ioi] at hr
          have hd : HasDerivAt (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
              ((1 - Real.cos r) - (r ^ 2 / 2 - r ^ 4 / 24)) r := by
            have := (((hasDerivAt_id' r).sub ((hasDerivAt_pow 3 r).div_const 6)).add
              ((hasDerivAt_pow 5 r).div_const 120)).sub (Real.hasDerivAt_sin r)
            convert this using 1; norm_num; ring
          rw [hd.deriv]; linarith [h4 r hr.le]
      have h0 := hm Set.self_mem_Ici hs hs
      simp at h0; linarith
    have hm : MonotoneOn (fun r : ℝ => (r ^ 2 / 2 - r ^ 4 / 24 + r ^ 6 / 720) - (1 - Real.cos r)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r hr => by
        rw [interior_Ici, Set.mem_Ioi] at hr
        have hd : HasDerivAt (fun x : ℝ => (x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720) - (1 - Real.cos x))
            ((r - r ^ 3 / 6 + r ^ 5 / 120) - Real.sin r) r := by
          have := ((((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 4 r).div_const 24)).add
            ((hasDerivAt_pow 6 r).div_const 720)).sub ((hasDerivAt_const r (1 : ℝ)).sub (Real.hasDerivAt_cos r))
          convert this using 1; ring
        rw [hd.deriv]; linarith [h5 r hr.le]
    have h0 := hm Set.self_mem_Ici ht ht
    simp at h0; linarith
  have hcos : Real.sin u ^ 2 = (1 - Real.cos (2 * u)) / 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq u]
  rw [hcos]
  have h2u := hchain (2 * u) (by linarith)
  linarith

private lemma mellinKernel_bound_optionD {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) (ht60 : 60 ≤ |ρ.im|) (htu : |ρ.im| ≤ (7 / 5 : ℝ) * (2 / δ)) :
    ‖mellinKernel δ ρ‖ ≤
      (1 + δ ^ 2 / 32) * (1 - 0.332 * (|ρ.im| / (2 / δ)) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / (2 / δ)) ^ 4) := by
  set s : ℝ := δ / 4
  set v : ℝ := δ * ρ.im / 2
  set u : ℝ := |ρ.im| / (2 / δ)
  have hu_eq : u = |v| := by
    dsimp [u, v]
    rw [abs_div, abs_mul, abs_of_pos hδ0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [hδ0.ne']
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs18 : s ≤ 1 / 8 := by dsimp [s]; linarith
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu14 : u ≤ 7 / 5 := by
    dsimp [u]; exact (div_le_iff₀ (by positivity)).mpr htu
  have hsu : 120 * s ≤ u := by
    dsimp [s, u]
    have : |ρ.im| / (2 / δ) = δ * |ρ.im| / 2 := by field_simp [hδ0.ne']
    rw [this]; nlinarith
  have hnorm_eq : ‖mellinKernel δ ρ‖ = (Real.sinh s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) := by
    unfold mellinKernel
    rw [norm_pow, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have ha1 : (((δ / 2 : ℝ) : ℂ) * ρ) = ⟨s, v⟩ := by
      apply Complex.ext <;> simp [s, v, hre] <;> ring
    have ha2 : (((-(δ / 2) : ℝ) : ℂ) * ρ) = ⟨-s, -v⟩ := by
      apply Complex.ext <;> simp [s, v, hre] <;> ring
    rw [ha1, ha2]
    have hnum : Complex.normSq (Complex.exp ⟨s, v⟩ - Complex.exp ⟨-s, -v⟩) =
        4 * (Real.sinh s ^ 2 + Real.sin v ^ 2) := by
      rw [Complex.normSq_apply]
      have hre_sub : (Complex.exp ⟨s, v⟩ - Complex.exp ⟨-s, -v⟩).re = 2 * Real.sinh s * Real.cos v := by
        simp [Complex.exp_re, Real.sinh_eq, Real.cos_neg]; ring
      have him_sub : (Complex.exp ⟨s, v⟩ - Complex.exp ⟨-s, -v⟩).im = 2 * Real.cosh s * Real.sin v := by
        simp [Complex.exp_im, Real.cosh_eq, Real.sin_neg]; ring
      rw [hre_sub, him_sub]
      have hc2 : Real.cosh s ^ 2 = 1 + Real.sinh s ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq s]
      have hsc : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
      nlinarith
    have hden : Complex.normSq ((δ : ℂ) * ρ) = 4 * (s ^ 2 + v ^ 2) := by
      rw [Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, hre, s, v]; ring
    have hsin_uv : Real.sin u ^ 2 = Real.sin v ^ 2 := by
      rw [hu_eq]
      rcases le_or_gt 0 v with hv | hv
      · rw [abs_of_nonneg hv]
      · rw [abs_of_neg hv, Real.sin_neg, neg_sq]
    have hv_sq : v ^ 2 = u ^ 2 := by rw [hu_eq, sq_abs]
    rw [hnum, hden, hsin_uv, hv_sq]
    have hpos : s ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
  have hsinh_le : Real.sinh s ^ 2 ≤ (1 + δ ^ 2 / 32) * s ^ 2 := by
    have h1 : Real.sinh s ≤ s * (1 + s ^ 2 / 5) := by
      have hm : MonotoneOn (fun r : ℝ => r * (1 + r ^ 2 / 5) - Real.sinh r) (Set.Icc 0 (1 / 8)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun r hr => ?_
        rw [interior_Icc, Set.mem_Ioo] at hr
        have hd : HasDerivAt (fun x : ℝ => x * (1 + x ^ 2 / 5) - Real.sinh x) (1 + 3 * r ^ 2 / 5 - Real.cosh r) r := by
          have := ((hasDerivAt_id' r).mul ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_pow 2 r).div_const 5))).sub
            (Real.hasDerivAt_sinh r)
          convert this using 1; norm_num; ring
        rw [hd.deriv]
        have hcr : Real.cosh r ≤ 1 + 3 * r ^ 2 / 5 := by
          rw [Real.cosh_eq]
          have h1e := Real.exp_bound (x := r) (n := 4) (by rw [abs_of_pos hr.1]; linarith [hr.2]) (by norm_num)
          have h2e := Real.exp_bound (x := -r) (n := 4) (by rw [abs_neg, abs_of_pos hr.1]; linarith [hr.2]) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1e h2e
          norm_num at h1e h2e
          have h1u := (abs_le.mp h1e).2
          have h2u := (abs_le.mp h2e).2
          rw [abs_of_pos hr.1] at h1u h2u
          have hr2' : r ^ 2 ≤ 1 / 64 := by nlinarith [hr.1, hr.2]
          have hr2 : r ^ 4 ≤ r ^ 2 / 64 := by nlinarith [sq_nonneg r, hr2']
          nlinarith [hr.1, hr.2, h1u, h2u, hr2]
        linarith
      have h0 := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs0.le, hs18⟩ hs0.le
      simp at h0; linarith
    have hsq : Real.sinh s ^ 2 ≤ (s * (1 + s ^ 2 / 5)) ^ 2 :=
      pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hs0.le) h1 2
    have hcoeff : (1 + s ^ 2 / 5) ^ 2 ≤ 1 + δ ^ 2 / 32 := by
      have hs2 : s ^ 2 ≤ 1 / 64 := by nlinarith
      have hs4 : s ^ 4 ≤ s ^ 2 / 64 := by nlinarith
      dsimp [s] at hs2 hs4 ⊢
      nlinarith
    nlinarith [sq_nonneg s]
  rw [hnorm_eq]
  have hstep1 : (Real.sinh s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) ≤
      (1 + δ ^ 2 / 32) * ((s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2)) := by
    have h1 : Real.sinh s ^ 2 + Real.sin u ^ 2 ≤ (1 + δ ^ 2 / 32) * (s ^ 2 + Real.sin u ^ 2) := by
      nlinarith [sq_nonneg (Real.sin u), sq_nonneg δ]
    have := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ s ^ 2 + u ^ 2)
    simpa [mul_div_assoc] using this
  have hstep2 : (s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) ≤
      1 - 0.332 * u ^ 2 + (2 / 45 : ℝ) * u ^ 4 := by
    have hsin := sin_sq_le_poly6 hu0.le
    have hgap : u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6 ≤ u ^ 2 - Real.sin u ^ 2 := by linarith
    have hgap_nn : 0 ≤ u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6 := by
      have : (2 / 45 : ℝ) * u ^ 2 ≤ 1 / 3 := by nlinarith
      nlinarith [pow_nonneg hu0.le 4]
    have hden_le : s ^ 2 + u ^ 2 ≤ (14401 / 14400 : ℝ) * u ^ 2 := by nlinarith
    have hfrac : (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / ((14401 / 14400 : ℝ) * u ^ 2) ≤
        (u ^ 2 - Real.sin u ^ 2) / (s ^ 2 + u ^ 2) := by
      calc (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / ((14401 / 14400 : ℝ) * u ^ 2)
          ≤ (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / (s ^ 2 + u ^ 2) :=
            div_le_div_of_nonneg_left hgap_nn (by positivity) hden_le
        _ ≤ (u ^ 2 - Real.sin u ^ 2) / (s ^ 2 + u ^ 2) :=
            div_le_div_of_nonneg_right hgap (by positivity)
    have hsimp : (u ^ 4 / 3 - (2 / 45 : ℝ) * u ^ 6) / ((14401 / 14400 : ℝ) * u ^ 2) =
        (14400 / 14401 : ℝ) * (u ^ 2 / 3 - (2 / 45 : ℝ) * u ^ 4) := by
      field_simp [hu0.ne']
    have heq1 : (s ^ 2 + Real.sin u ^ 2) / (s ^ 2 + u ^ 2) = 1 - (u ^ 2 - Real.sin u ^ 2) / (s ^ 2 + u ^ 2) := by
      field_simp [show s ^ 2 + u ^ 2 ≠ 0 by positivity]; ring
    rw [heq1]
    rw [hsimp] at hfrac
    linarith only [hfrac, sq_nonneg u, pow_nonneg hu0.le 4]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))

private lemma arctan_ge_poly12 {x : ℝ} (hx0 : 0 ≤ x) :
    ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.arctan x := by
  let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k)) t := by
    intro t
    have h1 := HasDerivAt.fun_sum (u := Finset.range 12)
      (A := fun k r => ((-1 : ℝ) ^ k) * r ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (A' := fun k => ((-1 : ℝ) ^ k) * t ^ (2 * k)) (x := t) fun k _ => by
        have hd := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1 : ℕ) : ℝ)
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
        convert hd using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
    exact h1
  have hgeom_id : ∀ t : ℝ, (1 + t ^ 2) * (∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k)) = 1 - t ^ 24 := by
    intro t
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hm : MonotoneOn (fun t : ℝ => Real.arctan t - P t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Differentiable.continuous fun t => ((Real.hasDerivAt_arctan t).sub (hP_deriv t)).differentiableAt).continuousOn
      (fun t _ => ((Real.hasDerivAt_arctan t).sub (hP_deriv t)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have hder : HasDerivAt (fun r : ℝ => Real.arctan r - P r)
        (1 / (1 + t ^ 2) - ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k)) t :=
      (Real.hasDerivAt_arctan t).sub (hP_deriv t)
    rw [hder.deriv]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsum_eq : ∑ k ∈ Finset.range 12, ((-1 : ℝ) ^ k) * t ^ (2 * k) = (1 - t ^ 24) / (1 + t ^ 2) :=
      eq_div_of_mul_eq hpos.ne' (by rw [mul_comm]; exact hgeom_id t)
    rw [hsum_eq]
    have : 1 / (1 + t ^ 2) - (1 - t ^ 24) / (1 + t ^ 2) = t ^ 24 / (1 + t ^ 2) := by ring
    rw [this]; positivity
  have h0 := hm Set.self_mem_Ici hx0 hx0
  have hP0 : P 0 = 0 := by
    dsimp [P]; apply Finset.sum_eq_zero; intro k _; simp
  dsimp only at h0
  rw [Real.arctan_zero, hP0, sub_zero] at h0
  linarith

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
private lemma tsum_lowerReference_one_le (hGRH : GRHHyp) :
    let χ1 : DirichletCharacter ℂ 1 := 1
    let Lfn : ℂ → ℝ := fun z => ‖criticalWeighted χ1 lowerReference z‖
    Summable Lfn ∧ (∑' z : ℂ, Lfn z) ≤ 48 := by
  classical
  intro χ1 Lfn
  have hχ1 : χ1.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have hL0 : ∀ z, 0 ≤ Lfn z := fun _ => norm_nonneg _
  have hLsum_fin : ∀ S : Finset ℂ, ∑ z ∈ S, Lfn z ≤ 48 := by
    intro S
    let Ufin := S.filter (fun z => Lfn z ≠ 0)
    have hUfin : ∀ z ∈ Ufin, z.re = 1 / 2 ∧ 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0 := by
      intro z hz
      have hne0 := (Finset.mem_filter.mp hz).2
      have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0 := by
        by_contra h
        have hzero : Lfn z = 0 := by dsimp [Lfn, criticalWeighted]; rw [ite_eq_right h, norm_zero]
        exact hne0 hzero
      exact ⟨re_eq_half_of_grh hGRH hχ1 hRoot.1 hRoot.2.1 hRoot.2.2, hRoot⟩
    let Msup : ℕ := Ufin.sup (fun z => ⌈|z.im|⌉₊)
    let Tv : ℝ := max (8 + (Msup : ℝ)) 1000000
    have hTv8 : 8 ≤ Tv := (le_max_left _ _).trans' (by linarith [show (0 : ℝ) ≤ (Msup : ℝ) by positivity])
    have hTv2 : 2 ≤ Tv := by linarith
    obtain ⟨ZT, hZT, _⟩ := Conjectures.Goldbach.GmDirichletZeroCount 1 χ1 hχ1 Tv hTv2
    have hsub : Ufin ⊆ ZT := by
      intro z hz
      obtain ⟨_, h0, h1, hzero⟩ := hUfin z hz
      have hle : |z.im| ≤ (Msup : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f := fun z : ℂ => ⌈|z.im|⌉₊) hz)
      exact (hZT z).mpr ⟨h0, h1, hle.trans (by linarith [le_max_left (8 + (Msup : ℝ)) 1000000]), hzero⟩
    have hS_U : ∑ z ∈ S, Lfn z = ∑ z ∈ Ufin, Lfn z := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hzu => ?_
      by_contra hnez; exact hzu (Finset.mem_filter.mpr ⟨hz, hnez⟩)
    have hZT_re : ∀ ρ ∈ ZT, ρ.re = 1 / 2 := fun ρ hρ => by
      obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρ
      exact re_eq_half_of_grh hGRH hχ1 h0 h1 hzero
    let m (ρ : ℂ) : ℝ := (analyticOrderNatAt χ1.LFunction ρ : ℝ)
    have hsplit_ZT : ∑ ρ ∈ ZT, Lfn ρ =
        (∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ 8), Lfn ρ) +
        (∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), Lfn ρ) := by
      rw [← Finset.sum_filter_add_sum_filter_not ZT (fun ρ => |ρ.im| ≤ 8)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ρ; simp [not_le]
    have hpart1 : ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ 8), Lfn ρ ≤ 27 := by
      obtain ⟨Z8, hZ8, hZ8_cnt⟩ := Conjectures.Goldbach.GmDirichletZeroCount 1 χ1 hχ1 8 (by norm_num)
      have hZ8_eq : ZT.filter (fun ρ => |ρ.im| ≤ 8) = Z8 := by
        ext ρ; simp only [Finset.mem_filter, hZT, hZ8]
        exact ⟨fun ⟨⟨h0, h1, _, hz⟩, h8⟩ => ⟨h0, h1, h8, hz⟩,
          fun ⟨h0, h1, h8, hz⟩ => ⟨⟨h0, h1, h8.trans hTv8, hz⟩, h8⟩⟩
      rw [hZ8_eq]
      have hle3 : ∑ ρ ∈ Z8, Lfn ρ ≤ ∑ ρ ∈ Z8, 3 * m ρ := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨h0, h1, _, hzero⟩ := (hZ8 ρ).mp hρ
        have hre := re_eq_half_of_grh hGRH hχ1 h0 h1 hzero
        have hl := norm_lowerReference_le_two hre
        have hL_eq : Lfn ρ = m ρ * ‖lowerReference ρ‖ := by
          dsimp [Lfn, m, criticalWeighted]; rw [ite_eq_left ⟨h0, h1, hzero⟩, norm_mul, Complex.norm_natCast]
        calc Lfn ρ = m ρ * ‖lowerReference ρ‖ := hL_eq
          _ ≤ m ρ * ((3 / 2) * 2) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = 3 * m ρ := by ring
      have hcnt8 : ∑ ρ ∈ Z8, m ρ ≤ 9 := by
        have h1 := (abs_le.mp hZ8_cnt).2
        have hcast : ∑ ρ ∈ Z8, m ρ = ((∑ ρ ∈ Z8, analyticOrderNatAt χ1.LFunction ρ : ℕ) : ℝ) := by
          dsimp [m]; push_cast; rfl
        rw [hcast]
        have hlog8 : Real.log (1 * (8 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
          apply Real.log_nonpos (by positivity)
          rw [div_le_one (by positivity)]
          nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
        have hlog8b : Real.log (1 * (8 : ℝ)) ≤ 2.1 := by
          rw [one_mul, Real.log_le_iff_le_exp (by norm_num)]
          have h1e : (8 : ℝ) ≤ (2.71 : ℝ) ^ 2 * 1.1 := by norm_num
          have h2e : (2.71 : ℝ) ^ 2 ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            gcongr; linarith [Real.exp_one_gt_d9]
          have h3e : (1.1 : ℝ) ≤ Real.exp 0.1 := by linarith [Real.add_one_le_exp (0.1 : ℝ)]
          calc (8 : ℝ) ≤ Real.exp 2 * Real.exp 0.1 := by nlinarith [Real.exp_pos 2]
            _ = Real.exp 2.1 := by rw [← Real.exp_add]; norm_num
        have hterm1 : (8 / Real.pi) * Real.log (1 * (8 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog8
        linarith
      rw [← Finset.mul_sum] at hle3
      linarith
    have hpart2 : ∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), Lfn ρ ≤ 21 := by
      have hle96 : ∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), Lfn ρ ≤
          ∑ ρ ∈ ZT.filter (fun ρ => 8 < |ρ.im|), m ρ * (96 / |ρ.im| ^ 3) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hρZT := (Finset.mem_filter.mp hρ).1
        have h8 := (Finset.mem_filter.mp hρ).2
        obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρZT
        have hre := hZT_re ρ hρZT
        have hl := norm_lowerReference_le_cube hre (by linarith) le_rfl
        have hL_eq : Lfn ρ = m ρ * ‖lowerReference ρ‖ := by
          dsimp [Lfn, m, criticalWeighted]; rw [ite_eq_left ⟨h0, h1, hzero⟩, norm_mul, Complex.norm_natCast]
        calc Lfn ρ = m ρ * ‖lowerReference ρ‖ := hL_eq
          _ ≤ m ρ * ((3 / 2) * 64 / |ρ.im| ^ 3) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = m ρ * (96 / |ρ.im| ^ 3) := by ring
      have hibp := stieltjes_ibp_sum ZT m hTv8 (fun ρ hρ => ((hZT ρ).mp hρ).2.2.1)
        (g := fun t => 96 / t ^ 3) (g' := fun t => -288 / t ^ 4)
        (fun t ht => by
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hd := (hasDerivAt_const t (96 : ℝ)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
          convert hd using 1; field_simp [ht0]; ring)
        (by
          refine continuousOn_const.div (continuousOn_pow 4) fun t ht => ?_
          exact pow_ne_zero 4 (by linarith [ht.1]))
      dsimp only at hibp
      have hS_ub : ∀ t ∈ Set.Icc (8 : ℝ) Tv,
          (∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤ t ^ 2 / 50 + 8 := by
        intro t ht
        obtain ⟨Zt, hZt, hZt_cnt⟩ := Conjectures.Goldbach.GmDirichletZeroCount 1 χ1 hχ1 t (by linarith [ht.1])
        have hZt_eq : ZT.filter (fun ρ => |ρ.im| ≤ t) = Zt := by
          ext ρ; simp only [Finset.mem_filter, hZT, hZt]
          exact ⟨fun ⟨⟨h0, h1, _, hz⟩, hle⟩ => ⟨h0, h1, hle, hz⟩,
            fun ⟨h0, h1, hle, hz⟩ => ⟨⟨h0, h1, hle.trans ht.2, hz⟩, hle⟩⟩
        rw [hZt_eq]
        have h1 := (abs_le.mp hZt_cnt).2
        have hcast : ∑ ρ ∈ Zt, m ρ = ((∑ ρ ∈ Zt, analyticOrderNatAt χ1.LFunction ρ : ℕ) : ℝ) := by
          dsimp [m]; push_cast; rfl
        rw [hcast]
        have ht0 : 0 < t := by linarith [ht.1]
        have h2pie : (17 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by nlinarith [Real.pi_gt_d4, Real.exp_one_gt_d9]
        have hlog1 : Real.log (1 * t / (2 * Real.pi * Real.exp 1)) ≤ t / 17 - 1 := by
          calc Real.log (1 * t / (2 * Real.pi * Real.exp 1))
              ≤ Real.log (t / 17) := Real.log_le_log (by positivity) (by rw [one_mul]; exact div_le_div_of_nonneg_left ht0.le (by norm_num) h2pie)
            _ ≤ t / 17 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have hlog2 : Real.log (1 * t) ≤ t / 8 + 1.2 := by
          rw [one_mul]
          have h1' : Real.log t = Real.log (t / 8) + Real.log 8 := by
            rw [Real.log_div ht0.ne' (by norm_num)]; ring
          have h2' : Real.log (t / 8) ≤ t / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
          have h3' : Real.log 8 ≤ 2.2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h2e : (2.71 : ℝ) ^ 2 ≤ Real.exp 2 := by
              rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              gcongr; linarith [Real.exp_one_gt_d9]
            have h3e : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
            calc (8 : ℝ) ≤ Real.exp 2 * Real.exp 0.2 := by nlinarith [Real.exp_pos 2]
              _ = Real.exp 2.2 := by rw [← Real.exp_add]; norm_num
          linarith
        have hterm1 : (t / Real.pi) * Real.log (1 * t / (2 * Real.pi * Real.exp 1)) ≤
            (t / 3) * (max 0 (t / 17 - 1)) := by
          rcases le_or_gt (t / 17 - 1) 0 with hneg | hpos'
          · calc (t / Real.pi) * Real.log (1 * t / (2 * Real.pi * Real.exp 1))
                ≤ (t / Real.pi) * 0 := mul_le_mul_of_nonneg_left (hlog1.trans hneg) (by positivity)
              _ = 0 := mul_zero _
              _ ≤ (t / 3) * max 0 (t / 17 - 1) := by positivity
          · rw [max_eq_right hpos'.le]
            have hpi : t / Real.pi ≤ t / 3 := div_le_div_of_nonneg_left ht0.le (by norm_num) Real.pi_gt_three.le
            calc (t / Real.pi) * Real.log (1 * t / (2 * Real.pi * Real.exp 1))
                ≤ (t / Real.pi) * (t / 17 - 1) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
              _ ≤ (t / 3) * (t / 17 - 1) := mul_le_mul_of_nonneg_right hpi hpos'.le
        have hquad : (t / 3) * max 0 (t / 17 - 1) + 0.35 * (t / 8 + 1.2) + 6.5 ≤ t ^ 2 / 50 + 8 := by
          rcases le_total (t / 17 - 1) 0 with hle0 | hge0
          · rw [max_eq_left hle0]; nlinarith [ht.1]
          · rw [max_eq_right hge0]; nlinarith [ht.1]
        linarith
      have hS8_nn : 0 ≤ ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ 8), m ρ :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hSTv : (96 / Tv ^ 3) * (∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ Tv), m ρ) ≤ 1 := by
        have h1 := hS_ub Tv ⟨hTv8, le_rfl⟩
        have hTv_big : (1000000 : ℝ) ≤ Tv := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 96 / Tv ^ 3 by positivity)
        have h2 : (96 / Tv ^ 3) * (Tv ^ 2 / 50 + 8) ≤ 1 := by
          rw [mul_add, show 96 / Tv ^ 3 * (Tv ^ 2 / 50) = 96 / (50 * Tv) by field_simp [(by linarith : Tv ≠ 0)]]
          have ha : 96 / (50 * Tv) ≤ 96 / (50 * 1000000) := by gcongr
          have hb : 96 / Tv ^ 3 * 8 ≤ 96 / (1000000 : ℝ) ^ 3 * 8 := by gcongr
          linarith
        linarith
      have hrhs_cont : ContinuousOn (fun t : ℝ => (288 / t ^ 4) * (t ^ 2 / 50 + 8)) (Set.Icc 8 Tv) :=
        (continuousOn_const.div (continuousOn_pow 4) fun t ht => pow_ne_zero 4 (by linarith [ht.1])).mul
          ((continuousOn_pow 2 |>.div_const 50).add continuousOn_const)
      have hint_ub : (∫ t in (8 : ℝ)..Tv, -(-288 / t ^ 4) * ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤ 5 := by
        have hmono : (∫ t in (8 : ℝ)..Tv, -(-288 / t ^ 4) * ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤
            ∫ t in (8 : ℝ)..Tv, (288 / t ^ 4) * (t ^ 2 / 50 + 8) := by
          refine intervalIntegral.integral_mono_on hTv8 ?_ (hrhs_cont.intervalIntegrable_of_Icc hTv8) fun t ht => ?_
          · have hfn : (fun t : ℝ => -(-288 / t ^ 4) * ∑ ρ ∈ ZT.filter (fun ρ => |ρ.im| ≤ t), m ρ) =
                ∑ ρ ∈ ZT, fun t : ℝ => (-(-288 / t ^ 4)) * (if |ρ.im| ≤ t then m ρ else 0) := by
              ext t; simp [Finset.sum_filter, Finset.mul_sum]
            rw [hfn]
            refine IntervalIntegrable.sum ZT fun ρ hρ => ?_
            let c : ℝ := max 8 |ρ.im|
            have hγb : |ρ.im| ≤ Tv := ((hZT ρ).mp hρ).2.2.1
            have h1 : IntervalIntegrable (fun t : ℝ => -(-288 / t ^ 4) * (if |ρ.im| ≤ t then m ρ else 0)) volume 8 c := by
              rcases le_or_gt |ρ.im| 8 with hle | hlt
              · rw [show c = 8 from max_eq_left hle]
              · rw [show c = |ρ.im| from max_eq_right hlt.le]
                have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 8 |ρ.im| →
                    (0 : ℝ) = -(-288 / t ^ 4) * (if |ρ.im| ≤ t then m ρ else 0) := by
                  have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
                  filter_upwards [hne] with t ht hmem
                  rw [Set.uIoc_of_le hlt.le] at hmem
                  simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
                exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
            have h2 : IntervalIntegrable (fun t : ℝ => -(-288 / t ^ 4) * (if |ρ.im| ≤ t then m ρ else 0)) volume c Tv := by
              have hcont : ContinuousOn (fun t : ℝ => -(-288 / t ^ 4) * m ρ) (Set.Icc c Tv) :=
                ((continuousOn_const.div (continuousOn_pow 4) fun t ht => pow_ne_zero 4 (by linarith [le_max_left (8 : ℝ) |ρ.im|, ht.1])).neg).mul continuousOn_const
              exact (hcont.intervalIntegrable_of_Icc (max_le hTv8 hγb)).congr fun t ht => by
                rw [Set.uIoc_of_le (max_le hTv8 hγb)] at ht
                rw [ite_eq_left ((le_max_right 8 |ρ.im|).trans ht.1.le)]
            exact h1.trans h2
          · have h288 : -(-288 / t ^ 4) = 288 / t ^ 4 := by ring
            rw [h288]
            exact mul_le_mul_of_nonneg_left (hS_ub t ht) (by positivity)
        have heval : (∫ t in (8 : ℝ)..Tv, (288 / t ^ 4) * (t ^ 2 / 50 + 8)) =
            (-288 / (50 * Tv) - 768 / Tv ^ 3) - (-288 / (50 * (8 : ℝ)) - 768 / (8 : ℝ) ^ 3) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -288 / (50 * t) - 768 / t ^ 3)
            (fun t ht => ?_) (hrhs_cont.intervalIntegrable_of_Icc hTv8)
          rw [Set.uIcc_of_le hTv8] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have h50t : 50 * t ≠ 0 := by linarith [ht.1]
          have hd1 := (hasDerivAt_const t (-288 : ℝ)).div ((hasDerivAt_id' t).const_mul 50) h50t
          have hd2 := (hasDerivAt_const t (768 : ℝ)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
          convert hd1.sub hd2 using 1; field_simp [ht0]; ring
        have hTv_pos : 0 < Tv := by linarith
        have hpos1 : 0 ≤ 288 / (50 * Tv) := by positivity
        have hpos2 : 0 ≤ 768 / Tv ^ 3 := by positivity
        have hneg_hi : -288 / (50 * Tv) - 768 / Tv ^ 3 ≤ 0 := by
          have : -288 / (50 * Tv) - 768 / Tv ^ 3 = -(288 / (50 * Tv) + 768 / Tv ^ 3) := by ring
          linarith
        linarith
      linarith [hle96, hibp, hSTv, hint_ub, mul_nonneg (show (0 : ℝ) ≤ 96 / (8 : ℝ) ^ 3 by norm_num) hS8_nn]
    calc ∑ z ∈ S, Lfn z = ∑ z ∈ Ufin, Lfn z := hS_U
      _ ≤ ∑ z ∈ ZT, Lfn z := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hL0 _
      _ ≤ 27 + 21 := by linarith [hsplit_ZT, hpart1, hpart2]
      _ = 48 := by norm_num
  exact ⟨summable_of_sum_le hL0 hLsum_fin, Real.tsum_le_of_sum_le hL0 hLsum_fin⟩

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
private lemma smoothed_explicit_sharp_one (hGRH : GRHHyp) {x δ T : ℝ}
    (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (hT : 2 ≤ T) :
    let χ1 : DirichletCharacter ℂ 1 := 1
    ∃ Z : Finset ℂ,
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ1.LFunction z = 0) ∧
      ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ1 (n : ZMod 1)) -
        ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) +
        ∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) +
          (50 + 5 * (Real.log x + δ - 1 / 8)) := by
  classical
  intro χ1
  have hχ1 : χ1.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  obtain ⟨hLower, hLower_le⟩ := tsum_lowerReference_one_le hGRH
  dsimp only at hLower hLower_le
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ1 T
  refine ⟨Z, hZ, ?_⟩
  let H := goldbachWindow x δ
  let F := upperReference x δ
  let L := criticalWeighted χ1 lowerReference
  let U (z : ℂ) := if T < |z.im| then criticalWeighted χ1 F z else 0
  let V (z : ℂ) := if z ∈ Z then ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z else 0
  let A := 4 * Real.sqrt x * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU (z : ℂ) (hz : ‖U z‖ ≠ 0) : z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖U z‖ ≤ A * ((analyticOrderNatAt χ1.LFunction z : ℝ) / |z.im| ^ 3) := by
    have hTz : T < |z.im| := by by_contra h; exact hz (by dsimp [U]; rw [ite_eq_right h, norm_zero])
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0 := by
      by_contra h
      exact hz (by dsimp [U, criticalWeighted]; rw [ite_eq_left hTz, ite_eq_right h, norm_zero])
    have hRe := re_eq_half_of_grh hGRH hχ1 hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hF : ‖F z‖ ≤ A / |z.im| ^ 3 := by
      have h := norm_upperReference_le_cube (by linarith : 0 < x) hδ hRe hi
      simpa only [F, A, upperReference, div_div] using h
    dsimp only [U]
    rw [ite_eq_left hTz, criticalWeighted, ite_eq_left hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbound⟩ := primitive_tsum_tail_norm_bound χ1 hχ1 hT hA (fun z => ‖U z‖)
    (fun _ => norm_nonneg _) hU
  have hVzero (z : ℂ) (hz : z ∉ Z) : V z = 0 := ite_eq_right hz
  have hVsum : Summable V := summable_of_ne_finset_zero (s := Z) hVzero
  have hVeq : (∑' z, V z) = ∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z := by
    rw [tsum_eq_sum hVzero]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz
  have hlap_gw : ∀ z : ℂ, z ≠ 0 → laplaceTransform H z = upperReference x δ z - lowerReference z := by
    intro z hz
    change laplace (difference (Real.log x) δ (3 / 8) (1 / 4)) z = _
    rw [laplace_difference hδ (by norm_num) hz, sub_div, upperReference, lowerReference,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith : x ≠ 0)),
      ← Complex.ofReal_log (by linarith : 0 ≤ x)]
  have hsplit (z : ℂ) : dirichletCriticalZeroTerm χ1 (laplaceTransform H) z = V z + U z - L z := by
    have hcw : dirichletCriticalZeroTerm χ1 (laplaceTransform H) z = criticalWeighted χ1 (laplaceTransform H) z := by
      unfold dirichletCriticalZeroTerm criticalWeighted
      by_cases hIoo : z.re ∈ Set.Ioo (0 : ℝ) 1
      · have han : AnalyticAt ℂ χ1.LFunction z :=
          analyticAt_dirichletL_of_regular_parameter (.inl fun he => by norm_num [he] at hIoo)
        have hm := meromorphicOrderAt_dirichletL_ne_top χ1 z
        rw [han.meromorphicOrderAt_eq] at hm
        have hn : analyticOrderAt χ1.LFunction z ≠ ⊤ := fun ht => by
          rw [ht] at hm; simp at hm
        have hord : dirichletOrder χ1 z = (analyticOrderNatAt χ1.LFunction z : ℤ) := by
          apply WithTop.coe_injective
          rw [dirichletOrder_spec, han.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
          simp
        rw [ite_eq_left hIoo, hord, Int.cast_natCast]
        by_cases hL0 : χ1.LFunction z = 0
        · rw [ite_eq_left ⟨hIoo.1, hIoo.2, hL0⟩]
        · rw [ite_eq_right (fun h => hL0 h.2.2)]
          have hord0 : analyticOrderAt χ1.LFunction z = 0 := han.analyticOrderAt_eq_zero.mpr hL0
          rw [analyticOrderNatAt, hord0]; simp
      · rw [ite_eq_right hIoo, ite_eq_right (fun h => hIoo ⟨h.1, h.2.1⟩)]
    rw [hcw]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ1.LFunction z = 0
    · have hz₀ : z ≠ 0 := fun he => by simpa [he] using hRoot.1
      have hZz : z ∈ Z ↔ |z.im| ≤ T := by simp [hZ, hRoot.1, hRoot.2.1, hRoot.2.2]
      have hL : L z = ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * lowerReference z := by
        simp only [L, criticalWeighted, ite_eq_left hRoot]
      rw [criticalWeighted, ite_eq_left hRoot, hlap_gw z hz₀, hL]
      dsimp only [U, V]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [ite_eq_left (hZz.mpr ht), ite_eq_right (not_lt.mpr ht), add_zero]; dsimp [F]; ring
      · rw [ite_eq_right (fun h => (not_le.mpr ht) (hZz.mp h)), ite_eq_left ht, criticalWeighted, ite_eq_left hRoot, zero_add]
        dsimp [F]; ring
    · have hZz : z ∉ Z := fun hm => by have h := (hZ z).mp hm; exact hRoot ⟨h.1, h.2.1, h.2.2.2⟩
      dsimp only [U, V, L, criticalWeighted]
      rw [ite_eq_right hRoot, ite_eq_right hZz]
      split_ifs <;> ring
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ1 (laplaceTransform H) z) =
      (∑' z, V z) + (∑' z, U z) - (∑' z, L z) := by
    simp_rw [hsplit]
    rw [Summable.tsum_sub (hVsum.add hUsum.of_norm) hLower.of_norm,
      Summable.tsum_add hVsum hUsum.of_norm]
  have he := goldbachWindow_endpoints hx hδ hd
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log x) (c₀ := 3 / 8) (d₀ := 1 / 4) hδ (by norm_num) t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log x + δ) :=
    difference_tsupport hδ (by norm_num) he.1 he.2
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log x + δ) :=
    laplace_difference_cubic_decay hδ (by norm_num) he.1 he.2
  have hab : (1 / 8 : ℝ) ≤ Real.log x + δ := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ1 hcont hsupp hab hDecay (by norm_num)
  rw [ite_eq_left rfl, hlap_gw 1 one_ne_zero, hcrit, hVeq] at hmain
  have hprime := goldbachWindow_mangoldt_sum χ1 hx hδ
  change mangoldtSum χ1 H = _ at hprime
  have hF1 : upperReference x δ 1 = ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) := by
    simp only [upperReference, GoldbachR581.Triangular.mellin, Complex.cpow_one, div_one, mul_one]
    push_cast; rfl
  have hL1 : ‖lowerReference 1‖ ≤ 2 := by
    unfold lowerReference GoldbachR581.Triangular.mellin
    simp only [div_one, mul_one]
    rw [norm_mul, Complex.norm_exp, norm_pow, norm_div, Complex.ofReal_re]
    have he1 : Real.exp (3 / 8) ≤ 3 / 2 := by
      have h := Real.exp_bound (x := (3 / 8 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith [(abs_le.mp h).2]
    have hmel : ‖Complex.exp ((1 / 4 / 2 : ℝ) : ℂ) - Complex.exp ((-(1 / 4 / 2) : ℝ) : ℂ)‖ / ‖((1 / 4 : ℝ) : ℂ)‖ ≤ 1.1 := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))),
        Real.norm_of_nonneg (by norm_num)]
      have hp := Real.exp_bound (x := (1 / 8 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      have hm := Real.exp_bound (x := -(1 / 8 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hp hm
      norm_num at hp hm
      linarith [(abs_le.mp hp).2, (abs_le.mp hm).1]
    have hmel2 : (‖Complex.exp ((1 / 4 / 2 : ℝ) : ℂ) - Complex.exp ((-(1 / 4 / 2) : ℝ) : ℂ)‖ / ‖((1 / 4 : ℝ) : ℂ)‖) ^ 2 ≤ 1.21 := by
      have hnn : 0 ≤ ‖Complex.exp ((1 / 4 / 2 : ℝ) : ℂ) - Complex.exp ((-(1 / 4 / 2) : ℝ) : ℂ)‖ / ‖((1 / 4 : ℝ) : ℂ)‖ := by positivity
      nlinarith
    nlinarith [Real.exp_pos (3 / 8)]
  have htriv : ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ ≤ 5 * (Real.log x + δ - 1 / 8) := by
    change ‖∑' n, laplace (goldbachWindow x δ) (dirichletTrivialZero χ1 n)‖ ≤ _
    refine norm_laplace_tsum_of_negative_real_parts hab hcont hsupp
      (norm_difference_le_one hδ (by norm_num)) (dirichletTrivialZero χ1) fun n => ?_
    simp [dirichletTrivialZero]
  have hprimary : (∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z) =
      ∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [F, upperReference, mellinKernel, GoldbachR581.Triangular.mellin]
    rw [← mul_div_assoc, mul_assoc]
  have hsm_eq : ∀ w : ℝ, smoothPhi δ w = window δ w := fun _ => rfl
  simp_rw [hsm_eq]
  rw [← hprime, hprimary, hmain, hF1]
  have hfinalTail : A * (8 * (Real.log ((1 : ℕ) * T) + 6) / T ^ 2) =
      32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) := by
    dsimp [A]; simp only [Nat.cast_one, one_mul]; field_simp [hδ.ne', (show T ≠ 0 by linarith)]; ring
  rw [show ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) - lowerReference 1 -
      (∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)) -
      ((∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z) + (∑' z, U z) - (∑' z, L z)) -
      ((x * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) +
      (∑ z ∈ Z, ((analyticOrderNatAt χ1.LFunction z : ℕ) : ℂ) * F z) =
      -(∑' z, U z) + ((∑' z, L z) - lowerReference 1 - ∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)) by abel]
  apply (norm_add_le _ _).trans
  rw [norm_neg, ← hfinalTail]
  refine add_le_add ((norm_tsum_le_tsum_norm hUsum).trans hUbound) ?_
  have h1 : ‖(∑' z : ℂ, L z) - lowerReference 1 - ∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ ≤
      ‖∑' z : ℂ, L z‖ + ‖lowerReference 1‖ + ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ := by
    calc ‖(∑' z : ℂ, L z) - lowerReference 1 - ∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖
        ≤ ‖(∑' z : ℂ, L z) - lowerReference 1‖ + ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ := norm_sub_le _ _
      _ ≤ (‖∑' z : ℂ, L z‖ + ‖lowerReference 1‖) + ‖∑' n, laplaceTransform H (dirichletTrivialZero χ1 n)‖ := by
          exact add_le_add (norm_sub_le _ _) le_rfl
  have h2 : ‖∑' z : ℂ, L z‖ ≤ 48 := (norm_tsum_le_tsum_norm hLower).trans hLower_le
  linarith

/-! ### Part 4B: 4-pole grid majorant and closed-form Stieltjes tail bounds -/

private def H_poles (t : ℝ) : ℝ :=
  (1227 / 1000 : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) +
  (573 / 1000 : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + t ^ 2)) +
  (937 / 1000 : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + t ^ 2)) +
  (1747 / 1000 : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + t ^ 2))

private def H_lo (m : ℕ) : ℕ :=
  920250000000000 / (562500 + m * m) +
  1432500000000000 / (6250000 + m * m) +
  7027500000000000 / (56250000 + m * m) +
  86476500000000000 / (2450250000 + m * m)

private def gridStepOk (m1 m2 : ℕ) : Bool :=
  decide (m1 ≤ m2 ∧ 10 ^ 24 ≤ H_lo m2 * H_lo m2 * (250000 + m1 * m1))

private def gridChainOk : ℕ → List ℕ → Bool
  | m1, [] => decide (60000 ≤ m1)
  | m1, m2 :: rest => gridStepOk m1 m2 && gridChainOk m2 rest

private def gridPts : List ℕ :=
  [93, 144, 193, 244, 299, 358, 421, 487, 556, 627, 699, 771, 842, 911, 978, 1043,
   1106, 1166, 1224, 1280, 1333, 1385, 1435, 1483, 1529, 1574, 1618, 1660, 1701, 1741,
   1780, 1818, 1856, 1893, 1929, 1965, 2000, 2035, 2069, 2103, 2137, 2170, 2203, 2236,
   2269, 2302, 2335, 2368, 2401, 2434, 2467, 2500, 2533, 2566, 2599, 2633, 2667, 2701,
   2736, 2771, 2807, 2843, 2880, 2917, 2955, 2994, 3033, 3073, 3114, 3156, 3199, 3243,
   3288, 3334, 3382, 3431, 3481, 3533, 3586, 3641, 3698, 3757, 3818, 3881, 3946, 4014,
   4084, 4157, 4233, 4312, 4394, 4479, 4568, 4660, 4756, 4856, 4960, 5068, 5180, 5296,
   5417, 5542, 5671, 5805, 5943, 6085, 6231, 6381, 6534, 6691, 6851, 7013, 7178, 7345,
   7513, 7683, 7854, 8025, 8196, 8367, 8538, 8709, 8879, 9048, 9216, 9383, 9549, 9713,
   9876, 10037, 10197, 10356, 10513, 10669, 10824, 10978, 11131, 11284, 11436, 11588,
   11739, 11890, 12042, 12194, 12347, 12501, 12656, 12812, 12970, 13130, 13293, 13459,
   13628, 13801, 13978, 14160, 14348, 14542, 14744, 14954, 15173, 15403, 15645, 15901,
   16173, 16463, 16774, 17110, 17474, 17872, 18309, 18793, 19332, 19938, 20626, 21412,
   22319, 23374, 24611, 26067, 27783, 29796, 32130, 34777, 37689, 40768, 43882, 46888,
   49663, 52123, 54229, 55979, 57399, 58529, 59415, 60000]

private lemma grid_check_true : gridChainOk 0 gridPts = true := by decide +kernel

private lemma grid_majorant_ok {t : ℝ} (ht0 : 0 ≤ t) (ht60 : t ≤ 60) :
    1 / Real.sqrt (1 / 4 + t ^ 2) ≤ H_poles t := by
  have hdiv : ∀ (N D : ℕ), 0 < D → ((N / D : ℕ) : ℝ) / (10 ^ 9 : ℝ) ≤ (N : ℝ) / ((10 ^ 9 : ℝ) * (D : ℝ)) := by
    intro N D hD
    have h1 : ((N / D : ℕ) : ℝ) * (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N D
    have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hH_lo : ∀ m : ℕ, (H_lo m : ℝ) / (10 ^ 9 : ℝ) ≤ H_poles ((m : ℝ) / 1000) := by
    intro m
    unfold H_lo H_poles
    push_cast
    rw [add_div, add_div, add_div]
    have h1 := hdiv 920250000000000 (562500 + m * m) (by positivity)
    have h2 := hdiv 1432500000000000 (6250000 + m * m) (by positivity)
    have h3 := hdiv 7027500000000000 (56250000 + m * m) (by positivity)
    have h4 := hdiv 86476500000000000 (2450250000 + m * m) (by positivity)
    have he1 : (920250000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((562500 + m * m : ℕ) : ℝ)) =
        (1227 / 1000 : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    have he2 : (1432500000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((6250000 + m * m : ℕ) : ℝ)) =
        (573 / 1000 : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    have he3 : (7027500000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((56250000 + m * m : ℕ) : ℝ)) =
        (937 / 1000 : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    have he4 : (86476500000000000 : ℝ) / ((10 ^ 9 : ℝ) * ((2450250000 + m * m : ℕ) : ℝ)) =
        (1747 / 1000 : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + ((m : ℝ) / 1000) ^ 2)) := by
      push_cast; field_simp; ring
    push_cast at h1 h2 h3 h4 he1 he2 he3 he4
    linarith
  have hH_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → H_poles y ≤ H_poles x := by
    intro x y hx hxy
    unfold H_poles
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    gcongr
  have hstep_sound : ∀ {m1 m2 : ℕ}, gridStepOk m1 m2 = true →
      (m1 : ℝ) / 1000 ≤ t → t ≤ (m2 : ℝ) / 1000 → 1 / Real.sqrt (1 / 4 + t ^ 2) ≤ H_poles t := by
    intro m1 m2 hok h1 h2
    simp only [gridStepOk, decide_eq_true_eq] at hok
    have hsq1 : ((m1 : ℝ) / 1000) ^ 2 ≤ t ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m1]
    have hsqrt_le : 1 / Real.sqrt (1 / 4 + t ^ 2) ≤ 1 / Real.sqrt (1 / 4 + ((m1 : ℝ) / 1000) ^ 2) := by
      gcongr
    have hmid : 1 / Real.sqrt (1 / 4 + ((m1 : ℝ) / 1000) ^ 2) ≤ (H_lo m2 : ℝ) / (10 ^ 9 : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsq_ineq : (1 : ℝ) ^ 2 ≤ ((H_lo m2 : ℝ) / (10 ^ 9 : ℝ) * Real.sqrt (1 / 4 + ((m1 : ℝ) / 1000) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hnat : (10 ^ 24 : ℝ) ≤ (H_lo m2 : ℝ) * (H_lo m2 : ℝ) * (250000 + (m1 : ℝ) * (m1 : ℝ)) := by
          exact_mod_cast hok.2
        have hident : ((H_lo m2 : ℝ) / (10 ^ 9 : ℝ)) ^ 2 * (1 / 4 + ((m1 : ℝ) / 1000) ^ 2) =
            ((H_lo m2 : ℝ) * (H_lo m2 : ℝ) * (250000 + (m1 : ℝ) * (m1 : ℝ))) / (10 ^ 24 : ℝ) := by
          ring
        rw [hident, one_pow, le_div_iff₀ (by norm_num)]
        linarith
      nlinarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) (H_lo m2)) (by norm_num : (0 : ℝ) ≤ 10 ^ 9))
        (Real.sqrt_nonneg (1 / 4 + ((m1 : ℝ) / 1000) ^ 2))]
    exact hsqrt_le.trans (hmid.trans ((hH_lo m2).trans (hH_anti ht0 h2)))
  have hind : ∀ (l : List ℕ) (m1 : ℕ), gridChainOk m1 l = true →
      (m1 : ℝ) / 1000 ≤ t → (l = [] → (m1 : ℝ) / 1000 < t) → 1 / Real.sqrt (1 / 4 + t ^ 2) ≤ H_poles t := by
    intro l
    induction l with
    | nil =>
      intro m1 hok _ hlt
      simp only [gridChainOk, decide_eq_true_eq] at hok
      have h60 : (60 : ℝ) ≤ (m1 : ℝ) / 1000 := by
        have : (60000 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hok
        linarith
      linarith [hlt rfl]
    | cons m2 rest ih =>
      intro m1 hok hlo _
      simp only [gridChainOk, Bool.and_eq_true] at hok
      rcases le_or_gt t ((m2 : ℝ) / 1000) with hle | hgt
      · exact hstep_sound hok.1 hlo hle
      · exact ih m2 hok.2 hgt.le (fun _ => hgt)
  exact hind gridPts 0 grid_check_true (by simpa using ht0) (by intro h; simp [gridPts] at h)

private def nLower (q : ℕ) (t : ℝ) : ℝ :=
  (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) -
    0.35 * Real.log ((q : ℝ) * t) - 6.5

private lemma stieltjes_nCount_bounds {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {a b T : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'c : ContinuousOn g' (Set.Icc a b))
    (hgnn : ∀ t ∈ Set.Icc a b, 0 ≤ g t) (hg'np : ∀ t ∈ Set.Icc a b, g' t ≤ 0) :
    (-g a * (0.7 * Real.log ((q : ℝ) * a) + 13) +
      ∫ t in a..b, g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t)) ≤
      ∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b), (analyticOrderNatAt χ.LFunction ρ : ℝ) * g |ρ.im| ∧
    (∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b), (analyticOrderNatAt χ.LFunction ρ : ℝ) * g |ρ.im|) ≤
      g a * (0.7 * Real.log ((q : ℝ) * a) + 13) +
      ∫ t in a..b, g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) := by
  classical
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let Zb : Finset ℂ := Z.filter (fun ρ => |ρ.im| ≤ b)
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  have hflt : Zb.filter (fun ρ => a < |ρ.im|) = Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b) := by
    ext ρ; simp only [Zb, Finset.mem_filter]; tauto
  have hibp := stieltjes_ibp_sum Zb m hab (fun ρ hρ => (Finset.mem_filter.mp hρ).2) hg hg'c
  rw [hflt] at hibp
  dsimp only at hibp
  have hS_bnds : ∀ t ∈ Set.Icc a b,
      nLower q t ≤ (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) ∧
      (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤ nUpper q t := by
    intro t ht
    obtain ⟨Zt, hZt, hZt_cnt⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ t (by linarith [ht.1])
    have hZt_eq : Zb.filter (fun ρ => |ρ.im| ≤ t) = Zt := by
      ext ρ; simp only [Zb, Finset.mem_filter, hZ, hZt]
      exact ⟨fun ⟨⟨⟨h0, h1, _, hz⟩, _⟩, hle⟩ => ⟨h0, h1, hle, hz⟩,
        fun ⟨h0, h1, hle, hz⟩ => ⟨⟨⟨h0, h1, hle.trans (ht.2.trans hbT), hz⟩, hle.trans ht.2⟩, hle⟩⟩
    rw [hZt_eq]
    have hcast : ∑ ρ ∈ Zt, m ρ = ((∑ ρ ∈ Zt, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
      dsimp [m]; push_cast; rfl
    rw [hcast]
    have habs := abs_le.mp hZt_cnt
    unfold nLower nUpper
    constructor <;> linarith
  have hS_int : IntervalIntegrable (fun t : ℝ => (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) volume a b := by
    have hfn : (fun t : ℝ => (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) =
        ∑ ρ ∈ Zb, fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
      ext t; simp [Finset.sum_filter, Finset.mul_sum]
    rw [hfn]
    refine IntervalIntegrable.sum Zb fun ρ hρ => ?_
    let c : ℝ := max a |ρ.im|
    have hγb : |ρ.im| ≤ b := (Finset.mem_filter.mp hρ).2
    have h1 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume a c := by
      rcases le_or_gt |ρ.im| a with hle | hlt
      · rw [show c = a from max_eq_left hle]
      · rw [show c = |ρ.im| from max_eq_right hlt.le]
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a |ρ.im| →
            (0 : ℝ) = (-g' t) * (if |ρ.im| ≤ t then m ρ else 0) := by
          have hne : ∀ᵐ t ∂volume, t ≠ |ρ.im| := by rw [ae_iff]; simp
          filter_upwards [hne] with t ht hmem
          rw [Set.uIoc_of_le hlt.le] at hmem
          simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
        exact intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
    have h2 : IntervalIntegrable (fun t : ℝ => (-g' t) * (if |ρ.im| ≤ t then m ρ else 0)) volume c b := by
      have hsub : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_max_left _ _) le_rfl
      have hcont : ContinuousOn (fun t : ℝ => (-g' t) * m ρ) (Set.Icc c b) :=
        (hg'c.mono hsub).neg.mul continuousOn_const
      exact (hcont.intervalIntegrable_of_Icc (max_le hab hγb)).congr fun t ht => by
        rw [Set.uIoc_of_le (max_le hab hγb)] at ht
        rw [ite_eq_left ((le_max_right a |ρ.im|).trans ht.1.le)]
    exact h1.trans h2
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hlog_main : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun r : ℝ => (r / Real.pi) * Real.log ((q : ℝ) * r / (2 * Real.pi * Real.exp 1)))
        ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi))) t := by
    intro t ht
    have h1 : HasDerivAt (fun r : ℝ => r / Real.pi) (1 / Real.pi) t := (hasDerivAt_id' t).div_const Real.pi
    have h2 : HasDerivAt (fun r : ℝ => Real.log ((q : ℝ) * r / (2 * Real.pi * Real.exp 1))) (1 / t) t := by
      have hd := (((hasDerivAt_id' t).const_mul (q : ℝ)).div_const (2 * Real.pi * Real.exp 1)).log (by positivity)
      convert hd using 1
      field_simp [hq0.ne', ht.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
    have h3 := h1.mul h2
    convert h3 using 1
    have hlog_eq : Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) =
        Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi) - 1 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [hlog_eq]
    field_simp [ht.ne', Real.pi_ne_zero]; ring
  have hlog_err : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun r : ℝ => 0.35 * Real.log ((q : ℝ) * r)) (0.35 / t) t := by
    intro t ht
    have hd := (((hasDerivAt_id' t).const_mul (q : ℝ)).log (by positivity)).const_mul (0.35 : ℝ)
    convert hd using 1
    field_simp [hq0.ne', ht.ne']
  have hN_up_d : ∀ t ∈ Set.Icc a b,
      HasDerivAt (nUpper q) ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    unfold nUpper
    simpa using ((hlog_main t ht0).add (hlog_err t ht0)).add_const (6.5 : ℝ)
  have hN_lo_d : ∀ t ∈ Set.Icc a b,
      HasDerivAt (nLower q) ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    unfold nLower
    simpa using ((hlog_main t ht0).sub (hlog_err t ht0)).sub_const (6.5 : ℝ)
  have hN_up_cont : ContinuousOn (nUpper q) (Set.Icc a b) := fun t ht => (hN_up_d t ht).continuousAt.continuousWithinAt
  have hN_lo_cont : ContinuousOn (nLower q) (Set.Icc a b) := fun t ht => (hN_lo_d t ht).continuousAt.continuousWithinAt
  have hlog_cont : ContinuousOn (fun t : ℝ => Real.log ((q : ℝ) * t)) (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).log fun t ht => by
      change (q : ℝ) * t ≠ 0
      have : 0 < t := by linarith [ht.1]
      positivity
  have hinv_cont : ContinuousOn (fun t : ℝ => 0.35 / t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id fun t ht => by linarith [ht.1]
  have hN_up'_cont : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) (Set.Icc a b) :=
    (continuousOn_const.mul (hlog_cont.sub continuousOn_const)).add hinv_cont
  have hN_lo'_cont : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) (Set.Icc a b) :=
    (continuousOn_const.mul (hlog_cont.sub continuousOn_const)).sub hinv_cont
  have hftc_parts : ∀ (N N' : ℝ → ℝ),
      (∀ t ∈ Set.Icc a b, HasDerivAt N (N' t) t) → ContinuousOn N (Set.Icc a b) → ContinuousOn N' (Set.Icc a b) →
      (∫ t in a..b, (-g' t) * N t) = g a * N a - g b * N b + ∫ t in a..b, g t * N' t := by
    intro N N' hNd hNc hN'c
    have h1 : IntervalIntegrable (fun t => g' t * N t) volume a b := (hg'c.mul hNc).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun t => g t * N' t) volume a b := (hg_cont.mul hN'c).intervalIntegrable_of_Icc hab
    have hftc : (∫ t in a..b, (g' t * N t + g t * N' t)) = g b * N b - g a * N a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g t * N t) (fun t ht => ?_) (h1.add h2)
      rw [Set.uIcc_of_le hab] at ht
      exact (hg t ht).mul (hNd t ht)
    rw [intervalIntegral.integral_add h1 h2] at hftc
    have hneg : (∫ t in a..b, (-g' t) * N t) = -(∫ t in a..b, g' t * N t) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
    linarith
  have hdiff_a : nUpper q a - nLower q a = 0.7 * Real.log ((q : ℝ) * a) + 13 := by
    unfold nUpper nLower; ring
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hga_nn : 0 ≤ g a := hgnn a ha_mem
  have hgb_nn : 0 ≤ g b := hgnn b hb_mem
  have hSa := hS_bnds a ha_mem
  have hSb := hS_bnds b hb_mem
  have hibp' : ∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b),
        (analyticOrderNatAt χ.LFunction ρ : ℝ) * g |ρ.im| =
      g b * (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ b), m ρ) -
      g a * (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ a), m ρ) +
      ∫ t in a..b, (-g' t) * (∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) := hibp
  constructor
  · have hmono_lo : (∫ t in a..b, (-g' t) * nLower q t) ≤
        ∫ t in a..b, (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ := by
      refine intervalIntegral.integral_mono_on hab ((hg'c.neg.mul hN_lo_cont).intervalIntegrable_of_Icc hab) hS_int fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hS_bnds t ht).1 (by linarith [hg'np t ht])
    have hparts_lo := hftc_parts (nLower q) _ hN_lo_d hN_lo_cont hN_lo'_cont
    have hb1 : g b * nLower q b ≤ g b * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ b), m ρ :=
      mul_le_mul_of_nonneg_left hSb.1 hgb_nn
    have ha1 : g a * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ a), m ρ ≤ g a * nUpper q a :=
      mul_le_mul_of_nonneg_left hSa.2 hga_nn
    have hga_diff : g a * (nUpper q a - nLower q a) = g a * (0.7 * Real.log ((q : ℝ) * a) + 13) := by rw [hdiff_a]
    linarith only [hibp', hmono_lo, hparts_lo, hb1, ha1, hga_diff]
  · have hmono_hi : (∫ t in a..b, (-g' t) * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ t), m ρ) ≤
        ∫ t in a..b, (-g' t) * nUpper q t := by
      refine intervalIntegral.integral_mono_on hab hS_int ((hg'c.neg.mul hN_up_cont).intervalIntegrable_of_Icc hab) fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hS_bnds t ht).2 (by linarith [hg'np t ht])
    have hparts_hi := hftc_parts (nUpper q) _ hN_up_d hN_up_cont hN_up'_cont
    have hb1 : g b * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ b), m ρ ≤ g b * nUpper q b :=
      mul_le_mul_of_nonneg_left hSb.2 hgb_nn
    have ha1 : g a * nLower q a ≤ g a * ∑ ρ ∈ Zb.filter (fun ρ => |ρ.im| ≤ a), m ρ :=
      mul_le_mul_of_nonneg_left hSa.1 hga_nn
    have hga_diff : g a * (nUpper q a - nLower q a) = g a * (0.7 * Real.log ((q : ℝ) * a) + 13) := by rw [hdiff_a]
    linarith only [hibp', hmono_hi, hparts_hi, hb1, ha1, hga_diff]

private lemma tail_w_optionD_stieltjes_eval {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {U T : ℝ} (hU : 10000 ≤ U) (hUT : 7 / 5 * U ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) :
    let aU : ℝ := 7 / 5 * U
    let Aq : ℝ := (Real.log (q : ℝ) - Real.log (2 * Real.pi)) / Real.pi
    let B : ℝ := 1 / Real.pi
    let gL : ℝ → ℝ := fun t => 1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 45 : ℝ) * t ^ 3 / U ^ 4
    let gR : ℝ → ℝ := fun t => U ^ 2 / t ^ 3
    let FL : ℝ → ℝ := fun t =>
      Aq * (Real.log t - (83 / 500 : ℝ) * t ^ 2 / U ^ 2 + (1 / 90 : ℝ) * t ^ 4 / U ^ 4) +
      B * ((Real.log t) ^ 2 / 2 - (83 / 500 : ℝ) * (t ^ 2 / U ^ 2) * (Real.log t - 1 / 2) +
           (1 / 90 : ℝ) * (t ^ 4 / U ^ 4) * (Real.log t - 1 / 4)) +
      0.35 * (-1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 135 : ℝ) * t ^ 3 / U ^ 4)
    let FR : ℝ → ℝ := fun t =>
      U ^ 2 * (-Aq / (2 * t ^ 2) - B * (Real.log t + 1 / 2) / (2 * t ^ 2) - 0.35 / (3 * t ^ 3))
    ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (if |ρ.im| ≤ aU then
        (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
       else U ^ 2 / |ρ.im| ^ 3) ≤
      gL 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) + (FL aU - FL 60) +
      gR aU * (0.7 * Real.log ((q : ℝ) * aU) + 13) + (FR T - FR aU) := by
  classical
  intro aU Aq B gL gR FL FR
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hU0 : 0 < U := by linarith
  have h60aU : (60 : ℝ) ≤ aU := by dsimp [aU]; linarith
  have haU0 : 0 < aU := by dsimp [aU]; linarith
  have hT0 : 0 < T := by linarith
  let gL' : ℝ → ℝ := fun t => -1 / t ^ 2 - (83 / 250 : ℝ) / U ^ 2 + (2 / 15 : ℝ) * t ^ 2 / U ^ 4
  let gR' : ℝ → ℝ := fun t => -3 * U ^ 2 / t ^ 4
  have hsplit_sum :
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
        (if |ρ.im| ≤ aU then (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
         else U ^ 2 / |ρ.im| ^ 3) =
      (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im| ∧ |ρ.im| ≤ aU), (analyticOrderNatAt χ.LFunction ρ : ℝ) * gL |ρ.im|) +
      (∑ ρ ∈ Z.filter (fun ρ => aU < |ρ.im| ∧ |ρ.im| ≤ T), (analyticOrderNatAt χ.LFunction ρ : ℝ) * gR |ρ.im|) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Z.filter (fun ρ => 60 < |ρ.im|)) (fun ρ => |ρ.im| ≤ aU)]
    congr 1
    · rw [Finset.filter_filter]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hle := (Finset.mem_filter.mp hρ).2.2
      have hgt := (Finset.mem_filter.mp hρ).2.1
      rw [ite_eq_left hle]
      dsimp [gL]
      have ht0 : |ρ.im| ≠ 0 := by linarith
      field_simp [ht0, hU0.ne']; norm_num; ring
    · have hfilt : (Z.filter (fun ρ => 60 < |ρ.im|)).filter (fun ρ => ¬ |ρ.im| ≤ aU) =
          Z.filter (fun ρ => aU < |ρ.im| ∧ |ρ.im| ≤ T) := by
        ext ρ; simp only [Finset.mem_filter, not_le]
        constructor
        · intro ⟨⟨hρZ, _⟩, hgt⟩; exact ⟨hρZ, hgt, ((hZ ρ).mp hρZ).2.2.1⟩
        · intro ⟨hρZ, hgt, _⟩; exact ⟨⟨hρZ, by linarith⟩, hgt⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hgt := (Finset.mem_filter.mp hρ).2.1
      rw [ite_eq_right (not_le.mpr hgt)]
  have hgL_d : ∀ t ∈ Set.Icc (60 : ℝ) aU, HasDerivAt gL (gL' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht0
    have h2 := ((hasDerivAt_id' t).const_mul (83 / 250 : ℝ)).div_const (U ^ 2)
    have h3 := ((hasDerivAt_pow 3 t).const_mul (2 / 45 : ℝ)).div_const (U ^ 4)
    convert (h1.sub h2).add h3 using 1
    dsimp [gL']; field_simp [ht0, hU0.ne']; ring
  have hgL'_c : ContinuousOn gL' (Set.Icc (60 : ℝ) aU) :=
    ((continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1])).sub
      continuousOn_const).add ((continuousOn_const.mul (continuousOn_pow 2)).div_const _)
  have hgL_nn : ∀ t ∈ Set.Icc (60 : ℝ) aU, 0 ≤ gL t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htu : t ^ 2 ≤ (49 / 25 : ℝ) * U ^ 2 := by
      have : t ≤ 7 / 5 * U := ht.2
      nlinarith
    have h1 : (83 / 250 : ℝ) * t / U ^ 2 ≤ (83 / 250 : ℝ) * (49 / 25 : ℝ) / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
    have h1b : (83 / 250 : ℝ) * (49 / 25 : ℝ) / t ≤ 1 / t :=
      div_le_div_of_nonneg_right (by norm_num) ht0.le
    have h2 : 0 ≤ (2 / 45 : ℝ) * t ^ 3 / U ^ 4 := by positivity
    dsimp [gL]; linarith
  have hgL'_np : ∀ t ∈ Set.Icc (60 : ℝ) aU, gL' t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htu : t ^ 2 ≤ (49 / 25 : ℝ) * U ^ 2 := by
      have : t ≤ 7 / 5 * U := ht.2
      nlinarith
    have h1 : (2 / 15 : ℝ) * t ^ 2 / U ^ 4 ≤ (2 / 15 : ℝ) * (49 / 25 : ℝ) / U ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hU0 2]
    have h2 : (25 / 49 : ℝ) / U ^ 2 ≤ 1 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2' : -1 / t ^ 2 ≤ -(25 / 49 : ℝ) / U ^ 2 := by rw [neg_div, neg_div]; linarith
    dsimp [gL']
    have h3 : -(25 / 49 : ℝ) / U ^ 2 - (83 / 250 : ℝ) / U ^ 2 + (2 / 15 : ℝ) * (49 / 25 : ℝ) / U ^ 2 ≤ 0 := by
      have : -(25 / 49 : ℝ) / U ^ 2 - (83 / 250 : ℝ) / U ^ 2 + (2 / 15 : ℝ) * (49 / 25 : ℝ) / U ^ 2 =
          (-(25 / 49 : ℝ) - 83 / 250 + (2 / 15) * (49 / 25)) / U ^ 2 := by ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith
  have hgR_d : ∀ t ∈ Set.Icc aU T, HasDerivAt gR (gR' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := (hasDerivAt_const t (U ^ 2)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
    convert h1 using 1
    dsimp [gR']; field_simp [ht0]; ring
  have hgR'_c : ContinuousOn gR' (Set.Icc aU T) :=
    continuousOn_const.div (continuousOn_pow 4) fun t ht => pow_ne_zero 4 (by linarith [ht.1])
  have hgR_nn : ∀ t ∈ Set.Icc aU T, 0 ≤ gR t := fun t ht => by
    dsimp [gR]
    have : 0 < t := by linarith [ht.1]
    positivity
  have hgR'_np : ∀ t ∈ Set.Icc aU T, gR' t ≤ 0 := fun t ht => by
    dsimp [gR']; have : 0 < t := by linarith [ht.1]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg U]) (by positivity)
  have hB1 := (stieltjes_nCount_bounds χ hχ (by norm_num) h60aU hUT Z hZ hgL_d hgL'_c hgL_nn hgL'_np).2
  have hB2 := (stieltjes_nCount_bounds χ hχ (by linarith) hUT le_rfl Z hZ hgR_d hgR'_c hgR_nn hgR'_np).2
  have hFL_int : (∫ t in (60 : ℝ)..aU, gL t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t)) =
      FL aU - FL 60 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := FL) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le h60aU] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hd1 : HasDerivAt (fun r : ℝ => Real.log r - (83 / 500 : ℝ) * r ^ 2 / U ^ 2 + (1 / 90 : ℝ) * r ^ 4 / U ^ 4)
          (gL t) t := by
        have ha := ((hasDerivAt_pow 2 t).const_mul (83 / 500 : ℝ)).div_const (U ^ 2)
        have hb := ((hasDerivAt_pow 4 t).const_mul (1 / 90 : ℝ)).div_const (U ^ 4)
        convert (hlogt.sub ha).add hb using 1
        dsimp [gL]; field_simp [ht0.ne', hU0.ne']; ring
      have hd2 : HasDerivAt (fun r : ℝ => (Real.log r) ^ 2 / 2 - (83 / 500 : ℝ) * (r ^ 2 / U ^ 2) * (Real.log r - 1 / 2) +
          (1 / 90 : ℝ) * (r ^ 4 / U ^ 4) * (Real.log r - 1 / 4)) (gL t * Real.log t) t := by
        have ha := ((hlogt.pow 2).div_const 2)
        have hb := (((hasDerivAt_pow 2 t).div_const (U ^ 2)).const_mul (83 / 500 : ℝ)).mul (hlogt.sub_const (1 / 2 : ℝ))
        have hc := (((hasDerivAt_pow 4 t).div_const (U ^ 4)).const_mul (1 / 90 : ℝ)).mul (hlogt.sub_const (1 / 4 : ℝ))
        convert (ha.sub hb).add hc using 1
        dsimp [gL]; field_simp [ht0.ne', hU0.ne']; ring
      have hd3 : HasDerivAt (fun r : ℝ => -1 / r - (83 / 250 : ℝ) * r / U ^ 2 + (2 / 135 : ℝ) * r ^ 3 / U ^ 4)
          (gL t / t) t := by
        have ha := (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id' t) ht0.ne'
        have hb := ((hasDerivAt_id' t).const_mul (83 / 250 : ℝ)).div_const (U ^ 2)
        have hc := ((hasDerivAt_pow 3 t).const_mul (2 / 135 : ℝ)).div_const (U ^ 4)
        convert (ha.sub hb).add hc using 1
        dsimp [gL]; field_simp [ht0.ne', hU0.ne']; ring
      have htot := ((hd1.const_mul Aq).add (hd2.const_mul B)).add (hd3.const_mul (0.35 : ℝ))
      convert htot using 1
      have hlogq : Real.log ((q : ℝ) * t) = Real.log (q : ℝ) + Real.log t := Real.log_mul hq0.ne' ht0.ne'
      rw [hlogq]; dsimp [Aq, B]; ring
    · have hc1 : ContinuousOn gL (Set.Icc 60 aU) := fun t ht => (hgL_d t ht).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) (Set.Icc 60 aU) :=
        (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).log fun t ht => by
          change (q : ℝ) * t ≠ 0
          have ht0 : 0 < t := by linarith only [ht.1]
          positivity).sub continuousOn_const)).add
          (continuousOn_const.div continuousOn_id fun t ht => by linarith only [ht.1])
      exact (hc1.mul hc2).intervalIntegrable_of_Icc h60aU
  have hFR_int : (∫ t in aU..T, gR t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t)) =
      FR T - FR aU := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := FR) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hUT] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hd1 := (hasDerivAt_const t (-Aq)).div ((hasDerivAt_pow 2 t).const_mul 2) (by positivity)
      have hd2 := ((hlogt.add_const (1 / 2 : ℝ)).const_mul B).div ((hasDerivAt_pow 2 t).const_mul 2) (by positivity)
      have hd3 := (hasDerivAt_const t (0.35 : ℝ)).div ((hasDerivAt_pow 3 t).const_mul 3) (by positivity)
      have htot := ((hd1.sub hd2).sub hd3).const_mul (U ^ 2)
      convert htot using 1
      have hlogq : Real.log ((q : ℝ) * t) = Real.log (q : ℝ) + Real.log t := Real.log_mul hq0.ne' ht0.ne'
      rw [hlogq]; dsimp [gR, Aq, B]; field_simp [ht0.ne']; ring
    · have hc1 : ContinuousOn gR (Set.Icc aU T) := fun t ht => (hgR_d t ht).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) + 0.35 / t) (Set.Icc aU T) :=
        (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).log fun t ht => by
          change (q : ℝ) * t ≠ 0
          have ht0 : 0 < t := by linarith only [haU0, ht.1]
          positivity).sub continuousOn_const)).add
          (continuousOn_const.div continuousOn_id fun t ht => by linarith only [haU0, ht.1])
      exact (hc1.mul hc2).intervalIntegrable_of_Icc hUT
  rw [hsplit_sum]
  rw [hFL_int] at hB1
  rw [hFR_int] at hB2
  linarith only [hB1, hB2]

private lemma tail_w_upper_optionD_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {U T : ℝ} (hU : 10000 ≤ U) (hUT : 7 / 5 * U ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) :
    ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (if |ρ.im| ≤ 7 / 5 * U then
        (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
       else U ^ 2 / |ρ.im| ^ 3) ≤
      (1 / (2 * Real.pi)) * (Real.log U) ^ 2 + (1 / Real.pi) * Real.log (q : ℝ) * Real.log U -
        0.4865 * Real.log U - 1.1930 * Real.log (q : ℝ) - 0.0760 := by
  classical
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hU0 : 0 < U := by linarith
  set aU : ℝ := 7 / 5 * U
  have h60aU : (60 : ℝ) ≤ aU := by dsimp [aU]; linarith
  have haU0 : 0 < aU := by dsimp [aU]; linarith
  have hT0 : 0 < T := by linarith
  set K0 : ℝ := Real.log (2 * Real.pi)
  set Q : ℝ := Real.log (q : ℝ)
  set L : ℝ := Real.log U
  set Aq : ℝ := (Q - K0) / Real.pi
  set B : ℝ := 1 / Real.pi
  let gL : ℝ → ℝ := fun t => 1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 45 : ℝ) * t ^ 3 / U ^ 4
  let gR : ℝ → ℝ := fun t => U ^ 2 / t ^ 3
  let FL : ℝ → ℝ := fun t =>
    Aq * (Real.log t - (83 / 500 : ℝ) * t ^ 2 / U ^ 2 + (1 / 90 : ℝ) * t ^ 4 / U ^ 4) +
    B * ((Real.log t) ^ 2 / 2 - (83 / 500 : ℝ) * (t ^ 2 / U ^ 2) * (Real.log t - 1 / 2) +
         (1 / 90 : ℝ) * (t ^ 4 / U ^ 4) * (Real.log t - 1 / 4)) +
    0.35 * (-1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 135 : ℝ) * t ^ 3 / U ^ 4)
  let FR : ℝ → ℝ := fun t =>
    U ^ 2 * (-Aq / (2 * t ^ 2) - B * (Real.log t + 1 / 2) / (2 * t ^ 2) - 0.35 / (3 * t ^ 3))
  have hst :
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
        (if |ρ.im| ≤ aU then
          (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
         else U ^ 2 / |ρ.im| ^ 3) ≤
      gL 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) + (FL aU - FL 60) +
      gR aU * (0.7 * Real.log ((q : ℝ) * aU) + 13) + (FR T - FR aU) :=
    tail_w_optionD_stieltjes_eval χ hχ hU hUT Z hZ
  have hQ_nn : 0 ≤ Q := Real.log_nonneg hq1
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hK0_bnds : (1.8377 : ℝ) ≤ K0 ∧ K0 ≤ 1.8380 := by
    obtain ⟨h1, h2⟩ := log_two_pi_e_bounds
    have heq : Real.log (2 * Real.pi * Real.exp 1) = K0 + 1 := by
      dsimp [K0]; rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    constructor <;> linarith
  have hlog60_bnds : (4.094337 : ℝ) ≤ Real.log 60 ∧ Real.log 60 ≤ 4.094352 := by
    have h := logLo_le_log_le_logHi (n := 60) (by norm_num)
    have hlo : 4094337 ≤ logLo 60 := by decide +kernel
    have hhi : logHi 60 ≤ 4094352 := by decide +kernel
    have h1 : (4094337 : ℝ) ≤ (logLo 60 : ℝ) := by exact_mod_cast hlo
    have h2 : (logHi 60 : ℝ) ≤ 4094352 := by exact_mod_cast hhi
    push_cast at h
    constructor <;> linarith
  have hlog75_bnds : (0.336463 : ℝ) ≤ Real.log (7 / 5) ∧ Real.log (7 / 5) ≤ 0.336479 := by
    have h7 := logLo_le_log_le_logHi (n := 7) (by norm_num)
    have h5 := logLo_le_log_le_logHi (n := 5) (by norm_num)
    have h7l : 1945906 ≤ logLo 7 := by decide +kernel
    have h7h : logHi 7 ≤ 1945915 := by decide +kernel
    have h5l : 1609436 ≤ logLo 5 := by decide +kernel
    have h5h : logHi 5 ≤ 1609443 := by decide +kernel
    have h7lr : (1945906 : ℝ) ≤ (logLo 7 : ℝ) := by exact_mod_cast h7l
    have h7hr : (logHi 7 : ℝ) ≤ 1945915 := by exact_mod_cast h7h
    have h5lr : (1609436 : ℝ) ≤ (logLo 5 : ℝ) := by exact_mod_cast h5l
    have h5hr : (logHi 5 : ℝ) ≤ 1609443 := by exact_mod_cast h5h
    rw [Real.log_div (by norm_num) (by norm_num)]
    push_cast at h7 h5
    constructor <;> linarith
  have hlog10000_hi : Real.log 10000 ≤ 9.2104 := by
    have h := (logLo_le_log_le_logHi (n := 10000) (by norm_num)).2
    have hhi : logHi 10000 ≤ 9210354 := by decide +kernel
    have hr : (logHi 10000 : ℝ) ≤ 9210354 := by exact_mod_cast hhi
    push_cast at h; linarith
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hFR_T_np : FR T ≤ 0 := by
    dsimp [FR]
    have hlogT : Real.log 60 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have hpos : 0 ≤ Aq + B * (Real.log T + 1 / 2) := by
      have : Aq + B * (Real.log T + 1 / 2) = (Q + Real.log T - K0 + 1 / 2) / Real.pi := by dsimp [Aq, B]; ring
      rw [this]; exact div_nonneg (by linarith [hQ_nn, hlogT, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos.le
    have hneg : -Aq / (2 * T ^ 2) - B * (Real.log T + 1 / 2) / (2 * T ^ 2) - 0.35 / (3 * T ^ 3) ≤ 0 := by
      have : -Aq / (2 * T ^ 2) - B * (Real.log T + 1 / 2) / (2 * T ^ 2) =
          -(Aq + B * (Real.log T + 1 / 2)) / (2 * T ^ 2) := by ring
      rw [this]
      have h1 : -(Aq + B * (Real.log T + 1 / 2)) / (2 * T ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ 0.35 / (3 * T ^ 3) := by positivity
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  have hbd1 : gL 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) ≤ (1 / 60 : ℝ) * (0.7 * Q + 0.7 * Real.log 60 + 13) := by
    have hlogq60 : Real.log ((q : ℝ) * 60) = Q + Real.log 60 := Real.log_mul hq0.ne' (by norm_num)
    rw [hlogq60]
    have hgL60 : gL 60 ≤ 1 / 60 := by
      dsimp [gL]
      have h1 : (2 / 45 : ℝ) * (60 : ℝ) ^ 3 / U ^ 4 ≤ (83 / 250 : ℝ) * 60 / U ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hU2 : (10000 : ℝ) ^ 2 ≤ U ^ 2 := by nlinarith only [hU]
        have hU2p : (0 : ℝ) < U ^ 2 := pow_pos hU0 2
        nlinarith only [hU2, hU2p]
      linarith only [h1]
    have hpos : 0 ≤ 0.7 * (Q + Real.log 60) + 13 := by linarith only [hQ_nn, hlog60_bnds.1]
    have hmul := mul_le_mul_of_nonneg_right hgL60 hpos
    linarith only [hmul]
  have hbd2 : gR aU * (0.7 * Real.log ((q : ℝ) * aU) + 13) ≤ 0.00003 * Q + 0.0008 := by
    have hgRaU : gR aU = (125 / 343 : ℝ) / U := by dsimp [gR, aU]; field_simp [hU0.ne']; ring
    rw [hgRaU, Real.log_mul hq0.ne' haU0.ne']
    have hlogaU : Real.log aU ≤ aU / 10000 + 8.2104 := by
      have h1 : Real.log aU = Real.log (aU / 10000) + Real.log 10000 := by
        rw [Real.log_div haU0.ne' (by norm_num)]; ring
      have h2 : Real.log (aU / 10000) ≤ aU / 10000 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      linarith only [h1, h2, hlog10000_hi]
    have hq_part : (125 / 343 : ℝ) / U * (0.7 * Q) ≤ 0.00003 * Q := by
      have h1 : (125 / 343 : ℝ) / U * 0.7 ≤ (125 / 343 : ℝ) / 10000 * 0.7 := by gcongr
      have h2 : (125 / 343 : ℝ) / U * 0.7 ≤ 0.00003 := by linarith only [h1]
      have h3 : (125 / 343 : ℝ) / U * (0.7 * Q) = ((125 / 343 : ℝ) / U * 0.7) * Q := by ring
      rw [h3]; exact mul_le_mul_of_nonneg_right h2 hQ_nn
    have hc_part : (125 / 343 : ℝ) / U * (0.7 * Real.log aU + 13) ≤ 0.0008 := by
      have h1 : 0.7 * Real.log aU + 13 ≤ 0.7 * (7 / 5 * U / 10000) + 18.74728 := by
        have haU_eq : aU = 7 / 5 * U := rfl
        linarith only [hlogaU, haU_eq]
      have h2 : (125 / 343 : ℝ) / U * (0.7 * Real.log aU + 13) ≤
          (125 / 343 : ℝ) / U * (0.7 * (7 / 5 * U / 10000) + 18.74728) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (125 / 343 : ℝ) / U * (0.7 * (7 / 5 * U / 10000) + 18.74728) =
          (125 / 343 : ℝ) * (0.7 * 7 / 50000) + (125 / 343 : ℝ) * 18.74728 / U := by
        field_simp [hU0.ne']; ring
      have h4 : (125 / 343 : ℝ) * 18.74728 / U ≤ (125 / 343 : ℝ) * 18.74728 / 10000 := by gcongr
      linarith only [h2, h3, h4]
    have hsplit : (125 / 343 : ℝ) / U * (0.7 * (Q + Real.log aU) + 13) =
        (125 / 343 : ℝ) / U * (0.7 * Q) + (125 / 343 : ℝ) / U * (0.7 * Real.log aU + 13) := by ring
    linarith only [hsplit, hq_part, hc_part]
  have hFL60_lb : -FL 60 ≤ -Aq * Real.log 60 - B * ((Real.log 60) ^ 2 / 2) + 0.35 / 60 + 0.000003 * Q + 0.00001 := by
    have h60_pos1 : 0 ≤ Aq + B * (Real.log 60 - 1 / 2) := by
      have : Aq + B * (Real.log 60 - 1 / 2) = (Q + Real.log 60 - K0 - 1 / 2) / Real.pi := by dsimp [Aq, B]; ring
      rw [this]; exact div_nonneg (by linarith only [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos.le
    have h60_pos2 : 0 ≤ Aq + B * (Real.log 60 - 1 / 4) := by
      have : Aq + B * (Real.log 60 - 1 / 4) = (Q + Real.log 60 - K0 - 1 / 4) / Real.pi := by dsimp [Aq, B]; ring
      rw [this]; exact div_nonneg (by linarith only [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos.le
    have h1 : (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 * (Aq + B * (Real.log 60 - 1 / 2)) ≤ 0.000003 * Q + 0.000008 := by
      have hu2 : (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 ≤ (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / 10000 ^ 2 := by gcongr
      have hu2' : (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 ≤ 0.000006 := by linarith only [hu2]
      have hab : Aq + B * (Real.log 60 - 1 / 2) ≤ (Q + 2) / 3 := by
        have : Aq + B * (Real.log 60 - 1 / 2) = (Q + Real.log 60 - K0 - 1 / 2) / Real.pi := by dsimp [Aq, B]; ring
        rw [this]
        calc (Q + Real.log 60 - K0 - 1 / 2) / Real.pi ≤ (Q + 2) / Real.pi :=
              div_le_div_of_nonneg_right (by linarith only [hlog60_bnds.2, hK0_bnds.1]) Real.pi_pos.le
          _ ≤ (Q + 2) / 3 := div_le_div_of_nonneg_left (by linarith only [hQ_nn]) (by norm_num) (by linarith only [hpi_lo])
      have hmul := mul_le_mul hu2' hab h60_pos1 (by norm_num)
      linarith only [hmul, hQ_nn]
    have h2 : 0 ≤ (1 / 90 : ℝ) * (60 : ℝ) ^ 4 / U ^ 4 * (Aq + B * (Real.log 60 - 1 / 4)) := by positivity
    have h3 : 0.35 * ((83 / 250 : ℝ) * 60 / U ^ 2) ≤ 0.000002 := by
      have h3' : (83 / 250 : ℝ) * 60 / U ^ 2 ≤ (83 / 250 : ℝ) * 60 / 10000 ^ 2 := by gcongr
      linarith only [h3']
    have h4 : 0 ≤ 0.35 * ((2 / 135 : ℝ) * (60 : ℝ) ^ 3 / U ^ 4) := by positivity
    have halg : -FL 60 = -Aq * Real.log 60 - B * ((Real.log 60) ^ 2 / 2) + 0.35 / 60 +
        (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 * (Aq + B * (Real.log 60 - 1 / 2)) -
        (1 / 90 : ℝ) * (60 : ℝ) ^ 4 / U ^ 4 * (Aq + B * (Real.log 60 - 1 / 4)) +
        0.35 * ((83 / 250 : ℝ) * 60 / U ^ 2) - 0.35 * ((2 / 135 : ℝ) * (60 : ℝ) ^ 3 / U ^ 4) := by
      dsimp [FL]; ring
    linarith only [halg, h1, h2, h3, h4]
  have hF_aU_ub : FL aU - FR aU ≤
      Aq * Real.log aU + B * ((Real.log aU) ^ 2 / 2) +
      (-151999 / 5512500 : ℝ) * (Aq + B * Real.log aU) + (770537 / 2756250 : ℝ) * B := by
    have hr1 : aU ^ 2 / U ^ 2 = (7 / 5 : ℝ) ^ 2 := by dsimp [aU]; field_simp [hU0.ne']
    have hr2 : aU ^ 4 / U ^ 4 = (7 / 5 : ℝ) ^ 4 := by dsimp [aU]; field_simp [hU0.ne']
    have hr3 : aU / U ^ 2 = (7 / 5 : ℝ) / U := by dsimp [aU]; field_simp [hU0.ne']
    have hr4 : aU ^ 3 / U ^ 4 = (7 / 5 : ℝ) ^ 3 / U := by dsimp [aU]; field_simp [hU0.ne']
    have hr5 : U ^ 2 / (2 * aU ^ 2) = 1 / (2 * (7 / 5 : ℝ) ^ 2) := by dsimp [aU]; field_simp [hU0.ne']
    have hr6 : U ^ 2 / (3 * aU ^ 3) = 1 / (3 * (7 / 5 : ℝ) ^ 3) / U := by dsimp [aU]; field_simp [hU0.ne']
    have hr7 : 1 / aU = (1 / (7 / 5 : ℝ)) / U := by dsimp [aU]; field_simp [hU0.ne']
    have hFL_simp : FL aU =
        Aq * (Real.log aU - (83 / 500 : ℝ) * (7 / 5) ^ 2 + (1 / 90 : ℝ) * (7 / 5) ^ 4) +
        B * ((Real.log aU) ^ 2 / 2 - (83 / 500 : ℝ) * (7 / 5) ^ 2 * (Real.log aU - 1 / 2) +
             (1 / 90 : ℝ) * (7 / 5) ^ 4 * (Real.log aU - 1 / 4)) +
        0.35 * (-(1 / (7 / 5 : ℝ)) / U - (83 / 250 : ℝ) * ((7 / 5 : ℝ) / U) + (2 / 135 : ℝ) * ((7 / 5 : ℝ) ^ 3 / U)) := by
      dsimp only [FL]
      rw [mul_div_assoc (83 / 500 : ℝ), mul_div_assoc (1 / 90 : ℝ), hr1, hr2,
        mul_div_assoc (83 / 250 : ℝ), mul_div_assoc (2 / 135 : ℝ), hr3, hr4,
        show -1 / aU = -(1 / aU) by ring, hr7]
      ring
    have hFR_simp : FR aU =
        -Aq * (1 / (2 * (7 / 5 : ℝ) ^ 2)) - B * (Real.log aU + 1 / 2) * (1 / (2 * (7 / 5 : ℝ) ^ 2)) -
        0.35 * (1 / (3 * (7 / 5 : ℝ) ^ 3) / U) := by
      dsimp only [FR]
      rw [mul_sub, mul_sub, show U ^ 2 * (-Aq / (2 * aU ^ 2)) = -Aq * (U ^ 2 / (2 * aU ^ 2)) by ring,
        show U ^ 2 * (B * (Real.log aU + 1 / 2) / (2 * aU ^ 2)) = B * (Real.log aU + 1 / 2) * (U ^ 2 / (2 * aU ^ 2)) by ring,
        show U ^ 2 * (0.35 / (3 * aU ^ 3)) = 0.35 * (U ^ 2 / (3 * aU ^ 3)) by ring, hr5, hr6]
    have halg : FL aU - FR aU =
        Aq * Real.log aU + B * ((Real.log aU) ^ 2 / 2) +
        (-151999 / 5512500 : ℝ) * (Aq + B * Real.log aU) + (770537 / 2756250 : ℝ) * B +
        (-0.35 * (1 / (7 / 5) + (83 / 250) * (7 / 5) - (2 / 135) * (7 / 5) ^ 3 - 1 / (3 * (7 / 5) ^ 3))) / U := by
      rw [hFL_simp, hFR_simp]; ring
    rw [halg]
    have hneg : (-0.35 * (1 / (7 / 5 : ℝ) + (83 / 250) * (7 / 5) - (2 / 135) * (7 / 5) ^ 3 - 1 / (3 * (7 / 5) ^ 3))) / U ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) hU0.le
    linarith only [hneg]
  have hlogaU_eq : Real.log aU = L + Real.log (7 / 5) := by
    dsimp [aU, L]; rw [Real.log_mul (by norm_num) hU0.ne', add_comm]
  rw [hlogaU_eq] at hF_aU_ub
  set la : ℝ := Real.log (7 / 5)
  set l60 : ℝ := Real.log 60
  set Sc : ℝ := -151999 / 5512500
  set S0 : ℝ := 770537 / 2756250
  have hcomb :
      (1 / 60 : ℝ) * (0.7 * Q + 0.7 * l60 + 13) + (0.00003 * Q + 0.0008) +
      (Aq * (L + la) + B * ((L + la) ^ 2 / 2) + Sc * (Aq + B * (L + la)) + S0 * B) +
      (-Aq * l60 - B * (l60 ^ 2 / 2) + 0.35 / 60 + 0.000003 * Q + 0.00001) =
      (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Q * L +
      ((la - K0 + Sc) / Real.pi) * L +
      ((la - l60 + Sc) / Real.pi + 0.7 / 60 + 0.000033) * Q +
      ((la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0) / Real.pi +
        0.35 / 60 + (0.7 * l60 + 13) / 60 + 0.00081) := by
    dsimp [Aq, B]; ring
  have hcoefL : (la - K0 + Sc) / Real.pi ≤ -0.4865 := by
    have hnum : la - K0 + Sc ≤ 0.336479 - 1.8377 + Sc := by linarith only [hlog75_bnds.2, hK0_bnds.1]
    have hnum_neg : 0.336479 - 1.8377 + Sc ≤ 0 := by dsimp [Sc]; norm_num
    have h1 : (la - K0 + Sc) / Real.pi ≤ (0.336479 - 1.8377 + Sc) / Real.pi :=
      div_le_div_of_nonneg_right hnum Real.pi_pos.le
    have h2 : (0.336479 - 1.8377 + Sc) / Real.pi ≤ (0.336479 - 1.8377 + Sc) / 3.1416 := by
      have ha1 : (0.336479 - 1.8377 + Sc) / Real.pi = (1 / Real.pi) * (0.336479 - 1.8377 + Sc) := by ring
      have ha2 : (0.336479 - 1.8377 + Sc) / 3.1416 = (1 / 3.1416) * (0.336479 - 1.8377 + Sc) := by ring
      nlinarith only [hinv_pi_lo, hnum_neg, ha1, ha2]
    dsimp [Sc] at h2 ⊢; linarith only [h1, h2]
  have hcoefQ : (la - l60 + Sc) / Real.pi + 0.7 / 60 + 0.000033 ≤ -1.1930 := by
    have hnum : la - l60 + Sc ≤ 0.336479 - 4.094337 + Sc := by linarith only [hlog75_bnds.2, hlog60_bnds.1]
    have hnum_neg : 0.336479 - 4.094337 + Sc ≤ 0 := by dsimp [Sc]; norm_num
    have h1 : (la - l60 + Sc) / Real.pi ≤ (0.336479 - 4.094337 + Sc) / Real.pi :=
      div_le_div_of_nonneg_right hnum Real.pi_pos.le
    have h2 : (0.336479 - 4.094337 + Sc) / Real.pi ≤ (0.336479 - 4.094337 + Sc) / 3.1416 := by
      have ha1 : (0.336479 - 4.094337 + Sc) / Real.pi = (1 / Real.pi) * (0.336479 - 4.094337 + Sc) := by ring
      have ha2 : (0.336479 - 4.094337 + Sc) / 3.1416 = (1 / 3.1416) * (0.336479 - 4.094337 + Sc) := by ring
      nlinarith only [hinv_pi_lo, hnum_neg, ha1, ha2]
    dsimp [Sc] at h2 ⊢; linarith only [h1, h2]
  have hcoef0 : (la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0) / Real.pi +
      0.35 / 60 + (0.7 * l60 + 13) / 60 + 0.00081 ≤ -0.0760 := by
    have hla2 : la ^ 2 ≤ 0.336479 ^ 2 := by nlinarith only [hlog75_bnds.1, hlog75_bnds.2]
    have hl602 : 4.094337 ^ 2 ≤ l60 ^ 2 := by nlinarith only [hlog60_bnds.1]
    have hKmul : K0 * (l60 - la) ≤ 1.8380 * (4.094352 - 0.336463) := by
      nlinarith only [hK0_bnds.1, hK0_bnds.2, hlog60_bnds.1, hlog60_bnds.2, hlog75_bnds.1, hlog75_bnds.2]
    have hSmul : (-Sc) * (K0 - la) ≤ (-Sc) * (1.8380 - 0.336463) := by
      have hSc_nn : 0 ≤ -Sc := by dsimp [Sc]; norm_num
      nlinarith only [hSc_nn, hK0_bnds.2, hlog75_bnds.1]
    have hnum : la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0 ≤ -1.097 := by
      dsimp [Sc, S0] at hSmul ⊢; linarith only [hla2, hl602, hKmul, hSmul]
    have hdiv : (la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0) / Real.pi ≤ -1.097 / 3.1416 := by
      calc _ ≤ (-1.097 : ℝ) / Real.pi := div_le_div_of_nonneg_right hnum Real.pi_pos.le
        _ ≤ (-1.097 : ℝ) / 3.1416 := by
          have ha1 : (-1.097 : ℝ) / Real.pi = (1 / Real.pi) * (-1.097) := by ring
          have ha2 : (-1.097 : ℝ) / 3.1416 = (1 / 3.1416) * (-1.097) := by ring
          nlinarith only [hinv_pi_lo, ha1, ha2]
    linarith only [hdiv, hlog60_bnds.2]
  have hL_term : ((la - K0 + Sc) / Real.pi) * L ≤ -0.4865 * L := mul_le_mul_of_nonneg_right hcoefL hL_nn
  have hQ_term : ((la - l60 + Sc) / Real.pi + 0.7 / 60 + 0.000033) * Q ≤ -1.1930 * Q := mul_le_mul_of_nonneg_right hcoefQ hQ_nn
  linarith only [hst, hFR_T_np, hbd1, hbd2, hFL60_lb, hF_aU_ub, hcomb, hL_term, hQ_term, hcoef0]

private lemma tail_H_one_pole_lb {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 10 ^ 12 ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0)
    {a at_lo : ℝ} (ha0 : 0 < a) (ha50 : a ≤ 50)
    (hat_lo : at_lo ≤ Real.arctan (a / 60)) (hat_pos : 1 / 10 ^ 8 ≤ at_lo) :
    let h60 := a / (a ^ 2 + 3600)
    ((at_lo - 1 / 10 ^ 9) / 3.1416 - 0.7 * h60) * Real.log (q : ℝ) +
    (-h60 * (0.7 * 4.094352 + 13) + ((4.094337 - 1.8380) / 3.1416) * (at_lo - 1 / 10 ^ 9) +
      (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) - 0.35 * a / 7200) ≤
    ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * (a / (a ^ 2 + |ρ.im| ^ 2)) := by
  classical
  intro h60
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have h60T : (60 : ℝ) ≤ T := by linarith
  set Q : ℝ := Real.log (q : ℝ)
  set K0 : ℝ := Real.log (2 * Real.pi)
  have hQ_nn : 0 ≤ Q := Real.log_nonneg hq1
  have hK0_bnds : (1.8377 : ℝ) ≤ K0 ∧ K0 ≤ 1.8380 := by
    obtain ⟨h1, h2⟩ := log_two_pi_e_bounds
    have heq : Real.log (2 * Real.pi * Real.exp 1) = K0 + 1 := by
      dsimp [K0]; rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    constructor <;> linarith
  have hlog60_bnds : (4.094337 : ℝ) ≤ Real.log 60 ∧ Real.log 60 ≤ 4.094352 := by
    have h := logLo_le_log_le_logHi (n := 60) (by norm_num)
    have hlo : 4094337 ≤ logLo 60 := by decide +kernel
    have hhi : logHi 60 ≤ 4094352 := by decide +kernel
    have h1 : (4094337 : ℝ) ≤ (logLo 60 : ℝ) := by exact_mod_cast hlo
    have h2 : (logHi 60 : ℝ) ≤ 4094352 := by exact_mod_cast hhi
    push_cast at h
    constructor <;> linarith
  have hpi_hi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  have harctan_le : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := by
    intro x hx
    have hm : MonotoneOn (fun t : ℝ => t - Real.arctan t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (fun t _ => ((hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt)
        fun t _ => ?_
      have hder : HasDerivAt (fun r : ℝ => r - Real.arctan r) (1 - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
      rw [hder.deriv]
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have : 1 - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) := by field_simp [hpos.ne']; ring
      rw [this]; positivity
    have h0 := hm Set.self_mem_Ici hx hx
    simp at h0; linarith
  have hflt_eq : Z.filter (fun ρ => 60 < |ρ.im| ∧ |ρ.im| ≤ T) = Z.filter (fun ρ => 60 < |ρ.im|) := by
    ext ρ; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, ((hZ ρ).mp h1).2.2.1⟩⟩
  let g : ℝ → ℝ := fun t => a / (a ^ 2 + t ^ 2)
  let g' : ℝ → ℝ := fun t => -2 * a * t / (a ^ 2 + t ^ 2) ^ 2
  have hg_d : ∀ t ∈ Set.Icc (60 : ℝ) T, HasDerivAt g (g' t) t := by
    intro t ht
    have hden : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hd := (hasDerivAt_const t a).div ((hasDerivAt_const t (a ^ 2)).add (hasDerivAt_pow 2 t)) hden
    exact hd.congr_deriv (by dsimp [g']; field_simp [hden]; ring)
  have hg'_c : ContinuousOn g' (Set.Icc (60 : ℝ) T) :=
    (continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.add (continuousOn_pow 2)).pow 2) fun t ht => by
        change (a ^ 2 + t ^ 2) ^ 2 ≠ 0; positivity
  have hgnn : ∀ t ∈ Set.Icc (60 : ℝ) T, 0 ≤ g t := fun t _ => by dsimp [g]; positivity
  have hg'np : ∀ t ∈ Set.Icc (60 : ℝ) T, g' t ≤ 0 := fun t ht => by
    dsimp [g']; have : 0 < t := by linarith [ht.1]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hlb := (stieltjes_nCount_bounds χ hχ (by norm_num) h60T le_rfl Z hZ hg_d hg'_c hgnn hg'np).1
  rw [hflt_eq] at hlb
  set Cq : ℝ := (Q + Real.log 60 - K0) / Real.pi
  have hCq_pos : 0 < Cq := div_pos (by linarith [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos
  set c_log : ℝ := 3600 * a / (a ^ 2 + 3600)
  have hclog_nn : 0 ≤ c_log := by dsimp [c_log]; positivity
  let lowFn : ℝ → ℝ := fun t =>
    Cq * g t + (c_log / Real.pi) * (Real.log (t / 60) / t ^ 2) - 0.35 * a / t ^ 3
  have hpt_le : ∀ t ∈ Set.Icc (60 : ℝ) T,
      lowFn t ≤ g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog_split : (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) =
        Cq + (1 / Real.pi) * Real.log (t / 60) := by
      have h1 : Real.log ((q : ℝ) * t) = Q + Real.log 60 + Real.log (t / 60) := by
        rw [Real.log_mul hq0.ne' ht0.ne', Real.log_div ht0.ne' (by norm_num)]; ring
      rw [h1]; dsimp [Cq, K0]; ring
    rw [hlog_split]
    have hlog_nn : 0 ≤ Real.log (t / 60) := Real.log_nonneg (by rw [one_le_div (by norm_num)]; exact ht.1)
    have h_g_lb : c_log / t ^ 2 ≤ g t := by
      dsimp [c_log, g]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have ht2 : (3600 : ℝ) ≤ t ^ 2 := by nlinarith only [ht.1]
      have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha0.le 3
      nlinarith only [ht2, ha3]
    have h_g_ub : g t ≤ a / t ^ 2 := by
      dsimp [g]; exact div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith [sq_nonneg a])
    have h1 : (c_log / Real.pi) * (Real.log (t / 60) / t ^ 2) ≤ g t * ((1 / Real.pi) * Real.log (t / 60)) := by
      have : (c_log / Real.pi) * (Real.log (t / 60) / t ^ 2) = (c_log / t ^ 2) * ((1 / Real.pi) * Real.log (t / 60)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_g_lb (by positivity)
    have h2 : g t * (0.35 / t) ≤ 0.35 * a / t ^ 3 := by
      calc g t * (0.35 / t) ≤ (a / t ^ 2) * (0.35 / t) := mul_le_mul_of_nonneg_right h_g_ub (by positivity)
        _ = 0.35 * a / t ^ 3 := by ring
    dsimp [lowFn]; linarith
  have hlow_cont : ContinuousOn lowFn (Set.Icc 60 T) := by
    have hc1 : ContinuousOn g (Set.Icc 60 T) := fun t ht => (hg_d t ht).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => Real.log (t / 60) / t ^ 2) (Set.Icc 60 T) :=
      ((continuousOn_id.div_const 60).log fun t ht => by
        change t / 60 ≠ 0; linarith [ht.1]).div (continuousOn_pow 2)
        fun t ht => pow_ne_zero 2 (by linarith [ht.1])
    have hc3 : ContinuousOn (fun t : ℝ => 0.35 * a / t ^ 3) (Set.Icc 60 T) :=
      continuousOn_const.div (continuousOn_pow 3) fun t ht => pow_ne_zero 3 (by linarith [ht.1])
    exact ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).sub hc3
  have hrhs_cont : ContinuousOn (fun t : ℝ => g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t)) (Set.Icc 60 T) := by
    have hc1 : ContinuousOn g (Set.Icc 60 T) := fun t ht => (hg_d t ht).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) (Set.Icc 60 T) :=
      (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).log fun t ht => by
        change (q : ℝ) * t ≠ 0
        have ht0 : 0 < t := by linarith only [ht.1]
        positivity).sub continuousOn_const)).sub
        (continuousOn_const.div continuousOn_id fun t ht => by linarith only [ht.1])
    exact hc1.mul hc2
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) h60T
    (hlow_cont.intervalIntegrable_of_Icc h60T) (hrhs_cont.intervalIntegrable_of_Icc h60T) hpt_le
  let Flow : ℝ → ℝ := fun t =>
    Cq * (-Real.arctan (a / t)) + (c_log / Real.pi) * (-(1 + Real.log (t / 60)) / t) + 0.35 * a / (2 * t ^ 2)
  have hFlow_int : (∫ t in (60 : ℝ)..T, lowFn t) = Flow T - Flow 60 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Flow) (fun t ht => ?_) (hlow_cont.intervalIntegrable_of_Icc h60T)
    rw [Set.uIcc_of_le h60T] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hd_at : HasDerivAt (fun r : ℝ => -Real.arctan (a / r)) (a / (a ^ 2 + t ^ 2)) t := by
      have h1 : HasDerivAt (fun r : ℝ => a / r) (-a / t ^ 2) t :=
        ((hasDerivAt_const t a).div (hasDerivAt_id' t) ht0.ne').congr_deriv (by ring)
      have h2 := ((Real.hasDerivAt_arctan (a / t)).comp t h1).neg
      refine h2.congr_deriv ?_
      have hden1 : 1 + (a / t) ^ 2 ≠ 0 := by positivity
      have hden2 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [ht0.ne', hden1, hden2]; ring
    have hd_log : HasDerivAt (fun r : ℝ => -(1 + Real.log (r / 60)) / r) (Real.log (t / 60) / t ^ 2) t := by
      have h1 : HasDerivAt (fun r : ℝ => Real.log (r / 60)) (1 / t) t :=
        (((hasDerivAt_id' t).div_const 60).log (by positivity)).congr_deriv (by field_simp [ht0.ne'])
      have h2 := ((h1.const_add (1 : ℝ)).neg).div (hasDerivAt_id' t) ht0.ne'
      refine h2.congr_deriv ?_
      dsimp only [Pi.neg_apply]
      field_simp [ht0.ne']; ring
    have hd_pow : HasDerivAt (fun r : ℝ => 0.35 * a / (2 * r ^ 2)) (-0.35 * a / t ^ 3) t := by
      have := (hasDerivAt_const t (0.35 * a)).div ((hasDerivAt_pow 2 t).const_mul 2) (by positivity)
      exact this.congr_deriv (by field_simp [ht0.ne']; ring)
    exact (((hd_at.const_mul Cq).add (hd_log.const_mul (c_log / Real.pi))).add hd_pow).congr_deriv
      (by dsimp [lowFn, g]; ring)
  have hFlow_simp : Flow T - Flow 60 =
      Cq * (Real.arctan (a / 60) - Real.arctan (a / T)) +
      (c_log / Real.pi) * (1 / 60 - (1 + Real.log (T / 60)) / T) +
      (0.35 * a / (2 * T ^ 2) - 0.35 * a / 7200) := by
    dsimp [Flow]; rw [show (60 : ℝ) / 60 = 1 by norm_num, Real.log_one]; ring
  have hterm1 : ((at_lo - 1 / 10 ^ 9) / 3.1416) * (Q + 4.094337 - 1.8380) ≤
      Cq * (Real.arctan (a / 60) - Real.arctan (a / T)) := by
    have hat_T : Real.arctan (a / T) ≤ 1 / 10 ^ 9 := by
      have h1 := harctan_le (a / T) (by positivity)
      have h2 : a / T ≤ 50 / (10 ^ 12 : ℝ) := by
        calc a / T ≤ 50 / T := by gcongr
          _ ≤ 50 / (10 ^ 12 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
      linarith
    have hdiff_at : at_lo - 1 / 10 ^ 9 ≤ Real.arctan (a / 60) - Real.arctan (a / T) := by linarith
    have hCq_lb : (Q + 4.094337 - 1.8380) / 3.1416 ≤ Cq := by
      dsimp [Cq]
      calc (Q + 4.094337 - 1.8380) / 3.1416 ≤ (Q + Real.log 60 - K0) / 3.1416 :=
            div_le_div_of_nonneg_right (by linarith only [hlog60_bnds.1, hK0_bnds.2]) (by norm_num)
        _ ≤ (Q + Real.log 60 - K0) / Real.pi :=
            div_le_div_of_nonneg_left (by linarith only [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos hpi_hi
    have hmul := mul_le_mul hCq_lb hdiff_at (by linarith only [hat_pos]) hCq_pos.le
    linarith only [hmul, show (Q + 4.094337 - 1.8380) / 3.1416 * (at_lo - 1 / 10 ^ 9) =
        ((at_lo - 1 / 10 ^ 9) / 3.1416) * (Q + 4.094337 - 1.8380) by ring]
  have hterm2 : (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) ≤
      (c_log / Real.pi) * (1 / 60 - (1 + Real.log (T / 60)) / T) := by
    have hlogT_ub : (1 + Real.log (T / 60)) / T ≤ 1 / (60 * 10000 : ℝ) := by
      have hs_pos : 0 < Real.sqrt (T / 60) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.sqrt (T / 60) ^ 2 = T / 60 := Real.sq_sqrt (by positivity)
      have hl : Real.log (T / 60) = 2 * Real.log (Real.sqrt (T / 60)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; norm_num
      have hl2 : Real.log (Real.sqrt (T / 60)) ≤ Real.sqrt (T / 60) - 1 := Real.log_le_sub_one_of_pos hs_pos
      have h1 : 1 + Real.log (T / 60) ≤ 2 * Real.sqrt (T / 60) := by linarith
      have hTbig : (10 ^ 12 : ℝ) ≤ T := hT
      have hsq_ge : (120000 : ℝ) ≤ Real.sqrt (T / 60) := Real.le_sqrt_of_sq_le (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2 * Real.sqrt (T / 60) * (60 * 10000 : ℝ) ≤ T := by
        have : T = 60 * Real.sqrt (T / 60) ^ 2 := by linarith
        nlinarith
      linarith
    have h2 : (1 / 60 : ℝ) * (1 - 1 / 10000) ≤ 1 / 60 - (1 + Real.log (T / 60)) / T := by linarith
    have hc_lb : c_log / 3.1416 ≤ c_log / Real.pi := div_le_div_of_nonneg_left hclog_nn Real.pi_pos hpi_hi
    have hmul := mul_le_mul hc_lb h2 (by norm_num) (div_nonneg hclog_nn Real.pi_pos.le)
    have heq : (c_log / 3.1416) * ((1 / 60 : ℝ) * (1 - 1 / 10000)) =
        (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) := by
      dsimp [c_log]; field_simp [show a ^ 2 + 3600 ≠ 0 by positivity]; ring
    linarith only [hmul, heq]
  have hterm3 : -0.35 * a / 7200 ≤ 0.35 * a / (2 * T ^ 2) - 0.35 * a / 7200 := by
    have : 0 ≤ 0.35 * a / (2 * T ^ 2) := by positivity
    linarith
  have hbd_a : -h60 * (0.7 * Q + 0.7 * 4.094352 + 13) ≤ -g 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) := by
    have hg60 : g 60 = h60 := by dsimp [g, h60]; norm_num
    rw [hg60, Real.log_mul hq0.ne' (by norm_num)]
    have hh60 : 0 ≤ h60 := by dsimp [h60]; positivity
    nlinarith [hlog60_bnds.2]
  have hgoal_alg :
      ((at_lo - 1 / 10 ^ 9) / 3.1416 - 0.7 * h60) * Q +
      (-h60 * (0.7 * 4.094352 + 13) + ((4.094337 - 1.8380) / 3.1416) * (at_lo - 1 / 10 ^ 9) +
        (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) - 0.35 * a / 7200) =
      -h60 * (0.7 * Q + 0.7 * 4.094352 + 13) +
      ((at_lo - 1 / 10 ^ 9) / 3.1416) * (Q + 4.094337 - 1.8380) +
      (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) +
      (-0.35 * a / 7200) := by ring
  linarith only [hlb, hint_mono, hFlow_int, hFlow_simp, hterm1, hterm2, hterm3, hbd_a, hgoal_alg]

private lemma tail_H_lower_3line_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 10 ^ 12 ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) :
    0.4210 * Real.log (q : ℝ) + 1.0260 ≤
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * H_poles |ρ.im| := by
  classical
  have hQ_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
  have hat0 : (12499 / 1000000 : ℝ) ≤ Real.arctan ((3 / 4 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (3 / 4 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hat1 : (20821 / 500000 : ℝ) ≤ Real.arctan ((5 / 2 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (5 / 2 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hat2 : (62177 / 500000 : ℝ) ≤ Real.arctan ((15 / 2 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (15 / 2 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hat3 : (689599 / 1000000 : ℝ) ≤ Real.arctan ((99 / 2 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (99 / 2 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hp0 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 3 / 4) (at_lo := 12499 / 1000000) (by norm_num) (by norm_num) hat0 (by norm_num)
  have hp1 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 5 / 2) (at_lo := 20821 / 500000) (by norm_num) (by norm_num) hat1 (by norm_num)
  have hp2 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 15 / 2) (at_lo := 62177 / 500000) (by norm_num) (by norm_num) hat2 (by norm_num)
  have hp3 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 99 / 2) (at_lo := 689599 / 1000000) (by norm_num) (by norm_num) hat3 (by norm_num)
  have hsum_poles :
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * H_poles |ρ.im| =
      (1227 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + |ρ.im| ^ 2))) +
      (573 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + |ρ.im| ^ 2))) +
      (937 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + |ρ.im| ^ 2))) +
      (1747 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + |ρ.im| ^ 2))) := by
    simp only [H_poles, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hsum_poles]
  dsimp only at hp0 hp1 hp2 hp3
  norm_num [sq_abs] at hp0 hp1 hp2 hp3 ⊢
  linarith only [hp0, hp1, hp2, hp3, hQ_nn]

/-! ### Part 5: All-Character Hadamard 4-Pole Bound & Unified Slab Verifier -/

private def harmLo (p q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 60, (10 ^ 9 * q) / (p + j * q)

private def digUb1e9 (p q : ℕ) : ℤ :=
  1000 * (logHi (p + 60 * q) : ℤ) - 1000 * (logLo q : ℤ) - (harmLo p q : ℤ)

private lemma digUb1e9_checks :
    digUb1e9 5 8 + digUb1e9 9 8 ≤ -1824688000 ∧
    digUb1e9 3 2 + digUb1e9 2 1 ≤ 475556000 ∧
    digUb1e9 4 1 + digUb1e9 9 2 ≤ 2660636000 ∧
    digUb1e9 25 1 + digUb1e9 51 2 ≤ 6429480000 := by decide +kernel

private def primePoleSum (d : ℕ) : ℝ :=
  ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ) *
        ((1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
         (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
         ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1))
    else 0

private lemma all_char_hadamard_4pole_bound (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hodd : Odd d) (hd100 : d ≤ 100)
    (Z : DirichletCharacter ℂ d → Finset ℂ)
    (hZ : ∀ χ : DirichletCharacter ℂ d, ∀ s ∈ Z χ,
      0 < s.re ∧ s.re < 1 ∧
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter.LFunction s = 0)) :
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) ≤
      (2242 / 1000 : ℝ) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
      (d.totient : ℝ) * (293973 / 100000 : ℝ) + (6688676 / 1000000 : ℝ) + primePoleSum d := by
  classical
  have hL1 : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ ψ : DirichletCharacter ℂ m, ψ.LFunction = riemannZeta := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext x; rw [Subsingleton.elim x 1]; simp
    rw [hψ]; exact DirichletCharacter.LFunction_modOne_eq
  have heven_prim : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; χ.primitiveCharacter.Even ↔ χ.Even) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hd1 : 1 ≤ d := by omega
    have hcop : Nat.Coprime (d - 1) d := by
      rw [Nat.coprime_self_sub_left hd1]; exact Nat.coprime_one_left d
    have hneg_eq : χ.primitiveCharacter (-1 : ZMod χ.conductor) = χ (-1 : ZMod d) := by
      have h1 : ((d - 1 : ℕ) : ZMod d) = (-1 : ZMod d) := by
        rw [Nat.cast_sub hd1, ZMod.natCast_self, zero_sub, Nat.cast_one]
      have h2 : ((d - 1 : ℕ) : ZMod χ.conductor) = (-1 : ZMod χ.conductor) := by
        rw [Nat.cast_sub hd1, (ZMod.natCast_eq_zero_iff d χ.conductor).mpr χ.conductor_dvd_level,
          zero_sub, Nat.cast_one]
      rw [← h1, ← h2]
      simpa using χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
    change χ.primitiveCharacter (-1 : ZMod χ.conductor) = 1 ↔ χ (-1 : ZMod d) = 1
    rw [hneg_eq]
  -- Single-pole all-character bound
  have h_pole_all : ∀ a : ℝ, 1 / 2 < a →
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) +
        (1 / (a - 1 / 2) + 1 / (a + 1 / 2)) +
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) := by
    intro a ha
    have hper : ∀ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) +
        (1 / 2) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) +
        (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) := by
      intro χ
      have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      simp_rw [sq_abs]
      by_cases hχ1 : χ = 1
      · have hq1 : χ.conductor = 1 := by subst hχ1; exact DirichletCharacter.conductor_one
        have hLeq : χ.primitiveCharacter.LFunction = riemannZeta := hL1 hq1 χ.primitiveCharacter
        have hZζ : ∀ s ∈ Z χ, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := fun s hs => by
          have := hZ χ s hs; rwa [hLeq] at this
        have hζ := hadamard_riemannZeta hGRH ha (Z χ) hZζ
        have hev1 : χ.Even := by
          subst hχ1
          change (1 : DirichletCharacter ℂ d) (-1 : ZMod d) = 1
          exact MulChar.one_apply isUnit_one.neg
        rw [hLeq, hq1, Nat.cast_one, Real.log_one, zero_sub, ite_eq_left hev1, add_zero, ite_eq_left hχ1]
        linarith only [hζ]
      · have hq2 : 2 ≤ χ.conductor := two_le_conductor_of_ne_one χ hχ1
        have hprim := hadamard_primitive_dirichlet hGRH hq2 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive ha
          (Z χ) (hZ χ)
        have hq0 : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast (by omega : 0 < χ.conductor)
        have hlogdiv : Real.log ((χ.conductor : ℝ) / Real.pi) = Real.log (χ.conductor : ℝ) - Real.log Real.pi :=
          Real.log_div hq0.ne' Real.pi_pos.ne'
        have hev_iff : χ.primitiveCharacter.Even ↔ χ.Even := heven_prim χ
        have hite_ev : (if χ.primitiveCharacter.Even then (0 : ℝ) else 1) = if χ.Even then (0 : ℝ) else 1 := by
          by_cases h : χ.Even
          · rw [ite_eq_left (hev_iff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hp => h (hev_iff.mp hp)), ite_eq_right h]
        rw [hlogdiv, hite_ev] at hprim
        rw [ite_eq_right hχ1, add_zero]
        exact hprim
    have hsum_all := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper χ
    simp only [Finset.sum_add_distrib] at hsum_all
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have ht1 : ∑ χ : DirichletCharacter ℂ d, (1 / 2 : ℝ) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) =
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, (sum_log_conductor_eq (d := d)).1,
        Finset.sum_const, hcard_univ, nsmul_eq_mul]
    have ht2 : ∑ χ : DirichletCharacter ℂ d,
          (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) := by
      obtain ⟨hcE, hcO, h2φ⟩ := card_even_odd_char (d := d) hd3
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun χ : DirichletCharacter ℂ d => χ.Even)]
      have hE_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_left (Finset.mem_filter.mp hχ).2, add_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcE, nsmul_eq_mul]
      have hO_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_right (Finset.mem_filter.mp hχ).2]
          congr 3; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcO, nsmul_eq_mul]
      have h2φR : (2 : ℝ) * ((d.totient / 2 : ℕ) : ℝ) = (d.totient : ℝ) := by exact_mod_cast h2φ
      rw [hE_sum, hO_sum, ← h2φR]; ring
    have ht3 : ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) ≤
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) :=
      sum_logDeriv_prim_le (d := d) (σ := 1 / 2 + a) (by linarith)
    have ht4 : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) =
        1 / (a - 1 / 2) + 1 / (a + 1 / 2) := by
      simp
    linarith only [hsum_all, ht1, ht2, ht3, ht4]
  -- Digamma bounds via digUb1e9
  have hdig_nat : ∀ p q : ℕ, 0 < p → 0 < q →
      (Complex.digamma (((p : ℝ) / (q : ℝ)) : ℂ)).re ≤ (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) := by
    intro p q hp hq
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 := digamma_re_le_shift (x := (p : ℝ) / (q : ℝ)) (by positivity) 60
    have hlog_eq : Real.log ((p : ℝ) / (q : ℝ) + (60 : ℕ)) =
        Real.log ((p + 60 * q : ℕ) : ℝ) - Real.log (q : ℝ) := by
      rw [← Real.log_div (by positivity) hqR.ne']
      congr 1; push_cast; field_simp [hqR.ne']
    have hlog_hi := (logLo_le_log_le_logHi (n := p + 60 * q) (by omega)).2
    have hlog_lo := (logLo_le_log_le_logHi (n := q) (by omega)).1
    have hharm : (harmLo p q : ℝ) / (10 ^ 9 : ℝ) ≤ ∑ j ∈ Finset.range 60, 1 / ((p : ℝ) / (q : ℝ) + (j : ℝ)) := by
      unfold harmLo
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hden_pos : (0 : ℝ) < (p : ℝ) + (j : ℝ) * (q : ℝ) := by positivity
      have hdm : (((10 ^ 9 * q) / (p + j * q) : ℕ) : ℝ) * ((p + j * q : ℕ) : ℝ) ≤ ((10 ^ 9 * q : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (10 ^ 9 * q) (p + j * q)
      push_cast at hdm
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hident : ((p : ℝ) / (q : ℝ) + (j : ℝ)) * (q : ℝ) = (p : ℝ) + (j : ℝ) * (q : ℝ) := by
        field_simp [hqR.ne']
      nlinarith only [hdm, hident, hqR]
    have hdig_cast : (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) =
        ((logHi (p + 60 * q) : ℝ) - (logLo q : ℝ)) / 1000000 - (harmLo p q : ℝ) / (10 ^ 9 : ℝ) := by
      unfold digUb1e9; push_cast; ring
    have harg : ((((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) = (((p : ℝ) : ℂ) / ((q : ℝ) : ℂ)) :=
      Complex.ofReal_div (p : ℝ) (q : ℝ)
    rw [harg] at h1
    linarith only [h1, hlog_eq, hlog_hi, hlog_lo, hharm, hdig_cast]
  obtain ⟨hd0c, hd1c, hd2c, hd3c⟩ := digUb1e9_checks
  have hdig0 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ -114043 / 250000 := by
    have ha := hdig_nat 5 8 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 8 (by norm_num) (by norm_num)
    have hc : (digUb1e9 5 8 : ℝ) + (digUb1e9 9 8 : ℝ) ≤ -1824688000 := by exact_mod_cast hd0c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig1 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 118889 / 1000000 := by
    have ha := hdig_nat 3 2 (by norm_num) (by norm_num)
    have hb := hdig_nat 2 1 (by norm_num) (by norm_num)
    have hc : (digUb1e9 3 2 : ℝ) + (digUb1e9 2 1 : ℝ) ≤ 475556000 := by exact_mod_cast hd1c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig2 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 665159 / 1000000 := by
    have ha := hdig_nat 4 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 4 1 : ℝ) + (digUb1e9 9 2 : ℝ) ≤ 2660636000 := by exact_mod_cast hd2c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig3 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 160737 / 100000 := by
    have ha := hdig_nat 25 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 51 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 25 1 : ℝ) + (digUb1e9 51 2 : ℝ) ≤ 6429480000 := by exact_mod_cast hd3c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  -- Apply h_pole_all to the 4 poles
  have hp0 := h_pole_all (3 / 4) (by norm_num)
  have hp1 := h_pole_all (5 / 2) (by norm_num)
  have hp2 := h_pole_all (15 / 2) (by norm_num)
  have hp3 := h_pole_all (99 / 2) (by norm_num)
  -- Prime sum bound across the 4 poles
  have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]
    tauto
  have hprime_comb :
      (1227 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1))) +
      (573 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1))) +
      (937 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1))) +
      (1747 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) ≤
      primePoleSum d := by
    unfold primePoleSum
    rw [hpf_eq]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpd : p ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hne2 : p ≠ 2 := by
        rintro rfl
        rcases hodd with ⟨k, hk⟩
        obtain ⟨m, hm⟩ := hpd
        omega
      omega
    have hdivOut_eq : d / p ^ d.factorization p = divOut p 7 d := by
      have hlt : d < p ^ 7 := by
        have h27 : (2 : ℕ) ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp_prime.two_le 7
        omega
      obtain ⟨hr1, hndvd, k, hk⟩ := divOut_spec hp_prime.two_le (by omega) hlt
      have hfac_eq : d.factorization p = k := by
        rw [hk, Nat.factorization_mul (pow_ne_zero k hp_prime.ne_zero) (by omega),
          Finsupp.add_apply, hp_prime.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      conv_lhs => rw [hfac_eq, hk]
      exact Nat.mul_div_cancel_left _ (pow_pos hp_prime.pos k)
    rw [hdivOut_eq]
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hpR])
    have hrpow0 : (131 / 100 : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) := by
      have h4 : ((131 / 100 : ℝ) * (p : ℝ)) ^ 4 ≤ ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith only [hpR])]
        norm_num
        have h131 : (131 / 100 : ℝ) ^ 4 ≤ 3 := by norm_num
        have hp4 : 0 ≤ (p : ℝ) ^ 4 := by positivity
        calc ((131 / 100 : ℝ) * (p : ℝ)) ^ 4 = (131 / 100 : ℝ) ^ 4 * (p : ℝ) ^ 4 := by ring
          _ ≤ 3 * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h131 hp4
          _ ≤ (p : ℝ) * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hpR hp4
          _ = (p : ℝ) ^ 5 := by ring
      have heq : (1 / 2 : ℝ) + 3 / 4 = 5 / 4 := by norm_num
      rw [heq]
      by_contra hlt
      have hlt' : (p : ℝ) ^ (5 / 4 : ℝ) < (131 / 100 : ℝ) * (p : ℝ) := lt_of_not_ge hlt
      have hlt4 : ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 4 < ((131 / 100 : ℝ) * (p : ℝ)) ^ 4 :=
        pow_lt_pow_left₀ hlt' (Real.rpow_nonneg (by linarith only [hpR]) _) (by norm_num)
      linarith only [h4, hlt4]
    have hrpow1 : (p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) = (p : ℝ) ^ 3 := by
      rw [show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hrpow2 : (p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) = (p : ℝ) ^ 8 := by
      rw [show (1 / 2 : ℝ) + 15 / 2 = (8 : ℕ) by norm_num, Real.rpow_natCast]
    have hrpow3 : (p : ℝ) ^ 8 ≤ (p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) := by
      rw [show (1 / 2 : ℝ) + 99 / 2 = (50 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ (by linarith only [hpR]) (by norm_num)
    have hden0 : 0 < (131 / 100 : ℝ) * (p : ℝ) - 1 := by linarith only [hpR]
    have hden1 : 0 < (p : ℝ) ^ 3 - 1 := by
      have h33 : (3 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hpR 3
      linarith only [h33]
    have hden2 : 0 < (p : ℝ) ^ 8 - 1 := by
      have h38 : (3 : ℝ) ^ 8 ≤ (p : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hpR 8
      linarith only [h38]
    split_ifs with hgt2
    · have hcoef_eq : (((divOut p 7 d).totient : ℝ) - 2) = (((divOut p 7 d).totient - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcoef_eq]
      have h0 : 1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1) ≤ 1 / ((131 / 100 : ℝ) * (p : ℝ) - 1) :=
        one_div_le_one_div_of_le hden0 (by linarith only [hrpow0])
      have h3 : 1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1) ≤ 1 / ((p : ℝ) ^ 8 - 1) :=
        one_div_le_one_div_of_le hden2 (by linarith only [hrpow3])
      rw [hrpow1, hrpow2]
      have hnn : 0 ≤ (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by positivity
      have hcomb :
          (1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) +
          (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) +
          (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) +
          (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1)) ≤
          (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
          (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
          ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by
        have h0' : (1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) ≤
            (1227 / 1000 : ℝ) * (1 / ((131 / 100 : ℝ) * (p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h0 (by norm_num)
        have h3' : (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1)) ≤
            (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
        have ha0 : (1227 / 1000 : ℝ) * (1 / ((131 / 100 : ℝ) * (p : ℝ) - 1)) =
            (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) := by ring
        have ha1 : (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) = (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) := by ring
        have ha2 : (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) + (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) =
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by ring
        linarith only [h0', h3', ha0, ha1, ha2]
      have hmul := mul_le_mul_of_nonneg_left hcomb hnn
      linarith only [hmul, show (1227 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1))) +
          (573 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 3 - 1))) +
          (937 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 8 - 1))) +
          (1747 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) =
          ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ)) *
            ((1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) +
             (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) +
             (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) +
             (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) by ring]
    · have hcoef_np : (((divOut p 7 d).totient : ℝ) - 2) ≤ 0 := by
        have : (divOut p 7 d).totient ≤ 2 := by omega
        have : ((divOut p 7 d).totient : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
      have h0 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1) := div_nonneg hlogp_nn (by linarith)
      have h1 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1) := by rw [hrpow1]; exact div_nonneg hlogp_nn hden1.le
      have h2 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1) := by rw [hrpow2]; exact div_nonneg hlogp_nn hden2.le
      have h3 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1) := div_nonneg hlogp_nn (by linarith)
      have hn0 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h0
      have hn1 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h1
      have hn2 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h2
      have hn3 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h3
      linarith only [hn0, hn1, hn2, hn3]
  -- Combine weighted sum over the 4 poles!
  have hH_split :
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) =
      (1227 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (573 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (937 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (1747 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) := by
    simp only [H_poles, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  have hφ_nn : (0 : ℝ) ≤ (d.totient : ℝ) := Nat.cast_nonneg _
  have hd_mul0 := mul_le_mul_of_nonneg_left hdig0 hφ_nn
  have hd_mul1 := mul_le_mul_of_nonneg_left hdig1 hφ_nn
  have hd_mul2 := mul_le_mul_of_nonneg_left hdig2 hφ_nn
  have hd_mul3 := mul_le_mul_of_nonneg_left hdig3 hφ_nn
  rw [hH_split]
  linarith only [hp0, hp1, hp2, hp3, hd_mul0, hd_mul1, hd_mul2, hd_mul3, hprime_comb]

private lemma sum_zeros_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hodd : Odd d) (hd100 : d ≤ 100) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 2) (hU_ge : 10000 ≤ 2 / δ)
    (hT12 : (10 ^ 12 : ℝ) ≤ T) (hUT : 7 / 5 * (2 / δ) ≤ T)
    (Zf : DirichletCharacter ℂ d → Finset ℂ)
    (hZf : ∀ χ : DirichletCharacter ℂ d, ∀ z : ℂ,
      z ∈ Zf χ ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         χ.primitiveCharacter.LFunction z = 0)) :
    let φ : ℝ := (d.totient : ℝ)
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) * (φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L +
        0.6280 * avgQ - 0.7286 + 6.688676 / φ + primePoleSum d / φ)) := by
  classical
  intro φ L avgQ
  set U : ℝ := 2 / δ
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by have := totient_ge_two_of_three_le hd3; omega : 0 < d.totient)
  have hlogpi_lo : (1.144703 : ℝ) ≤ Real.log Real.pi := by
    have h1 : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have h2 : Real.log (3141592 / 1000000 : ℝ) ≤ Real.log Real.pi := Real.log_le_log (by norm_num) h1
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    have ha := (logLo_le_log_le_logHi (n := 3141592) (by norm_num)).1
    have hb := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).2
    have ha' : 14960233 ≤ logLo 3141592 := by decide +kernel
    have hb' : logHi 1000000 ≤ 13815530 := by decide +kernel
    have haR : (14960233 : ℝ) ≤ (logLo 3141592 : ℝ) := by exact_mod_cast ha'
    have hbR : (logHi 1000000 : ℝ) ≤ 13815530 := by exact_mod_cast hb'
    push_cast at ha hb; linarith only [h2, ha, hb, haR, hbR]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hper_split : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) *
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let χq := χ.primitiveCharacter
    have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hZm := hZf χ
    rw [← Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)]
    have hflt_gt : (Zf χ).filter (fun z => ¬ |z.im| ≤ 60) = (Zf χ).filter (fun z => 60 < |z.im|) := by
      ext z; simp [not_le]
    rw [hflt_gt]
    have hlow_part :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
            (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have hm1 := (mellinKernel_bound_half hδ0 hδ12 hre).1
      have hnorm_eq : ‖z‖ = Real.sqrt (1 / 4 + |z.im| ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply, hre, sq_abs]; ring_nf
      have hgrid := grid_majorant_ok (abs_nonneg z.im) hz60
      have hinv : 1 / ‖z‖ ≤ H_poles |z.im| := by rw [hnorm_eq]; exact hgrid
      have hm_le : ‖mellinKernel δ z‖ ≤ 1 + δ ^ 2 / 8 := by linarith only [hm1, sq_nonneg δ]
      have h1' : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := by
        calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
          _ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := mul_le_mul hm_le hinv (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hhi_part :
        ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
            (analyticOrderNatAt χq.LFunction z : ℝ) *
              (if |z.im| ≤ 7 / 5 * U then
                (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
               else U ^ 2 / |z.im| ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have him0 : 0 < |z.im| := by linarith only [hz60]
      have hnorm_ge : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hinv : 1 / ‖z‖ ≤ 1 / |z.im| := one_div_le_one_div_of_le him0 hnorm_ge
      have hbound : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) *
          (if |z.im| ≤ 7 / 5 * U then
            (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3) := by
        split_ifs with hleU
        · have hmD := mellinKernel_bound_optionD hδ0 hδ12 hre hz60.le hleU
          have hpoly_nn : 0 ≤ 1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4 := by
            have hu_nn : 0 ≤ |z.im| / U := div_nonneg him0.le (by linarith only [hU_ge])
            have hu14 : |z.im| / U ≤ 7 / 5 := by rw [div_le_iff₀ (by linarith only [hU_ge])]; exact hleU
            have hu2 : (|z.im| / U) ^ 2 ≤ 49 / 25 := by nlinarith only [hu_nn, hu14]
            nlinarith only [hu2, pow_nonneg hu_nn 4]
          have hmD' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) *
              (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) :=
            hmD.trans (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg δ]) hpoly_nn)
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4)) * (1 / |z.im|) :=
                mul_le_mul hmD' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * ((1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|) := by ring
        · have hm2 := (mellinKernel_bound_half hδ0 hδ12 hre).2 him0
          have hU2 : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
          have hm2' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2 := by
            have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖z‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖z‖ ^ 2 := by
              rw [← hU2]; ring
            rw [h1] at hm2
            exact hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [him0, hnorm_ge]))
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2) * (1 / |z.im|) :=
                mul_le_mul hm2' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * (U ^ 2 / |z.im| ^ 3) := by ring
      have hmul := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hH_split_z :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| =
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) := by
      have := Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)
        (fun z => (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|)
      rw [hflt_gt] at this; linarith only [this]
    have htail_H := tail_H_lower_3line_bound χq hχq hT12 (Zf χ) hZm
    have htail_w := tail_w_upper_optionD_bound χq hχq hU_ge hUT (Zf χ) hZm
    have hc8 : 0 ≤ 1 + δ ^ 2 / 8 := by positivity
    have hsum_in :
        (∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) +
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) *
          (if |z.im| ≤ 7 / 5 * U then (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3)) ≤
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
        ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
          0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760) := by
      linarith only [hH_split_z, htail_H, htail_w]
    have hmul := mul_le_mul_of_nonneg_left hsum_in hc8
    linarith only [hlow_part, hhi_part, hmul]
  have hsum_χ := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper_split χ
  rw [← Finset.mul_sum] at hsum_χ
  have hhad := all_char_hadamard_4pole_bound hGRH hd3 hodd hd100 Zf fun χ s hs => by
    have h := (hZf χ s).mp hs
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hQsum : ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) = φ * avgQ := by
    rw [(sum_log_conductor_eq (d := d)).1]; dsimp [avgQ]; field_simp [hφ0.ne']
  have hinner :
      ∑ χ : DirichletCharacter ℂ d,
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) ≤ φ * Z_core := by
    have hrearr :
        ∑ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) +
        ((1 / Real.pi) * L - 1.6140) * (∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ)) +
        φ * ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) +
          ((1 / Real.pi) * L - 1.6140) * Real.log (χ.conductor : ℝ) +
          ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := fun χ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      rfl
    rw [hrearr, hQsum]
    have hhad' :
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) ≤
        2.242 * (φ * avgQ - φ * Real.log Real.pi) + φ * 2.93973 + 6.688676 + primePoleSum d := by
      have hcond_eq : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) = φ * avgQ := by
        dsimp [avgQ]; field_simp [hφ0.ne']
      rw [hcond_eq] at hhad
      norm_num at hhad ⊢
      exact hhad
    have hbase_le : φ * (2.93973 - 2.242 * Real.log Real.pi - 1.1020) ≤ φ * (-0.7286) := by
      refine mul_le_mul_of_nonneg_left ?_ hφ0.le
      linarith only [hlogpi_lo]
    have hZ_alg : φ * Z_core =
        φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ - 0.7286) +
        6.688676 + primePoleSum d := by
      dsimp [Z_core]; field_simp [hφ0.ne']
    linarith only [hhad', hbase_le, hZ_alg]
  exact hsum_χ.trans (mul_le_mul_of_nonneg_left hinner (by positivity))

private lemma smoothed_char_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd100 : d ≤ 100) (hpf2 : d.primeFactors.card ≤ 2)
    {x y δ T : ℝ} (hx : (10 ^ 13 : ℝ) ≤ x)
    (hδ_eq : δ = 4 * (d.totient : ℝ) / Real.sqrt x) (hT_eq : T = x ^ 2)
    (hyl : x * Real.exp (-δ) ≤ y) (hyh : y ≤ x * Real.exp δ)
    (χ : DirichletCharacter ℂ d) :
    ∃ Z : Finset ℂ,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
       ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
           ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
         (if χ = 1 then ((y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) else 0)‖ ≤
         Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
         (50.15 + 7 * Real.log x)) := by
  classical
  set φ : ℝ := (d.totient : ℝ)
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (3162277 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 100 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd100
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    rw [hδ_eq, div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by rw [hT_eq]; nlinarith only [hx]
  have hT2 : 2 ≤ T := by linarith only [hT12]
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hyl
  have hy2 : 2 ≤ y := by
    have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    nlinarith only [he, hyl, hx, hδ_le]
  have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
    have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
      rw [Real.sqrt_mul hx0.le]
      congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    rw [← hsq]; exact Real.sqrt_le_sqrt hyh
  have hlogy_ub : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
    have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
      calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hyh (Real.exp_pos _).le
        _ = x * (Real.exp δ * Real.exp δ) := by ring
        _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
    calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
      _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogy_ub2 : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have h1 : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy0 hyh
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [h1, hδ0]
  have hlogd_hi : Real.log (d : ℝ) ≤ 4.61 := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (100 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd100)
    have h2 := (logLo_le_log_le_logHi (n := 100) (by norm_num)).2
    have h3 : logHi 100 ≤ 4605180 := by decide +kernel
    have h3R : (logHi 100 : ℝ) ≤ 4605180 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  let M_fn : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have h_one_explicit : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
      ∃ Z : Finset ℂ,
        (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ ψ.LFunction z = 0) ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * ψ (n : ZMod m)) -
          (M_fn : ℂ) +
          ∑ z ∈ Z, ((analyticOrderNatAt ψ.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
          32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) +
            (50 + 5 * (Real.log y + δ - 1 / 8)) := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext z; rw [Subsingleton.elim z 1]; simp
    subst hψ
    exact smoothed_explicit_sharp_one hGRH hy2 hδ0 hδ12 hT2
  set q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 2 * (Real.log x + 2 * δ) := by
    have hpfR : (d.primeFactors.card : ℝ) ≤ 2 := by exact_mod_cast hpf2
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le; nlinarith only [this, hy2])
    exact mul_le_mul hpfR hlogy_ub hlog_nn (by norm_num)
  have hgm_small : ∀ q' : ℕ, q' ≤ d →
      32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
    intro q' hq'
    have hexp_d : Real.exp δ ≤ 2 := by
      have h1 := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12
      nlinarith only [h1, hδ0, hδ_le]
    have hsy_exp : Real.sqrt y * Real.exp (δ / 2) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt y * Real.exp (δ / 2) ≤ Real.sqrt x * Real.exp (δ / 2) * Real.exp (δ / 2) :=
            mul_le_mul_of_nonneg_right hsy_le (Real.exp_pos _).le
        _ = Real.sqrt x * Real.exp δ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.sqrt x * 2 := mul_le_mul_of_nonneg_left hexp_d hsx_pos.le
        _ = 2 * Real.sqrt x := by ring
    have hlog_ub : Real.log ((q' : ℝ) * T) + 6 ≤ x := by
      have hqR : (q' : ℝ) ≤ 100 := by exact_mod_cast (hq'.trans hd100)
      have hlogT : Real.log T ≤ 4 * Real.sqrt x := by
        have hT4 : Real.log T = 4 * Real.log (Real.sqrt x) := by
          rw [hT_eq, ← Real.sq_sqrt hx0.le, show (Real.sqrt x ^ 2) ^ 2 = Real.sqrt x ^ 4 by ring, Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos hsx_pos
        linarith only [hT4, h2]
      have hlogqT : Real.log ((q' : ℝ) * T) ≤ Real.log (100 * T) := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp only [Nat.cast_zero, zero_mul, Real.log_zero]; exact Real.log_nonneg (by nlinarith only [hT2])
        · have hqp : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          exact Real.log_le_log (mul_pos hqp (by positivity)) (mul_le_mul_of_nonneg_right hqR (by positivity))
      have h100T : Real.log (100 * T) = Real.log 100 + Real.log T := Real.log_mul (by norm_num) (by positivity)
      have h100 : Real.log 100 ≤ 100 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
      have h4sx : 4 * Real.sqrt x + 106 ≤ x := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
        nlinarith only [hsq, hsx_ge]
      linarith only [hlogT, hlogqT, h100T, h100, h4sx]
    have hden_ge : 64 * x ^ 3 ≤ δ ^ 2 * T ^ 2 := by
      have h1 : δ ^ 2 * T ^ 2 = (4 * φ) ^ 2 * x ^ 3 := by
        rw [hδ_eq, hT_eq, div_pow, Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
      have h64 : (64 : ℝ) ≤ (4 * φ) ^ 2 := by nlinarith only [hφ2]
      rw [h1]; exact mul_le_mul_of_nonneg_right h64 (pow_nonneg hx0.le 3)
    have hnum_le : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) ≤ 64 * Real.sqrt x * x := by
      have h1 : 32 * (Real.sqrt y * Real.exp (δ / 2)) ≤ 64 * Real.sqrt x := by linarith only [hsy_exp]
      have hlog_nn : 0 ≤ Real.log ((q' : ℝ) * T) + 6 := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp
        · have hq1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          have hqT1 : (1 : ℝ) ≤ (q' : ℝ) * T := by nlinarith only [hq1, hT2]
          linarith only [Real.log_nonneg hqT1]
      calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6)
          = (32 * (Real.sqrt y * Real.exp (δ / 2))) * (Real.log ((q' : ℝ) * T) + 6) := by ring
        _ ≤ (64 * Real.sqrt x) * x := mul_le_mul h1 hlog_ub hlog_nn (by positivity)
        _ = 64 * Real.sqrt x * x := by ring
    calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2)
        ≤ (64 * Real.sqrt x * x) / (64 * x ^ 3) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ ≤ 0.01 := by
          rw [div_le_iff₀ (by positivity)]
          have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
          have hx2_big : (10000 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
          have hx3 : 64 * Real.sqrt x * x ≤ 64 * x ^ 2 := by nlinarith only [hsx_le_x, hx0]
          nlinarith only [hx3, hx2_big, hx]
  have hZs_norm : ∀ (Z : Finset ℂ),
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χq.LFunction z = 0) →
      ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
    intro Z hZm
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ :=
          norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rcases (hZm z).mp hz with ⟨h0, h1, _, hzero⟩
          have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
          rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_of_re_eq_half hy0 hre]
          ring
  have hnorm3 : ∀ u v w : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v + w‖ + ‖w‖ := by
    intro u v w
    have h1 : u = (u - v) + (v + w) - w := by ring
    conv_lhs => rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  by_cases hχ1 : χ = 1
  · have hq1 : q = 1 := by dsimp [q]; subst hχ1; exact DirichletCharacter.conductor_one
    obtain ⟨Z, hZm, hZb⟩ := h_one_explicit hq1 χq
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_left hχ1]
    have hgm1 : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
      simpa using hgm_small 1 (by omega)
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) - (M_fn : ℂ))
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)) - (M_fn : ℂ))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    rw [sub_sub_sub_cancel_right] at htri
    linarith only [htri, heuler, heuler_ub, hZb, hgm1, hlogy_ub2, hzs, hδ_le]
  · have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
    have hqd : q ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    obtain ⟨Z, hZm, hZb⟩ := smoothed_explicit_sharp hGRH hq2 hqd χq hχq hy2 hδ0 hδ12 hT2
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_right hχ1, sub_zero]
    have hgm2 := hgm_small q hqd
    have hlow8 : (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 ≤ 50 := by
      have h1 := zeroSum_bound_8 (qmax := d) (by omega)
      linarith only [h1, hlogd_hi]
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    linarith only [htri, heuler, heuler_ub, hZb, hgm2, hlow8, hlogy_ub2, hzs, hδ_le]

private lemma psiAP_abs_le_of_all_hadamard (hGRH : GRHHyp) {d a : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hodd : Odd d) (hd100 : d ≤ 100) (hpf2 : d.primeFactors.card ≤ 2)
    (ha : Nat.Coprime a d) {x : ℝ} (hx : (10 ^ 13 : ℝ) ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let δ : ℝ := 4 * φ / Real.sqrt x
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    |psiAP x d a - x / φ| ≤
      Real.sqrt x * (
        (1 + 0.55 * δ) *
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
           0.7286 + 6.688676 / φ + primePoleSum d / φ) +
        (50.15 + 7 * Real.log x) / Real.sqrt x +
        4 * (1 + 1.2 * δ)) := by
  classical
  intro φ δ L avgQ
  have hx0 : 0 < x := by linarith only [hx]
  have hx2 : 2 ≤ x := by linarith only [hx]
  have hsx_ge : (3162277 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 100 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd100
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp [δ]; rw [div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  set U : ℝ := 2 / δ
  have hU_ge : 10000 ≤ U := by
    dsimp [U, δ]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3162277 := by
      calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
        _ ≤ 400 / 3162277 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  set T : ℝ := x ^ 2
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by dsimp [T]; nlinarith only [hx]
  have hUT : 7 / 5 * U ≤ T := by
    have hU_le_sx : U ≤ Real.sqrt x := by
      dsimp [U, δ]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hφ2, hsx_pos]
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    dsimp [T]; nlinarith only [hU_le_sx, hsx_le_x, hx]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  let S_ap (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else 0
  let M_fn (y : ℝ) : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have hap_y : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      |φ * S_ap y - M_fn y| ≤ φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x) := by
    intro y hyl hyh
    have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
      have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
        rw [Real.sqrt_mul hx0.le]
        congr 1
        refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
        rw [← Real.exp_add]; ring_nf
      rw [← hsq]; exact Real.sqrt_le_sqrt hyh
    have hex_char : ∀ χ : DirichletCharacter ℂ d,
        ∃ Z : Finset ℂ,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
           ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
               ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             (if χ = 1 then (M_fn y : ℂ) else 0)‖ ≤
             Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.15 + 7 * Real.log x)) := fun χ => by
      obtain ⟨Z, hZ1, hZ2⟩ := smoothed_char_all_hadamard hGRH hd3 hd100 hpf2 hx rfl rfl hyl hyh χ
      refine ⟨Z, hZ1, ?_⟩
      convert hZ2
    choose Zf hZf using hex_char
    have hZ_all_sum := sum_zeros_all_hadamard hGRH hd3 hodd hd100 hδ0 hδ12 hU_ge hT12 hUT Zf (fun χ => (hZf χ).1)
    dsimp only at hZ_all_sum
    have hZ_core_nn : 0 ≤ φ * Z_core := by
      have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) :=
        Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun z _ => by positivity
      have hle : 0 ≤ (1 + δ ^ 2 / 8) * (φ * Z_core) := hnn.trans hZ_all_sum
      have hc8 : 0 < 1 + δ ^ 2 / 8 := by positivity
      nlinarith only [hle, hc8]
    have hfac_le : Real.sqrt y * (1 + δ ^ 2 / 8) ≤ Real.sqrt x * (1 + 0.55 * δ) := by
      have hexp2 : Real.exp (δ / 2) ≤ 1 + δ / 2 + (δ / 2) ^ 2 := by
        have h1 := exp_sub_one_le_of_nonneg_le_half (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
        linarith only [h1]
      have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
        have h1 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hexp2 (by positivity)
        have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ / 2 + (3 / 8) * δ ^ 2 + (1 / 16) * δ ^ 3 + (1 / 32) * δ ^ 4 := by ring
        have hd2 : δ ^ 2 ≤ δ / 100 := by nlinarith only [hδ0, hδ_le]
        have hd3 : δ ^ 3 ≤ δ / 10000 := by nlinarith only [hδ0, hδ_le, hd2]
        have hd4 : δ ^ 4 ≤ δ / 1000000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [h1, hexp_alg, hd2, hd3, hd4, hδ0]
      calc Real.sqrt y * (1 + δ ^ 2 / 8)
          ≤ (Real.sqrt x * Real.exp (δ / 2)) * (1 + δ ^ 2 / 8) := mul_le_mul_of_nonneg_right hsy_le (by positivity)
        _ = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) := mul_le_mul_of_nonneg_left hprod hsx_pos.le
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have horth := smooth_orthogonality (d := d) ha y δ
    have hS_ap_eq : ((φ * S_ap y - M_fn y : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
           if χ = 1 then (M_fn y : ℂ) else 0) := by
      have hSapC : ((φ * S_ap y : ℝ) : ℂ) =
          (d.totient : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            if Nat.ModEq d n a then
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
            else 0 := by
        dsimp [φ, S_ap]; push_cast; congr 1
        refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
      have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        have hinv : IsUnit (a : ZMod d)⁻¹ := by rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
        exact MulChar.one_apply hinv
      have hM_sum : ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * (if χ = 1 then (M_fn y : ℂ) else 0) =
          (M_fn y : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
        · rw [ha1, one_mul, ite_eq_left rfl]
        · intro χ _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Complex.ofReal_sub, hSapC, horth]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum]
    have habs_norm : |φ * S_ap y - M_fn y| = ‖((φ * S_ap y - M_fn y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs_norm, hS_ap_eq]
    calc ‖∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖
        ≤ ∑ χ : DirichletCharacter ℂ d, ‖χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ d,
            (Real.sqrt y * (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
              ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.15 + 7 * Real.log x)) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)).trans (hZf χ).2
      _ = Real.sqrt y * (∑ χ : DirichletCharacter ℂ d,
            (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
             ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖)) +
          φ * (50.15 + 7 * Real.log x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * (φ * Z_core)) + φ * (50.15 + 7 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hZ_all_sum (Real.sqrt_nonneg y)) le_rfl
      _ = (Real.sqrt y * (1 + δ ^ 2 / 8)) * (φ * Z_core) + φ * (50.15 + 7 * Real.log x) := by ring
      _ ≤ (Real.sqrt x * (1 + 0.55 * δ)) * (φ * Z_core) + φ * (50.15 + 7 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hfac_le hZ_core_nn) le_rfl
      _ = φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x) := by
          field_simp [hsx_pos.ne']
  -- Combine upper (y = x exp δ) and lower (y = x exp(-δ)) bounds!
  have hsw := smoothPhi_ap_sandwich hx2 hδ0 d a
  have hsinh_eq : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 =
      ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2))) ^ 2 := by ring
  have hsinh_lo : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    rw [hsinh_eq]; exact sinh_div_sq_ge_one (by linarith only [hδ0])
  have hsinh_hi : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    rw [hsinh_eq]
    have h := sinh_div_sq_le (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
    linarith only [h, show (δ / 2) ^ 2 / 2 = δ ^ 2 / 8 by ring]
  have hxd_eq : x * δ = 4 * φ * Real.sqrt x := by
    dsimp [δ]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    rw [mul_div_assoc', div_eq_iff hsx_pos.ne', mul_assoc, hsq]
    ring
  rw [abs_le]
  constructor
  · -- Lower bound: y = x * Real.exp (-δ)
    have hy_lo := hap_y (x * Real.exp (-δ)) le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hδ0])) hx0.le)
    have hlow1 := (abs_le.mp hy_lo).1
    have hM_lo : x * (1 - δ) ≤ M_fn (x * Real.exp (-δ)) := by
      dsimp [M_fn]
      have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      have h1 : x * (1 - δ) ≤ x * Real.exp (-δ) := mul_le_mul_of_nonneg_left he hx0.le
      calc x * (1 - δ) ≤ x * Real.exp (-δ) * 1 := by linarith only [h1]
        _ ≤ x * Real.exp (-δ) * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsinh_lo (by positivity)
    have hS_le_psi : S_ap (x * Real.exp (-δ)) ≤ psiAP x d a := hsw.1
    have hφS_le : φ * S_ap (x * Real.exp (-δ)) ≤ φ * psiAP x d a := mul_le_mul_of_nonneg_left hS_le_psi hφ0.le
    have hcomb : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) ≤
        φ * psiAP x d a - x := by
      have h4_le : x * δ ≤ φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by
        rw [hxd_eq]
        have hpos : 0 < φ * Real.sqrt x := mul_pos hφ0 hsx_pos
        nlinarith only [hpos, hδ0]
      linarith only [hlow1, hM_lo, hφS_le, h4_le]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        -(Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) := by
      field_simp [hφ0.ne']
    have hrhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]
  · -- Upper bound: y = x * Real.exp δ
    have hy_hi := hap_y (x * Real.exp δ) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le) le_rfl
    have hhi1 := (abs_le.mp hy_hi).2
    have hM_hi : M_fn (x * Real.exp δ) ≤ x + x * δ * (1 + 1.2 * δ) := by
      dsimp [M_fn]
      have he : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
        have := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12; linarith
      have h1 : Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤
          (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
        mul_le_mul he hsinh_hi (by positivity) (by positivity)
      have h2 : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) ≤ 1 + δ * (1 + 1.2 * δ) := by
        have hd3 : δ ^ 3 ≤ δ ^ 2 / 100 := by nlinarith only [hδ0, hδ_le]
        have hd4 : δ ^ 4 ≤ δ ^ 2 / 10000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [hd3, hd4, sq_nonneg δ, show (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ + (9 / 8) * δ ^ 2 + (1 / 8) * δ ^ 3 + (1 / 8) * δ ^ 4 by ring]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hx0.le
      linarith only [h3, show x * (Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2) =
          x * Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 by ring]
    have hpsi_le_S : psiAP x d a ≤ S_ap (x * Real.exp δ) := hsw.2
    have hφpsi_le : φ * psiAP x d a ≤ φ * S_ap (x * Real.exp δ) := mul_le_mul_of_nonneg_left hpsi_le_S hφ0.le
    have hcomb : φ * psiAP x d a - x ≤
        φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      have h4_eq : x * δ * (1 + 1.2 * δ) = φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by rw [hxd_eq]; ring
      linarith only [hhi1, hM_hi, hφpsi_le, h4_eq]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    have hrhs : (φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]

-- Computable Möbius, primitive character count, and 8-slab verifier
private def muStep : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, n, acc => if 1 < n then -acc else acc
  | fuel + 1, p, n, acc =>
    if n < p * p then (if 1 < n then -acc else acc)
    else if n % p = 0 then
      let m := n / p
      if m % p = 0 then 0 else muStep fuel (p + 1) m (-acc)
    else muStep fuel (p + 1) n acc

private def muComp (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else muStep 12 2 n 1

private def phiPrimComp (f : ℕ) : ℤ :=
  ∑ k ∈ f.divisors, muComp (f / k) * (k.totient : ℤ)

private lemma phiPrimComp_divisor_sum :
    ∀ m ∈ Finset.Icc 1 100, ∑ f ∈ m.divisors, phiPrimComp f = (m.totient : ℤ) := by decide +kernel

private lemma phiPrimComp_eq : ∀ f : ℕ, 1 ≤ f → f ≤ 100 → phiPrimComp f = phiPrimInt f := by
  intro f
  induction f using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm100
    have : NeZero m := ⟨by omega⟩
    have h1 : ∑ g ∈ m.divisors, phiPrimComp g = (m.totient : ℤ) :=
      phiPrimComp_divisor_sum m (Finset.mem_Icc.mpr ⟨hm1, hm100⟩)
    have h2 : ∑ g ∈ m.divisors, phiPrimInt g = (m.totient : ℤ) := (sum_log_conductor_eq (d := m)).2
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit1 := (Finset.add_sum_erase m.divisors phiPrimComp hm_mem).symm
    have hsplit2 := (Finset.add_sum_erase m.divisors phiPrimInt hm_mem).symm
    have herase : ∑ g ∈ m.divisors.erase m, phiPrimComp g = ∑ g ∈ m.divisors.erase m, phiPrimInt g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg_ne : g ≠ m := (Finset.mem_erase.mp hg).1
      have hg_dvd : g ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_le : g ≤ m := Nat.le_of_dvd (by omega) hg_dvd
      exact ih g (by omega) (by omega) (by omega)
    linarith only [h1, h2, hsplit1, hsplit2, herase]

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private def avgQHi1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let num : ℤ := ∑ f ∈ d.divisors,
    if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
  ceilDiv num.toNat ph

private def primeAvgHi1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let tot := ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      let c := (divOut p 7 d).totient - 2
      let s := ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1))
      c * logHi p * s
    else 0
  ceilDiv tot (ph * 10 ^ 6)

private def checkSlabD (xl xr d : ℕ) : Bool :=
  let ph := d.totient
  let c := 4 * ph
  let sx_lo := Nat.sqrt xl
  let sx_hi := isqrtHi xr
  let target := (sx_lo * 10 ^ 12) / (3360 * logHi xl)
  let Q := avgQHi1e6 d
  let P := primeAvgHi1e6 d
  let L_hi := logHi (2 * sx_hi) - logLo c
  let t_quad := ceilDiv (159156 * L_hi * L_hi + 318311 * Q * L_hi) (10 ^ 12)
  let t_linQ := ceilDiv (628000 * Q) (10 ^ 6)
  let t_pole := ceilDiv 6688676 ph
  let t_linL := (486500 * L_hi) / (10 ^ 6)
  let Z_core := t_quad + t_linQ + t_pole + P - t_linL - 728600
  let Z_tot := Z_core + ceilDiv (55 * c * Z_core) (100 * sx_lo)
  let extra := ceilDiv (50150000 + 7 * logHi xr) sx_lo
  let smooth := 4000000 + ceilDiv (4800000 * c) sx_lo
  decide (
    (d.divisors.filter Nat.Prime).card ≤ 2 ∧
    0 ≤ (∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) ∧
    logLo c ≤ logHi (2 * sx_hi) ∧
    t_linL + 728600 ≤ t_quad + t_linQ + t_pole + P ∧
    Z_tot + extra + smooth ≤ target)

private def oddComps99 : List ℕ :=
  [9, 15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 55, 57, 63, 65, 69, 75, 77, 81, 85, 87, 91, 93, 95, 99]

private def slabsList : List (ℕ × ℕ) :=
  [(10000000000000, 10400000000000),
   (10400000000000, 11000000000000),
   (11000000000000, 12000000000000),
   (12000000000000, 14000000000000),
   (14000000000000, 18000000000000),
   (18000000000000, 26000000000000),
   (26000000000000, 45000000000000),
   (45000000000000, 110000000000000)]

private lemma checkAllSlabs_true :
    (∀ s ∈ slabsList, ∀ d ∈ oddComps99, checkSlabD s.1 s.2 d = true) ∧
    (∀ d ∈ Finset.Icc 3 99, (d % 2 = 1 ∧ ¬ Nat.Prime d) → d ∈ oddComps99) := by decide +kernel

private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hu, hk0]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma avgQ_primeAvg_le {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hd99 : d ≤ 99)
    (hnum_nn : 0 ≤ ∑ f ∈ d.divisors,
      if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) :
    (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / (d.totient : ℝ) ≤ (avgQHi1e6 d : ℝ) / 10 ^ 6 ∧
    primePoleSum d / (d.totient : ℝ) ≤ (primeAvgHi1e6 d : ℝ) / 10 ^ 6 := by
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  constructor
  · have hsum_le : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) ≤
        ((∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ) : ℤ) : ℝ) / 1000000 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun f hf => ?_
      have hf1 : 1 ≤ f := Nat.pos_of_mem_divisors hf
      have hf100 : f ≤ 100 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hf)).trans (by omega)
      rw [(phiPrimComp_eq f hf1 hf100).symm]
      obtain ⟨hlo, hhi⟩ := logLo_le_log_le_logHi hf1
      split_ifs with hnn
      · push_cast
        have hnnR : (0 : ℝ) ≤ (phiPrimComp f : ℝ) := by exact_mod_cast hnn
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhi hnnR
      · push_cast
        have hnpR : (phiPrimComp f : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hnn)
        rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hlo hnpR
    set numZ : ℤ := ∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
    have htoNat : (numZ.toNat : ℝ) = (numZ : ℝ) := by
      have : (numZ.toNat : ℤ) = numZ := Int.toNat_of_nonneg hnum_nn
      exact_mod_cast this
    have hcd := hceil numZ.toNat ph (by omega)
    dsimp [avgQHi1e6]
    calc (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
        ≤ ((numZ : ℝ) / 1000000) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((numZ.toNat : ℝ) / (ph : ℝ)) / 10 ^ 6 := by rw [htoNat]; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv numZ.toNat ph : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
  · have hsum_le : primePoleSum d ≤
        ((∑ p ∈ d.divisors.filter Nat.Prime,
          if 2 < (divOut p 7 d).totient then
            ((divOut p 7 d).totient - 2) * logHi p *
              (ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
          else 0 : ℕ) : ℝ) / 10 ^ 12 := by
      unfold primePoleSum
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp3_ge : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 3; norm_num at h; exact h
      have hp8_ge : (256 : ℝ) ≤ (p : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 8; norm_num at h; exact h
      have hden1_pos : 0 < (131 / 100 : ℝ) * (p : ℝ) - 1 := by linarith only [hp2R]
      have hden2_pos : 0 < (p : ℝ) ^ 3 - 1 := by linarith only [hp3_ge]
      have hden3_pos : 0 < (p : ℝ) ^ 8 - 1 := by linarith only [hp8_ge]
      split_ifs with hgt2
      · push_cast
        have hlogp := (logLo_le_log_le_logHi (n := p) (by omega)).2
        have hs1 := hceil (1227 * 10 ^ 6) (10 * (131 * p - 100)) (by omega)
        have hs2 := hceil (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) (by
          have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
          omega)
        have hs3 := hceil ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) (by
          have : 2 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp2 8
          omega)
        have he1 : (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) =
            ((1227 * 10 ^ 6 : ℕ) : ℝ) / ((10 * (131 * p - 100) : ℕ) : ℝ) / 10 ^ 6 := by
          have hsub : ((131 * p - 100 : ℕ) : ℝ) = 131 * (p : ℝ) - 100 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hne : (131 : ℝ) * (p : ℝ) - 100 ≠ 0 := by linarith only [hp2R]
          push_cast; rw [hsub]; field_simp [hne]; ring
        have he2 : (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) =
            ((573 * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 3 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
          have hsub : ((p ^ 3 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 3 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden2_pos.ne']; ring
        have he3 : ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) =
            (((937 + 1747) * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 8 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p (by omega)
          have hsub : ((p ^ 8 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 8 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden3_pos.ne']; ring
        have hs_comb :
            (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) ≤
            ((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
             (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
             (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6 := by
          rw [he1, he2, he3]; linarith only [hs1, hs2, hs3]
        have hs_nn : 0 ≤ (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) + ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by positivity
        have hmul := mul_le_mul hlogp hs_comb hs_nn (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) ((divOut p 7 d).totient - 2))
        linarith only [hmul2, show (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (((logHi p : ℝ) / 1000000) *
            (((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
              (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
              (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6)) =
            (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (logHi p : ℝ) *
              ((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
               (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
               (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 12 by ring]
      · simp
    set totP : ℕ := ∑ p ∈ d.divisors.filter Nat.Prime,
      if 2 < (divOut p 7 d).totient then
        ((divOut p 7 d).totient - 2) * logHi p *
          (ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
           ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
           ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
      else 0
    have hcd := hceil totP (ph * 10 ^ 6) (by positivity)
    dsimp [primeAvgHi1e6]
    calc primePoleSum d / φ ≤ ((totP : ℝ) / 10 ^ 12) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((totP : ℝ) / ((ph * 10 ^ 6 : ℕ) : ℝ)) / 10 ^ 6 := by push_cast; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv totP (ph * 10 ^ 6) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)

private lemma slab_region_bound (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (hodd : Odd d) (hnp : ¬ Nat.Prime d)
    (ha : Nat.Coprime a d) (hn_lo : 10000000000000 ≤ n) (hn_hi : n ≤ 110000000000000) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hd_mem : d ∈ oddComps99 := by
    have hmod : d % 2 = 1 := by rcases hodd with ⟨k, hk⟩; omega
    exact checkAllSlabs_true.2 d (Finset.mem_Icc.mpr ⟨hd3, hd99⟩) ⟨hmod, hnp⟩
  -- Locate slab (xl, xr) ∈ slabsList containing n
  have hex_slab : ∃ s ∈ slabsList, s.1 ≤ n ∧ n ≤ s.2 ∧ 10000000000000 ≤ s.1 := by
    by_cases h1 : n ≤ 10400000000000
    · exact ⟨(10000000000000, 10400000000000), by simp [slabsList], hn_lo, h1, le_rfl⟩
    by_cases h2 : n ≤ 11000000000000
    · exact ⟨(10400000000000, 11000000000000), by simp [slabsList], by omega, h2, by norm_num⟩
    by_cases h3 : n ≤ 12000000000000
    · exact ⟨(11000000000000, 12000000000000), by simp [slabsList], by omega, h3, by norm_num⟩
    by_cases h4 : n ≤ 14000000000000
    · exact ⟨(12000000000000, 14000000000000), by simp [slabsList], by omega, h4, by norm_num⟩
    by_cases h5 : n ≤ 18000000000000
    · exact ⟨(14000000000000, 18000000000000), by simp [slabsList], by omega, h5, by norm_num⟩
    by_cases h6 : n ≤ 26000000000000
    · exact ⟨(18000000000000, 26000000000000), by simp [slabsList], by omega, h6, by norm_num⟩
    by_cases h7 : n ≤ 45000000000000
    · exact ⟨(26000000000000, 45000000000000), by simp [slabsList], by omega, h7, by norm_num⟩
    exact ⟨(45000000000000, 110000000000000), by simp [slabsList], by omega, hn_hi, by norm_num⟩
  obtain ⟨⟨xl, xr⟩, hslab_mem, hxl_n, hn_xr, hxl13⟩ := hex_slab
  dsimp only at hxl_n hn_xr hxl13
  have hchk := checkAllSlabs_true.1 (xl, xr) hslab_mem d hd_mem
  simp only [checkSlabD, decide_eq_true_eq] at hchk
  obtain ⟨hpf_card, hnum_nn, hL_ok, hZ_ok, herr_ok⟩ := hchk
  have hpf2 : d.primeFactors.card ≤ 2 := by
    have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]; tauto
    rwa [hpf_eq]
  set x : ℝ := (n : ℝ)
  have hx13 : (10 ^ 13 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 10 ^ 13 ≤ n by omega)
  have hmain := psiAP_abs_le_of_all_hadamard hGRH hd3 hodd (by omega) hpf2 ha hx13
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x :=
    (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) :=
    (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hsx_hi_pos : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  obtain ⟨hQ_le, hP_le⟩ := avgQ_primeAvg_le hd3 hd99 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ => Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le
  -- 3. L ≤ L_hi / 10^6 and 2 ≤ L
  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by
      rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (xr : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))
        exact hsq1.trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ100 : φ ≤ 100 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans (by omega)
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx13])
      have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
          _ ≤ 400 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)
  -- 4. Bound Z_core using monotone quadratic in L and Q!
  set Q_hi : ℕ := avgQHi1e6 d
  set P_hi : ℕ := primeAvgHi1e6 d
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole + P_hi - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) := by
        have ha := mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      have hcd := hceil (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' : ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 ≤
          (t_quad : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := hceil (628000 * Q_hi) (10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' : ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 ≤ (t_linQ : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := hceil 6688676 ph (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) + (P_hi : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole + P_hi := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole + P_hi - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]
    dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]
  -- 5. Bound total error by (Z_tot + extra + smooth) / 10^6 ≤ target / 10^6 ≤ √x / (3360 * log x)
  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      have hfa : 1 + 0.55 * δ ≤ 1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
      have hzn : 0 ≤ (Z_core_N : ℝ) / 10 ^ 6 := by positivity
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hfa hzn
    have hcd := hceil (55 * c * Z_core_N) (100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' : ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 ≤
        (ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log (by positivity) hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.15 + 7 * Real.log x) / Real.sqrt x
          ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := hceil (50150000 + 7 * logHi xr) sx_lo hsx_lo_pos
    push_cast at hcd
    have hcd' : ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := hceil (4800000 * c) sx_lo hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' : ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (4800000 * c) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3360 * Real.log x) := by
    have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < xl))
    have hlogxl_2 : (2 : ℝ) ≤ Real.log (xl : ℝ) := by
      have : (100 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 100 ≤ xl)
      have h100 : (2 : ℝ) ≤ Real.log 100 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        linarith
      exact h100.trans (Real.log_le_log (by norm_num) this)
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; exact hlogxl_2) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) * ((3360 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3360 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3360 * Real.log x) := by
      rw [mul_comm 3360 (Real.log (xl : ℝ)), mul_comm 3360 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : (Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50150000 + 7 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) ≤
      Real.sqrt x / (3360 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3360 * Real.log x)) = x / (3360 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  rw [hsq_eq] at hfinal
  exact hmain.trans hfinal

/-! ### Part 6: Tail Bound (`n ≥ 1.1e14`) & Combined Region (`10^13 < n`, `d ≤ 100`) -/

private lemma tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (ha : Nat.Coprime a d) (hn : 110000000000000 ≤ n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (110000000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 110000000000000) (by norm_num)
  have hlogx0_lo : (32.331 : ℝ) ≤ Real.log x0 := by
    have h1 : 32331491 ≤ logLo 110000000000000 := by decide +kernel
    have h1R : (32331491 : ℝ) ≤ (logLo 110000000000000 : ℝ) := by exact_mod_cast h1
    have h2 : (logLo 110000000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1R, h2]
  have hlogx0_hi : Real.log x0 ≤ (32.332 : ℝ) := by
    have h1 : logHi 110000000000000 ≤ 32331542 := by decide +kernel
    have h1R : (logHi 110000000000000 : ℝ) ≤ 32331542 := by exact_mod_cast h1
    have h2 : Real.log x0 ≤ (logHi 110000000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1R, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.596 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (99 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd99)
    have h2 := (logLo_le_log_le_logHi (n := 99) (by norm_num)).2
    have h3 : logHi 99 ≤ 4595128 := by decide +kernel
    have h3R : (logHi 99 : ℝ) ≤ 4595128 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  have hsqx0 : (10488088 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 32.332 / 10488088 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 32.332 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / 10488088 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 32.332 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 2 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / 10488088 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 32.332 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 3 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (32.332 ^ 3 / 10488088) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.596 * (32.332 ^ 2 / 10488088) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.596 * (32.332 ^ 2 / 10488088) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (32.332 ^ 2 / 10488088) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.596 * (32.332 / 10488088) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.596 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 3360 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (3360 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ x / ((3360 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((3360 : ℝ) * Real.log x) =
        x * (3360 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  exact hgm.trans hgm_le

private lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % d = a % d),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hfilt : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) =
      (Finset.Icc 1 n).filter (fun k => k % d = a % d) := rfl
  rw [hfilt]
  have hsub : (Finset.Icc 1 n).filter (fun k => k % d = a % d) ⊆
      (Finset.range (n + 1)).filter (fun k => k % d = a % d) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp

private lemma mid_and_tail_bound {x1 x2 x3 : ℕ}
    (h3 : 3 ≤ x1) (h100 : x1 ≤ 100) (hodd : Odd x1) (hnp : ¬ Nat.Prime x1)
    (hcop : x2.Coprime x1) (hx13 : (10 : ℕ) ^ (13 : ℕ) < x3) :
    |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 -
        (x3 : ℝ) / (x1.totient : ℝ)| ≤ (x3 : ℝ) / ((3360 : ℝ) * Real.log (x3 : ℝ)) := by
  have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  have h99 : x1 ≤ 99 := by rcases hodd with ⟨k, hk⟩; omega
  have hx_lo : 10000000000000 ≤ x3 := by norm_num at hx13; omega
  rw [sum_range_modEq_eq_psiAP x3 x1 x2]
  by_cases htop : 110000000000000 ≤ x3
  · exact tail_bound_of_grh hGRH h3 h99 hcop htop
  · exact slab_region_bound hGRH h3 h99 hodd hnp hcop hx_lo (by omega)

end Conjectures.Cuts.Task6a9f17c7Aux
end

theorem Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (10 : ℕ) ^ (13 : ℕ) < x3 ∨ (100 : ℕ) < x1 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 hodd hnp hlt hcop hx12 hdisj
  by_cases h100 : (100 : ℕ) < x1
  · exact Conjectures.Cuts.Taskce118ba595c8acdefcfb4802 x1 x2 x3 h3 h105 hodd hnp hlt hcop hx12 h100
  · exact Conjectures.Cuts.Task6a9f17c7Aux.mid_and_tail_bound h3 (by omega) hodd hnp hcop (hdisj.resolve_right h100)
