import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P29
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P30
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P31
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P34
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P32

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
theorem all_grid_lo : ∀ r, r < nGrid - 1 →
    (Mac47.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) -
      (2964e-9 : ℝ) * (Mac47.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) ≤
    Chebyshev.psi (Mac47.MonotonicityBridge.node (jMin + 2 * r) : ℝ) := by
  have h0 : cpLo_0.Valid := by have hi := initCpLo_valid cachedPowerData_valid; rwa [cpLoEq_eq ok_cpLo_0] at hi
  have hl00 := walkStepCheckLo_sound (by decide) h0 (by decide) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) ok_lo00_box.down
  have hl01 := walkStepCheckLo_sound (by decide) hl00.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo01_box.down
  have hl02 := walkStepCheckLo_sound (by decide) hl01.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo02_box.down
  have hl03 := walkStepCheckLo_sound (by decide) hl02.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo03_box.down
  have hl04 := walkStepCheckLo_sound (by decide) hl03.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo04_box.down
  have hl05 := walkStepCheckLo_sound (by decide) hl04.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo05_box.down
  have hl06 := walkStepCheckLo_sound (by decide) hl05.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo06_box.down
  have hl07 := walkStepCheckLo_sound (by decide) hl06.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo07_box.down
  have hl08 := walkStepCheckLo_sound (by decide) hl07.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo08_box.down
  have hl09 := walkStepCheckLo_sound (by decide) hl08.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo09_box.down
  have hl10 := walkStepCheckLo_sound (by decide) hl09.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo10_box.down
  have hl11 := walkStepCheckLo_sound (by decide) hl10.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo11_box.down
  have hl12 := walkStepCheckLo_sound (by decide) hl11.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo12_box.down
  have hl13 := walkStepCheckLo_sound (by decide) hl12.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo13_box.down
  have hl14 := walkStepCheckLo_sound (by decide) hl13.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo14_box.down
  have hl15 := walkStepCheckLo_sound (by decide) hl14.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo15_box.down
  have hl16 := walkStepCheckLo_sound (by decide) hl15.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo16_box.down
  have hl17 := walkStepCheckLo_sound (by decide) hl16.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo17_box.down
  have hl18 := walkStepCheckLo_sound (by decide) hl17.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo18_box.down
  have hl19 := walkStepCheckLo_sound (by decide) hl18.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo19_box.down
  have hl20 := walkStepCheckLo_sound (by decide) hl19.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo20_box.down
  have hl21 := walkStepCheckLo_sound (by decide) hl20.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo21_box.down
  have hl22a := walkStepCheckLo_sound (by decide) hl21.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo22a_box.down
  have hp22 := cpLo_22a_to_22b hl22a.1
  have hl22b := walkStepCheckLo_sound (by decide) hp22.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo22b_box.down
  have hl23 := walkStepCheckLo_sound (by decide) hl22b.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo23_box.down
  have hl24 := walkStepCheckLo_sound (by decide) hl23.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo24_box.down
  have hl25 := walkStepCheckLo_sound (by decide) hl24.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo25_box.down
  have hl26 := walkStepCheckLo_sound (by decide) hl25.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo26_box.down
  have hl27 := walkStepCheckLo_sound (by decide) hl26.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo27_box.down
  have hl28 := walkStepCheckLo_sound (by decide) hl27.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo28_box.down
  have hl29 := walkStepCheckLo_sound (by decide) hl28.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo29_box.down
  intro r hrN
  by_cases h_00 : r < 878501
  · exact hl00.2 r (by dsimp [cpLo_0]; omega) h_00
  by_cases h_01 : r < 1798105
  · exact hl01.2 r (by dsimp [cpLo_1]; omega) h_01
  by_cases h_02 : r < 2718767
  · exact hl02.2 r (by dsimp [cpLo_2]; omega) h_02
  by_cases h_03 : r < 3638480
  · exact hl03.2 r (by dsimp [cpLo_3]; omega) h_03
  by_cases h_04 : r < 4558730
  · exact hl04.2 r (by dsimp [cpLo_4]; omega) h_04
  by_cases h_05 : r < 5478155
  · exact hl05.2 r (by dsimp [cpLo_5]; omega) h_05
  by_cases h_06 : r < 6397596
  · exact hl06.2 r (by dsimp [cpLo_6]; omega) h_06
  by_cases h_07 : r < 7316160
  · exact hl07.2 r (by dsimp [cpLo_7]; omega) h_07
  by_cases h_08 : r < 8234085
  · exact hl08.2 r (by dsimp [cpLo_8]; omega) h_08
  by_cases h_09 : r < 9151539
  · exact hl09.2 r (by dsimp [cpLo_9]; omega) h_09
  by_cases h_10 : r < 10069841
  · exact hl10.2 r (by dsimp [cpLo_10]; omega) h_10
  by_cases h_11 : r < 10987601
  · exact hl11.2 r (by dsimp [cpLo_11]; omega) h_11
  by_cases h_12 : r < 11904601
  · exact hl12.2 r (by dsimp [cpLo_12]; omega) h_12
  by_cases h_13 : r < 12820151
  · exact hl13.2 r (by dsimp [cpLo_13]; omega) h_13
  by_cases h_14 : r < 13734090
  · exact hl14.2 r (by dsimp [cpLo_14]; omega) h_14
  by_cases h_15 : r < 14648411
  · exact hl15.2 r (by dsimp [cpLo_15]; omega) h_15
  by_cases h_16 : r < 15562394
  · exact hl16.2 r (by dsimp [cpLo_16]; omega) h_16
  by_cases h_17 : r < 16474858
  · exact hl17.2 r (by dsimp [cpLo_17]; omega) h_17
  by_cases h_18 : r < 17385692
  · exact hl18.2 r (by dsimp [cpLo_18]; omega) h_18
  by_cases h_19 : r < 18295492
  · exact hl19.2 r (by dsimp [cpLo_19]; omega) h_19
  by_cases h_20 : r < 19204642
  · exact hl20.2 r (by dsimp [cpLo_20]; omega) h_20
  by_cases h_21 : r < 20109235
  · exact hl21.2 r (by dsimp [cpLo_21]; omega) h_21
  by_cases h_22 : r < 21006796
  · by_cases h_22a : r < 20151751
    · exact hl22a.2 r (by dsimp [cpLo_22]; omega) h_22a
    · by_cases h_22eq : r = 20151751
      · subst h_22eq; exact hp22.2
      · exact hl22b.2 r (by dsimp [cpLo_22b]; omega) h_22
  by_cases h_23 : r < 21905902
  · exact hl23.2 r (by dsimp [cpLo_23]; omega) h_23
  by_cases h_24 : r < 22799549
  · exact hl24.2 r (by dsimp [cpLo_24]; omega) h_24
  by_cases h_25 : r < 23687623
  · exact hl25.2 r (by dsimp [cpLo_25]; omega) h_25
  by_cases h_26 : r < 23898007
  · exact hl26.2 r (by dsimp [cpLo_26]; omega) h_26
  by_cases h_27 : r < 24875978
  · exact hl27.2 r (by dsimp [cpLo_27]; omega) h_27
  by_cases h_28 : r < 25851124
  · exact hl28.2 r (by dsimp [cpLo_28]; omega) h_28
  exact hl29.2 r (by dsimp [cpLo_29]; omega) (by dsimp [nGrid, jMax, jMin] at hrN; omega)

theorem psi_lower_12_14 : ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 10 ^ 14 →
    (n : ℝ) - Chebyshev.psi (n : ℝ) ≤ (2964e-9 : ℝ) * (n : ℝ) :=
  Mac47.MonotonicityBridge.psi_lower_of_grid hnode_min hnode_max all_grid_lo

end Mac47.Exec3
end

section

namespace Mac47.TailTransfer

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)

private noncomputable def primeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

private lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := hx₀.trans hx
  rw [← Real.rpow_le_rpow_iff hq (Real.rpow_nonneg hx0 _) hb',
    ← Real.rpow_mul hx0, div_mul_cancel₀ _ hb'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ hx₀ hx a)

private lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma schoenfeld_psi_large {t : ℝ} (ht : 30000 ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
  (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis t ht).le

-- ============================================================
-- 2. Laplace transform bound on zero integral x1 and signed tail
-- ============================================================

section LaplaceTail

open Complex
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux (K m x1 gker)
private noncomputable abbrev tker := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker

private noncomputable def lapDensity (L t : ℝ) : ℝ :=
  (1 + t) * Real.exp (-(L * t))

private lemma lap_shifted_norm (z : ℂ) (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  have h : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith only [mul_nonneg hz ht, sq_nonneg t]
  nlinarith only [h, norm_nonneg z, norm_nonneg (z + (t : ℂ))]

private lemma lap_moments {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(L * t))) = 1 / L ∧
      (∫ t : ℝ in Ioi 0, t * Real.exp (-(L * t))) = (1 / L) ^ 2 := by
  constructor
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hL
    simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] using h
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
    norm_num [Real.Gamma_add_one] at h ⊢
    exact h

private lemma lap_total {L : ℝ} (hL : 0 < L) :
    IntegrableOn (lapDensity L) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, lapDensity L t) = 1 / L + 1 / L ^ 2 := by
  obtain ⟨h₀, h₁⟩ := lap_moments hL
  have i₀ : IntegrableOn (fun t : ℝ => Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₀] at h
    exact (by positivity : (0 : ℝ) < 1 / L).ne' h
  have i₁ : IntegrableOn (fun t : ℝ => t * Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₁] at h
    exact (by positivity : (0 : ℝ) < (1 / L) ^ 2).ne' h
  have heq : lapDensity L =
      (fun t : ℝ => Real.exp (-(L * t))) + (fun t : ℝ => t * Real.exp (-(L * t))) := by
    funext t
    simp [lapDensity, add_mul]
  rw [heq]
  refine ⟨i₀.add i₁, ?_⟩
  change (∫ t : ℝ in Ioi 0, Real.exp (-(L * t)) + t * Real.exp (-(L * t))) = _
  rw [integral_add i₀ i₁, h₀, h₁]
  ring

private lemma lap_original_bound {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : 0 < z.re) :
    ‖∫ u : ℝ in Ioi 0, Complex.exp (-z * u) * ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)‖ ≤
      (1 / L + 1 / L ^ 2) / ‖z‖ := by
  let F : ℝ → ℝ → ℂ := fun u t => (lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)
  have hsplit : ∀ u t : ℝ,
      F u t = Complex.exp (-z * u) * (lapDensity (L + u) t : ℂ) := by
    intro u t
    dsimp only [F, lapDensity]
    rw [show -(z + (t : ℂ)) * (u : ℂ) = (-z) * (u : ℂ) + (((-(u * t) : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show -((L + u) * t) = -(L * t) + -(u * t) by ring, Real.exp_add]
    push_cast
    ring
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact ⟨hu, ht⟩
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    have i₀ := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    have i₁ := (lap_total hL).1
    apply (i₀.mul_prod i₁).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp only [Function.uncurry, F, lapDensity]
      fun_prop
    · filter_upwards [hmem] with p hp
      obtain ⟨u, t⟩ := p
      obtain ⟨hu, ht⟩ := hp
      change 0 < u at hu
      change 0 < t at ht
      have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
      change ‖(lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)‖ ≤
        Real.exp (-z.re * u) * lapDensity L t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
        Complex.norm_exp, mul_comm (lapDensity L t)]
      apply mul_le_mul_of_nonneg_right _ hpos
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg ht.le hu.le]
  have heq : (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
        ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)) =
      ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
    calc (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
            ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ))
        = ∫ u : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, F u t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          have hp : 0 < L + u := add_pos hL hu
          simp_rw [hsplit]
          rw [integral_const_mul, integral_complex_ofReal, (lap_total hp).2]
      _ = ∫ t : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, F u t := integral_integral_swap hFint
      _ = ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have hr : (-(z + (t : ℂ))).re < 0 := by
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
            exact neg_neg_of_pos (add_pos hz ht)
          dsimp only [F]
          rw [integral_const_mul, integral_exp_mul_complex_Ioi hr]
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            div_eq_mul_inv, inv_neg, neg_one_mul, neg_neg]
  rw [heq]
  obtain ⟨hI, hval⟩ := lap_total hL
  have hzne : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  calc ‖∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ))‖
      ≤ ∫ t : ℝ in Ioi 0, lapDensity L t / ‖z‖ := by
        apply norm_integral_le_of_norm_le (hI.div_const _)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact div_le_div_of_nonneg_left hpos hzn (lap_shifted_norm z hz.le (le_of_lt ht))
    _ = (1 / L + 1 / L ^ 2) / ‖z‖ := by rw [integral_div, hval]

private lemma x1_eq_laplace {y : ℝ} (hy : 1 < y) (ρ : ℂ) :
    x1 y ρ = (Complex.exp ((ρ - 1) * (Real.log y : ℂ)) / ρ) *
      ∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
        ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ) := by
  let L := Real.log y
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < L := Real.log_pos hy
  have himg : (fun u : ℝ => Real.exp (L + u)) '' Ioi 0 = Ioi y := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      change y < Real.exp (L + u)
      calc y = Real.exp L := (Real.exp_log hy0).symm
        _ < Real.exp (L + u) := Real.exp_lt_exp.mpr (lt_add_of_pos_right L hu)
    · intro ht
      have ht0 : 0 < t := hy0.trans ht
      refine ⟨Real.log t - L, sub_pos.mpr (Real.log_lt_log hy0 ht), ?_⟩
      change Real.exp (L + (Real.log t - L)) = t
      rw [show L + (Real.log t - L) = Real.log t by ring, Real.exp_log ht0]
  have hD (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (L + u)) (Real.exp (L + u)) u := by
    have hid : HasDerivAt (fun v : ℝ => L + v) 1 u := by
      simpa only [id_eq] using (hasDerivAt_id u).const_add L
    simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_exp (L + u)).comp u hid)
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (L + u)) (Ioi 0) :=
    fun _ _ _ _ he => add_left_cancel (Real.exp_injective he)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hD u).hasDerivWithinAt) hinj (fun t : ℝ => ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ)
  rw [himg] at hcv
  change ∫ t : ℝ in Ioi y, ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ = _
  rw [hcv, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change |Real.exp (L + u)| • (((tker (Real.exp (L + u)) : ℂ) *
      ((Real.exp (L + u) : ℝ) : ℂ) ^ ρ) / ρ) = _
  let v := L + u
  have hv : 0 < v := add_pos hL hu
  have he : 0 < Real.exp v := Real.exp_pos v
  have hjac : Real.exp v * tker (Real.exp v) = Real.exp (-v) * (1 / v + 1 / v ^ 2) := by
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    rw [Real.log_exp, Real.exp_neg]
    field_simp [he.ne', hv.ne']
  have hp : ((Real.exp v : ℝ) : ℂ) ^ ρ = Complex.exp (ρ * (v : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast he.ne'),
      ← Complex.ofReal_log he.le, Real.log_exp, mul_comm]
  have hpair : (Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ)) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (u : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [v]
    push_cast
    ring
  rw [abs_of_pos he, Complex.real_smul, hp]
  calc (Real.exp v : ℂ) * ((tker (Real.exp v) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ)
      = ((Real.exp v * tker (Real.exp v) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ := by
        push_cast; ring
    _ = ((Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ))) *
          ((1 / v + 1 / v ^ 2 : ℝ) : ℂ) / ρ := by
        rw [hjac, Complex.ofReal_mul]; ring
    _ = _ := by rw [hpair]; dsimp [v]; ring

private lemma norm_x1_le_of_re_half {y : ℝ} (hy : 1 < y) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖x1 y ρ‖ ≤ (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < Real.log y := Real.log_pos hy
  have hre : 0 < (1 - ρ).re := by simp [hρ]; norm_num
  have hnorm_sym : ‖1 - ρ‖ = ‖ρ‖ := by
    have hsq : ‖1 - ρ‖ ^ 2 = ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]
      norm_num
    nlinarith only [hsq, norm_nonneg (1 - ρ), norm_nonneg ρ]
  have hexp : Real.exp ((ρ.re - 1) * Real.log y) = 1 / Real.sqrt y := by
    rw [hρ, show (1 / 2 - 1 : ℝ) * Real.log y = -(Real.log y / 2) by ring, Real.exp_neg,
      one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0]
    congr 1
    ring
  rw [x1_eq_laplace hy ρ, norm_mul, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [hexp]
  have hlap := lap_original_bound hL (1 - ρ) hre
  rw [hnorm_sym] at hlap
  calc (1 / Real.sqrt y / ‖ρ‖) *
        ‖∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
          ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ)‖
      ≤ (1 / Real.sqrt y / ‖ρ‖) * ((1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
    _ = (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by ring

private lemma psi_tail_integral_bound {x b : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    ∫ t in x..b, (Chebyshev.psi t - t) * g t ≤
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have hx3 : (3 : ℝ) ≤ x := (by norm_num : (3 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le hx1 hxb
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hmain := congrArg Complex.re
    (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.main_identity hx3 hxb)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hmain
  have hker_eq : (∫ t in x..b, (Chebyshev.psi t - t) * tker t) =
      ∫ t in x..b, (Chebyshev.psi t - t) * g t := rfl
  rw [hker_eq] at hmain
  let Ax : ℝ := (1 / Real.sqrt x) * (1 / Real.log x + 1 / (Real.log x) ^ 2)
  let Ab : ℝ := (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2)
  have hAxnn : 0 ≤ Ax := by dsimp [Ax]; positivity
  have hAbnn : 0 ≤ Ab := by dsimp [Ab]; positivity
  let e : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
    XiZetaOrder.zeroEquiv riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      SchoenfeldRH.riemannXi_zero_re_mem
  have htsum_re : |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re| ≤
      (1 / 20 : ℝ) * (Ax + Ab) := by
    have heq : (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))) =
        ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ)) := by
      rw [← e.tsum_eq]
      refine tsum_congr fun ρ => ?_
      have hord : m (e ρ) = ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) := by
        unfold m
        change ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℕ) : ℂ) = _
        rw [XiZetaOrder.order_eq riemannXi
          (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
          differentiable_riemannXi (ρ : ℂ) (SchoenfeldRH.riemannXi_zero_re_mem ρ.2)]
      rw [hord]
      rfl
    rw [heq]
    let f := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ))
    let u := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
    have hpt : ∀ ρ, ‖f ρ‖ ≤ u ρ := by
      intro ρ
      have hre := SchoenfeldRH.riemannXi_zero_re_of_RH riemannHypothesis ρ.2
      have hxbd := norm_x1_le_of_re_half hx1 hre
      have hbbd := norm_x1_le_of_re_half hb1 hre
      have hdiff : ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖ ≤ (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := by
        calc ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
            ≤ ‖x1 x (ρ : ℂ)‖ + ‖x1 b (ρ : ℂ)‖ := norm_sub_le _ _
          _ ≤ Ax / ‖(ρ : ℂ)‖ ^ 2 + Ab / ‖(ρ : ℂ)‖ ^ 2 := add_le_add hxbd hbbd
          _ = (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := (add_div _ _ _).symm
      dsimp only [f, u]
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
          ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ((Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ = (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    have hu : Summable u := (SchoenfeldRH.summable_zero_inv_norm_sq riemannHypothesis).mul_left _
    have hfn : Summable (fun ρ => ‖f ρ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hu
    calc |(∑' ρ, f ρ).re|
        ≤ ‖∑' ρ, f ρ‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' ρ, ‖f ρ‖ := norm_tsum_le_tsum_norm hfn
      _ ≤ ∑' ρ, u ρ := Summable.tsum_le_tsum hpt hfn hu
      _ = (Ax + Ab) * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := tsum_mul_left
      _ ≤ (Ax + Ab) * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le riemannHypothesis)
            (add_nonneg hAxnn hAbnn)
      _ = (1 / 20 : ℝ) * (Ax + Ab) := mul_comm _ _
  have hlog_nn : 0 ≤ Real.log (2 * Real.pi) * (gker x - gker b) := by
    apply mul_nonneg log_two_pi_nonneg
    apply sub_nonneg.mpr
    unfold gker
    apply one_div_le_one_div_of_le (mul_pos hx0 hLx)
    exact mul_le_mul hxb (Real.log_le_log hx0 hxb) hLx.le (hx0.trans_le hxb).le
  have hrem := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.norm_E_le hx3 hxb
  have hrem_lower := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem)).1
  have hker_bd : 2 * tker x ≤ (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr
      (Real.exp_one_lt_d9.le.trans (by linarith [show (2.72 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]))
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    have h1 : 2 * (Real.log x + 1) ≤ 4 * Real.log x := by linarith
    have h2 : (4 : ℝ) ≤ 0.01 * x := by linarith [show (400 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have htarget : (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) = 0.01 / (x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rw [htarget]
    rw [show 2 * ((Real.log x + 1) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))) =
        (2 * (Real.log x + 1)) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * (Real.log x + 1) * (x * Real.log x) ≤ 4 * x * Real.log x ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hLx.le)
      linarith
    have h4 : 4 * x * Real.log x ^ 2 ≤ 0.01 * (x ^ 2 * Real.log x ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
      linarith
    linarith
  have hAx_eq : (1 / 20 : ℝ) * Ax =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) := by
    dsimp [Ax]
    field_simp [hsx.ne', hLx.ne']
  have hAb_eq : (1 / 20 : ℝ) * Ab =
      (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
    dsimp [Ab]
    ring
  have hsum_eq :
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
        (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x) /
        (Real.sqrt x * Real.log x) := by ring
  have hzero_lower := (abs_le.mp htsum_re).1
  linarith only [hmain, hzero_lower, hlog_nn, hrem_lower, hker_bd,
    hAx_eq, hAb_eq, hsum_eq]

end LaplaceTail

private noncomputable def oddTail (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc K ⌊Real.log t / Real.log 2⌋₊).filter Odd,
    Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))

private lemma card_Icc_odd_mul_two_le (K N : ℕ) (hK : 3 ≤ K) :
    ((Finset.Icc K N).filter Odd).card * 2 ≤ N := by
  let A := (Finset.Icc K N).filter Odd
  let B := (Finset.Icc 2 N).filter Even
  have hsubA : A ⊆ Finset.Icc 2 N := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).1
    simp only [Finset.mem_Icc] at h ⊢
    omega
  have hsubB : B ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hkA).2) (Finset.mem_filter.mp hkB).2
  have hle : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun k => k - 1) ?_ ?_
    · intro k hk
      obtain ⟨hI, hodd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkK, hkN⟩ := Finset.mem_Icc.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      obtain ⟨m, rfl⟩ := hodd
      exact ⟨m, by dsimp only; omega⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      dsimp only at hab
      omega
  have hunion : A.card + B.card ≤ (Finset.Icc 2 N).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsubA hsubB)
  have hcard : (Finset.Icc 2 N).card ≤ N := by
    rw [Nat.card_Icc]
    omega
  dsimp only [A, B] at hle hunion
  omega

private lemma psi_sub_theta_split {t : ℝ} (ht : 8 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t =
      Chebyshev.psi (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hst2 : 2 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht0.le]
    linarith
  have hN3 : 3 ≤ ⌊Real.log t / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)]
    rw [le_div_iff₀ hlog2]
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ t := by linarith
    have hlog := Real.log_le_log (by positivity) h8
    rw [Real.log_pow] at hlog
    simpa [mul_comm] using hlog
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  set M : ℕ := ⌊Real.log (Real.sqrt t) / Real.log 2⌋₊
  have hM1 : 1 ≤ M := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le),
      le_div_iff₀ hlog2]
    norm_num
    exact Real.log_le_log (by norm_num) hst2
  have hM_iff : ∀ m : ℕ, m ≤ M ↔ 2 * m ≤ N := by
    intro m
    have hdiv_nn : 0 ≤ Real.log t / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have hdiv_s : Real.log (Real.sqrt t) / Real.log 2 = (Real.log t / Real.log 2) / 2 := by
      rw [Real.log_sqrt ht0.le]
      ring
    rw [Nat.le_floor_iff (by rw [hdiv_s]; positivity),
      Nat.le_floor_iff hdiv_nn, hdiv_s, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    constructor <;> intro h <;> linarith
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]
    ring
  have hsplit_par : (∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) +
        (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) := by
    have hnot : (Finset.Icc 2 N).filter (fun k => ¬ Even k) = (Finset.Icc 2 N).filter Odd := by
      ext k
      simp [Nat.not_even_iff_odd]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have heven : (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.psi (Real.sqrt t) := by
    have hpsi_s : Chebyshev.psi (Real.sqrt t) =
        ∑ m ∈ Finset.Icc 1 M, Chebyshev.theta ((Real.sqrt t) ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta hst2]
      have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [M]
    rw [hpsi_s]
    symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mp hmM⟩, even_two_mul m⟩
    · intro a _ b _ hab
      omega
    · intro k hk
      obtain ⟨hkI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hkI
      refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mpr (by omega)⟩, by omega⟩
    · intro m _
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
  have hodd : (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
    have hset : (Finset.Icc 2 N).filter Odd = insert 3 ((Finset.Icc 5 N).filter Odd) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk2, hkN⟩, hodd_k⟩
        by_cases h3 : k = 3
        · exact Or.inl h3
        · refine Or.inr ⟨⟨?_, hkN⟩, hodd_k⟩
          by_contra hklt
          have : k = 2 ∨ k = 4 := by omega
          rcases this with rfl | rfl <;> exact absurd hodd_k (by decide)
      · rintro (rfl | ⟨⟨hk5, hkN⟩, hodd_k⟩)
        · exact ⟨⟨by omega, hN3⟩, by decide⟩
        · exact ⟨⟨by omega, hkN⟩, hodd_k⟩
    have hnotmem : (3 : ℕ) ∉ (Finset.Icc 5 N).filter Odd := by simp
    rw [hset, Finset.sum_insert hnotmem]
    unfold oddTail
    simp [N]
  rw [hdiff, hsplit_par, heven, hodd]
  ring

private lemma oddTail_nonneg (K : ℕ) (t : ℝ) : 0 ≤ oddTail K t :=
  Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _

private lemma g_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g t := by
  have hl := Real.log_pos ht
  unfold g
  positivity


private lemma integrable_mono_mul_g {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  have hGc := GoldbachMertensSum.g_continuousOn (b := b) ha
  rw [← Set.uIcc_of_le hab] at hGc
  have hmono : MonotoneOn f (Set.uIcc a b) := hf.mono (by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (by linarith : (0 : ℝ) ≤ a).trans ht.1)
  exact hmono.intervalIntegrable.mul_continuousOn hGc

private lemma abel_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p b - Mertens.E₂p a =
      (Chebyshev.theta b - b) * w b - (Chebyshev.theta a - a) * w a +
        ∫ t in a..b, (Chebyshev.theta t - t) * g t := by
  have hθeq : GoldbachMertensSum.theta = Chebyshev.theta :=
    funext Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev
  have hdiff : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeSum b - primeSum a := by
    unfold primeSum
    have heq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
      (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [heq, Finset.sum_union hd]
    ring
  have hs := GoldbachMertensSum.abel_reciprocal_sum ha hab
  rw [hθeq, hdiff] at hs
  have hB := GoldbachMertensSmooth.baseline ha hab
  change b * w b - a * w a + (∫ t in a..b, t * g t) =
    Real.log (Real.log b) - Real.log (Real.log a) at hB
  have hθ := GoldbachMertensSum.theta_mul_g_integrable ha hab
  rw [hθeq] at hθ
  have ht := GoldbachMertensSmooth.baseline_integrable ha hab
  change IntervalIntegrable (fun t => t * g t) volume a b at ht
  have hI := intervalIntegral.integral_sub hθ ht
  change primeSum b - Real.log (Real.log b) - Mertens.M -
    (primeSum a - Real.log (Real.log a) - Mertens.M) = _
  simp only [sub_mul, hI]
  linarith only [hs, hB]

private lemma tendsto_theta_boundary :
    Tendsto (fun b : ℝ => (Chebyshev.theta b - b) * w b) atTop (𝓝 0) := by
  have hzero : Tendsto (fun b : ℝ => (10 : ℝ) / b ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun b : ℝ => b ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop hp
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (8 : ℕ))] with b hb
  have hb0 : 0 < b := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hb1 : 1 < b := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hb2 : 2 ≤ b := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hbLarge : (30000 : ℝ) ≤ b := (by norm_num : (30000 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hLb1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr
    (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsch := schoenfeld_psi_large hbLarge
  have hsub := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hb2
  have hlog6 : Real.log b ≤ 6 * b ^ (1 / 6 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 6)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hlog4 : Real.log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 4)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hpp : Chebyshev.psi b - Chebyshev.theta b ≤ 14 * Real.sqrt b := by
    have h1 : Real.log 4 * Real.sqrt b ≤ 2 * Real.sqrt b :=
      mul_le_mul_of_nonneg_right (log_four_le.trans (by norm_num)) hsb.le
    have h2 : 2 * b ^ (1 / 3 : ℝ) * Real.log b ≤ 2 * b ^ (1 / 3 : ℝ) * (6 * b ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    have h3 : b ^ (1 / 3 : ℝ) * b ^ (1 / 6 : ℝ) = Real.sqrt b := by
      rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
      norm_num
    linarith only [hsub.2, h1, h2, h3]
  have hθ_abs : |Chebyshev.theta b - b| ≤
      Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b := by
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    have hpsi24 : |Chebyshev.psi b - b| ≤ Real.sqrt b * (Real.log b) ^ 2 / 24 :=
      hsch.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi)
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hpsi24
    constructor <;> linarith only [hl, hu, hpp, hsub.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w b by unfold w; positivity)]
  have hq : b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) = Real.sqrt b := by
    rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
    norm_num
  have h1 : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b ≤
      10 / b ^ (1 / 4 : ℝ) := by
    have hw_rew : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b =
        Real.log b / (24 * Real.sqrt b) + 14 / (Real.sqrt b * Real.log b) := by
      unfold w
      field_simp [hb0.ne', hLb.ne', hsb.ne']
      nlinarith only [Real.sq_sqrt hb0.le]
    rw [hw_rew]
    have ht1 : Real.log b / (24 * Real.sqrt b) ≤ 1 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      nlinarith only [hlog4, hq, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
    have hb4_le : (100 : ℝ) ≤ b ^ (1 / 4 : ℝ) :=
      rpow_lb (by positivity) hb (by norm_num) (by norm_num) (by norm_num)
    have ht2 : 14 / (Real.sqrt b * Real.log b) ≤ 9 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      have hs1 : Real.sqrt b ≤ Real.sqrt b * Real.log b :=
        le_mul_of_one_le_right hsb.le hLb1
      have h9 : 14 * b ^ (1 / 4 : ℝ) ≤ 9 * Real.sqrt b := by
        nlinarith only [hq, hb4_le, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
      nlinarith only [h9, hs1]
    have h10 : (1 : ℝ) / b ^ (1 / 4 : ℝ) + 9 / b ^ (1 / 4 : ℝ) = 10 / b ^ (1 / 4 : ℝ) := by ring
    linarith only [ht1, ht2, h10]
  exact (mul_le_mul_of_nonneg_right hθ_abs (by unfold w; positivity)).trans h1

private lemma tendsto_zero_tail_b :
    Tendsto (fun b : ℝ => (1 / 20 : ℝ) * (1 / Real.sqrt b) *
      (1 / Real.log b + 1 / (Real.log b) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun b : ℝ => 1 / (Real.log b) ^ 2) atTop (𝓝 0) := by
    have := h2.mul h2
    simp only [mul_zero] at this
    refine this.congr fun b => by ring
  have h := ((tendsto_const_nhds (x := (1 / 20 : ℝ))).mul h1).mul (h2.add h3)
  simpa using h


private lemma log_bounds {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) : 27 ≤ Real.log x ∧ Real.log x ≤ 33 := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hlow := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)) hx
  have hhigh := Real.log_le_log hx0 hhi
  rw [Real.log_pow] at hlow hhigh
  norm_num only [Nat.cast_ofNat] at hlow hhigh
  constructor <;> linarith only [hlow, hhigh, log_ten_bounds.1, log_ten_bounds.2]

private lemma sqrt_lower {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    (1000000 : ℝ) ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num) (by linarith [show (0 : ℝ) < 10 ^ (12 : ℕ) by positivity])]
  exact (by norm_num : (1000000 : ℝ) ^ 2 ≤ 10 ^ (12 : ℕ)).trans hx

private lemma psi_sqrt_relative {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    |Chebyshev.psi (Real.sqrt t) - Real.sqrt t| ≤ 0.009 * Real.sqrt t := by
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have ht1 : 1 < t := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have hL : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have hAlog : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 28 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.2]
  have hAexp : Real.exp ((1 / 8 : ℝ)⁻¹) ≤ (10 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.1]
  have hAroot : (31 : ℝ) ≤ ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
    rpow_lb (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hratio : Real.log t / t ^ (1 / 8 : ℝ) ≤ 28 / 31 := by
    calc Real.log t / t ^ (1 / 8 : ℝ)
        ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 8)
            hAexp (hAexp.trans ht) ht
      _ ≤ 28 / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_right hAlog (by positivity)
      _ ≤ 28 / 31 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAroot
  have hroot8 : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hroot4 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hlog : Real.log t ≤ (28 / 31 : ℝ) * t ^ (1 / 8 : ℝ) :=
    (div_le_iff₀ hroot8).mp hratio
  have hsq8 : (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hsq4 : (t ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlogsq : (Real.log t) ^ 2 ≤ (784 / 961 : ℝ) * t ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hL hlog 2
    rw [mul_pow, hsq8] at h
    norm_num at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hlogsq hroot4.le
  have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    norm_num
  have hschoenfeld := schoenfeld_psi_large (t := Real.sqrt t)
    ((by norm_num : (30000 : ℝ) ≤ 1000000).trans (sqrt_lower ht))
  rw [hss, Real.log_sqrt ht0.le] at hschoenfeld
  apply hschoenfeld.trans
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg t)
  nlinarith only [hmul, hsq4, hpi, Real.sqrt_nonneg t]

private lemma oddTail_five_le {t : ℝ} (ht : 2 ≤ t) :
    oddTail 5 t ≤ t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ht1) hlog2.le)
  have hterm : ∀ k ∈ (Finset.Icc 5 N).filter Odd,
      Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by
    intro k hk
    have hk5 : (5 : ℕ) ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) hk5r
    calc Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))
        ≤ Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
      _ ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by gcongr
  have hcard : (((Finset.Icc 5 N).filter Odd).card : ℝ) ≤ Real.log t / (2 * Real.log 2) := by
    have hc := card_Icc_odd_mul_two_le 5 N (by decide)
    have hcr : (((Finset.Icc 5 N).filter Odd).card : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hc
    rw [le_div_iff₀ (by positivity)]
    calc (((Finset.Icc 5 N).filter Odd).card : ℝ) * (2 * Real.log 2)
        = ((((Finset.Icc 5 N).filter Odd).card : ℝ) * 2) * Real.log 2 := by ring
      _ ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hcr hlog2.le
      _ ≤ (Real.log t / Real.log 2) * Real.log 2 := mul_le_mul_of_nonneg_right hNle hlog2.le
      _ = Real.log t := div_mul_cancel₀ _ hlog2.ne'
  unfold oddTail
  calc (∑ k ∈ (Finset.Icc 5 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
      ≤ ∑ _k ∈ (Finset.Icc 5 N).filter Odd, Real.log 4 * t ^ (1 / 5 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 5 N).filter Odd).card : ℝ) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log t / (2 * Real.log 2)) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by gcongr
    _ = t ^ (1 / 5 : ℝ) * Real.log t := by
        rw [hlog4]
        field_simp [hlog2.ne']


private lemma prime_power_bounds {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    0.991 * Real.sqrt t ≤ Chebyshev.psi t - Chebyshev.theta t ∧
      Chebyshev.psi t - Chebyshev.theta t ≤
        1.009 * Real.sqrt t + 1.39 * t ^ (1 / 3 : ℝ) + t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht8 : 8 ≤ t := (by norm_num : (8 : ℝ) ≤ 10 ^ (12 : ℕ)).trans ht
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp (psi_sqrt_relative ht)
  have hsplit := psi_sub_theta_split ht8
  have hodd := oddTail_five_le ht2
  have htheta : Chebyshev.theta (t ^ (1 / 3 : ℝ)) ≤ 1.39 * t ^ (1 / 3 : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0 _)).trans
      (mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg ht0 _))
  constructor
  · linarith only [hsplit, hl, Chebyshev.theta_nonneg (t ^ (1 / 3 : ℝ)), oddTail_nonneg 5 t]
  · linarith only [hsplit, hu, hodd, htheta]

private lemma integral_sqrt_mul_g_lower {x b : ℝ} (hx : 2 ≤ x)
    (hlog : 18 ≤ Real.log x) (hxb : x ≤ b) :
    1.9 / (Real.sqrt x * Real.log x) - 1.9 / (Real.sqrt b * Real.log b) ≤
      ∫ t in x..b, Real.sqrt t * g t := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let H : ℝ → ℝ := fun t => 1.9 * (t ^ (-1 / 2 : ℝ) / Real.log t)
  let D : ℝ → ℝ := fun t =>
    t ^ (-3 / 2 : ℝ) * (0.95 / Real.log t + 1.9 / (Real.log t) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt H (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have h1 : HasDerivAt (fun y : ℝ => y ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * t ^ ((-1 / 2 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hq := (h1.div h2 hL.ne').const_mul (1.9 : ℝ)
    convert hq using 1
    dsimp only [D]
    have hexp : t ^ (-1 / 2 : ℝ) * t⁻¹ = t ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
      norm_num
    rw [hexp]
    norm_num only [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    field_simp [hL.ne']
    ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hl := Real.continuousAt_log ht0.ne'
    have hp := Real.continuousAt_rpow_const t (-3 / 2 : ℝ) (Or.inl ht0.ne')
    dsimp only [D]
    exact (hp.mul ((continuousAt_const.div hl hL.ne').add
      (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = H x - H b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx hxb
  have hmono : (∫ t in x..b, D t) ≤ ∫ t in x..b, Real.sqrt t * g t := by
    apply intervalIntegral.integral_mono_on hxb hDint hIs
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hL18 : 18 ≤ Real.log t := hlog.trans (Real.log_le_log hx0 ht.1)
    have hrw : Real.sqrt t * g t =
        t ^ (-3 / 2 : ℝ) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      have hp : Real.sqrt t / t ^ (2 : ℕ) = t ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
        norm_num
      calc Real.sqrt t * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = (Real.sqrt t / t ^ (2 : ℕ)) * ((Real.log t + 1) / Real.log t ^ (2 : ℕ)) := by ring
        _ = _ := by rw [hp]; congr 1; field_simp [hL.ne']
    rw [hrw]
    dsimp only [D]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
    apply sub_nonneg.mp
    have heq : (1 / Real.log t + 1 / Real.log t ^ 2) -
        (0.95 / Real.log t + 1.9 / Real.log t ^ 2) =
        (0.05 * Real.log t - 0.9) / Real.log t ^ 2 := by
      field_simp [hL.ne']
      ring
    rw [heq]
    exact div_nonneg (by linarith only [hL18]) (sq_nonneg _)
  have hH : ∀ t, 0 < t → H t = 1.9 / (Real.sqrt t * Real.log t) := by
    intro t ht
    dsimp only [H]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring
  rw [hftc, hH x hx0, hH b (hx0.trans_le hxb)] at hmono
  exact hmono


private lemma prime_power_endpoint_upper {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.04 * Real.sqrt x := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hc : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have ho : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hx0.le _
  have hroot6 : (100 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
    rpow_lb (by positivity) hx (by norm_num) (by norm_num) (by norm_num)
  have hroot10 : (3900 : ℝ) ≤ x ^ (3 / 10 : ℝ) :=
    rpow_lb (by positivity) hx (by norm_num) (by norm_num) (by norm_num)
  have hpc : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hpo : x ^ (1 / 5 : ℝ) * x ^ (3 / 10 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hcbd := mul_le_mul_of_nonneg_left hroot6 hc
  have hobd := mul_le_mul_of_nonneg_left hroot10 ho
  rw [hpc] at hcbd
  rw [hpo] at hobd
  have hlogbd := mul_le_mul_of_nonneg_left (log_bounds hx hhi).2 ho
  have hP := (prime_power_bounds hx).2
  nlinarith only [hP, hcbd, hobd, hlogbd, Real.sqrt_nonneg x]

private lemma prime_power_tail_lower {x b : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) (hxb : x ≤ b) :
    (Chebyshev.psi x - Chebyshev.theta x) * w x -
      (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) ≤
        -0.84 / (Real.sqrt x * Real.log x) + 1.9 / (Real.sqrt b * Real.log b) := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ (12 : ℕ)).trans hx
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hD : 0 < Real.sqrt x * Real.log x := mul_pos hs hL
  have hDb : 0 < Real.sqrt b * Real.log b :=
    mul_pos (Real.sqrt_pos.mpr (hx0.trans_le hxb)) (Real.log_pos (hx1.trans_le hxb))
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIP : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b := by
    simpa only [sub_mul] using hIψ.sub hIθ
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx2 hxb
  have hIbound : 0.991 * (∫ t in x..b, Real.sqrt t * g t) ≤
      ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
    have hmono := intervalIntegral.integral_mono_on hxb (hIs.const_mul (0.991 : ℝ)) hIP
      (fun t ht => by
        have h := mul_le_mul_of_nonneg_right (prime_power_bounds (hx.trans ht.1)).1
          (g_nonneg (hx1.trans_le ht.1))
        simpa only [mul_assoc] using h)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hS := integral_sqrt_mul_g_lower hx2
    ((by norm_num : (18 : ℝ) ≤ 27).trans (log_bounds hx hhi).1) hxb
  have hE : (Chebyshev.psi x - Chebyshev.theta x) * w x ≤
      1.04 / (Real.sqrt x * Real.log x) := by
    have h := mul_le_mul_of_nonneg_right (prime_power_endpoint_upper hx hhi)
      (show 0 ≤ w x by unfold w; positivity)
    have heq : (1.04 * Real.sqrt x) * w x = 1.04 / (Real.sqrt x * Real.log x) := by
      unfold w
      field_simp [hx0.ne', hL.ne', hs.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rwa [heq] at h
  have hSlower := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 0.991)
  calc (Chebyshev.psi x - Chebyshev.theta x) * w x -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t)
      ≤ 1.04 / (Real.sqrt x * Real.log x) -
        0.991 * (1.9 / (Real.sqrt x * Real.log x) - 1.9 / (Real.sqrt b * Real.log b)) :=
        sub_le_sub hE (hSlower.trans hIbound)
    _ = -0.8429 / (Real.sqrt x * Real.log x) + 1.8829 / (Real.sqrt b * Real.log b) := by ring
    _ ≤ -0.84 / (Real.sqrt x * Real.log x) + 1.9 / (Real.sqrt b * Real.log b) := by
      exact add_le_add (div_le_div_of_nonneg_right (by norm_num) hD.le)
        (div_le_div_of_nonneg_right (by norm_num) hDb.le)

private lemma psi_tail_small {x b : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) (hxb : x ≤ b) :
    (∫ t in x..b, (Chebyshev.psi t - t) * g t) ≤
      0.06 / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have h := psi_tail_integral_bound
    ((by norm_num : (10 : ℝ) ^ (8 : ℕ) ≤ 10 ^ (12 : ℕ)).trans hx) hxb
  have hL : 0 < Real.log x := lt_of_lt_of_le (by norm_num) (log_bounds hx hhi).1
  have hs : 0 < Real.sqrt x := lt_of_lt_of_le (by norm_num) (sqrt_lower hx)
  have hInvL : 1 / Real.log x ≤ (1 / 27 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (log_bounds hx hhi).1
  have hInvS : 0.01 / Real.sqrt x ≤ (0.01 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sqrt_lower hx)
  have hC : (1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x ≤ 0.06 := by
    linarith only [hInvL, hInvS]
  exact h.trans (add_le_add (div_le_div_of_nonneg_right hC (mul_pos hs hL).le) le_rfl)

theorem mertens_neg_E2p_le_psi_endpoint {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    -(Mertens.E₂p x) ≤ (x - Chebyshev.psi x) * GoldbachMertensSum.w x -
      0.78 / (Real.sqrt x * Real.log x) := by
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ (12 : ℕ)).trans hx
  have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hPtail : Tendsto (fun b : ℝ => 1.9 / (Real.sqrt b * Real.log b)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ => 1.9 / Real.sqrt b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h := h1.mul h2
    simp only [mul_zero] at h
    exact h.congr (fun b => by ring)
  have htend : Tendsto (fun b : ℝ => -Mertens.E₂p b + (Chebyshev.theta b - b) * w b +
      (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) +
      1.9 / (Real.sqrt b * Real.log b) +
      ((x - Chebyshev.psi x) * w x - 0.78 / (Real.sqrt x * Real.log x))) atTop
      (𝓝 ((x - Chebyshev.psi x) * w x - 0.78 / (Real.sqrt x * Real.log x))) := by
    simpa using (((hE.neg.add tendsto_theta_boundary).add tendsto_zero_tail_b).add hPtail).add
      (tendsto_const_nhds (x := (x - Chebyshev.psi x) * w x - 0.78 / (Real.sqrt x * Real.log x)))
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop x] with b hxb
  have hA := abel_error hx2 hxb
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => h) hx2 hxb
  have hdecomp : (∫ t in x..b, (Chebyshev.theta t - t) * g t) =
      (∫ t in x..b, (Chebyshev.psi t - t) * g t) -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) := by
    have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
      simpa only [sub_mul] using hIψ.sub hIt
    have hL2 : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b := by
      simpa only [sub_mul] using hIψ.sub hIθ
    rw [← intervalIntegral.integral_sub hL1 hL2]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  have hEnd : (x - Chebyshev.theta x) * w x =
      (x - Chebyshev.psi x) * w x + (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
  have hEq : -Mertens.E₂p x = -Mertens.E₂p b + (Chebyshev.theta b - b) * w b +
      (x - Chebyshev.psi x) * w x + (∫ t in x..b, (Chebyshev.psi t - t) * g t) +
      ((Chebyshev.psi x - Chebyshev.theta x) * w x -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t)) := by
    have hneg : (x - Chebyshev.theta x) * w x = -(Chebyshev.theta x - x) * w x := by ring
    linarith only [hA, hdecomp, hEnd, hneg]
  have hP := prime_power_tail_lower hx hhi hxb
  have hΨ := psi_tail_small hx hhi hxb
  have hC : 0.06 / (Real.sqrt x * Real.log x) + -0.84 / (Real.sqrt x * Real.log x) =
      -(0.78 / (Real.sqrt x * Real.log x)) := by ring
  linarith only [hEq, hP, hΨ, hC]

theorem lower_of_nat_psi
    (hpsi : ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 10 ^ 14 →
      (n : ℝ) - Chebyshev.psi (n : ℝ) ≤ (2964e-9 : ℝ) * (n : ℝ))
    {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) < x) (hu : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    Real.log (Real.log x) + MertensLowerTransfer.mertensConstant - 2964e-9 / Real.log x ≤
      MertensLowerTransfer.strictSum x := by
  have hx12 : (10 : ℝ) ^ (12 : ℕ) ≤ x := hx.le
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hs : (1000000 : ℝ) ≤ Real.sqrt x := sqrt_lower hx12
  have hsp : 0 < Real.sqrt x := by linarith only [hs]
  have hlog_hi : Real.log x ≤ 33 := (log_bounds hx12 hu).2
  let n := ⌊x⌋₊
  have hn12 : 10 ^ 12 ≤ n := Nat.le_floor (by exact_mod_cast hx12)
  have hn14 : n ≤ 10 ^ 14 := by
    have h1 : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := (Nat.floor_le hx0.le).trans hu
    exact_mod_cast h1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpsi_n := hpsi n hn12 hn14
  have hpsi_x : x - Chebyshev.psi x ≤ 2964e-9 * x + 1 := by
    rw [Chebyshev.psi_eq_psi_coe_floor x]
    change x - Chebyshev.psi (n : ℝ) ≤ 2964e-9 * x + 1
    linarith only [hpsi_n, hnx, hxn]
  have hscale : 0.78 / (Real.sqrt x * Real.log x) = 0.78 * Real.sqrt x / (x * Real.log x) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    linear_combination -(0.78 * Real.log x) * Real.sq_sqrt hx0.le
  have hE := mertens_neg_E2p_le_psi_endpoint hx12 hu
  have hsuff : -Mertens.E₂p x ≤ 2964e-9 / Real.log x - 1 / x := calc
    _ ≤ (x - Chebyshev.psi x) * GoldbachMertensSum.w x - 0.78 / (Real.sqrt x * Real.log x) := hE
    _ = ((x - Chebyshev.psi x) - 0.78 * Real.sqrt x) / (x * Real.log x) := by
      rw [hscale]; unfold GoldbachMertensSum.w; ring
    _ ≤ (2964e-9 * x - Real.log x) / (x * Real.log x) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hpsi_x, hlog_hi, hs]
    _ = _ := by field_simp
  change -(MertensLowerTransfer.primeSum x - Real.log (Real.log x) - Mertens.M) ≤ _ at hsuff
  rw [← MertensLowerTransfer.constant_eq] at hsuff
  linarith only [hsuff, (MertensLowerTransfer.strict_endpoints x hx0).2]

end Mac47.TailTransfer

end


theorem Carriedac47ff30.main :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → x2 ≤ (10 : ℝ) ^ (14 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
  intro x1 x2 hx12 _hx15 hx14
  exact Mac47.TailTransfer.lower_of_nat_psi Mac47.Exec3.psi_lower_12_14 hx12 hx14
