import Conjectures.Erdos.P1144.Part04
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Conjectures.Erdos.P1144.Part05
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Erdos.P1144.Part01
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Chebyshev
import Conjectures.Erdos.P1144.Part02
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateZetaWindow.lean.
section

open Complex Filter Set Topology

namespace Erdos.Problem1144











noncomputable def harperPoleRemovedZetaInv : ℂ → ℂ :=
  Function.update (fun s ↦ (riemannZeta s)⁻¹) 1 0


theorem continuousAt_harperPoleRemovedZetaInv_one :
    ContinuousAt harperPoleRemovedZetaInv 1 := by
  classical
  rw [harperPoleRemovedZetaInv, continuousAt_update_same]
  have hnum : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
    simpa using (tendsto_id.sub_const (1 : ℂ)).mono_left
      (show 𝓝[≠] (1 : ℂ) ≤ 𝓝 1 from inf_le_left)
  have h := hnum.div riemannZeta_residue_one (by norm_num : (1 : ℂ) ≠ 0)
  simp only [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp [div_eq_mul_inv, mul_inv_rev, hs', mul_comm, mul_left_comm]


theorem continuousOn_harperPoleRemovedZetaInv :
    ContinuousOn harperPoleRemovedZetaInv {s : ℂ | 1 ≤ s.re} := by
  classical
  intro s hs
  by_cases h : s = 1
  · subst s
    exact continuousAt_harperPoleRemovedZetaInv_one.continuousWithinAt
  · apply ContinuousAt.continuousWithinAt
    rw [harperPoleRemovedZetaInv, continuousAt_update_of_ne h]
    exact (differentiableAt_riemannZeta h).continuousAt.inv₀
      (riemannZeta_ne_zero_of_one_le_re hs)



theorem exists_harperZetaInv_boundedHeight :
    ∃ C : ℝ, 0 < C ∧ ∀ (v u : ℝ), v ∈ Icc 1 2 → |u| ≤ 3 →
      1 / ‖riemannZeta (v + u * I)‖ ≤ C := by
  classical
  let K : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (-3 : ℝ) 3
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : K ⊆ {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    exact hs.1.1
  have hc : ContinuousOn (fun s ↦ ‖harperPoleRemovedZetaInv s‖) K :=
    (continuousOn_harperPoleRemovedZetaInv.mono hsub).norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc
  refine ⟨max B (1 / ‖riemannZeta 1‖) + 1, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos
      ((show 0 ≤ 1 / ‖riemannZeta 1‖ by positivity).trans (le_max_right _ _)) zero_lt_one
  · intro v u hv hu
    by_cases h : (v : ℂ) + u * I = 1
    · rw [h]
      exact (le_max_right B (1 / ‖riemannZeta 1‖)).trans (le_add_of_nonneg_right zero_le_one)
    · have hs : (v : ℂ) + u * I ∈ K := by
        simpa [K, Complex.mem_reProdIm, abs_le] using And.intro hv (abs_le.mp hu)
      have hbound := hB (mem_image_of_mem (fun s ↦ ‖harperPoleRemovedZetaInv s‖) hs)
      have hbound' : 1 / ‖riemannZeta (v + u * I)‖ ≤ B := by
        simpa [harperPoleRemovedZetaInv, Function.update_of_ne h, norm_inv] using hbound
      calc
        _ ≤ B := hbound'
        _ ≤ max B (1 / ‖riemannZeta 1‖) := le_max_left _ _
        _ ≤ max B (1 / ‖riemannZeta 1‖) + 1 := by linarith



theorem exists_harperZetaInv_spectralWindow :
    ∃ A : ℝ, A ∈ Ioc 0 (1 / 2) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (H η : ℝ), 0 ≤ H → 0 ≤ η → η < A / Real.log (H + 4) ^ 9 →
      ∀ (v u : ℝ), v ∈ Icc 1 (1 + η) → |u| ≤ H →
        1 / ‖riemannZeta (v + u * I)‖ ≤ C * Real.log (H + 4) ^ 7 := by
  obtain ⟨A, hA, C, hC, hlarge⟩ := ZetaInvBnd
  obtain ⟨B, hB, hsmall⟩ := exists_harperZetaInv_boundedHeight
  refine ⟨A, hA, max B C, lt_max_of_lt_left hB, ?_⟩
  intro H η hH hη hwidth v u hv hu
  have hApos : 0 < A := hA.1
  have hlog : 1 < Real.log (H + 4) := by
    have := logt_gt_one (t := H + 4) (by linarith)
    simpa [abs_of_nonneg (show 0 ≤ H + 4 by linarith)] using this
  have hlog9 : 1 ≤ Real.log (H + 4) ^ 9 := one_le_pow₀ hlog.le
  have hlog7 : 1 ≤ Real.log (H + 4) ^ 7 := one_le_pow₀ hlog.le
  have hwidth_one : η ≤ 1 := by
    have hdiv : A / Real.log (H + 4) ^ 9 ≤ A := by
      exact div_le_self hA.1.le hlog9
    linarith [hA.2]
  by_cases ht : 3 < |u|
  · have hlogu : 0 < Real.log |u| := Real.log_pos (by linarith)
    have hlog_le : Real.log |u| ≤ Real.log (H + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    have hwidth_u : A / Real.log (H + 4) ^ 9 ≤ A / Real.log |u| ^ 9 := by
      gcongr
    have hv' : v ∈ Ico (1 - A / Real.log |u| ^ 9)
        (1 + A / Real.log |u| ^ 9) := by
      constructor
      · have : 0 ≤ A / Real.log |u| ^ 9 := by positivity
        linarith [hv.1]
      · linarith [hv.2]
    have hvReal : v ∈ Ico (1 - A / Real.log |u| ^ (9 : ℝ))
        (1 + A / Real.log |u| ^ (9 : ℝ)) := by
      simpa only [show (9 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast] using hv'
    have hbound := hlarge v u ht hvReal
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast] at hbound
    calc
      _ ≤ C * Real.log |u| ^ 7 := hbound
      _ ≤ max B C * Real.log (H + 4) ^ 7 := by gcongr; exact le_max_right _ _
  · calc
      _ ≤ B := hsmall v u ⟨hv.1, by linarith [hv.2]⟩ (le_of_not_gt ht)
      _ ≤ max B C := le_max_left _ _
      _ ≤ max B C * Real.log (H + 4) ^ 7 :=
        le_mul_of_one_le_right (le_trans hB.le (le_max_left _ _)) hlog7



theorem eventually_harperCandidate_zetaWindow_width
    {A κ : ℝ} (hA : 0 < A) (hκ : 0 ≤ κ) :
    ∀ᶠ T : ℝ in atTop,
      0 ≤ 2 * κ * Real.log (Real.log T) / T ∧
      2 * κ * Real.log (Real.log T) / T <
        A / Real.log (2 * Real.log T ^ 2 + 4) ^ 9 := by
  have hvanish : Tendsto (fun T : ℝ ↦
      (2 * κ * 3 ^ 9) * (Real.log T ^ 10 / T)) atTop (𝓝 0) := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 10)).tendsto_div_nhds_zero
    simpa only [id_eq, mul_zero] using h.const_mul (2 * κ * 3 ^ 9)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hvanish.eventually (gt_mem_nhds hA)]
    with T hT hlogT hbound
  have hTpos : 0 < T := by linarith
  have hlogTnonneg : 0 ≤ Real.log T := by linarith
  have hloglog : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlogT
  have hargpos : 1 < 2 * Real.log T ^ 2 + 4 := by nlinarith [sq_nonneg (Real.log T)]
  have harglog : 0 < Real.log (2 * Real.log T ^ 2 + 4) := Real.log_pos hargpos
  have hpoly : 2 * T ^ 2 + 4 ≤ T ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg T) (show 0 ≤ T - 3 by linarith)]
  have harg : 2 * Real.log T ^ 2 + 4 ≤ T ^ 3 := by
    calc
      _ ≤ 2 * T ^ 2 + 4 := by gcongr; exact Real.log_le_self hTpos.le
      _ ≤ T ^ 3 := hpoly
  have hlogarg : Real.log (2 * Real.log T ^ 2 + 4) ≤ 3 * Real.log T := by
    calc
      _ ≤ Real.log (T ^ 3) := Real.log_le_log (by positivity) harg
      _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
  constructor
  · positivity
  · apply (lt_div_iff₀ (pow_pos harglog 9)).2
    calc
      _ ≤ 2 * κ * Real.log T / T * (3 * Real.log T) ^ 9 := by
        gcongr
        exact Real.log_le_self hTpos.le
      _ = (2 * κ * 3 ^ 9) * (Real.log T ^ 10 / T) := by ring
      _ < A := hbound



theorem exists_harperZetaInv_candidateWindow :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ), 0 ≤ κ →
      ∀ᶠ T : ℝ in atTop, ∀ (v u : ℝ),
        v ∈ Icc 1 (1 + 2 * κ * Real.log (Real.log T) / T) →
        |u| ≤ 2 * Real.log T ^ 2 →
        1 / ‖riemannZeta (v + u * I)‖ ≤
          C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7 := by
  obtain ⟨A, hA, C, hC, hwindow⟩ := exists_harperZetaInv_spectralWindow
  refine ⟨C, hC, fun κ hκ ↦ ?_⟩
  filter_upwards [eventually_harperCandidate_zetaWindow_width hA.1 hκ] with T hT
  exact hwindow (2 * Real.log T ^ 2) (2 * κ * Real.log (Real.log T) / T)
    (by positivity) hT.1 hT.2

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateZetaUpper.lean.
section

open Complex Filter Set Topology MeasureTheory

namespace Erdos.Problem1144

noncomputable section


def candidatePoleRemovedZetaResidue : ℂ → ℂ :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem continuous_candidatePoleRemovedZetaResidue :
    Continuous candidatePoleRemovedZetaResidue := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 1
  · subst s
    rw [candidatePoleRemovedZetaResidue, continuousAt_update_same]
    exact riemannZeta_residue_one
  · rw [candidatePoleRemovedZetaResidue, continuousAt_update_of_ne hs]
    exact (continuousAt_id.sub continuousAt_const).mul
      (differentiableAt_riemannZeta hs).continuousAt


theorem candidate_exists_zeta_upper_bounded_height :
    ∃ C : ℝ, 0 < C ∧ ∀ (v u : ℝ), v ∈ Icc 1 2 → |u| ≤ 3 →
      (v : ℂ) + u * I ≠ 1 →
      ‖riemannZeta (v + u * I)‖ ≤ C / ‖(v : ℂ) + u * I - 1‖ := by
  let K : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (-3 : ℝ) 3
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    continuous_candidatePoleRemovedZetaResidue.norm.continuousOn
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro v u hv hu hs
  have hz : (v : ℂ) + u * I ∈ K := by
    simpa [K, Complex.mem_reProdIm] using And.intro hv (abs_le.mp hu)
  have hb := hB (mem_image_of_mem (fun z => ‖candidatePoleRemovedZetaResidue z‖) hz)
  simp only [candidatePoleRemovedZetaResidue, Function.update_of_ne hs, norm_mul] at hb
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs))).mpr
  nlinarith [le_max_left B (0 : ℝ)]



theorem candidate_exists_zeta_upper_large_height :
    ∃ C : ℝ, 0 < C ∧ ∀ (v u : ℝ), v ∈ Icc 1 2 → 3 < |u| →
      ‖riemannZeta (v + u * I)‖ ≤ C * Real.log |u| := by
  obtain ⟨A, hA, C, hC, hbound⟩ := ZetaUpperBnd
  refine ⟨C, hC, ?_⟩
  intro v u hv hu
  apply hbound v u hu
  refine ⟨?_, hv.2⟩
  have hlog : 0 < Real.log |u| := Real.log_pos (by linarith)
  have hnonneg : 0 ≤ A / Real.log |u| := div_nonneg hA.1.le hlog.le
  linarith [hv.1]



theorem candidate_exists_shifted_zeta_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ t : ℝ,
      (|t| ≤ 3 / 2 →
        ‖riemannZeta ((1 + 2 * σ : ℝ) + (2 * t : ℝ) * I)‖ ≤ C / (σ + |t|)) ∧
      (3 / 2 < |t| →
        ‖riemannZeta ((1 + 2 * σ : ℝ) + (2 * t : ℝ) * I)‖ ≤
          C * Real.log (2 * |t|)) := by
  obtain ⟨C₀, hC₀, hb⟩ := candidate_exists_zeta_upper_bounded_height
  obtain ⟨C₁, hC₁, hh⟩ := candidate_exists_zeta_upper_large_height
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro σ hσ t
  have hσpos := hσ.1
  have hv : 1 + 2 * σ ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hs : ((1 + 2 * σ : ℝ) : ℂ) + (2 * t : ℝ) * I ≠ 1 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith [hσ.1]
  constructor
  · intro ht
    have h := hb (1 + 2 * σ) (2 * t) hv
      (by rw [abs_mul]; norm_num; linarith) hs
    have hnorm : σ + |t| ≤ ‖((1 + 2 * σ : ℝ) : ℂ) + (2 * t : ℝ) * I - 1‖ := by
      have hr := Complex.abs_re_le_norm (((1 + 2 * σ : ℝ) : ℂ) + (2 * t : ℝ) * I - 1)
      have hi := Complex.abs_im_le_norm (((1 + 2 * σ : ℝ) : ℂ) + (2 * t : ℝ) * I - 1)
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul,
        sub_zero, add_zero, Complex.one_re, add_sub_cancel_left, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hσ.1] at hr
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
        (add_zero), zero_add, Complex.one_im, sub_zero, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
      linarith
    exact h.trans ((div_le_div_of_nonneg_left hC₀.le (by positivity) hnorm).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro ht
    have hu : 3 < |2 * t| := by rw [abs_mul]; norm_num; linarith
    have h := hh (1 + 2 * σ) (2 * t) hv hu
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.log_nonneg (by linarith)))



theorem candidate_exists_shifted_zeta_power_upper {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ t : ℝ, η ≤ |t| →
      ‖riemannZeta ((1 + 2 * σ : ℝ) + (2 * t : ℝ) * I)‖ ≤
        C * (1 + t ^ 2) ^ (1 / 8 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := candidate_exists_shifted_zeta_upper
  refine ⟨max (C / η) (8 * C), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro σ hσ t ht
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hr : 1 ≤ (1 + t ^ 2) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg t]) (by norm_num)
  by_cases hsmall : |t| ≤ 3 / 2
  · refine ((hbound σ hσ t).1 hsmall).trans ?_
    have hd : C / (σ + |t|) ≤ C / η :=
      div_le_div_of_nonneg_left hC.le hη (by linarith [hσ.1])
    exact hd.trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_trans (by positivity : (0 : ℝ) ≤ C / η)
        (le_max_left _ _)) hr))
  · have hh := (hbound σ hσ t).2 (lt_of_not_ge hsmall)
    have hl := Real.log_le_rpow_div (x := 2 * |t|) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 8)
    have habs : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hpow : (2 * |t|) ^ (1 / 8 : ℝ) ≤ (1 + t ^ 2) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) habs (by norm_num)
    have hl' : Real.log (2 * |t|) ≤ 8 * (1 + t ^ 2) ^ (1 / 8 : ℝ) := by linarith
    calc
      _ ≤ C * Real.log (2 * |t|) := hh
      _ ≤ (8 * C) * (1 + t ^ 2) ^ (1 / 8 : ℝ) := by nlinarith [hC]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)



def candidateCompleteZetaWeight (σ t : ℝ) : ℝ :=
  ‖riemannZeta ((1 + 2 * σ : ℝ) + (2 * t : ℝ) * I)‖ ^ 2 /
    ((1 / 2 + σ) ^ 2 + t ^ 2)

theorem candidateCompleteZetaWeight_nonneg (σ t : ℝ) :
    0 ≤ candidateCompleteZetaWeight σ t := by unfold candidateCompleteZetaWeight; positivity



theorem candidate_complete_zeta_weight_integrable_majorant {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ t, 0 ≤ g t) ∧
      ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ t, η ≤ |t| →
        candidateCompleteZetaWeight σ t ≤ g t := by
  obtain ⟨C, hC, hb⟩ := candidate_exists_shifted_zeta_power_upper hη
  let g : ℝ → ℝ := fun t => 4 * C ^ 2 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ))
  have hi : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) := by
    have hi0 := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := 3 / 2) (by norm_num))
    norm_num at hi0
    exact hi0
  refine ⟨g, hi.const_mul _, fun t => by dsimp [g]; positivity, ?_⟩
  intro σ hσ t ht
  have hσpos := hσ.1
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hd : 0 < (1 / 2 + σ) ^ 2 + t ^ 2 := by positivity
  have hden : (1 + t ^ 2) / 4 ≤ (1 / 2 + σ) ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg t]
  have hnum := pow_le_pow_left₀ (norm_nonneg _) (hb σ hσ t ht) 2
  have hpow : ((1 + t ^ 2) ^ (1 / 8 : ℝ)) ^ 2 = (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [mul_pow, hpow] at hnum
  have he : (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2) =
      (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    have he0 := (Real.rpow_sub hp (1 / 4 : ℝ) 1).symm
    norm_num at he0
    exact he0
  unfold candidateCompleteZetaWeight
  calc
    _ ≤ (C ^ 2 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) / ((1 / 2 + σ) ^ 2 + t ^ 2) :=
      div_le_div_of_nonneg_right hnum hd.le
    _ ≤ (C ^ 2 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) / ((1 + t ^ 2) / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = g t := by
      dsimp [g]
      rw [← he]
      field_simp

theorem continuous_candidateCompleteZetaWeight {σ : ℝ} (hσ : 0 < σ) :
    Continuous (candidateCompleteZetaWeight σ) := by
  have hz : Continuous (fun t : ℝ =>
      riemannZeta ((1 + 2 * σ : ℝ) + (2 * t : ℝ) * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne : ((1 + 2 * σ : ℝ) : ℂ) + (2 * t : ℝ) * I ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith
    have hf : ContinuousAt
        (fun u : ℝ => ((1 + 2 * σ : ℝ) : ℂ) + (2 * u : ℝ) * I) t := by fun_prop
    exact ContinuousAt.comp
      (g := riemannZeta)
      (f := fun u : ℝ => ((1 + 2 * σ : ℝ) : ℂ) + (2 * u : ℝ) * I)
      (differentiableAt_riemannZeta hne).continuousAt hf
  exact (hz.norm.pow 2).div (by fun_prop)
    (fun t => ne_of_gt (by positivity : 0 < (1 / 2 + σ) ^ 2 + t ^ 2))



theorem candidate_complete_zeta_weight_high_integral_bounded {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 2),
      IntegrableOn (candidateCompleteZetaWeight σ) {t | η ≤ |t|} ∧
      (∫ t in {t | η ≤ |t|}, candidateCompleteZetaWeight σ t) ≤ C := by
  obtain ⟨g, hi, hg, hb⟩ := candidate_complete_zeta_weight_integrable_majorant hη
  have hE : MeasurableSet {t : ℝ | η ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
  refine ⟨∫ t, g t, integral_nonneg hg, ?_⟩
  intro σ hσ
  have hf : IntegrableOn (candidateCompleteZetaWeight σ) {t | η ≤ |t|} := by
    apply hi.integrableOn.mono'
      (continuous_candidateCompleteZetaWeight hσ.1).measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hE] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (candidateCompleteZetaWeight_nonneg σ t)]
      using hb σ hσ t ht
  refine ⟨hf, (setIntegral_mono_on hf hi.integrableOn hE (hb σ hσ)).trans ?_⟩
  exact setIntegral_le_integral hi (ae_of_all _ hg)



theorem candidate_complete_zeta_weight_central_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ t : ℝ, |t| ≤ 3 / 2 →
      candidateCompleteZetaWeight σ t ≤ C / (σ + |t|) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := candidate_exists_shifted_zeta_upper
  refine ⟨4 * C ^ 2, by positivity, ?_⟩
  intro σ hσ t ht
  have hσpos := hσ.1
  have hd : 0 < (1 / 2 + σ) ^ 2 + t ^ 2 := by positivity
  have hden : (1 / 4 : ℝ) ≤ (1 / 2 + σ) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hnum := pow_le_pow_left₀ (norm_nonneg _) ((hb σ hσ t).1 ht) 2
  unfold candidateCompleteZetaWeight
  calc
    _ ≤ (C / (σ + |t|)) ^ 2 / ((1 / 2 + σ) ^ 2 + t ^ 2) :=
      div_le_div_of_nonneg_right hnum hd.le
    _ ≤ (C / (σ + |t|)) ^ 2 / (1 / 4) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
    _ = _ := by rw [div_pow]; ring

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/ConditionalFiber.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520

open Filtration



noncomputable def finiteCoinFiberIntegral (t : Finset ℕ) (F : Omega → ℝ)
    (omega : Omega) : ℝ :=
  ∫ eta : t → Bool, F (Function.updateFinset omega t eta)
    ∂Measure.pi (fun _ : t => coin)

lemma measurable_restrict_piFinset (s : Finset ℕ) :
    Measurable[piFinset s] (s.restrict : Omega → (s → Bool)) := by
  rw [piFinset_eq_comap_restrict]
  exact Measurable.of_comap_le le_rfl



lemma measurable_updateFinset_piFinset {s t : Finset ℕ} (eta : t → Bool) :
    Measurable[piFinset s, piFinset (s ∪ t)]
      (fun omega : Omega => Function.updateFinset omega t eta) := by
  have hrest : Measurable[piFinset s]
      (fun omega : Omega =>
        (s ∪ t).restrict (Function.updateFinset omega t eta)) := by
    rw [@measurable_pi_iff Omega ↥(s ∪ t) (fun _ => Bool) (piFinset s)]
    intro i
    by_cases hit : (i : ℕ) ∈ t
    · have heq :
          (fun omega : Omega =>
            (s ∪ t).restrict (Function.updateFinset omega t eta) i) =
            fun _ => eta ⟨i, hit⟩ := by
        funext omega
        simp [Function.updateFinset, hit]
      rw [heq]
      exact measurable_const
    · have his : (i : ℕ) ∈ s := by
        rcases Finset.mem_union.mp i.property with hi | hi
        · exact hi
        · exact (hit hi).elim
      have heq :
          (fun omega : Omega =>
            (s ∪ t).restrict (Function.updateFinset omega t eta) i) =
            fun omega => s.restrict omega ⟨i, his⟩ := by
        funext omega
        simp [Function.updateFinset, hit]
      rw [heq]
      exact (measurable_pi_apply ⟨i, his⟩).comp
        (measurable_restrict_piFinset s)
  apply Measurable.of_comap_le
  rw [piFinset_eq_comap_restrict, piFinset_eq_comap_restrict, MeasurableSpace.comap_comp]
  have hm := hrest.comap_le
  rw [piFinset_eq_comap_restrict] at hm
  exact hm

lemma stronglyMeasurable_updateFinset_of_piFinset_union {s t : Finset ℕ}
    {F : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset (s ∪ t)] F) (eta : t → Bool) :
    StronglyMeasurable[piFinset s]
      (fun omega => F (Function.updateFinset omega t eta)) := by
  exact hF.comp_measurable (measurable_updateFinset_piFinset eta)


lemma stronglyMeasurable_finiteCoinFiberIntegral {s t : Finset ℕ}
    {F : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset (s ∪ t)] F) :
    StronglyMeasurable[piFinset s] (finiteCoinFiberIntegral t F) := by
  rw [show finiteCoinFiberIntegral t F = fun omega =>
      fintypeAverage (fun eta : t → Bool =>
        F (Function.updateFinset omega t eta)) by
    funext omega
    rw [finiteCoinFiberIntegral, integral_coin_eq_fintypeAverage]]
  unfold fintypeAverage
  apply StronglyMeasurable.div
  · exact Finset.univ.stronglyMeasurable_fun_sum fun eta _heta =>
      stronglyMeasurable_updateFinset_of_piFinset_union hF eta
  · exact stronglyMeasurable_const



lemma integral_updateFinset_union {s t : Finset ℕ} (hst : Disjoint s t)
    (F : Omega → ℝ) (base : Omega) :
    (∫ old : s → Bool,
        ∫ fresh : t → Bool,
          F (Function.updateFinset
            (Function.updateFinset base s old) t fresh)
          ∂Measure.pi (fun _ : t => coin)
      ∂Measure.pi (fun _ : s => coin)) =
      ∫ both : ↥(s ∪ t) → Bool,
        F (Function.updateFinset base (s ∪ t) both)
        ∂Measure.pi (fun _ : ↥(s ∪ t) => coin) := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ => Bool) hst
  let G : ((s → Bool) × (t → Bool)) → ℝ := fun p =>
    F (Function.updateFinset
      (Function.updateFinset base s p.1) t p.2)
  have hG : Integrable G
      ((Measure.pi (fun _ : s => coin)).prod
        (Measure.pi (fun _ : t => coin))) := Integrable.of_finite
  calc
    (∫ old : s → Bool,
        ∫ fresh : t → Bool,
          F (Function.updateFinset
            (Function.updateFinset base s old) t fresh)
          ∂Measure.pi (fun _ : t => coin)
      ∂Measure.pi (fun _ : s => coin)) =
        ∫ p, G p
          ∂((Measure.pi (fun _ : s => coin)).prod
            (Measure.pi (fun _ : t => coin))) :=
      (integral_prod G hG).symm
    _ = ∫ p,
          F (Function.updateFinset base (s ∪ t) (e p))
          ∂((Measure.pi (fun _ : s => coin)).prod
            (Measure.pi (fun _ : t => coin))) := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        exact congrArg F (Function.updateFinset_updateFinset hst)
    _ = ∫ both : ↥(s ∪ t) → Bool,
          F (Function.updateFinset base (s ∪ t) both)
          ∂Measure.pi (fun _ : ↥(s ∪ t) => coin) := by
      exact (measurePreserving_piFinsetUnion hst (fun _ : ℕ => coin)).integral_comp'
        (fun both => F (Function.updateFinset base (s ∪ t) both))



theorem integral_finiteCoinFiberIntegral_eq {s t : Finset ℕ}
    (hst : Disjoint s t) {F : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset (s ∪ t)] F) :
    ∫ omega, finiteCoinFiberIntegral t F omega ∂μ =
      ∫ omega, F omega ∂μ := by
  let base : Omega := fun _ => false
  have hleft := integral_infinitePi_of_piFinset
    (μ := fun _ : ℕ => coin)
    (stronglyMeasurable_finiteCoinFiberIntegral hF) base
  have hright := integral_infinitePi_of_piFinset
    (μ := fun _ : ℕ => coin) hF base
  rw [show (∫ omega, finiteCoinFiberIntegral t F omega ∂μ) =
      ∫ old : s → Bool,
        finiteCoinFiberIntegral t F
          (Function.updateFinset base s old)
        ∂Measure.pi (fun _ : s => coin) by simpa only [μ] using hleft]
  rw [show (∫ omega, F omega ∂μ) =
      ∫ both : ↥(s ∪ t) → Bool,
        F (Function.updateFinset base (s ∪ t) both)
        ∂Measure.pi (fun _ : ↥(s ∪ t) => coin) by
      simpa only [μ] using hright]
  exact integral_updateFinset_union hst F base



theorem integrable_of_stronglyMeasurable_piFinset {s : Finset ℕ}
    {F : Omega → ℝ} (hF : StronglyMeasurable[piFinset s] F) :
    Integrable F μ := by
  let base : Omega := fun _ => false
  let C : ℝ := ∑ eta : s → Bool,
    |F (Function.updateFinset base s eta)|
  have hdep : DependsOn F (s : Set ℕ) :=
    hF.dependsOn_of_piFinset
  have hbound : ∀ omega : Omega, ‖F omega‖ ≤ C := by
    intro omega
    have heq : F omega =
        F (Function.updateFinset base s (s.restrict omega)) := by
      apply hdep
      intro i hi
      have hi' : i ∈ s := hi
      simp [Function.updateFinset, hi']
    rw [heq, Real.norm_eq_abs]
    exact Finset.single_le_sum
      (fun eta _heta => abs_nonneg
        (F (Function.updateFinset base s eta)))
      (Finset.mem_univ (s.restrict omega))
  apply Integrable.of_bound
    ((hF.mono (piFinset.le s)).aestronglyMeasurable) C
  exact ae_of_all μ hbound



lemma mem_updateFinset_iff_of_measurableSet_piFinset {s t : Finset ℕ}
    (hst : Disjoint s t) {A : Set Omega}
    (hA : MeasurableSet[piFinset s] A) (omega : Omega) (eta : t → Bool) :
    Function.updateFinset omega t eta ∈ A ↔ omega ∈ A := by
  let I : Omega → ℝ := A.indicator fun _ => 1
  have hI : StronglyMeasurable[piFinset s] I := by
    exact stronglyMeasurable_const.indicator hA
  have hdep : DependsOn I (s : Set ℕ) := hI.dependsOn_of_piFinset
  have heq : I (Function.updateFinset omega t eta) = I omega := by
    apply hdep
    intro i hi
    have hi' : i ∈ s := hi
    have hit : i ∉ t := fun hit => Finset.disjoint_left.mp hst hi' hit
    simp [Function.updateFinset, hit]
  constructor
  · intro hup
    by_contra hω
    simp [I, Set.indicator_of_mem hup, Set.indicator_of_notMem hω] at heq
  · intro hω
    by_contra hup
    simp [I, Set.indicator_of_notMem hup, Set.indicator_of_mem hω] at heq



lemma finiteCoinFiberIntegral_indicator {s t : Finset ℕ}
    (hst : Disjoint s t) {A : Set Omega}
    (hA : MeasurableSet[piFinset s] A) (F : Omega → ℝ) (omega : Omega) :
    finiteCoinFiberIntegral t (A.indicator F) omega =
      A.indicator (finiteCoinFiberIntegral t F) omega := by
  by_cases hω : omega ∈ A
  · rw [Set.indicator_of_mem hω]
    unfold finiteCoinFiberIntegral
    apply integral_congr_ae
    exact ae_of_all _ fun eta => by
      change A.indicator F (Function.updateFinset omega t eta) =
        F (Function.updateFinset omega t eta)
      rw [Set.indicator_of_mem
        ((mem_updateFinset_iff_of_measurableSet_piFinset hst hA omega eta).2 hω)]
  · rw [Set.indicator_of_notMem hω]
    unfold finiteCoinFiberIntegral
    have hzero : (fun eta : t → Bool =>
        A.indicator F (Function.updateFinset omega t eta)) = 0 := by
      funext eta
      have hnot : Function.updateFinset omega t eta ∉ A := fun hup => hω <|
        (mem_updateFinset_iff_of_measurableSet_piFinset hst hA omega eta).1 hup
      simp [Set.indicator_of_notMem hnot]
    rw [hzero]
    simp



theorem setIntegral_finiteCoinFiberIntegral_eq {s t : Finset ℕ}
    (hst : Disjoint s t) {F : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset (s ∪ t)] F)
    {A : Set Omega} (hA : MeasurableSet[piFinset s] A) :
    ∫ omega in A, finiteCoinFiberIntegral t F omega ∂μ =
      ∫ omega in A, F omega ∂μ := by
  have hAambient : MeasurableSet A := (piFinset.le s) A hA
  have hAunion : MeasurableSet[piFinset (s ∪ t)] A :=
    (piFinset.mono Finset.subset_union_left) A hA
  have hIndicator :
      StronglyMeasurable[piFinset (s ∪ t)] (A.indicator F) :=
    hF.indicator hAunion
  rw [← integral_indicator hAambient, ← integral_indicator hAambient]
  rw [← integral_finiteCoinFiberIntegral_eq hst hIndicator]
  apply integral_congr_ae
  exact ae_of_all μ fun omega =>
    (finiteCoinFiberIntegral_indicator hst hA F omega).symm




theorem finiteCoinFiberIntegral_ae_eq_condExp {s t : Finset ℕ}
    (hst : Disjoint s t) {F : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset (s ∪ t)] F) :
    finiteCoinFiberIntegral t F =ᵐ[μ] μ[F | piFinset s] := by
  let G := finiteCoinFiberIntegral t F
  have hG : StronglyMeasurable[piFinset s] G :=
    stronglyMeasurable_finiteCoinFiberIntegral hF
  have hFint : Integrable F μ :=
    integrable_of_stronglyMeasurable_piFinset hF
  have hGint : Integrable G μ :=
    integrable_of_stronglyMeasurable_piFinset hG
  apply ae_eq_condExp_of_forall_setIntegral_eq (piFinset.le s) hFint
  · intro A _hA _hAfin
    exact hGint.integrableOn
  · intro A hA _hAfin
    exact setIntegral_finiteCoinFiberIntegral_eq hst hF hA
  · exact hG.aestronglyMeasurable



theorem finiteCoinAverage_updateFinset_ae_eq_condExp {s t : Finset ℕ}
    (hst : Disjoint s t) {F : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset (s ∪ t)] F) :
    (fun omega => fintypeAverage (fun eta : t → Bool =>
      F (Function.updateFinset omega t eta))) =ᵐ[μ]
        μ[F | piFinset s] := by
  have heq : (fun omega => fintypeAverage (fun eta : t → Bool =>
      F (Function.updateFinset omega t eta))) =
      finiteCoinFiberIntegral t F := by
    funext omega
    rw [finiteCoinFiberIntegral, integral_coin_eq_fintypeAverage]
  rw [heq]
  exact finiteCoinFiberIntegral_ae_eq_condExp hst hF



theorem condExp_le_of_finiteCoinFiberIntegral_le {s t : Finset ℕ}
    (hst : Disjoint s t) {F B : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset (s ∪ t)] F)
    (hbound : ∀ omega, finiteCoinFiberIntegral t F omega ≤ B omega) :
    μ[F | piFinset s] ≤ᵐ[μ] B := by
  filter_upwards [finiteCoinFiberIntegral_ae_eq_condExp hst hF] with omega heq
  rw [← heq]
  exact hbound omega



theorem freshPrimeFiberIntegral_ae_eq_condExp {a b : ℕ} {F : Omega → ℝ}
    (hF : StronglyMeasurable[piFinset
      ((a + 1).primesBelow ∪ freshPrimes a b)] F) :
    finiteCoinFiberIntegral (freshPrimes a b) F =ᵐ[μ]
      μ[F | piFinset ((a + 1).primesBelow)] := by
  exact finiteCoinFiberIntegral_ae_eq_condExp
    (primesBelow_succ_disjoint_freshPrimes a b) hF

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/SmoothSecondMoment.lean.
section

open Finset MeasureTheory
open scoped BigOperators

namespace Erdos
namespace Problem520










theorem Ψ_zeroPrimeCutoff (omega : Omega) (z : ℕ) :
    Ψ omega z 0 = if 1 ≤ z then 1 else 0 := by
  have hprimes : (1 : ℕ).primesBelow = ∅ := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.notMem_empty, iff_false]
    rintro ⟨hp, hprime⟩
    have hone := hprime.one_lt
    omega
  have hsets : squarefreeSmoothSets z 0 =
      if 1 ≤ z then {∅} else ∅ := by
    unfold squarefreeSmoothSets
    by_cases hz : 1 ≤ z
    · simp [freshProduct, hprimes, hz]
    · have hz0 : z = 0 := by omega
      subst z
      simp [freshProduct, hprimes]
  rw [Ψ_eq_sum_squarefreeSmoothSets, hsets]
  split <;> simp [freshCharacter]

theorem freshPrimes_zero_left (y : ℕ) :
    freshPrimes 0 y = (y + 1).primesBelow := by
  ext p
  simp only [mem_freshPrimes, Nat.mem_primesBelow]
  constructor
  · rintro ⟨hp, _hp0, hpy⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hpy, hp⟩
    exact ⟨hp, hp.pos, by omega⟩

theorem frozenFreshWalshExpansion_zero_left
    (old omega : Omega) (z y : ℕ) :
    frozenFreshWalshExpansion old z 0 y omega = Ψ omega z y := by
  rw [Ψ_eq_freshWalshExpansion omega z (Nat.zero_le y)]
  unfold frozenFreshWalshExpansion freshWalshExpansion freshCoefficient
  apply Finset.sum_congr rfl
  intro S _hS
  rw [Ψ_zeroPrimeCutoff old, Ψ_zeroPrimeCutoff omega]

theorem freshCoefficient_zero_energy (old : Omega) (z y : ℕ) :
    (∑ A ∈ (freshPrimes 0 y).powerset,
        freshCoefficient old z 0 A ^ 2) =
      (squarefreeSmoothSets z y).card := by
  rw [freshPrimes_zero_left]
  unfold squarefreeSmoothSets
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro A hA
  have hprime : ∀ p ∈ A, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primesBelow
      (Finset.mem_powerset.mp hA hp)
  have hprodPos : 0 < freshProduct A := freshProduct_pos_of_primes hprime
  unfold freshCoefficient
  rw [Ψ_zeroPrimeCutoff]
  have hdiv : 1 ≤ z / freshProduct A ↔ freshProduct A ≤ z := by
    rw [Nat.le_div_iff_mul_le hprodPos]
    simp
  by_cases hle : freshProduct A ≤ z
  · simp [hdiv.mpr hle, hle]
  · simp [hdiv, hle]



theorem integral_sq_Ψ_le_card_squarefreeSmoothSets
    (z y : ℕ) :
    (∫ omega, |Ψ omega z y| ^ 2 ∂μ) ≤
      (squarefreeSmoothSets z y).card := by
  let old : Omega := fun _ => false
  have hbonami := frozenFreshWalshExpansion_bonami_integral
    1 (by norm_num) old z 0 y
  norm_num at hbonami
  rw [freshCoefficient_zero_energy old z y] at hbonami
  simpa only [frozenFreshWalshExpansion_zero_left, sq_abs] using hbonami

theorem card_squarefreeSmoothSets_le_smoothNumbersUpTo (z y : ℕ) :
    (squarefreeSmoothSets z y).card ≤
      (Nat.smoothNumbersUpTo z (y + 1)).card := by
  apply Finset.card_le_card_of_injOn freshProduct
  · intro S hS
    rw [Finset.mem_coe, Nat.mem_smoothNumbersUpTo]
    have hmem := mem_squarefreeSmoothSets.mp hS
    have hprime : ∀ p ∈ S, p.Prime := by
      intro p hp
      exact Nat.prime_of_mem_primesBelow (hmem.1 hp)
    refine ⟨hmem.2, Nat.mem_smoothNumbers_of_primeFactors_subset ?_ ?_⟩
    · exact (freshProduct_pos_of_primes hprime).ne'
    · rw [freshProduct_primeFactors hprime]
      exact hmem.1.trans (Finset.filter_subset _ _)
  · intro S hS T hT hEq
    have hmemS := mem_squarefreeSmoothSets.mp hS
    have hmemT := mem_squarefreeSmoothSets.mp hT
    have hprimeS : ∀ p ∈ S, p.Prime := by
      intro p hp
      exact Nat.prime_of_mem_primesBelow (hmemS.1 hp)
    have hprimeT : ∀ p ∈ T, p.Prime := by
      intro p hp
      exact Nat.prime_of_mem_primesBelow (hmemT.1 hp)
    calc
      S = (freshProduct S).primeFactors :=
        (freshProduct_primeFactors hprimeS).symm
      _ = (freshProduct T).primeFactors := congrArg Nat.primeFactors hEq
      _ = T := freshProduct_primeFactors hprimeT


theorem integral_sq_Ψ_le_smoothNumbersUpTo_card (z y : ℕ) :
    (∫ omega, |Ψ omega z y| ^ 2 ∂μ) ≤
      (Nat.smoothNumbersUpTo z (y + 1)).card := by
  exact (integral_sq_Ψ_le_card_squarefreeSmoothSets z y).trans
    (by exact_mod_cast card_squarefreeSmoothSets_le_smoothNumbersUpTo z y)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichHypercontractive.lean.
section

open Finset MeasureTheory
open scoped ArithmeticFunction.zeta BigOperators ENNReal

namespace Erdos
namespace Problem520










open ArithmeticFunction




theorem orderedDivisorCount_isMultiplicative (m : ℕ) :
    IsMultiplicative (ζ ^ m : ArithmeticFunction ℕ) := by
  induction m with
  | zero =>
      simpa only [pow_zero] using
        (isMultiplicative_one : IsMultiplicative (1 : ArithmeticFunction ℕ))
  | succ m ih =>
      rw [pow_succ]
      exact ih.mul isMultiplicative_zeta


theorem orderedDivisorCount_prime (m : ℕ) {p : ℕ} (hp : p.Prime) :
    orderedDivisorCount m p = m := by
  induction m with
  | zero =>
      simp [orderedDivisorCount, hp.ne_one]
  | succ m ih =>
      rw [orderedDivisorCount_succ, hp.divisors]
      have hone : orderedDivisorCount m 1 = 1 :=
        (orderedDivisorCount_isMultiplicative m).map_one
      rw [Finset.sum_insert (by simpa using hp.ne_one.symm)]
      simp [hone, ih]
      omega



theorem orderedDivisorCount_freshProduct (m : ℕ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    orderedDivisorCount m (freshProduct S) = m ^ S.card := by
  change (ζ ^ m : ArithmeticFunction ℕ) (∏ p ∈ S, p) = m ^ S.card
  rw [(orderedDivisorCount_isMultiplicative m).map_prod_of_prime S hS]
  calc
    (∏ p ∈ S, (ζ ^ m : ArithmeticFunction ℕ) p) =
        ∏ p ∈ S, m := by
      apply Finset.prod_congr rfl
      intro p hp
      simpa only [orderedDivisorCount] using
        orderedDivisorCount_prime m (hS p hp)
    _ = m ^ S.card := by simp


theorem orderedDivisorCount_eq_pow_card_primeFactors_of_squarefree
    (m : ℕ) {n : ℕ} (hn : Squarefree n) :
    orderedDivisorCount m n = m ^ n.primeFactors.card := by
  have hprime : ∀ p ∈ n.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  calc
    orderedDivisorCount m n =
        orderedDivisorCount m (freshProduct n.primeFactors) := by
      rw [freshProduct, Nat.prod_primeFactors_of_squarefree hn]
    _ = m ^ n.primeFactors.card :=
      orderedDivisorCount_freshProduct m hprime





def caichSquarefreeEncoding (x : ℕ) (s : Finset ℕ) : Finset (Finset ℕ) :=
  ((x + 1).primesBelow.powerset).filter fun S => freshProduct S ∈ s


theorem sum_squarefree_filter_eq_sum_caichSquarefreeEncoding
    (x : ℕ) (s : Finset ℕ) (F : ℕ → ℝ)
    (hs : s ⊆ Finset.Ioc 0 x) :
    (∑ n ∈ s.filter Squarefree, F n) =
      ∑ S ∈ caichSquarefreeEncoding x s, F (freshProduct S) := by
  classical
  exact Finset.sum_bij
    (fun n _hn => n.primeFactors)
    (fun n hn => by
      rw [Finset.mem_filter] at hn
      rw [caichSquarefreeEncoding, Finset.mem_filter, Finset.mem_powerset]
      have hnx := Finset.mem_Ioc.mp (hs hn.1)
      constructor
      · intro p hp
        rw [Nat.mem_primesBelow]
        exact ⟨by
          have hpn : p ≤ n := Nat.le_of_dvd hnx.1 (Nat.dvd_of_mem_primeFactors hp)
          omega, Nat.prime_of_mem_primeFactors hp⟩
      · simpa [freshProduct, Nat.prod_primeFactors_of_squarefree hn.2] using hn.1)
    (fun n₁ hn₁ n₂ hn₂ heq => by
      rw [Finset.mem_filter] at hn₁ hn₂
      calc
        n₁ = freshProduct n₁.primeFactors := by
          rw [freshProduct, Nat.prod_primeFactors_of_squarefree hn₁.2]
        _ = freshProduct n₂.primeFactors := congrArg freshProduct heq
        _ = n₂ := by
          rw [freshProduct, Nat.prod_primeFactors_of_squarefree hn₂.2])
    (fun S hS => by
      rw [caichSquarefreeEncoding, Finset.mem_filter,
        Finset.mem_powerset] at hS
      have hprime : ∀ p ∈ S, p.Prime :=
        fun p hp => Nat.prime_of_mem_primesBelow (hS.1 hp)
      refine ⟨freshProduct S, ?_, freshProduct_primeFactors hprime⟩
      rw [Finset.mem_filter]
      exact ⟨hS.2, freshProduct_squarefree hprime⟩)
    (fun n hn => by
      apply congrArg F
      rw [Finset.mem_filter] at hn
      rw [freshProduct, Nat.prod_primeFactors_of_squarefree hn.2])




noncomputable def caichFiniteRMFSum
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) : ℝ :=
  ∑ n ∈ s, a n * f omega n



noncomputable def caichIntegerWalshCoefficient
    (s : Finset ℕ) (a : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  if freshProduct S ∈ s then a (freshProduct S) else 0


noncomputable def caichIntegerWalshEval
    (x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (eta : (x + 1).primesBelow → Bool) : ℝ :=
  powersetWalshEval (x + 1).primesBelow
    (caichIntegerWalshCoefficient s a) eta



theorem caichFiniteRMFSum_eq_sum_squarefree
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) :
    caichFiniteRMFSum s a omega =
      ∑ n ∈ s.filter Squarefree, a n * f omega n := by
  unfold caichFiniteRMFSum
  symm
  apply Finset.sum_filter_of_ne
  intro n hn hne
  by_contra hsq
  exact hne (by simp [f_eq_zero_of_not_squarefree omega hsq])



theorem caichIntegerWalshEval_restrict
    (x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega)
    (hs : s ⊆ Finset.Ioc 0 x) :
    caichIntegerWalshEval x s a ((x + 1).primesBelow.restrict omega) =
      caichFiniteRMFSum s a omega := by
  classical
  let P : Finset ℕ := (x + 1).primesBelow
  calc
    caichIntegerWalshEval x s a ((x + 1).primesBelow.restrict omega) =
        ∑ S ∈ P.powerset,
          (if freshProduct S ∈ s then a (freshProduct S) else 0) *
            freshCharacter omega S := by
      unfold caichIntegerWalshEval powersetWalshEval
      change (∑ S ∈ P.powerset,
        caichIntegerWalshCoefficient s a S *
          finsetFiberCharacter P (P.restrict omega) S) = _
      apply Finset.sum_congr rfl
      intro S hS
      rw [finsetFiberCharacter_restrict (Finset.mem_powerset.mp hS)]
      rfl
    _ = ∑ S ∈ P.powerset,
          if freshProduct S ∈ s then
            a (freshProduct S) * freshCharacter omega S else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hmem : freshProduct S ∈ s <;>
        simp [hmem]
    _ = ∑ S ∈ caichSquarefreeEncoding x s,
          a (freshProduct S) * freshCharacter omega S := by
      unfold caichSquarefreeEncoding
      rw [Finset.sum_filter]
    _ = ∑ S ∈ caichSquarefreeEncoding x s,
          a (freshProduct S) * f omega (freshProduct S) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [caichSquarefreeEncoding, Finset.mem_filter,
        Finset.mem_powerset] at hS
      have hprime : ∀ p ∈ S, p.Prime :=
        fun p hp => Nat.prime_of_mem_primesBelow (hS.1 hp)
      rw [f_freshProduct omega hprime]
    _ = ∑ n ∈ s.filter Squarefree, a n * f omega n :=
      (sum_squarefree_filter_eq_sum_caichSquarefreeEncoding
        x s (fun n => a n * f omega n) hs).symm
    _ = caichFiniteRMFSum s a omega :=
      (caichFiniteRMFSum_eq_sum_squarefree s a omega).symm




noncomputable def caichIntegerWalshEnergy
    (r x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  powersetWalshEnergy r (x + 1).primesBelow
    (caichIntegerWalshCoefficient s a)


theorem caichIntegerWalshEnergy_eq_sum_squarefree
    (r x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : s ⊆ Finset.Ioc 0 x) :
    caichIntegerWalshEnergy r x s a =
      ∑ n ∈ s.filter Squarefree,
        (((2 * r - 1 : ℕ) : ℝ) ^ n.primeFactors.card) * a n ^ 2 := by
  classical
  let P : Finset ℕ := (x + 1).primesBelow
  calc
    caichIntegerWalshEnergy r x s a =
        ∑ S ∈ P.powerset,
          if freshProduct S ∈ s then
            (((2 * r - 1 : ℕ) : ℝ) ^ S.card) *
              a (freshProduct S) ^ 2 else 0 := by
      unfold caichIntegerWalshEnergy powersetWalshEnergy
      change (∑ S ∈ P.powerset,
        (((2 * r - 1 : ℕ) : ℝ) ^ S.card) *
          caichIntegerWalshCoefficient s a S ^ 2) = _
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hmem : freshProduct S ∈ s
      · rw [show caichIntegerWalshCoefficient s a S = a (freshProduct S) by
          simp [caichIntegerWalshCoefficient, hmem]]
        rw [if_pos hmem]
      · rw [show caichIntegerWalshCoefficient s a S = 0 by
          simp [caichIntegerWalshCoefficient, hmem]]
        rw [if_neg hmem]
        simp
    _ = ∑ S ∈ caichSquarefreeEncoding x s,
          (((2 * r - 1 : ℕ) : ℝ) ^ S.card) *
            a (freshProduct S) ^ 2 := by
      unfold caichSquarefreeEncoding
      rw [Finset.sum_filter]
    _ = ∑ S ∈ caichSquarefreeEncoding x s,
          (((2 * r - 1 : ℕ) : ℝ) ^
            (freshProduct S).primeFactors.card) *
              a (freshProduct S) ^ 2 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [caichSquarefreeEncoding, Finset.mem_filter,
        Finset.mem_powerset] at hS
      have hprime : ∀ p ∈ S, p.Prime :=
        fun p hp => Nat.prime_of_mem_primesBelow (hS.1 hp)
      rw [freshProduct_primeFactors hprime]
    _ = ∑ n ∈ s.filter Squarefree,
          (((2 * r - 1 : ℕ) : ℝ) ^ n.primeFactors.card) * a n ^ 2 :=
      (sum_squarefree_filter_eq_sum_caichSquarefreeEncoding x s
        (fun n => (((2 * r - 1 : ℕ) : ℝ) ^ n.primeFactors.card) * a n ^ 2)
        hs).symm



theorem caichIntegerWalshEnergy_eq_divisorWeight
    (r x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : s ⊆ Finset.Ioc 0 x) :
    caichIntegerWalshEnergy r x s a =
      ∑ n ∈ s.filter Squarefree,
        (orderedDivisorCount (2 * r - 1) n : ℝ) * a n ^ 2 := by
  rw [caichIntegerWalshEnergy_eq_sum_squarefree r x s a hs]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_filter] at hn
  congr 1
  exact_mod_cast
    (orderedDivisorCount_eq_pow_card_primeFactors_of_squarefree
      (2 * r - 1) hn.2).symm



theorem caichIntegerWalshEnergy_le_divisorWeight
    (r x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : s ⊆ Finset.Ioc 0 x) :
    caichIntegerWalshEnergy r x s a ≤
      ∑ n ∈ s, (orderedDivisorCount (2 * r - 1) n : ℝ) * a n ^ 2 := by
  rw [caichIntegerWalshEnergy_eq_divisorWeight r x s a hs]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro n hn hnot
  positivity


theorem caichIntegerWalshEval_bonami_integral
    (r : ℕ) (hr : 1 ≤ r) (x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ eta, |caichIntegerWalshEval x s a eta| ^ (2 * r)
        ∂Measure.pi (fun _ : (x + 1).primesBelow => coin)) ^
          (1 / (r : ℝ)) ≤ caichIntegerWalshEnergy r x s a := by
  rw [integral_coin_eq_fintypeAverage]
  exact powerset_bonami r hr (x + 1).primesBelow
    (caichIntegerWalshCoefficient s a)



theorem caichFiniteRMFSum_bonami_energy
    (r : ℕ) (hr : 1 ≤ r) (x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : s ⊆ Finset.Ioc 0 x) :
    (∫ omega, |caichFiniteRMFSum s a omega| ^ (2 * r) ∂μ) ^
        (1 / (r : ℝ)) ≤ caichIntegerWalshEnergy r x s a := by
  let P : Finset ℕ := (x + 1).primesBelow
  let g : (P → Bool) → ℝ := fun eta =>
    |caichIntegerWalshEval x s a eta| ^ (2 * r)
  have hg : AEStronglyMeasurable g (Measure.pi (fun _ : P => coin)) :=
    (measurable_of_finite g).aestronglyMeasurable
  have hrestrict :
      (∫ omega, g (P.restrict omega) ∂μ) =
        ∫ eta, g eta ∂Measure.pi (fun _ : P => coin) := by
    simpa only [μ] using
      (integral_restrict_infinitePi (μ := fun _ : ℕ => coin) hg)
  have heq :
      (∫ omega, |caichFiniteRMFSum s a omega| ^ (2 * r) ∂μ) =
        ∫ omega, g (P.restrict omega) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all μ fun omega => by
      unfold g P
      change |caichFiniteRMFSum s a omega| ^ (2 * r) =
        |caichIntegerWalshEval x s a
          ((x + 1).primesBelow.restrict omega)| ^ (2 * r)
      rw [caichIntegerWalshEval_restrict x s a omega hs]
  rw [heq, hrestrict]
  exact caichIntegerWalshEval_bonami_integral r hr x s a




theorem caichFiniteRMFSum_hypercontractive
    (r : ℕ) (hr : 1 ≤ r) (x : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : s ⊆ Finset.Ioc 0 x) :
    (∫ omega, |caichFiniteRMFSum s a omega| ^ (2 * r) ∂μ) ^
        (1 / (r : ℝ)) ≤
      ∑ n ∈ s, (orderedDivisorCount (2 * r - 1) n : ℝ) * a n ^ 2 :=
  (caichFiniteRMFSum_bonami_energy r hr x s a hs).trans
    (caichIntegerWalshEnergy_le_divisorWeight r x s a hs)

@[simp]
theorem caichFiniteRMFSum_one
    (s : Finset ℕ) (omega : Omega) :
    caichFiniteRMFSum s (fun _ => 1) omega = ∑ n ∈ s, f omega n := by
  simp [caichFiniteRMFSum]



theorem caichFiniteRMFSum_one_hypercontractive_divisorBound
    (r : ℕ) (hr : 1 ≤ r) (x : ℕ) (s : Finset ℕ)
    (hx : 3 ≤ x) (hs : s ⊆ Finset.Ioc 0 x) :
    (∫ omega, |∑ n ∈ s, f omega n| ^ (2 * r) ∂μ) ^
        (1 / (r : ℝ)) ≤
      (x : ℝ) * (2 * Real.log (x : ℝ)) ^ (2 * r - 2) := by
  have hm : 1 ≤ 2 * r - 1 := by omega
  have hhyper := caichFiniteRMFSum_hypercontractive
    r hr x s (fun _ => 1) hs
  simp only [caichFiniteRMFSum_one, one_pow, mul_one] at hhyper
  have hcast :
      (∑ n ∈ s, (orderedDivisorCount (2 * r - 1) n : ℝ)) =
        ((∑ n ∈ s, orderedDivisorCount (2 * r - 1) n : ℕ) : ℝ) := by
    norm_cast
  rw [hcast] at hhyper
  exact hhyper.trans (by
    simpa only [show (2 * r - 1) - 1 = 2 * r - 2 by omega] using
      sum_orderedDivisorCount_le_two_log
        (2 * r - 1) x s hm hx hs)


theorem integral_caichFiniteRMFSum_one_pow_le
    (r : ℕ) (hr : 1 ≤ r) (x : ℕ) (s : Finset ℕ)
    (hx : 3 ≤ x) (hs : s ⊆ Finset.Ioc 0 x) :
    (∫ omega, |∑ n ∈ s, f omega n| ^ (2 * r) ∂μ) ≤
      ((x : ℝ) * (2 * Real.log (x : ℝ)) ^ (2 * r - 2)) ^ r := by
  let I : ℝ := ∫ omega, |∑ n ∈ s, f omega n| ^ (2 * r) ∂μ
  let B : ℝ := (x : ℝ) * (2 * Real.log (x : ℝ)) ^ (2 * r - 2)
  have hI : 0 ≤ I := integral_nonneg fun omega => by positivity
  have hroot : I ^ (1 / (r : ℝ)) ≤ B := by
    simpa only [I, B] using
      caichFiniteRMFSum_one_hypercontractive_divisorBound r hr x s hx hs
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hI _) hroot r
  have hr0 : r ≠ 0 := by omega
  simpa only [I, B, one_div, Real.rpow_inv_natCast_pow hI hr0] using hpow

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/RealSmooth.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520











noncomputable def ΨReal (omega : Omega) (z : ℝ) (y : ℕ) : ℝ :=
  Ψ omega ⌊z⌋₊ y


noncomputable def realFreshCoefficient
    (old : Omega) (z : ℝ) (a : ℕ) (S : Finset ℕ) : ℝ :=
  ΨReal old (z / (freshProduct S : ℝ)) a

theorem realFreshCoefficient_eq_freshCoefficient_floor
    (old : Omega) (z : ℝ) (a : ℕ) (S : Finset ℕ) :
    realFreshCoefficient old z a S =
      freshCoefficient old ⌊z⌋₊ a S := by
  simp only [realFreshCoefficient, ΨReal, freshCoefficient]
  rw [Nat.floor_div_natCast]


theorem ΨReal_eq_freshWalshExpansion
    (omega : Omega) (z : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ΨReal omega z b =
      ∑ S ∈ (freshPrimes a b).powerset,
        freshCharacter omega S * realFreshCoefficient omega z a S := by
  rw [ΨReal, Ψ_eq_freshWalshExpansion omega ⌊z⌋₊ hab]
  unfold freshWalshExpansion
  apply Finset.sum_congr rfl
  intro S _hS
  rw [realFreshCoefficient_eq_freshCoefficient_floor]


theorem measurable_ΨReal_cutoff (omega : Omega) (y : ℕ) :
    Measurable fun z : ℝ => ΨReal omega z y := by
  unfold ΨReal
  exact (measurable_of_countable fun n : ℕ => Ψ omega n y).comp
    Nat.measurable_floor


theorem measurable_ΨReal_joint (y : ℕ) :
    Measurable fun x : ℝ × Omega => ΨReal x.2 x.1 y := by
  have hNat : Measurable fun x : ℕ × Omega => Ψ x.2 x.1 y := by
    apply measurable_from_prod_countable_right
    intro n
    exact ((stronglyMeasurable_Ψ_filtration n y).mono
      (εFiltration.le y)).measurable
  exact hNat.comp
    ((Nat.measurable_floor.comp measurable_fst).prodMk measurable_snd)


theorem integral_ΨReal_div_mul_inv_sq_Ioi
    (old : Omega) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (∫ z in Ioi (0 : ℝ),
        |ΨReal old (z / (d : ℝ)) a| ^ 2 / z ^ 2) =
      ((d : ℝ)⁻¹) *
        ∫ w in Ioi (0 : ℝ), |ΨReal old w a| ^ 2 / w ^ 2 := by
  simpa only using
    (integral_comp_div_mul_inv_sq_Ioi
      (fun w : ℝ => |ΨReal old w a| ^ 2)
      (d := (d : ℝ)) (by exact_mod_cast hd))

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ThinMomentAssembly.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520





















theorem doob_bonami_minkowski_to_scaled_sum
    {r a b : ℕ}
    {momentRoot : ℝ}
    {maxMoment terminalMoment : ℝ → ℝ}
    {coefficientSq : Finset ℕ → ℝ → ℝ}
    (hlog : 0 < Real.log (b : ℝ))
    (hminkowski :
      momentRoot ≤ (Real.log (b : ℝ))⁻¹ *
        ∫ z in Ioi (0 : ℝ), maxMoment z / z ^ 2)
    (hdoob : ∀ z ∈ Ioi (0 : ℝ), maxMoment z ≤ 4 * terminalMoment z)
    (hbonami : ∀ z ∈ Ioi (0 : ℝ),
      terminalMoment z ≤
        ∑ S ∈ (freshPrimes a b).powerset,
          (((2 * r - 1 : ℕ) : ℝ) ^ S.card) * coefficientSq S z)
    (hmax_integrable :
      IntegrableOn (fun z => maxMoment z / z ^ 2) (Ioi (0 : ℝ)))
    (hcoeff_integrable : ∀ S ∈ (freshPrimes a b).powerset,
      IntegrableOn (fun z => coefficientSq S z / z ^ 2) (Ioi (0 : ℝ))) :
    momentRoot ≤ 4 * (Real.log (b : ℝ))⁻¹ *
      ∑ S ∈ (freshPrimes a b).powerset,
        (((2 * r - 1 : ℕ) : ℝ) ^ S.card) *
          ∫ z in Ioi (0 : ℝ), coefficientSq S z / z ^ 2 := by
  let P := (freshPrimes a b).powerset
  let weight : Finset ℕ → ℝ := fun S =>
    (((2 * r - 1 : ℕ) : ℝ) ^ S.card)
  have hsum_integrable : IntegrableOn
      (fun z => 4 * ∑ S ∈ P, weight S * (coefficientSq S z / z ^ 2))
      (Ioi (0 : ℝ)) := by
    apply Integrable.const_mul
    apply integrable_finsetSum P
    intro S hS
    apply Integrable.const_mul
    exact hcoeff_integrable S hS
  have hintegral :
      (∫ z in Ioi (0 : ℝ), maxMoment z / z ^ 2) ≤
        ∫ z in Ioi (0 : ℝ),
          4 * ∑ S ∈ P, weight S * (coefficientSq S z / z ^ 2) := by
    apply setIntegral_mono_on hmax_integrable hsum_integrable measurableSet_Ioi
    intro z hz
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    calc
      maxMoment z / z ^ 2 ≤ (4 * terminalMoment z) / z ^ 2 :=
        div_le_div_of_nonneg_right (hdoob z hz) hz2
      _ ≤ (4 * ∑ S ∈ P, weight S * coefficientSq S z) / z ^ 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbonami z hz) (by norm_num)) hz2
      _ = 4 * ∑ S ∈ P, weight S * (coefficientSq S z / z ^ 2) := by
        simp only [P, weight]
        simp only [div_eq_mul_inv]
        calc
          (4 * ∑ S ∈ (freshPrimes a b).powerset,
              (((2 * r - 1 : ℕ) : ℝ) ^ S.card) * coefficientSq S z) *
                (z ^ 2)⁻¹ =
              4 * ((∑ S ∈ (freshPrimes a b).powerset,
                (((2 * r - 1 : ℕ) : ℝ) ^ S.card) * coefficientSq S z) *
                  (z ^ 2)⁻¹) := by ring
          _ = 4 * ∑ S ∈ (freshPrimes a b).powerset,
              ((((2 * r - 1 : ℕ) : ℝ) ^ S.card) * coefficientSq S z) *
                (z ^ 2)⁻¹ := by rw [Finset.sum_mul]
          _ = 4 * ∑ S ∈ (freshPrimes a b).powerset,
              (((2 * r - 1 : ℕ) : ℝ) ^ S.card) *
                (coefficientSq S z * (z ^ 2)⁻¹) := by
            congr 1
            apply Finset.sum_congr rfl
            intro S hS
            ring
  calc
    momentRoot ≤ (Real.log (b : ℝ))⁻¹ *
        ∫ z in Ioi (0 : ℝ), maxMoment z / z ^ 2 := hminkowski
    _ ≤ (Real.log (b : ℝ))⁻¹ *
        ∫ z in Ioi (0 : ℝ),
          4 * ∑ S ∈ P, weight S * (coefficientSq S z / z ^ 2) :=
      mul_le_mul_of_nonneg_left hintegral (inv_nonneg.mpr hlog.le)
    _ = 4 * (Real.log (b : ℝ))⁻¹ *
        ∑ S ∈ P, weight S *
          ∫ z in Ioi (0 : ℝ), coefficientSq S z / z ^ 2 := by
      rw [integral_const_mul]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        ring
      · intro S hS
        exact (hcoeff_integrable S hS).const_mul (weight S)








theorem thinMoment_analytic_assembly_raw
    {ell r a b : ℕ} (hell : 0 < ell)
    {momentRoot H I Cparseval Crecip : ℝ}
    {maxMoment terminalMoment : ℝ → ℝ}
    {coefficientSq : Finset ℕ → ℝ → ℝ}
    (hlog : 0 < Real.log (b : ℝ))
    (hI : 0 ≤ I) (hCparseval : 0 ≤ Cparseval)
    (hminkowski :
      momentRoot ≤ (Real.log (b : ℝ))⁻¹ *
        ∫ z in Ioi (0 : ℝ), maxMoment z / z ^ 2)
    (hdoob : ∀ z ∈ Ioi (0 : ℝ), maxMoment z ≤ 4 * terminalMoment z)
    (hbonami : ∀ z ∈ Ioi (0 : ℝ),
      terminalMoment z ≤
        ∑ S ∈ (freshPrimes a b).powerset,
          (((2 * r - 1 : ℕ) : ℝ) ^ S.card) * coefficientSq S z)
    (hmax_integrable :
      IntegrableOn (fun z => maxMoment z / z ^ 2) (Ioi (0 : ℝ)))
    (hcoeff_integrable : ∀ S ∈ (freshPrimes a b).powerset,
      IntegrableOn (fun z => coefficientSq S z / z ^ 2) (Ioi (0 : ℝ)))
    (hscale : ∀ S ∈ (freshPrimes a b).powerset,
      (∫ z in Ioi (0 : ℝ), coefficientSq S z / z ^ 2) =
        H / (freshProduct S : ℝ))
    (hparseval : H / Real.log (b : ℝ) ≤ Cparseval * I)
    (hrecip : freshReciprocalSum a b ≤ Crecip / ell) :
    momentRoot ≤
      4 * Cparseval * Real.exp (Crecip * (((2 * r - 1 : ℕ) : ℝ)) / ell) * I := by
  let t : ℝ := ((2 * r - 1 : ℕ) : ℝ)
  let W : ℝ := ∑ S ∈ (freshPrimes a b).powerset, freshBonamiWeight t S
  have ht : 0 ≤ t := by positivity
  have hW_nonneg : 0 ≤ W := by
    unfold W freshBonamiWeight
    apply Finset.sum_nonneg
    intro S hS
    exact div_nonneg (pow_nonneg ht _) (by positivity)
  have hW_exp : W ≤ Real.exp (Crecip * t / ell) := by
    exact sum_freshBonamiWeight_le_exp ht hell hrecip
  have h20 := doob_bonami_minkowski_to_scaled_sum
    hlog hminkowski hdoob hbonami hmax_integrable hcoeff_integrable
  calc
    momentRoot ≤ 4 * (Real.log (b : ℝ))⁻¹ *
        ∑ S ∈ (freshPrimes a b).powerset,
          t ^ S.card *
            ∫ z in Ioi (0 : ℝ), coefficientSq S z / z ^ 2 := by
      simpa only [t] using h20
    _ = 4 * (H / Real.log (b : ℝ)) * W := by
      have hsumscale :
          (∑ S ∈ (freshPrimes a b).powerset,
              t ^ S.card *
                ∫ z in Ioi (0 : ℝ), coefficientSq S z / z ^ 2) =
            H * W := by
        unfold W freshBonamiWeight
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        rw [hscale S hS]
        ring
      rw [hsumscale]
      ring
    _ ≤ 4 * (Cparseval * I) * W := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hparseval (by norm_num)) hW_nonneg
    _ ≤ 4 * (Cparseval * I) * Real.exp (Crecip * t / ell) := by
      exact mul_le_mul_of_nonneg_left hW_exp
        (mul_nonneg (by positivity) (mul_nonneg hCparseval hI))
    _ = 4 * Cparseval * Real.exp
        (Crecip * (((2 * r - 1 : ℕ) : ℝ)) / ell) * I := by
      unfold t
      ring








theorem thinMoment_analytic_assembly
    {ell r a b : ℕ} (hell : 0 < ell) (_hr : 2 ≤ r)
    {momentRoot H I Cparseval Crecip : ℝ}
    {maxMoment terminalMoment : ℝ → ℝ}
    {coefficientSq : Finset ℕ → ℝ → ℝ}
    (hlog : 0 < Real.log (b : ℝ))
    (hI : 0 ≤ I) (hCparseval : 0 ≤ Cparseval)
    (hCrecip : 0 ≤ Crecip)
    (hminkowski :
      momentRoot ≤ (Real.log (b : ℝ))⁻¹ *
        ∫ z in Ioi (0 : ℝ), maxMoment z / z ^ 2)
    (hdoob : ∀ z ∈ Ioi (0 : ℝ), maxMoment z ≤ 4 * terminalMoment z)
    (hbonami : ∀ z ∈ Ioi (0 : ℝ),
      terminalMoment z ≤
        ∑ S ∈ (freshPrimes a b).powerset,
          (((2 * r - 1 : ℕ) : ℝ) ^ S.card) * coefficientSq S z)
    (hmax_integrable :
      IntegrableOn (fun z => maxMoment z / z ^ 2) (Ioi (0 : ℝ)))
    (hcoeff_integrable : ∀ S ∈ (freshPrimes a b).powerset,
      IntegrableOn (fun z => coefficientSq S z / z ^ 2) (Ioi (0 : ℝ)))
    (hscale : ∀ S ∈ (freshPrimes a b).powerset,
      (∫ z in Ioi (0 : ℝ), coefficientSq S z / z ^ 2) =
        H / (freshProduct S : ℝ))
    (hparseval : H / Real.log (b : ℝ) ≤ Cparseval * I)
    (hrecip : freshReciprocalSum a b ≤ Crecip / ell) :
    let C := max (4 * Cparseval) (2 * Crecip)
    momentRoot ≤ C * Real.exp (C * r / ell) * I := by
  let C := max (4 * Cparseval) (2 * Crecip)
  have hraw := thinMoment_analytic_assembly_raw hell hlog hI hCparseval
    hminkowski hdoob hbonami hmax_integrable hcoeff_integrable
    hscale hparseval hrecip
  have hfront : 4 * Cparseval ≤ C := le_max_left _ _
  have hexponent :
      Crecip * (((2 * r - 1 : ℕ) : ℝ)) / ell ≤ C * r / ell := by
    have hdegree : ((2 * r - 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (Nat.sub_le (2 * r) 1)
    have hC : 2 * Crecip ≤ C := le_max_right _ _
    have h₁ := mul_le_mul_of_nonneg_left hdegree hCrecip
    have h₂ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (r : ℝ))
    have hnum : Crecip * (((2 * r - 1 : ℕ) : ℝ)) ≤ C * r := by
      calc
        Crecip * (((2 * r - 1 : ℕ) : ℝ)) ≤ Crecip * (2 * r) := h₁
        _ = (2 * Crecip) * r := by ring
        _ ≤ C * r := h₂
    exact div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ (ell : ℝ))
  have hexp : Real.exp
      (Crecip * (((2 * r - 1 : ℕ) : ℝ)) / ell) ≤
      Real.exp (C * r / ell) := Real.exp_le_exp.mpr hexponent
  have hC_nonneg : 0 ≤ C := le_trans (mul_nonneg (by norm_num) hCparseval) hfront
  calc
    momentRoot ≤ 4 * Cparseval *
        Real.exp (Crecip * (((2 * r - 1 : ℕ) : ℝ)) / ell) * I := hraw
    _ ≤ C * Real.exp
        (Crecip * (((2 * r - 1 : ℕ) : ℝ)) / ell) * I := by
      gcongr
    _ ≤ C * Real.exp (C * r / ell) * I := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp hC_nonneg) hI









theorem thinMoment_analytic_assembly_of_dilations
    {ell r a b : ℕ} (hell : 0 < ell) (hr : 2 ≤ r)
    {momentRoot I Cparseval Crecip : ℝ}
    {maxMoment terminalMoment baseSq : ℝ → ℝ}
    (hlog : 0 < Real.log (b : ℝ))
    (hI : 0 ≤ I) (hCparseval : 0 ≤ Cparseval)
    (hCrecip : 0 ≤ Crecip)
    (hminkowski :
      momentRoot ≤ (Real.log (b : ℝ))⁻¹ *
        ∫ z in Ioi (0 : ℝ), maxMoment z / z ^ 2)
    (hdoob : ∀ z ∈ Ioi (0 : ℝ), maxMoment z ≤ 4 * terminalMoment z)
    (hbonami : ∀ z ∈ Ioi (0 : ℝ),
      terminalMoment z ≤
        ∑ S ∈ (freshPrimes a b).powerset,
          (((2 * r - 1 : ℕ) : ℝ) ^ S.card) *
            baseSq (z / (freshProduct S : ℝ)))
    (hmax_integrable :
      IntegrableOn (fun z => maxMoment z / z ^ 2) (Ioi (0 : ℝ)))
    (hcoeff_integrable : ∀ S ∈ (freshPrimes a b).powerset,
      IntegrableOn
        (fun z => baseSq (z / (freshProduct S : ℝ)) / z ^ 2)
        (Ioi (0 : ℝ)))
    (hparseval :
      (∫ w in Ioi (0 : ℝ), baseSq w / w ^ 2) /
          Real.log (b : ℝ) ≤ Cparseval * I)
    (hrecip : freshReciprocalSum a b ≤ Crecip / ell) :
    let C := max (4 * Cparseval) (2 * Crecip)
    momentRoot ≤ C * Real.exp (C * r / ell) * I := by
  let H : ℝ := ∫ w in Ioi (0 : ℝ), baseSq w / w ^ 2
  have hscale : ∀ S ∈ (freshPrimes a b).powerset,
      (∫ z in Ioi (0 : ℝ),
          baseSq (z / (freshProduct S : ℝ)) / z ^ 2) =
        H / (freshProduct S : ℝ) := by
    intro S hS
    have hSsub : S ⊆ freshPrimes a b := Finset.mem_powerset.mp hS
    have hprime : ∀ p ∈ S, p.Prime := by
      intro p hp
      exact (mem_freshPrimes.mp (hSsub hp)).1
    have hdNat : 0 < freshProduct S := freshProduct_pos_of_primes hprime
    have hd : 0 < (freshProduct S : ℝ) := by exact_mod_cast hdNat
    calc
      (∫ z in Ioi (0 : ℝ),
          baseSq (z / (freshProduct S : ℝ)) / z ^ 2) =
          (freshProduct S : ℝ)⁻¹ *
            ∫ w in Ioi (0 : ℝ), baseSq w / w ^ 2 :=
        integral_comp_div_mul_inv_sq_Ioi baseSq hd
      _ = H / (freshProduct S : ℝ) := by
        unfold H
        ring
  exact thinMoment_analytic_assembly hell hr hlog hI hCparseval hCrecip
    hminkowski hdoob hbonami hmax_integrable hcoeff_integrable hscale
    hparseval hrecip

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ThinSchedule.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520











noncomputable def primeReciprocalPrefix (x : ℕ) : ℝ :=
  ∑ p ∈ (x + 1).primesBelow, (p : ℝ)⁻¹


noncomputable def logLogNat (x : ℕ) : ℝ :=
  Real.log (Real.log (x : ℝ))









def ReciprocalPrimeMertensBound (B D : ℝ) (N : ℕ) : Prop :=
  ∀ x : ℕ, N ≤ x →
    |primeReciprocalPrefix x - (logLogNat x + B)| ≤ D / Real.log (x : ℝ)



theorem freshReciprocalSum_eq_prefix_sub {a b : ℕ} (hab : a ≤ b) :
    freshReciprocalSum a b = primeReciprocalPrefix b - primeReciprocalPrefix a := by
  classical
  have hdisj := primesBelow_succ_disjoint_freshPrimes a b
  have hunion := primesBelow_succ_eq_union_freshPrimes hab
  rw [primeReciprocalPrefix, primeReciprocalPrefix, freshReciprocalSum]
  rw [hunion, sum_union hdisj]
  ring



theorem freshReciprocalSum_le_logLog_sub_add_errors
    {B D : ℝ} {N a b : ℕ}
    (hM : ReciprocalPrimeMertensBound B D N)
    (hNa : N ≤ a) (hab : a ≤ b) :
    freshReciprocalSum a b ≤
      logLogNat b - logLogNat a +
        D / Real.log (b : ℝ) + D / Real.log (a : ℝ) := by
  have hea := hM a hNa
  have heb := hM b (hNa.trans hab)
  rw [freshReciprocalSum_eq_prefix_sub hab]
  have hea' :
      -(D / Real.log (a : ℝ)) ≤
        primeReciprocalPrefix a - (logLogNat a + B) :=
    (neg_le_of_abs_le hea)
  have heb' :
      primeReciprocalPrefix b - (logLogNat b + B) ≤
        D / Real.log (b : ℝ) :=
    (le_of_abs_le heb)
  linarith




theorem freshReciprocalSum_le_of_mertens_and_endpoint_errors
    {B D A : ℝ} {N a b ell : ℕ}
    (hM : ReciprocalPrimeMertensBound B D N)
    (hNa : N ≤ a) (hab : a ≤ b) (_hell : 0 < ell)
    (hwidth : logLogNat b - logLogNat a ≤ 1 / (ell : ℝ))
    (herrA : D / Real.log (a : ℝ) ≤ A / (ell : ℝ))
    (herrB : D / Real.log (b : ℝ) ≤ A / (ell : ℝ)) :
    freshReciprocalSum a b ≤ (1 + 2 * A) / (ell : ℝ) := by
  calc
    freshReciprocalSum a b ≤
        logLogNat b - logLogNat a +
          D / Real.log (b : ℝ) + D / Real.log (a : ℝ) :=
      freshReciprocalSum_le_logLog_sub_add_errors hM hNa hab
    _ ≤ 1 / (ell : ℝ) + A / (ell : ℝ) + A / (ell : ℝ) := by
      gcongr
    _ = (1 + 2 * A) / (ell : ℝ) := by ring




theorem freshReciprocalSum_le_three_div
    {B D : ℝ} {N a b ell : ℕ}
    (hM : ReciprocalPrimeMertensBound B D N)
    (hNa : N ≤ a) (ha : 2 ≤ a) (hab : a ≤ b)
    (hell : 0 < ell)
    (hwidth : logLogNat b - logLogNat a ≤ 1 / (ell : ℝ))
    (hlarge : D * (ell : ℝ) ≤ Real.log (a : ℝ)) :
    freshReciprocalSum a b ≤ 3 / (ell : ℝ) := by
  have hlogapos : 0 < Real.log (a : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < a by omega)
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hlogab : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by positivity) habR
  have hlogbpos : 0 < Real.log (b : ℝ) := hlogapos.trans_le hlogab
  have hellR : 0 < (ell : ℝ) := by exact_mod_cast hell
  have herrA : D / Real.log (a : ℝ) ≤ 1 / (ell : ℝ) := by
    rw [div_le_div_iff₀ hlogapos hellR]
    simpa [mul_comm] using hlarge
  have herrB : D / Real.log (b : ℝ) ≤ 1 / (ell : ℝ) := by
    rw [div_le_div_iff₀ hlogbpos hellR]
    calc
      D * (ell : ℝ) ≤ Real.log (a : ℝ) := hlarge
      _ ≤ Real.log (b : ℝ) := hlogab
      _ = 1 * Real.log (b : ℝ) := by ring
  have h := freshReciprocalSum_le_of_mertens_and_endpoint_errors
    (A := (1 : ℝ)) hM hNa hab hell hwidth herrA herrB
  norm_num at h
  exact h

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/LargestPrimeHoeffding.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem520











def overwritePrefix {n : ℕ} (old : Omega) (v : Fin n → Bool) : Omega :=
  fun q => if hq : q < n then v ⟨q, hq⟩ else old q


def restrictPrefix (n : ℕ) (omega : Omega) : Fin n → Bool :=
  fun q => omega q

theorem measurable_restrictPrefix (n : ℕ) :
    Measurable (restrictPrefix n) := by
  apply Measurable.of_eval
  intro q
  exact measurable_pi_apply q.1

@[simp] theorem overwritePrefix_apply_lt {n q : ℕ} (old : Omega)
    (v : Fin n → Bool) (hq : q < n) :
    overwritePrefix old v q = v ⟨q, hq⟩ := by
  simp [overwritePrefix, hq]

@[simp] theorem overwritePrefix_restrictPrefix_lt {n q : ℕ}
    (old omega : Omega) (hq : q < n) :
    overwritePrefix old (restrictPrefix n omega) q = omega q := by
  simp [overwritePrefix, restrictPrefix, hq]


theorem Ψ'_eq_of_eq_on_primesBelow {omega omega' : Omega} {z p : ℕ}
    (h : ∀ q ∈ p.primesBelow, omega q = omega' q) :
    Ψ' omega z p = Ψ' omega' z p := by
  classical
  unfold Ψ'
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hsq : Squarefree n
  · rw [f_eq_prod_primeFactors_of_squarefree omega hsq,
      f_eq_prod_primeFactors_of_squarefree omega' hsq]
    apply Finset.prod_congr rfl
    intro q hq
    have hsmooth := (Nat.mem_smoothNumbersUpTo.mp hn).2
    have hqbelow : q ∈ p.primesBelow :=
      Nat.primeFactors_subset_of_mem_smoothNumbers hsmooth hq
    unfold ε
    rw [h q hqbelow]
  · simp [f_eq_zero_of_not_squarefree, hsq]



noncomputable def largestPrimePredictableCoefficients
    (old : Omega) (x a b : ℕ) : PredictableCoefficients (b + 1) :=
  fun p past =>
    if p.1 ∈ freshPrimes a b then
      Ψ' (overwritePrefix old past) (x / p.1) p.1
    else 0

lemma largestPrime_coefficient_eq_fullPrefix (old : Omega)
    (x a b : ℕ) (v : Fin (b + 1) → Bool) (p : Fin (b + 1)) :
    largestPrimePredictableCoefficients old x a b p (finPast v p) =
      if p.1 ∈ freshPrimes a b then
        Ψ' (overwritePrefix old v) (x / p.1) p.1
      else 0 := by
  classical
  unfold largestPrimePredictableCoefficients
  split_ifs with hp
  · apply Ψ'_eq_of_eq_on_primesBelow
    intro q hq
    have hqp : q < p.1 := (Nat.mem_primesBelow.mp hq).1
    simp [finPast, overwritePrefix, hqp, hqp.trans p.2]
  · rfl

lemma freshPrimes_subset_range_succ (a b : ℕ) :
    freshPrimes a b ⊆ Finset.range (b + 1) := by
  intro p hp
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_freshPrimes.mp hp).2.2)

theorem predictableSum_largestPrimePredictableCoefficients
    (old : Omega) (x a b : ℕ) (v : Fin (b + 1) → Bool) :
    predictableSum (largestPrimePredictableCoefficients old x a b) v =
      largestPrimeMain (overwritePrefix old v) x a b := by
  classical
  unfold predictableSum largestPrimeMain
  have hsubset := freshPrimes_subset_range_succ a b
  have hfilter :
      (Finset.range (b + 1)).filter (fun p => p ∈ freshPrimes a b) =
        freshPrimes a b := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨hsubset hp, hp⟩
  rw [Finset.sum_fin_eq_sum_range, ← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpb : p < b + 1 := Finset.mem_range.mp hp
  rw [dif_pos hpb]
  rw [largestPrime_coefficient_eq_fullPrefix]
  by_cases hpfresh : p ∈ freshPrimes a b
  · simp [hpfresh, coinSign, ε, overwritePrefix, hpb, mul_comm]
  · simp [hpfresh]

theorem predictableSquareSum_largestPrimePredictableCoefficients
    (old : Omega) (x a b : ℕ) (v : Fin (b + 1) → Bool) :
    predictableSquareSum (largestPrimePredictableCoefficients old x a b) v =
      largestPrimeQuadraticVariation (overwritePrefix old v) x a b := by
  classical
  unfold predictableSquareSum largestPrimeQuadraticVariation
  have hsubset := freshPrimes_subset_range_succ a b
  have hfilter :
      (Finset.range (b + 1)).filter (fun p => p ∈ freshPrimes a b) =
        freshPrimes a b := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨hsubset hp, hp⟩
  rw [Finset.sum_fin_eq_sum_range, ← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpb : p < b + 1 := Finset.mem_range.mp hp
  rw [dif_pos hpb]
  rw [largestPrime_coefficient_eq_fullPrefix]
  by_cases hpfresh : p ∈ freshPrimes a b
  · simp [hpfresh]
  · simp [hpfresh]


theorem largestPrimeMain_overwritePrefix_restrictPrefix (old omega : Omega)
    (x a b : ℕ) :
    largestPrimeMain (overwritePrefix old (restrictPrefix (b + 1) omega)) x a b =
      largestPrimeMain omega x a b := by
  classical
  unfold largestPrimeMain
  apply Finset.sum_congr rfl
  intro p hp
  have hpb : p < b + 1 := Nat.lt_succ_of_le (mem_freshPrimes.mp hp).2.2
  rw [ε]
  simp only [overwritePrefix_restrictPrefix_lt old omega hpb]
  congr 1
  apply Ψ'_eq_of_eq_on_primesBelow
  intro q hq
  have hqp : q < p := (Nat.mem_primesBelow.mp hq).1
  exact overwritePrefix_restrictPrefix_lt old omega (hqp.trans hpb)



theorem largestPrimeQuadraticVariation_overwritePrefix_restrictPrefix
    (old omega : Omega) (x a b : ℕ) :
    largestPrimeQuadraticVariation
        (overwritePrefix old (restrictPrefix (b + 1) omega)) x a b =
      largestPrimeQuadraticVariation omega x a b := by
  classical
  unfold largestPrimeQuadraticVariation
  apply Finset.sum_congr rfl
  intro p hp
  apply congrArg (fun r : ℝ => |r| ^ 2)
  apply Ψ'_eq_of_eq_on_primesBelow
  intro q hq
  have hqp : q < p := (Nat.mem_primesBelow.mp hq).1
  have hpb : p < b + 1 := Nat.lt_succ_of_le (mem_freshPrimes.mp hp).2.2
  exact overwritePrefix_restrictPrefix_lt old omega (hqp.trans hpb)


theorem map_restrictPrefix_mu (n : ℕ) :
    μ.map (restrictPrefix n) = Measure.pi (fun _ : Fin n => coin) := by
  let X : (i : Fin n) → Omega → Bool := fun i omega => omega i
  have hIndep : iIndepFun X μ := by
    exact iIndepFun_coordinates.precomp Fin.val_injective
  have hXmeas (i : Fin n) : AEMeasurable (X i) μ := by
    simpa [X] using
      (measurable_pi_apply i.1 : Measurable (fun omega : Omega => omega i.1)).aemeasurable
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map
      (μ := μ) (f := X) hXmeas).mp hIndep
  calc
    μ.map (restrictPrefix n) = μ.map (fun omega i => X i omega) := by
      rfl
    _ = Measure.pi (fun i : Fin n => μ.map (X i)) := hmap
    _ = Measure.pi (fun _ : Fin n => coin) := by
      congr 1
      funext i
      simpa [μ, X] using
        (Measure.infinitePi_map_eval (fun _ : ℕ => coin) i.1)


theorem integral_fin_coin_eq_fintypeAverage (n : ℕ)
    (g : (Fin n → Bool) → ℝ) :
    ∫ v, g v ∂Measure.pi (fun _ : Fin n => coin) = fintypeAverage g := by
  rw [MeasureTheory.integral_fintype]
  · have hmass (v : Fin n → Bool) :
        (Measure.pi (fun _ : Fin n => coin)).real {v} =
          1 / (Fintype.card (Fin n → Bool) : ℝ) := by
      rw [Measure.real, Measure.pi_singleton]
      have hcoin (i : Fin n) : coin {v i} = (1 / 2 : ℝ≥0∞) := by
        cases v i <;> simp [coin]
      simp_rw [hcoin]
      rw [Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      norm_num
      rw [one_div_pow]
      simp [one_div]
    unfold fintypeAverage
    simp_rw [hmass, smul_eq_mul]
    simp_rw [show ∀ v : Fin n → Bool,
      1 / (Fintype.card (Fin n → Bool) : ℝ) * g v =
        g v / (Fintype.card (Fin n → Bool) : ℝ) by intro v; ring]
    rw [Finset.sum_div]
  · exact Integrable.of_finite



theorem integral_comp_restrictPrefix_eq_fintypeAverage (n : ℕ)
    (g : (Fin n → Bool) → ℝ) :
    ∫ omega, g (restrictPrefix n omega) ∂μ = fintypeAverage g := by
  calc
    (∫ omega, g (restrictPrefix n omega) ∂μ) =
        ∫ v, g v ∂μ.map (restrictPrefix n) := by
      symm
      exact integral_map (measurable_restrictPrefix n).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = ∫ v, g v ∂Measure.pi (fun _ : Fin n => coin) := by
      rw [map_restrictPrefix_mu]
    _ = fintypeAverage g := integral_fin_coin_eq_fintypeAverage n g



theorem predictableSum_restrictPrefix_eq_largestPrimeMain
    (old omega : Omega) (x a b : ℕ) :
    predictableSum (largestPrimePredictableCoefficients old x a b)
        (restrictPrefix (b + 1) omega) =
      largestPrimeMain omega x a b := by
  rw [predictableSum_largestPrimePredictableCoefficients]
  exact largestPrimeMain_overwritePrefix_restrictPrefix old omega x a b



theorem predictableSquareSum_restrictPrefix_eq_largestPrimeQuadraticVariation
    (old omega : Omega) (x a b : ℕ) :
    predictableSquareSum (largestPrimePredictableCoefficients old x a b)
        (restrictPrefix (b + 1) omega) =
      largestPrimeQuadraticVariation omega x a b := by
  rw [predictableSquareSum_largestPrimePredictableCoefficients]
  exact largestPrimeQuadraticVariation_overwritePrefix_restrictPrefix
    old omega x a b



theorem integral_largestPrime_stoppedTail_le (x a b : ℕ) {u T : ℝ}
    (hu : 0 ≤ u) (hT : 0 < T) :
    (∫ omega : Omega,
      if u ≤ |largestPrimeMain omega x a b| ∧
          largestPrimeQuadraticVariation omega x a b ≤ T
      then (1 : ℝ) else 0 ∂μ) ≤
      2 * Real.exp (-u ^ 2 / (2 * T)) := by
  let old : Omega := fun _ => false
  let coeff := largestPrimePredictableCoefficients old x a b
  let g : (Fin (b + 1) → Bool) → ℝ := fun v =>
    if u ≤ |predictableSum coeff v| ∧
        predictableSquareSum coeff v ≤ T then 1 else 0
  have heq :
      (fun omega : Omega =>
        if u ≤ |largestPrimeMain omega x a b| ∧
            largestPrimeQuadraticVariation omega x a b ≤ T
        then (1 : ℝ) else 0) =
      fun omega => g (restrictPrefix (b + 1) omega) := by
    funext omega
    dsimp [g, coeff]
    rw [predictableSum_restrictPrefix_eq_largestPrimeMain,
      predictableSquareSum_restrictPrefix_eq_largestPrimeQuadraticVariation]
  calc
    (∫ omega : Omega,
        if u ≤ |largestPrimeMain omega x a b| ∧
            largestPrimeQuadraticVariation omega x a b ≤ T
        then (1 : ℝ) else 0 ∂μ) =
        fintypeAverage g := by
      rw [heq]
      exact integral_comp_restrictPrefix_eq_fintypeAverage (b + 1) g
    _ ≤ 2 * Real.exp (-u ^ 2 / (2 * T)) := by
      exact predictable_absTail_average_le coeff hu hT

theorem measurable_largestPrimeMain (x a b : ℕ) :
    Measurable (fun omega : Omega => largestPrimeMain omega x a b) := by
  let old : Omega := fun _ => false
  let coeff := largestPrimePredictableCoefficients old x a b
  have heq : (fun omega : Omega => largestPrimeMain omega x a b) =
      fun omega => predictableSum coeff (restrictPrefix (b + 1) omega) := by
    funext omega
    exact (predictableSum_restrictPrefix_eq_largestPrimeMain
      old omega x a b).symm
  rw [heq]
  exact (measurable_of_finite (predictableSum coeff)).comp
    (measurable_restrictPrefix (b + 1))

theorem measurable_largestPrimeQuadraticVariation (x a b : ℕ) :
    Measurable
      (fun omega : Omega => largestPrimeQuadraticVariation omega x a b) := by
  let old : Omega := fun _ => false
  let coeff := largestPrimePredictableCoefficients old x a b
  have heq :
      (fun omega : Omega => largestPrimeQuadraticVariation omega x a b) =
      fun omega => predictableSquareSum coeff (restrictPrefix (b + 1) omega) := by
    funext omega
    exact (predictableSquareSum_restrictPrefix_eq_largestPrimeQuadraticVariation
      old omega x a b).symm
  rw [heq]
  exact (measurable_of_finite (predictableSquareSum coeff)).comp
    (measurable_restrictPrefix (b + 1))



theorem largestPrime_stoppedTail_measureReal_le (x a b : ℕ) {u T : ℝ}
    (hu : 0 ≤ u) (hT : 0 < T) :
    μ.real {omega : Omega |
      u ≤ |largestPrimeMain omega x a b| ∧
        largestPrimeQuadraticVariation omega x a b ≤ T} ≤
      2 * Real.exp (-u ^ 2 / (2 * T)) := by
  have hs : MeasurableSet {omega : Omega |
      u ≤ |largestPrimeMain omega x a b| ∧
        largestPrimeQuadraticVariation omega x a b ≤ T} :=
    (measurableSet_le measurable_const (measurable_largestPrimeMain x a b).abs).inter
      (measurableSet_le (measurable_largestPrimeQuadraticVariation x a b)
        measurable_const)
  rw [← integral_indicator_one hs]
  simpa only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply] using
    integral_largestPrime_stoppedTail_le x a b hu hT

end Erdos.Problem520

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapResonance.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

private def finiteSignExtension {n : ℕ} (ε : Fin n → ℤ) (j : ℕ) : ℤ :=
  if h : j < n then ε ⟨j, h⟩ else 0




def candidateGapCoefficients (n : ℕ) (ε : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : ℤ :=
  if i = Fin.last n then ∑ j, ε j
  else -candidateSignedGapCoefficient (finiteSignExtension ε) i.val

theorem candidateGapCoefficients_apply_gap (n : ℕ) (ε : Fin (n + 1) → ℤ) (i : Fin n) :
    candidateGapCoefficients n ε i.castSucc =
      -candidateSignedGapCoefficient
        (fun j => if h : j < n + 1 then ε ⟨j, h⟩ else 0) i.val := by
  unfold candidateGapCoefficients
  rw [if_neg (Fin.castSucc_ne_last i)]
  rfl

theorem candidateGapCoefficients_apply_last (n : ℕ) (ε : Fin (n + 1) → ℤ) :
    candidateGapCoefficients n ε (Fin.last n) = ∑ j, ε j := by
  simp [candidateGapCoefficients]




theorem candidate_signedHeights_eq_gapCoefficients (n : ℕ)
    (ε : Fin (n + 1) → ℤ) (t : Fin (n + 1) → ℝ) :
    (∑ i, (ε i : ℝ) * t i) =
      ∑ i, (candidateGapCoefficients n ε i : ℝ) * candidateGapCoordinates (n + 1) t i := by
  let E := finiteSignExtension ε
  let u : ℕ → ℝ := fun j => if h : j < n + 1 then t ⟨j, h⟩ else 0
  have hE (i : Fin (n + 1)) : E i.val = ε i := by
    dsimp only [E, finiteSignExtension]
    rw [dif_pos i.isLt]
  have hu (i : Fin (n + 1)) : u i.val = t i := by
    dsimp only [u]
    rw [dif_pos i.isLt]
  have hgap (j : Fin n) : u (j.val + 1) - u j.val = t j.succ - t j.castSucc := by
    change u j.succ.val - u j.castSucc.val = _
    rw [hu, hu]
  have h := candidate_signedHeights_eq_endpoint_sub_gaps (n + 1) E u
  simp only [Nat.add_sub_cancel] at h
  simp_rw [← Fin.sum_univ_eq_sum_range] at h
  have hmain : (∑ i, (ε i : ℝ) * t i) =
      ((∑ i, ε i : ℤ) : ℝ) * t (Fin.last n) -
        ∑ j : Fin n, (candidateSignedGapCoefficient E j.val : ℝ) *
          (t j.succ - t j.castSucc) := by
    simpa only [hgap, hE, hu, show u n = t (Fin.last n) from hu (Fin.last n)] using h
  rw [hmain]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [candidateGapCoefficients_apply_gap, candidateGapCoefficients_apply_last,
    candidateGapCoordinates_apply_gap, candidateGapCoordinates_apply_last,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  change _ = -(∑ j : Fin n, (candidateSignedGapCoefficient E j.val : ℝ) *
    (t j.succ - t j.castSucc)) + ((∑ i, ε i : ℤ) : ℝ) * t (Fin.last n)
  ring

private theorem gapCoefficient_even_ne_zero (n : ℕ) (ε : Fin (n + 1) → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (r : ℕ) (hr : 2 * r < n) :
    candidateGapCoefficients n ε ⟨2 * r, by omega⟩ ≠ 0 := by
  have hi : (⟨2 * r, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    have he' : 2 * r = n := congrArg Fin.val he
    omega
  unfold candidateGapCoefficients
  rw [if_neg hi]
  apply neg_ne_zero.mpr
  apply candidate_signedGapCoefficient_even_index_ne_zero
  intro i hi
  have hi' : i < n + 1 := by omega
  simpa only [finiteSignExtension, dif_pos hi'] using hε ⟨i, hi'⟩



theorem candidate_gapCoefficients_internal_nonzero_card_ge (n : ℕ)
    (ε : Fin (n + 1) → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (k : ℕ) (hk : 2 * k ≤ n + 1) :
    k ≤ (Finset.univ.filter (fun i : Fin (n + 1) =>
      i.val < n ∧ candidateGapCoefficients n ε i ≠ 0)).card := by
  let f : Fin k → Fin (n + 1) := fun r => ⟨2 * r.val, by have := r.isLt; omega⟩
  have hmap : Set.MapsTo f (↑(Finset.univ : Finset (Fin k)))
      (↑(Finset.univ.filter (fun i : Fin (n + 1) =>
        i.val < n ∧ candidateGapCoefficients n ε i ≠ 0))) := by
    intro r _
    have hr : 2 * r.val < n := by have := r.isLt; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, gapCoefficient_even_ne_zero n ε hε r.val hr⟩
  have hinj : Set.InjOn f (↑(Finset.univ : Finset (Fin k))) := by
    intro a _ b _ hab
    apply Fin.ext
    have he : 2 * a.val = 2 * b.val := congrArg Fin.val hab
    omega
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn f hmap hinj




theorem candidate_gapCoefficients_small_or_resonant_gap (n : ℕ)
    (ε : Fin (n + 1) → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (k : ℕ) (hk : 2 * k ≤ n + 1) (g : Fin (n + 1) → ℝ) (δ : ℝ) :
    k ≤ (Finset.univ.filter (fun i : Fin (n + 1) => i.val < n ∧ g i < δ)).card ∨
      ∃ i : Fin (n + 1), i.val < n ∧ δ ≤ g i ∧ 1 ≤ |candidateGapCoefficients n ε i| := by
  classical
  by_cases hs : k ≤ (Finset.univ.filter
      (fun i : Fin (n + 1) => i.val < n ∧ g i < δ)).card
  · exact Or.inl hs
  · right
    by_contra h
    have hsub : (Finset.univ.filter (fun i : Fin (n + 1) =>
        i.val < n ∧ candidateGapCoefficients n ε i ≠ 0)) ⊆
          Finset.univ.filter (fun i : Fin (n + 1) => i.val < n ∧ g i < δ) := by
      intro i hi
      obtain ⟨_, hi, hc⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ?_⟩
      by_contra hg
      exact h ⟨i, hi, le_of_not_gt hg, Int.one_le_abs hc⟩
    exact hs ((candidate_gapCoefficients_internal_nonzero_card_ge n ε hε k hk).trans
      (Finset.card_le_card hsub))




theorem candidate_integral_integerLinear_resonanceSlice_le
    {n : ℕ} (c : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (hc : c j ≠ 0)
    {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (m : ℤ)
    (lower upper : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ → ℝ)
    (hw : Measurable (w j))
    (hwi : ∀ i, IntegrableOn (w i) (Icc (lower i) (upper i)))
    (hwn : ∀ i x, x ∈ Icc (lower i) (upper i) → 0 ≤ w i x)
    (hwb : ∀ x ∈ Icc (lower j) (upper j), w j x ≤ K) :
    (∫ x, {x : Fin (n + 1) → ℝ | |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε}.indicator
      (fun x => ∏ i, w i (x i)) x
        ∂Measure.pi (fun i => volume.restrict (Icc (lower i) (upper i)))) ≤
      ((2 * ε / |(c j : ℝ)|) * K) *
        ∏ i : Fin n, ∫ x in Icc (lower (j.succAbove i)) (upper (j.succAbove i)),
          w (j.succAbove i) x := by
  let b : (Fin n → ℝ) → ℝ := fun x => ∑ i, (c (j.succAbove i) : ℝ) * x i
  have hb : Measurable b := by unfold b; fun_prop
  have he (x : Fin (n + 1) → ℝ) :
      (∑ i, (c i : ℝ) * x i) = (c j : ℝ) * x j + b (j.removeNth x) := by
    rw [Fin.sum_univ_succAbove _ j]
    rfl
  have h := candidate_integral_coordinate_resonanceSlice_le j
    (by exact_mod_cast hc : (c j : ℝ) ≠ 0) hε hK b hb m lower upper w hw hwi hwn hwb
  simp_rw [← he] at h
  exact h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/Statistics.lean.
section

open scoped BigOperators

namespace Erdos
namespace Problem1144


noncomputable def S (omega : Omega) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, f omega n


theorem measurable_S (N : ℕ) :
    Measurable fun omega : Omega => S omega N := by
  unfold S
  exact Finset.measurable_sum _ fun n _ => measurable_f n



theorem abs_S_le_card (omega : Omega) (N : ℕ) :
    |S omega N| ≤ ((Finset.Icc 1 N).card : ℝ) := by
  unfold S
  calc
    |∑ n ∈ Finset.Icc 1 N, f omega n|
        ≤ ∑ n ∈ Finset.Icc 1 N, |f omega n| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ((Finset.Icc 1 N).card : ℝ) := by
          simp [abs_f]


theorem abs_S_le (omega : Omega) (N : ℕ) :
    |S omega N| ≤ (N : ℝ) := by
  have h := abs_S_le_card omega N
  simpa [Nat.card_Icc] using h





noncomputable def Y (omega : Omega) (r : ℕ) : ℝ :=
  S omega ((r + 1) ^ 2) / (((r + 1 : ℕ) : ℝ))


theorem measurable_Y (r : ℕ) :
    Measurable fun omega : Omega => Y omega r := by
  unfold Y
  exact (measurable_S ((r + 1) ^ 2)).div_const _


noncomputable def Quad (omega : Omega) (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.range R, (Y omega r) ^ 2 / (((r + 1 : ℕ) : ℝ))


theorem measurable_Quad (R : ℕ) :
    Measurable fun omega : Omega => Quad omega R := by
  unfold Quad
  exact Finset.measurable_sum _ fun r _ => ((measurable_Y r).pow_const 2).div_const _


noncomputable def Cub (omega : Omega) (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.range R, (Y omega r) ^ 3 / (((r + 1 : ℕ) : ℝ))


theorem measurable_Cub (R : ℕ) :
    Measurable fun omega : Omega => Cub omega R := by
  unfold Cub
  exact Finset.measurable_sum _ fun r _ => ((measurable_Y r).pow_const 3).div_const _


def Rseq (j : ℕ) : ℕ :=
  2 ^ (2 ^ j)


def Lseq (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTrackBPrefixMartingaleCLT.lean.
section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem1144






















noncomputable def prefixSum {M : ℕ} (x : Fin M → ℝ) (m : Fin M) : ℝ :=
  ∑ r : Fin M, if (r : ℕ) ≤ (m : ℕ) then x r else 0


noncomputable def prefixVec {M : ℕ} (x : Fin M → ℝ) : Fin M → ℝ :=
  fun m => prefixSum x m


def lowerOrthant {M : ℕ} (b : Fin M → ℝ) : Set (Fin M → ℝ) :=
  {s | ∀ m : Fin M, s m < b m}


def crossingSet {M : ℕ} (a : ℝ) : Set (Fin M → ℝ) :=
  {x | prefixVec x ∈ lowerOrthant (fun _ => a)}

theorem mem_lowerOrthant_iff {M : ℕ} {b s : Fin M → ℝ} :
    s ∈ lowerOrthant b ↔ ∀ m : Fin M, s m < b m := by
  rfl

theorem mem_crossingSet_iff {M : ℕ} {a : ℝ} {x : Fin M → ℝ} :
    x ∈ crossingSet a ↔ ∀ m : Fin M, prefixSum x m < a := by
  rfl





structure LowerOrthantApprox
    {Ω' : Type*} [MeasurableSpace Ω'] {M : ℕ}
    (μ' : Measure Ω') (S : Ω' → Fin M → ℝ)
    (γ : Measure (Fin M → ℝ)) (ε : ℝ) : Prop where
  bound :
    ∀ b : Fin M → ℝ,
      |((μ' {ω | S ω ∈ lowerOrthant b}).toReal) -
        ((γ (lowerOrthant b)).toReal)| ≤ ε


theorem LowerOrthantApprox.mono
    {Ω' : Type*} [MeasurableSpace Ω'] {M : ℕ}
    {μ' : Measure Ω'} {S : Ω' → Fin M → ℝ}
    {γ : Measure (Fin M → ℝ)} {ε ε' : ℝ}
    (h : LowerOrthantApprox μ' S γ ε) (hε : ε ≤ ε') :
    LowerOrthantApprox μ' S γ ε' where
  bound := fun b => (h.bound b).trans hε



theorem crossing_of_lowerOrthantApprox
    {Ω' : Type*} [MeasurableSpace Ω'] {M : ℕ}
    (μ' : Measure Ω') (Y : Ω' → Fin M → ℝ)
    (γ : Measure (Fin M → ℝ)) (a ε : ℝ)
    (h :
      LowerOrthantApprox μ'
        (fun ω => prefixVec (Y ω))
        γ ε) :
    |((μ' {ω | Y ω ∈ crossingSet a}).toReal) -
      ((γ (lowerOrthant (fun _ : Fin M => a))).toReal)| ≤ ε := by
  simpa [crossingSet] using h.bound (fun _ : Fin M => a)











structure WalshVec
    (Q I : Type*) [Fintype Q] [DecidableEq Q] [Fintype I]
    (D : ℕ) where
  coeff : I → Finset Q → ℝ
  degree_le : ∀ i A, coeff i A ≠ 0 → A.card ≤ D


noncomputable def dirCoeff
    {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    (c : I → Finset Q → ℝ) (u : I → ℝ) (A : Finset Q) : ℝ :=
  ∑ i : I, u i * c i A


noncomputable def dirVar
    {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    (c : I → Finset Q → ℝ) (u : I → ℝ) : ℝ :=
  ∑ A : Finset Q, if A = ∅ then 0 else (dirCoeff c u A) ^ 2


noncomputable def prefixCoeff
    {Q : Type*} [Fintype Q] [DecidableEq Q] {M : ℕ}
    (c : Fin M → Finset Q → ℝ) (m : Fin M) (A : Finset Q) : ℝ :=
  ∑ r : Fin M, if (r : ℕ) ≤ (m : ℕ) then c r A else 0


noncomputable def WalshVec.initialSegment
    {Q : Type*} [Fintype Q] [DecidableEq Q] {M D : ℕ}
    (w : WalshVec Q (Fin M) D) : WalshVec Q (Fin M) D where
  coeff := prefixCoeff w.coeff
  degree_le := by
    intro m A hne
    by_contra hcard
    have hzero : ∀ r : Fin M, w.coeff r A = 0 := by
      intro r
      by_contra hr
      exact hcard (w.degree_le r A hr)
    have hsum :
        prefixCoeff w.coeff m A = 0 := by
      unfold prefixCoeff
      simp [hzero]
    exact hne hsum




noncomputable def prefixAdjoint {M : ℕ} (u : Fin M → ℝ) : Fin M → ℝ :=
  fun r => ∑ m : Fin M, if (r : ℕ) ≤ (m : ℕ) then u m else 0


noncomputable def walshChar
    {Q : Type*} [DecidableEq Q]
    (omega : Q → Bool) (A : Finset Q) : ℝ :=
  ∏ q ∈ A, boolSign (omega q)

@[simp] theorem boolSign_not (b : Bool) :
    boolSign (!b) = - boolSign b := by
  cases b <;> simp [boolSign]

@[simp] theorem walshChar_empty
    {Q : Type*} [DecidableEq Q] (omega : Q → Bool) :
    walshChar omega (∅ : Finset Q) = 1 := by
  simp [walshChar]

theorem walshChar_mul_self
    {Q : Type*} [DecidableEq Q]
    (omega : Q → Bool) (A : Finset Q) :
    walshChar omega A * walshChar omega A = 1 := by
  unfold walshChar
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun q _hq => by
    cases omega q <;> simp [boolSign]

@[simp] theorem walshChar_sq
    {Q : Type*} [DecidableEq Q]
    (omega : Q → Bool) (A : Finset Q) :
    walshChar omega A ^ 2 = 1 := by
  rw [pow_two, walshChar_mul_self]


def boolFlipAt {Q : Type*} [DecidableEq Q]
    (q : Q) (omega : Q → Bool) : Q → Bool :=
  fun r => if r = q then !omega r else omega r

@[simp] theorem boolFlipAt_self
    {Q : Type*} [DecidableEq Q] (q : Q) (omega : Q → Bool) :
    boolFlipAt q omega q = !omega q := by
  simp [boolFlipAt]

@[simp] theorem boolFlipAt_of_ne
    {Q : Type*} [DecidableEq Q] {q r : Q} (omega : Q → Bool)
    (h : r ≠ q) :
    boolFlipAt q omega r = omega r := by
  simp [boolFlipAt, h]


def boolFlipAtEquiv {Q : Type*} [DecidableEq Q]
    (q : Q) : (Q → Bool) ≃ (Q → Bool) where
  toFun := boolFlipAt q
  invFun := boolFlipAt q
  left_inv := by
    intro omega
    funext r
    by_cases h : r = q
    · subst h
      simp [boolFlipAt]
    · simp [boolFlipAt, h]
  right_inv := by
    intro omega
    funext r
    by_cases h : r = q
    · subst h
      simp [boolFlipAt]
    · simp [boolFlipAt, h]

theorem walshChar_boolFlipAt_of_notMem
    {Q : Type*} [DecidableEq Q]
    {q : Q} {A : Finset Q} (omega : Q → Bool)
    (hq : q ∉ A) :
    walshChar (boolFlipAt q omega) A = walshChar omega A := by
  unfold walshChar
  refine Finset.prod_congr rfl ?_
  intro r hr
  have hrq : r ≠ q := by
    intro h
    exact hq (by simpa [h] using hr)
  simp [boolFlipAt, hrq]

theorem walshChar_boolFlipAt_of_mem
    {Q : Type*} [DecidableEq Q]
    {q : Q} {A : Finset Q} (omega : Q → Bool)
    (hq : q ∈ A) :
    walshChar (boolFlipAt q omega) A = - walshChar omega A := by
  classical
  unfold walshChar
  rw [← Finset.mul_prod_erase A (fun r => boolSign (boolFlipAt q omega r)) hq]
  rw [← Finset.mul_prod_erase A (fun r => boolSign (omega r)) hq]
  have hprod :
      (∏ x ∈ A.erase q, boolSign (boolFlipAt q omega x)) =
        ∏ x ∈ A.erase q, boolSign (omega x) := by
    refine Finset.prod_congr rfl ?_
    intro x hx
    have hxne : x ≠ q := Finset.ne_of_mem_erase hx
    simp [boolFlipAt, hxne]
  rw [hprod]
  simp [boolFlipAt]


noncomputable def evalWalshVec
    {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    (c : I → Finset Q → ℝ) (omega : Q → Bool) (i : I) : ℝ :=
  ∑ A : Finset Q, c i A * walshChar omega A

theorem prefixCoeff_eq_prefixSum
    {Q : Type*} [Fintype Q] [DecidableEq Q] {M : ℕ}
    (c : Fin M → Finset Q → ℝ) (m : Fin M) (A : Finset Q) :
    prefixCoeff c m A = prefixSum (fun r : Fin M => c r A) m := by
  rfl



theorem dirCoeff_prefixCoeff
    {Q : Type*} [Fintype Q] [DecidableEq Q] {M : ℕ}
    (c : Fin M → Finset Q → ℝ) (u : Fin M → ℝ) (A : Finset Q) :
    dirCoeff (prefixCoeff c) u A =
      dirCoeff c (prefixAdjoint u) A := by
  classical
  unfold dirCoeff prefixCoeff prefixAdjoint
  calc
    ∑ i : Fin M,
        u i * (∑ r : Fin M, if (r : ℕ) ≤ (i : ℕ) then c r A else 0)
        =
      ∑ i : Fin M, ∑ r : Fin M,
        u i * (if (r : ℕ) ≤ (i : ℕ) then c r A else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [Finset.mul_sum]
    _ =
      ∑ r : Fin M, ∑ i : Fin M,
        u i * (if (r : ℕ) ≤ (i : ℕ) then c r A else 0) := by
        rw [Finset.sum_comm]
    _ =
      ∑ r : Fin M,
        (∑ i : Fin M, if (r : ℕ) ≤ (i : ℕ) then u i else 0) * c r A := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        calc
          ∑ i : Fin M,
              u i * (if (r : ℕ) ≤ (i : ℕ) then c r A else 0)
              =
            ∑ i : Fin M,
              (if (r : ℕ) ≤ (i : ℕ) then u i else 0) * c r A := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              by_cases hri : (r : ℕ) ≤ (i : ℕ) <;> simp [hri]
          _ =
            (∑ i : Fin M, if (r : ℕ) ≤ (i : ℕ) then u i else 0) *
              c r A := by
              rw [Finset.sum_mul]
    _ =
      ∑ r : Fin M,
        ((∑ m : Fin M, if (r : ℕ) ≤ (m : ℕ) then u m else 0) *
          c r A) := by
        rfl



theorem dirVar_prefixCoeff
    {Q : Type*} [Fintype Q] [DecidableEq Q] {M : ℕ}
    (c : Fin M → Finset Q → ℝ) (u : Fin M → ℝ) :
    dirVar (prefixCoeff c) u =
      dirVar c (prefixAdjoint u) := by
  classical
  unfold dirVar
  refine Finset.sum_congr rfl ?_
  intro A _hA
  by_cases hA : A = ∅
  · simp [hA]
  · simp [hA, dirCoeff_prefixCoeff c u A]



theorem evalWalshVec_prefixCoeff
    {Q : Type*} [Fintype Q] [DecidableEq Q] {M : ℕ}
    (c : Fin M → Finset Q → ℝ) (omega : Q → Bool) (m : Fin M) :
    evalWalshVec (prefixCoeff c) omega m =
      prefixSum (fun r : Fin M => evalWalshVec c omega r) m := by
  classical
  unfold evalWalshVec prefixCoeff prefixSum
  calc
    ∑ A : Finset Q,
        (∑ r : Fin M, if (r : ℕ) ≤ (m : ℕ) then c r A else 0) *
          walshChar omega A
        =
      ∑ A : Finset Q, ∑ r : Fin M,
        (if (r : ℕ) ≤ (m : ℕ) then c r A else 0) * walshChar omega A := by
        refine Finset.sum_congr rfl ?_
        intro A _hA
        rw [Finset.sum_mul]
    _ =
      ∑ r : Fin M, ∑ A : Finset Q,
        (if (r : ℕ) ≤ (m : ℕ) then c r A else 0) * walshChar omega A := by
        rw [Finset.sum_comm]
    _ =
      ∑ r : Fin M,
        if (r : ℕ) ≤ (m : ℕ) then
          ∑ A : Finset Q, c r A * walshChar omega A
        else
          0 := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        by_cases hrm : (r : ℕ) ≤ (m : ℕ)
        · simp [hrm]
        · simp [hrm]

theorem dirVar_nonneg
    {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    (c : I → Finset Q → ℝ) (u : I → ℝ) :
    0 ≤ dirVar c u := by
  classical
  unfold dirVar
  exact Finset.sum_nonneg fun A _hA => by
    by_cases hA : A = ∅
    · simp [hA]
    · simp [hA, sq_nonneg]













def before {N : ℕ} (q : Fin N) (B : Finset (Fin N)) : Prop :=
  ∀ r ∈ B, (r : ℕ) < (q : ℕ)


noncomputable def martCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (q : Fin N) (i : I) (B : Finset (Fin N)) : ℝ := by
  classical
  exact if before q B ∧ q ∉ B then c i (insert q B) else 0


noncomputable def dirMartVarAt
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (q : Fin N) (u : I → ℝ) : ℝ :=
  ∑ B : Finset (Fin N),
    (∑ i : I, u i * martCoeff c q i B) ^ 2

theorem dirMartVarAt_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (q : Fin N) (u : I → ℝ) :
    0 ≤ dirMartVarAt c q u := by
  unfold dirMartVarAt
  exact Finset.sum_nonneg fun B _hB => sq_nonneg _




theorem dirMartCoeff_prefixCoeff
    {N M : ℕ}
    (c : Fin M → Finset (Fin N) → ℝ)
    (q : Fin N) (u : Fin M → ℝ) (B : Finset (Fin N)) :
    (∑ i : Fin M, u i * martCoeff (prefixCoeff c) q i B) =
      ∑ i : Fin M, (prefixAdjoint u) i * martCoeff c q i B := by
  classical
  unfold martCoeff prefixCoeff prefixAdjoint
  by_cases hcond : before q B ∧ q ∉ B
  · simp only [hcond]
    calc
      ∑ i : Fin M,
          u i *
            (∑ r : Fin M,
              if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0)
          =
        ∑ i : Fin M, ∑ r : Fin M,
          u i *
            (if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [Finset.mul_sum]
      _ =
        ∑ r : Fin M, ∑ i : Fin M,
          u i *
            (if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0) := by
          rw [Finset.sum_comm]
      _ =
        ∑ r : Fin M,
          (∑ i : Fin M, if (r : ℕ) ≤ (i : ℕ) then u i else 0) *
            c r (insert q B) := by
          refine Finset.sum_congr rfl ?_
          intro r _hr
          calc
            ∑ i : Fin M,
                u i *
                  (if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0)
                =
              ∑ i : Fin M,
                (if (r : ℕ) ≤ (i : ℕ) then u i else 0) *
                  c r (insert q B) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                by_cases hri : (r : ℕ) ≤ (i : ℕ) <;> simp [hri]
            _ =
              (∑ i : Fin M, if (r : ℕ) ≤ (i : ℕ) then u i else 0) *
                c r (insert q B) := by
                rw [Finset.sum_mul]
      _ =
        ∑ r : Fin M,
          (∑ m : Fin M, if (r : ℕ) ≤ (m : ℕ) then u m else 0) *
            c r (insert q B) := by
          rfl
  · simp [hcond]



theorem dirMartVarAt_prefixCoeff
    {N M : ℕ}
    (c : Fin M → Finset (Fin N) → ℝ)
    (q : Fin N) (u : Fin M → ℝ) :
    dirMartVarAt (prefixCoeff c) q u =
      dirMartVarAt c q (prefixAdjoint u) := by
  classical
  unfold dirMartVarAt martCoeff prefixCoeff prefixAdjoint
  refine Finset.sum_congr rfl ?_
  intro B _hB
  by_cases hcond : before q B ∧ q ∉ B
  · simp only [hcond]
    congr 1
    calc
      ∑ i : Fin M,
          u i *
            (∑ r : Fin M,
              if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0)
          =
        ∑ i : Fin M, ∑ r : Fin M,
          u i *
            (if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [Finset.mul_sum]
      _ =
        ∑ r : Fin M, ∑ i : Fin M,
          u i *
            (if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0) := by
          rw [Finset.sum_comm]
      _ =
        ∑ r : Fin M,
          (∑ i : Fin M, if (r : ℕ) ≤ (i : ℕ) then u i else 0) *
            c r (insert q B) := by
          refine Finset.sum_congr rfl ?_
          intro r _hr
          calc
            ∑ i : Fin M,
                u i *
                  (if (r : ℕ) ≤ (i : ℕ) then c r (insert q B) else 0)
                =
              ∑ i : Fin M,
                (if (r : ℕ) ≤ (i : ℕ) then u i else 0) *
                  c r (insert q B) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                by_cases hri : (r : ℕ) ≤ (i : ℕ) <;> simp [hri]
            _ =
              (∑ i : Fin M, if (r : ℕ) ≤ (i : ℕ) then u i else 0) *
                c r (insert q B) := by
                rw [Finset.sum_mul]
      _ =
        ∑ r : Fin M,
          (∑ m : Fin M, if (r : ℕ) ≤ (m : ℕ) then u m else 0) *
            c r (insert q B) := by
          rfl
  · simp [hcond]



def DirectionalInfluenceBound
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (τ : ℝ) : Prop :=
  ∀ q : Fin N, ∀ u : I → ℝ,
    dirMartVarAt c q u ≤ τ * dirVar c u


theorem DirectionalInfluenceBound.mono
    {N : ℕ} {I : Type*} [Fintype I]
    {c : I → Finset (Fin N) → ℝ} {τ τ' : ℝ}
    (h : DirectionalInfluenceBound c τ) (hτ : τ ≤ τ') :
    DirectionalInfluenceBound c τ' := by
  intro q u
  exact (h q u).trans (mul_le_mul_of_nonneg_right hτ (dirVar_nonneg c u))



theorem DirectionalInfluenceBound.prefixCoeff
    {N M : ℕ} {c : Fin M → Finset (Fin N) → ℝ} {τ : ℝ}
    (h : DirectionalInfluenceBound c τ) :
    DirectionalInfluenceBound (prefixCoeff c) τ := by
  intro q u
  rw [dirMartVarAt_prefixCoeff, dirVar_prefixCoeff]
  exact h q (prefixAdjoint u)


def finsetSymmDiff {α : Type*} [DecidableEq α]
    (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

theorem mem_finsetSymmDiff
    {α : Type*} [DecidableEq α] {A B : Finset α} {a : α} :
    a ∈ finsetSymmDiff A B ↔ (a ∈ A ∧ a ∉ B) ∨ (a ∈ B ∧ a ∉ A) := by
  simp [finsetSymmDiff]

theorem walshChar_mul_boolFlipAt_of_symmDiff_mem
    {Q : Type*} [DecidableEq Q]
    {q : Q} {A B : Finset Q} (omega : Q → Bool)
    (hq : q ∈ finsetSymmDiff A B) :
    walshChar (boolFlipAt q omega) A *
        walshChar (boolFlipAt q omega) B =
      -(walshChar omega A * walshChar omega B) := by
  rcases (mem_finsetSymmDiff).mp hq with ⟨hqA, hqB⟩ | ⟨hqB, hqA⟩
  · rw [walshChar_boolFlipAt_of_mem omega hqA,
      walshChar_boolFlipAt_of_notMem omega hqB]
    ring
  · rw [walshChar_boolFlipAt_of_notMem omega hqA,
      walshChar_boolFlipAt_of_mem omega hqB]
    ring

theorem finsetSymmDiff_comm
    {α : Type*} [DecidableEq α] (A B : Finset α) :
    finsetSymmDiff A B = finsetSymmDiff B A := by
  ext a
  simp [mem_finsetSymmDiff, and_comm, or_comm]

theorem finsetSymmDiff_self
    {α : Type*} [DecidableEq α] (A : Finset α) :
    finsetSymmDiff A A = ∅ := by
  ext a
  simp [mem_finsetSymmDiff]

theorem finsetSymmDiff_eq_empty_iff
    {α : Type*} [DecidableEq α] {A B : Finset α} :
    finsetSymmDiff A B = ∅ ↔ A = B := by
  constructor
  · intro h
    ext a
    constructor
    · intro ha
      by_contra hb
      have hmem : a ∈ finsetSymmDiff A B :=
        (mem_finsetSymmDiff).mpr (Or.inl ⟨ha, hb⟩)
      simp [h] at hmem
    · intro hb
      by_contra ha
      have hmem : a ∈ finsetSymmDiff A B :=
        (mem_finsetSymmDiff).mpr (Or.inr ⟨hb, ha⟩)
      simp [h] at hmem
  · intro h
    rw [h, finsetSymmDiff_self]




theorem sum_walshChar_mul_eq_zero_of_ne
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {A B : Finset Q} (hAB : A ≠ B) :
    (∑ omega : Q → Bool, walshChar omega A * walshChar omega B) = 0 := by
  classical
  have hsdiff : finsetSymmDiff A B ≠ ∅ := by
    intro hzero
    exact hAB ((finsetSymmDiff_eq_empty_iff).mp hzero)
  rcases Finset.nonempty_iff_ne_empty.mpr hsdiff with ⟨q, hq⟩
  let S : ℝ := ∑ omega : Q → Bool, walshChar omega A * walshChar omega B
  have hperm :
      (∑ omega : Q → Bool,
          walshChar (boolFlipAt q omega) A *
            walshChar (boolFlipAt q omega) B) = S := by
    change
      (∑ omega : Q → Bool,
          walshChar (boolFlipAt q omega) A *
            walshChar (boolFlipAt q omega) B)
        =
      ∑ omega : Q → Bool, walshChar omega A * walshChar omega B
    exact
      Fintype.sum_equiv
        (boolFlipAtEquiv q)
        (fun omega : Q → Bool =>
          walshChar (boolFlipAt q omega) A *
            walshChar (boolFlipAt q omega) B)
        (fun omega : Q → Bool =>
          walshChar omega A * walshChar omega B)
        (fun _ => rfl)
  have hneg :
      (∑ omega : Q → Bool,
          walshChar (boolFlipAt q omega) A *
            walshChar (boolFlipAt q omega) B) = -S := by
    unfold S
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro omega _homega
    exact walshChar_mul_boolFlipAt_of_symmDiff_mem omega hq
  have hS : S = -S := hperm.symm.trans hneg
  linarith

theorem finsetSymmDiff_empty_right
    {α : Type*} [DecidableEq α] (A : Finset α) :
    finsetSymmDiff A ∅ = A := by
  ext a
  simp [mem_finsetSymmDiff]

theorem finsetSymmDiff_empty_left
    {α : Type*} [DecidableEq α] (A : Finset α) :
    finsetSymmDiff ∅ A = A := by
  rw [finsetSymmDiff_comm, finsetSymmDiff_empty_right]





theorem sum_insert_notMem_finset
    {α : Type*} [Fintype α] [DecidableEq α]
    (q : α) (f : Finset α → ℝ) :
    (∑ B : Finset α, if q ∉ B then f (insert q B) else 0) =
      ∑ A : Finset α, if q ∈ A then f A else 0 := by
  classical
  let s : Finset (Finset α) :=
    (Finset.univ.filter fun B : Finset α => q ∉ B)
  let t : Finset (Finset α) :=
    (Finset.univ.filter fun A : Finset α => q ∈ A)
  calc
    (∑ B : Finset α, if q ∉ B then f (insert q B) else 0)
        = ∑ B ∈ s, f (insert q B) := by
          simp [s, Finset.sum_filter]
    _ = ∑ A ∈ t, f A := by
          refine
            Finset.sum_bij
              (fun B _hB => insert q B) ?_ ?_ ?_ ?_
          · intro B hB
            simp [t]
          · intro B₁ hB₁ B₂ hB₂ hEq
            have hnot₁ : q ∉ B₁ := by simpa [s] using hB₁
            have hnot₂ : q ∉ B₂ := by simpa [s] using hB₂
            have hErase := congrArg (fun A : Finset α => A.erase q) hEq
            simpa [hnot₁, hnot₂] using hErase
          · intro A hA
            have hmem : q ∈ A := by simpa [t] using hA
            refine ⟨A.erase q, ?_, ?_⟩
            · simp [s]
            · simp [hmem]
          · intro B _hB
            rfl
    _ = ∑ A : Finset α, if q ∈ A then f A else 0 := by
          simp [t, Finset.sum_filter]



theorem sum_mem_div_card_eq
    {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (x : ℝ) :
    (∑ q : α, if q ∈ A then x / (A.card : ℝ) else 0) =
      if A = ∅ then 0 else x := by
  classical
  by_cases hA : A = ∅
  · simp [hA]
  · have hcardNat : A.card ≠ 0 := by
      exact Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hcardReal : (A.card : ℝ) ≠ 0 := by exact_mod_cast hcardNat
    calc
      (∑ q : α, if q ∈ A then x / (A.card : ℝ) else 0)
          = ∑ q ∈ A, x / (A.card : ℝ) := by
            rw [← Finset.sum_filter]
            simp
      _ = A.card • (x / (A.card : ℝ)) := by
            rw [Finset.sum_const]
      _ = x := by
            rw [nsmul_eq_mul]
            field_simp [hcardReal]
      _ = (if A = ∅ then 0 else x) := by
            simp [hA]


noncomputable def qvCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (u v : I → ℝ) (T : Finset (Fin N)) : ℝ :=
  ∑ q : Fin N,
    ∑ B : Finset (Fin N),
      ∑ C : Finset (Fin N),
        if finsetSymmDiff B C = T then
          (∑ i : I, u i * martCoeff c q i B) *
            (∑ i : I, v i * martCoeff c q i C)
        else
          0

theorem qvCoeff_comm
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (u v : I → ℝ) (T : Finset (Fin N)) :
    qvCoeff c u v T = qvCoeff c v u T := by
  classical
  unfold qvCoeff
  refine Finset.sum_congr rfl ?_
  intro q _hq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro B _hB
  refine Finset.sum_congr rfl ?_
  intro C _hC
  by_cases h : finsetSymmDiff C B = T
  · have h' : finsetSymmDiff B C = T := by
      simpa [finsetSymmDiff_comm] using h
    simp [h, h', mul_comm]
  · have h' : finsetSymmDiff B C ≠ T := by
      intro hBC
      exact h (by simpa [finsetSymmDiff_comm] using hBC)
    simp [h, h']



theorem qvCoeff_prefixCoeff
    {N M : ℕ}
    (c : Fin M → Finset (Fin N) → ℝ)
    (u v : Fin M → ℝ) (T : Finset (Fin N)) :
    qvCoeff (prefixCoeff c) u v T =
      qvCoeff c (prefixAdjoint u) (prefixAdjoint v) T := by
  classical
  unfold qvCoeff
  refine Finset.sum_congr rfl ?_
  intro q _hq
  refine Finset.sum_congr rfl ?_
  intro B _hB
  refine Finset.sum_congr rfl ?_
  intro C _hC
  by_cases h : finsetSymmDiff B C = T
  · simp [h, dirMartCoeff_prefixCoeff c q u B,
      dirMartCoeff_prefixCoeff c q v C]
  · simp [h]



noncomputable def qvErrorSq
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (u v : I → ℝ) : ℝ :=
  ∑ T : Finset (Fin N), if T = ∅ then 0 else (qvCoeff c u v T) ^ 2

theorem qvErrorSq_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (u v : I → ℝ) :
    0 ≤ qvErrorSq c u v := by
  classical
  unfold qvErrorSq
  exact Finset.sum_nonneg fun T _hT => by
    by_cases hT : T = ∅
    · simp [hT]
    · simp [hT, sq_nonneg]



theorem qvErrorSq_prefixCoeff
    {N M : ℕ}
    (c : Fin M → Finset (Fin N) → ℝ) (u v : Fin M → ℝ) :
    qvErrorSq (prefixCoeff c) u v =
      qvErrorSq c (prefixAdjoint u) (prefixAdjoint v) := by
  classical
  unfold qvErrorSq
  refine Finset.sum_congr rfl ?_
  intro T _hT
  by_cases hT : T = ∅
  · simp [hT]
  · simp [hT, qvCoeff_prefixCoeff c u v T]


def DirectionalQVBound
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (κ : ℝ) : Prop :=
  ∀ u v : I → ℝ,
    qvErrorSq c u v ≤ κ ^ 2 * dirVar c u * dirVar c v



theorem DirectionalQVBound.prefixCoeff
    {N M : ℕ} {c : Fin M → Finset (Fin N) → ℝ} {κ : ℝ}
    (h : DirectionalQVBound c κ) :
    DirectionalQVBound (prefixCoeff c) κ := by
  intro u v
  rw [qvErrorSq_prefixCoeff, dirVar_prefixCoeff, dirVar_prefixCoeff]
  exact h (prefixAdjoint u) (prefixAdjoint v)






















noncomputable def walshDerivCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (q : Fin N) (i : I) (B : Finset (Fin N)) : ℝ := by
  classical
  exact if q ∉ B then c i (insert q B) else 0

@[simp] theorem walshDerivCoeff_of_mem
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    {q : Fin N} {i : I} {B : Finset (Fin N)}
    (hq : q ∈ B) :
    walshDerivCoeff c q i B = 0 := by
  classical
  simp [walshDerivCoeff, hq]

@[simp] theorem walshDerivCoeff_of_notMem
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    {q : Fin N} {i : I} {B : Finset (Fin N)}
    (hq : q ∉ B) :
    walshDerivCoeff c q i B = c i (insert q B) := by
  classical
  simp [walshDerivCoeff, hq]





noncomputable def steinInvCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (q : Fin N) (i : I) (B : Finset (Fin N)) : ℝ := by
  classical
  exact
    if q ∉ B then
      c i (insert q B) / ((insert q B).card : ℝ)
    else
      0

@[simp] theorem steinInvCoeff_of_mem
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    {q : Fin N} {i : I} {B : Finset (Fin N)}
    (hq : q ∈ B) :
    steinInvCoeff c q i B = 0 := by
  classical
  simp [steinInvCoeff, hq]

@[simp] theorem steinInvCoeff_of_notMem
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    {q : Fin N} {i : I} {B : Finset (Fin N)}
    (hq : q ∉ B) :
    steinInvCoeff c q i B =
      c i (insert q B) / ((insert q B).card : ℝ) := by
  classical
  simp [steinInvCoeff, hq]



noncomputable def walshDerivEval
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (q : Fin N) (omega : Fin N → Bool) (i : I) : ℝ :=
  ∑ B : Finset (Fin N), walshDerivCoeff c q i B * walshChar omega B



noncomputable def steinInvDerivEval
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (q : Fin N) (omega : Fin N → Bool) (i : I) : ℝ :=
  ∑ B : Finset (Fin N), steinInvCoeff c q i B * walshChar omega B



noncomputable def gammaEval
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (omega : Fin N → Bool) (i j : I) : ℝ :=
  ∑ q : Fin N,
    walshDerivEval c q omega i * steinInvDerivEval c q omega j






noncomputable def gammaHat
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (i j : I) (T : Finset (Fin N)) : ℝ :=
  ∑ q : Fin N,
    ∑ B : Finset (Fin N),
      ∑ C : Finset (Fin N),
        if finsetSymmDiff B C = T then
          walshDerivCoeff c q i B * steinInvCoeff c q j C
        else
          0



noncomputable def walshCovCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (i j : I) : ℝ :=
  ∑ A : Finset (Fin N), if A = ∅ then 0 else c i A * c j A

theorem walshCovCoeff_comm
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (i j : I) :
    walshCovCoeff c i j = walshCovCoeff c j i := by
  classical
  unfold walshCovCoeff
  refine Finset.sum_congr rfl ?_
  intro A _hA
  by_cases hA : A = ∅
  · simp [hA]
  · simp [hA, mul_comm]

theorem walshCovCoeff_self_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (i : I) :
    0 ≤ walshCovCoeff c i i := by
  classical
  unfold walshCovCoeff
  exact Finset.sum_nonneg fun A _hA => by
    by_cases hA : A = ∅
    · simp [hA]
    · simpa [hA] using mul_self_nonneg (c i A)



theorem gammaHat_empty
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (i j : I) :
    gammaHat c i j ∅ =
      ∑ q : Fin N,
        ∑ B : Finset (Fin N),
          walshDerivCoeff c q i B * steinInvCoeff c q j B := by
  classical
  unfold gammaHat
  refine Finset.sum_congr rfl ?_
  intro q _hq
  refine Finset.sum_congr rfl ?_
  intro B _hB
  simp [finsetSymmDiff_eq_empty_iff]




theorem gammaHat_empty_eq_steinWeightedCov
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (i j : I) :
    gammaHat c i j ∅ =
      ∑ q : Fin N,
        ∑ A : Finset (Fin N),
          if q ∈ A then
            c i A * (c j A / (A.card : ℝ))
          else
            0 := by
  classical
  rw [gammaHat_empty]
  refine Finset.sum_congr rfl ?_
  intro q _hq
  have hleft :
      (∑ B : Finset (Fin N),
          walshDerivCoeff c q i B * steinInvCoeff c q j B)
        =
      ∑ B : Finset (Fin N),
        if q ∉ B then
          c i (insert q B) *
            (c j (insert q B) / ((insert q B).card : ℝ))
        else
          0 := by
    refine Finset.sum_congr rfl ?_
    intro B _hB
    by_cases hqB : q ∈ B
    · simp [hqB]
    · simp [hqB]
  rw [hleft]
  exact
    sum_insert_notMem_finset q
      (fun A : Finset (Fin N) => c i A * (c j A / (A.card : ℝ)))



theorem sum_mem_stein_weight_eq_covCoeff
    {N : ℕ} (A : Finset (Fin N)) (x y : ℝ) :
    (∑ q : Fin N,
        if q ∈ A then
          x * (y / (A.card : ℝ))
        else
          0) =
      if A = ∅ then 0 else x * y := by
  classical
  calc
    (∑ q : Fin N,
        if q ∈ A then
          x * (y / (A.card : ℝ))
        else
          0)
        =
      ∑ q : Fin N,
        if q ∈ A then
          (x * y) / (A.card : ℝ)
        else
          0 := by
        refine Finset.sum_congr rfl ?_
        intro q _hq
        by_cases hqA : q ∈ A
        · simp [hqA, mul_div_assoc]
        · simp [hqA]
    _ = if A = ∅ then 0 else x * y := by
        exact sum_mem_div_card_eq A (x * y)



theorem gammaHat_empty_eq_walshCovCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (i j : I) :
    gammaHat c i j ∅ = walshCovCoeff c i j := by
  classical
  rw [gammaHat_empty_eq_steinWeightedCov]
  unfold walshCovCoeff
  calc
    (∑ q : Fin N,
        ∑ A : Finset (Fin N),
          if q ∈ A then
            c i A * (c j A / (A.card : ℝ))
          else
            0)
        =
      ∑ A : Finset (Fin N),
        ∑ q : Fin N,
          if q ∈ A then
            c i A * (c j A / (A.card : ℝ))
          else
            0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ A : Finset (Fin N), if A = ∅ then 0 else c i A * c j A := by
        refine Finset.sum_congr rfl ?_
        intro A _hA
        exact sum_mem_stein_weight_eq_covCoeff A (c i A) (c j A)



noncomputable def boolCubeAverage
    {N : ℕ} (F : (Fin N → Bool) → ℝ) : ℝ :=
  ((Fintype.card (Fin N → Bool) : ℝ)⁻¹) *
    ∑ omega : Fin N → Bool, F omega

theorem boolCubeAverage_const_one {N : ℕ} :
    boolCubeAverage (N := N) (fun _ => (1 : ℝ)) = 1 := by
  unfold boolCubeAverage
  have hcardNat : Fintype.card (Fin N → Bool) ≠ 0 := Fintype.card_ne_zero
  have hcardReal : (Fintype.card (Fin N → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast hcardNat
  rw [Finset.sum_const]
  rw [nsmul_eq_mul]
  simp only [Finset.card_univ]
  field_simp [hcardReal]

theorem boolCubeAverage_walshChar_mul_of_ne
    {N : ℕ} {A B : Finset (Fin N)} (hAB : A ≠ B) :
    boolCubeAverage
        (fun omega : Fin N → Bool => walshChar omega A * walshChar omega B)
      = 0 := by
  unfold boolCubeAverage
  rw [sum_walshChar_mul_eq_zero_of_ne hAB]
  simp


theorem boolCubeAverage_walshChar_mul
    {N : ℕ} (A B : Finset (Fin N)) :
    boolCubeAverage
        (fun omega : Fin N → Bool => walshChar omega A * walshChar omega B)
      =
      if A = B then 1 else 0 := by
  classical
  by_cases hAB : A = B
  · subst hAB
    simpa [walshChar_mul_self] using boolCubeAverage_const_one (N := N)
  · simpa [hAB] using boolCubeAverage_walshChar_mul_of_ne (N := N) (A := A) (B := B) hAB



noncomputable def gammaFluctuationEval
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (omega : Fin N → Bool) (i j : I) : ℝ :=
  gammaEval c omega i j - walshCovCoeff c i j



noncomputable def gammaFluctuationFrobSq
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (omega : Fin N → Bool) : ℝ :=
  ∑ i : I,
    ∑ j : I,
      (gammaFluctuationEval c omega i j) ^ 2

theorem gammaFluctuationFrobSq_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ)
    (omega : Fin N → Bool) :
    0 ≤ gammaFluctuationFrobSq c omega := by
  unfold gammaFluctuationFrobSq
  exact Finset.sum_nonneg fun i _hi =>
    Finset.sum_nonneg fun j _hj => sq_nonneg _




noncomputable def gammaErrorSq
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) : ℝ :=
  ∑ i : I,
    ∑ j : I,
      ∑ T : Finset (Fin N),
        if T = ∅ then 0 else (gammaHat c i j T) ^ 2

theorem gammaErrorSq_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) :
    0 ≤ gammaErrorSq c := by
  classical
  unfold gammaErrorSq
  exact Finset.sum_nonneg fun i _hi =>
    Finset.sum_nonneg fun j _hj =>
      Finset.sum_nonneg fun T _hT => by
        by_cases h : T = ∅
        · simp [h]
        · simp [h, sq_nonneg]


noncomputable def gammaError
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) : ℝ :=
  Real.sqrt (gammaErrorSq c)

theorem gammaError_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) :
    0 ≤ gammaError c :=
  Real.sqrt_nonneg _



noncomputable def lambdaCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (q : Fin N) (i : I) : ℝ :=
  ∑ A : Finset (Fin N), if q ∈ A then (c i A) ^ 2 else 0

theorem lambdaCoeff_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (c : I → Finset (Fin N) → ℝ) (q : Fin N) (i : I) :
    0 ≤ lambdaCoeff c q i := by
  classical
  unfold lambdaCoeff
  exact Finset.sum_nonneg fun A _hA => by
    by_cases hq : q ∈ A
    · simp [hq, sq_nonneg]
    · simp [hq]



noncomputable def hyperConst (D : ℕ) : ℝ :=
  (2 : ℝ) ^ (3 * D)

theorem hyperConst_nonneg (D : ℕ) :
    0 ≤ hyperConst D := by
  unfold hyperConst
  exact pow_nonneg (by norm_num) _



noncomputable def betaCoeff
    {N : ℕ} {I : Type*} [Fintype I]
    (D : ℕ) (c : I → Finset (Fin N) → ℝ) : ℝ :=
  hyperConst D *
    ∑ q : Fin N,
      (∑ i : I, Real.sqrt (lambdaCoeff c q i)) ^ 3

theorem betaCoeff_nonneg
    {N : ℕ} {I : Type*} [Fintype I]
    (D : ℕ) (c : I → Finset (Fin N) → ℝ) :
    0 ≤ betaCoeff D c := by
  classical
  unfold betaCoeff
  exact mul_nonneg (hyperConst_nonneg D) <|
    Finset.sum_nonneg fun q _hq =>
      pow_nonneg
        (Finset.sum_nonneg fun i _hi =>
          Real.sqrt_nonneg (lambdaCoeff c q i))
        3







structure WalshSteinLowerOrthantCertificate
    {Ω' : Type*} [MeasurableSpace Ω'] {N M : ℕ}
    (μ' : Measure Ω')
    (eval : Ω' → Fin M → ℝ)
    (γ : Measure (Fin M → ℝ))
    (c : Fin M → Finset (Fin N) → ℝ)
    (D : ℕ)
    (delta boundaryConst K2 K3 gammaBudget betaBudget ε : ℝ) : Prop where
  gamma_bound : gammaError c ≤ gammaBudget
  beta_bound : betaCoeff D c ≤ betaBudget
  error_bound :
    boundaryConst * delta +
        K2 * (M : ℝ) * gammaBudget / (delta ^ 2) +
          K3 * betaBudget / (delta ^ 3) ≤ ε
  lower_orthant :
    LowerOrthantApprox μ' (fun ω => prefixVec (eval ω)) γ ε



theorem WalshSteinLowerOrthantCertificate.toLowerOrthantApprox
    {Ω' : Type*} [MeasurableSpace Ω'] {N M : ℕ}
    {μ' : Measure Ω'} {eval : Ω' → Fin M → ℝ}
    {γ : Measure (Fin M → ℝ)}
    {c : Fin M → Finset (Fin N) → ℝ}
    {D : ℕ}
    {delta boundaryConst K2 K3 gammaBudget betaBudget ε : ℝ}
    (h :
      WalshSteinLowerOrthantCertificate μ' eval γ c D delta
        boundaryConst K2 K3 gammaBudget betaBudget ε) :
    LowerOrthantApprox μ' (fun ω => prefixVec (eval ω)) γ ε :=
  h.lower_orthant












structure PrefixMartingaleCLTCertificate
    {Ω' : Type*} [MeasurableSpace Ω'] {N M : ℕ}
    (μ' : Measure Ω')
    (eval : Ω' → Fin M → ℝ)
    (γ : Measure (Fin M → ℝ))
    (c : Fin M → Finset (Fin N) → ℝ)
    (τ κ ε : ℝ) : Prop where
  directional_influence : DirectionalInfluenceBound c τ
  directional_qv : DirectionalQVBound c κ
  lower_orthant :
    LowerOrthantApprox μ' (fun ω => prefixVec (eval ω)) γ ε



theorem PrefixMartingaleCLTCertificate.mono_error
    {Ω' : Type*} [MeasurableSpace Ω'] {N M : ℕ}
    {μ' : Measure Ω'} {eval : Ω' → Fin M → ℝ}
    {γ : Measure (Fin M → ℝ)}
    {c : Fin M → Finset (Fin N) → ℝ}
    {τ κ ε ε' : ℝ}
    (h : PrefixMartingaleCLTCertificate μ' eval γ c τ κ ε)
    (hε : ε ≤ ε') :
    PrefixMartingaleCLTCertificate μ' eval γ c τ κ ε' where
  directional_influence := h.directional_influence
  directional_qv := h.directional_qv
  lower_orthant := h.lower_orthant.mono hε



theorem PrefixMartingaleCLTCertificate.crossing
    {Ω' : Type*} [MeasurableSpace Ω'] {N M : ℕ}
    {μ' : Measure Ω'} {eval : Ω' → Fin M → ℝ}
    {γ : Measure (Fin M → ℝ)}
    {c : Fin M → Finset (Fin N) → ℝ}
    {τ κ ε : ℝ}
    (h : PrefixMartingaleCLTCertificate μ' eval γ c τ κ ε)
    (a : ℝ) :
    |((μ' {ω | eval ω ∈ crossingSet a}).toReal) -
      ((γ (lowerOrthant (fun _ : Fin M => a))).toReal)| ≤ ε :=
  crossing_of_lowerOrthantApprox μ' eval γ a ε h.lower_orthant






theorem WalshSteinLowerOrthantCertificate.toPrefixMartingaleCLT
    {Ω' : Type*} [MeasurableSpace Ω'] {N M : ℕ}
    {μ' : Measure Ω'} {eval : Ω' → Fin M → ℝ}
    {γ : Measure (Fin M → ℝ)}
    {c : Fin M → Finset (Fin N) → ℝ}
    {D : ℕ}
    {delta boundaryConst K2 K3 gammaBudget betaBudget ε τ κ : ℝ}
    (h :
      WalshSteinLowerOrthantCertificate μ' eval γ c D delta
        boundaryConst K2 K3 gammaBudget betaBudget ε)
    (hinf : DirectionalInfluenceBound c τ)
    (hqv : DirectionalQVBound c κ) :
    PrefixMartingaleCLTCertificate μ' eval γ c τ κ ε where
  directional_influence := hinf
  directional_qv := hqv
  lower_orthant := h.lower_orthant

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepianInterpolation.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Erdos.Problem1144

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]



def candidateGaussianSlepianPath {n : ℕ} (a b : Fin n → E) (t : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : E :=
  Real.sin t • candidateGaussianColumns a z.1 + Real.cos t • candidateGaussianColumns b z.2


def candidateGaussianSlepianVelocity {n : ℕ} (a b : Fin n → E) (t : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : E :=
  Real.cos t • candidateGaussianColumns a z.1 - Real.sin t • candidateGaussianColumns b z.2

theorem candidate_continuous_gaussianSlepianPath {n : ℕ} (a b : Fin n → E) :
    Continuous (fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      candidateGaussianSlepianPath a b q.1 q.2) := by
  unfold candidateGaussianSlepianPath
  fun_prop [candidateGaussianColumns]


theorem candidate_hasDerivAt_gaussianSlepianPath {n : ℕ}
    (a b : Fin n → E) (t : ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    HasDerivAt (fun s => candidateGaussianSlepianPath a b s z)
      (candidateGaussianSlepianVelocity a b t z) t := by
  convert ((Real.hasDerivAt_sin t).smul_const (candidateGaussianColumns a z.1)).add
    ((Real.hasDerivAt_cos t).smul_const (candidateGaussianColumns b z.2)) using 1 <;>
    (first | rfl | simp [candidateGaussianSlepianVelocity, sub_eq_add_neg, neg_smul] <;> rfl)


theorem candidate_integrable_gaussianColumns_norm {n : ℕ} (a : Fin n → E) :
    Integrable (fun x => ‖candidateGaussianColumns a x‖) (candidatePiGaussian n) := by
  have h : Integrable (candidateGaussianColumns a) (candidatePiGaussian n) :=
    integrable_finsetSum _ fun i _ => (candidate_integrable_gaussian_coordinate i).smul_const (a i)
  exact h.norm


theorem candidate_gaussianSlepianVelocity_norm_le {n : ℕ} (a b : Fin n → E)
    (t : ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    ‖candidateGaussianSlepianVelocity a b t z‖ ≤
      ‖candidateGaussianColumns a z.1‖ + ‖candidateGaussianColumns b z.2‖ := by
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t))
    (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t))



theorem candidate_hasDerivAt_gaussianSlepianExpectation {n : ℕ}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C₀ C₁ : ℝ}
    (hC₀ : ∀ x, ‖f x‖ ≤ C₀) (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (a b : Fin n → E) (t : ℝ) :
    HasDerivAt
      (fun s => ∫ z, f (candidateGaussianSlepianPath a b s z)
        ∂((candidatePiGaussian n).prod (candidatePiGaussian n)))
      (∫ z, fderiv ℝ f (candidateGaussianSlepianPath a b t z)
        (candidateGaussianSlepianVelocity a b t z)
        ∂((candidatePiGaussian n).prod (candidatePiGaussian n))) t := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  let μ := (candidatePiGaussian n).prod (candidatePiGaussian n)
  let F := fun s z => f (candidateGaussianSlepianPath a b s z)
  let D := fun s z => fderiv ℝ f (candidateGaussianSlepianPath a b s z)
    (candidateGaussianSlepianVelocity a b s z)
  let bound := fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
    C₁ * (‖candidateGaussianColumns a z.1‖ + ‖candidateGaussianColumns b z.2‖)
  have hpath (s : ℝ) : Continuous (candidateGaussianSlepianPath a b s) := by
    unfold candidateGaussianSlepianPath
    fun_prop [candidateGaussianColumns]
  have hvel (s : ℝ) : Continuous (candidateGaussianSlepianVelocity a b s) := by
    unfold candidateGaussianSlepianVelocity
    fun_prop [candidateGaussianColumns]
  have hF (s : ℝ) : Continuous (F s) := hf.continuous.comp (hpath s)
  have hD (s : ℝ) : Continuous (D s) := (hd.continuous.comp (hpath s)).clm_apply (hvel s)
  have hb : Integrable bound μ := by
    exact (((candidate_integrable_gaussianColumns_norm a).comp_fst _).add
      ((candidate_integrable_gaussianColumns_norm b).comp_snd _)).const_mul C₁
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (bound := bound) (x₀ := t)
    (by simp) (Filter.Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    (Integrable.of_bound (hF t).aestronglyMeasurable C₀ (ae_of_all _ fun z => hC₀ _))
    (hD t).aestronglyMeasurable ?_ hb ?_).2
  · filter_upwards [] with z s _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (candidate_gaussianSlepianVelocity_norm_le a b s z) hC₁0))
  · filter_upwards [] with z s _
    exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s
      (candidate_hasDerivAt_gaussianSlepianPath a b s z))






set_option maxHeartbeats 1300000 in
theorem candidate_gaussianSlepian_derivative_eq_hessian {n : ℕ}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C₁ C₂ : ℝ}
    (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖candidateGaussianHessian f x‖ ≤ C₂)
    (a b : Fin (n + 1) → E) (t : ℝ) :
    (∫ z, fderiv ℝ f (candidateGaussianSlepianPath a b t z)
      (candidateGaussianSlepianVelocity a b t z)
      ∂((candidatePiGaussian (n + 1)).prod (candidatePiGaussian (n + 1)))) =
    Real.sin t * Real.cos t * ∫ z,
      ((∑ i, candidateGaussianHessian f (candidateGaussianSlepianPath a b t z) (a i) (a i)) -
        ∑ i, candidateGaussianHessian f (candidateGaussianSlepianPath a b t z) (b i) (b i))
      ∂((candidatePiGaussian (n + 1)).prod (candidatePiGaussian (n + 1))) := by
  let μ := (candidatePiGaussian (n + 1)).prod (candidatePiGaussian (n + 1))
  let P := candidateGaussianSlepianPath a b t
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : Continuous (candidateGaussianHessian f) :=
    (show ContDiff ℝ 0 (candidateGaussianHessian f) from hd.fderiv_right (by norm_num)).continuous
  have hP : Continuous P := by
    unfold P candidateGaussianSlepianPath
    fun_prop [candidateGaussianColumns]
  have hF (v : E) : Continuous (fun z => fderiv ℝ f (P z) v) := by fun_prop
  have hFB (v : E) : ∀ z, ‖fderiv ℝ f (P z) v‖ ≤ C₁ * ‖v‖ := fun z =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _))
  have hH (v : E) : Integrable (fun z => candidateGaussianHessian f (P z) v v) μ := by
    have hc : Continuous (fun z => candidateGaussianHessian f (P z) v v) := by fun_prop
    exact Integrable.of_bound hc.aestronglyMeasurable (C₂ * ‖v‖ * ‖v‖)
      (ae_of_all _ fun z => candidate_gaussianHessian_norm_le hC₂ _ _ _)
  have hL (i : Fin (n + 1)) : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      z.1 i * fderiv ℝ f (P z) (a i)) μ :=
    ((candidate_integrable_gaussian_coordinate i).comp_fst _).mul_bdd
      (hF _).aestronglyMeasurable (ae_of_all _ (hFB _))
  have hR (i : Fin (n + 1)) : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      z.2 i * fderiv ℝ f (P z) (b i)) μ :=
    ((candidate_integrable_gaussian_coordinate i).comp_snd _).mul_bdd
      (hF _).aestronglyMeasurable (ae_of_all _ (hFB _))
  have hiL (i : Fin (n + 1)) :
      (∫ z, z.1 i * fderiv ℝ f (P z) (a i) ∂μ) =
        Real.sin t * ∫ z, candidateGaussianHessian f (P z) (a i) (a i) ∂μ := by
    simpa [P, μ, candidateGaussianSlepianPath, add_comm] using
      candidate_gaussianColumns_integration_by_parts hf hC₁ hC₂ a b (Real.sin t) (Real.cos t) i
  have hiR (i : Fin (n + 1)) :
      (∫ z, z.2 i * fderiv ℝ f (P z) (b i) ∂μ) =
        Real.cos t * ∫ z, candidateGaussianHessian f (P z) (b i) (b i) ∂μ := by
    have h := candidate_gaussianColumns_integration_by_parts hf hC₁ hC₂ b a
      (Real.cos t) (Real.sin t) i
    rw [← integral_prod_swap (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => z.1 i * fderiv ℝ f
      (Real.sin t • candidateGaussianColumns a z.2 + Real.cos t • candidateGaussianColumns b z.1)
      (b i)), ← integral_prod_swap (fun z => candidateGaussianHessian f
      (Real.sin t • candidateGaussianColumns a z.2 + Real.cos t • candidateGaussianColumns b z.1)
      (b i) (b i))] at h
    exact h
  have he (z) : fderiv ℝ f (P z) (candidateGaussianSlepianVelocity a b t z) =
      Real.cos t * (∑ i, z.1 i * fderiv ℝ f (P z) (a i)) -
        Real.sin t * (∑ i, z.2 i * fderiv ℝ f (P z) (b i)) := by
    simp [candidateGaussianSlepianVelocity, candidateGaussianColumns, map_sub, map_smul, map_sum]
  change (∫ z, fderiv ℝ f (P z) (candidateGaussianSlepianVelocity a b t z) ∂μ) = _
  simp_rw [he]
  rw [integral_sub ((integrable_finsetSum _ fun i _ => hL i).const_mul _)
    ((integrable_finsetSum _ fun i _ => hR i).const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  simp_rw [hiL, hiR]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => hH (a i)),
    ← integral_finsetSum _ (fun i _ => hH (b i))]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hH (a i))
    (integrable_finsetSum _ fun i _ => hH (b i))]
  ring




theorem candidate_gaussianSlepian_smoothComparison {n : ℕ}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ x, ‖f x‖ ≤ C₀) (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖candidateGaussianHessian f x‖ ≤ C₂)
    (a b : Fin (n + 1) → E)
    (horder : ∀ x, (∑ i, candidateGaussianHessian f x (a i) (a i)) ≤
      ∑ i, candidateGaussianHessian f x (b i) (b i)) :
    (∫ x, f (candidateGaussianColumns a x) ∂candidatePiGaussian (n + 1)) ≤
      ∫ x, f (candidateGaussianColumns b x) ∂candidatePiGaussian (n + 1) := by
  let μ := (candidatePiGaussian (n + 1)).prod (candidatePiGaussian (n + 1))
  let F := fun t => ∫ z, f (candidateGaussianSlepianPath a b t z) ∂μ
  have hF (t : ℝ) := candidate_hasDerivAt_gaussianSlepianExpectation hf hC₀ hC₁ a b t
  have hdiff : Differentiable ℝ F := fun t => (hF t).differentiableAt
  have hanti : AntitoneOn F (Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      hdiff.continuous.continuousOn
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hF t).deriv, candidate_gaussianSlepian_derivative_eq_hessian hf hC₁ hC₂ a b t]
    have ht' : t ∈ Icc 0 (Real.pi / 2) := interior_subset ht
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_pos]))
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht'.1, Real.pi_pos], ht'.2⟩)
    · exact integral_nonpos fun z => sub_nonpos.mpr (horder _)
  have h := hanti (show 0 ∈ Icc 0 (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 2 ∈ Icc 0 (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  simp only [F, μ, candidateGaussianSlepianPath, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_zero, Real.cos_zero, one_smul, zero_smul, add_zero, zero_add] at h
  rw [integral_fun_fst (fun x => f (candidateGaussianColumns a x)),
    integral_fun_snd (fun x => f (candidateGaussianColumns b x))] at h
  simpa using h

end

end Erdos.Problem1144

end
