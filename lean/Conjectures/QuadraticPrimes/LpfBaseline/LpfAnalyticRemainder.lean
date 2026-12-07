import Conjectures.QuadraticPrimes.LpfBaseline.LpfAutomorphicKernel

namespace Conjectures.QuadraticPrimes.LpfBaselineMatrices

open Matrix

open MeasureTheory

open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory

open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set

open scoped ENNReal Pointwise Topology MatrixGroups

private theorem to_effective_modular_matrix_smul (g : SL2Z) (z : UpperHalfPlane) :
    toEffectiveModularMatrix g • z = g • z := rfl

local instance : IsIsometricSMul effectiveModularGroup UpperHalfPlane :=
  effective_modular_isometric_smul

local instance : ContinuousConstSMul effectiveModularGroup UpperHalfPlane :=
  effective_modular_continuous_const_smul

local instance (q : ℕ) : ContinuousConstSMul (effectiveGamma0 q) UpperHalfPlane :=
  effective_gamma0_continuous_const_smul q

local instance : ProperlyDiscontinuousSMul effectiveModularGroup UpperHalfPlane :=
  effective_modular_properly_discontinuous

local instance (q : ℕ) : ProperlyDiscontinuousSMul (effectiveGamma0 q) UpperHalfPlane :=
  effective_gamma0_properly_discontinuous q

open Set

open scoped Topology


noncomputable section
private def diagonalSkewFrame (r : ℝ) (hr : 0 < r) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.sqrt r, 0; 0, (Real.sqrt r)⁻¹], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne']⟩

private def typeIHalfPlaneWindow (W w : ℝ → ℂ) (Y : ℝ) (z : UpperHalfPlane) : ℂ :=
  W (z.im⁻¹) * w ((z.re / z.im) / Y)

private def typeIFrameWindow (W w : ℝ → ℂ) (Y : ℝ) (g : RealSL2) : ℂ :=
  typeIHalfPlaneWindow W w Y (g • UpperHalfPlane.I)

end
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

private def typeINormalizedBump (r : ℝ) (w : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 then (LpfBaselineRootPhases.smoothModulusWeight r (1 / p.2) : ℂ) * w (p.1 / p.2) else 0

private def typeINormalizedLogBump (r : ℝ) (w : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) : ℂ :=
  (-(Real.log p.2) : ℂ) * typeINormalizedBump r w p

private theorem typeI_normalized_bump_vanishes_low {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (w : 𝓢(ℝ, ℂ)) {p : ℝ × ℝ} (hp : p.2 < 1 / 2) : typeINormalizedBump r w p = 0 := by
  by_cases hpos : 0 < p.2
  · have h : r ^ 2 ≤ 1 / p.2 := hr₂.trans ((lt_div_iff₀ hpos).mpr (by linarith only [hp])).le
    simp only [typeINormalizedBump, if_pos hpos,
      (LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _ (fun hv => (not_lt_of_ge h) hv.2),
      Complex.ofReal_zero, zero_mul]
  · simp only [typeINormalizedBump, if_neg hpos]

theorem typeI_normalized_gram_weights_smooth {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2) :
    ContDiff ℝ ∞ (typeINormalizedBump r w) ∧ ContDiff ℝ ∞ (typeINormalizedLogBump r w) ∧
      Function.support (typeINormalizedBump r w) ⊆ Set.Icc (1 / 2) 2 ×ˢ Set.Icc (1 / 2) 1 ∧
      Function.support (typeINormalizedLogBump r w) ⊆ Set.Icc (1 / 2) 2 ×ˢ Set.Icc (1 / 2) 1 := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hSnd : ContDiffOn ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) U := contDiff_snd.contDiffOn
  have hOne : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1 / p.2) U :=
    contDiffOn_const.div hSnd (fun p hp => (show 0 < p.2 from hp).ne')
  have hQuot : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1 / p.2) U :=
    contDiff_fst.contDiffOn.div hSnd (fun p hp => (show 0 < p.2 from hp).ne')
  have hψ : ContDiff ℝ ∞ (fun t => (LpfBaselineRootPhases.smoothModulusWeight r t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (LpfBaselineRootPhases.smoothModulusWeight_properties hr).1
  have hB : ContDiffOn ℝ ∞ (typeINormalizedBump r w) U := by
    apply ((hψ.comp_contDiffOn hOne).mul ((w.smooth ⊤).comp_contDiffOn hQuot)).congr
    intro p hp
    exact if_pos hp
  have hC : ContDiff ℝ ∞ (typeINormalizedBump r w) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hpos : 0 < p.2
    · exact hB.contDiffAt (hU.mem_nhds hpos)
    · have hh : p.2 < (1 / 2 : ℝ) := by linarith only [le_of_not_gt hpos]
      have hZero : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ)) p := contDiffAt_const
      refine hZero.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := p)).tendsto (Iio_mem_nhds hh)] with q hq
      exact typeI_normalized_bump_vanishes_low hr hr₂ w hq
  have hLog : ContDiff ℝ ∞ (typeINormalizedLogBump r w) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hpos : 0 < p.2
    · have hReal : ContDiffAt ℝ ∞ (fun t : ℝ × ℝ => Real.log t.2) p :=
        (Real.contDiffAt_log.mpr hpos.ne').comp p contDiffAt_snd
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hReal.neg).mul hC.contDiffAt
    · have hh : p.2 < (1 / 2 : ℝ) := by linarith only [le_of_not_gt hpos]
      have hZero : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ)) p := contDiffAt_const
      refine hZero.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := p)).tendsto (Iio_mem_nhds hh)] with q hq
      simp only [typeINormalizedLogBump, typeI_normalized_bump_vanishes_low hr hr₂ w hq, mul_zero]
  have hSupport : Function.support (typeINormalizedBump r w) ⊆ Set.Icc (1 / 2) 2 ×ˢ Set.Icc (1 / 2) 1 := by
    intro p hp
    have hLo : (1 / 2 : ℝ) ≤ p.2 := le_of_not_gt fun h => hp (typeI_normalized_bump_vanishes_low hr hr₂ w h)
    have hpos : 0 < p.2 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hLo
    have hψ' : LpfBaselineRootPhases.smoothModulusWeight r (1 / p.2) ≠ 0 := fun h =>
      hp (by simp only [typeINormalizedBump, if_pos hpos, h, Complex.ofReal_zero, zero_mul])
    have hInv : (1 / p.2) ∈ Set.Ioo (1 : ℝ) (r ^ 2) := by
      by_contra h
      exact hψ' ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _ h)
    have hHi : p.2 ≤ 1 := by linarith only [(lt_div_iff₀ hpos).mp hInv.1]
    have hW : p.1 / p.2 ∈ Set.Icc (1 : ℝ) 2 := hw (fun h => hp (by simp [typeINormalizedBump, hpos, h]))
    refine ⟨⟨?_, ?_⟩, hLo, hHi⟩
    · have h₁ := (le_div_iff₀ hpos).mp hW.1
      linarith only [hLo, h₁]
    · have h₂ := (div_le_iff₀ hpos).mp hW.2
      linarith only [hHi, h₂]
  exact ⟨hC, hLog, hSupport, fun p hp => hSupport (fun h => hp (by simp [typeINormalizedLogBump, h]))⟩

theorem typeI_normalized_log_gram_weight {P Y y : ℝ} (hP : 0 < P) (hY : 0 < Y) (hy : 0 < y)
    (x r : ℝ) (w : 𝓢(ℝ, ℂ)) :
    let p : ℝ × ℝ := (x / (Y / P), y / (1 / P))
    (LpfBaselineRootPhases.smoothModulusWeight r ((1 / y) / P) : ℂ) *
        (Real.log (1 / y) : ℂ) * w ((x / y) / Y) =
      (Real.log P : ℂ) * typeINormalizedBump r w p + typeINormalizedLogBump r w p := by
  intro p
  have hp : 0 < p.2 := div_pos hy (one_div_pos.mpr hP)
  have hV : 1 / p.2 = (1 / y) / P := by
    change 1 / (y / (1 / P)) = (1 / y) / P
    field_simp [hP.ne', hy.ne'] <;> ring
  have hU : p.1 / p.2 = (x / y) / Y := by
    change x / (Y / P) / (y / (1 / P)) = x / y / Y
    field_simp [hP.ne', hY.ne', hy.ne'] <;> ring
  have hScale : P / p.2 = 1 / y := by
    change P / (y / (1 / P)) = 1 / y
    field_simp [hP.ne', hy.ne'] <;> ring
  have hLog : Real.log (1 / y) = Real.log P - Real.log p.2 := by
    rw [← hScale, Real.log_div hP.ne' hp.ne']
  simp only [typeINormalizedLogBump, typeINormalizedBump, if_pos hp, hV, hU, hLog, Complex.ofReal_sub,
    Complex.ofReal_neg]
  ring

end
noncomputable section
open scoped MatrixGroups SchwartzMap ContDiff

private theorem diagonal_skew_frame_action {R : ℝ} (hR : 0 < R) (z : UpperHalfPlane) :
    (↑(diagonalSkewFrame R hR • z) : ℂ) = (R : ℂ) * (z : ℂ) := by
  have hD := UpperHalfPlane.coe_specialLinearGroup_apply (diagonalSkewFrame R hR) z
  rw [hD]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  change ((Real.sqrt R : ℂ) * (z : ℂ) + (0 : ℝ)) /
      ((0 : ℝ) * (z : ℂ) + ((Real.sqrt R)⁻¹ : ℝ)) = _
  simp only [Complex.ofReal_zero, Complex.ofReal_inv, zero_mul, add_zero, zero_add]
  calc
    _ = ((Real.sqrt R : ℂ) * (Real.sqrt R : ℂ)) * (z : ℂ) := by
      rw [div_inv_eq_mul]
      ring
    _ = _ := by rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hR.le]

private def typeIActualLogWeight (r P : ℝ) (t : ℝ) : ℂ :=
  (LpfBaselineRootPhases.smoothModulusWeight r (t / P) : ℂ) * (Real.log t : ℂ)

theorem typeI_frame_window_after_unskew {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (r : ℝ) (w : 𝓢(ℝ, ℂ)) (g : RealSL2) :
    let D := diagonalSkewFrame (Y / P) (div_pos hY hP)
    let z := g • UpperHalfPlane.I
    let p := (z.re, Y * z.im)
    typeIFrameWindow (typeIActualLogWeight r P) w Y (D * g) =
      (Real.log P : ℂ) * typeINormalizedBump r w p + typeINormalizedLogBump r w p := by
  intro D z p
  let R := Y / P
  have hR : 0 < R := div_pos hY hP
  have hDiag : (↑(D • z) : ℂ) = (R : ℂ) * (z : ℂ) := diagonal_skew_frame_action hR z
  have hx : (D • z).re = R * z.re := by
    change (↑(D • z) : ℂ).re = R * (z : ℂ).re
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re hDiag
  have hy : (D • z).im = R * z.im := by
    change (↑(D • z) : ℂ).im = R * (z : ℂ).im
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using congrArg Complex.im hDiag
  have hYz : 0 < R * z.im := mul_pos hR z.im_pos
  have hCoord : (R * z.re / (Y / P), R * z.im / (1 / P)) = p := by
    dsimp only [R, p]
    apply Prod.ext
    · field_simp [hP.ne', hY.ne'] <;> ring
    · field_simp [hP.ne']
  have h := typeI_normalized_log_gram_weight hP hY hYz (R * z.re) r w
  dsimp only at h
  rw [hCoord] at h
  unfold typeIFrameWindow typeIHalfPlaneWindow typeIActualLogWeight
  rw [mul_smul]
  change (LpfBaselineRootPhases.smoothModulusWeight r ((D • z).im⁻¹ / P) : ℂ) *
        (Real.log ((D • z).im⁻¹) : ℂ) * w (((D • z).re / (D • z).im) / Y) = _
  rw [hx, hy]
  simpa only [one_div] using h

end

noncomputable section
open Real Set
open scoped ContDiff Topology

theorem bounded_unskewed_weight_derivatives {F : UnskewCoordinates → ℂ} (hF : ContDiff ℝ ∞ F)
    (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 5 : ℝ) 4 ×ˢ Set.Icc (1 / 5 : ℝ) 2,
      ‖(unskewedLaplacian^[j]) ((unskewedAngular^[k]) F) p‖ ≤ C := by
  have hAng : ContDiff ℝ ∞ ((unskewedAngular^[k]) F) := by
    induction k with
    | zero => exact hF
    | succ k hk => rw [Function.iterate_succ_apply']; exact contDiff_unskewed_angular hk
  have hLap : ContDiff ℝ ∞ ((unskewedLaplacian^[j]) ((unskewedAngular^[k]) F)) := by
    induction j with
    | zero => exact hAng
    | succ j hj => rw [Function.iterate_succ_apply']; exact contDiff_unskewed_laplacian hj
  let B := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 5 : ℝ) 4 ×ˢ Set.Icc (1 / 5 : ℝ) 2
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hLap.continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun p hp => (hC p hp).trans (le_max_left _ _)⟩

end

open Matrix

private theorem twice_balanced_remainder_bounds (n : ℤ) {q : ℕ} (hq : 0 < q) :
    -(q : ℤ) ≤ 2 * n.bmod q ∧ 2 * n.bmod q ≤ q := by
  have hlo := Int.le_bmod (x := n) hq
  have hhi := Int.bmod_lt (x := n) hq
  omega

private theorem gram_entries_of_det_one (q : ℕ) (n m : ℤ) (hq : 0 < q)
    (hdet : (q : ℤ) * m - n ^ 2 = 1) :
    ∃ a b c d : ℤ, (q : ℤ) = a ^ 2 + b ^ 2 ∧ n = a * c + b * d ∧
      m = c ^ 2 + d ^ 2 ∧ a * d - b * c = 1 := by
  induction q using Nat.strong_induction_on generalizing n m with
  | ind q ih =>
    by_cases hqone : q = 1
    · subst q
      refine ⟨1, 0, n, 1, by simp, by simp, ?_, by simp⟩
      simp only [one_pow]
      simpa using (show m = n ^ 2 + 1 by push_cast at hdet; linarith)
    · let t : ℤ := n.bdiv q
      let r : ℤ := n.bmod q
      let k : ℤ := m - 2 * t * n + t ^ 2 * (q : ℤ)
      have hr : r + (q : ℤ) * t = n := Int.bmod_add_bdiv n q
      have hr_sub : r = n - (q : ℤ) * t := eq_sub_of_add_eq hr
      have hkd : (q : ℤ) * k = r ^ 2 + 1 := by
        rw [hr_sub]
        dsimp only [k]
        linear_combination hdet
      obtain ⟨hlo, hhi⟩ := twice_balanced_remainder_bounds n hq
      change -(q : ℤ) ≤ 2 * r at hlo
      change 2 * r ≤ (q : ℤ) at hhi
      have hkpos : 0 < k := by
        have hq' : (0 : ℤ) < q := by exact_mod_cast hq
        by_contra! hkneg
        have hbad := mul_nonpos_of_nonneg_of_nonpos hq'.le hkneg
        nlinarith [sq_nonneg r]
      have hklt : k < (q : ℤ) := by
        have hq' : (0 : ℤ) < q := by exact_mod_cast hq
        have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
        have hbound := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ (q : ℤ) + 2 * r by omega)
        have hsquare := mul_nonneg (sub_nonneg.mpr hq2) (show 0 ≤ (q : ℤ) + 2 by omega)
        exact (Int.mul_lt_mul_left hq').mp (by nlinarith [hbound, hsquare, hkd])
      have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
      have hkpos' : 0 < k.toNat := by exact_mod_cast (show (0 : ℤ) < (k.toNat : ℤ) by rwa [hkcast])
      have hklt' : k.toNat < q := by exact_mod_cast (show (k.toNat : ℤ) < q by rwa [hkcast])
      have hrec : (k.toNat : ℤ) * (q : ℤ) - (-r) ^ 2 = 1 := by
        rw [hkcast]
        linear_combination hkd
      obtain ⟨a, b, c, d, ha, hb, hc, hd⟩ := ih k.toNat hklt' (-r) q hkpos' hrec
      rw [hkcast] at ha
      have hm : m = k + 2 * t * r + t ^ 2 * (q : ℤ) := by
        dsimp only [k]
        linear_combination -2 * t * hr
      refine ⟨-c, -d, a - t * c, b - t * d, ?_, ?_, ?_, ?_⟩
      · linear_combination hc
      · linear_combination -hb + t * hc - hr
      · linear_combination ha - 2 * t * hb + t ^ 2 * hc + hm
      · linear_combination hd

theorem gram_of_det_one (q : ℕ) (n m : ℤ) (hq : 0 < q) (hdet : (q : ℤ) * m - n ^ 2 = 1) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ).transpose =
        !![(q : ℤ), n; n, m] := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd⟩ := gram_entries_of_det_one q n m hq hdet
  let g : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
  have hg : g.det = 1 := by simpa [g, Matrix.det_fin_two] using hd
  refine ⟨⟨g, hg⟩, ?_⟩
  change g * g.transpose = !![(q : ℤ), n; n, m]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [g, Matrix.mul_apply, Fin.sum_univ_two, pow_two] using ha.symm
  · simpa [g, Matrix.mul_apply, Fin.sum_univ_two] using hb.symm
  · simpa [g, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hb.symm
  · simpa [g, Matrix.mul_apply, Fin.sum_univ_two, pow_two] using hc.symm

theorem quadratic_congruence_iff_gram {q : ℕ} {n : ℤ} (hq : 0 < q) :
    (q : ℤ) ∣ n ^ 2 + 1 ↔ ∃ (m : ℤ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ),
      (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ).transpose =
        !![(q : ℤ), n; n, m] := by
  constructor
  · rintro ⟨m, hm⟩
    have hd : (q : ℤ) * m - n ^ 2 = 1 := by linarith
    obtain ⟨g, hg⟩ := gram_of_det_one q n m hq hd
    exact ⟨m, g, hg⟩
  · rintro ⟨m, g, hg⟩
    have hdet := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_transpose, g.property, mul_one] at hdet
    rw [Matrix.det_fin_two_of] at hdet
    refine ⟨m, ?_⟩
    linear_combination hdet

def gramMatrix (g : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ :=
  (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ).transpose

private theorem gram_mul (g h : SL2Z) :
    gramMatrix (g * h) =
      (g : Matrix (Fin 2) (Fin 2) ℤ) * gramMatrix h * (g : Matrix (Fin 2) (Fin 2) ℤ).transpose := by
  simp only [gramMatrix, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, mul_assoc]

private theorem gram_one : gramMatrix (1 : SL2Z) = 1 := by simp [gramMatrix]

private theorem gram_eq_iff_translate (g h : SL2Z) :
    gramMatrix g = gramMatrix h ↔ gramMatrix (h⁻¹ * g) = 1 := by
  constructor
  · intro hgh
    rw [gram_mul, hgh, ← gram_mul, inv_mul_cancel, gram_one]
  · intro hgh
    have hs := gram_mul h (h⁻¹ * g)
    rw [mul_inv_cancel_left, hgh, mul_one] at hs
    exact hs

private def rotation : Fin 4 → SL2Z := ![
  ⟨!![1, 0; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩,
  ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩,
  ⟨!![-1, 0; 0, -1], by norm_num [Matrix.det_fin_two_of]⟩,
  ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two_of]⟩]

private theorem gram_rotation (k : Fin 4) : gramMatrix (rotation k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [rotation, gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem rotation_injective : Function.Injective rotation := by
  intro i j hij
  have ha := congrArg (fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hij
  have hb := congrArg (fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hij
  fin_cases i <;> fin_cases j <;> norm_num [rotation] at ha <;>
    norm_num [rotation] at hb <;> rfl

private theorem rotation_of_gram_one (g : SL2Z) (hg : gramMatrix g = 1) :
    ∃ k, rotation k = g := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
    change M * M.transpose = 1 at hg
    have hnorm : a ^ 2 + b ^ 2 = 1 := by
      have h00 := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℤ => G 0 0) hg
      simpa [M, Matrix.mul_apply, Fin.sum_univ_two, pow_two] using h00
    have hdot : a * c + b * d = 0 := by
      have h01 := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℤ => G 0 1) hg
      simpa [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h01
    by_cases ha : a = 0
    · have hb : b ^ 2 = 1 := by simpa [ha] using hnorm
      rcases sq_eq_one_iff.mp hb with hb | hb
      · have hc : c = -1 := by norm_num [ha, hb] at hdet; omega
        have hd : d = 0 := by simpa [ha, hb] using hdot
        exact ⟨3, Subtype.ext (by simp [rotation, ha, hb, hc, hd])⟩
      · have hc : c = 1 := by simpa [ha, hb] using hdet
        have hd : d = 0 := by norm_num [ha, hb] at hdot; omega
        exact ⟨1, Subtype.ext (by simp [rotation, ha, hb, hc, hd])⟩
    · have hap := sq_pos_of_ne_zero ha
      have hal : 1 ≤ a ^ 2 := by omega
      have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg b])
      have hasq : a ^ 2 = 1 := by simpa [hb] using hnorm
      rcases sq_eq_one_iff.mp hasq with ha | ha
      · have hc : c = 0 := by simpa [ha, hb] using hdot
        have hd : d = 1 := by simpa [ha, hb] using hdet
        exact ⟨0, Subtype.ext (by simp [rotation, ha, hb, hc, hd])⟩
      · have hc : c = 0 := by norm_num [ha, hb] at hdot; omega
        have hd : d = -1 := by norm_num [ha, hb] at hdet; omega
        exact ⟨2, Subtype.ext (by simp [rotation, ha, hb, hc, hd])⟩

noncomputable def gramFiberEquiv (g : SL2Z) : Fin 4 ≃ {h : SL2Z // gramMatrix h = gramMatrix g} := by
  refine Equiv.ofBijective (fun k => ⟨g * rotation k, ?_⟩) ⟨?_, ?_⟩
  · rw [gram_mul, gram_rotation, mul_one]
    rfl
  · intro i j hij
    apply rotation_injective
    apply mul_left_cancel (a := g)
    exact congrArg Subtype.val hij
  · intro h
    have ht := (gram_eq_iff_translate h.val g).mp h.property
    obtain ⟨k, hk⟩ := rotation_of_gram_one (g⁻¹ * h.val) ht
    refine ⟨k, Subtype.ext ?_⟩
    change g * rotation k = h.val
    rw [hk, mul_inv_cancel_left]

private theorem gram_symmetric_entry (g : SL2Z) :
    gramMatrix g 1 0 = gramMatrix g 0 1 := by
  have hsymm : (gramMatrix g).transpose = gramMatrix g := by simp [gramMatrix]
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hsymm

private theorem gram_det_one (g : SL2Z) : (gramMatrix g).det = 1 := by
  unfold gramMatrix
  rw [Matrix.det_mul, Matrix.det_transpose, g.property, one_mul]

private theorem gram_eq_of_entries (g h : SL2Z) {q : ℕ} {n : ℤ} (hq : 0 < q)
    (hg0 : gramMatrix g 0 0 = q) (hh0 : gramMatrix h 0 0 = q)
    (hg1 : gramMatrix g 0 1 = n) (hh1 : gramMatrix h 0 1 = n) :
    gramMatrix g = gramMatrix h := by
  have hgdet := gram_det_one g
  have hhdet := gram_det_one h
  simp only [Matrix.det_fin_two, gram_symmetric_entry, hg0, hh0, hg1, hh1] at hgdet hhdet
  have hbottom : gramMatrix g 1 1 = gramMatrix h 1 1 := by
    apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne')
    linear_combination hgdet - hhdet
  ext i j
  fin_cases i <;> fin_cases j
  · exact hg0.trans hh0.symm
  · exact hg1.trans hh1.symm
  · change gramMatrix g 1 0 = gramMatrix h 1 0
    simpa only [gram_symmetric_entry] using hg1.trans hh1.symm
  · exact hbottom

theorem quadratic_congruence_four_lifts {q : ℕ} {n : ℤ} (hq : 0 < q)
    (hd : (q : ℤ) ∣ n ^ 2 + 1) :
    Nonempty (Fin 4 ≃ {g : SL2Z // gramMatrix g 0 0 = q ∧ gramMatrix g 0 1 = n}) := by
  obtain ⟨m, g, h⟩ := (quadratic_congruence_iff_gram hq).mp hd
  change gramMatrix g = !![(q : ℤ), n; n, m] at h
  have h0 : gramMatrix g 0 0 = q :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  have h1 : gramMatrix g 0 1 = n :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  refine ⟨(gramFiberEquiv g).trans (Equiv.subtypeEquivRight (fun t => ?_))⟩
  exact ⟨fun ht => ⟨(congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) ht).trans h0,
                     (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) ht).trans h1⟩,
    fun ht => gram_eq_of_entries t g hq ht.1 h0 ht.2 h1⟩

private theorem rotated_gram_bottom (g : SL2Z) :
    gramMatrix (rotation 1 * g) 1 1 = gramMatrix g 0 0 := by
  rw [gram_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  norm_num [rotation]

private theorem rotated_gram_off_diagonal (g : SL2Z) :
    gramMatrix (rotation 1 * g) 0 1 = -gramMatrix g 0 1 := by
  rw [gram_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  norm_num [rotation, gram_symmetric_entry]

theorem quadratic_congruence_four_lifts_bottom {q : ℕ} {n : ℤ} (hq : 0 < q)
    (hd : (q : ℤ) ∣ n ^ 2 + 1) :
    Nonempty (Fin 4 ≃ {g : SL2Z // gramMatrix g 1 1 = q ∧ gramMatrix g 0 1 = n}) := by
  have hdneg : (q : ℤ) ∣ (-n) ^ 2 + 1 := by simpa only [neg_sq] using hd
  obtain ⟨e⟩ := quadratic_congruence_four_lifts hq hdneg
  refine ⟨e.trans ((Equiv.mulLeft (rotation 1)).subtypeEquiv (fun g => ?_))⟩
  change (gramMatrix g 0 0 = q ∧ gramMatrix g 0 1 = -n) ↔
    (gramMatrix (rotation 1 * g) 1 1 = q ∧ gramMatrix (rotation 1 * g) 0 1 = n)
  rw [rotated_gram_bottom, rotated_gram_off_diagonal, neg_eq_iff_eq_neg]

private theorem gamma0_preserves_bottom_divisor {N : ℕ} {u g : SL2Z}
    (hu : u ∈ CongruenceSubgroup.Gamma0 N) (hg : (N : ℤ) ∣ gramMatrix g 1 1) :
    (N : ℤ) ∣ gramMatrix (u * g) 1 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := u
  let B := gramMatrix g
  have heq : gramMatrix (u * g) 1 1 =
      (A 1 0 * B 0 0 + A 1 1 * B 1 0) * A 1 0 +
      (A 1 0 * B 0 1 + A 1 1 * B 1 1) * A 1 1 := by
    rw [gram_mul]
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  have hu0 : (A 1 0 : ZMod N) = 0 := CongruenceSubgroup.Gamma0_mem.mp hu
  have hg0 : (B 1 1 : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [heq, Int.cast_add, Int.cast_mul, hu0, hg0, zero_mul, mul_zero, zero_add]

theorem gram_bottom_dvd_iff {N : ℕ} {u g : SL2Z} (hu : u ∈ CongruenceSubgroup.Gamma0 N) :
    (N : ℤ) ∣ gramMatrix (u * g) 1 1 ↔ (N : ℤ) ∣ gramMatrix g 1 1 := by
  refine ⟨fun hv => ?_, gamma0_preserves_bottom_divisor hu⟩
  simpa only [inv_mul_cancel_left] using
    gamma0_preserves_bottom_divisor ((CongruenceSubgroup.Gamma0 N).inv_mem hu) hv

private theorem lower_translation_gamma0_iff (N : ℕ) (g : SL2Z) (r : ℤ) :
    g * lowerTranslation (-r) ∈ CongruenceSubgroup.Gamma0 N ↔
      (g 1 0 : ZMod N) = (g 1 1 : ZMod N) * (r : ZMod N) := by
  rw [CongruenceSubgroup.Gamma0_mem]
  change ((g.val * (lowerTranslation (-r)).val) 1 0 : ZMod N) = 0 ↔ _
  simp [Matrix.mul_apply, Fin.sum_univ_two, lowerTranslation]
  rw [← sub_eq_add_neg, sub_eq_zero]

private theorem gram_bottom_dvd_as_modular_norm (N : ℕ) (g : SL2Z) :
    (N : ℤ) ∣ gramMatrix g 1 1 ↔ (g 1 0 : ZMod N) ^ 2 + (g 1 1 : ZMod N) ^ 2 = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

private theorem root_iff_modular_norm (N : ℕ) (r : Fin N) :
    r ∈ LpfBaselineRootPhases.quadraticRoots N ↔ (r.val : ZMod N) ^ 2 + 1 = 0 := by
  simp only [LpfBaselineRootPhases.quadraticRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, Int.cast_one, Int.cast_natCast]

theorem gram_bottom_dvd_iff_unique_root_coset {N : ℕ} (hN : 0 < N) (g : SL2Z) :
    (N : ℤ) ∣ gramMatrix g 1 1 ↔
      ∃! r : Fin N, r ∈ LpfBaselineRootPhases.quadraticRoots N ∧
        g * lowerTranslation (-((r.val : ℕ) : ℤ)) ∈ CongruenceSubgroup.Gamma0 N := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let c : ZMod N := (g 1 0 : ZMod N)
  let d : ZMod N := (g 1 1 : ZMod N)
  rw [gram_bottom_dvd_as_modular_norm]
  change c ^ 2 + d ^ 2 = 0 ↔ _
  constructor
  · intro hn
    have hcop : IsCoprime c d :=
      (Matrix.SpecialLinearGroup.isCoprime_row g 1).map (Int.castRingHom (ZMod N))
    obtain ⟨a, b, hab⟩ := hcop
    have hd : IsUnit d := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨(b ^ 2 - a ^ 2) * d + 2 * a * b * c, ?_⟩
      linear_combination (a * c + b * d + 1) * hab - a ^ 2 * hn
    obtain ⟨e, he⟩ := isUnit_iff_exists_inv.mp hd
    let R := e * c
    have hrel : c = d * R := by
      dsimp only [R]
      rw [← mul_assoc, he, one_mul]
    have hR : R ^ 2 + 1 = 0 := by
      apply (hd.pow 2).mul_left_cancel
      calc
        d ^ 2 * (R ^ 2 + 1) = (d * R) ^ 2 + d ^ 2 := by ring
        _ = c ^ 2 + d ^ 2 := congrArg (fun t : ZMod N => t ^ 2 + d ^ 2) hrel.symm
        _ = d ^ 2 * 0 := by rw [hn, mul_zero]
    let r : Fin N := ⟨R.val, ZMod.val_lt R⟩
    have hr : (r.val : ZMod N) = R := ZMod.natCast_zmod_val R
    refine ⟨r, ⟨(root_iff_modular_norm N r).mpr (by rwa [hr]), ?_⟩, ?_⟩
    · apply (lower_translation_gamma0_iff N g (r.val : ℤ)).mpr
      simpa only [c, d, Int.cast_natCast, hr] using hrel
    · intro s hs
      have hother := (lower_translation_gamma0_iff N g (s.val : ℤ)).mp hs.2
      rw [Int.cast_natCast] at hother
      change c = d * (s.val : ZMod N) at hother
      have hc : (s.val : ZMod N) = R := hd.mul_left_cancel (hother.symm.trans hrel)
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt s.isLt] using congrArg ZMod.val hc
  · rintro ⟨r, ⟨hr, hcoset⟩, _⟩
    have hnorm := (root_iff_modular_norm N r).mp hr
    have hs := (lower_translation_gamma0_iff N g (r.val : ℤ)).mp hcoset
    rw [Int.cast_natCast] at hs
    change c = d * (r.val : ZMod N) at hs
    rw [hs]
    linear_combination d ^ 2 * hnorm

def heegnerQuartic {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) : R :=
  (c₁ * a₂ - a₁ * c₂) ^ 2 - 4 * (b₁ * c₂ - c₁ * b₂) * (a₁ * b₂ - b₁ * a₂)

private theorem heegner_quartic_zero {R : Type*} [CommRing R]
    {a₁ b₁ c₁ a₂ b₂ c₂ x y : R} (hxy : IsCoprime x y)
    (h₁ : a₁ * x ^ 2 + 2 * b₁ * x * y + c₁ * y ^ 2 = 0)
    (h₂ : a₂ * x ^ 2 + 2 * b₂ * x * y + c₂ * y ^ 2 = 0) :
    heegnerQuartic a₁ b₁ c₁ a₂ b₂ c₂ = 0 := by
  let U := b₁ * c₂ - c₁ * b₂
  let V := c₁ * a₂ - a₁ * c₂
  let W := a₁ * b₂ - b₁ * a₂
  change V ^ 2 - 4 * U * W = 0
  have hVx : x ^ 2 * V = 2 * x * y * U := by
    dsimp only [V, U]
    linear_combination c₁ * h₂ - c₂ * h₁
  have hWy : x ^ 2 * W = y ^ 2 * U := by
    dsimp only [W, U]
    linear_combination b₂ * h₁ - b₁ * h₂
  have hVy : y ^ 2 * V = 2 * x * y * W := by
    dsimp only [V, W]
    linear_combination a₂ * h₁ - a₁ * h₂
  have hx : x ^ 4 * (V ^ 2 - 4 * U * W) = 0 := by
    calc
      _ = (x ^ 2 * V) ^ 2 - 4 * (x ^ 2 * U) * (x ^ 2 * W) := by ring
      _ = _ := by rw [hVx, hWy]; ring
  have hy : y ^ 4 * (V ^ 2 - 4 * U * W) = 0 := by
    calc
      _ = (y ^ 2 * V) ^ 2 - 4 * (y ^ 2 * U) * (y ^ 2 * W) := by ring
      _ = _ := by rw [hVy, ← hWy]; ring
  have hcop : IsCoprime (x ^ 4) (y ^ 4) := hxy.pow
  obtain ⟨r, s, h⟩ := hcop
  linear_combination r * hx + s * hy - (V ^ 2 - 4 * U * W) * h

private theorem int_cast_heegnerQuartic {R : Type*} [CommRing R]
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    ((heegnerQuartic a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) : R) =
      heegnerQuartic (a₁ : R) (b₁ : R) (c₁ : R) (a₂ : R) (b₂ : R) (c₂ : R) := by
  simp only [heegnerQuartic, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

theorem dvd_heegnerQuartic_of_common_root {q : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ x y : ℤ}
    (hxy : IsCoprime x y)
    (h₁ : (q : ℤ) ∣ a₁ * x ^ 2 + 2 * b₁ * x * y + c₁ * y ^ 2)
    (h₂ : (q : ℤ) ∣ a₂ * x ^ 2 + 2 * b₂ * x * y + c₂ * y ^ 2) :
    (q : ℤ) ∣ heegnerQuartic a₁ b₁ c₁ a₂ b₂ c₂ := by
  have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁
  have hb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₂
  push_cast at ha hb
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [int_cast_heegnerQuartic]
  exact heegner_quartic_zero (hxy.map (Int.castRingHom (ZMod q))) ha hb

theorem heegnerQuartic_pos {h a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} (hh : 0 < h)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₁ : a₁ * c₁ - b₁ ^ 2 = h) (h₂ : a₂ * c₂ - b₂ ^ 2 = h)
    (hne : (a₁, b₁, c₁) ≠ (a₂, b₂, c₂)) :
    0 < heegnerQuartic a₁ b₁ c₁ a₂ b₂ c₂ := by
  let T := a₁ * c₂ + a₂ * c₁ - 2 * b₁ * b₂
  have hmix : a₁ * a₂ * (T - 2 * h) =
      (a₁ * b₂ - a₂ * b₁) ^ 2 + h * (a₁ - a₂) ^ 2 := by
    dsimp only [T]
    linear_combination a₂ ^ 2 * h₁ + a₁ ^ 2 * h₂
  have hp := sq_nonneg (a₁ * b₂ - a₂ * b₁)
  have hq := mul_nonneg hh.le (sq_nonneg (a₁ - a₂))
  have hstrict : 0 < (a₁ * b₂ - a₂ * b₁) ^ 2 + h * (a₁ - a₂) ^ 2 := by
    by_contra! hbad
    have hqa : h * (a₁ - a₂) ^ 2 = 0 := by linarith only [hbad, hp, hq]
    have ha : a₁ = a₂ := sub_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hqa).resolve_left hh.ne'))
    have hpb : (a₁ * b₂ - a₂ * b₁) ^ 2 = 0 := by linarith only [hbad, hp, hq]
    have hb₀ : a₁ * b₂ - a₂ * b₁ = 0 := sq_eq_zero_iff.mp hpb
    have hb : b₁ = b₂ := by
      rw [← ha, sub_eq_zero] at hb₀
      exact (mul_left_cancel₀ ha₁.ne' hb₀).symm
    have hc : c₁ = c₂ := by
      rw [← ha, ← hb] at h₂
      apply mul_left_cancel₀ ha₁.ne'
      linear_combination h₁ - h₂
    exact hne (by simp only [ha, hb, hc])
  rw [← hmix] at hstrict
  have hT : 2 * h < T := sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos ha₁ ha₂)).mp hstrict)
  have he : heegnerQuartic a₁ b₁ c₁ a₂ b₂ c₂ = (T - 2 * h) * (T + 2 * h) := by
    calc
      _ = T ^ 2 - 4 * (a₁ * c₁ - b₁ ^ 2) * (a₂ * c₂ - b₂ ^ 2) := by
        dsimp only [T, heegnerQuartic]
        ring
      _ = _ := by rw [h₁, h₂]; ring
  rw [he]
  exact mul_pos (sub_pos.mpr hT) (by linarith)

theorem sum_root_levels_dvd_le {F : ℤ} (hF : F ≠ 0) (levels : Finset ℕ) :
    (∑ q ∈ levels.filter (fun q : ℕ => (q : ℤ) ∣ F), LpfBaselineDensity.rho q) ≤
      F.natAbs.divisors.card ^ 2 := by
  let S := levels.filter (fun q : ℕ => (q : ℤ) ∣ F)
  have hn : F.natAbs ≠ 0 := by simpa using hF
  have hdiv : ∀ q ∈ S, q ∣ F.natAbs := by
    intro q hq
    change ((q : ℤ).natAbs) ∣ F.natAbs
    exact Int.natAbs_dvd_natAbs.mpr (Finset.mem_filter.mp hq).2
  have hcard : S.card ≤ F.natAbs.divisors.card := by
    apply Finset.card_le_card
    exact fun q hq => Nat.mem_divisors.mpr ⟨hdiv q hq, hn⟩
  change (∑ q ∈ S, LpfBaselineDensity.rho q) ≤ F.natAbs.divisors.card ^ 2
  calc
    _ ≤ ∑ _q ∈ S, F.natAbs.divisors.card := by
      apply Finset.sum_le_sum
      intro q hq
      exact (LpfBaselineDensity.rho_le_divisor_count q).trans (Finset.card_le_card
        (Nat.divisors_subset_of_dvd hn (hdiv q hq)))
    _ = S.card * F.natAbs.divisors.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hcard

noncomputable def heegnerDetOneKernel (c b : ℕ) : ℝ :=
  2 * Real.sqrt (c : ℝ) / Real.sqrt ((b : ℝ) ^ 2 + ((c : ℝ) + 1) ^ 2)

private theorem heegner_kernel_le_block {c b : ℕ} (hc : 0 < c) :
    heegnerDetOneKernel c b ≤ 4 / (Real.sqrt (c : ℝ) * ((b / c : ℕ) + 1 : ℝ)) := by
  let D := Real.sqrt ((b : ℝ) ^ 2 + ((c : ℝ) + 1) ^ 2)
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hcs : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2 hcR
  have hDb : (b : ℝ) ≤ D := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((c : ℝ) + 1)])
  have hDc : (c : ℝ) + 1 ≤ D := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b : ℝ)])
  have hDpos : 0 < D := (by positivity : 0 < (c : ℝ) + 1).trans_le hDc
  have hq : (c : ℝ) * (b / c : ℕ) ≤ b := by
    exact_mod_cast (show c * (b / c) ≤ b by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  have hDl : (c : ℝ) * ((b / c : ℕ) + 1 : ℝ) ≤ 2 * D := by
    nlinarith only [hq, hDb, hDc]
  change 2 * Real.sqrt (c : ℝ) / D ≤ _
  apply (div_le_div_iff₀ hDpos (mul_pos hcs (by positivity))).2
  calc
    _ = 2 * ((Real.sqrt (c : ℝ)) ^ 2 * ((b / c : ℕ) + 1 : ℝ)) := by ring
    _ = 2 * ((c : ℝ) * ((b / c : ℕ) + 1 : ℝ)) := by rw [Real.sq_sqrt hcR.le]
    _ ≤ 4 * D := by linarith only [hDl]

private theorem cast_harmonic_le (m : ℕ) :
    (∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)) ≤ 1 + Real.log (m : ℝ) := by
  simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_one, Nat.cast_add, Nat.cast_one, one_div] using harmonic_le_one_add_log m

theorem sum_heegner_kernel_le {c : ℕ} (hc : 0 < c) (m : ℕ) :
    (∑ b ∈ (Finset.range (m + 1)).filter (fun b => c ∣ b ^ 2 + 1), heegnerDetOneKernel c b) ≤
      (4 * (LpfBaselineDensity.rho c : ℝ) / Real.sqrt (c : ℝ)) * (1 + Real.log ((m : ℝ) + 1)) := by
  let S := (Finset.range (m + 1)).filter (fun b => c ∣ b ^ 2 + 1)
  let R := (Finset.range c).filter (fun r => c ∣ r ^ 2 + 1)
  let T := (Finset.range (m / c + 1)) ×ˢ R
  let f (b : ℕ) := (b / c, b % c)
  let w (v : ℕ × ℕ) := 4 / (Real.sqrt (c : ℝ) * ((v.1 : ℝ) + 1))
  have hS : S.image f ⊆ T := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hb₀, hb₁⟩ := Finset.mem_filter.mp hb
    have hb' : b ≤ m := by have := Finset.mem_range.mp hb₀; omega
    have hmod := ((Nat.mod_modEq b c).pow 2).add_right 1
    have hdiv : c ∣ (b % c) ^ 2 + 1 := Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hb₁))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb')),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hc), hdiv⟩⟩
  have hf : Set.InjOn f (↑S : Set ℕ) := by
    intro b _ d _ heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    dsimp only [f] at h₁ h₂
    calc
      b = b % c + c * (b / c) := (Nat.mod_add_div _ _).symm
      _ = d % c + c * (d / c) := by rw [h₁, h₂]
      _ = d := Nat.mod_add_div _ _
  have hsc : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hc)
  have hρ : (R.card : ℝ) = LpfBaselineDensity.rho c := by rw [LpfBaselineDensity.rho_eq_card]
  have hW : (∑ v ∈ T, w v) =
      (4 * (LpfBaselineDensity.rho c : ℝ) / Real.sqrt (c : ℝ)) *
        ∑ j ∈ Finset.range (m / c + 1), 1 / ((j : ℝ) + 1) := by
    simp only [T, Finset.sum_product, w, Finset.sum_const, nsmul_eq_mul, hρ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hsc.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
    <;> ring
  have hlog : (∑ j ∈ Finset.range (m / c + 1), 1 / ((j : ℝ) + 1)) ≤
      1 + Real.log ((m : ℝ) + 1) := by
    apply (cast_harmonic_le _).trans
    push_cast
    have h₁ : (0 : ℝ) < (m / c : ℕ) + 1 := by positivity
    have h₂ : ((m / c : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m c
    have h := Real.log_le_log h₁ (show (↑(m / c) : ℝ) + 1 ≤ (m : ℝ) + 1 by linarith)
    linarith only [h]
  calc
    _ ≤ ∑ b ∈ S, w (f b) := Finset.sum_le_sum (fun _ _ => heegner_kernel_le_block hc)
    _ = ∑ v ∈ S.image f, w v := (Finset.sum_image hf).symm
    _ ≤ ∑ v ∈ T, w v := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun v _ _ => by dsimp only [w]; positivity)
    _ ≤ _ := by
      rw [hW]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)

private theorem one_div_sqrt_nat_le_step (n : ℕ) :
    1 / Real.sqrt ((n : ℝ) + 1) ≤
      2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
  let a := Real.sqrt ((n : ℝ) + 1)
  let b := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb := Real.sqrt_nonneg (n : ℝ)
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha₂ := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
  have hb₂ := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  change a ^ 2 = _ at ha₂
  change b ^ 2 = _ at hb₂
  change 1 / a ≤ 2 * (a - b)
  have hmul := mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hab)
  apply (div_le_iff₀ ha).2
  nlinarith only [hmul, ha₂, hb₂]

private theorem sum_div_sqrt_le (N : ℕ) :
    (∑ c ∈ Finset.Ioc 0 N, 1 / Real.sqrt (c : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have he : Finset.Ioc 0 (N + 1) = insert (N + 1) (Finset.Ioc 0 N) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp)]
    push_cast
    linarith only [one_div_sqrt_nat_le_step N, ih]

theorem heegner_det_one_weighted_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H m : ℕ, 0 < H →
      (∑ c ∈ Finset.Ioc 0 H, ∑ b ∈ (Finset.range (m + 1)).filter (fun b => c ∣ b ^ 2 + 1),
        heegnerDetOneKernel c b) ≤
        C * (H : ℝ) ^ (1 / 2 + ε) * (1 + Real.log ((m : ℝ) + 1)) := by
  obtain ⟨C, hC, hρ⟩ := LpfBaselineDensity.divisor_count_le_rpow hε
  refine ⟨8 * C, by positivity, ?_⟩
  intro H m hH
  have hlog : 0 ≤ 1 + Real.log ((m : ℝ) + 1) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith [show (0 : ℝ) ≤ m by positivity])
    linarith
  calc
    _ ≤ ∑ c ∈ Finset.Ioc 0 H, (4 * (C * (H : ℝ) ^ ε) * (1 + Real.log ((m : ℝ) + 1))) *
        (1 / Real.sqrt (c : ℝ)) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨hc₀, hc₁⟩ := Finset.mem_Ioc.mp hc
      have hρ' : (LpfBaselineDensity.rho c : ℝ) ≤ C * (H : ℝ) ^ ε := by
        calc
          _ ≤ (c.divisors.card : ℝ) := by exact_mod_cast LpfBaselineDensity.rho_le_divisor_count c
          _ ≤ C * (c : ℝ) ^ ε := hρ c hc₀
          _ ≤ _ := by gcongr
      refine (sum_heegner_kernel_le hc₀ m).trans ?_
      have hsc : 0 ≤ Real.sqrt (c : ℝ) := Real.sqrt_nonneg _
      calc
        _ ≤ (4 * (C * (H : ℝ) ^ ε) / Real.sqrt (c : ℝ)) * (1 + Real.log ((m : ℝ) + 1)) := by gcongr
        _ = _ := by ring
    _ ≤ (4 * (C * (H : ℝ) ^ ε) * (1 + Real.log ((m : ℝ) + 1))) *
        (2 * Real.sqrt (H : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_div_sqrt_le H) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add (by exact_mod_cast hH)]
      ring

theorem sl2_real_mobius_gram_coordinates (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (g • UpperHalfPlane.I).re = (g 0 0 * g 1 0 + g 0 1 * g 1 1) / (g 1 0 ^ 2 + g 1 1 ^ 2) ∧
    (g • UpperHalfPlane.I).im = 1 / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have h := UpperHalfPlane.coe_specialLinearGroup_apply g UpperHalfPlane.I
  constructor
  · change (↑(g • UpperHalfPlane.I) : ℂ).re = _
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_re,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero,
      zero_add, add_zero, Complex.normSq_apply, pow_two]
    congr 1 <;> ring
  · change (↑(g • UpperHalfPlane.I) : ℂ).im = _
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero,
      zero_add, add_zero, Complex.normSq_apply, pow_two]
    calc
      _ = (g 0 0 * g 1 1 - g 0 1 * g 1 0) / (g 1 0 ^ 2 + g 1 1 ^ 2) := by ring
      _ = _ := by rw [hdet]; ring

theorem sl2_card_fixed_diagonal_le (F : Finset SL2Z) {a d : ℤ} (had : a * d ≠ 1)
    (hF : ∀ g ∈ F, g 0 0 = a ∧ g 1 1 = d) :
    F.card ≤ 2 * (a * d - 1).natAbs.divisors.card := by
  let S := (a * d - 1).natAbs.divisors ×ˢ (Finset.univ : Finset Bool)
  let φ (g : SL2Z) := ((g 0 1).natAbs, decide (g 0 1 < 0))
  have hmul (g : SL2Z) (hg : g ∈ F) : g 0 1 * g 1 0 = a * d - 1 := by
    have h := sl2_det_coordinates g
    rw [(hF g hg).1, (hF g hg).2] at h
    linarith only [h]
  have hbnon (g : SL2Z) (hg : g ∈ F) : g 0 1 ≠ 0 := by
    intro h
    have h' := hmul g hg
    rw [h, zero_mul] at h'
    exact had (by linarith only [h'])
  have hmap : (F : Set SL2Z).MapsTo φ S := by
    intro g hg
    have he : (a * d - 1 : ℤ) ≠ 0 := sub_ne_zero.mpr had
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr he⟩, Finset.mem_univ _⟩
    exact Int.natAbs_dvd_natAbs.mpr ⟨g 1 0, (hmul g hg).symm⟩
  have hinj : (F : Set SL2Z).InjOn φ := by
    intro g hg h hh he
    have ha : (g 0 1).natAbs = (h 0 1).natAbs := congrArg (fun u : ℕ × Bool => u.1) he
    have hs : decide (g 0 1 < 0) = decide (h 0 1 < 0) := congrArg (fun u : ℕ × Bool => u.2) he
    have hs' : g 0 1 < 0 ↔ h 0 1 < 0 := by
      constructor
      · intro hg'
        exact of_decide_eq_true (hs ▸ decide_eq_true hg')
      · intro hh'
        exact of_decide_eq_true (hs.symm ▸ decide_eq_true hh')
    have hb : g 0 1 = h 0 1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp ha with heq | heq
      · exact heq
      · have hg₀ := hbnon g hg
        omega
    have hc : g 1 0 = h 1 0 := by
      apply mul_left_cancel₀ (hbnon g hg)
      rw [hmul g hg, hb, hmul h hh]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact (hF g hg).1.trans (hF h hh).1.symm
    · exact hb
    · exact hc
    · exact (hF g hg).2.trans (hF h hh).2.symm
  calc
    _ ≤ S.card := Finset.card_le_card_of_injOn φ hmap hinj
    _ = _ := by simp [S, Finset.card_product, mul_comm]

private noncomputable def detOneHeegnerDistance (c b : ℕ) : ℝ :=
  ((b : ℝ) ^ 2 + ((c : ℝ) - 1) ^ 2) / (4 * (c : ℝ))

private def detOneHeegnerObstruction (c b : ℕ) : ℤ :=
  heegnerQuartic 1 0 1 (((b ^ 2 + 1) / c : ℕ) : ℤ) (b : ℤ) (c : ℤ)

private theorem det_one_heegner_geometry {c b : ℕ} (hc : 0 < c)
    (hdiv : c ∣ b ^ 2 + 1) {Z : ℝ} (hZ : 1 ≤ Z) (hU : detOneHeegnerDistance c b ≤ Z)
    (hne : (c, b) ≠ (1, 0)) :
    (c : ℝ) ≤ 6 * Z ∧ (b : ℝ) ≤ 5 * Z ∧
      0 < detOneHeegnerObstruction c b ∧
      ((detOneHeegnerObstruction c b).natAbs : ℝ) ≤ (6 * Z) ^ 2 := by
  let a : ℕ := (b ^ 2 + 1) / c
  have hc₀ : (0 : ℝ) < c := by exact_mod_cast hc
  have hmul : c * a = b ^ 2 + 1 := Nat.mul_div_cancel' hdiv
  have ha : 0 < a := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    simp only [he, mul_zero] at hmul
    omega
  have hdetI : (a : ℤ) * (c : ℤ) - (b : ℤ) ^ 2 = 1 := by
    have h : (c : ℤ) * (a : ℤ) = (b : ℤ) ^ 2 + 1 := by exact_mod_cast hmul
    linarith only [h, mul_comm (a : ℤ) (c : ℤ)]
  have hdet : (c : ℝ) * (a : ℝ) = (b : ℝ) ^ 2 + 1 := by exact_mod_cast hmul
  have hangle : (a : ℝ) + (c : ℝ) - 2 = 4 * detOneHeegnerDistance c b := by
    unfold detOneHeegnerDistance
    field_simp [hc₀.ne'] <;> nlinarith only [hdet]
  have hsum : (a : ℝ) + (c : ℝ) ≤ 6 * Z := by linarith only [hangle, hU, hZ]
  have hcZ : (c : ℝ) ≤ 6 * Z := by linarith only [hsum, Nat.cast_nonneg (α := ℝ) a]
  have hb2 : (b : ℝ) ^ 2 ≤ 4 * (c : ℝ) * Z := by
    have h := (div_le_iff₀ (mul_pos (by norm_num) hc₀)).mp hU
    linarith only [h, sq_nonneg ((c : ℝ) - 1)]
  have hbZ : (b : ℝ) ≤ 5 * Z := by
    have hmult := mul_le_mul_of_nonneg_right hcZ (show 0 ≤ Z by linarith only [hZ])
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by nlinarith only [hb2, hmult, sq_nonneg Z])
  have hquadNe : ((1, 0, 1) : ℤ × ℤ × ℤ) ≠ ((a : ℤ), (b : ℤ), (c : ℤ)) := by
    intro h
    apply hne
    have hc' := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) h
    have hb' := congrArg (fun x : ℤ × ℤ × ℤ => x.2.1) h
    change (1 : ℤ) = (c : ℤ) at hc'
    change (0 : ℤ) = (b : ℤ) at hb'
    exact Prod.ext (by change c = 1; exact_mod_cast hc'.symm) (by change b = 0; exact_mod_cast hb'.symm)
  have hF : 0 < detOneHeegnerObstruction c b := by
    apply heegnerQuartic_pos (h := 1) (by norm_num) (by norm_num) (by exact_mod_cast ha)
      (by norm_num) hdetI hquadNe
  have hEq : detOneHeegnerObstruction c b = ((a : ℤ) + (c : ℤ)) ^ 2 - 4 := by
    change heegnerQuartic (1 : ℤ) 0 1 (a : ℤ) (b : ℤ) (c : ℤ) = _
    unfold heegnerQuartic
    nlinarith only [hdetI]
  refine ⟨hcZ, hbZ, hF, ?_⟩
  rw [show ((detOneHeegnerObstruction c b).natAbs : ℝ) = (detOneHeegnerObstruction c b : ℝ) by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hF.le], hEq]
  push_cast
  have hS := pow_le_pow_left₀ (by positivity : 0 ≤ (a : ℝ) + (c : ℝ)) hsum 2
  linarith only [hS]

private noncomputable def detOneHeegnerNumerators (Z c : ℕ) : Finset ℕ :=
  (Finset.range (5 * Z + 1)).filter (fun b =>
    c ∣ b ^ 2 + 1 ∧ detOneHeegnerDistance c b ≤ (Z : ℝ) ∧ (c, b) ≠ (1, 0))

theorem det_one_heegner_level_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ℕ) (levels : Finset ℕ), 0 < Z →
      (∑ c ∈ Finset.Ioc 0 (6 * Z), ∑ b ∈ detOneHeegnerNumerators Z c,
        heegnerDetOneKernel c b * (∑ q ∈ levels.filter
          (fun q : ℕ => (q : ℤ) ∣ detOneHeegnerObstruction c b), (LpfBaselineDensity.rho q : ℝ))) ≤
      C * (Z : ℝ) ^ (1 / 2 + ε) * (1 + Real.log ((5 * Z + 1 : ℕ) : ℝ)) := by
  obtain ⟨A, hA, hA'⟩ := LpfBaselineDensity.divisor_count_le_rpow (show 0 < ε / 8 by positivity)
  obtain ⟨B, hB, hB'⟩ := heegner_det_one_weighted_bound (show 0 < ε / 2 by positivity)
  refine ⟨A ^ 2 * B * (6 : ℝ) ^ (1 / 2 + ε), by positivity, ?_⟩
  intro Z levels hZ
  have hZ' : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZ₆ : 0 < 6 * (Z : ℝ) := by linarith only [hZ']
  let target := A ^ 2 * (6 * (Z : ℝ)) ^ (ε / 2)
  have htarget : 0 ≤ target := by dsimp only [target]; positivity
  have hsum (c : ℕ) (hc : 0 < c) (b : ℕ) (hb : b ∈ detOneHeegnerNumerators Z c) :
      (∑ q ∈ levels.filter (fun q : ℕ => (q : ℤ) ∣ detOneHeegnerObstruction c b),
        (LpfBaselineDensity.rho q : ℝ)) ≤ target := by
    have hm := (Finset.mem_filter.mp hb).2
    let F := detOneHeegnerObstruction c b
    have ⟨_, _, hFp, hFZ⟩ := det_one_heegner_geometry hc hm.1 hZ' hm.2.1 hm.2.2
    have hF : 0 < F.natAbs := Int.natAbs_pos.mpr hFp.ne'
    have h := sum_root_levels_dvd_le hFp.ne' levels
    have hcast :
        (∑ q ∈ levels.filter (fun q : ℕ => (q : ℤ) ∣ F), (LpfBaselineDensity.rho q : ℝ)) ≤
          (F.natAbs.divisors.card : ℝ) ^ 2 := by exact_mod_cast h
    have hmax : (6 * (Z : ℝ)) ^ (ε / 4) = ((6 * (Z : ℝ)) ^ (2 : ℕ)) ^ (ε / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hZ₆.le]
      congr 1
      push_cast
      ring
    have hAZ : (F.natAbs.divisors.card : ℝ) ≤ A * (6 * (Z : ℝ)) ^ (ε / 4) := by
      refine (hA' _ hF).trans ?_
      rw [hmax]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hFZ (by positivity)) hA.le
    refine hcast.trans ((pow_le_pow_left₀ (by positivity) hAZ 2).trans_eq ?_)
    dsimp only [target]
    rw [mul_pow, ← Real.rpow_natCast ((6 * (Z : ℝ)) ^ (ε / 4)) 2, ← Real.rpow_mul hZ₆.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ ∑ c ∈ Finset.Ioc 0 (6 * Z),
        ∑ b ∈ (Finset.range (5 * Z + 1)).filter (fun b => c ∣ b ^ 2 + 1),
          heegnerDetOneKernel c b * target := by
      apply Finset.sum_le_sum
      intro c hc
      refine (Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left
        (hsum c (Finset.mem_Ioc.mp hc).1 b hb) (by unfold heegnerDetOneKernel; positivity))).trans ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        obtain ⟨hb₀, hb₁, _, _⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hb₀, hb₁⟩
      · intro b _ _
        exact mul_nonneg (by unfold heegnerDetOneKernel; positivity) htarget
    _ ≤ (B * (((6 * Z : ℕ) : ℝ)) ^ (1 / 2 + ε / 2) * (1 + Real.log ((5 * Z : ℕ) + 1))) * target := by
      simp only [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB' (6 * Z) (5 * Z) (by positivity)) htarget
    _ = _ := by
      dsimp only [target]
      push_cast
      calc
        _ = A ^ 2 * B * ((6 * (Z : ℝ)) ^ (1 / 2 + ε / 2) * (6 * (Z : ℝ)) ^ (ε / 2)) *
              (1 + Real.log (5 * (Z : ℝ) + 1)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hZ₆, show (1 / 2 + ε / 2 + ε / 2 : ℝ) = 1 / 2 + ε by ring,
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (Nat.cast_nonneg Z)]
          ring

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

private def gramCongruenceCoordinates (g : SL2Z) : ℤ × ℤ :=
  (gramMatrix g 1 1, gramMatrix g 0 1)

private def castCongruenceCoordinates (p : ℕ × ℤ) : ℤ × ℤ := ((p.1 : ℤ), p.2)

private theorem cast_congruence_coordinates_injective : Function.Injective castCongruenceCoordinates := by
  intro p q h
  exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst h)) (congrArg (fun w : ℤ × ℤ => w.2) h)

theorem weighted_quadratic_congruence_gram_sum (T : Finset (ℕ × ℤ))
    (hT : ∀ p ∈ T, 0 < p.1 ∧ (p.1 : ℤ) ∣ p.2 ^ 2 + 1) :
    ∃ L : Finset SL2Z,
      (∀ g, g ∈ L ↔ gramCongruenceCoordinates g ∈ castCongruenceCoordinates '' (T : Set (ℕ × ℤ))) ∧
      ∀ W : ℤ × ℤ → ℂ, (∑ g ∈ L, W (gramCongruenceCoordinates g)) =
        4 * ∑ p ∈ T, W (castCongruenceCoordinates p) := by
  classical
  have hL (p : ℕ × ℤ) : ∃ Lp : Finset SL2Z,
      (∀ g, g ∈ Lp ↔ p ∈ T ∧ gramCongruenceCoordinates g = castCongruenceCoordinates p) ∧
      (p ∈ T → Lp.card = 4) := by
    by_cases hp : p ∈ T
    · obtain ⟨e⟩ := quadratic_congruence_four_lifts_bottom (hT p hp).1 (hT p hp).2
      let g : Fin 4 ↪ SL2Z := ⟨fun i => (e i).1,
        fun _ _ h => e.injective (Subtype.ext h)⟩
      refine ⟨Finset.univ.map g, fun M => ?_, fun _ => by simp⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, hp]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        exact Prod.ext (e i).2.1 (e i).2.2
      · intro h
        let m : {g : SL2Z // gramMatrix g 1 1 = p.1 ∧ gramMatrix g 0 1 = p.2} :=
          ⟨M, congrArg Prod.fst h, congrArg Prod.snd h⟩
        exact ⟨e.symm m, congrArg Subtype.val (e.apply_symm_apply m)⟩
    · exact ⟨∅, fun M => by simp [hp], fun h => False.elim (hp h)⟩
  choose L h using hL
  refine ⟨T.biUnion L, fun g => ?_, fun W => ?_⟩
  · simp only [Finset.mem_biUnion, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨p, hp, hg⟩ => ⟨p, hp, ((h p).1 _ |>.mp hg).2.symm⟩,
      fun ⟨p, hp, he⟩ => ⟨p, hp, ((h p).1 _ |>.mpr ⟨hp, he.symm⟩)⟩⟩
  · have hDisjoint : (T : Set (ℕ × ℤ)).PairwiseDisjoint L := by
      intro p hp q hq hpq
      apply Finset.disjoint_left.mpr
      intro g hg hg'
      apply hpq
      exact cast_congruence_coordinates_injective
        (((h p).1 _ |>.mp hg).2.symm.trans ((h q).1 _ |>.mp hg').2)
    rw [Finset.sum_biUnion hDisjoint, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    calc
      _ = ∑ _g ∈ L p, W (castCongruenceCoordinates p) := by
        apply Finset.sum_congr rfl
        intro g hg
        exact congrArg W (((h p).1 _).mp hg).2
      _ = _ := by rw [Finset.sum_const, (h p).2 hp, nsmul_eq_mul]; norm_num

private noncomputable def gramRootCosetMatrices {N : ℕ} (r : Fin N) (L : Finset SL2Z) : Finset SL2Z := by
  classical
  let R := lowerTranslation (-((r.val : ℕ) : ℤ))
  exact (L.filter fun g => g * R ∈ CongruenceSubgroup.Gamma0 N).map (Equiv.mulRight R).toEmbedding

private theorem gram_root_coset_matrices_mem {N : ℕ} (r : Fin N) (L : Finset SL2Z)
    {g : SL2Z} (hg : g ∈ gramRootCosetMatrices r L) : g ∈ CongruenceSubgroup.Gamma0 N := by
  classical
  unfold gramRootCosetMatrices at hg
  obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hg
  exact (Finset.mem_filter.mp hh).2

theorem gram_quadratic_root_coset_sum {N : ℕ} (hN : 0 < N) (L : Finset SL2Z)
    (hL : ∀ g ∈ L, (N : ℤ) ∣ gramMatrix g 1 1) (W : SL2Z → ℂ) :
    (∑ g ∈ L, W g) = ∑ r ∈ LpfBaselineRootPhases.quadraticRoots N,
      ∑ g ∈ gramRootCosetMatrices r L, W (g * (lowerTranslation (-((r.val : ℕ) : ℤ)))⁻¹) := by
  classical
  let T := LpfBaselineRootPhases.quadraticRoots N
  let R (r : Fin N) := lowerTranslation (-((r.val : ℕ) : ℤ))
  have hmap (r : Fin N) : (∑ g ∈ gramRootCosetMatrices r L, W (g * (R r)⁻¹)) =
      ∑ g ∈ L, if g * R r ∈ CongruenceSubgroup.Gamma0 N then W g else 0 := by
    unfold gramRootCosetMatrices
    rw [Finset.sum_map, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g hg
    simp [R]
  change _ = ∑ r ∈ T, ∑ g ∈ gramRootCosetMatrices r L, W (g * (R r)⁻¹)
  simp_rw [hmap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  obtain ⟨r, hr, hu⟩ := (gram_bottom_dvd_iff_unique_root_coset hN g).mp (hL g hg)
  rw [Finset.sum_eq_single_of_mem r hr.1]
  · exact (if_pos hr.2).symm
  · intro s hs hsr
    apply if_neg
    intro h
    exact hsr (hu s ⟨hs, h⟩)

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

private theorem smoothed_count_eq_int_support (w : 𝓢(ℝ, ℂ)) (X : ℝ) (q : ℕ) (S : Finset ℤ)
    (hS : ∀ n ∉ S, w ((n : ℝ) / X) = 0) :
    LpfBaselineRootPhases.smoothedCount w X q =
      ∑ n ∈ S, if (q : ℤ) ∣ n ^ 2 + 1 then w ((n : ℝ) / X) else 0 := by
  classical
  unfold LpfBaselineRootPhases.smoothedCount
  apply tsum_eq_sum
  intro n hn
  simp [hS n hn]

theorem typeI_weighted_reference_gram_sum {d : ℕ} (hd : 0 < d)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ d ∣ q) (S : Finset ℤ)
    (X Y P : ℝ) (w : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ)
    (hS : ∀ n ∉ S, w ((n : ℝ) / X) = 0 ∧ w ((n : ℝ) / Y) = 0) :
    let B := (T ×ˢ S).filter (fun p : ℕ × ℤ => (p.1 : ℤ) ∣ p.2 ^ 2 + 1)
    let W (p : ℤ × ℤ) := ψ ((p.1 : ℝ) / P) * (w ((p.2 : ℝ) / X) - ((X / Y : ℝ) : ℂ) *
      w ((p.2 : ℝ) / Y))
    ∃ L : Finset SL2Z,
      (∀ g, g ∈ L ↔ gramCongruenceCoordinates g ∈ castCongruenceCoordinates '' (B : Set (ℕ × ℤ))) ∧
      4 * (∑ q ∈ T, ψ ((q : ℝ) / P) *
        (LpfBaselineRootPhases.smoothedCount w X q - ((X / Y : ℝ) : ℂ) *
          LpfBaselineRootPhases.smoothedCount w Y q)) =
      ∑ r ∈ LpfBaselineRootPhases.quadraticRoots d, ∑ g ∈ gramRootCosetMatrices r L,
        W (gramCongruenceCoordinates (g * (lowerTranslation (-((r.val : ℕ) : ℤ)))⁻¹)) := by
  classical
  let B := (T ×ˢ S).filter (fun p : ℕ × ℤ => (p.1 : ℤ) ∣ p.2 ^ 2 + 1)
  let W (p : ℤ × ℤ) := ψ ((p.1 : ℝ) / P) * (w ((p.2 : ℝ) / X) - ((X / Y : ℝ) : ℂ) *
    w ((p.2 : ℝ) / Y))
  have hB (p : ℕ × ℤ) (hp : p ∈ B) : 0 < p.1 ∧ (p.1 : ℤ) ∣ p.2 ^ 2 + 1 :=
    ⟨(hT _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1, (Finset.mem_filter.mp hp).2⟩
  obtain ⟨L, hL, hW⟩ := weighted_quadratic_congruence_gram_sum B hB
  have hLevel (g : SL2Z) (hg : g ∈ L) : (d : ℤ) ∣ gramMatrix g 1 1 := by
    obtain ⟨p, hp, he⟩ := (hL g).mp hg
    have ht := (hT _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1).2
    have hw : (p.1 : ℤ) = gramMatrix g 1 1 := congrArg Prod.fst he
    rw [← hw]
    exact_mod_cast ht
  have hPairs : (∑ p ∈ B, W (castCongruenceCoordinates p)) =
      ∑ q ∈ T, ψ ((q : ℝ) / P) *
        (LpfBaselineRootPhases.smoothedCount w X q - ((X / Y : ℝ) : ℂ) *
          LpfBaselineRootPhases.smoothedCount w Y q) := by
    unfold B
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q hq
    rw [smoothed_count_eq_int_support w X q S (fun n hn => (hS n hn).1),
        smoothed_count_eq_int_support w Y q S (fun n hn => (hS n hn).2)]
    simp only [W, castCongruenceCoordinates, Int.cast_natCast, Finset.mul_sum, mul_sub,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : (q : ℤ) ∣ n ^ 2 + 1
    · simp only [if_pos h]
    · simp only [if_neg h, mul_zero, sub_zero]
  refine ⟨L, hL, ?_⟩
  rw [← hPairs, ← hW W]
  exact gram_quadratic_root_coset_sum hd L hLevel (W ∘ gramCongruenceCoordinates)

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

noncomputable section
open Set
open scoped Classical

private def rootLowerTranslation {q : ℕ} (r : Fin q) : SL2Z := lowerTranslation (r.val : ℤ)

private theorem root_lower_translation_inv {q : ℕ} (r : Fin q) :
    (rootLowerTranslation r)⁻¹ = lowerTranslation (-(r.val : ℤ)) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rootLowerTranslation, lowerTranslation, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def levelRootKernelMultiplicity (q : ℕ) (g : SL2Z) : ℕ :=
  ((LpfBaselineRootPhases.quadraticRoots q).filter fun r =>
    (q : ℤ) ∣ gramMatrix (rootLowerTranslation r * g) 1 1).card

private theorem translated_level_tsum_eq_finset {q : ℕ} (r s : Fin q) (F : SL2Z → ℝ)
    (A : Finset SL2Z) (hA : ∀ g ∉ A, F g = 0) :
    (∑' γ : CongruenceSubgroup.Gamma0 q, F ((rootLowerTranslation r)⁻¹ * γ.val * rootLowerTranslation s)) =
      ∑ g ∈ A, if rootLowerTranslation r * g * (rootLowerTranslation s)⁻¹ ∈ CongruenceSubgroup.Gamma0 q
        then F g else 0 := by
  classical
  let f (γ : CongruenceSubgroup.Gamma0 q) := (rootLowerTranslation r)⁻¹ * γ.val * rootLowerTranslation s
  let g (t : SL2Z) := rootLowerTranslation r * t * (rootLowerTranslation s)⁻¹
  have hfg (γ : CongruenceSubgroup.Gamma0 q) : g (f γ) = γ.val := by
    dsimp only [g, f]
    group
  have hgf (t : SL2Z) (ht : g t ∈ CongruenceSubgroup.Gamma0 q) : f ⟨g t, ht⟩ = t := by
    dsimp only [g, f]
    group
  have hf : Function.Injective f := by
    intro γ γ' h
    apply Subtype.ext
    rw [← hfg γ, ← hfg γ', h]
  let B := A.preimage f hf.injOn
  have hB (γ : CongruenceSubgroup.Gamma0 q) : γ ∈ B ↔ f γ ∈ A := Finset.mem_preimage
  change (∑' γ, F (f γ)) = ∑ t ∈ A, if g t ∈ CongruenceSubgroup.Gamma0 q then F t else 0
  rw [tsum_eq_sum (s := B) (fun γ hγ => hA _ (fun h => hγ ((hB γ).mpr h))), ← Finset.sum_filter]
  refine Finset.sum_bij (fun γ _ => f γ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro γ hγ
    refine Finset.mem_filter.mpr ⟨(hB γ).mp hγ, ?_⟩
    rw [hfg]
    exact γ.property
  · intro _ _ _ _ hh
    exact hf hh
  · intro t ht
    obtain ⟨htA, htg⟩ := Finset.mem_filter.mp ht
    refine ⟨⟨g t, htg⟩, (hB _).mpr ?_, hgf t htg⟩
    rwa [hgf]

theorem gamma0_root_kernel_unfold {q : ℕ} (hq : 0 < q) (F : SL2Z → ℝ)
    (A : Finset SL2Z) (hA : ∀ g ∉ A, F g = 0) :
    (∑ r ∈ LpfBaselineRootPhases.quadraticRoots q, ∑ s ∈ LpfBaselineRootPhases.quadraticRoots q,
      ∑' γ : CongruenceSubgroup.Gamma0 q, F ((rootLowerTranslation r)⁻¹ * γ.val * rootLowerTranslation s)) =
      ∑ g ∈ A, (levelRootKernelMultiplicity q g : ℝ) * F g := by
  classical
  let R := LpfBaselineRootPhases.quadraticRoots q
  have hsum (r : Fin q) (g : SL2Z) :
      (∑ s ∈ R, if rootLowerTranslation r * g * (rootLowerTranslation s)⁻¹ ∈ CongruenceSubgroup.Gamma0 q
        then F g else 0) =
      if (q : ℤ) ∣ gramMatrix (rootLowerTranslation r * g) 1 1 then F g else 0 := by
    simp_rw [root_lower_translation_inv]
    by_cases h : (q : ℤ) ∣ gramMatrix (rootLowerTranslation r * g) 1 1
    · obtain ⟨s, hs, hu⟩ := (gram_bottom_dvd_iff_unique_root_coset hq (rootLowerTranslation r * g)).mp h
      rw [if_pos h, Finset.sum_eq_single_of_mem s hs.1]
      · exact if_pos hs.2
      · intro t ht hts
        exact if_neg fun h' => hts (hu t ⟨ht, h'⟩)
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro s hs
      apply if_neg
      intro ht
      rw [gram_bottom_dvd_as_modular_norm] at h
      have hs' := (root_iff_modular_norm q s).mp hs
      have hcos := (lower_translation_gamma0_iff q (rootLowerTranslation r * g) (s.val : ℤ)).mp ht
      rw [Int.cast_natCast] at hcos
      apply h
      rw [hcos]
      linear_combination (((rootLowerTranslation r * g) 1 1 : ℤ) : ZMod q) ^ 2 * hs'
  simp_rw [translated_level_tsum_eq_finset _ _ F A hA]
  change (∑ r ∈ R, ∑ s ∈ R, ∑ g ∈ A,
    if rootLowerTranslation r * g * (rootLowerTranslation s)⁻¹ ∈ CongruenceSubgroup.Gamma0 q
      then F g else 0) = _
  calc
    _ = ∑ r ∈ R, ∑ g ∈ A, if (q : ℤ) ∣ gramMatrix (rootLowerTranslation r * g) 1 1 then F g else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => hsum r g
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl

private theorem gram_lower_translation_bottom (r : ℤ) (g : SL2Z) :
    gramMatrix (lowerTranslation r * g) 1 1 =
      gramMatrix g 0 0 * r ^ 2 + 2 * gramMatrix g 0 1 * r + gramMatrix g 1 1 := by
  rw [gram_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  simp [lowerTranslation, gram_symmetric_entry] <;> ring

private def gramHeegnerObstruction (g : SL2Z) : ℤ :=
  heegnerQuartic 1 0 1 (gramMatrix g 0 0) (gramMatrix g 0 1) (gramMatrix g 1 1)

theorem gamma0_root_kernel_multiplicity_le {q : ℕ} (g : SL2Z) :
    levelRootKernelMultiplicity q g ≤ if (q : ℤ) ∣ gramHeegnerObstruction g then
      (LpfBaselineRootPhases.quadraticRoots q).card else 0 := by
  classical
  by_cases h : (q : ℤ) ∣ gramHeegnerObstruction g
  · rw [if_pos h]
    exact Finset.card_filter_le _ _
  · rw [if_neg h]
    unfold levelRootKernelMultiplicity
    apply Nat.le_of_eq
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_filter.mp hr
    have ha : (q : ℤ) ∣ (r.val : ℤ) ^ 2 + 1 := (Finset.mem_filter.mp hr₁).2
    have hb := hr₂
    rw [rootLowerTranslation, gram_lower_translation_bottom] at hb
    apply h
    unfold gramHeegnerObstruction
    exact dvd_heegnerQuartic_of_common_root (x := (r.val : ℤ)) (y := 1) isCoprime_one_right
      (by simpa using ha) (by simpa using hb)

end

noncomputable section
open Set
open scoped Topology MatrixGroups

private def heegnerGramParameters (g : SL2Z) : ℕ × ℕ :=
  ((gramMatrix g 1 1).toNat, (gramMatrix g 0 1).natAbs)

private theorem gram_bottom_pos (g : SL2Z) : 0 < gramMatrix g 1 1 := by
  have he : gramMatrix g 1 1 = g 1 0 ^ 2 + g 1 1 ^ 2 := by
    simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simp [hc, hd] at hdet
    rw [he]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)
  · rw [he]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)

private theorem gram_parameters_of_sl2 (g : SL2Z) :
    let c := (heegnerGramParameters g).1
    let b := (heegnerGramParameters g).2
    0 < c ∧ c ∣ b ^ 2 + 1 ∧ gramMatrix g 1 1 = c ∧
      gramMatrix g 0 0 = (((b ^ 2 + 1) / c : ℕ) : ℤ) := by
  dsimp only [heegnerGramParameters]
  let a := gramMatrix g 0 0
  let c₀ := gramMatrix g 1 1
  let b₀ := gramMatrix g 0 1
  let c := c₀.toNat
  let b := b₀.natAbs
  have hc₀ : 0 < c₀ := gram_bottom_pos g
  have hcz : (c : ℤ) = c₀ := Int.toNat_of_nonneg hc₀.le
  have hcp : 0 < c := by
    have h : (0 : ℤ) < (c : ℤ) := hcz.symm ▸ hc₀
    exact_mod_cast h
  have hb : (b : ℤ) ^ 2 = b₀ ^ 2 := by
    rw [pow_two, pow_two, ← Int.natCast_mul]
    exact Int.natAbs_mul_self
  have hd : a * c₀ - b₀ ^ 2 = 1 := by
    have h := gram_det_one g
    simpa only [Matrix.det_fin_two, gram_symmetric_entry, ← pow_two] using h
  have hProd : a * (c : ℤ) = (b : ℤ) ^ 2 + 1 := by
    rw [hcz, hb]
    linarith only [hd]
  have hDiv : c ∣ b ^ 2 + 1 := by
    have h : (c : ℤ) ∣ ((b : ℤ) ^ 2 + 1) := ⟨a, by rw [← hProd, mul_comm]⟩
    exact_mod_cast h
  have ha : ((((b ^ 2 + 1) / c : ℕ) : ℤ) * (c : ℤ)) = (b : ℤ) ^ 2 + 1 := by
    exact_mod_cast Nat.div_mul_cancel hDiv
  refine ⟨hcp, hDiv, hcz.symm, ?_⟩
  exact mul_right_cancel₀ (show (c : ℤ) ≠ 0 by exact_mod_cast hcp.ne') (hProd.trans ha.symm)

private theorem gram_heegner_obstruction_eq (g : SL2Z) :
    gramHeegnerObstruction g = detOneHeegnerObstruction (heegnerGramParameters g).1 (heegnerGramParameters g).2 := by
  obtain ⟨_, _, hc, ha⟩ := gram_parameters_of_sl2 g
  unfold gramHeegnerObstruction detOneHeegnerObstruction heegnerQuartic
  rw [hc, ha]
  have hbSq : (((heegnerGramParameters g).2 : ℕ) : ℤ) ^ 2 = gramMatrix g 0 1 ^ 2 := by
    unfold heegnerGramParameters
    rw [pow_two, pow_two, ← Int.natCast_mul]
    exact Int.natAbs_mul_self
  calc
    _ = (((((heegnerGramParameters g).2 ^ 2 + 1) / (heegnerGramParameters g).1 : ℕ) : ℤ) -
        ((heegnerGramParameters g).1 : ℤ)) ^ 2 + 4 * (gramMatrix g 0 1) ^ 2 := by ring
    _ = _ := by rw [← hbSq]; ring

theorem card_heegner_gram_parameter_fiber_le (A : Finset SL2Z) {c b : ℕ}
    (hc : 0 < c) (hb : c ∣ b ^ 2 + 1) :
    (A.filter (fun g => heegnerGramParameters g = (c, b))).card ≤ 8 := by
  classical
  let X (n : ℤ) := A.filter fun g => gramMatrix g 1 1 = (c : ℤ) ∧ gramMatrix g 0 1 = n
  have hCard (n : ℤ) (hn : (c : ℤ) ∣ n ^ 2 + 1) : (X n).card ≤ 4 := by
    obtain ⟨e⟩ := quadratic_congruence_four_lifts_bottom hc hn
    let f : {g // g ∈ X n} → {g : SL2Z // gramMatrix g 1 1 = c ∧ gramMatrix g 0 1 = n} :=
      fun g => ⟨g.1, (Finset.mem_filter.mp g.2).2⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun p : {g : SL2Z // gramMatrix g 1 1 = c ∧ gramMatrix g 0 1 = n} => p.val) h)
    have h := Fintype.card_le_of_injective (e.symm ∘ f) (e.symm.injective.comp hf)
    simpa only [Fintype.card_coe, Fintype.card_fin] using h
  have hpos : (c : ℤ) ∣ (b : ℤ) ^ 2 + 1 := by exact_mod_cast hb
  have hneg : (c : ℤ) ∣ (-(b : ℤ)) ^ 2 + 1 := by simpa only [neg_sq] using hpos
  have hSub : (A.filter fun g => heegnerGramParameters g = (c, b)) ⊆ X (b : ℤ) ∪ X (-(b : ℤ)) := by
    intro g hg
    obtain ⟨hgA, hgp⟩ := Finset.mem_filter.mp hg
    obtain ⟨_, _, hgC, _⟩ := gram_parameters_of_sl2 g
    have hC : gramMatrix g 1 1 = c := hgC.trans (congrArg (fun v : ℕ × ℕ => (v.1 : ℤ)) hgp)
    have hAbs : (gramMatrix g 0 1).natAbs = b := congrArg Prod.snd hgp
    rw [Finset.mem_union]
    have hSq : (gramMatrix g 0 1) ^ 2 = (b : ℤ) ^ 2 :=
      Int.natAbs_eq_iff_sq_eq.mp (by simpa using hAbs)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with hB | hB
    · exact Or.inl (Finset.mem_filter.mpr ⟨hgA, hC, hB⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hgA, hC, hB⟩)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add (hCard _ hpos) (hCard _ hneg)).trans_eq (by decide)))

end

noncomputable section
open scoped MatrixGroups Topology

private def realHeegnerMatrix (g : SL2Z) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g

theorem heegner_frame_distance_eq (g : SL2Z) :
    hyperbolicPairInvariant (realHeegnerMatrix g • UpperHalfPlane.I) UpperHalfPlane.I =
      detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 := by
  let c := (heegnerGramParameters g).1
  let b := (heegnerGramParameters g).2
  let z : UpperHalfPlane := realHeegnerMatrix g • UpperHalfPlane.I
  let d := gramMatrix g 0 1
  obtain ⟨hc₀, _, hc, _⟩ := gram_parameters_of_sl2 g
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc₀
  have hd : (d : ℝ) ^ 2 = (b : ℝ) ^ 2 := by
    have h : (b : ℤ) ^ 2 = d ^ 2 := by
      change (↑d.natAbs : ℤ) ^ 2 = d ^ 2
      rw [pow_two, pow_two, ← Int.natCast_mul]
      exact Int.natAbs_mul_self
    exact_mod_cast h.symm
  have hC : (realHeegnerMatrix g) 1 0 ^ 2 + (realHeegnerMatrix g) 1 1 ^ 2 = (c : ℝ) := by
    have h : g 1 0 ^ 2 + g 1 1 ^ 2 = (c : ℤ) := by
      simpa [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two] using hc
    change (g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2 = (c : ℝ)
    exact_mod_cast h
  have hD : (realHeegnerMatrix g) 0 0 * (realHeegnerMatrix g) 1 0 +
      (realHeegnerMatrix g) 0 1 * (realHeegnerMatrix g) 1 1 = (d : ℝ) := by
    change (g 0 0 : ℝ) * (g 1 0 : ℝ) + (g 0 1 : ℝ) * (g 1 1 : ℝ) = (d : ℝ)
    simp [d, gramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hz := sl2_real_mobius_gram_coordinates (realHeegnerMatrix g)
  rw [hC, hD] at hz
  change z.re = (d : ℝ) / (c : ℝ) ∧ z.im = 1 / (c : ℝ) at hz
  change hyperbolicPairInvariant z UpperHalfPlane.I = detOneHeegnerDistance c b
  unfold hyperbolicPairInvariant detOneHeegnerDistance
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    UpperHalfPlane.coe_I, Complex.I_re, Complex.I_im]
  change ((z.re - 0) * (z.re - 0) + (z.im - 1) * (z.im - 1)) / (4 * z.im * 1) = _
  rw [hz.1, hz.2]
  field_simp [hc'.ne'] <;> nlinarith only [hd]

theorem heegner_frame_envelope_eq (g : SL2Z) :
    (Real.sqrt (1 + hyperbolicPairInvariant (realHeegnerMatrix g • UpperHalfPlane.I) UpperHalfPlane.I))⁻¹ =
      heegnerDetOneKernel (heegnerGramParameters g).1 (heegnerGramParameters g).2 := by
  rw [heegner_frame_distance_eq]
  let c := (heegnerGramParameters g).1
  let b := (heegnerGramParameters g).2
  have hc : 0 < (c : ℝ) := by exact_mod_cast (gram_parameters_of_sl2 g).1
  change (Real.sqrt (1 + detOneHeegnerDistance c b))⁻¹ = heegnerDetOneKernel c b
  have h : 1 + detOneHeegnerDistance c b = ((b : ℝ) ^ 2 + ((c : ℝ) + 1) ^ 2) / (4 * (c : ℝ)) := by
    unfold detOneHeegnerDistance
    field_simp [hc.ne'] <;> ring
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), inv_div]
  unfold heegnerDetOneKernel
  rw [show Real.sqrt (4 : ℝ) = 2 by norm_num]

end

noncomputable section
open Set

private def rootLevelKernelEnergy (q : ℕ) (F : SL2Z → ℝ) : ℝ :=
  ∑ r ∈ LpfBaselineRootPhases.quadraticRoots q, ∑ s ∈ LpfBaselineRootPhases.quadraticRoots q,
    ∑' γ : CongruenceSubgroup.Gamma0 q, F ((rootLowerTranslation r)⁻¹ * γ.val * rootLowerTranslation s)

theorem heegner_root_kernel_level_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ℕ) (hZ : 0 < Z) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q)
      (F : SL2Z → ℝ) (A : Finset SL2Z) (hA : ∀ g ∉ A, F g = 0)
      (hF : ∀ g ∈ A, 0 ≤ F g ∧
        F g ≤ heegnerDetOneKernel (heegnerGramParameters g).1 (heegnerGramParameters g).2 ∧
        detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 ≤ (Z : ℝ)),
      (∑ q ∈ Q, rootLevelKernelEnergy q F) ≤ 8 * (∑ q ∈ Q, (LpfBaselineDensity.rho q : ℝ)) +
        C * (Z : ℝ) ^ (1 / 2 + ε) * (1 + Real.log ((5 * Z + 1 : ℕ) : ℝ)) := by
  classical
  obtain ⟨C, hC, hCount⟩ := det_one_heegner_level_average hε
  refine ⟨8 * C, by positivity, fun Z hZ Q hQ F A hA hF => ?_⟩
  have hZR : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  let X := A.filter (fun g => heegnerGramParameters g = (1, 0))
  let Y := A.filter (fun g => heegnerGramParameters g ≠ (1, 0))
  let N (g : SL2Z) : ℝ := ∑ q ∈ Q, (levelRootKernelMultiplicity q g : ℝ)
  let K (c b : ℕ) : ℝ := heegnerDetOneKernel c b *
    ∑ q ∈ Q.filter (fun (q : ℕ) => (q : ℤ) ∣ detOneHeegnerObstruction c b), (LpfBaselineDensity.rho q : ℝ)
  have hN (g : SL2Z) : N g ≤ ∑ q ∈ Q, (LpfBaselineDensity.rho q : ℝ) := by
    apply Finset.sum_le_sum
    intro q _
    have h := gamma0_root_kernel_multiplicity_le (q := q) g
    exact_mod_cast h.trans (by split_ifs <;> simp [LpfBaselineDensity.rho])
  have hN' (g : SL2Z) : N g ≤ ∑ q ∈ Q.filter
      (fun (q : ℕ) => (q : ℤ) ∣ detOneHeegnerObstruction (heegnerGramParameters g).1 (heegnerGramParameters g).2),
      (LpfBaselineDensity.rho q : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q _
    have h := gamma0_root_kernel_multiplicity_le (q := q) g
    rw [gram_heegner_obstruction_eq] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hX : (∑ g ∈ X, N g * F g) ≤ 8 * (∑ q ∈ Q, (LpfBaselineDensity.rho q : ℝ)) := by
    have hBound (g : SL2Z) (hg : g ∈ X) : F g ≤ 1 := by
      obtain ⟨hgA, hgX⟩ := Finset.mem_filter.mp hg
      have h := (hF g hgA).2.1
      rw [hgX] at h
      norm_num [heegnerDetOneKernel, show Real.sqrt (4 : ℝ) = 2 by norm_num] at h ⊢
      exact h
    calc
      _ ≤ ∑ _g ∈ X, ∑ q ∈ Q, (LpfBaselineDensity.rho q : ℝ) := by
        apply Finset.sum_le_sum
        intro g hg
        simpa only [mul_one] using mul_le_mul (hN g) (hBound g hg) (hF g (Finset.mem_filter.mp hg).1).1
          (Finset.sum_nonneg fun q _ => Nat.cast_nonneg _)
      _ = ((X.card : ℝ) * ∑ q ∈ Q, (LpfBaselineDensity.rho q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_heegner_gram_parameter_fiber_le A (c := 1) (b := 0) (by decide) (by decide))
        (Finset.sum_nonneg fun q _ => Nat.cast_nonneg _)
  let T := (Finset.Ioc 0 (6 * Z)).sigma (detOneHeegnerNumerators Z)
  let M (g : SL2Z) : Σ _ : ℕ, ℕ := ⟨(heegnerGramParameters g).1, (heegnerGramParameters g).2⟩
  have hMap : (Y : Set SL2Z).MapsTo M T := by
    intro g hg
    obtain ⟨hgA, hne⟩ := Finset.mem_filter.mp hg
    obtain ⟨hc, hd, _, _⟩ := gram_parameters_of_sl2 g
    have ⟨hcz, hbz, _, _⟩ := det_one_heegner_geometry hc hd hZR (hF g hgA).2.2
      (show ((heegnerGramParameters g).1, (heegnerGramParameters g).2) ≠ (1, 0) from hne)
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_Ioc.mpr ⟨hc, by exact_mod_cast hcz⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hbz)), hd, (hF g hgA).2.2, hne⟩⟩
  have hY : (∑ g ∈ Y, N g * F g) ≤ 8 * C * (Z : ℝ) ^ (1 / 2 + ε) * (1 + Real.log ((5 * Z + 1 : ℕ) : ℝ)) := by
    have hB (g : SL2Z) (hg : g ∈ Y) : N g * F g ≤ K (M g).1 (M g).2 := by
      have hgA := (Finset.mem_filter.mp hg).1
      unfold K M
      rw [mul_comm (heegnerDetOneKernel _ _)]
      exact mul_le_mul (hN' g) (hF g hgA).2.1 (hF g hgA).1 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    calc
      _ ≤ ∑ g ∈ Y, K (M g).1 (M g).2 := Finset.sum_le_sum fun g hg => hB g hg
      _ = ∑ p ∈ T, ∑ g ∈ Y.filter (fun g => M g = p), K (M g).1 (M g).2 :=
        (Finset.sum_fiberwise_of_maps_to hMap _).symm
      _ ≤ ∑ p ∈ T, 8 * K p.1 p.2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp₀ := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hp).1).1
        have hpDiv := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
        have hCard : (Y.filter (fun g => M g = p)).card ≤ 8 := by
          refine (Finset.card_le_card (t := A.filter fun g => heegnerGramParameters g = (p.1, p.2)) ?_).trans
            (card_heegner_gram_parameter_fiber_le A hp₀ hpDiv)
          intro g hg
          obtain ⟨hgY, he⟩ := Finset.mem_filter.mp hg
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgY).1,
            congrArg (Equiv.sigmaEquivProd ℕ ℕ) he⟩
        have hConst (g : SL2Z) (hg : g ∈ Y.filter (fun g => M g = p)) :
            K (M g).1 (M g).2 = K p.1 p.2 := by rw [(Finset.mem_filter.mp hg).2]
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by unfold K heegnerDetOneKernel; positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        unfold T
        rw [Finset.sum_sigma]
        have h := mul_le_mul_of_nonneg_left (hCount Z Q hZ) (by norm_num : (0 : ℝ) ≤ 8)
        unfold K
        exact h.trans_eq (by ring)
  calc
    _ = ∑ q ∈ Q, ∑ g ∈ A, (levelRootKernelMultiplicity q g : ℝ) * F g :=
      Finset.sum_congr rfl fun q hq => gamma0_root_kernel_unfold (hQ q hq) F A hA
    _ = ∑ g ∈ A, N g * F g := by rw [Finset.sum_comm]; simp only [N, Finset.sum_mul]
    _ = (∑ g ∈ X, N g * F g) + ∑ g ∈ Y, N g * F g :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add hX hY

end

open Matrix
open scoped BigOperators NNReal MatrixGroups Classical

noncomputable section
open Matrix
open scoped MatrixGroups

theorem sl2_base_point_frobenius_radius (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    hyperbolicPairInvariant (g • UpperHalfPlane.I) UpperHalfPlane.I =
      (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 - 2) / 4 := by
  let U := g 0 0 ^ 2 + g 0 1 ^ 2
  let V := g 1 0 ^ 2 + g 1 1 ^ 2
  let W := g 0 0 * g 1 0 + g 0 1 * g 1 1
  let z := g • UpperHalfPlane.I
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa only [Matrix.det_fin_two] using g.property
  have hV : 0 < V := by
    by_cases hc : g 1 0 = 0
    · have hd : g 1 1 ≠ 0 := by intro h; simp [hc, h] at hdet
      unfold V
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)
    · unfold V
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)
  have hGram : U * V = W ^ 2 + 1 := by
    calc
      _ = W ^ 2 + (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 := by unfold U V W; ring
      _ = _ := by rw [hdet]; norm_num
  have hZ : z.re = W / V ∧ z.im = 1 / V := sl2_real_mobius_gram_coordinates g
  have he : (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 - 2) / 4 =
      (U + V - 2) / 4 := by unfold U V; ring
  rw [he]
  change hyperbolicPairInvariant z UpperHalfPlane.I = (U + V - 2) / 4
  unfold hyperbolicPairInvariant
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    UpperHalfPlane.coe_I, Complex.I_re, Complex.I_im, sub_zero]
  change (z.re * z.re + (z.im - 1) * (z.im - 1)) /
    (4 * z.im * UpperHalfPlane.I.im) = (U + V - 2) / 4
  rw [hZ.1, hZ.2, UpperHalfPlane.I_im]
  field_simp [hV.ne']
  nlinarith only [hGram]

private def entrySkewFrame (r : ℝ) (hr : 0 < r) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![g 0 0, g 0 1 / r; r * g 1 0, g 1 1], by
    have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa only [Matrix.det_fin_two] using g.property
    have hProd : g 0 1 / r * (r * g 1 0) = g 0 1 * g 1 0 := by
      field_simp [hr.ne']
    rw [Matrix.det_fin_two_of, hProd]
    exact hg⟩

theorem sl2_conjugated_radius_eq_skew_entries {r : ℝ} (hr : 0 < r) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    hyperbolicPairInvariant (((diagonalSkewFrame r hr)⁻¹ * g * diagonalSkewFrame r hr) • UpperHalfPlane.I) UpperHalfPlane.I =
      (g 0 0 ^ 2 + (g 0 1 / r) ^ 2 + (r * g 1 0) ^ 2 + g 1 1 ^ 2 - 2) / 4 := by
  let D := diagonalSkewFrame r hr
  let W := entrySkewFrame r hr g
  have hd : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hD2 := Real.sq_sqrt hr.le
  have hOff₁ (b : ℝ) : Real.sqrt r * (b / r) = b * (Real.sqrt r)⁻¹ := by
    field_simp [hd.ne', hr.ne']
    linear_combination b * hD2
  have hOff₂ (c : ℝ) : (Real.sqrt r)⁻¹ * (r * c) = c * Real.sqrt r := by
    field_simp [hd.ne']
    linear_combination -c * hD2
  have hMul : D * W = g * D := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, W, diagonalSkewFrame, entrySkewFrame, Matrix.mul_apply, Fin.sum_univ_two,
        hOff₁, hOff₂, mul_comm]
  have hW : D⁻¹ * g * D = W := by
    rw [mul_assoc, ← hMul, ← mul_assoc, inv_mul_cancel, one_mul]
  change hyperbolicPairInvariant ((D⁻¹ * g * D) • UpperHalfPlane.I) UpperHalfPlane.I = _
  rw [hW, sl2_base_point_frobenius_radius]
  rfl

end

theorem skew_kernel_entry_majorant {a b c d R : ℝ} (hR : 0 < R) (hDet : a * d - b * c = 1) :
    let B := b / R
    let C := R * c
    let u := (a ^ 2 + B ^ 2 + C ^ 2 + d ^ 2 - 2) / 4
    let e := |a| + |B| + |C| + |d|
    0 ≤ u ∧ e ≤ 4 * Real.sqrt (1 + u) ∧ (Real.sqrt (1 + u))⁻¹ ≤ 5 / (1 + e) := by
  intro B C u e
  have hBC : B * C = b * c := by unfold B C; field_simp [hR.ne']
  have hAC : a * d - B * C = 1 := by rwa [hBC]
  have hu : 0 ≤ u := by
    dsimp [u]
    nlinarith only [hAC, sq_nonneg (a - d), sq_nonneg (B + C)]
  have hE₀ : 0 ≤ e := by unfold e; positivity
  have h1 : 0 < 1 + u := by positivity
  have hRoot := Real.sqrt_pos.mpr h1
  have hE2 : e ^ 2 ≤ (4 * Real.sqrt (1 + u)) ^ 2 := by
    have hS : e ^ 2 ≤ 4 * (a ^ 2 + B ^ 2 + C ^ 2 + d ^ 2) := by
      unfold e
      nlinarith only [sq_nonneg (|a| - |B|), sq_nonneg (|a| - |C|), sq_nonneg (|a| - |d|),
        sq_nonneg (|B| - |C|), sq_nonneg (|B| - |d|), sq_nonneg (|C| - |d|),
        sq_abs a, sq_abs B, sq_abs C, sq_abs d]
    rw [mul_pow, Real.sq_sqrt h1.le]
    unfold u
    linarith only [hS]
  have hE := (sq_le_sq₀ hE₀ (by positivity : 0 ≤ 4 * Real.sqrt (1 + u))).mp hE2
  refine ⟨hu, hE, ?_⟩
  have hOne : 1 ≤ Real.sqrt (1 + u) := Real.one_le_sqrt.mpr (by linarith)
  rw [← one_div]
  exact (div_le_div_iff₀ hRoot (by positivity : 0 < 1 + e)).mpr (by nlinarith only [hE, hOne])

private theorem abs_diagonal_pair_shell_card_le (T : Finset (ℤ × ℤ)) (k : ℕ)
    (hT : ∀ p ∈ T, p.1.natAbs + p.2.natAbs = k) : T.card ≤ 4 * (k + 1) := by
  classical
  let U := Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Bool × Bool))
  let f (p : ℤ × ℤ) := (p.1.natAbs, decide (p.1 < 0), decide (p.2 < 0))
  have hSign (a b : ℤ) (hm : a.natAbs = b.natAbs) (hs : decide (a < 0) = decide (b < 0)) : a = b := by
    have hsgn : a < 0 ↔ b < 0 := by simpa only [decide_eq_decide] using hs
    rcases Int.natAbs_eq_natAbs_iff.mp hm with h | h
    · exact h
    · omega
  have hF : T.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
      change p.1.natAbs < k + 1
      have h := hT p hp
      omega
    · intro p hp q hq he
      have h1 : p.1.natAbs = q.1.natAbs := congrArg (fun r : ℕ × Bool × Bool => r.1) he
      have ha : p.2.natAbs = q.2.natAbs := by have hp' := hT p hp; have hq' := hT q hq; omega
      exact Prod.ext (hSign _ _ h1 (congrArg (fun r : ℕ × Bool × Bool => r.2.1) he))
        (hSign _ _ ha (congrArg (fun r : ℕ × Bool × Bool => r.2.2) he))
  exact hF.trans_eq (by simp [U, Finset.card_product, Fintype.card_prod, mul_comm])

private theorem sum_abs_diagonal_pair_weight_le (T : Finset (ℤ × ℤ)) (Z : ℕ)
    (hT : ∀ p ∈ T, p.1.natAbs + p.2.natAbs ≤ Z) :
    (∑ p ∈ T, (1 + (p.1.natAbs : ℝ) + (p.2.natAbs : ℝ))⁻¹) ≤ 4 * ((Z : ℝ) + 1) := by
  let a (p : ℤ × ℤ) := p.1.natAbs + p.2.natAbs
  have hMap : (T : Set (ℤ × ℤ)).MapsTo a (Finset.range (Z + 1)) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hT p hp))
  have hSum (k : ℕ) :
      (∑ p ∈ T.filter (fun p => a p = k), (1 + (p.1.natAbs : ℝ) + (p.2.natAbs : ℝ))⁻¹) ≤ 4 := by
    have hCard := abs_diagonal_pair_shell_card_le (T.filter (fun p => a p = k)) k
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hEq (p : ℤ × ℤ) (hp : p ∈ T.filter (fun p => a p = k)) :
        1 + (p.1.natAbs : ℝ) + (p.2.natAbs : ℝ) = 1 + (k : ℝ) := by
      rw [add_assoc, ← Nat.cast_add, show p.1.natAbs + p.2.natAbs = k from (Finset.mem_filter.mp hp).2]
    calc
      _ = ∑ _p ∈ T.filter (fun p => a p = k), (1 + (k : ℝ))⁻¹ := by
        exact Finset.sum_congr rfl fun p hp => congrArg Inv.inv (hEq p hp)
      _ ≤ (4 * ((k : ℝ) + 1)) * (1 + (k : ℝ))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
      _ = 4 := by field_simp <;> ring
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  calc
    _ ≤ ∑ _ ∈ Finset.range (Z + 1), (4 : ℝ) := Finset.sum_le_sum fun k _ => hSum k
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

theorem sl2_off_diagonal_weighted_level_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset SL2Z) (Z V : ℕ),
      (∀ g ∈ F, (g 0 0).natAbs + (g 1 1).natAbs ≤ Z ∧ g 0 0 * g 1 1 ≠ 1 ∧ (g 1 0).natAbs ≤ V) →
      (∑ g ∈ F, ((g 1 0).natAbs.divisors.card : ℝ) / (1 + ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ))) ≤
        C * ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε := by
  classical
  obtain ⟨D, hD, hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow hε
  refine ⟨8 * D ^ 2, by positivity, fun F Z V hF => ?_⟩
  let ad (g : SL2Z) := (g 0 0, g 1 1)
  let A := F.image ad
  let W (p : ℤ × ℤ) := (1 + (p.1.natAbs : ℝ) + (p.2.natAbs : ℝ))⁻¹
  have hW (p : ℤ × ℤ) : 0 ≤ W p := by unfold W; positivity
  have hCover (p : ℤ × ℤ) (hp : p ∈ A) : p.1.natAbs + p.2.natAbs ≤ Z := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
    exact (hF g hg).1
  have hFib (p : ℤ × ℤ) (hp : p ∈ A) :
      ((F.filter (fun g => ad g = p)).card : ℝ) ≤ 2 * D * ((Z : ℝ) ^ 2 + 1) ^ ε := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
    have hgd : g 0 0 * g 1 1 ≠ 1 := (hF g hg).2.1
    have hC := sl2_card_fixed_diagonal_le (F.filter (fun h => ad h = ad g)) hgd
      (fun h hh => ⟨congrArg Prod.fst (Finset.mem_filter.mp hh).2, congrArg Prod.snd (Finset.mem_filter.mp hh).2⟩)
    have hDiag := hCover (ad g) (Finset.mem_image_of_mem ad hg)
    have hA : |g 0 0| ≤ (Z : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast (show (g 0 0).natAbs ≤ Z by exact le_trans (Nat.le_add_right _ _) hDiag)
    have hB : |g 1 1| ≤ (Z : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast (show (g 1 1).natAbs ≤ Z by exact le_trans (Nat.le_add_left _ _) hDiag)
    have hN : |g 0 0 * g 1 1 - 1| ≤ (Z : ℤ) ^ 2 + 1 := (abs_sub _ _).trans (by
      rw [abs_mul, abs_one, pow_two]
      exact add_le_add (mul_le_mul hA hB (abs_nonneg _) (by positivity)) le_rfl)
    have hNZ : 0 < (g 0 0 * g 1 1 - 1).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hgd))
    have hpZ : ((g 0 0 * g 1 1 - 1).natAbs : ℝ) ≤ (Z : ℝ) ^ 2 + 1 := by
      exact_mod_cast (show ((g 0 0 * g 1 1 - 1).natAbs : ℤ) ≤ (Z : ℤ) ^ 2 + 1 by
        rw [Int.natCast_natAbs]; exact hN)
    calc
      _ ≤ 2 * ((g 0 0 * g 1 1 - 1).natAbs.divisors.card : ℝ) := by exact_mod_cast hC
      _ ≤ 2 * (D * ((Z : ℝ) ^ 2 + 1) ^ ε) := mul_le_mul_of_nonneg_left ((hDiv _ hNZ).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hpZ hε.le) hD.le)) (by norm_num)
      _ = _ := by ring
  have hDivC (g : SL2Z) (hg : g ∈ F) : ((g 1 0).natAbs.divisors.card : ℝ) ≤ D * (V : ℝ) ^ ε := by
    have hb : g 1 0 ≠ 0 := by
      intro hb
      have hd := sl2_det_coordinates g
      rw [hb, mul_zero, sub_zero] at hd
      exact (hF g hg).2.1 hd
    refine (hDiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hF g hg).2.2) hε.le) hD.le
  have hPair := sum_abs_diagonal_pair_weight_le A Z hCover
  have hWsum : (∑ g ∈ F, W (ad g)) ≤ (2 * D * ((Z : ℝ) ^ 2 + 1) ^ ε) * (4 * ((Z : ℝ) + 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_image_of_mem ad hg)]
    calc
      _ ≤ ∑ p ∈ A, (2 * D * ((Z : ℝ) ^ 2 + 1) ^ ε) * W p := by
        apply Finset.sum_le_sum
        intro p hp
        have hConst (g : SL2Z) (hg : g ∈ F.filter (fun g => ad g = p)) : W (ad g) = W p :=
          congrArg W (Finset.mem_filter.mp hg).2
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hFib p hp) (hW p)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hPair (by positivity)
  simp only [div_eq_mul_inv]
  calc
    _ ≤ ∑ g ∈ F, (D * (V : ℝ) ^ ε) * W (ad g) := Finset.sum_le_sum fun g hg =>
      mul_le_mul_of_nonneg_right (hDivC g hg) (hW (ad g))
    _ ≤ (D * (V : ℝ) ^ ε) * ((2 * D * ((Z : ℝ) ^ 2 + 1) ^ ε) * (4 * ((Z : ℝ) + 1))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hWsum (by positivity)
    _ = _ := by ring

theorem skew_upper_entry_log_bound (B : ℕ) {R : ℝ} (hR : 0 < R) :
    (∑ b ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (1 + (b.natAbs : ℝ) / R)⁻¹) ≤
      1 + 2 * R * (1 + Real.log (B : ℝ)) := by
  classical
  let S := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let W (k : ℕ) := (1 + (k : ℝ) / R)⁻¹
  have hMap : (S : Set ℤ).MapsTo Int.natAbs (Finset.range (B + 1)) := by
    intro b hb
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact_mod_cast (show (b.natAbs : ℤ) ≤ (B : ℤ) by
      rw [Int.natCast_natAbs]; exact abs_le.mpr (Finset.mem_Icc.mp hb))
  have hEach (k : ℕ) : (∑ b ∈ S.filter (fun b => b.natAbs = k), W b.natAbs) ≤
      if k = 0 then 1 else 2 * R * (1 / (k : ℝ)) := by
    have hCard : (S.filter (fun b => b.natAbs = k)).card ≤ ({(k : ℤ), -(k : ℤ)} : Finset ℤ).card := by
      apply Finset.card_le_card
      intro b hb
      have he : b.natAbs = (k : ℤ).natAbs := by simpa using (Finset.mem_filter.mp hb).2
      simpa only [Finset.mem_insert, Finset.mem_singleton] using Int.natAbs_eq_natAbs_iff.mp he
    have hFiber (b : ℤ) (hb : b ∈ S.filter (fun b => b.natAbs = k)) : W b.natAbs = W k :=
      congrArg W (Finset.mem_filter.mp hb).2
    rw [Finset.sum_congr rfl hFiber, Finset.sum_const, nsmul_eq_mul]
    by_cases hk : k = 0
    · subst k
      have hc : ((S.filter (fun b => b.natAbs = 0)).card : ℝ) ≤ 1 := by exact_mod_cast (by simpa using hCard)
      simpa [W] using hc
    · have hk₀ : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hc : ((S.filter (fun b => b.natAbs = k)).card : ℝ) ≤ 2 := by
        exact_mod_cast hCard.trans (Finset.card_insert_le _ _ |>.trans (by simp))
      have hW : W k ≤ R * (1 / (k : ℝ)) := by
        unfold W
        have hκ : 0 < (k : ℝ) / R := div_pos hk₀ hR
        have hInv := (inv_le_inv₀ (by positivity : 0 < 1 + (k : ℝ) / R) hκ).2 (by linarith)
        exact hInv.trans_eq (by rw [inv_div, mul_one_div])
      simpa only [if_neg hk, mul_assoc] using mul_le_mul hc hW (by unfold W; positivity) (by norm_num : (0 : ℝ) ≤ 2)
  change (∑ b ∈ S, W b.natAbs) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  calc
    _ ≤ ∑ k ∈ Finset.range (B + 1), if k = 0 then 1 else 2 * R * (1 / (k : ℝ)) :=
      Finset.sum_le_sum fun k _ => hEach k
    _ = 1 + 2 * R * (∑ j ∈ Finset.range B, (1 / ((j : ℝ) + 1))) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.succ_ne_zero, if_false, if_true, Nat.cast_add, Nat.cast_one, add_comm]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (cast_harmonic_le B) (by positivity : 0 ≤ 2 * R))

noncomputable section
open Finset
open scoped BigOperators

private theorem sum_weights_by_fibers {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (f : ι → κ) (w b : κ → ℝ)
    (hMap : (S : Set ι).MapsTo f T) (hW : ∀ v ∈ T, 0 ≤ w v)
    (hB : ∀ v ∈ T, ((S.filter (fun a => f a = v)).card : ℝ) ≤ b v) :
    (∑ a ∈ S, w (f a)) ≤ ∑ v ∈ T, b v * w v := by
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [Finset.sum_congr rfl (fun a ha => congrArg w (Finset.mem_filter.mp ha).2)]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hB v hv) (hW v hv)

private theorem sl2_diagonal_entries_of_triangular (g : SL2Z)
    (hg : g 0 1 = 0 ∨ g 1 0 = 0) :
    (g 0 0 = 1 ∨ g 0 0 = -1) ∧ g 1 1 = g 0 0 := by
  have hd := sl2_det_coordinates g
  have had : g 0 0 * g 1 1 = 1 := by rcases hg with h | h <;> simpa [h] using hd
  have he : (g 0 0).natAbs * (g 1 1).natAbs = 1 := by rw [← Int.natAbs_mul, had]; rfl
  have ha : (g 0 0).natAbs = (1 : ℤ).natAbs := Nat.dvd_one.mp ⟨(g 1 1).natAbs, he.symm⟩
  have hs := Int.natAbs_eq_natAbs_iff.mp ha
  refine ⟨hs, ?_⟩
  rcases hs with h | h
  · simpa [h] using had
  · rw [h] at had ⊢
    simpa only [neg_mul, one_mul, neg_eq_iff_eq_neg] using had

private def boundedSignedEntries (B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)

private theorem mem_bounded_signed_entries {B : ℕ} {b : ℤ} :
    b ∈ boundedSignedEntries B ↔ b.natAbs ≤ B := by
  rw [boundedSignedEntries, Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]

private theorem signed_nonzero_harmonic_le (B : ℕ) :
    (∑ b ∈ (boundedSignedEntries B).filter (· ≠ 0), ((b.natAbs : ℕ) : ℝ)⁻¹) ≤
      2 * (1 + Real.log (B : ℝ)) := by
  classical
  let S := (boundedSignedEntries B).filter (· ≠ 0)
  let f (b : ℤ) := b.natAbs - 1
  let w (k : ℕ) := ((k : ℝ) + 1)⁻¹
  have hadd (b : ℤ) (hb : b ∈ S) : f b + 1 = b.natAbs :=
    Nat.sub_add_cancel (Int.natAbs_pos.mpr (Finset.mem_filter.mp hb).2)
  have hMap (b : ℤ) (hb : b ∈ S) : f b ∈ Finset.range B := Finset.mem_range.mpr (by
    have hZ := mem_bounded_signed_entries.mp (Finset.mem_filter.mp hb).1
    have hf := hadd b hb
    omega)
  have hfib (k : ℕ) (_hk : k ∈ Finset.range B) : ((S.filter (fun b => f b = k)).card : ℝ) ≤ 2 := by
    have hC : (S.filter (fun b => f b = k)).card ≤ ({((k + 1 : ℕ) : ℤ), -((k + 1 : ℕ) : ℤ)} : Finset ℤ).card := by
      apply Finset.card_le_card
      intro b hb
      obtain ⟨hbs, hbf⟩ := Finset.mem_filter.mp hb
      have hN := hadd b hbs
      rw [hbf] at hN
      have he : b.natAbs = ((k + 1 : ℕ) : ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hN.symm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using Int.natAbs_eq_natAbs_iff.mp he
    exact_mod_cast hC.trans ((Finset.card_insert_le _ _).trans (by simp))
  calc
    _ = ∑ b ∈ S, w (f b) := Finset.sum_congr rfl fun b hb => by
      unfold w
      rw [← Nat.cast_one, ← Nat.cast_add, hadd b hb]
    _ ≤ ∑ k ∈ Finset.range B, 2 * w k :=
      sum_weights_by_fibers S _ f w (fun _ => 2) hMap (fun _ _ => by unfold w; positivity) hfib
    _ ≤ 2 * (1 + Real.log (B : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [w, one_div] using cast_harmonic_le B) (by norm_num)

private theorem typeI_upper_triangular_kernel_sum (S : Finset (ℕ × SL2Z)) (Q : Finset ℕ)
    (B : ℕ) {R : ℝ} (hR : 0 < R)
    (hS : ∀ p ∈ S, p.1 ∈ Q ∧ p.2 1 0 = 0 ∧ (p.2 0 1).natAbs ≤ B) :
    (∑ p ∈ S, (1 + ((p.2 0 1).natAbs : ℝ) / R)⁻¹) ≤
      2 * (Q.card : ℝ) * (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  classical
  let b (p : ℕ × SL2Z) := p.2 0 1
  let W (z : ℤ) := (1 + (z.natAbs : ℝ) / R)⁻¹
  let A : Finset ℤ := {1, -1}
  have hMap (p : ℕ × SL2Z) (hp : p ∈ S) : b p ∈ boundedSignedEntries B :=
    mem_bounded_signed_entries.mpr (hS p hp).2.2
  have hF (z : ℤ) (_ : z ∈ boundedSignedEntries B) : ((S.filter (fun p => b p = z)).card : ℝ) ≤ 2 * Q.card := by
    have hCard : (S.filter (fun p => b p = z)).card ≤ (Q ×ˢ A).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × SL2Z => (p.1, p.2 0 0))
      · intro p hp
        obtain ⟨hSp, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hQ, hb, _⟩ := hS p hSp
        exact Finset.mem_product.mpr ⟨hQ, by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using
          (sl2_diagonal_entries_of_triangular p.2 (Or.inr hb)).1⟩
      · intro p hp j hj hEq
        obtain ⟨hp, hpz⟩ := Finset.mem_filter.mp hp
        obtain ⟨hj, hjz⟩ := Finset.mem_filter.mp hj
        have hp₀ := (hS p hp).2.1
        have hj₀ := (hS j hj).2.1
        have ha : p.2 0 0 = j.2 0 0 := congrArg Prod.snd hEq
        have hLevel : p.1 = j.1 := congrArg (fun q : ℕ × ℤ => q.1) hEq
        refine Prod.ext hLevel (Subtype.ext (Matrix.ext fun i k => ?_))
        fin_cases i <;> fin_cases k
        · exact ha
        · exact hpz.trans hjz.symm
        · exact hp₀.trans hj₀.symm
        · exact (sl2_diagonal_entries_of_triangular _ (Or.inr hp₀)).2.trans
            (ha.trans (sl2_diagonal_entries_of_triangular _ (Or.inr hj₀)).2.symm)
    rw [Finset.card_product, show A.card = 2 by decide, mul_comm] at hCard
    exact_mod_cast hCard
  calc
    _ ≤ ∑ z ∈ boundedSignedEntries B, (2 * (Q.card : ℝ)) * W z :=
      sum_weights_by_fibers S _ b W (fun _ => 2 * Q.card) hMap (fun _ _ => by unfold W; positivity) hF
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (skew_upper_entry_log_bound B hR) (by positivity)

private theorem typeI_lower_triangular_kernel_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℕ × SL2Z)) (V : ℕ) (R : ℝ), 0 < R →
      (∀ p ∈ S, p.2 0 1 = 0 ∧ p.2 1 0 ≠ 0 ∧ (p.2 1 0).natAbs ≤ V ∧ (p.1 : ℤ) ∣ p.2 1 0) →
      (∑ p ∈ S, (1 + R * ((p.2 1 0).natAbs : ℝ))⁻¹) ≤
        C * R⁻¹ * (V : ℝ) ^ ε * (1 + Real.log (V : ℝ)) := by
  classical
  obtain ⟨D, hD, hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow hε
  refine ⟨4 * D, by positivity, fun S V R hR hS => ?_⟩
  let T := (boundedSignedEntries V).filter (· ≠ 0)
  let c (p : ℕ × SL2Z) := p.2 1 0
  let W (v : ℤ) := (1 + R * (v.natAbs : ℝ))⁻¹
  let A : Finset ℤ := {1, -1}
  have hMap (p : ℕ × SL2Z) (hp : p ∈ S) : c p ∈ T :=
    Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (hS p hp).2.2.1, (hS p hp).2.1⟩
  have hF (v : ℤ) (hv : v ∈ T) : ((S.filter (fun p => c p = v)).card : ℝ) ≤ 2 * D * (V : ℝ) ^ ε := by
    obtain ⟨hvB, hv₀⟩ := Finset.mem_filter.mp hv
    have hvZ := Int.natAbs_pos.mpr hv₀
    have hCard : (S.filter (fun p => c p = v)).card ≤ (v.natAbs.divisors ×ˢ A).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × SL2Z => (p.1, p.2 0 0))
      · intro p hp
        obtain ⟨hpS, hpv⟩ := Finset.mem_filter.mp hp
        have hDvd : (p.1 : ℤ) ∣ v := hpv ▸ (hS p hpS).2.2.2
        exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hDvd), hvZ.ne'⟩,
          by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using
            (sl2_diagonal_entries_of_triangular p.2 (Or.inl (hS p hpS).1)).1⟩
      · intro p hp j hj hEq
        obtain ⟨hp, hpv⟩ := Finset.mem_filter.mp hp
        obtain ⟨hj, hjv⟩ := Finset.mem_filter.mp hj
        have hp₀ := (hS p hp).1
        have hj₀ := (hS j hj).1
        have ha : p.2 0 0 = j.2 0 0 := congrArg Prod.snd hEq
        have hLevel : p.1 = j.1 := congrArg (fun q : ℕ × ℤ => q.1) hEq
        refine Prod.ext hLevel (Subtype.ext (Matrix.ext fun i k => ?_))
        fin_cases i <;> fin_cases k
        · exact ha
        · exact hp₀.trans hj₀.symm
        · exact hpv.trans hjv.symm
        · exact (sl2_diagonal_entries_of_triangular _ (Or.inl hp₀)).2.trans
            (ha.trans (sl2_diagonal_entries_of_triangular _ (Or.inl hj₀)).2.symm)
    rw [Finset.card_product, show A.card = 2 by decide, mul_comm] at hCard
    refine (show ((S.filter (fun p => c p = v)).card : ℝ) ≤ 2 * (v.natAbs.divisors.card : ℝ) by exact_mod_cast hCard).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hDiv _ hvZ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast mem_bounded_signed_entries.mp hvB) hε.le) hD.le)) (by norm_num)
  have hWcmp (v : ℤ) (hv : v ∈ T) : W v ≤ R⁻¹ * ((v.natAbs : ℕ) : ℝ)⁻¹ := by
    have hv₀ : (0 : ℝ) < v.natAbs := by exact_mod_cast Int.natAbs_pos.mpr (Finset.mem_filter.mp hv).2
    rw [← mul_inv]
    exact (inv_le_inv₀ (by positivity) (mul_pos hR hv₀)).mpr (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∑ v ∈ T, (2 * D * (V : ℝ) ^ ε) * W v :=
      sum_weights_by_fibers S _ c W (fun _ => 2 * D * (V : ℝ) ^ ε) hMap (fun _ _ => by unfold W; positivity) hF
    _ ≤ ∑ v ∈ T, (2 * D * (V : ℝ) ^ ε) * (R⁻¹ * ((v.natAbs : ℕ) : ℝ)⁻¹) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hWcmp v hv) (by positivity)
    _ = (2 * D * (V : ℝ) ^ ε * R⁻¹) * (∑ v ∈ T, ((v.natAbs : ℕ) : ℝ)⁻¹) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ (2 * D * (V : ℝ) ^ ε * R⁻¹) * (2 * (1 + Real.log (V : ℝ))) :=
      mul_le_mul_of_nonneg_left (signed_nonzero_harmonic_le V) (by positivity)
    _ = _ := by ring

private theorem typeI_off_diagonal_kernel_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℕ × SL2Z)) (Z V : ℕ),
      (∀ p ∈ S, (p.2 0 0).natAbs + (p.2 1 1).natAbs ≤ Z ∧
        p.2 0 1 ≠ 0 ∧ p.2 1 0 ≠ 0 ∧ (p.2 1 0).natAbs ≤ V ∧ (p.1 : ℤ) ∣ p.2 1 0) →
      (∑ p ∈ S, (1 + ((p.2 0 0).natAbs : ℝ) + ((p.2 1 1).natAbs : ℝ))⁻¹) ≤
        C * ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε := by
  classical
  obtain ⟨C, hC, hS⟩ := sl2_off_diagonal_weighted_level_count hε
  refine ⟨C, hC, fun S Z V h => ?_⟩
  let T := S.image Prod.snd
  let W (g : SL2Z) := (1 + ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ))⁻¹
  let b (g : SL2Z) := ((g 1 0).natAbs.divisors.card : ℝ)
  have hF (g : SL2Z) (_ : g ∈ T) : ((S.filter (fun p => p.2 = g)).card : ℝ) ≤ b g := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpS, hpg⟩ := Finset.mem_filter.mp hp
      have hD : (p.1 : ℤ) ∣ g 1 0 := hpg ▸ (h p hpS).2.2.2.2
      have h₀ : g 1 0 ≠ 0 := hpg ▸ (h p hpS).2.2.1
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hD), Int.natAbs_ne_zero.mpr h₀⟩
    · intro p hp q hq hpq
      exact Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hGeom (g : SL2Z) (hg : g ∈ T) :
      (g 0 0).natAbs + (g 1 1).natAbs ≤ Z ∧ g 0 0 * g 1 1 ≠ 1 ∧ (g 1 0).natAbs ≤ V := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hDiag, hb, hc, hV, _⟩ := h p hp
    refine ⟨hDiag, ?_, hV⟩
    intro had
    have hdet := sl2_det_coordinates p.2
    rw [had, sub_eq_self] at hdet
    exact (mul_ne_zero hb hc) hdet
  have hCollect := sum_weights_by_fibers S T Prod.snd W b (fun _ hp => Finset.mem_image_of_mem _ hp)
    (fun _ _ => by unfold W; positivity) hF
  exact hCollect.trans (by simpa only [b, W, div_eq_mul_inv] using hS T Z V hGeom)

private def skewedMatrixHeight (R : ℝ) (g : SL2Z) : ℝ :=
  (((g 0 0 : ℤ) : ℝ) ^ 2 + (((g 0 1 : ℤ) : ℝ) / R) ^ 2 + (R * ((g 1 0 : ℤ) : ℝ)) ^ 2 +
    ((g 1 1 : ℤ) : ℝ) ^ 2 - 2) / 4

private theorem skew_matrix_envelope_branch {R : ℝ} (hR : 0 < R) (g : SL2Z) :
    let W := (Real.sqrt (1 + skewedMatrixHeight R g))⁻¹
    W ≤ 5 * (1 + ((g 0 1).natAbs : ℝ) / R)⁻¹ ∧
    W ≤ 5 * (1 + R * ((g 1 0).natAbs : ℝ))⁻¹ ∧
    W ≤ 5 * (1 + ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ))⁻¹ := by
  have hd := sl2_det_coordinates g
  have hd' : ((g 0 0 : ℤ) : ℝ) * ((g 1 1 : ℤ) : ℝ) - ((g 0 1 : ℤ) : ℝ) * ((g 1 0 : ℤ) : ℝ) = 1 := by exact_mod_cast hd
  have hAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs z).symm
    simpa only [Int.cast_natCast, Int.cast_abs] using h
  have h := (skew_kernel_entry_majorant hR hd').2.2
  rw [abs_div, abs_mul, abs_of_pos hR] at h
  simp only [hAbs] at h
  change (Real.sqrt (1 + skewedMatrixHeight R g))⁻¹ ≤ _ at h
  dsimp only
  refine ⟨h.trans ?_, h.trans ?_, h.trans ?_⟩ <;> rw [← div_eq_mul_inv] <;>
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) <;>
    linarith only [Nat.cast_nonneg (α := ℝ) (g 0 0).natAbs, Nat.cast_nonneg (α := ℝ) (g 1 1).natAbs,
      show 0 ≤ ((g 0 1).natAbs : ℝ) / R by positivity, show 0 ≤ R * ((g 1 0).natAbs : ℝ) by positivity]

theorem typeI_identity_kernel_level_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℕ × SL2Z)) (Q : Finset ℕ) (Z B V : ℕ) (R : ℝ), 0 < R →
      (∀ p ∈ S, p.1 ∈ Q ∧ (p.1 : ℤ) ∣ p.2 1 0 ∧
        (p.2 0 0).natAbs + (p.2 1 1).natAbs ≤ Z ∧ (p.2 0 1).natAbs ≤ B ∧ (p.2 1 0).natAbs ≤ V) →
      (∑ p ∈ S, (Real.sqrt (1 + skewedMatrixHeight R p.2))⁻¹) ≤
        C * ((Q.card : ℝ) * (1 + 2 * R * (1 + Real.log (B : ℝ))) +
          R⁻¹ * (V : ℝ) ^ ε * (1 + Real.log (V : ℝ)) +
          ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε) := by
  classical
  obtain ⟨A, hA, hLower⟩ := typeI_lower_triangular_kernel_sum hε
  obtain ⟨C, hC, hOff⟩ := typeI_off_diagonal_kernel_sum hε
  refine ⟨5 * (2 + A + C), by positivity, fun S Q Z B V R hR hS => ?_⟩
  let U := S.filter (fun p => p.2 1 0 = 0)
  let T := S.filter (fun p => p.2 1 0 ≠ 0)
  let L := T.filter (fun p => p.2 0 1 = 0)
  let O := T.filter (fun p => p.2 0 1 ≠ 0)
  let W (p : ℕ × SL2Z) := (Real.sqrt (1 + skewedMatrixHeight R p.2))⁻¹
  have hRow (p : ℕ × SL2Z) (hp : p ∈ U) : p.1 ∈ Q ∧ p.2 1 0 = 0 ∧ (p.2 0 1).natAbs ≤ B := by
    obtain ⟨hpS, hp₀⟩ := Finset.mem_filter.mp hp
    exact ⟨(hS p hpS).1, hp₀, (hS p hpS).2.2.2.1⟩
  have hCol (p : ℕ × SL2Z) (hp : p ∈ L) :
      p.2 0 1 = 0 ∧ p.2 1 0 ≠ 0 ∧ (p.2 1 0).natAbs ≤ V ∧ (p.1 : ℤ) ∣ p.2 1 0 := by
    obtain ⟨hpT, hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hpc⟩ := Finset.mem_filter.mp hpT
    exact ⟨hpb, hpc, (hS p hpS).2.2.2.2, (hS p hpS).2.1⟩
  have hNon (p : ℕ × SL2Z) (hp : p ∈ O) :
      (p.2 0 0).natAbs + (p.2 1 1).natAbs ≤ Z ∧ p.2 0 1 ≠ 0 ∧ p.2 1 0 ≠ 0 ∧
      (p.2 1 0).natAbs ≤ V ∧ (p.1 : ℤ) ∣ p.2 1 0 := by
    obtain ⟨hpT, hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hpc⟩ := Finset.mem_filter.mp hpT
    exact ⟨(hS p hpS).2.2.1, hpb, hpc, (hS p hpS).2.2.2.2, (hS p hpS).2.1⟩
  have huBound := mul_le_mul_of_nonneg_left (typeI_upper_triangular_kernel_sum U Q B hR hRow) (show (0 : ℝ) ≤ 5 by norm_num)
  have hlBound := mul_le_mul_of_nonneg_left (hLower L V R hR hCol) (show (0 : ℝ) ≤ 5 by norm_num)
  have hoBound := mul_le_mul_of_nonneg_left (hOff O Z V hNon) (show (0 : ℝ) ≤ 5 by norm_num)
  rw [Finset.mul_sum] at huBound hlBound hoBound
  have h₁ := (Finset.sum_le_sum (fun p (_ : p ∈ U) => (skew_matrix_envelope_branch hR p.2).1)).trans huBound
  have h₂ := (Finset.sum_le_sum (fun p (_ : p ∈ L) => (skew_matrix_envelope_branch hR p.2).2.1)).trans hlBound
  have h₃ := (Finset.sum_le_sum (fun p (_ : p ∈ O) => (skew_matrix_envelope_branch hR p.2).2.2)).trans hoBound
  have hST : (∑ p ∈ U, W p) + (∑ p ∈ T, W p) = ∑ p ∈ S, W p :=
    Finset.sum_filter_add_sum_filter_not S (fun p => p.2 1 0 = 0) W
  have hLO : (∑ p ∈ L, W p) + (∑ p ∈ O, W p) = ∑ p ∈ T, W p :=
    Finset.sum_filter_add_sum_filter_not T (fun p => p.2 0 1 = 0) W
  change (∑ p ∈ S, W p) ≤ _
  rw [← hST, ← hLO]
  refine (add_le_add h₁ (add_le_add h₂ h₃)).trans ?_
  have hLog (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
    rcases n with _ | n
    · simp
    · apply Real.log_nonneg
      exact_mod_cast Nat.succ_pos n
  have hu : 0 ≤ (Q.card : ℝ) * (1 + 2 * R * (1 + Real.log (B : ℝ))) := by have := hLog B; positivity
  have hl : 0 ≤ R⁻¹ * (V : ℝ) ^ ε * (1 + Real.log (V : ℝ)) := by have := hLog V; positivity
  have ho : 0 ≤ ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε := by positivity
  calc
    _ = 5 * (2 * ((Q.card : ℝ) * (1 + 2 * R * (1 + Real.log (B : ℝ)))) +
        (A * (R⁻¹ * (V : ℝ) ^ ε * (1 + Real.log (V : ℝ)))) +
        C * (((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (5 : ℝ) (2 + A + C)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hu' := mul_le_mul_of_nonneg_right (show 2 ≤ 2 + A + C by linarith) hu
      have hl' := mul_le_mul_of_nonneg_right (show A ≤ 2 + A + C by linarith) hl
      have ho' := mul_le_mul_of_nonneg_right (show C ≤ 2 + A + C by linarith) ho
      have h := add_le_add (add_le_add hu' hl') ho'
      convert h using 1 <;> ring

end
noncomputable section
open scoped Classical MatrixGroups

private theorem typeI_radius_support_entries {R : ℝ} (hR : 0 < R) {D : ℕ} (hD : 1 ≤ D)
    (g : SL2Z) (hU : skewedMatrixHeight R g ≤ (D : ℝ) ^ 2) :
    (g 0 0).natAbs + (g 1 1).natAbs ≤ 6 * D ∧
      (g 0 1).natAbs ≤ ⌊3 * R * (D : ℝ)⌋₊ ∧
      (g 1 0).natAbs ≤ ⌊3 * (D : ℝ) / R⌋₊ := by
  let a : ℝ := (g 0 0 : ℤ)
  let b : ℝ := (g 0 1 : ℤ)
  let c : ℝ := (g 1 0 : ℤ)
  let d : ℝ := (g 1 1 : ℤ)
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₂ : 1 ≤ (D : ℝ) ^ 2 := one_le_pow₀ hD₁
  have hSum : a ^ 2 + (b / R) ^ 2 + (R * c) ^ 2 + d ^ 2 ≤ 6 * (D : ℝ) ^ 2 := by
    change (a ^ 2 + (b / R) ^ 2 + (R * c) ^ 2 + d ^ 2 - 2) / 4 ≤ (D : ℝ) ^ 2 at hU
    linarith only [hU, hD₂]
  have hEntry (v : ℝ) (hv : v ^ 2 ≤ 6 * (D : ℝ) ^ 2) : |v| ≤ 3 * (D : ℝ) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    nlinarith only [hv, sq_nonneg (D : ℝ)]
  have ha := hEntry a (by linarith only [hSum, sq_nonneg (b / R), sq_nonneg (R * c), sq_nonneg d])
  have hb := hEntry (b / R) (by linarith only [hSum, sq_nonneg a, sq_nonneg (R * c), sq_nonneg d])
  have hc := hEntry (R * c) (by linarith only [hSum, sq_nonneg a, sq_nonneg (b / R), sq_nonneg d])
  have hd := hEntry d (by linarith only [hSum, sq_nonneg a, sq_nonneg (b / R), sq_nonneg (R * c)])
  have hb' : |b| ≤ 3 * R * D := by
    rw [abs_div, abs_of_pos hR] at hb
    exact ((div_le_iff₀ hR).mp hb).trans_eq (by ring)
  have hc' : |c| ≤ 3 * (D : ℝ) / R := by
    rw [abs_mul, abs_of_pos hR, mul_comm] at hc
    exact (le_div_iff₀ hR).mpr hc
  have castAbs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs z)
    simpa only [Int.cast_natCast, Int.cast_abs] using h
  constructor
  · have h : ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ) ≤ (6 : ℝ) * D := by
      rw [castAbs, castAbs]
      change |a| + |d| ≤ _
      linarith only [ha, hd]
    exact_mod_cast h
  · exact ⟨Nat.le_floor (by rw [castAbs]; exact hb'), Nat.le_floor (by rw [castAbs]; exact hc')⟩

theorem typeI_identity_radius_level_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℕ × SL2Z)) (Q : Finset ℕ) (D : ℕ) (R : ℝ),
      1 ≤ D → 0 < R →
      (∀ p ∈ S, p.1 ∈ Q ∧ (p.1 : ℤ) ∣ p.2 1 0 ∧ skewedMatrixHeight R p.2 ≤ (D : ℝ) ^ 2) →
      ∀ W : (ℕ × SL2Z) → ℝ,
      (∀ p ∈ S, W p ≤ (Real.sqrt (1 + skewedMatrixHeight R p.2))⁻¹) →
      let B := ⌊3 * R * (D : ℝ)⌋₊
      let V := ⌊3 * (D : ℝ) / R⌋₊
      ∑ p ∈ S, W p ≤
        C * ((Q.card : ℝ) * (1 + 2 * R * (1 + Real.log (B : ℝ))) +
          R⁻¹ * (V : ℝ) ^ ε * (1 + Real.log (V : ℝ)) +
          ((6 * (D : ℝ)) + 1) * ((6 * (D : ℝ)) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε) := by
  obtain ⟨C, hC, hBox⟩ := typeI_identity_kernel_level_count hε
  refine ⟨C, hC, ?_⟩
  intro S Q D R hD hR hSupp W hW B V
  have hEntries (p : ℕ × SL2Z) (hp : p ∈ S) :
      p.1 ∈ Q ∧ (p.1 : ℤ) ∣ p.2 1 0 ∧
      (p.2 0 0).natAbs + (p.2 1 1).natAbs ≤ 6 * D ∧
      (p.2 0 1).natAbs ≤ B ∧ (p.2 1 0).natAbs ≤ V := by
    obtain ⟨hQ, hDiv, hU⟩ := hSupp p hp
    exact ⟨hQ, hDiv, typeI_radius_support_entries hR hD p.2 hU⟩
  have hC' := hBox S Q (6 * D) B V R hR hEntries
  push_cast at hC'
  exact (Finset.sum_le_sum hW).trans hC'

end

noncomputable section
open Filter
open scoped Topology Classical

private theorem root_log_polynomial_window_eventually_le_rpow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, 1 + 5 * Real.log x ≤ x ^ η := by
  have hl := (isLittleO_log_rpow_atTop hη).bound (show (0 : ℝ) < 1 / 10 by norm_num)
  have hp := (tendsto_rpow_atTop hη).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl, hp] with x hx hL hP
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] at hL
  linarith only [hL, hP]

theorem typeI_identity_radius_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (S : Finset (ℕ × SL2Z)) (Q : Finset ℕ)
      (D : ℕ) (R : ℝ) (hD : 1 ≤ D) (hDx : (D : ℝ) ≤ x) (hQ : Q.card ≤ D)
      (hR₀ : (x ^ (2 : ℕ))⁻¹ ≤ R) (hR₁ : R ≤ x ^ (2 : ℕ))
      (hSupp : ∀ p ∈ S, p.1 ∈ Q ∧ (p.1 : ℤ) ∣ p.2 1 0 ∧ skewedMatrixHeight R p.2 ≤ (D : ℝ) ^ 2)
      (W : (ℕ × SL2Z) → ℝ)
      (hW : ∀ p ∈ S, W p ≤ (Real.sqrt (1 + skewedMatrixHeight R p.2))⁻¹),
      ∑ p ∈ S, W p ≤ C * x ^ η * (D * (1 + R) + R⁻¹) := by
  let ε : ℝ := η / 26
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC, hModel⟩ := typeI_identity_radius_level_count hε
  refine ⟨10 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    root_log_polynomial_window_eventually_le_rpow (show 0 < η / 2 by positivity)] with x hx hLog
  intro S Q D R hD hDx hQ hR₀ hR₁ hSupp W hW
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hR : 0 < R := (inv_pos.mpr (pow_pos hx₀ _)).trans_le hR₀
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  let B := ⌊3 * R * (D : ℝ)⌋₊
  let V := ⌊3 * (D : ℝ) / R⌋₊
  have hPow₂ : (3 : ℝ) ≤ x ^ (2 : ℕ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 2
    norm_num at h
    linarith only [h]
  have hCube : 3 * x ^ (3 : ℕ) ≤ x ^ (5 : ℕ) := by
    simpa only [← pow_add] using (mul_le_mul_of_nonneg_right hPow₂ (show 0 ≤ x ^ (3 : ℕ) by positivity))
  have hRB : R⁻¹ ≤ x ^ (2 : ℕ) := by
    have h := (inv_le_inv₀ hR (inv_pos.mpr (pow_pos hx₀ (2 : ℕ)))).mpr hR₀
    simpa only [inv_inv] using h
  have hB₅ : (B : ℝ) ≤ x ^ (5 : ℕ) := by
    refine (Nat.floor_le (show 0 ≤ 3 * R * (D : ℝ) by positivity)).trans ?_
    refine ((mul_le_mul (mul_le_mul_of_nonneg_left hR₁ (by norm_num : (0 : ℝ) ≤ 3)) hDx
      (Nat.cast_nonneg _) (by positivity)).trans_eq ?_).trans hCube
    ring
  have hV₅ : (V : ℝ) ≤ x ^ (5 : ℕ) := by
    refine (Nat.floor_le (show 0 ≤ 3 * (D : ℝ) / R by positivity)).trans ?_
    rw [div_eq_mul_inv]
    refine ((mul_le_mul (mul_le_mul_of_nonneg_left hDx (by norm_num : (0 : ℝ) ≤ 3)) hRB
      (by positivity) (by positivity)).trans_eq ?_).trans hCube
    ring
  have hLogN (n : ℕ) (hn : (n : ℝ) ≤ x ^ (5 : ℕ)) : 1 + Real.log (n : ℝ) ≤ x ^ (η / 2) := by
    by_cases h : n = 0
    · have hOne := Real.one_le_rpow hx₁ (show 0 ≤ η / 2 by positivity)
      simpa only [h, Nat.cast_zero, Real.log_zero, add_zero] using hOne
    · have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hN := Real.log_le_log hpos hn
      rw [Real.log_pow] at hN
      norm_num at hN
      linarith only [hN, hLog]
  have hVε : (V : ℝ) ^ ε ≤ x ^ (5 * ε) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hV₅ hε.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul hx₀.le, Nat.cast_ofNat]
  have hEight : (6 * (D : ℝ)) ^ 2 + 1 ≤ x ^ (8 : ℕ) := by
    have hSix := pow_le_pow_left₀ (show 0 ≤ 6 * (D : ℝ) by positivity)
      (mul_le_mul_of_nonneg_left hDx (by norm_num : (0 : ℝ) ≤ 6)) 2
    have hxx : (1 : ℝ) ≤ x ^ (2 : ℕ) := one_le_pow₀ hx₁
    have hSixth : (37 : ℝ) ≤ x ^ (6 : ℕ) := by
      exact (by norm_num : (37 : ℝ) ≤ 2 ^ (6 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hx _)
    calc
      _ ≤ (37 : ℝ) * x ^ (2 : ℕ) := by nlinarith only [hSix, hxx]
      _ ≤ x ^ (6 : ℕ) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hSixth (by positivity)
      _ = _ := by rw [← pow_add]
  have hEightε : ((6 * (D : ℝ)) ^ 2 + 1) ^ ε ≤ x ^ (8 * ε) := by
    refine (Real.rpow_le_rpow (by positivity) hEight hε.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul hx₀.le, Nat.cast_ofNat]
  have hη₁ : 1 ≤ x ^ η := Real.one_le_rpow hx₁ hη.le
  have hHalf : x ^ (η / 2) ≤ x ^ η := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hη])
  have hOne : 0 ≤ (Q.card : ℝ) := Nat.cast_nonneg _
  have hCd : (Q.card : ℝ) ≤ D := by exact_mod_cast hQ
  have hB' : (Q.card : ℝ) * (1 + 2 * R * (1 + Real.log (B : ℝ))) ≤
      3 * x ^ η * ((D : ℝ) * (1 + R)) := by
    have hBase : 1 + 2 * R * (1 + Real.log (B : ℝ)) ≤ 3 * x ^ η * (1 + R) := by
      have hBound := mul_le_mul_of_nonneg_left ((hLogN B hB₅).trans hHalf)
        (show 0 ≤ 2 * R by positivity)
      nlinarith only [hBound, hη₁, mul_nonneg hR.le (Real.rpow_nonneg hx₀.le η)]
    calc
      _ ≤ (Q.card : ℝ) * (3 * x ^ η * (1 + R)) := mul_le_mul_of_nonneg_left hBase hOne
      _ ≤ (D : ℝ) * (3 * x ^ η * (1 + R)) := mul_le_mul_of_nonneg_right hCd (by positivity)
      _ = _ := by ring
  have hV' : R⁻¹ * (V : ℝ) ^ ε * (1 + Real.log (V : ℝ)) ≤ x ^ η * R⁻¹ := by
    have hRinv := inv_nonneg.mpr hR.le
    calc
      _ ≤ (R⁻¹ * x ^ (5 * ε)) * x ^ (η / 2) := mul_le_mul
        (mul_le_mul_of_nonneg_left hVε hRinv) (hLogN V hV₅)
        (by
          have hlogV : 0 ≤ Real.log (V : ℝ) := Real.log_natCast_nonneg V
          linarith only [hlogV]) (by positivity)
      _ = R⁻¹ * x ^ (5 * ε + η / 2) := by rw [mul_assoc, ← Real.rpow_add hx₀]
      _ ≤ _ := by
        rw [mul_comm (x ^ η)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx₁ (by unfold ε; linarith only [hη])) hRinv
  have hPow' : ((6 * (D : ℝ)) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε ≤ x ^ η := by
    refine (mul_le_mul hEightε hVε (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by unfold ε; linarith only [hη])
  have hDiag : (6 * (D : ℝ) + 1) * ((6 * (D : ℝ)) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε ≤
      7 * x ^ η * ((D : ℝ) * (1 + R)) := by
    rw [mul_assoc]
    refine (mul_le_mul (show 6 * (D : ℝ) + 1 ≤ 7 * D by linarith only [hD₁])
      hPow' (by positivity) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + R by linarith only [hR])
      (show 0 ≤ 7 * (D : ℝ) * x ^ η by positivity)
    nlinarith only [h]
  have h := hModel S Q D R hD hR hSupp W hW
  refine h.trans ?_
  calc
    _ ≤ C * (10 * x ^ η * ((D : ℝ) * (1 + R) + R⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hInv : 0 ≤ x ^ η * R⁻¹ := by positivity
      nlinarith only [hB', hV', hDiag, hInv]
    _ = _ := by ring

end

private theorem finite_sum_eq_subgroup_tsum {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [T2Space E] {d : ℕ} (A : Finset SL2Z)
    (hA : ∀ g ∈ A, g ∈ CongruenceSubgroup.Gamma0 d) (F : SL2Z → E)
    (hF : ∀ γ : CongruenceSubgroup.Gamma0 d, γ.val ∉ A → F γ.val = 0) :
    (∑' γ : CongruenceSubgroup.Gamma0 d, F γ.val) = ∑ g ∈ A, F g := by
  let f : {g : SL2Z // g ∈ A} ↪ CongruenceSubgroup.Gamma0 d :=
    ⟨fun g => ⟨g.1, hA g.1 g.2⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun g : CongruenceSubgroup.Gamma0 d => g.val) h)⟩
  let B := A.attach.map f
  have hB (g : CongruenceSubgroup.Gamma0 d) (hg : g.val ∈ A) : g ∈ B :=
    Finset.mem_map.mpr ⟨⟨g.val, hg⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  rw [tsum_eq_sum (s := B) (fun g hg => hF g (fun h => hg (hB g h))), Finset.sum_map]
  change (∑ g ∈ A.attach, F g.val) = _
  exact Finset.sum_attach _ _

noncomputable section
open Filter
open scoped Topology Classical MatrixGroups

private def sl2BoxCoordinates (g : SL2Z) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((g 0 0, g 0 1), (g 1 0, g 1 1))

private theorem sl2_box_coordinates_injective : Function.Injective sl2BoxCoordinates := by
  intro g h he
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) he
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.2) he
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) he
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.2) he

private def signedSL2CoordinateBox (A B C : ℕ) : Set SL2Z :=
  sl2BoxCoordinates ⁻¹'
    ((Set.Icc (-(A : ℤ)) (A : ℤ) ×ˢ Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
      (Set.Icc (-(C : ℤ)) (C : ℤ) ×ˢ Set.Icc (-(A : ℤ)) (A : ℤ)))

private theorem signed_sl2_coordinate_box_finite (A B C : ℕ) : (signedSL2CoordinateBox A B C).Finite := by
  unfold signedSL2CoordinateBox
  apply Set.Finite.preimage sl2_box_coordinates_injective.injOn
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))

private theorem mem_signed_sl2_coordinate_box_of_radius {D : ℕ} {R : ℝ} (hD : 1 ≤ D) (hR : 0 < R)
    {g : SL2Z} (hU : skewedMatrixHeight R g ≤ (D : ℝ) ^ 2) :
    g ∈ signedSL2CoordinateBox (6 * D) ⌊3 * R * (D : ℝ)⌋₊ ⌊3 * (D : ℝ) / R⌋₊ := by
  obtain ⟨hAD, hB, hC⟩ := typeI_radius_support_entries hR hD g hU
  have hIn (z : ℤ) (A : ℕ) (h : z.natAbs ≤ A) : z ∈ Set.Icc (-(A : ℤ)) (A : ℤ) := by
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  unfold signedSL2CoordinateBox
  rw [Set.mem_preimage]
  exact ⟨⟨hIn _ _ ((Nat.le_add_right _ _).trans hAD), hIn _ _ hB⟩,
    ⟨hIn _ _ hC, hIn _ _ ((Nat.le_add_left _ _).trans hAD)⟩⟩

theorem typeI_identity_reference_tsum_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (Q : Finset ℕ) (D : ℕ) (R : ℝ)
      (hD : 1 ≤ D) (hDx : (D : ℝ) ≤ x) (hQ : Q.card ≤ D)
      (hR₀ : (x ^ (2 : ℕ))⁻¹ ≤ R) (hR₁ : R ≤ x ^ (2 : ℕ))
      (W : (ℕ × SL2Z) → ℝ)
      (hSupp : ∀ p, W p ≠ 0 → skewedMatrixHeight R p.2 ≤ (D : ℝ) ^ 2)
      (hW : ∀ p, W p ≤ (Real.sqrt (1 + skewedMatrixHeight R p.2))⁻¹),
      (∑ q ∈ Q, ∑' g : CongruenceSubgroup.Gamma0 q, W (q, g.val)) ≤
        C * x ^ η * (D * (1 + R) + R⁻¹) := by
  obtain ⟨C, hC, hCount⟩ := typeI_identity_radius_asymptotic hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hCount] with x hx hX
  intro Q D R hD hDx hQ hR₀ hR₁ W hSupp hW
  have hR := (inv_pos.mpr (pow_pos (zero_lt_one.trans hx) 2)).trans_le hR₀
  let F := signed_sl2_coordinate_box_finite (6 * D) ⌊3 * R * (D : ℝ)⌋₊ ⌊3 * (D : ℝ) / R⌋₊
  let G := F.toFinset
  let keep (q : ℕ) (g : SL2Z) : Prop :=
    g ∈ CongruenceSubgroup.Gamma0 q ∧ skewedMatrixHeight R g ≤ (D : ℝ) ^ 2
  let S := (Q ×ˢ G).filter (fun p => keep p.1 p.2)
  have hExact : (∑ q ∈ Q, ∑' g : CongruenceSubgroup.Gamma0 q, W (q, g.val)) = ∑ p ∈ S, W p := by
    simp only [S, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← Finset.sum_filter]
    exact finite_sum_eq_subgroup_tsum (G.filter (keep q))
      (fun g hg => ((Finset.mem_filter.mp hg).2).1) (fun g => W (q, g)) (by
        intro γ hNot
        by_contra hNz
        have hRad := hSupp (q, γ.val) hNz
        have hB := mem_signed_sl2_coordinate_box_of_radius hD hR hRad
        exact hNot (Finset.mem_filter.mpr ⟨F.mem_toFinset.mpr hB, γ.property, hRad⟩))
  have hS (p : ℕ × SL2Z) (hp : p ∈ S) :
      p.1 ∈ Q ∧ (p.1 : ℤ) ∣ p.2 1 0 ∧ skewedMatrixHeight R p.2 ≤ (D : ℝ) ^ 2 := by
    obtain ⟨hpQ, hpK⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp hpQ).1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hpK.1), hpK.2⟩
  rw [hExact]
  exact hX S Q D R hD hDx hQ hR₀ hR₁ hS W (fun p _ => hW p)

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

theorem top_gram_weight_compact_support (W : ℝ × ℝ → ℂ) {M Y : ℝ} (hM : 0 < M)
    (hW : ∀ p, W p ≠ 0 → p.1 ∈ Set.Icc M (2 * M) ∧ |p.2| ≤ Y) :
    HasCompactSupport (fun z : UpperHalfPlane => W (z.im⁻¹, -(z.re / z.im))) := by
  let C : Set (ℝ × ℝ) := Set.Icc (-(Y / M)) (Y / M) ×ˢ Set.Icc ((2 * M)⁻¹) M⁻¹
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hSub : C ⊆ radialCoordinateDomain := by
    intro p hp
    exact (inv_pos.mpr (mul_pos (by norm_num) hM)).trans_le hp.2.1
  have hImage : IsCompact (upperHalfPlaneAt '' C) :=
    hC.image_of_continuousOn (upper_half_plane_at_continuousOn_coordinate.mono hSub)
  let F : UpperHalfPlane → ℂ := fun z => W (z.im⁻¹, -(z.re / z.im))
  have hSupport : Function.support F ⊆ upperHalfPlaneAt '' C := by
    intro z hz
    have hzW : W (z.im⁻¹, -(z.re / z.im)) ≠ 0 := hz
    obtain ⟨ha, hb⟩ := hW _ hzW
    have hY : 0 ≤ Y := (abs_nonneg _).trans hb
    have hLo : (2 * M)⁻¹ ≤ z.im := (inv_le_comm₀ z.im_pos (mul_pos (by norm_num) hM)).mp ha.2
    have hHi : z.im ≤ M⁻¹ := (le_inv_comm₀ hM z.im_pos).mp ha.1
    rw [abs_neg, abs_div, abs_of_pos z.im_pos] at hb
    have hR : |z.re| ≤ Y / M :=
      ((div_le_iff₀ z.im_pos).mp hb).trans
        (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hHi hY)
    exact ⟨upperHalfPlaneXY z, ⟨abs_le.mp hR, hLo, hHi⟩, upper_half_plane_at_coordinates z⟩
  exact hImage.of_isClosed_subset isClosed_closure (closure_minimal hSupport hImage.isClosed)

theorem top_gram_weight_integrable (W : ℝ × ℝ → ℂ) {M Y : ℝ} (hM : 0 < M)
    (hC : Continuous W) (hW : ∀ p, W p ≠ 0 → p.1 ∈ Set.Icc M (2 * M) ∧ |p.2| ≤ Y) :
    Integrable (fun z : UpperHalfPlane => W (z.im⁻¹, -(z.re / z.im))) := by
  have hi : Continuous (fun z : UpperHalfPlane => z.im⁻¹) :=
    UpperHalfPlane.continuous_im.inv₀ (fun z => z.im_pos.ne')
  have hr : Continuous (fun z : UpperHalfPlane => -(z.re / z.im)) :=
    (UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im (fun z => z.im_pos.ne')).neg
  exact (hC.comp (hi.prodMk hr)).integrable_of_hasCompactSupport (top_gram_weight_compact_support W hM hW)

end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

theorem typeI_frame_window_eq_gram (W w : ℝ → ℂ) (Y : ℝ) (g : SL2Z) :
    typeIFrameWindow W w Y (realHeegnerMatrix g) =
      W (gramMatrix g 1 1 : ℝ) * w ((gramMatrix g 0 1 : ℝ) / Y) := by
  let z := realHeegnerMatrix g • UpperHalfPlane.I
  let c := (gramMatrix g 1 1 : ℝ)
  let b := (gramMatrix g 0 1 : ℝ)
  have hc : (realHeegnerMatrix g) 1 0 ^ 2 + (realHeegnerMatrix g) 1 1 ^ 2 = c := by
    have h : g 1 0 ^ 2 + g 1 1 ^ 2 = gramMatrix g 1 1 := by
      simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
    change (g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2 = (gramMatrix g 1 1 : ℝ)
    exact_mod_cast h
  have hb : (realHeegnerMatrix g) 0 0 * (realHeegnerMatrix g) 1 0 +
      (realHeegnerMatrix g) 0 1 * (realHeegnerMatrix g) 1 1 = b := by
    have h : g 0 0 * g 1 0 + g 0 1 * g 1 1 = gramMatrix g 0 1 := by
      simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    change (g 0 0 : ℝ) * (g 1 0 : ℝ) + (g 0 1 : ℝ) * (g 1 1 : ℝ) = (gramMatrix g 0 1 : ℝ)
    exact_mod_cast h
  have hz := sl2_real_mobius_gram_coordinates (realHeegnerMatrix g)
  rw [hc, hb] at hz
  change z.re = b / c ∧ z.im = 1 / c at hz
  have hc₀ : c ≠ 0 := by
    intro h
    have hp := z.im_pos
    rw [hz.2, h, div_zero] at hp
    exact lt_irrefl _ hp
  have hX : z.re / z.im = b := by rw [hz.1, hz.2]; field_simp [hc₀]
  change W (z.im⁻¹) * w ((z.re / z.im) / Y) = _
  rw [hX, hz.2, one_div, inv_inv]

private theorem bottom_gram_horizontal_integral_scales (W w : ℝ → ℂ) {y Y : ℝ}
    (hy : 0 < y) (hY : 0 < Y) :
    (∫ t : ℝ, ((y ^ 2)⁻¹ : ℝ) • (W (y⁻¹) * w ((t / y) / Y))) =
      (Y : ℂ) * (∫ t : ℝ, w t) * (((y⁻¹ : ℝ) : ℂ) * W (y⁻¹)) := by
  have hComp (t : ℝ) : (t / y) / Y = t * (y * Y)⁻¹ := by
    field_simp [hy.ne', hY.ne'] <;> ring
  simp_rw [hComp, Complex.real_smul, ← mul_assoc]
  rw [integral_const_mul,
    Measure.integral_comp_inv_mul_right, abs_of_pos (mul_pos hy hY), Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne'] <;> ring

theorem typeI_frame_window_haar_scales (W w : ℝ → ℂ) {Y : ℝ} (hY : 0 < Y)
    (hInt : Integrable (typeIHalfPlaneWindow W w Y)) :
    (∫ g : RealSL2, typeIFrameWindow W w Y g ∂realSL2FrameHaar) =
      (Y : ℂ) * (∫ t : ℝ, w t) * ∫ y : ℝ in Set.Ioi 0, (((y⁻¹ : ℝ) : ℂ) * W (y⁻¹)) := by
  let F := typeIHalfPlaneWindow W w Y
  let J (p : ℝ × ℝ) := W (p.2⁻¹) * w ((p.1 / p.2) / Y)
  have hPre : upperHalfPlaneXY ⁻¹' ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) = Set.univ := by
    ext z
    exact iff_of_true ⟨Set.mem_univ _, z.im_pos⟩ (Set.mem_univ _)
  have hMP := measurePreserving_upperHalfPlane_strip_coordinates
    (I := (Set.univ : Set ℝ)) MeasurableSet.univ (a := 0) le_rfl
  rw [hPre, Measure.restrict_univ, Measure.restrict_univ] at hMP
  have hComp : Integrable (J ∘ upperHalfPlaneXY) (volume : Measure UpperHalfPlane) := hInt
  have hJ : Integrable J ((volume : Measure ℝ).prod (cuspHeightMeasure 0)) :=
    (hMP.integrable_comp_emb measurableEmbedding_upperHalfPlaneXY).mp hComp
  letI : SFinite (cuspHeightMeasure 0) := by unfold cuspHeightMeasure; infer_instance
  have hD : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 2)⁻¹) :=
    ((measurable_id.pow_const 2).inv).ennreal_ofReal
  calc
    _ = ∫ z : UpperHalfPlane, F z := frame_base_integral hInt
    _ = ∫ p, J p ∂(volume : Measure ℝ).prod (cuspHeightMeasure 0) :=
      hMP.integral_comp measurableEmbedding_upperHalfPlaneXY J
    _ = ∫ y, (∫ t : ℝ, J (t, y)) ∂cuspHeightMeasure 0 := integral_prod_symm J hJ
    _ = _ := by
      unfold cuspHeightMeasure
      rw [integral_withDensity_eq_integral_toReal_smul hD (.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg y)), ← integral_smul]
      exact bottom_gram_horizontal_integral_scales W w hy hY

end

noncomputable section
open Filter MeasureTheory Set
open scoped SchwartzMap Topology ContDiff

private def typeILogModulusWeight (r P : ℝ) (t : ℝ) : ℂ :=
  (LpfBaselineRootPhases.smoothModulusWeight r (t / P) : ℂ) * (Real.log t : ℂ)

private theorem typeI_log_modulus_weight_support {r P : ℝ} (hr : 1 < r)
    (hr₂ : r ^ 2 ≤ 2) (hP : 0 < P) {t : ℝ} (ht : typeILogModulusWeight r P t ≠ 0) :
    P < t ∧ t ≤ 2 * P := by
  have hBase : LpfBaselineRootPhases.smoothModulusWeight r (t / P) ≠ 0 := by
    intro h
    exact ht (by simp [typeILogModulusWeight, h])
  have htRatio : t / P ∈ Set.Ioo (1 : ℝ) (r ^ 2) := by
    by_contra h
    exact hBase ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _ h)
  exact ⟨(one_lt_div hP).mp htRatio.1, (div_le_iff₀ hP).mp (htRatio.2.le.trans hr₂)⟩

theorem typeI_log_window_properties {r P Y : ℝ} (hr : 1 < r)
    (hr₂ : r ^ 2 ≤ 2) (hP : 0 < P) (hY : 0 < Y) (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1 : ℝ) 2) :
    let W := typeILogModulusWeight r P
    let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
    let S := Finset.Icc (0 : ℤ) (⌊2 * Y⌋ : ℤ)
    Integrable (typeIHalfPlaneWindow W w Y) ∧
      (∀ q : ℕ, q ∉ Q → W (q : ℝ) = 0) ∧
      (∀ n : ℤ, n ∉ S → w ((n : ℝ) / Y) = 0) := by
  intro W Q S
  let ψ (t : ℝ) : ℂ := LpfBaselineRootPhases.smoothModulusWeight r (t / P)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp
    ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).1.comp (contDiff_id.div_const P))
  have hψ' : Function.support ψ ⊆ Set.Icc P (2 * P) := by
    intro t ht
    have hBase : LpfBaselineRootPhases.smoothModulusWeight r (t / P) ≠ 0 :=
      fun h => ht (by simp [ψ, h])
    have hR : t / P ∈ Set.Ioo (1 : ℝ) (r ^ 2) := by
      by_contra h
      exact hBase ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _ h)
    exact ⟨(one_le_div hP).mp hR.1.le, (div_le_iff₀ hP).mp (hR.2.le.trans hr₂)⟩
  have hW : Continuous W := (LpfBaselineRootPhases.log_scaled_modulus_weight_properties hψ hP hψ').1.continuous
  have hOb (t : ℝ) (ht : w (t / Y) ≠ 0) : Y ≤ t ∧ t ≤ 2 * Y := by
    have h := hw (Function.mem_support.mpr ht)
    exact ⟨(one_le_div hY).mp h.1, (div_le_iff₀ hY).mp h.2⟩
  let G (p : ℝ × ℝ) := W p.1 * w (-p.2 / Y)
  have hGC : Continuous G := (hW.comp continuous_fst).mul
    (w.continuous.comp (continuous_snd.neg.div_const Y))
  have hGS (p : ℝ × ℝ) (hp : G p ≠ 0) : p.1 ∈ Set.Icc P (2 * P) ∧ |p.2| ≤ 2 * Y := by
    have hLeft : W p.1 ≠ 0 := fun h => hp (by simp [G, h])
    have hRight : w (-p.2 / Y) ≠ 0 := fun h => hp (by simp [G, h])
    have hTop := typeI_log_modulus_weight_support hr hr₂ hP hLeft
    have hBot := hOb (-p.2) hRight
    refine ⟨⟨hTop.1.le, hTop.2⟩, ?_⟩
    rw [← abs_neg p.2, abs_of_pos (hY.trans_le hBot.1)]
    exact hBot.2
  have hI := top_gram_weight_integrable G hP hGC hGS
  refine ⟨?_, ?_, ?_⟩
  · change Integrable (fun z : UpperHalfPlane => W (z.im⁻¹) * w ((z.re / z.im) / Y))
    simpa only [G, neg_neg] using hI
  · intro q hq
    by_contra h
    have hh := typeI_log_modulus_weight_support hr hr₂ hP h
    exact hq (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hP.le).mpr hh.1,
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * P)).mpr hh.2⟩)
  · intro n hn
    by_contra h
    have hh := hOb (n : ℝ) h
    exact hn (Finset.mem_Icc.mpr
      ⟨by exact_mod_cast hY.le.trans hh.1, Int.le_floor.mpr hh.2⟩)

end

noncomputable section
open MeasureTheory Set
open scoped Classical MatrixGroups SchwartzMap

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem gram_root_coset_mem_iff {d : ℕ} (r : Fin d) (L : Finset SL2Z)
    (γ : CongruenceSubgroup.Gamma0 d) :
    γ.val ∈ gramRootCosetMatrices r L ↔ γ.val * rootLowerTranslation r ∈ L := by
  have he : lowerTranslation (-(r.val : ℤ)) = (rootLowerTranslation r)⁻¹ :=
    (root_lower_translation_inv r).symm
  rw [gramRootCosetMatrices, Finset.mem_map]
  constructor
  · rintro ⟨g, hg, heq⟩
    have hg' : g * lowerTranslation (-(r.val : ℤ)) = γ.val := heq
    have h := congrArg (· * rootLowerTranslation r) hg'
    rw [he, inv_mul_cancel_right] at h
    exact h ▸ (Finset.mem_filter.mp hg).1
  · intro hg
    refine ⟨γ.val * rootLowerTranslation r, Finset.mem_filter.mpr ⟨hg, ?_⟩, ?_⟩
    · rw [he, mul_inv_cancel_right]
      exact γ.property
    · change (γ.val * rootLowerTranslation r) * lowerTranslation (-(r.val : ℤ)) = γ.val
      rw [he, mul_inv_cancel_right]

private theorem bottom_gram_of_root_translation_dvd {d : ℕ} {r : Fin d}
    (hr : r ∈ LpfBaselineRootPhases.quadraticRoots d) (γ : CongruenceSubgroup.Gamma0 d) :
    (d : ℤ) ∣ gramMatrix (γ.val * rootLowerTranslation r) 1 1 := by
  apply (gram_bottom_dvd_iff γ.property).mpr
  have h := (Finset.mem_filter.mp hr).2
  have hG : gramMatrix (rootLowerTranslation r) 1 1 = (r.val : ℤ) ^ 2 + 1 := by
    simp [rootLowerTranslation, gramMatrix, lowerTranslation, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  rw [hG]
  exact h

theorem typeI_single_window_automorphic_sum {d : ℕ} (hd : 0 < d) (T : Finset ℕ)
    (hT : ∀ q ∈ T, 0 < q ∧ d ∣ q) (S : Finset ℤ) (W : ℝ → ℂ) (w : 𝓢(ℝ, ℂ)) (Y : ℝ)
    (h0 : w 0 = 0) (hS : ∀ n ∉ S, w ((n : ℝ) / Y) = 0)
    (hW : ∀ q : ℕ, 0 < q → d ∣ q → q ∉ T → W (q : ℝ) = 0) :
    4 * (∑ q ∈ T, W (q : ℝ) * LpfBaselineRootPhases.smoothedCount w Y q) =
      ∑ r ∈ LpfBaselineRootPhases.quadraticRoots d,
        ∑' γ : CongruenceSubgroup.Gamma0 d,
          typeIFrameWindow W w Y (realHeegnerMatrix (γ.val * rootLowerTranslation r)) := by
  obtain ⟨L, hL, hSum⟩ := typeI_weighted_reference_gram_sum hd T hT S Y 0 1 w W
    (fun n hn => ⟨hS n hn, by rw [div_zero, h0]⟩)
  simp only [div_zero, Complex.ofReal_zero, zero_mul, sub_zero, div_one] at hSum
  refine hSum.trans ?_
  apply Finset.sum_congr rfl
  intro r hr
  let R := rootLowerTranslation r
  let F (g : SL2Z) := typeIFrameWindow W w Y (realHeegnerMatrix (g * R))
  have hZero (γ : CongruenceSubgroup.Gamma0 d) (hγ : γ.val ∉ gramRootCosetMatrices r L) : F γ.val = 0 := by
    let t := γ.val * R
    let q := (gramMatrix t 1 1).toNat
    let n := gramMatrix t 0 1
    have hqZ : (q : ℤ) = gramMatrix t 1 1 := Int.toNat_of_nonneg (gram_bottom_pos t).le
    have hqI : (0 : ℤ) < (q : ℤ) := by rw [hqZ]; exact gram_bottom_pos t
    have hq : 0 < q := by exact_mod_cast hqI
    have hdq : d ∣ q := by
      have h := bottom_gram_of_root_translation_dvd hr γ
      change (d : ℤ) ∣ gramMatrix t 1 1 at h
      have h' : (d : ℤ) ∣ (q : ℤ) := by rwa [hqZ]
      exact_mod_cast h'
    have hDet : gramMatrix t 0 0 * (q : ℤ) - n ^ 2 = 1 := by
      rw [hqZ]
      simpa only [n, Matrix.det_fin_two, gram_symmetric_entry, ← pow_two] using gram_det_one t
    have hn : (q : ℤ) ∣ n ^ 2 + 1 := ⟨gramMatrix t 0 0, by
      rw [mul_comm (q : ℤ)]
      linarith only [hDet]⟩
    have hG : t ∉ L := fun h => hγ ((gram_root_coset_mem_iff r L γ).mpr h)
    have hCut : ¬(q ∈ T ∧ n ∈ S) := by
      rintro ⟨hqT, hnS⟩
      apply hG
      apply (hL t).mpr
      refine ⟨(q, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqT, hnS⟩, hn⟩, ?_⟩
      exact Prod.ext hqZ rfl
    have hqR : (q : ℝ) = (gramMatrix t 1 1 : ℝ) := by exact_mod_cast hqZ
    change typeIFrameWindow W w Y (realHeegnerMatrix t) = 0
    rw [typeI_frame_window_eq_gram, ← hqR]
    by_cases hqT : q ∈ T
    · rw [hS n (fun hnS => hCut ⟨hqT, hnS⟩), mul_zero]
    · rw [hW q hq hdq hqT, zero_mul]
  have hR : (lowerTranslation (-(r.val : ℤ)))⁻¹ = R := by
    rw [← root_lower_translation_inv r, inv_inv]
  simp_rw [hR]
  change (∑ g ∈ gramRootCosetMatrices r L, W (gramMatrix (g * R) 1 1 : ℝ) *
    w ((gramMatrix (g * R) 0 1 : ℝ) / Y)) = ∑' γ : CongruenceSubgroup.Gamma0 d, F γ.val
  rw [finite_sum_eq_subgroup_tsum (gramRootCosetMatrices r L) (fun _ => gram_root_coset_matrices_mem r L) F hZero]
  apply Finset.sum_congr rfl
  intro g _
  exact (typeI_frame_window_eq_gram W w Y (g * R)).symm

private def typeIFrameHaarCoefficient (W w : ℝ → ℂ) (V : ℝ) (d : ℕ) : ℂ :=
  ((LpfBaselineRootPhases.quadraticRoots d).card : ℂ) / (4 * (V : ℂ)) *
    ((∫ t : ℝ, w t) * ∫ y : ℝ in Set.Ioi 0, (((y⁻¹ : ℝ) : ℂ) * W (y⁻¹)))

theorem typeI_base_point_kernel_eq_centered_frame_sum {d : ℕ} (hd : 0 < d) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (S : Finset ℤ) (W : ℝ → ℂ) (w : 𝓢(ℝ, ℂ)) {Y V : ℝ}
    (hY : 0 < Y) (hV : 0 < V) (hI : Integrable (typeIHalfPlaneWindow W w Y))
    (h0 : w 0 = 0) (hS : ∀ n ∉ S, w ((n : ℝ) / Y) = 0)
    (hW : ∀ q : ℕ, 0 < q → q ∉ Q → W (q : ℝ) = 0) :
    4 * LpfBaselineRootPhases.typeIBasePointKernel Q (fun q => W (q : ℝ))
      (typeIFrameHaarCoefficient W w V) w Y d =
      ∑ r ∈ LpfBaselineRootPhases.quadraticRoots d,
        ((∑' γ : CongruenceSubgroup.Gamma0 d,
            typeIFrameWindow W w Y (realHeegnerMatrix (γ.val * rootLowerTranslation r))) -
          (∫ g : RealSL2, typeIFrameWindow W w Y g ∂realSL2FrameHaar) / (V : ℂ)) := by
  let T := Q.filter (fun q => d ∣ q)
  have hT (q : ℕ) (hq : q ∈ T) : 0 < q ∧ d ∣ q :=
    ⟨hQ _ (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hW' (q : ℕ) (hq : 0 < q) (hdq : d ∣ q) (hNot : q ∉ T) : W (q : ℝ) = 0 :=
    hW q hq (fun h => hNot (Finset.mem_filter.mpr ⟨h, hdq⟩))
  have hRaw := typeI_single_window_automorphic_sum hd T hT S W w Y h0 hS hW'
  unfold LpfBaselineRootPhases.typeIBasePointKernel typeIFrameHaarCoefficient
  rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hRaw,
    typeI_frame_window_haar_scales W w hY hI]
  change 4 * (∑ q ∈ T, W (q : ℝ) * LpfBaselineRootPhases.smoothedCount w Y q) - _ = _
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne'] <;> ring

end

noncomputable section
open MeasureTheory Set Filter LpfBaselineRootPhases
open scoped MatrixGroups Topology ContDiff SchwartzMap ComplexConjugate

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem typeI_frame_unskew_periodization (q : ℕ) {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P)
    (r : ℝ) (w : 𝓢(ℝ, ℂ)) (g : RealSL2) :
    let D := diagonalSkewFrame (Y / P) (div_pos hY hP)
    let W := typeIFrameWindow (typeIActualLogWeight r P) w Y
    centeredFrameTestKernel q (fun z => W (D * z)) (D, g) =
      (∑' γ : CongruenceSubgroup.Gamma0 q, W (gamma0RealMatrix q γ * g)) -
        (∫ z, W z ∂realSL2FrameHaar) / ((realSL2FrameHaar (gamma0FrameDomain q)).toReal : ℂ) := by
  intro D W
  unfold centeredFrameTestKernel centeredAutomorphicKernel
  dsimp only
  simp only [← mul_assoc, mul_inv_cancel, one_mul, integral_mul_left_eq_self]

end

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open LpfBaselineRootPhases LpfBaselineDensity
open scoped MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem gamma0_frame_covolume_pos (q : ℕ) [NeZero q] :
    0 < (realSL2FrameHaar (gamma0FrameDomain q)).toReal := by
  letI := gamma0_frame_action q
  letI : SMulInvariantMeasure (CongruenceSubgroup.Gamma0 q) RealSL2 realSL2FrameHaar :=
    ⟨fun g _ h =>
      (measurePreserving_mul_left realSL2FrameHaar (gamma0RealMatrix q g)).measure_preimage h.nullMeasurableSet⟩
  obtain ⟨hD,hFin⟩ := gamma0_frame_fundamental_domain q
  exact ENNReal.toReal_pos
    (IsFundamentalDomain.measure_ne_zero (by exact NeZero.ne realSL2FrameHaar) hD) hFin.ne

private def typeISieveHaarMass (r P : ℝ) (w : 𝓢(ℝ, ℂ)) (q : ℕ) : ℂ :=
  typeIFrameHaarCoefficient (typeIActualLogWeight r P) w
    (realSL2FrameHaar (gamma0FrameDomain q)).toReal q

private theorem typei_base_point_sieve_haar_eq (Q : Finset ℕ) (r P Y : ℝ) (w : 𝓢(ℝ, ℂ)) (q : ℕ) :
    typeIBasePointKernel Q (fun p : ℕ => typeIActualLogWeight r P (p : ℝ)) (typeISieveHaarMass r P w) w Y q =
      typeIBasePointKernel Q (fun p : ℕ => typeIActualLogWeight r P (p : ℝ))
        (typeIFrameHaarCoefficient (typeIActualLogWeight r P) w (realSL2FrameHaar (gamma0FrameDomain q)).toReal) w Y q := rfl

private def typeIActualArithmeticKernel (r P Y : ℝ) (w : 𝓢(ℝ, ℂ)) (q : ℕ) : ℂ :=
  4 * typeIBasePointKernel (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊) (typeISieveModulusWeight r P) (typeISieveHaarMass r P w) w Y q

private def typeIActualRawKernelPoint (r P Y : ℝ) (w : 𝓢(ℝ, ℂ)) (q : ℕ) (p : Fin q) : ℂ :=
  let V : ℝ := (realSL2FrameHaar (gamma0FrameDomain q)).toReal
  let W := typeIFrameWindow (typeIActualLogWeight r P) w Y
  (∑' γ : CongruenceSubgroup.Gamma0 q, W (realHeegnerMatrix (γ.val * rootLowerTranslation p))) -
    (∫ g : RealSL2, W g ∂realSL2FrameHaar) / (V : ℂ)

set_option maxHeartbeats 1200000 in
private theorem typei_actual_raw_kernel_identification {r P Y : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hP : 0 < P) (hY : 0 < Y) (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2)
    (q : ℕ) [NeZero q] :
    typeIActualArithmeticKernel r P Y w q = ∑ p ∈ quadraticRoots q, typeIActualRawKernelPoint r P Y w q p := by
  let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  let V : ℝ := (realSL2FrameHaar (gamma0FrameDomain q)).toReal
  have hWeights : typeISieveModulusWeight r P = fun p : ℕ => typeIActualLogWeight r P (p : ℝ) := by
    funext p
    exact Complex.ofReal_mul _ _
  have h₁ : typeIActualArithmeticKernel r P Y w q =
      4 * typeIBasePointKernel Q (fun p : ℕ => typeIActualLogWeight r P (p : ℝ))
        (typeIFrameHaarCoefficient (typeIActualLogWeight r P) w V) w Y q := by
    unfold typeIActualArithmeticKernel
    exact congrArg (fun a : ℂ => 4 * a)
      ((congrArg (fun f : ℕ → ℂ => typeIBasePointKernel Q f (typeISieveHaarMass r P w) w Y q) hWeights).trans
        (typei_base_point_sieve_haar_eq Q r P Y w q))
  refine h₁.trans ?_
  obtain ⟨hI,hQ,hS⟩ := typeI_log_window_properties hr hr₂ hP hY w hw
  have hw₀ : w 0 = 0 := by
    by_contra h
    have h' := (hw h).1
    norm_num at h'
  exact typeI_base_point_kernel_eq_centered_frame_sum (d := q) (V := V) (NeZero.pos q) Q
    (fun p hp => (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp).1)
    (Finset.Icc 0 ⌊2 * Y⌋) (typeIActualLogWeight r P) w hY (gamma0_frame_covolume_pos q) hI hw₀ hS
    (fun p _ hp => hQ p hp)

set_option maxHeartbeats 1200000 in
private theorem typei_actual_raw_kernel_point_periodization (q : ℕ) {P Y : ℝ}
    (hP : 0 < P) (hY : 0 < Y) (r : ℝ) (w : 𝓢(ℝ, ℂ)) (p : Fin q) :
    let D := diagonalSkewFrame (Y / P) (div_pos hY hP)
    let W := typeIFrameWindow (typeIActualLogWeight r P) w Y
    typeIActualRawKernelPoint r P Y w q p =
      centeredFrameTestKernel q (fun g => W (D * g)) (D, realHeegnerMatrix (rootLowerTranslation p)) := by
  intro D W
  let V : ℝ := (realSL2FrameHaar (gamma0FrameDomain q)).toReal
  let H : ℂ := (∫ g : RealSL2, W g ∂realSL2FrameHaar) / (V : ℂ)
  have hSum : (∑' γ : CongruenceSubgroup.Gamma0 q, W (realHeegnerMatrix (γ.val * rootLowerTranslation p))) =
      ∑' γ : CongruenceSubgroup.Gamma0 q, W (gamma0RealMatrix q γ * realHeegnerMatrix (rootLowerTranslation p)) := by
    refine tsum_congr fun γ => ?_
    exact congrArg W (map_mul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ.val (rootLowerTranslation p))
  exact (congrArg (fun z : ℂ => z - H) hSum).trans
    (typeI_frame_unskew_periodization q hY hP r w (realHeegnerMatrix (rootLowerTranslation p))).symm

private theorem typei_actual_kernel_identification {r P Y : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hP : 0 < P) (hY : 0 < Y) (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2)
    (q : ℕ) [NeZero q] :
    let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
    let D := diagonalSkewFrame (Y / P) (div_pos hY hP)
    let W := typeIFrameWindow (typeIActualLogWeight r P) w Y
    (4 : ℂ) * typeIBasePointKernel Q (typeISieveModulusWeight r P) (typeISieveHaarMass r P w) w Y q =
      ∑ p ∈ quadraticRoots q, centeredFrameTestKernel q (fun g => W (D * g))
        (D, realHeegnerMatrix (rootLowerTranslation p)) := by
  exact (typei_actual_raw_kernel_identification hr hr₂ hP hY w hw q).trans
    (Finset.sum_congr rfl (fun p _ => typei_actual_raw_kernel_point_periodization q hP hY r w p))

private theorem typei_log_loss_two_windows {ε : ℝ} (hε : 0 < ε) {x P Y : ℝ}
    (hx : 1 ≤ x) (hP : 1 ≤ P) (hY : 1 ≤ Y) (hPx : P ≤ x ^ (3 : ℕ)) (hYx : Y ≤ x ^ (3 : ℕ)) :
    let C := 1 + 3 / ε
    (1 + Real.log P) * (1 + Real.log Y) ≤ C ^ 2 * x ^ (2 * ε) := by
  intro C
  have hx₀ := zero_lt_one.trans_le hx
  have hp := Real.log_le_log (zero_lt_one.trans_le hP) hPx
  have hy := Real.log_le_log (zero_lt_one.trans_le hY) hYx
  rw [Real.log_pow] at hp hy
  simp only [Nat.cast_ofNat] at hp hy
  have hlog := Real.log_le_rpow_div hx₀.le hε
  have hOne := Real.one_le_rpow hx hε.le
  have hxPow := Real.rpow_nonneg hx₀.le ε
  have H : 1 + 3 * Real.log x ≤ C * x ^ ε := by
    change _ ≤ (1 + 3 / ε) * x ^ ε
    nlinarith only [hOne,hlog,show (3 / ε) * x ^ ε = 3 * (x ^ ε / ε) by ring]
  calc
    _ ≤ (C * x ^ ε) * (C * x ^ ε) := mul_le_mul (by linarith only [hp,H]) (by linarith only [hy,H])
      (by linarith only [Real.log_nonneg hY]) (by dsimp only [C]; positivity)
    _ = _ := by
      rw [show (2 : ℝ) * ε = ε + ε by ring, Real.rpow_add hx₀]
      ring

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups
local instance : IsIsometricSMul effectiveModularGroup UpperHalfPlane := effective_modular_isometric_smul
local instance : ContinuousConstSMul effectiveModularGroup UpperHalfPlane := effective_modular_continuous_const_smul
local instance (q : ℕ) : ContinuousConstSMul (effectiveGamma0 q) UpperHalfPlane := effective_gamma0_continuous_const_smul q
local instance : ProperlyDiscontinuousSMul effectiveModularGroup UpperHalfPlane := effective_modular_properly_discontinuous
local instance (q : ℕ) : ProperlyDiscontinuousSMul (effectiveGamma0 q) UpperHalfPlane := effective_gamma0_properly_discontinuous q

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

local instance : IsIsometricSMul effectiveModularGroup UpperHalfPlane := effective_modular_isometric_smul
local instance : ContinuousConstSMul effectiveModularGroup UpperHalfPlane := effective_modular_continuous_const_smul
local instance (q : ℕ) : ContinuousConstSMul (effectiveGamma0 q) UpperHalfPlane := effective_gamma0_continuous_const_smul q
local instance : ProperlyDiscontinuousSMul effectiveModularGroup UpperHalfPlane := effective_modular_properly_discontinuous
local instance (q : ℕ) : ProperlyDiscontinuousSMul (effectiveGamma0 q) UpperHalfPlane := effective_gamma0_properly_discontinuous q

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

local instance : IsIsometricSMul effectiveModularGroup UpperHalfPlane := effective_modular_isometric_smul
local instance : ContinuousConstSMul effectiveModularGroup UpperHalfPlane := effective_modular_continuous_const_smul
local instance (q : ℕ) : ContinuousConstSMul (effectiveGamma0 q) UpperHalfPlane := effective_gamma0_continuous_const_smul q
local instance : ProperlyDiscontinuousSMul effectiveModularGroup UpperHalfPlane := effective_modular_properly_discontinuous
local instance (q : ℕ) : ProperlyDiscontinuousSMul (effectiveGamma0 q) UpperHalfPlane := effective_gamma0_properly_discontinuous q

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set InnerProductSpace
open scoped MatrixGroups Topology InnerProductSpace InnerProduct ComplexConjugate ComplexOrder

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem dyadic_smooth_envelope_scalar {R : ℝ} (g : RealSL2) :
    let C := (∑' i, angularReferenceWeight i) * (14 * Real.pi * Real.sqrt 360)
    dyadicReferenceSmoothEnvelope R g ≤ C * (Real.sqrt (1 + frameRadialInvariant g))⁻¹ := by
  intro C
  let u := frameRadialInvariant g
  have hu : 0 ≤ u := hyperbolic_pair_invariant_nonneg _ _
  have hc : 0 ≤ ∑' i, angularReferenceWeight i := tsum_nonneg (fun i => sq_nonneg _)
  change (∑' i, angularReferenceWeight i) *
    (14 * Real.pi * Real.sqrt (360 / (1 + u))) * Real.smoothTransition (2 - u / (720 * R ^ 2)) ≤ _
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 360)]
  refine (mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)).trans_eq ?_
  dsimp only [C]
  rw [div_eq_mul_inv]
  ring

private theorem dyadic_smooth_envelope_zero_of_large {R : ℝ} (hR : 1 ≤ R)
    {g : RealSL2} (h : 1440 * R ^ 2 ≤ frameRadialInvariant g) :
    dyadicReferenceSmoothEnvelope R g = 0 := by
  have hD : 0 < 720 * R ^ 2 := by positivity
  have hC : 2 ≤ frameRadialInvariant g / (720 * R ^ 2) := (le_div_iff₀ hD).mpr (by linarith only [h])
  simp only [dyadicReferenceSmoothEnvelope, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hC), mul_zero]

end

open Set
open scoped Topology

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open Filter MeasureTheory Set LpfBaselineRootPhases LpfBaselineDensity
open scoped MatrixGroups Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private def dyadicEnvelopeCoefficient : ℝ :=
  1 + (∑' i, angularReferenceWeight i) * (14 * Real.pi * Real.sqrt 360)

private theorem dyadic_envelope_coefficient_pos : 0 < dyadicEnvelopeCoefficient := by
  have h : 0 ≤ ∑' i, angularReferenceWeight i := tsum_nonneg (fun i => sq_nonneg _)
  unfold dyadicEnvelopeCoefficient
  positivity

private theorem dyadic_envelope_div_coefficient_le {R : ℝ} (g : RealSL2) :
    dyadicReferenceSmoothEnvelope R g / dyadicEnvelopeCoefficient ≤ (Real.sqrt (1 + frameRadialInvariant g))⁻¹ := by
  let L := (∑' i, angularReferenceWeight i) * (14 * Real.pi * Real.sqrt 360)
  let K := (Real.sqrt (1 + frameRadialInvariant g))⁻¹
  have hL : L ≤ dyadicEnvelopeCoefficient := by dsimp only [L, dyadicEnvelopeCoefficient]; linarith
  exact (div_le_iff₀ dyadic_envelope_coefficient_pos).mpr
    ((dyadic_smooth_envelope_scalar (R := R) g).trans
      ((mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ K)).trans_eq (mul_comm _ _)))

private theorem frame_radial_real_heegner (g : SL2Z) :
    frameRadialInvariant (realHeegnerMatrix g) =
      detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 := by
  unfold frameRadialInvariant
  rw [hyperbolic_pair_invariant_swap, heegner_frame_distance_eq]

private theorem frame_radial_real_skew {r : ℝ} (hr : 0 < r) (g : SL2Z) :
    let D := diagonalSkewFrame r hr
    frameRadialInvariant (D⁻¹ * realHeegnerMatrix g * D) = skewedMatrixHeight r g := by
  intro D
  unfold frameRadialInvariant
  rw [hyperbolic_pair_invariant_swap]
  exact sl2_conjugated_radius_eq_skew_entries hr (realHeegnerMatrix g)

private theorem periodized_reference_envelope_eq_sum (q : ℕ) {R : ℝ} (x y : RealSL2) :
    periodizedReferenceEnvelope q R (x, y) =
      ∑' γ : CongruenceSubgroup.Gamma0 q, dyadicReferenceSmoothEnvelope R (x⁻¹ * gamma0RealMatrix q γ * y) := by
  simp only [periodizedReferenceEnvelope, centeredAutomorphicKernel, sub_zero, ← Complex.ofReal_tsum,
    Complex.ofReal_re]

private theorem finite_point_reference_energy_nonnegative {ι : Type*} (q : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (I : Finset ι) (x : ι → RealSL2) (a : ι → ℂ) : 0 ≤ finitePointReferenceEnergy q R I x a := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ ‖a i‖ * ‖a j‖ * periodizedReferenceEnvelope q R (x i, x j)
  rw [periodized_reference_envelope_eq_sum]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (tsum_nonneg fun γ => (dyadic_reference_smooth_envelope_properties hR).2.2 _ |>.1)

private theorem finite_root_reference_eq_level_energy (q : ℕ) (R : ℝ) :
    finitePointReferenceEnergy q R (quadraticRoots q) (fun r => realHeegnerMatrix (rootLowerTranslation r)) (fun _ => 1) =
      rootLevelKernelEnergy q (fun g => dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g)) := by
  unfold finitePointReferenceEnergy rootLevelKernelEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_one, one_mul, one_mul, periodized_reference_envelope_eq_sum]
  apply tsum_congr
  intro γ
  simp only [realHeegnerMatrix, gamma0RealMatrix, MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_inv]

private theorem finite_root_reference_normalized_support {R : ℝ} (hR : 1 ≤ R) {Z : ℕ}
    (hZ : 1440 * R ^ 2 ≤ (Z : ℝ)) :
    let W (g : SL2Z) := dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g) / dyadicEnvelopeCoefficient
    ∃ A : Finset SL2Z, (∀ g ∉ A, W g = 0) ∧ ∀ g ∈ A,
      0 ≤ W g ∧ W g ≤ heegnerDetOneKernel (heegnerGramParameters g).1 (heegnerGramParameters g).2 ∧
        detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 ≤ (Z : ℝ) := by
  classical
  intro W
  have hEq (g : SL2Z) : W g ≠ 0 →
      frameRadialInvariant (realHeegnerMatrix g) ≤ (Z : ℝ) := by
    intro hz
    by_contra! h
    exact hz (by dsimp only [W]; rw [dyadic_smooth_envelope_zero_of_large hR (hZ.trans h.le), zero_div])
  let S := {g : SL2Z | frameRadialInvariant (realHeegnerMatrix g) ≤ (Z : ℝ)}
  have hEmb : Topology.IsClosedEmbedding realHeegnerMatrix := Int.isClosedEmbedding_coe_real.specialLinearGroup_map
  have hCS : IsCompact S := hEmb.isCompact_preimage (isCompact_sl2_radial_support (by positivity : (0 : ℝ) ≤ Z))
  refine ⟨hCS.finite_of_discrete.toFinset, fun g hg => ?_, fun g hg => ?_⟩
  · by_contra hn
    exact hg (hCS.finite_of_discrete.mem_toFinset.mpr (hEq g hn))
  · have h : g ∈ S := hCS.finite_of_discrete.mem_toFinset.mp hg
    have h₀ := (dyadic_reference_smooth_envelope_properties hR).2.2 (realHeegnerMatrix g) |>.1
    have hB := dyadic_envelope_div_coefficient_le (R := R) (realHeegnerMatrix g)
    unfold frameRadialInvariant at hB
    rw [hyperbolic_pair_invariant_swap, heegner_frame_envelope_eq] at hB
    exact ⟨div_nonneg h₀ dyadic_envelope_coefficient_pos.le, hB, (frame_radial_real_heegner g) ▸ h⟩

private theorem finite_root_reference_normalized_energy (q : ℕ) (R : ℝ) :
    finitePointReferenceEnergy q R (quadraticRoots q) (fun r => realHeegnerMatrix (rootLowerTranslation r)) (fun _ => 1) =
      dyadicEnvelopeCoefficient *
        rootLevelKernelEnergy q (fun g => dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g) / dyadicEnvelopeCoefficient) := by
  rw [finite_root_reference_eq_level_energy]
  unfold rootLevelKernelEnergy
  simp only [Finset.mul_sum, ← tsum_mul_left]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply tsum_congr
  intro γ
  field_simp [dyadic_envelope_coefficient_pos.ne']

theorem typei_reference_identity_uniform_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (D : ℕ) (hD : 1 ≤ D) (hDx : (40 : ℝ) * D ≤ x)
      (Q : Finset ℕ) (hQ : Q.card ≤ D) (r : ℝ) (hr : 0 < r),
      (x ^ (2 : ℕ))⁻¹ ≤ r → r ≤ x ^ (2 : ℕ) →
      (∑ q ∈ Q, finitePointReferenceEnergy q D ({()} : Finset Unit)
        (fun _ => diagonalSkewFrame r hr) (fun _ => 1)) ≤
        C * x ^ ε * ((D : ℝ) * (1 + r) + r⁻¹) := by
  obtain ⟨C, hC, hCount⟩ := typeI_identity_reference_tsum_asymptotic hε
  have hK := dyadic_envelope_coefficient_pos
  refine ⟨40 * C * dyadicEnvelopeCoefficient, by positivity, ?_⟩
  filter_upwards [hCount, eventually_gt_atTop (1 : ℝ)] with x hxCount hx D hD hDx Q hQ r hr hr₀ hr₁
  let d := diagonalSkewFrame r hr
  let W (p : ℕ × SL2Z) := dyadicReferenceSmoothEnvelope D (d⁻¹ * realHeegnerMatrix p.2 * d) / dyadicEnvelopeCoefficient
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hSupp (p : ℕ × SL2Z) (hp : W p ≠ 0) : skewedMatrixHeight r p.2 ≤ ((40 * D : ℕ) : ℝ) ^ 2 := by
    by_contra! h
    have h' : 1440 * (D : ℝ) ^ 2 ≤ frameRadialInvariant (d⁻¹ * realHeegnerMatrix p.2 * d) := by
      rw [frame_radial_real_skew hr]
      push_cast at h
      nlinarith only [h, sq_nonneg (D : ℝ)]
    exact hp (by dsimp only [W]; rw [dyadic_smooth_envelope_zero_of_large hD₁ h', zero_div])
  have hW (p : ℕ × SL2Z) :
      W p ≤ (Real.sqrt (1 + skewedMatrixHeight r p.2))⁻¹ := by
    have h := dyadic_envelope_div_coefficient_le (R := D) (d⁻¹ * realHeegnerMatrix p.2 * d)
    rwa [frame_radial_real_skew hr] at h
  have hDx' : ((40 * D : ℕ) : ℝ) ≤ x := by push_cast; exact hDx
  have h := hxCount Q (40 * D) r (by omega) hDx' (by omega) hr₀ hr₁ W hSupp hW
  have he (q : ℕ) :
      finitePointReferenceEnergy q D ({()} : Finset Unit) (fun _ => d) (fun _ => 1) =
        dyadicEnvelopeCoefficient * ∑' γ : CongruenceSubgroup.Gamma0 q, W (q, γ.val) := by
    simp only [finitePointReferenceEnergy, Finset.sum_singleton, norm_one, one_mul,
      periodized_reference_envelope_eq_sum, ← tsum_mul_left]
    apply tsum_congr
    intro γ
    change _ = dyadicEnvelopeCoefficient *
      (dyadicReferenceSmoothEnvelope D (d⁻¹ * realHeegnerMatrix γ.val * d) / dyadicEnvelopeCoefficient)
    field_simp [dyadic_envelope_coefficient_pos.ne'] <;>
      simp only [realHeegnerMatrix, gamma0RealMatrix, MonoidHom.comp_apply, Subgroup.subtype_apply]
  have hEq : (∑ q ∈ Q, finitePointReferenceEnergy q D ({()} : Finset Unit) (fun _ => d) (fun _ => 1)) =
      dyadicEnvelopeCoefficient * ∑ q ∈ Q, ∑' γ : CongruenceSubgroup.Gamma0 q, W (q, γ.val) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => he q
  rw [hEq]
  refine (mul_le_mul_of_nonneg_left h dyadic_envelope_coefficient_pos.le).trans ?_
  push_cast
  have hrD : r⁻¹ ≤ 40 * r⁻¹ := by have h := inv_nonneg.mpr hr.le; linarith only [h]
  have hbd : 40 * (D : ℝ) * (1 + r) + r⁻¹ ≤ 40 * ((D : ℝ) * (1 + r) + r⁻¹) := by
    linarith only [hrD]
  have hMul := mul_le_mul_of_nonneg_left hbd
    (show 0 ≤ dyadicEnvelopeCoefficient * (C * x ^ ε) by positivity)
  convert hMul using 1 <;> ring

end

noncomputable section
open Filter Set LpfBaselineRootPhases LpfBaselineDensity
open scoped MatrixGroups Topology

theorem typei_reference_roots_uniform_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (hD : 1 ≤ D) (Q : Finset ℕ) (hQ : Q ⊆ Finset.Ioc 0 D),
      (∑ q ∈ Q, finitePointReferenceEnergy q D (quadraticRoots q)
        (fun r => realHeegnerMatrix (rootLowerTranslation r)) (fun _ => 1)) ≤
        C * (D : ℝ) ^ (1 + ε) := by
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨A, hA, hLinear⟩ := root_prefix_linear
  obtain ⟨B, hB, hCount⟩ := heegner_root_kernel_level_average hδ
  let C₀ := (1440 : ℝ) ^ (1 / 2 + δ)
  let C₁ := 1 + Real.log 7201 + 2 / δ
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hConst := dyadic_envelope_coefficient_pos
  refine ⟨dyadicEnvelopeCoefficient * (8 * A + B * C₀ * C₁), by positivity, ?_⟩
  intro D hD Q hQ
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₀ := zero_lt_one.trans_le hD₁
  let Z := 1440 * D ^ 2
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  obtain ⟨S, hS, hWeights⟩ := finite_root_reference_normalized_support hD₁ (Z := Z)
    (by dsimp only [Z]; push_cast; exact le_rfl)
  let W (g : SL2Z) := dyadicReferenceSmoothEnvelope D (realHeegnerMatrix g) / dyadicEnvelopeCoefficient
  have hQ₀ (q : ℕ) (hq : q ∈ Q) : 0 < q := (Finset.mem_Ioc.mp (hQ hq)).1
  have hBound := hCount Z hZ Q hQ₀ W S hS hWeights
  have hDpow : (Z : ℝ) ^ (1 / 2 + δ) = C₀ * (D : ℝ) ^ (1 + 2 * δ) := by
    have he : ((D : ℝ) ^ (2 : ℕ)) ^ (1 / 2 + δ) = (D : ℝ) ^ (1 + 2 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD₀.le, Nat.cast_ofNat]
      congr 1
      ring
    simp only [Z, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1440)
      (show (0 : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) by positivity), he, C₀]
  have hDsq : (1 : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hD₁ 2
  have hLog : 1 + Real.log ((5 * Z + 1 : ℕ) : ℝ) ≤ C₁ * (D : ℝ) ^ δ := by
    have hZle : ((5 * Z + 1 : ℕ) : ℝ) ≤ 7201 * (D : ℝ) ^ (2 : ℕ) := by
      dsimp only [Z]
      push_cast
      linarith only [hDsq]
    have hLog := Real.log_le_log (show 0 < ((5 * Z + 1 : ℕ) : ℝ) by positivity) hZle
    rw [Real.log_mul (by norm_num) (pow_pos hD₀ 2).ne', Real.log_pow] at hLog
    have hPow := Real.one_le_rpow hD₁ hδ.le
    have hLD := Real.log_le_rpow_div hD₀.le hδ
    have hm := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 1 + Real.log 7201 by
      have h7 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7201); linarith)
    simp only [Nat.cast_ofNat] at hLog
    calc
      _ ≤ (1 + Real.log 7201) + 2 * Real.log (D : ℝ) := by linarith only [hLog]
      _ ≤ (1 + Real.log 7201) * (D : ℝ) ^ δ + 2 * ((D : ℝ) ^ δ / δ) := by
        exact add_le_add (by simpa only [mul_one] using hm)
          (mul_le_mul_of_nonneg_left hLD (by norm_num))
      _ = _ := by dsimp only [C₁]; ring
  have hRef : B * (Z : ℝ) ^ (1 / 2 + δ) * (1 + Real.log ((5 * Z + 1 : ℕ) : ℝ)) ≤
      (B * C₀ * C₁) * (D : ℝ) ^ (1 + ε) := by
    calc
      _ ≤ B * (Z : ℝ) ^ (1 / 2 + δ) * (C₁ * (D : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = (B * C₀ * C₁) * ((D : ℝ) ^ (1 + 2 * δ) * (D : ℝ) ^ δ) := by rw [hDpow]; ring
      _ ≤ _ := by
        rw [← Real.rpow_add hD₀]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD₁ (by dsimp only [δ]; linarith only [hε]))
          (by positivity)
  have hDiag : (∑ q ∈ Q, (rho q : ℝ)) ≤ A * (D : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => Nat.cast_nonneg _)).trans (hLinear D)
  have hSize : (D : ℝ) ≤ (D : ℝ) ^ (1 + ε) := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hD₁
      (show (1 : ℝ) ≤ 1 + ε by linarith only [hε]))
  have hDg := mul_le_mul_of_nonneg_left (hDiag.trans (mul_le_mul_of_nonneg_left hSize hA.le))
    (by norm_num : (0 : ℝ) ≤ 8)
  have hInside : (∑ q ∈ Q, rootLevelKernelEnergy q W) ≤ (8 * A + B * C₀ * C₁) * (D : ℝ) ^ (1 + ε) := by
    refine hBound.trans ?_
    rw [add_mul]
    exact add_le_add (hDg.trans_eq (by ring)) hRef
  simp_rw [finite_root_reference_normalized_energy, ← Finset.mul_sum]
  change dyadicEnvelopeCoefficient * (∑ q ∈ Q, rootLevelKernelEnergy q W) ≤ _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hInside hConst.le

end

open LpfBaselineRootPhases

noncomputable section
open Real

theorem sum_norm_centered_kernels_of_level_energies {ι : Type*} (S : Finset ι)
    (w L R : ι → ℝ) (F : ι → ℂ) {C A B : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, 0 ≤ w i) (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    (hF : ∀ i ∈ S, ‖F i‖ ≤ C * (Real.sqrt (L i) * Real.sqrt (R i)))
    (hA : ∑ i ∈ S, w i * L i ≤ A) (hB : ∑ i ∈ S, w i * R i ≤ B) :
    (∑ i ∈ S, w i * ‖F i‖) ≤ C * (Real.sqrt A * Real.sqrt B) := by
  calc
    _ ≤ ∑ i ∈ S, w i * (C * (Real.sqrt (L i) * Real.sqrt (R i))) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hF i hi) (hw i)
    _ = C * ∑ i ∈ S, Real.sqrt (w i * L i) * Real.sqrt (w i * R i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i)]
      calc
        _ = C * ((Real.sqrt (w i)) ^ 2 * (Real.sqrt (L i) * Real.sqrt (R i))) := by
          rw [Real.sq_sqrt (hw i)]
          ring
        _ = _ := by ring
    _ ≤ C * (Real.sqrt (∑ i ∈ S, w i * L i) * Real.sqrt (∑ i ∈ S, w i * R i)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.sum_sqrt_mul_sqrt_le S (fun i => mul_nonneg (hw i) (hL i))
        (fun i => mul_nonneg (hw i) (hR i))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC

theorem typeI_centered_kernel_bound_of_level_energies (S : Finset ℕ) (L R : ℕ → ℝ)
    (F : ℕ → ℂ) {D X θ C A B : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : ∀ d, 0 ≤ L d) (hR : ∀ d, 0 ≤ R d)
    (hF : ∀ d ∈ S, ‖F d‖ ≤ C * X ^ (1 / 2 : ℝ) * (1 + X / D ^ 2) ^ θ *
      (Real.sqrt (L d) * Real.sqrt (R d)))
    (hSumL : ∑ d ∈ S, L d ≤ A * D) (hSumR : ∑ d ∈ S, R d ≤ B * D) :
    (∑ d ∈ S, ‖F d‖) ≤ (C * Real.sqrt A * Real.sqrt B) * typeISpectralScale D X θ := by
  have h := sum_norm_centered_kernels_of_level_energies S (fun _ => 1) L R F
    (show 0 ≤ C * X ^ (1 / 2 : ℝ) * (1 + X / D ^ 2) ^ θ by positivity)
    (fun _ => zero_le_one) hL hR hF (by simpa only [one_mul] using hSumL) (by simpa only [one_mul] using hSumR)
  simp only [one_mul] at h
  refine h.trans_eq ?_
  unfold typeISpectralScale
  rw [Real.sqrt_mul hA, Real.sqrt_mul hB]
  calc
    _ = C * Real.sqrt A * Real.sqrt B * ((Real.sqrt D) ^ 2 * X ^ (1 / 2 : ℝ) * (1 + X / D ^ 2) ^ θ) := by ring
    _ = _ := by rw [Real.sq_sqrt hD]

end
noncomputable section

theorem typeI_centered_sum_with_actual_reference_scales (S : Finset ℕ) (L R : ℕ → ℝ)
    (F : ℕ → ℂ) {D Y P x η θ C A B : ℝ} (hD : 0 < D) (hY : 0 < Y) (hP : 0 < P) (hx : 0 < x)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : ∀ d, 0 ≤ L d) (hR : ∀ d, 0 ≤ R d)
    (hF : ∀ d ∈ S, ‖F d‖ ≤ C * Y ^ (1 / 2 : ℝ) * (1 + Y / D ^ 2) ^ θ *
      (Real.sqrt (L d) * Real.sqrt (R d)))
    (hSL : (∑ d ∈ S, L d) ≤ (A * x ^ η) * (D * (1 + Y / P) + (Y / P)⁻¹))
    (hSR : (∑ d ∈ S, R d) ≤ (B * x ^ η) * D) :
    (∑ d ∈ S, ‖F d‖) ≤
      (C * Real.sqrt A * Real.sqrt B * x ^ η) *
        (typeIEnergyLoss D P Y * typeISpectralScale D Y θ) := by
  let Λ := 1 + Y / P + P / (Y * D)
  let E : ℝ := x ^ η
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hE : 0 ≤ E := Real.rpow_nonneg hx.le _
  have hEq : D * (1 + Y / P) + (Y / P)⁻¹ = Λ * D := by
    unfold Λ
    rw [inv_div]
    field_simp [hD.ne', hY.ne', hP.ne'] <;> ring
  have hSL' : (∑ d ∈ S, L d) ≤ ((A * E) * Λ) * D := by
    rw [hEq] at hSL
    calc
      _ ≤ (A * E) * (Λ * D) := hSL
      _ = _ := by ring
  have h := typeI_centered_kernel_bound_of_level_energies S L R F hD.le hY.le hC
    (mul_nonneg (mul_nonneg hA hE) hΛ) (mul_nonneg hB hE) hL hR hF hSL' hSR
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hA hE), Real.sqrt_mul hA, Real.sqrt_mul hB]
  have hEnergy : typeIEnergyLoss D P Y = Real.sqrt Λ := (Real.sqrt_eq_rpow Λ).symm
  rw [hEnergy]
  calc
    _ = (C * Real.sqrt A * Real.sqrt B) * Real.sqrt E ^ 2 *
        (Real.sqrt Λ * typeISpectralScale D Y θ) := by ring
    _ = _ := by rw [Real.sq_sqrt hE]

end
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open LpfBaselineRootPhases LpfBaselineDensity
open scoped MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 3200000 in

theorem uniform_typei_centered_input_of_kernel {r ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2)
    (hKernelInput :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {Y P Z₀ Z₁ Z₂ : ℝ},
      ∀ (hY : 1 ≤ Y) (hP : 1 ≤ P), 1 ≤ Z₀ → 1 ≤ Z₁ → 1 ≤ Z₂ → Y ≤ Z₀ * Z₁ * Z₂ →
      let D := diagonalSkewFrame (Y / P) (div_pos (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP))
      let W := typeIFrameWindow (typeIActualLogWeight r P) w Y
      let E₁ := finitePointReferenceEnergy q Z₁ ({()} : Finset Unit) (fun _ => D) (fun _ => 1)
      let E₂ := finitePointReferenceEnergy q Z₂ (quadraticRoots q)
        (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)
      ‖∑ p ∈ quadraticRoots q, centeredFrameTestKernel q (fun g => W (D * g))
        (D, realHeegnerMatrix (rootLowerTranslation p))‖ ≤
        (C * (1 + Real.log P) * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ (ν / 64)) *
          (Real.sqrt E₁ * Real.sqrt E₂)):
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      TypeISieveCenteredInputWithEnergy w x r P ν C := by
  let ε := ν / 64
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨A,hA,hKernel⟩ := hKernelInput
  obtain ⟨B,hB,hIdentity⟩ := typei_reference_identity_uniform_bound hε
  obtain ⟨C,hC,hRoots⟩ := typei_reference_roots_uniform_bound hε
  let L : ℝ := (1 + 3 / ε) ^ 2
  let K := A * L * Real.sqrt B * Real.sqrt C
  have hK : 0 ≤ K := by dsimp only [K,L]; positivity
  refine ⟨K,hK,?_⟩
  have hBig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (40 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hIdentity, hBig] with x hx hId hxD
  intro P hxP hPx
  let D := ⌊x ^ (1 / 2 - ν)⌋₊
  let T := Finset.Ioc 0 D
  let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  let m := typeISieveHaarMass r P w
  refine ⟨m, ?_⟩
  intro Y hY
  let Yref := typeISieveReferenceScale x P ν
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hP := hx₁.trans hxP
  have hP₀ := zero_lt_one.trans_le hP
  have hPy : P ≤ Yref := by
    unfold Yref typeISieveReferenceScale
    have h := Real.one_le_rpow hx₁ (show 0 ≤ ν / 16 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * P by positivity), hP₀]
  have hP₂ : P ≤ x ^ (2 : ℕ) := hPx.trans (by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num))
  have hYref : Yref ≤ x ^ (3 : ℕ) := by
    have h := (show (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) by linarith only [hxD])
    change 2 * P * x ^ (ν / 16) ≤ _
    calc
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) := by gcongr
      _ = x ^ (1 / 2 + 13231 / 10000 + ν / 16) := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
      _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num at *; linarith)
  have hY_cases : Y = x ∨ Y = Yref := by simpa only [Yref, Set.mem_insert_iff, Set.mem_singleton_iff] using hY
  have hXY : x ≤ Y := by rcases hY_cases with rfl | rfl; exacts [le_rfl, hxP.trans hPy]
  have hYx : Y ≤ x ^ (3 : ℕ) := by
    rcases hY_cases with rfl | rfl
    · rw [← Real.rpow_natCast]; simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (by norm_num : (1 : ℝ) ≤ (3 : ℕ))
    · exact hYref
  have hY₁ := hx₁.trans hXY
  have hY₀ := zero_lt_one.trans_le hY₁
  have hExpD : 0 ≤ 1 / 2 - ν := by linarith only [hν']
  have hD : 1 ≤ D := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx₁ hExpD)
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₀ := zero_lt_one.trans_le hD₁
  have hdHalf : (D : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hx₀.le _)).trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hν]))
  have hdSquare : (D : ℝ) * D ≤ x := by
    rw [← pow_two]
    have h := pow_le_pow_left₀ hD₀.le hdHalf 2
    rwa [← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at h
  have hdWide : (40 : ℝ) * D ≤ x := by
    have h := mul_le_mul hxD hdHalf hD₀.le (by positivity : 0 ≤ x ^ (1 / 2 : ℝ))
    rwa [← Real.rpow_add hx₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h
  have hDx : (D : ℝ) ≤ x := (le_mul_of_one_le_left hD₀.le (by norm_num : (1 : ℝ) ≤ 40)).trans hdWide
  let R := Y / P
  have hR := div_pos hY₀ hP₀
  have hR₀ : (x ^ (2 : ℕ))⁻¹ ≤ R := by
    exact (inv_le_inv₀ (pow_pos hx₀ 2) hP₀).mpr hP₂ |>.trans
      (by simpa only [one_div] using div_le_div_of_nonneg_right hY₁ hP₀.le)
  have hR₁ : R ≤ x ^ (2 : ℕ) := by
    rcases hY_cases with he | he
    · have h := (div_le_one hP₀).mpr (he.symm ▸ hxP)
      exact h.trans (one_le_pow₀ hx₁)
    · have hEq : R = 2 * x ^ (ν / 16) := by
        rw [show R = Y / P from rfl,he]
        unfold Yref typeISieveReferenceScale
        field_simp [hP₀.ne'] <;> ring
      rw [hEq]
      calc
        _ ≤ x ^ (1 : ℕ) * x ^ (ν / 16) := by rw [pow_one]; gcongr
        _ = x ^ (1 + ν / 16) := by rw [pow_one, Real.rpow_add hx₀, Real.rpow_one]
        _ ≤ _ := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hν'])
  let Z₀ := 1 + Y / (D : ℝ) ^ 2
  have hZ₀ : 1 ≤ Z₀ := le_add_of_nonneg_right (div_nonneg hY₀.le (sq_nonneg _))
  have hZ : Y ≤ Z₀ * (D : ℝ) * (D : ℝ) := by
    dsimp only [Z₀]
    rw [show (1 + Y / (D : ℝ) ^ 2) * D * D = Y + (D : ℝ) ^ 2 from by field_simp [hD₀.ne']; ring]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let EL (q : ℕ) := finitePointReferenceEnergy q D ({()} : Finset Unit)
    (fun _ => diagonalSkewFrame R hR) (fun _ => 1)
  let ER (q : ℕ) := finitePointReferenceEnergy q D (quadraticRoots q)
    (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)
  have hdCard : T.card ≤ D := by simp [T, Nat.card_Ioc]
  have hL := hId D hD hdWide T hdCard R hR hR₀ hR₁
  have hRoots' : (∑ q ∈ T, ER q) ≤ (C * x ^ ε) * D := calc
    _ ≤ C * (D : ℝ) ^ (1 + ε) := hRoots D hD T Subset.rfl
    _ = (C * (D : ℝ) ^ ε) * (D : ℝ) := by rw [Real.rpow_add hD₀, Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD₀.le hDx hε.le) hC.le) hD₀.le
  let Wq := typeISieveModulusWeight r P
  let F (q : ℕ) := typeIBasePointKernel Q Wq m w Y q
  have hFx (q : ℕ) (hq : q ∈ T) :
      ‖F q‖ ≤ (A * L * x ^ (3 * ε)) * Y ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 4 : ℝ) *
        (Real.sqrt (EL q) * Real.sqrt (ER q)) := by
    letI : NeZero q := ⟨(Finset.mem_Ioc.mp hq).1.ne'⟩
    have h := hKernel q hY₁ hP hZ₀ hD₁ hD₁ hZ
    have hEq := congrArg (fun z : ℂ => ‖z‖) (typei_actual_kernel_identification hr hr₂ hP₀ hY₀ w hw q)
    dsimp only at hEq h
    rw [norm_mul, Complex.norm_ofNat] at hEq
    have hPx₃ : P ≤ x ^ (3 : ℕ) := hP₂.trans (pow_le_pow_right₀ hx₁ (by norm_num))
    have hLog := typei_log_loss_two_windows hε hx₁ hP hY₁ hPx₃ hYx
    have he : (1 + Real.log P) * (1 + Real.log Y) * ((D : ℝ) * D) ^ ε ≤ L * x ^ (3 * ε) := calc
      _ ≤ L * x ^ (2 * ε) * x ^ ε :=
        mul_le_mul hLog (Real.rpow_le_rpow (by positivity) hdSquare hε.le) (by positivity) (by unfold L; positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx₀]; congr 2; ring
    have h₀ : ‖F q‖ ≤ 4 * ‖F q‖ := by have h := norm_nonneg (F q); linarith only [h]
    apply h₀.trans
    apply hEq.trans_le
    apply h.trans
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (A * (Y ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 4 : ℝ)) * (Real.sqrt (EL q) * Real.sqrt (ER q))) *
          ((1 + Real.log P) * (1 + Real.log Y) * ((D : ℝ) * D) ^ ε) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  have hBnd := typeI_centered_sum_with_actual_reference_scales T EL ER F hD₀ hY₀ hP₀ hx₀
    (show 0 ≤ A * L * x ^ (3 * ε) by positivity) hB.le hC.le
    (fun q => finite_point_reference_energy_nonnegative q hD₁ _ _ _)
    (fun q => finite_point_reference_energy_nonnegative q hD₁ _ _ _)
    hFx hL hRoots'
  refine hBnd.trans ?_
  have hPower : x ^ (3 * ε) * x ^ ε ≤ x ^ (ν / 8) := by
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by change 3 * (ν / 64) + ν / 64 ≤ _; linarith only [hν])
  change (A * L * x ^ (3 * ε) * Real.sqrt B * Real.sqrt C * x ^ ε) *
    (typeIEnergyLoss D P Y * typeISpectralScale D Y (1 / 4)) ≤ _
  have hm := mul_le_mul_of_nonneg_left hPower hK
  refine mul_le_mul_of_nonneg_right ?_ (by unfold typeIEnergyLoss typeISpectralScale; positivity)
  calc
    _ = K * (x ^ (3 * ε) * x ^ ε) := by dsimp only [K]; ring
    _ ≤ _ := hm

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open Finset
open scoped Classical

private structure TypeIILeftLevel where
  t : ℕ
  common : ℕ
  first : ℕ
  second : ℕ
  auxiliary : ℕ
  deriving DecidableEq

private def leftLevelScale (q : TypeIILeftLevel) : ℕ := q.auxiliary * q.common * q.t ^ 2

private def leftShearKey (s v w : ℤ) (g : SL2Z) : ℤ :=
  s * w * g 0 0 - s * v * g 1 1 - g 1 0 + s ^ 2 * v * w * g 0 1

end

noncomputable section
open Finset
open scoped Classical

private structure TypeIILeftPoint where
  level : TypeIILeftLevel
  v : ℤ
  w : ℤ
  relative : SL2Z
  deriving DecidableEq

private def leftPointKey (p : TypeIILeftPoint) : ℤ :=
  leftShearKey (leftLevelScale p.level) p.v p.w p.relative

private def leftPointCongruences (p : TypeIILeftPoint) : Prop :=
  ((leftLevelScale p.level * p.level.first : ℕ) : ℤ) ∣ p.relative 1 0 ∧
  ((leftLevelScale p.level * p.level.second : ℕ) : ℤ) ∣ leftPointKey p

end

noncomputable section
open Finset
open scoped Classical

private def leftAuxiliaryDivides (q : TypeIILeftLevel) : Prop :=
  0 < q.auxiliary ∧ q.auxiliary ∣ q.common * q.first * q.second

end

noncomputable section
open Finset
open scoped Classical

private structure TypeIILeftBox (L : Finset ℤ) (T N₀ N₁ N₂ Z B H : ℕ) (D : ℝ) (p : TypeIILeftPoint) : Prop where
  left_mem : p.v ∈ L
  right_mem : p.w ∈ L
  time_mem : p.level.t ∈ Finset.Icc 1 T
  common_mem : p.level.common ∈ Finset.Icc 1 N₀
  first_mem : p.level.first ∈ Finset.Icc 1 N₁
  second_mem : p.level.second ∈ Finset.Icc 1 N₂
  auxiliary_divides : leftAuxiliaryDivides p.level
  auxiliary_lower : D ≤ (p.level.auxiliary : ℝ)
  congruences : leftPointCongruences p
  diagonal_bounded : (p.relative 0 0).natAbs + (p.relative 1 1).natAbs ≤ Z
  upper_bounded : (p.relative 0 1).natAbs ≤ B
  lower_bounded : (p.relative 1 0).natAbs ≤ H
  key_bounded : (leftPointKey p).natAbs ≤ H
  level_bounded : p.level.common * p.level.first * p.level.second ≤ H

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open scoped BigOperators

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

theorem finite_index_fundamental_domain_measure {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] [MeasurableConstSMul G α] (μ : Measure α) [SMulInvariantMeasure G α μ]
    (H : Subgroup G) [H.FiniteIndex] {D : Set α} (hD : MeasurableSet D)
    (hF : IsFundamentalDomain G D μ) :
    ∃ E : Set α, IsFundamentalDomain H E μ ∧ μ E = (H.index : ℝ≥0∞) * μ D := by
  exact ⟨_, finite_index_fundamental_domain_union μ H hD hF⟩

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

private theorem typeII_diagonal_shift_coefficient_ne_zero {s b e v w : ℤ} (he : e ≠ 0)
    (h : e * (w - v) + s * v * w * b = 0) : e + s * v * b ≠ 0 := by
  have hEq : (e + s * v * b) * w = e * v := by linear_combination h
  intro h'
  rw [h', zero_mul] at hEq
  have hv := (mul_eq_zero.mp hEq.symm).resolve_left he
  simp [hv, he] at h'

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

theorem gamma0_index_ge_level {q : ℕ} (hq : 0 < q) :
    q ≤ (CongruenceSubgroup.Gamma0 q).index := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let H := CongruenceSubgroup.Gamma0 q
  let Q := SL2Z ⧸ H
  let _ : Fintype Q := Fintype.ofFinite Q
  let f (r : Fin q) : Q := QuotientGroup.mk (lowerTranslation (r.val : ℤ))
  have hInjective : Function.Injective f := by
    intro v w he
    have h := QuotientGroup.eq.mp he
    have h' := CongruenceSubgroup.Gamma0_mem.mp h
    have hInv : (lowerTranslation (v.val : ℤ))⁻¹ = lowerTranslation (-(v.val : ℤ)) := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lowerTranslation]
    have hz : ((w.val : ℤ) - (v.val : ℤ) : ℤ) = ((lowerTranslation (v.val : ℤ))⁻¹ * lowerTranslation (w.val : ℤ)) 1 0 := by
      rw [hInv]
      change _ = ((lowerTranslation (-(v.val : ℤ))).val *
        (lowerTranslation (w.val : ℤ)).val) 1 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, lowerTranslation, sub_eq_add_neg, add_comm]
    rw [← hz] at h'
    have hm : Int.ModEq (q : ℤ) (v.val : ℤ) (w.val : ℤ) :=
      Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h')
    change (v.val : ℤ) % (q : ℤ) = (w.val : ℤ) % (q : ℤ) at hm
    rw [Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ (v.val : ℤ)) (by exact_mod_cast v.isLt),
      Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ (w.val : ℤ)) (by exact_mod_cast w.isLt)] at hm
    apply Fin.ext
    exact_mod_cast hm
  have hCard := Fintype.card_le_of_injective f hInjective
  rw [Fintype.card_fin] at hCard
  change q ≤ H.index
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hCard

theorem effective_gamma0_index_eq (q : ℕ) : (effectiveGamma0 q).index = (CongruenceSubgroup.Gamma0 q).index := by
  unfold effectiveGamma0
  apply (CongruenceSubgroup.Gamma0 q).index_map_eq to_effective_modular_matrix_surjective
  intro g hg
  have h := congrArg (fun k : effectiveModularGroup => k • interiorModularPoint) (MonoidHom.mem_ker.mp hg)
  simp only [to_effective_modular_matrix_smul, one_smul] at h
  have hG : g • interiorModularPoint ∈ ModularGroup.fdo := h.symm ▸ interior_modular_point_mem
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo interior_modular_point_mem hG with rfl | he
  · exact (CongruenceSubgroup.Gamma0 q).one_mem
  · rw [he]
    apply CongruenceSubgroup.Gamma0_mem.mpr
    simp [Matrix.one_apply]

private theorem volume_open_modular_domain_lower :
    (1 / 16 : ℝ≥0∞) ≤ (volume : Measure UpperHalfPlane) ModularGroup.fdo := by
  let A := Set.Icc (-1 / 4 : ℝ) (1 / 4)
  let B := Set.Icc (3 / 2 : ℝ) 2
  let T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B)
  have hSub : T ⊆ UpperHalfPlane.coe '' ModularGroup.fdo := by
    intro z hz
    change (z.re, z.im) ∈ A ×ˢ B at hz
    have hY : 0 < z.im := (by norm_num : (0 : ℝ) < 3 / 2).trans_le hz.2.1
    refine ⟨⟨z, hY⟩, ?_, rfl⟩
    change 1 < Complex.normSq z ∧ |z.re| < 1 / 2
    have h₁ : (3 / 2 : ℝ) ^ 2 ≤ z.im ^ 2 := pow_le_pow_left₀ (by norm_num) hz.2.1 2
    constructor
    · rw [Complex.normSq_apply]
      nlinarith only [h₁, sq_nonneg z.re]
    · exact abs_lt.mpr ⟨by linarith only [hz.1.1], by linarith only [hz.1.2]⟩
  have hTrans : (∫⁻ z : ℂ in T, ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0)) =
      ∫⁻ p : ℝ × ℝ in A ×ˢ B, upperHalfPlaneDensity p.2 :=
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      (Complex.measurableEquivRealProd.measurableEmbedding) (fun p => upperHalfPlaneDensity p.2) _
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine le_trans ?_ (lintegral_mono_set hSub)
  rw [hTrans]
  have hConst : (∫⁻ _ : ℝ × ℝ in A ×ˢ B, (1 / 4 : ℝ≥0∞)) = 1 / 16 := by
    rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have h₄ : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h₁₆ : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [h₄, h₁₆, ← ENNReal.ofReal_mul (by norm_num)]
    rw [← ENNReal.ofReal_mul (by norm_num [A])]
    congr 1
    norm_num [A, B]
  rw [← hConst]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have hY : 0 < p.2 := (by norm_num : (0 : ℝ) < 3 / 2).trans_le hp.2.1
  have hY₂ : (1 / 2 : ℝ) ≤ 1 / p.2 := one_div_le_one_div_of_le hY hp.2.2
  have hU := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hY₂ 2
  have hA : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hA, upper_half_plane_density_of_pos hY]
  apply ENNReal.ofReal_le_ofReal
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hY.le, Real.rpow_two]
  simpa only [one_div, inv_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hU

theorem effective_gamma0_covolume_lower {q : ℕ} (hq : 0 < q) :
    ∃ D : Set UpperHalfPlane, IsFundamentalDomain (effectiveGamma0 q) D volume ∧
      ((q : ℝ≥0∞) / 16) ≤ (volume : Measure UpperHalfPlane) D := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : (effectiveGamma0 q).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective (CongruenceSubgroup.Gamma0 q) to_effective_modular_matrix_surjective
  obtain ⟨D, hD, hV⟩ := finite_index_fundamental_domain_measure
    (volume : Measure UpperHalfPlane) (effectiveGamma0 q) ModularGroup.isOpen_fdo.measurableSet
    effective_modular_fundamental_domain
  refine ⟨D, hD, ?_⟩
  rw [hV, effective_gamma0_index_eq]
  have hI : (q : ℝ≥0∞) ≤ (CongruenceSubgroup.Gamma0 q).index := by exact_mod_cast gamma0_index_ge_level hq
  rw [div_eq_mul_inv]
  exact mul_le_mul' hI (by simpa only [one_div] using volume_open_modular_domain_lower)

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MatrixGroups

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem integral_gram_height_inversion (H : ℝ → ℂ) :
    (∫ a : ℝ in Set.Ioi 0, (a⁻¹ : ℝ) • H a) =
      ∫ y : ℝ in Set.Ioi 0, (y⁻¹ : ℝ) • H y⁻¹ := by
  have hImage : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Set.mem_Ioi.mpr (inv_pos.mpr (Set.mem_Ioi.mp hy))
    · intro hx
      exact ⟨x⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr (Set.mem_Ioi.mp hx)), inv_inv x⟩
  have hDeriv (y : ℝ) (hy : y ∈ Set.Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-1 / y ^ 2) (Set.Ioi 0) y :=
    ((hasDerivAt_id y).inv (show y ≠ 0 from (Set.mem_Ioi.mp hy).ne')).hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv
    (show Set.InjOn (fun x : ℝ => x⁻¹) (Set.Ioi 0) from inv_injective.injOn)
    (fun a : ℝ => (a⁻¹ : ℝ) • H a)
  rw [hImage] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
  rw [inv_inv, smul_smul, abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg y)]
  congr 1
  field_simp [(Set.mem_Ioi.mp hy).ne'] <;> ring

private theorem upper_half_plane_bottom_gram_integral (F : ℝ → ℝ → ℂ)
    (hF : Integrable (fun z : UpperHalfPlane => F (z.im⁻¹) (z.re / z.im))) :
    (∫ z : UpperHalfPlane, F (z.im⁻¹) (z.re / z.im)) =
      ∫ a : ℝ in Set.Ioi 0, (a⁻¹ : ℝ) • ∫ b : ℝ, F a b := by
  let J (p : ℝ × ℝ) : ℂ := F (p.2⁻¹) (p.1 / p.2)
  have hPre : upperHalfPlaneXY ⁻¹' ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) = Set.univ := by
    ext z
    exact iff_of_true ⟨Set.mem_univ _, z.im_pos⟩ (Set.mem_univ _)
  have hMP := measurePreserving_upperHalfPlane_strip_coordinates
    (I := (Set.univ : Set ℝ)) MeasurableSet.univ (a := 0) le_rfl
  rw [hPre, Measure.restrict_univ, Measure.restrict_univ] at hMP
  have hJ : Integrable J ((volume : Measure ℝ).prod (cuspHeightMeasure 0)) := by
    apply (hMP.integrable_comp_emb measurableEmbedding_upperHalfPlaneXY).mp
    exact hF
  letI : SFinite (cuspHeightMeasure 0) := by unfold cuspHeightMeasure; infer_instance
  have hD : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 2)⁻¹) :=
    ((measurable_id.pow_const 2).inv).ennreal_ofReal
  calc
    _ = ∫ p, J p ∂(volume : Measure ℝ).prod (cuspHeightMeasure 0) :=
      hMP.integral_comp measurableEmbedding_upperHalfPlaneXY J
    _ = ∫ y, (∫ x : ℝ, J (x, y)) ∂cuspHeightMeasure 0 := integral_prod_symm J hJ
    _ = ∫ y : ℝ in Set.Ioi 0, (y⁻¹ : ℝ) • ∫ b : ℝ, F y⁻¹ b := by
      unfold cuspHeightMeasure
      rw [integral_withDensity_eq_integral_toReal_smul hD (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
      have hy₀ := Set.mem_Ioi.mp hy
      have he : (∫ x : ℝ, J (x, y)) = y • ∫ b : ℝ, F y⁻¹ b := by
        simpa only [J, div_eq_mul_inv, abs_of_pos hy₀] using
          Measure.integral_comp_inv_mul_right (fun b : ℝ => F y⁻¹ b) y
      rw [he, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg y)), smul_smul]
      congr 1
      field_simp [hy₀.ne'] <;> ring
    _ = _ := (integral_gram_height_inversion (fun a => ∫ b : ℝ, F a b)).symm

private def gramQuarterTurn : RealSL2 :=
  ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two_of]⟩

private def realTopGramEntry (g : RealSL2) : ℝ := g 0 0 ^ 2 + g 0 1 ^ 2
private def realCrossGramEntry (g : RealSL2) : ℝ := g 0 0 * g 1 0 + g 0 1 * g 1 1

private theorem top_gram_coordinates_through_rotation (g : RealSL2) :
    let z := (gramQuarterTurn * g) • UpperHalfPlane.I
    z.im⁻¹ = realTopGramEntry g ∧ -(z.re / z.im) = realCrossGramEntry g := by
  intro z
  have hL (j : Fin 2) : (gramQuarterTurn * g : RealSL2) 0 j = g 1 j := by
    change ((↑(gramQuarterTurn * g) : Matrix (Fin 2) (Fin 2) ℝ) 0 j) = _
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [gramQuarterTurn, Matrix.mul_apply, Fin.sum_univ_two]
  have hR (j : Fin 2) : (gramQuarterTurn * g : RealSL2) 1 j = -g 0 j := by
    change ((↑(gramQuarterTurn * g) : Matrix (Fin 2) (Fin 2) ℝ) 1 j) = _
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [gramQuarterTurn, Matrix.mul_apply, Fin.sum_univ_two]
  have h := sl2_real_mobius_gram_coordinates (gramQuarterTurn * g)
  change z.re = _ ∧ z.im = _ at h
  simp only [hL, hR, neg_sq] at h
  have hz0 : z.im ≠ 0 := z.im_pos.ne'
  have hA : realTopGramEntry g ≠ 0 := by
    intro hg
    have he : z.im = 1 / realTopGramEntry g := h.2
    rw [hg, div_zero] at he
    exact hz0 he
  constructor
  · rw [h.2, one_div, inv_inv]
    rfl
  · rw [h.1, h.2]
    let G : Matrix (Fin 2) (Fin 2) ℝ := g
    change -((G 1 0 * -G 0 0 + G 1 1 * -G 0 1) /
      realTopGramEntry g / (1 / realTopGramEntry g)) = G 0 0 * G 1 0 + G 0 1 * G 1 1
    field_simp [hA] <;> ring

theorem frame_haar_top_gram_integral (F : ℝ → ℝ → ℂ)
    (hF : Integrable (fun z : UpperHalfPlane => F (z.im⁻¹) (-(z.re / z.im)))) :
    (∫ g : RealSL2, F (realTopGramEntry g) (realCrossGramEntry g) ∂realSL2FrameHaar) =
      ∫ a : ℝ in Set.Ioi 0, (a⁻¹ : ℝ) • ∫ b : ℝ, F a b := by
  let W (g : RealSL2) := F ((g • UpperHalfPlane.I : UpperHalfPlane).im⁻¹)
    (-((g • UpperHalfPlane.I : UpperHalfPlane).re / (g • UpperHalfPlane.I : UpperHalfPlane).im))
  have hRot (g : RealSL2) : F (realTopGramEntry g) (realCrossGramEntry g) = W (gramQuarterTurn * g) := by
    have h := top_gram_coordinates_through_rotation g
    unfold W
    rw [h.1, h.2]
  have hMP := measurePreserving_mul_left realSL2FrameHaar gramQuarterTurn
  have hEmb := (Homeomorph.mulLeft gramQuarterTurn).toMeasurableEquiv.measurableEmbedding
  calc
    _ = ∫ g : RealSL2, W (gramQuarterTurn * g) ∂realSL2FrameHaar := integral_congr_ae (.of_forall hRot)
    _ = ∫ g : RealSL2, W g ∂realSL2FrameHaar := hMP.integral_comp hEmb W
    _ = ∫ z : UpperHalfPlane, F (z.im⁻¹) (-(z.re / z.im)) := frame_base_integral hF
    _ = ∫ a : ℝ in Set.Ioi 0, (a⁻¹ : ℝ) • ∫ b : ℝ, F a (-b) :=
      upper_half_plane_bottom_gram_integral (fun a b => F a (-b)) hF
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun a => ?_
      have hNeg := Measure.integral_comp_mul_left (F a) (-1 : ℝ)
      have hEq : (∫ b : ℝ, F a (-b)) = ∫ b : ℝ, F a b := by
        simpa only [neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using hNeg
      change (a⁻¹ : ℝ) • (∫ b : ℝ, F a (-b)) = (a⁻¹ : ℝ) • (∫ b : ℝ, F a b)
      rw [hEq]

end

noncomputable section
open MeasureTheory Set Filter LpfBaselineRootPhases
open scoped MatrixGroups Topology ContDiff SchwartzMap ComplexConjugate

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem compact_frame_weight_periodization_summable (q : ℕ)
    {W : RealSL2 → ℂ} (hW : HasCompactSupport W) (x y : RealSL2) :
    Summable (fun γ : CongruenceSubgroup.Gamma0 q => W (x⁻¹ * gamma0RealMatrix q γ * y)) := by
  obtain ⟨S, hS⟩ := compact_group_kernel_finitely_supported (gamma0RealMatrix q) (gamma0_real_closed_embedding q)
    hW (isCompact_singleton (x := x)) (isCompact_singleton (x := y))
  exact summable_of_ne_finset_zero (s := S) fun γ hγ => hS x (by simp) y (by simp) γ hγ

private theorem centered_frame_test_lc (q : ℕ) (c : ℂ) {U V : RealSL2 → ℂ}
    (hUC : Continuous U) (hUS : HasCompactSupport U)
    (hVC : Continuous V) (hVS : HasCompactSupport V) (p : RealSL2 × RealSL2) :
    centeredFrameTestKernel q (fun g => c * U g + V g) p =
      c * centeredFrameTestKernel q U p + centeredFrameTestKernel q V p := by
  have hU := hUC.integrable_of_hasCompactSupport (μ := realSL2FrameHaar) hUS
  have hV := hVC.integrable_of_hasCompactSupport (μ := realSL2FrameHaar) hVS
  have hS := compact_frame_weight_periodization_summable q hUS p.1 p.2
  have hT := compact_frame_weight_periodization_summable q hVS p.1 p.2
  unfold centeredFrameTestKernel centeredAutomorphicKernel
  rw [(hS.mul_left c).tsum_add hT, tsum_mul_left, integral_add (hU.const_mul c) hV, integral_const_mul]
  ring

private theorem typeI_normalized_test_family {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    let F (j : Bool) (p : UnskewCoordinates) := if j then typeINormalizedBump r w p.2 else typeINormalizedLogBump r w p.2
    (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, Function.support (F j) ⊆ unskewedWindowStrip) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j p, p ∈ normalizedWindowRectangle →
      ‖F j p‖ ≤ C ∧ ‖(unskewedAngular^[32]) (F j) p‖ ≤ C ∧ ‖(unskewedLaplacian^[16]) (F j) p‖ ≤ C := by
  intro F
  obtain ⟨h₁, h₂, hS₁, hS₂⟩ := typeI_normalized_gram_weights_smooth hr hr₂ w hw
  have hC (j : Bool) : ContDiff ℝ ∞ (F j) := by
    cases j
    · exact h₂.comp contDiff_snd
    · exact h₁.comp contDiff_snd
  have hS (j : Bool) : Function.support (F j) ⊆ unskewedWindowStrip := by
    intro p hp
    have h : p.2 ∈ Icc (1 / 2 : ℝ) 2 ×ˢ Icc (1 / 2 : ℝ) 1 := by
      cases j
      · exact hS₂ hp
      · exact hS₁ hp
    exact ⟨mem_univ _, ⟨(by norm_num : (1 : ℝ) / 5 ≤ 1 / 2).trans h.1.1, h.1.2.trans (by norm_num)⟩,
      ⟨(by norm_num : (1 : ℝ) / 5 ≤ 1 / 2).trans h.2.1, h.2.2.trans (by norm_num)⟩⟩
  choose B hB hBound using fun j (n m : ℕ) => bounded_unskewed_weight_derivatives (hC j) n m
  let L (j : Bool) := B j 0 0 + B j 0 32 + B j 16 0
  have hL (j : Bool) : 0 ≤ L j := add_nonneg (add_nonneg (hB j 0 0) (hB j 0 32)) (hB j 16 0)
  refine ⟨hC, hS, L true + L false, add_nonneg (hL true) (hL false), fun j p hp => ?_⟩
  have hT : L j ≤ L true + L false := by cases j <;> linarith only [hL true, hL false]
  have h₀ := hBound j 0 0 p hp
  have h₁' := hBound j 0 32 p hp
  have h₂' := hBound j 16 0 p hp
  simp only [Function.iterate_zero_apply] at h₀ h₁' h₂'
  exact ⟨(show ‖F j p‖ ≤ L j by dsimp only [L]; linarith only [h₀,hB j 0 32,hB j 16 0]).trans hT,
    (show ‖(unskewedAngular^[32]) (F j) p‖ ≤ L j by dsimp only [L]; linarith only [h₁',hB j 0 0,hB j 16 0]).trans hT,
    (show ‖(unskewedLaplacian^[16]) (F j) p‖ ≤ L j by dsimp only [L]; linarith only [h₂',hB j 0 0,hB j 0 32]).trans hT⟩

set_option maxHeartbeats 2600000 in
theorem typeI_finite_centered_kernel_from_reference {r η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hη : 0 < η)
    (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {Y P Z₀ Z₁ Z₂ : ℝ},
      ∀ (hY : 1 ≤ Y) (hP : 1 ≤ P), 1 ≤ Z₀ → 1 ≤ Z₁ → 1 ≤ Z₂ → Y ≤ Z₀ * Z₁ * Z₂ →
      let D := diagonalSkewFrame (Y / P) (div_pos (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP))
      let W := typeIFrameWindow (typeIActualLogWeight r P) w Y
      let E₁ := finitePointReferenceEnergy q Z₁ ({()} : Finset Unit) (fun _ => D) (fun _ => 1)
      let E₂ := finitePointReferenceEnergy q Z₂ (quadraticRoots q)
        (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)
      ‖∑ p ∈ quadraticRoots q, centeredFrameTestKernel q (fun g => W (D * g))
        (D, realHeegnerMatrix (rootLowerTranslation p))‖ ≤
        (C * (1 + Real.log P) * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η) *
          (Real.sqrt E₁ * Real.sqrt E₂) := by
  let F (j : Bool) (p : UnskewCoordinates) := if j then typeINormalizedBump r w p.2 else typeINormalizedLogBump r w p.2
  obtain ⟨hF, hS, B, hB, hNorm⟩ := typeI_normalized_test_family hr hr₂ w hw
  obtain ⟨C, hC, hMain⟩ := uniform_finite_automorphic_normalized_test F hF hS hB hη
    (fun j p hp => (hNorm j p hp).1) (fun j p hp => (hNorm j p hp).2.1) (fun j p hp => (hNorm j p hp).2.2)
  refine ⟨C,hC,?_⟩
  intro q _ Y P Z₀ Z₁ Z₂ hY hP hZ₀ hZ₁ hZ₂ hZ D W E₁ E₂
  let I : Finset Unit := {()}
  let J := quadraticRoots q
  let x (_ : Unit) := D
  let y (p : Fin q) := realHeegnerMatrix (rootLowerTranslation p)
  let U := unskewedFrameTest Y (F true)
  let V := unskewedFrameTest Y (F false)
  have hU := unskewed_frame_test_compact_properties hY (hF true) (hS true)
  have hV := unskewed_frame_test_compact_properties hY (hF false) (hS false)
  have he : (fun g => W (D * g)) = fun g => (Real.log P : ℂ) * U g + V g :=
    funext fun g => typeI_frame_window_after_unskew (zero_lt_one.trans_le hP) (zero_lt_one.trans_le hY) r w g
  have hS' (j : Bool) := hMain q j hY hZ₀ hZ₁ hZ₂ hZ I J x y (fun _ => 1) (fun _ => 1)
  let K := C * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η *
    (Real.sqrt E₁ * Real.sqrt E₂)
  have hB₁ : ‖∑ p ∈ J, centeredFrameTestKernel q U (D, y p)‖ ≤ K := by
    simpa only [finiteKernelPair, I, Finset.sum_singleton, x, map_one, one_mul] using hS' true
  have hB₂ : ‖∑ p ∈ J, centeredFrameTestKernel q V (D, y p)‖ ≤ K := by
    simpa only [finiteKernelPair, I, Finset.sum_singleton, x, map_one, one_mul] using hS' false
  have hSum : (∑ p ∈ J, centeredFrameTestKernel q (fun g => W (D * g)) (D, y p)) =
      (Real.log P : ℂ) * (∑ p ∈ J, centeredFrameTestKernel q U (D, y p)) +
        ∑ p ∈ J, centeredFrameTestKernel q V (D, y p) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [he]
    exact centered_frame_test_lc q (Real.log P : ℂ) hU.1 hU.2 hV.1 hV.2 (D, y p)
  change ‖∑ p ∈ J, centeredFrameTestKernel q (fun g => W (D * g)) (D, y p)‖ ≤ _
  rw [hSum]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hP)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hB₁ (Real.log_nonneg hP)) hB₂).trans_eq ?_
  dsimp only [K]
  ring

end

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open LpfBaselineRootPhases LpfBaselineDensity
open scoped MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 3200000 in

theorem uniform_typei_centered_input_of_automorphic_windows {r ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      TypeISieveCenteredInputWithEnergy w x r P ν C := by
  exact uniform_typei_centered_input_of_kernel hr hr₂ hν hν' w hw
    (typeI_finite_centered_kernel_from_reference hr hr₂
      (show 0 < ν / 64 by positivity) w hw)

end

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal MatrixGroups Pointwise Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩
local instance (q : ℕ) : MulAction (CongruenceSubgroup.Gamma0 q) RealSL2 := gamma0_frame_action q

private theorem gamma0_frame_covolume_eq_half (q : ℕ) [NeZero q] :
    (realSL2FrameHaar (gamma0FrameDomain q)).toReal = (volume (gamma0CuspDomain q)).toReal / 2 := by
  let p (g : RealSL2) := g • UpperHalfPlane.I
  let P := p ⁻¹' gamma0CuspDomain q
  have hp : MeasurePreserving p realSL2FrameHaar (volume : Measure UpperHalfPlane) :=
    gamma0_frame_projection_measurePreserving
  have hPm : MeasurableSet P := (gamma0_cusp_domain_measurable q).preimage hp.measurable
  have hP : realSL2FrameHaar P = volume (gamma0CuspDomain q) := by
    rw [← Measure.map_apply hp.measurable (gamma0_cusp_domain_measurable q),hp.map_eq]
  have hSign : gamma0FrameEffective q (gamma0FrameSign q) = 1 := Subtype.ext effective_modular_neg_one
  have hn : MeasurePreserving (fun g : RealSL2 => -g) realSL2FrameHaar realSL2FrameHaar := by
    simpa only [neg_mul,one_mul] using measurePreserving_mul_left realSL2FrameHaar (-1 : RealSL2)
  have hN : (fun g : RealSL2 => -g) ⁻¹' gamma0FrameDomain q = P \ halfPositiveFrames := by
    ext g
    have h := gamma0_frame_projection_action q (gamma0FrameSign q) g
    rw [gamma0_frame_sign_action,hSign,one_smul] at h
    change ((-g) • UpperHalfPlane.I ∈ gamma0CuspDomain q ∧ -g ∈ halfPositiveFrames) ↔
      (g • UpperHalfPlane.I ∈ gamma0CuspDomain q ∧ g ∉ halfPositiveFrames)
    rw [h,half_positive_frames_neg]
  have hMeas := hPm.inter half_positive_frames_measurable
  have hEq : realSL2FrameHaar (P \ halfPositiveFrames) = realSL2FrameHaar (gamma0FrameDomain q) := by
    have h := hn.measure_preimage (s := gamma0FrameDomain q) hMeas.nullMeasurableSet
    rwa [hN] at h
  have hTotal := measure_inter_add_sdiff (μ := realSL2FrameHaar) P half_positive_frames_measurable
  change realSL2FrameHaar (gamma0FrameDomain q) + realSL2FrameHaar (P \ halfPositiveFrames) = realSL2FrameHaar P at hTotal
  rw [hEq,hP] at hTotal
  have hFin := (gamma0_frame_fundamental_domain q).2.ne
  have hReal := congrArg ENNReal.toReal hTotal
  rw [ENNReal.toReal_add hFin hFin] at hReal
  linarith only [hReal]

private theorem gamma0_frame_covolume_real_lower (q : ℕ) [NeZero q] :
    (q : ℝ) / 32 ≤ (realSL2FrameHaar (gamma0FrameDomain q)).toReal := by
  obtain ⟨E,hE,hLower⟩ := effective_gamma0_covolume_lower (NeZero.pos q)
  obtain ⟨hD,hFin⟩ := gamma0_cusp_domain_fundamental q
  rw [hE.measure_eq hD] at hLower
  have hBound := ENNReal.toReal_mono hFin.ne hLower
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat] at hBound
  rw [gamma0_frame_covolume_eq_half]
  linarith only [hBound]

end

noncomputable section
open Filter MeasureTheory Set LpfBaselineDensity
open scoped Topology SchwartzMap

private theorem uniform_typei_sieve_power {r ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      smoothRootTypeIDiscrepancy w x r P ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - ν / 4) := by
  obtain ⟨C,hC,hInput⟩ := uniform_typei_centered_input_of_automorphic_windows hr hr₂ hν hν' w hw
  obtain ⟨e,_,he,hEstimate⟩ := exact_sieve_typeI_power_of_centered_input w hr hν hν' hC hInput
  filter_upwards [eventually_gt_atTop (0 : ℝ),he,hEstimate] with x hx he hEstimate P hP hP'
  refine (hEstimate P hP hP').trans ((mul_le_mul_of_nonneg_left he hx.le).trans_eq ?_)
  rw [show 1 - ν / 4 = 1 + -(ν / 4) by ring, Real.rpow_add hx,Real.rpow_one]

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

noncomputable section
open Matrix
open scoped Classical MatrixGroups

private def gramTopCoordinates (g : SL2Z) : ℤ × ℤ :=
  (gramMatrix g 0 0, gramMatrix g 0 1)

private theorem gram_bottom_dvd_of_top_coordinates {q m : ℕ} {r : ℤ} (hm : 0 < m)
    {g : SL2Z} (hg : gramTopCoordinates g = ((m : ℤ), r))
    (h : (m : ℤ) * q ∣ r ^ 2 + 1) : (q : ℤ) ∣ gramMatrix g 1 1 := by
  have h₀ : gramMatrix g 0 0 = (m : ℤ) := congrArg Prod.fst hg
  have h₁ : gramMatrix g 0 1 = r := congrArg (fun p : ℤ × ℤ => p.2) hg
  have hd := gram_det_one g
  rw [Matrix.det_fin_two, gram_symmetric_entry, h₀, h₁] at hd
  have he : r ^ 2 + 1 = (m : ℤ) * gramMatrix g 1 1 := by linear_combination -hd
  rw [he] at h
  exact (mul_dvd_mul_iff_left (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne')).mp h

theorem weighted_typeII_top_gram_sum (q : ℕ) (T : Finset (ℕ × ℤ))
    (hT : ∀ p ∈ T, 0 < p.1 ∧ (p.1 : ℤ) * q ∣ p.2 ^ 2 + 1) :
    ∃ L : Finset SL2Z,
      (∀ g, g ∈ L ↔ gramTopCoordinates g ∈ castCongruenceCoordinates '' (T : Set (ℕ × ℤ))) ∧
      (∀ g ∈ L, (q : ℤ) ∣ gramMatrix g 1 1) ∧
      ∀ W : ℤ × ℤ → ℂ, (∑ g ∈ L, W (gramTopCoordinates g)) =
        4 * ∑ p ∈ T, W (castCongruenceCoordinates p) := by
  classical
  let flip : (ℕ × ℤ) ≃ (ℕ × ℤ) :=
    { toFun := fun p => (p.1, -p.2)
      invFun := fun p => (p.1, -p.2)
      left_inv := fun p => Prod.ext rfl (neg_neg p.2)
      right_inv := fun p => Prod.ext rfl (neg_neg p.2) }
  let S := T.map flip.toEmbedding
  have hS (p : ℕ × ℤ) (hp : p ∈ S) : 0 < p.1 ∧ (p.1 : ℤ) ∣ p.2 ^ 2 + 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨ha₀, ha₁⟩ := hT a ha
    exact ⟨ha₀, by
      change (a.1 : ℤ) ∣ (-a.2) ^ 2 + 1
      rw [neg_sq]
      exact (dvd_mul_right _ _).trans ha₁⟩
  obtain ⟨L', hL', hSum⟩ := weighted_quadratic_congruence_gram_sum S hS
  let e := Equiv.mulLeft (rotation 1)
  let L := L'.map e.symm.toEmbedding
  let Gflip (p : ℤ × ℤ) := (p.1, -p.2)
  have hFlip (p : ℕ × ℤ) : castCongruenceCoordinates (flip p) = Gflip (castCongruenceCoordinates p) := rfl
  have hGram (g : SL2Z) : gramCongruenceCoordinates (e g) = Gflip (gramTopCoordinates g) := by
    change (gramMatrix (rotation 1 * g) 1 1, gramMatrix (rotation 1 * g) 0 1) = _
    rw [rotated_gram_bottom, rotated_gram_off_diagonal]
    rfl
  have hInj : Function.Injective Gflip := by
    intro a b h
    have he₁ : (Gflip a).1 = (Gflip b).1 := congrArg (fun p : ℤ × ℤ => p.1) h
    have he₂ : (Gflip a).2 = (Gflip b).2 := congrArg (fun p : ℤ × ℤ => p.2) h
    exact Prod.ext he₁ (neg_injective he₂)
  have hMem (g : SL2Z) : g ∈ L ↔ gramTopCoordinates g ∈ castCongruenceCoordinates '' (T : Set (ℕ × ℤ)) := by
    have h' : g ∈ L ↔ e g ∈ L' := by
      change g ∈ L'.map e.symm.toEmbedding ↔ _
      rw [Finset.mem_map]
      exact ⟨fun ⟨a, ha, he⟩ => by
          have hEq : a = e g := (e.apply_symm_apply a).symm.trans (congrArg e he)
          exact hEq ▸ ha,
        fun he => ⟨e g, he, e.symm_apply_apply g⟩⟩
    rw [h', hL', hGram]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
      exact ⟨u, Finset.mem_coe.mpr hu, hInj ((hFlip u).symm.trans he)⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨flip p, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩),
        (hFlip p).trans (congrArg Gflip he)⟩
  refine ⟨L, hMem, ?_, ?_⟩
  · intro g hg
    obtain ⟨p, hp, he⟩ := (hMem g).mp hg
    exact gram_bottom_dvd_of_top_coordinates (hT p hp).1 he.symm (hT p hp).2
  · intro W
    have hInv (p : ℤ × ℤ) : Gflip (Gflip p) = p := Prod.ext rfl (neg_neg p.2)
    have hComp (g : SL2Z) : Gflip (gramCongruenceCoordinates g) = gramTopCoordinates (e.symm g) := by
      have h := hGram (e.symm g)
      rw [e.apply_symm_apply] at h
      rw [h, hInv]
    change (∑ g ∈ L'.map e.symm.toEmbedding, W (gramTopCoordinates g)) = _
    rw [Finset.sum_map]
    simp only [Equiv.toEmbedding_apply, ← hComp]
    rw [hSum (fun p => W (Gflip p))]
    congr 1
    unfold S
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Equiv.toEmbedding_apply, hFlip, hInv]

end

noncomputable section

private theorem lower_translation_top_gram_coordinates (v : ℤ) (g : SL2Z) :
    gramTopCoordinates (lowerTranslation v * g) =
      ((gramTopCoordinates g).1, (gramTopCoordinates g).2 + v * (gramTopCoordinates g).1) := by
  have h00 : (lowerTranslation v).val 0 0 = 1 := rfl
  have h01 : (lowerTranslation v).val 0 1 = 0 := rfl
  have h10 : (lowerTranslation v).val 1 0 = v := rfl
  have h11 : (lowerTranslation v).val 1 1 = 1 := rfl
  apply Prod.ext
  · change gramMatrix (lowerTranslation v * g) 0 0 = gramMatrix g 0 0
    rw [gram_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      h00, h01, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
  · change gramMatrix (lowerTranslation v * g) 0 1 = gramMatrix g 0 1 + v * gramMatrix g 0 0
    rw [gram_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      h00, h01, h10, h11, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    ring

theorem typeII_shifted_gram_root_coset_sum {q : ℕ} (hq : 0 < q)
    (T : Finset (ℕ × ℤ)) (hT : ∀ p ∈ T, 0 < p.1 ∧ (p.1 : ℤ) * q ∣ p.2 ^ 2 + 1)
    (v : ℤ) :
    ∃ L : Finset SL2Z,
      (∀ g, g ∈ L ↔ gramTopCoordinates g ∈ castCongruenceCoordinates '' (T : Set (ℕ × ℤ))) ∧
      ∀ W : ℤ × ℤ → ℂ,
        4 * (∑ p ∈ T, W ((p.1 : ℤ), p.2 + v * (p.1 : ℤ))) =
          ∑ r ∈ LpfBaselineRootPhases.quadraticRoots q, ∑ g ∈ gramRootCosetMatrices r L,
            W (gramTopCoordinates (lowerTranslation v *
              (g * (lowerTranslation (-((r.val : ℕ) : ℤ)))⁻¹))) := by
  obtain ⟨L, hL, hLevel, hSum⟩ := weighted_typeII_top_gram_sum q T hT
  refine ⟨L, hL, fun W => ?_⟩
  let J (g : SL2Z) := W (gramTopCoordinates (lowerTranslation v * g))
  have hWeight (g : SL2Z) :
      J g = W ((gramTopCoordinates g).1, (gramTopCoordinates g).2 + v * (gramTopCoordinates g).1) :=
    congrArg W (lower_translation_top_gram_coordinates v g)
  calc
    _ = ∑ g ∈ L, W ((gramTopCoordinates g).1, (gramTopCoordinates g).2 + v * (gramTopCoordinates g).1) :=
      (hSum (fun p => W (p.1, p.2 + v * p.1))).symm
    _ = ∑ g ∈ L, J g := Finset.sum_congr rfl fun g _ => (hWeight g).symm
    _ = _ := gram_quadratic_root_coset_sum hq L hLevel J

end

noncomputable section
open scoped Classical MatrixGroups

private theorem typeII_top_gram_pos (g : SL2Z) : 0 < gramMatrix g 0 0 := by
  have hDet : gramMatrix g 0 0 * gramMatrix g 1 1 - (gramMatrix g 0 1) ^ 2 = 1 := by
    simpa only [Matrix.det_fin_two, gram_symmetric_entry, ← pow_two] using gram_det_one g
  have hN : 0 ≤ gramMatrix g 0 0 := by
    change 0 ≤ (g.val * g.val.transpose) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  by_contra! h
  rw [le_antisymm h hN, zero_mul] at hDet
  nlinarith only [hDet, sq_nonneg (gramMatrix g 0 1)]

private def typeIIPairRootBox (q : ℕ) (T : Finset ℕ) (S : Finset ℤ) : Finset (ℕ × ℤ) :=
  (T.product S).filter (fun p => (p.1 : ℤ) * (q : ℤ) ∣ p.2 ^ 2 + 1)

theorem typeII_shifted_top_gram_automorphic_sum {q : ℕ} (hq : 0 < q)
    (T : Finset ℕ) (hT : ∀ m ∈ T, 0 < m) (S : Finset ℤ) (u : ℤ) (W : ℤ × ℤ → ℂ)
    (hW : ∀ (m : ℕ), 0 < m → ∀ z : ℤ, (m ∉ T ∨ z ∉ S) →
      W ((m : ℤ), z + u * (m : ℤ)) = 0) :
    4 * (∑ p ∈ typeIIPairRootBox q T S, W ((p.1 : ℤ), p.2 + u * (p.1 : ℤ))) =
      ∑ r ∈ LpfBaselineRootPhases.quadraticRoots q, ∑' γ : CongruenceSubgroup.Gamma0 q,
        W (gramTopCoordinates (lowerTranslation u * (γ.val * rootLowerTranslation r))) := by
  have hBox (p : ℕ × ℤ) (hp : p ∈ typeIIPairRootBox q T S) :
      0 < p.1 ∧ (p.1 : ℤ) * (q : ℤ) ∣ p.2 ^ 2 + 1 := by
    obtain ⟨hp', hD⟩ := Finset.mem_filter.mp hp
    exact ⟨hT p.1 (Finset.mem_product.mp hp').1, hD⟩
  obtain ⟨L, hL, hSum⟩ := typeII_shifted_gram_root_coset_sum hq
    (typeIIPairRootBox q T S) hBox u
  refine (hSum W).trans ?_
  apply Finset.sum_congr rfl
  intro r hr
  let R := rootLowerTranslation r
  let F (g : SL2Z) := W (gramTopCoordinates (lowerTranslation u * (g * R)))
  have hZero (γ : CongruenceSubgroup.Gamma0 q)
      (hγ : γ.val ∉ gramRootCosetMatrices r L) : F γ.val = 0 := by
    let t := γ.val * R
    let m := (gramMatrix t 0 0).toNat
    let z := gramMatrix t 0 1
    have hmZ : (m : ℤ) = gramMatrix t 0 0 := Int.toNat_of_nonneg (typeII_top_gram_pos t).le
    have hmI : 0 < (m : ℤ) := by rw [hmZ]; exact typeII_top_gram_pos t
    have hm : 0 < m := by exact_mod_cast hmI
    have hD : (q : ℤ) ∣ gramMatrix t 1 1 := bottom_gram_of_root_translation_dvd hr γ
    obtain ⟨d, hd⟩ := hD
    have hDet : (m : ℤ) * gramMatrix t 1 1 - z ^ 2 = 1 := by
      rw [hmZ]
      simpa only [z, Matrix.det_fin_two, gram_symmetric_entry, ← pow_two] using gram_det_one t
    have hroot : (m : ℤ) * (q : ℤ) ∣ z ^ 2 + 1 := by
      refine ⟨d, ?_⟩
      rw [mul_assoc, ← hd]
      linarith only [hDet]
    have hCut : m ∉ T ∨ z ∉ S := by
      by_contra! h
      apply hγ ((gram_root_coset_mem_iff r L γ).mpr ?_)
      apply (hL t).mpr
      exact ⟨(m, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h, hroot⟩,
        Prod.ext hmZ rfl⟩
    change W (gramTopCoordinates (lowerTranslation u * t)) = 0
    rw [lower_translation_top_gram_coordinates]
    change W (gramMatrix t 0 0, z + u * gramMatrix t 0 0) = 0
    rw [← hmZ]
    exact hW m hm z hCut
  have hR : (lowerTranslation (-(r.val : ℤ)))⁻¹ = R := by
    rw [← root_lower_translation_inv r, inv_inv]
  simp_rw [hR]
  change (∑ g ∈ gramRootCosetMatrices r L, F g) = ∑' γ : CongruenceSubgroup.Gamma0 q, F γ.val
  exact (finite_sum_eq_subgroup_tsum _ (fun _ => gram_root_coset_matrices_mem r L) F hZero).symm

end

noncomputable section
open MeasureTheory
open LpfBaselineRootPhases
open scoped Classical MatrixGroups SchwartzMap FourierTransform ContDiff

private def typeIIPhysicalShear (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (hw₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Set.Icc 1 2) (hψ : ContDiff ℝ ∞ ψ)
    (M R S : ℝ) (p : ℤ × ℤ) : 𝓢(ℝ, ℂ) :=
  typeIIShearWindow w₁ w₂ hw₂ hψ
    ((((p.2 : ℝ) / R, (p.2 : ℝ) / S), (Real.log (10 * ((p.1 : ℝ) / M)), (p.1 : ℝ) / M)))

private theorem typeII_physical_shear_value (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (hw₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Set.Icc 1 2) (hψ : ContDiff ℝ ∞ ψ)
    {M R S : ℝ} (hM : 0 < M) (hS : 0 < S) (p : ℤ × ℤ) (hp : 0 < p.1) (b : ℝ) :
    typeIIPhysicalShear w₁ w₂ hw₂ hψ M R S p (b / (10 * S / M)) =
      w₁ ((p.2 : ℝ) / R) * ψ ((p.1 : ℝ) / M) * w₂ (((p.2 : ℝ) + (p.1 : ℝ) * b) / S) := by
  have hp' : 0 < (p.1 : ℝ) := by exact_mod_cast hp
  change w₁ ((p.2 : ℝ) / R) * ψ ((p.1 : ℝ) / M) *
    w₂ ((p.2 : ℝ) / S + Real.exp (Real.log (10 * ((p.1 : ℝ) / M))) * (b / (10 * S / M))) = _
  rw [Real.exp_log (by positivity)]
  congr 2
  field_simp [hM.ne', hS.ne'] <;> ring

private theorem typeII_physical_shear_eq_zero (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (hw₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Set.Icc 1 2) (hψ : ContDiff ℝ ∞ ψ)
    (M R S : ℝ) (p : ℤ × ℤ)
    (h : ψ ((p.1 : ℝ) / M) = 0 ∨ w₁ ((p.2 : ℝ) / R) = 0) :
    typeIIPhysicalShear w₁ w₂ hw₂ hψ M R S p = 0 := by
  ext t
  change w₁ ((p.2 : ℝ) / R) * ψ ((p.1 : ℝ) / M) *
    w₂ ((p.2 : ℝ) / S + Real.exp (Real.log (10 * ((p.1 : ℝ) / M))) * t) = 0
  rcases h with h | h <;> simp only [h, zero_mul, mul_zero]

set_option maxHeartbeats 1000000 in

theorem typeII_physical_fourier_automorphic_identity {q : ℕ} (hq : 0 < q)
    (V : Finset ℤ) (T : Finset ℕ) (hT : ∀ m ∈ T, 0 < m) (Z : ℤ → Finset ℤ)
    (u : ℤ → ℤ) (b : ℤ → ℝ) (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (hw₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Set.Icc 1 2) (hψ : ContDiff ℝ ∞ ψ)
    {M R S : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hCut : ∀ v ∈ V, ∀ m : ℕ, 0 < m → ∀ z : ℤ, (m ∉ T ∨ z ∉ Z v) →
      ψ ((m : ℝ) / M) = 0 ∨ w₁ (((z + u v * (m : ℤ) : ℤ) : ℝ) / R) = 0) :
    let W := 10 * S / M
    let F := typeIIPhysicalShear w₁ w₂ hw₂ hψ M R S
    4 * (∑ v ∈ V, ∑ p ∈ typeIIPairRootBox q T (Z v),
      let z := ((p.2 + u v * (p.1 : ℤ) : ℤ) : ℝ)
      w₁ (z / R) * ψ ((p.1 : ℝ) / M) * w₂ ((z + (p.1 : ℝ) * b v) / S)) =
      ∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) *
        ∑ v ∈ V, physicalFourierPhase ξ (b v) *
          ∑ r ∈ quadraticRoots q, ∑' γ : CongruenceSubgroup.Gamma0 q,
            normalizedFourierWindow (F (gramTopCoordinates
              (lowerTranslation (u v) * (γ.val * rootLowerTranslation r)))) (W * ξ) := by
  intro W F
  have hW : 0 < W := by dsimp only [W]; positivity
  let f (v : ℤ) (p : ℕ × ℤ) := F ((p.1 : ℤ), p.2 + u v * (p.1 : ℤ))
  have hPt (v : ℤ) (p : ℕ × ℤ) (hp : p ∈ typeIIPairRootBox q T (Z v)) :
      f v p (b v / W) =
        let z := ((p.2 + u v * (p.1 : ℤ) : ℤ) : ℝ)
        w₁ (z / R) * ψ ((p.1 : ℝ) / M) * w₂ ((z + (p.1 : ℝ) * b v) / S) := by
    have hp₀ : 0 < p.1 := hT _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    change F ((p.1 : ℤ), p.2 + u v * (p.1 : ℤ)) (b v / W) = _
    simpa only [F, W, Int.cast_natCast] using typeII_physical_shear_value w₁ w₂ hw₂ hψ hM hS
      ((p.1 : ℤ), p.2 + u v * (p.1 : ℤ)) (show 0 < (p.1 : ℤ) by exact_mod_cast hp₀) (b v)
  have hRow (v : ℤ) (hv : v ∈ V) (ξ : ℝ) :
      4 * (∑ p ∈ typeIIPairRootBox q T (Z v), normalizedFourierWindow (f v p) (W * ξ)) =
        ∑ r ∈ quadraticRoots q, ∑' γ : CongruenceSubgroup.Gamma0 q,
          normalizedFourierWindow (F (gramTopCoordinates
            (lowerTranslation (u v) * (γ.val * rootLowerTranslation r)))) (W * ξ) := by
    refine typeII_shifted_top_gram_automorphic_sum hq T hT (Z v) (u v)
      (fun p => normalizedFourierWindow (F p) (W * ξ)) ?_
    intro m hm z hz
    have hF : F ((m : ℤ), z + u v * (m : ℤ)) = 0 := by
      apply typeII_physical_shear_eq_zero
      simpa only [Int.cast_natCast] using hCut v hv m hm z hz
    have hZero : 𝓕 (0 : 𝓢(ℝ, ℂ)) = (0 : 𝓢(ℝ, ℂ)) :=
      (SchwartzMap.fourierTransformCLM ℂ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)).map_zero
    simp only [hF, normalizedFourierWindow, hZero, SchwartzMap.zero_apply, mul_zero]
  have hInt := finite_physical_shear_inversion V (fun v => typeIIPairRootBox q T (Z v)) f b hW
  have hWeights : (∑ v ∈ V, ∑ p ∈ typeIIPairRootBox q T (Z v), f v p (b v / W)) =
      (∑ v ∈ V, ∑ p ∈ typeIIPairRootBox q T (Z v),
        let z := ((p.2 + u v * (p.1 : ℤ) : ℤ) : ℝ)
        w₁ (z / R) * ψ ((p.1 : ℝ) / M) * w₂ ((z + (p.1 : ℝ) * b v) / S)) :=
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl (hPt v)
  rw [← hWeights, ← hInt, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [mul_left_comm (4 : ℂ), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [mul_left_comm (4 : ℂ), hRow v hv]

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open Set
open scoped ContDiff SchwartzMap Topology

private abbrev ShearNormalizedParams := (ℝ × ℝ) × (UnskewCoordinates × ℝ)

end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

private def shearIntegrate (G : UnskewCoordinates × ℝ → ℂ) (p : UnskewCoordinates) : ℂ :=
  ∫ t in Icc (-1 : ℝ) 1, G (p, t)

end

noncomputable section
open scoped SchwartzMap FourierTransform

private noncomputable def normalizedFourierWindow (w : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℂ :=
  ((1 + ξ ^ 2 : ℝ) : ℂ) * (𝓕 w) ξ

end

noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff

private def shearFourierFrequencyUnit : ℂ := (2 * (Real.pi : ℂ)) * Complex.I

private def shearFourierAbsorption (w : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  w + (shearFourierFrequencyUnit ^ 2)⁻¹ • SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ w)

private theorem shear_fourier_deriv_at (w : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕 (SchwartzMap.derivCLM ℂ ℂ w)) ξ = shearFourierFrequencyUnit * (ξ : ℂ) * (𝓕 w) ξ := by
  have hD : Integrable (deriv (w : ℝ → ℂ)) := (SchwartzMap.derivCLM ℂ ℂ w).integrable
  have he : ⇑(SchwartzMap.derivCLM ℂ ℂ w) = deriv (w : ℝ → ℂ) :=
    funext (SchwartzMap.derivCLM_apply ℂ w)
  have h := congrFun (Real.fourier_deriv (E := ℂ) w.integrable w.differentiable hD) ξ
  simpa only [shearFourierFrequencyUnit, SchwartzMap.fourier_coe, he, smul_eq_mul] using h

theorem normalized_shear_fourier_absorption (w : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    normalizedFourierWindow w ξ = (𝓕 (shearFourierAbsorption w)) ξ := by
  let L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ
  change normalizedFourierWindow w ξ = L (shearFourierAbsorption w) ξ
  unfold shearFourierAbsorption normalizedFourierWindow
  rw [map_add, map_smul, SchwartzMap.add_apply, SchwartzMap.smul_apply]
  change ((1 + ξ ^ 2 : ℝ) : ℂ) * (𝓕 w) ξ =
    (𝓕 w) ξ + (shearFourierFrequencyUnit ^ 2)⁻¹ * (𝓕 (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ w))) ξ
  rw [shear_fourier_deriv_at, shear_fourier_deriv_at, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  have hF : shearFourierFrequencyUnit ≠ 0 := by
    unfold shearFourierFrequencyUnit
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [hF] <;> ring

private theorem shear_fourier_absorption_zero {w : 𝓢(ℝ, ℂ)} {t : ℝ}
    (ht : t ∉ tsupport (w : ℝ → ℂ)) : shearFourierAbsorption w t = 0 := by
  have hw : w t = 0 := notMem_tsupport_iff_eventuallyEq.mp ht |>.eq_of_nhds
  have hd : deriv (deriv (w : ℝ → ℂ)) t = 0 := deriv_of_notMem_tsupport (fun h => ht (tsupport_deriv_subset h))
  have hD : ⇑(SchwartzMap.derivCLM ℂ ℂ w) = deriv (w : ℝ → ℂ) := funext (SchwartzMap.derivCLM_apply ℂ w)
  rw [shearFourierAbsorption, SchwartzMap.add_apply, SchwartzMap.smul_apply, SchwartzMap.derivCLM_apply, hD, hw, hd,
    smul_zero, add_zero]

private def shearFourierPhase (ξ t : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I)

private theorem shear_fourier_phase_norm (ξ t : ℝ) : ‖shearFourierPhase ξ t‖ = 1 := by
  unfold shearFourierPhase
  rw [mul_comm]
  exact Complex.norm_exp_I_mul_ofReal _

theorem normalized_shear_fourier_on_compact_interval (w : 𝓢(ℝ, ℂ))
    (hw : tsupport (w : ℝ → ℂ) ⊆ Icc (-1 : ℝ) 1) (ξ : ℝ) :
    normalizedFourierWindow w ξ = ∫ t in Icc (-1 : ℝ) 1, shearFourierPhase ξ t * shearFourierAbsorption w t := by
  rw [normalized_shear_fourier_absorption, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)).symm
  change shearFourierPhase ξ t * shearFourierAbsorption w t = 0
  rw [shear_fourier_absorption_zero (fun h => ht (hw h)), mul_zero]

end

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

private def shearFourierFamily (A : ShearNormalizedParams → ℂ) (c : ℝ × ℝ) (ξ : ℝ) (p : UnskewCoordinates) : ℂ :=
  shearIntegrate (fun z => shearFourierPhase ξ z.2 * A (c, z)) p

private theorem shear_fourier_family_common_bound {A : ShearNormalizedParams → ℂ} (hA : Continuous A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ (ξ : ℝ), ∀ p ∈ normalizedWindowRectangle,
      ‖shearFourierFamily A c ξ p‖ ≤ C := by
  let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let T := Icc (-1 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hP : IsCompact normalizedWindowRectangle := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hT : IsCompact T := isCompact_Icc
  obtain ⟨B, hB⟩ := (hS.prod (hP.prod hT)).bddAbove_image hA.norm.continuousOn
  let μ : Measure ℝ := volume.restrict T
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hT.measure_lt_top.ne
  refine ⟨C * μ.real univ, by positivity, ?_⟩
  intro c hc ξ p hp
  change ‖∫ t, shearFourierPhase ξ t * A (c, (p, t)) ∂μ‖ ≤ C * μ.real univ
  apply norm_integral_le_of_norm_le_const
  filter_upwards [self_mem_ae_restrict (μ := volume) (show MeasurableSet T from measurableSet_Icc)] with t ht
  rw [norm_mul, shear_fourier_phase_norm, one_mul]
  exact (hB ⟨(c, (p, t)), ⟨hc, hp, ht⟩, rfl⟩).trans (le_max_right _ _)

end

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

private def parametricShearTimeDerivative (A : ShearNormalizedParams → ℂ) (z : ShearNormalizedParams) : ℂ :=
  fderiv ℝ A z (0, (0, 1))

private theorem parametric_shear_time_derivative_smooth {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (parametricShearTimeDerivative A) :=
  (hA.fderiv_right (by simp)).clm_apply contDiff_const

private theorem parametric_shear_time_derivative_eq {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A)
    (c : ℝ × ℝ) (p : UnskewCoordinates) (t : ℝ) :
    parametricShearTimeDerivative A (c, (p, t)) = deriv (fun u => A (c, (p, u))) t := by
  have h : HasDerivAt (fun u : ℝ => (c, (p, u))) (0, (0, 1)) t :=
    (hasDerivAt_const t c).prodMk ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  exact ((hA.differentiable (by simp) (c, (p, t))).hasFDerivAt.comp_hasDerivAt t h).deriv.symm

private def absorbedShearAmplitude (A : ShearNormalizedParams → ℂ) (z : ShearNormalizedParams) : ℂ :=
  A z + (shearFourierFrequencyUnit ^ 2)⁻¹ • parametricShearTimeDerivative (parametricShearTimeDerivative A) z

private theorem absorbed_shear_amplitude_smooth {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (absorbedShearAmplitude A) :=
  hA.add ((parametric_shear_time_derivative_smooth (parametric_shear_time_derivative_smooth hA)).const_smul _)

private theorem absorbed_shear_amplitude_eq_of_slice {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) (c : ℝ × ℝ) (p : UnskewCoordinates) (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, A (c, (p, t)) = w t) (t : ℝ) :
    absorbedShearAmplitude A (c, (p, t)) = shearFourierAbsorption w t := by
  have hD : (fun u => parametricShearTimeDerivative A (c, (p, u))) =
      ⇑(SchwartzMap.derivCLM ℂ ℂ w) := by
    funext u
    rw [parametric_shear_time_derivative_eq hA, funext hw, SchwartzMap.derivCLM_apply]
  unfold absorbedShearAmplitude shearFourierAbsorption
  rw [parametric_shear_time_derivative_eq (parametric_shear_time_derivative_smooth hA), hD, hw,
    SchwartzMap.add_apply, SchwartzMap.smul_apply, SchwartzMap.derivCLM_apply]

private theorem absorbed_shear_amplitude_eq_zero_of_slice {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) (c : ℝ × ℝ) (p : UnskewCoordinates) (h : ∀ t, A (c, (p, t)) = 0) (t : ℝ) :
    absorbedShearAmplitude A (c, (p, t)) = 0 := by
  rw [absorbed_shear_amplitude_eq_of_slice hA c p 0 (fun t => by simpa using h t)]
  simp [shearFourierAbsorption]

private theorem shear_fourier_family_spatial_support {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) {c : ℝ × ℝ} {ξ : ℝ}
    (hS : Function.support (fun z : UnskewCoordinates × ℝ => A (c, z)) ⊆
      unskewedWindowStrip ×ˢ Icc (-1 : ℝ) 1) :
    Function.support (shearFourierFamily (absorbedShearAmplitude A) c ξ) ⊆ unskewedWindowStrip := by
  intro p hp
  by_contra hn
  have hZ (t : ℝ) : A (c, (p, t)) = 0 := not_ne_iff.mp fun h => hn (hS h).1
  apply hp
  unfold shearFourierFamily shearIntegrate
  simp only [absorbed_shear_amplitude_eq_zero_of_slice hA c p hZ, mul_zero, integral_zero]

private theorem shear_fourier_family_on_physical_slice {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) (c : ℝ × ℝ) (p : UnskewCoordinates) (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, A (c, (p, t)) = w t)
    (hS : Function.support (fun z : UnskewCoordinates × ℝ => A (c, z)) ⊆
      unskewedWindowStrip ×ˢ Icc (-1 : ℝ) 1) (ξ : ℝ) :
    shearFourierFamily (absorbedShearAmplitude A) c ξ p = normalizedFourierWindow w ξ := by
  have hT : tsupport (w : ℝ → ℂ) ⊆ Icc (-1 : ℝ) 1 := by
    apply closure_minimal _ isClosed_Icc
    exact fun t ht => (hS (show A (c, (p, t)) ≠ 0 from (hw t).symm ▸ ht)).2
  rw [normalized_shear_fourier_on_compact_interval w hT]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change shearFourierPhase ξ t * absorbedShearAmplitude A (c, (p, t)) = shearFourierPhase ξ t * shearFourierAbsorption w t
    rw [absorbed_shear_amplitude_eq_of_slice hA c p w hw t]

end

noncomputable section
open Filter Set MeasureTheory LpfBaselineRootPhases
open scoped SchwartzMap FourierTransform ContDiff Topology

private noncomputable def scaledFourierKernel (W ξ : ℝ) : ℝ :=
  W * (1 + (W * ξ) ^ 2)⁻¹

theorem scaled_fourier_kernel_mass {W : ℝ} (hW : 0 < W) :
    Integrable (scaledFourierKernel W) ∧ (∫ ξ : ℝ, scaledFourierKernel W ξ) = Real.pi := by
  constructor
  · exact (integrable_inv_one_add_mul_sq hW.ne').const_mul W
  · simp only [scaledFourierKernel, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos hW]
    field_simp [hW.ne']

private theorem norm_normalized_fourier_window_le (w : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ‖normalizedFourierWindow w ξ‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (𝓕 w) + SchwartzMap.seminorm ℂ 2 0 (𝓕 w) := by
  have h₀ := SchwartzMap.norm_le_seminorm ℂ (𝓕 w) ξ
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 w) 2 ξ
  rw [Real.norm_eq_abs, sq_abs] at h₂
  unfold normalizedFourierWindow
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul]
  exact add_le_add h₀ h₂

theorem scaled_fourier_window_inversion (w : 𝓢(ℝ, ℂ)) {W : ℝ} (hW : 0 < W) (u : ℝ) :
    (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * normalizedFourierWindow w (W * ξ) *
      Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)) = w (u / W) := by
  have ha := inv_pos.mpr hW
  let v := rescale w W⁻¹ ha.ne'
  have hF (ξ : ℝ) : (𝓕 v) ξ = (W : ℂ) * (𝓕 w) (W * ξ) := by
    dsimp only [v]
    rw [fourier_rescale w ha, inv_inv, div_inv_eq_mul, mul_comm ξ]
  have hvF : Integrable (𝓕 (v : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 v).integrable
  have hI := v.integrable.fourierInv_fourier_eq hvF (v.continuous.continuousAt (x := u))
  rw [Real.fourierInv_eq'] at hI
  have hI' : (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I) * (𝓕 v) ξ) =
      v u := by simpa only [← SchwartzMap.fourier_coe, Real.inner_apply, mul_assoc, smul_eq_mul] using hI
  have hV : v u = w (u / W) := by
    dsimp only [v]
    rw [rescale_apply, div_eq_mul_inv, mul_comm W⁻¹ u]
  rw [← hV, ← hI']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [hF]
  unfold normalizedFourierWindow scaledFourierKernel
  push_cast
  have hn : (1 + ((W : ℂ) * (ξ : ℂ)) ^ 2) ≠ 0 := by
    exact_mod_cast (show (1 + (W * ξ) ^ 2 : ℝ) ≠ 0 by positivity)
  rw [mul_pow] at hn ⊢
  field_simp [hn] <;> ring

end

noncomputable section
open Filter Set MeasureTheory LpfBaselineRootPhases
open scoped SchwartzMap FourierTransform ContDiff Topology

private noncomputable def typeIIShearFunction (w₁ w₂ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ)
    (v : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) : ℂ :=
  w₁ v.1.1.1 * ψ v.1.2.2 * w₂ (v.1.1.2 + Real.exp v.1.2.1 * v.2)

private theorem typeII_shear_function_smooth (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (typeIIShearFunction w₁ w₂ ψ) := by
  have h₁ : ContDiff ℝ ∞ (fun v : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => v.1.1.1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun v : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => v.1.2.2) := by fun_prop
  have h₃ : ContDiff ℝ ∞ (fun v : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      v.1.1.2 + Real.exp v.1.2.1 * v.2) := by fun_prop
  exact (((w₁.smooth ⊤).comp h₁).mul (hψ.comp h₂)).mul ((w₂.smooth ⊤).comp h₃)

private theorem typeII_shear_function_support (w₁ w₂ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ)
    (hw₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Set.Icc 1 2) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    Function.support (fun t => typeIIShearFunction w₁ w₂ ψ (p, t)) ⊆
      Set.Icc ((1 - p.1.2) / Real.exp p.2.1) ((2 - p.1.2) / Real.exp p.2.1) := by
  intro t ht
  have ht' : p.1.2 + Real.exp p.2.1 * t ∈ Function.support (w₂ : ℝ → ℂ) := by
    change w₂ _ ≠ 0
    intro h
    apply ht
    simp [typeIIShearFunction, h]
  have h := hw₂ ht'
  have hP := Real.exp_pos p.2.1
  exact ⟨(div_le_iff₀ hP).2 (by linarith only [h.1]),
    (le_div_iff₀ hP).2 (by linarith only [h.2])⟩

private noncomputable def typeIIShearWindow (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (hw₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Set.Icc 1 2) (hψ : ContDiff ℝ ∞ ψ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : 𝓢(ℝ, ℂ) := by
  let f (t : ℝ) := typeIIShearFunction w₁ w₂ ψ (p, t)
  have hSupp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (typeII_shear_function_support w₁ w₂ ψ hw₂ p) isClosed_Icc)
  have hSl : ContDiff ℝ ∞ (fun t : ℝ => (p, t)) := contDiff_const.prodMk contDiff_id
  exact hSupp.toSchwartzMap ((typeII_shear_function_smooth w₁ w₂ hψ).comp hSl)

end

noncomputable section
open Filter Set MeasureTheory LpfBaselineRootPhases
open scoped SchwartzMap FourierTransform ContDiff Topology

theorem typeII_iwasawa_normalized_coordinates {A B C Q T : ℝ}
    (hC : 0 < C) (hQ : 0 < Q) (hT : 0 < T) (hmat : A * C = B ^ 2 + 1) :
    let x := (B / C) / (Q / T)
    let y := (1 / C) / (Q / T ^ 2)
    B / T = x / y ∧ A / Q = x ^ 2 / y + (1 / T ^ 2) * y := by
  dsimp only
  constructor
  · field_simp [hC.ne', hQ.ne', hT.ne']
  · calc
      A / Q = (A * C) / (C * Q) := by field_simp [hC.ne', hQ.ne'] <;> ring
      _ = (B ^ 2 + 1) / (C * Q) := by rw [hmat]
      _ = _ := by field_simp [hC.ne', hQ.ne', hT.ne'] <;> ring

theorem typeII_iwasawa_normalized_support {x y k : ℝ} (hy : 0 < y)
    (hk : k ∈ Set.Icc 0 1) (ha : x / y ∈ Set.Icc 1 2)
    (hD : x ^ 2 / y + k * y ∈ Set.Icc 1 2) :
    x ∈ Set.Icc (1 / 5 : ℝ) 4 ∧ y ∈ Set.Icc (1 / 5 : ℝ) 2 := by
  let a := x / y
  have hX : a * y = x := by dsimp only [a]; field_simp [hy.ne']
  have h₁ : (1 : ℝ) ≤ a ^ 2 + k := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ha.1 2
    linarith only [h, hk.1]
  have h₂ : a ^ 2 + k ≤ 5 := by
    have h := pow_le_pow_left₀ (zero_le_one.trans ha.1) ha.2 2
    linarith only [h, hk.2]
  have hD' : x ^ 2 / y + k * y = (a ^ 2 + k) * y := by
    rw [← hX]
    field_simp [hy.ne']
  rw [hD'] at hD
  have hylo : (1 / 5 : ℝ) ≤ y := by
    have h := mul_le_mul_of_nonneg_right h₂ hy.le
    linarith only [h, hD.1]
  have hyhi : y ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right h₁ hy.le
    linarith only [h, hD.2]
  refine ⟨⟨?_, ?_⟩, ⟨hylo, hyhi⟩⟩
  · have h := mul_le_mul_of_nonneg_right ha.1 hy.le
    rw [hX] at h
    linarith only [hylo, h]
  · have h := mul_le_mul_of_nonneg_right ha.2 hy.le
    rw [hX] at h
    linarith only [hyhi, h]

end

noncomputable section
open Set
open scoped ContDiff SchwartzMap Topology

private def normalizedShearHeightCutoff (y : ℝ) : ℝ :=
  Real.smoothTransition (10 * y - 1)

private def normalizedShearPositiveHeight (y : ℝ) : ℝ :=
  let ρ := normalizedShearHeightCutoff y
  ρ * y + (1 - ρ) * (1 / 5)

private theorem normalized_shear_positive_height_pos (y : ℝ) : 0 < normalizedShearPositiveHeight y := by
  let ρ := normalizedShearHeightCutoff y
  have hρ₀ : 0 ≤ ρ := Real.smoothTransition.nonneg _
  have hρ₁ : ρ ≤ 1 := Real.smoothTransition.le_one _
  by_cases hy : y ≤ 1 / 10
  · have h : ρ = 0 := Real.smoothTransition.zero_of_nonpos (by change 10 * y - 1 ≤ 0; linarith only [hy])
    change 0 < ρ * y + (1 - ρ) * (1 / 5)
    rw [h]
    norm_num
  · have hy' : 1 / 10 ≤ y := (lt_of_not_ge hy).le
    have h₁ := mul_le_mul_of_nonneg_left hy' hρ₀
    have h₂ := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) / 10 ≤ 1 / 5) (sub_nonneg.mpr hρ₁)
    change 0 < ρ * y + (1 - ρ) * (1 / 5)
    linarith only [h₁, h₂]

private theorem normalized_shear_height_eq {y : ℝ} (hy : 1 / 5 ≤ y) :
    normalizedShearHeightCutoff y = 1 ∧ normalizedShearPositiveHeight y = y := by
  have h : normalizedShearHeightCutoff y = 1 :=
    Real.smoothTransition.one_of_one_le (by change 1 ≤ 10 * y - 1; linarith only [hy])
  exact ⟨h, by simp only [normalizedShearPositiveHeight, h, one_mul, sub_self, zero_mul, add_zero]⟩

private theorem normalized_shear_height_eq_of_pos
    {y : ℝ} (hρ : normalizedShearHeightCutoff y ≠ 0) (h : 1 / 5 ≤ normalizedShearPositiveHeight y) :
    1 / 5 ≤ y := by
  have hp := lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm hρ)
  change 1 / 5 ≤ normalizedShearHeightCutoff y * y +
    (1 - normalizedShearHeightCutoff y) * (1 / 5) at h
  exact (le_of_mul_le_mul_left (show normalizedShearHeightCutoff y * (1 / 5) ≤
    normalizedShearHeightCutoff y * y by linarith only [h]) hp)

private def normalizedTypeIIShearAmplitude (w₁ w₂ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ)
    (v : ShearNormalizedParams) : ℂ :=
  let y := normalizedShearPositiveHeight v.2.1.2.2
  let Q := v.2.1.2.1 / y
  let D := (Q ^ 2 + v.1.1) * y
  (normalizedShearHeightCutoff v.2.1.2.2 : ℂ) *
    (w₁ Q * ψ D * w₂ (v.1.2 * Q + 10 * D * v.2.2))

private theorem normalized_typeii_shear_amplitude_smooth (w₁ w₂ : 𝓢(ℝ, ℂ))
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (normalizedTypeIIShearAmplitude w₁ w₂ ψ) := by
  have hy : ContDiff ℝ ∞ (fun v : ShearNormalizedParams => v.2.1.2.2) := by fun_prop
  let Y (v : ShearNormalizedParams) := normalizedShearPositiveHeight v.2.1.2.2
  let Q (v : ShearNormalizedParams) := v.2.1.2.1 / Y v
  let D (v : ShearNormalizedParams) := (Q v ^ 2 + v.1.1) * Y v
  have hρ : ContDiff ℝ ∞ (fun v : ShearNormalizedParams => normalizedShearHeightCutoff v.2.1.2.2) := by
    unfold normalizedShearHeightCutoff
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul hy).sub contDiff_const)
  have hY : ContDiff ℝ ∞ Y := by
    unfold Y normalizedShearPositiveHeight
    exact (hρ.mul hy).add ((contDiff_const.sub hρ).mul contDiff_const)
  have hx : ContDiff ℝ ∞ (fun v : ShearNormalizedParams => v.2.1.2.1) := by fun_prop
  have hQ : ContDiff ℝ ∞ Q := hx.div hY (fun v => (normalized_shear_positive_height_pos _).ne')
  have hD : ContDiff ℝ ∞ D := by fun_prop
  have hW : ContDiff ℝ ∞ (fun v : ShearNormalizedParams => v.1.2 * Q v + 10 * D v * v.2.2) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hρ).mul ((((w₁.smooth ⊤).comp hQ).mul (hψ.comp hD)).mul
    ((w₂.smooth ⊤).comp hW))

private theorem normalized_typeii_shear_amplitude_support (w₁ w₂ : 𝓢(ℝ, ℂ))
    {ψ : ℝ → ℂ} (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2)
    (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2) (hψ : Function.support ψ ⊆ Icc 1 2)
    (c : ℝ × ℝ) (hc : c ∈ Icc 0 1 ×ˢ Icc 0 1) :
    Function.support (fun z : UnskewCoordinates × ℝ => normalizedTypeIIShearAmplitude w₁ w₂ ψ (c, z)) ⊆
      unskewedWindowStrip ×ˢ Icc (-1 : ℝ) 1 := by
  rintro ⟨⟨σ, x, y⟩, t⟩ ht
  let H := normalizedShearPositiveHeight y
  let Q := x / H
  let D := (Q ^ 2 + c.1) * H
  change (normalizedShearHeightCutoff y : ℂ) *
    (w₁ Q * ψ D * w₂ (c.2 * Q + 10 * D * t)) ≠ 0 at ht
  have hH : 0 < H := normalized_shear_positive_height_pos y
  have hQ : Q ∈ Icc (1 : ℝ) 2 := h₁ (fun h => ht (by simp [h]))
  have hD : D ∈ Icc (1 : ℝ) 2 := hψ (fun h => ht (by simp [h]))
  have hW : c.2 * Q + 10 * D * t ∈ Icc (1 : ℝ) 2 := h₂ (fun h => ht (by simp [h]))
  have hρ : normalizedShearHeightCutoff y ≠ 0 := fun h => ht (by rw [h, Complex.ofReal_zero, zero_mul])
  have hq₀ : 0 ≤ Q := zero_le_one.trans hQ.1
  have hU : Q ^ 2 + c.1 ≤ 5 := by
    have h := pow_le_pow_left₀ hq₀ hQ.2 2
    linarith only [h, hc.1.2]
  have hL : 1 ≤ Q ^ 2 + c.1 := by
    have h := pow_le_pow_left₀ zero_le_one hQ.1 2
    linarith only [h, hc.1.1]
  have hHlo : 1 / 5 ≤ H := (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    (by calc 1 ≤ D := hD.1
            _ ≤ H * 5 := by simpa only [D, mul_comm H] using mul_le_mul_of_nonneg_right hU hH.le)
  have hy : 1 / 5 ≤ y := normalized_shear_height_eq_of_pos hρ hHlo
  have he := (normalized_shear_height_eq hy).2
  change H = y at he
  have hHhi : H ≤ 2 := ((one_mul H).symm.trans_le (mul_le_mul_of_nonneg_right hL hH.le)).trans hD.2
  have hXY : Q * y = x := by rw [← he]; exact div_mul_cancel₀ _ hH.ne'
  have hx₀ : 1 / 5 ≤ x := calc
    _ ≤ Q * y := by simpa only [one_mul] using mul_le_mul hQ.1 hy (by norm_num) hq₀
    _ = _ := hXY
  have hx₁ : x ≤ 4 := calc
    _ = Q * y := hXY.symm
    _ ≤ 2 * 2 := mul_le_mul hQ.2 (he ▸ hHhi) (by linarith only [hy]) (by norm_num)
    _ = _ := by norm_num
  have hCQ : 0 ≤ c.2 * Q ∧ c.2 * Q ≤ 2 := ⟨mul_nonneg hc.2.1 hq₀,
    (mul_le_mul hc.2.2 hQ.2 hq₀ zero_le_one).trans_eq (one_mul _)⟩
  have hdt : -(2 : ℝ) ≤ 10 * D * t ∧ 10 * D * t ≤ 2 := by
    exact ⟨by linarith only [hCQ.2, hW.1], by linarith only [hCQ.1, hW.2]⟩
  have hD₀ : 0 < 10 * D := by linarith only [hD.1]
  refine ⟨⟨mem_univ _, ⟨hx₀, hx₁⟩, ⟨hy, he ▸ hHhi⟩⟩, ?_, ?_⟩
  · exact (le_of_mul_le_mul_left (show (10 * D) * (-1) ≤ (10 * D) * t by
      linarith only [hD.1, hdt.1]) hD₀)
  · exact (le_of_mul_le_mul_left (show (10 * D) * t ≤ (10 * D) * 1 by
      linarith only [hD.1, hdt.2]) hD₀)

end

noncomputable section
open MeasureTheory
open scoped SchwartzMap

private def physicalFourierPhase (ξ u : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)

private theorem physical_fourier_phase_norm (ξ u : ℝ) : ‖physicalFourierPhase ξ u‖ = 1 := by
  rw [physicalFourierPhase, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, Real.exp_zero]

open scoped FourierTransform in
private theorem scaled_fourier_window_integrable (f : 𝓢(ℝ, ℂ)) {W : ℝ} (hW : 0 < W) (u : ℝ) :
    Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ) *
      normalizedFourierWindow f (W * ξ) * physicalFourierPhase ξ u) := by
  let A := SchwartzMap.seminorm ℂ 0 0 (𝓕 f) + SchwartzMap.seminorm ℂ 2 0 (𝓕 f)
  have hn (ξ : ℝ) : 0 ≤ scaledFourierKernel W ξ := by
    unfold scaledFourierKernel
    positivity
  have hM : Continuous (normalizedFourierWindow f) := by
    unfold normalizedFourierWindow
    exact (by fun_prop : Continuous (fun ξ : ℝ => ((1 + ξ ^ 2 : ℝ) : ℂ))).mul (𝓕 f).continuous
  have hK : Continuous (scaledFourierKernel W) := by
    unfold scaledFourierKernel
    have h : Continuous (fun ξ : ℝ => 1 + (W * ξ) ^ 2) := by fun_prop
    exact continuous_const.mul (h.inv₀ fun ξ => (by positivity : 0 < 1 + (W * ξ) ^ 2).ne')
  have hF : Continuous (fun ξ : ℝ => physicalFourierPhase ξ u) := by
    unfold physicalFourierPhase
    fun_prop
  have hW₀ : Continuous (fun ξ : ℝ => W * ξ) := continuous_const.mul continuous_id
  have hCont := ((Complex.continuous_ofReal.comp hK).mul (hM.comp hW₀)).mul hF
  refine ((scaled_fourier_kernel_mass hW).1.mul_const A).mono' hCont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ξ => by
    rw [norm_mul, physical_fourier_phase_norm, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hn ξ)]
    exact mul_le_mul_of_nonneg_left (norm_normalized_fourier_window_le f (W * ξ)) (hn ξ)

theorem finite_physical_shear_inversion {ι κ : Type*} (V : Finset ι) (P : ι → Finset κ)
    (f : ι → κ → 𝓢(ℝ, ℂ)) (u : ι → ℝ) {W : ℝ} (hW : 0 < W) :
    (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) *
      ∑ v ∈ V, physicalFourierPhase ξ (u v) * ∑ p ∈ P v, normalizedFourierWindow (f v p) (W * ξ)) =
        ∑ v ∈ V, ∑ p ∈ P v, f v p (u v / W) := by
  let J (v : ι) (p : κ) (ξ : ℝ) := (scaledFourierKernel W ξ : ℂ) *
    normalizedFourierWindow (f v p) (W * ξ) * physicalFourierPhase ξ (u v)
  have hJ (v : ι) (p : κ) : Integrable (J v p) := scaled_fourier_window_integrable (f v p) hW (u v)
  have hInt := integral_finsetSum V
    (f := fun v ξ => ∑ p ∈ P v, J v p ξ)
    (fun v _ => integrable_finsetSum _ (fun p _ => hJ v p))
  calc
    _ = ∫ ξ : ℝ, ∑ v ∈ V, ∑ p ∈ P v, J v p ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      exact mul_right_comm _ _ _
    _ = ∑ v ∈ V, ∫ ξ : ℝ, ∑ p ∈ P v, J v p ξ := hInt
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [integral_finsetSum (P v) (fun p _ => hJ v p)]
      apply Finset.sum_congr rfl
      intro p hp
      exact scaled_fourier_window_inversion (f v p) hW (u v)

end

noncomputable section
open Set
open scoped MatrixGroups SchwartzMap ContDiff
private theorem typeii_shear_amplitude_at_gram (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (hψ : Function.support ψ ⊆ Icc 1 2)
    {A B C M R S : ℝ} (hC : 0 < C) (hM : 0 < M) (hR : 1 ≤ R) (hS : 0 < S)
    (hAC : A * C = B ^ 2 + 1) (t : ℝ) :
    let x := (B / C) / (M / R)
    let y := (1 / C) / (M / R ^ 2)
    normalizedTypeIIShearAmplitude w₁ w₂ ψ ((1 / R ^ 2, R / S), ((R⁻¹, x, y), t)) =
      w₁ (B / R) * ψ (A / M) * w₂ (B / S + 10 * (A / M) * t) := by
  intro x y
  have hR₀ := zero_lt_one.trans_le hR
  let k := 1 / R ^ 2
  have hx := (typeII_iwasawa_normalized_coordinates hC hM hR₀ hAC).1
  have hD := (typeII_iwasawa_normalized_coordinates hC hM hR₀ hAC).2
  have hY : 0 < y := by dsimp only [y]; positivity
  have hK : k ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < R ^ 2)).mpr
    (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hR 2)⟩
  by_cases hy : 1 / 5 ≤ y
  · have hC := normalized_shear_height_eq hy
    have he : ((x / y) ^ 2 + k) * y = A / M := by
      calc
        _ = x ^ 2 / y + k * y := by field_simp [hY.ne'] <;> ring
        _ = _ := hD.symm
    have hz : R / S * (B / R) = B / S := by field_simp [hR₀.ne', hS.ne']
    change (normalizedShearHeightCutoff y : ℂ) * (w₁ (x / normalizedShearPositiveHeight y) *
      ψ (((x / normalizedShearPositiveHeight y) ^ 2 + k) * normalizedShearPositiveHeight y) *
      w₂ (R / S * (x / normalizedShearPositiveHeight y) +
        10 * (((x / normalizedShearPositiveHeight y) ^ 2 + k) * normalizedShearPositiveHeight y) * t)) = _
    rw [hC.1, hC.2, he, ← hx, hz, Complex.ofReal_one, one_mul]
  · have hZ : w₁ (B / R) * ψ (A / M) = 0 := by
      by_contra h
      have h₁' := h₁ (show B / R ∈ Function.support (w₁ : ℝ → ℂ) from fun h' => h (by rw [h', zero_mul]))
      have hψ' := hψ (show A / M ∈ Function.support ψ from fun h' => h (by rw [h', mul_zero]))
      exact hy ((typeII_iwasawa_normalized_support hY hK (hx ▸ h₁') (hD ▸ hψ')).2.1)
    rw [hZ, zero_mul]
    by_contra h
    let y' := normalizedShearPositiveHeight y
    let Q := x / y'
    let D := (Q ^ 2 + k) * y'
    change (normalizedShearHeightCutoff y : ℂ) * (w₁ Q * ψ D * w₂ (R / S * Q + 10 * D * t)) ≠ 0 at h
    have hY' : 0 < y' := normalized_shear_positive_height_pos y
    have hρ : normalizedShearHeightCutoff y ≠ 0 := fun e => h (by rw [e, Complex.ofReal_zero, zero_mul])
    have hQ := h₁ (show Q ∈ Function.support (w₁ : ℝ → ℂ) from fun e => h (by simp [e]))
    have hD := hψ (show D ∈ Function.support ψ from fun e => h (by simp [e]))
    have hL : x ^ 2 / y' + k * y' = D := by dsimp only [D,Q]; field_simp [hY'.ne']
    exact hy (normalized_shear_height_eq_of_pos hρ
      (typeII_iwasawa_normalized_support hY' hK hQ (hL.symm ▸ hD)).2.1)

private theorem sl2_real_top_gram_relation (g : RealSL2) :
    let a := realTopGramEntry g
    let b := realCrossGramEntry g
    let d := g 1 0 ^ 2 + g 1 1 ^ 2
    let z := g • UpperHalfPlane.I
    0 < d ∧ 0 < a ∧ a * d = b ^ 2 + 1 ∧ z.re = b / d ∧ z.im = 1 / d := by
  intro a b d z
  obtain ⟨hX, hY⟩ := sl2_real_mobius_gram_coordinates g
  have hd : 0 < d := one_div_pos.mp (hY ▸ z.im_pos)
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have he : a * d = b ^ 2 + 1 := by
    have hf : a * d = b ^ 2 + (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 := by
      dsimp only [a, b, d, realTopGramEntry, realCrossGramEntry]
      ring
    rw [hf, hdet, one_pow]
  have ha : 0 < a := (mul_pos_iff_of_pos_right hd).1 (he.symm ▸ (by positivity : 0 < b ^ 2 + 1))
  exact ⟨hd,ha,he,hX,hY⟩

private def typeIIRealPhysicalShear (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2) (hψC : ContDiff ℝ ∞ ψ)
    (M R S a b : ℝ) : 𝓢(ℝ, ℂ) :=
  typeIIShearWindow w₁ w₂ h₂ hψC ((b / R, b / S), (Real.log (10 * (a / M)), a / M))

set_option maxHeartbeats 1800000 in
private theorem typeii_unskewed_fourier_frame_at_real_gram (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M R S : ℝ} (hM : 0 < M) (hR : 1 ≤ R) (hRS : R ≤ S) (g : RealSL2) (ξ : ℝ) :
    let D := diagonalSkewFrame (M / R) (div_pos hM (zero_lt_one.trans_le hR))
    let A := normalizedTypeIIShearAmplitude w₁ w₂ ψ
    let c := (1 / R ^ 2, R / S)
    unskewedFrameTest R (shearFourierFamily (absorbedShearAmplitude A) c ξ) (D⁻¹ * g) =
      normalizedFourierWindow (typeIIRealPhysicalShear w₁ w₂ h₂ hψC M R S
        (realTopGramEntry g) (realCrossGramEntry g)) ξ := by
  intro D A c
  let z := (D⁻¹ * g) • UpperHalfPlane.I
  let p : UnskewCoordinates := (R⁻¹, z.re, R * z.im)
  let a := realTopGramEntry g
  let b := realCrossGramEntry g
  let d : ℝ := g 1 0 ^ 2 + g 1 1 ^ 2
  have hR₀ := zero_lt_one.trans_le hR
  have hS := hR₀.trans_le hRS
  obtain ⟨hd, ha, hdet, hx, hy⟩ := sl2_real_top_gram_relation g
  have hShift : D • z = g • UpperHalfPlane.I := by
    change D • ((D⁻¹ * g) • UpperHalfPlane.I) = _
    rw [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
  have hDiag : (M / R : ℝ) * z.re = b / d ∧ (M / R : ℝ) * z.im = 1 / d := by
    have h := diagonal_skew_frame_action (div_pos hM hR₀) z
    change ((D • z : UpperHalfPlane) : ℂ) = (↑(M / R) : ℂ) * (z : ℂ) at h
    rw [hShift] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero] at hi
    change (g • UpperHalfPlane.I).re = (M / R) * z.re at hr
    change (g • UpperHalfPlane.I).im = (M / R) * z.im at hi
    exact ⟨hr.symm.trans hx, hi.symm.trans hy⟩
  have hCoord : p = (R⁻¹, (b / d) / (M / R), (1 / d) / (M / R ^ 2)) := by
    have hDiv : 0 < M / R := div_pos hM hR₀
    have hpr : z.re = (b / d) / (M / R) := (eq_div_iff hDiv.ne').mpr (by simpa only [mul_comm] using hDiag.1)
    have hpi : z.im = (1 / d) / (M / R) := (eq_div_iff hDiv.ne').mpr (by simpa only [mul_comm] using hDiag.2)
    dsimp only [p]
    rw [hpr, hpi]
    congr 2
    field_simp [hd.ne', hM.ne', hR₀.ne'] <;> ring
  have hc : c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < R ^ 2)).mpr
      (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hR 2)⟩,
      ⟨by positivity, (div_le_one hS).mpr hRS⟩⟩
  have hF := normalized_typeii_shear_amplitude_smooth w₁ w₂ hψC
  have hFS := normalized_typeii_shear_amplitude_support w₁ w₂ h₁ h₂ hψ c hc
  change shearFourierFamily (absorbedShearAmplitude A) c ξ p = _
  apply shear_fourier_family_on_physical_slice hF c p _ ?_ hFS ξ
  intro t
  rw [hCoord]
  change normalizedTypeIIShearAmplitude w₁ w₂ ψ
    ((1 / R ^ 2, R / S), ((R⁻¹, (b / d) / (M / R), (1 / d) / (M / R ^ 2)), t)) = _
  rw [typeii_shear_amplitude_at_gram w₁ w₂ h₁ hψ hd hM hR hS hdet]
  change w₁ (b / R) * ψ (a / M) * w₂ (b / S + 10 * (a / M) * t) =
    w₁ (b / R) * ψ (a / M) * w₂ (b / S + Real.exp (Real.log (10 * (a / M))) * t)
  rw [Real.exp_log (by positivity)]

end

noncomputable section
open scoped SchwartzMap
private def typeIIFourierFrameTest (w₁ w₂ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ) (R S ξ : ℝ) : RealSL2 → ℂ :=
  unskewedFrameTest R (shearFourierFamily (absorbedShearAmplitude (normalizedTypeIIShearAmplitude w₁ w₂ ψ))
    (1 / R ^ 2, R / S) ξ)

end

noncomputable section
open MeasureTheory Set LpfBaselineRootPhases

private theorem norm_integral_shear_kernel_le {W C : ℝ} (hW : 0 < W)
    (F : ℝ → ℂ) (hF : ∀ ξ, ‖F ξ‖ ≤ C) :
    ‖∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * F ξ‖ ≤ Real.pi * C := by
  have hMass := scaled_fourier_kernel_mass hW
  rw [← hMass.2, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hMass.1.mul_const C) (Filter.Eventually.of_forall fun ξ => ?_)
  have hK : 0 ≤ scaledFourierKernel W ξ := by unfold scaledFourierKernel; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (hF ξ) hK

private theorem scaled_physical_fourier_phase {W : ℝ} (hW : 0 < W) (ξ b : ℝ) :
    physicalFourierPhase (W * ξ) (b / W) = physicalFourierPhase ξ b := by
  unfold physicalFourierPhase
  congr 3
  field_simp [hW.ne'] <;> ring

private theorem integrable_shear_kernel_compact_parameter {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {K : Set T} (hK : MeasurableSet K) (hKm : μ K < ⊤)
    {W C : ℝ} (hW : 0 < W) (F : T → ℝ → ℂ)
    (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume))
    (hS : ∀ g ∉ K, ∀ ξ, F g ξ = 0) (hB : ∀ g ∈ K, ∀ ξ, ‖F g ξ‖ ≤ C) :
    Integrable (fun p : T × ℝ => (scaledFourierKernel W p.2 : ℂ) * F p.1 p.2) (μ.prod volume) := by
  have hV : Integrable (K.indicator (fun _ => C)) μ :=
    (integrableOn_const (μ := μ) hKm.ne).integrable_indicator hK
  have hK' : Integrable (scaledFourierKernel W) := (scaled_fourier_kernel_mass hW).1
  have hK'c : Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ)) := hK'.ofReal
  have hB' : Integrable (fun p : T × ℝ => K.indicator (fun _ => C) p.1 * scaledFourierKernel W p.2)
      (μ.prod volume) := hV.mul_prod hK'
  refine hB'.mono' (hK'c.aestronglyMeasurable.comp_snd.mul hF) (.of_forall fun p => ?_)
  obtain ⟨g,ξ⟩ := p
  have hk : 0 ≤ scaledFourierKernel W ξ := by unfold scaledFourierKernel; positivity
  by_cases hg : g ∈ K
  · simp only [indicator_of_mem hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hB g hg ξ) hk
  · simp only [indicator_of_notMem hg, hS g hg ξ, mul_zero, norm_zero, zero_mul, le_refl]

private theorem norm_fourier_difference_le {W C : ℝ} (hW : 0 < W) (S H : ℝ → ℂ)
    (hS : Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ) * S ξ))
    (hH : Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ) * H ξ))
    (hB : ∀ ξ, ‖S ξ - H ξ‖ ≤ C) :
    ‖(∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * S ξ) -
      (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * H ξ)‖ ≤ Real.pi * C := by
  rw [← integral_sub hS hH]
  simpa only [mul_sub] using norm_integral_shear_kernel_le hW (fun ξ => S ξ - H ξ) hB

end

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff MatrixGroups Topology ENNReal

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem continuous_shear_fourier_family_joint {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) (c : ℝ × ℝ) :
    Continuous (fun s : ℝ × UnskewCoordinates => shearFourierFamily A c s.1 s.2) := by
  let G (s : (ℝ × UnskewCoordinates) × ℝ) := shearFourierPhase s.1.1 s.2 * A (c, (s.1.2, s.2))
  have hPhase : ContDiff ℝ (1 : ℕ∞ω) (fun s : (ℝ × UnskewCoordinates) × ℝ =>
      shearFourierPhase s.1.1 s.2) := by
    unfold shearFourierPhase
    have he : ContDiff ℝ (1 : ℕ∞ω) (fun s : (ℝ × UnskewCoordinates) × ℝ => -2 * Real.pi * s.2 * s.1.1) := by
      fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp he).mul contDiff_const).cexp
  have hArg : ContDiff ℝ (1 : ℕ∞ω) (fun s : (ℝ × UnskewCoordinates) × ℝ => (c, (s.1.2, s.2))) := by
    fun_prop
  have hG : ContDiff ℝ (1 : ℕ∞ω) G := hPhase.mul ((hA.of_le (by simp)).comp hArg)
  have hh := ContDiff.parametric_integral (μ := (volume : Measure ℝ))
    (f := fun p t => G (p,t)) (s₀ := Icc (-1 : ℝ) 1) (n := (1 : ℕ∞))
    isCompact_Icc (Subset.rfl) isCompact_Icc.measure_lt_top.ne hG
  exact hh.continuous

private theorem compact_normalized_frame_region {Y : ℝ} (hY : 0 < Y) :
    ∃ K : Set RealSL2, IsCompact K ∧ ∀ g : RealSL2,
      (Y⁻¹, (g • UpperHalfPlane.I).re, Y * (g • UpperHalfPlane.I).im) ∈ unskewedWindowStrip → g ∈ K := by
  let δ := (1 : ℝ) / (5 * Y)
  have hδ : 0 < δ := by positivity
  let Q := Icc (1 / 5 : ℝ) 4 ×ˢ Icc δ (2 / Y)
  let j := upperHalfPlaneOfStrip hδ
  have hj : Continuous j := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : ℝ × ℝ => Complex.mk p.1 (max δ p.2))
    have hx := Complex.continuous_ofReal.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have hy₀ : Continuous (fun p : ℝ × ℝ => max δ p.2) := continuous_const.max continuous_snd
    have hy := Complex.continuous_ofReal.comp hy₀
    have he : (fun p : ℝ × ℝ => Complex.mk p.1 (max δ p.2)) =
        (Complex.ofReal ∘ Prod.fst) + (fun p : ℝ × ℝ => (↑(max δ p.2) : ℂ) * Complex.I) := by
      funext p
      simp only [Pi.add_apply, Function.comp_apply, Complex.mk_eq_add_mul_I]
    rw [he]
    exact hx.add (hy.mul_const Complex.I)
  let K := realSL2FrameHomeomorph.symm '' ((j '' Q) ×ˢ (univ : Set UpperHalfPlaneRotationGroup))
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  refine ⟨K, ((hQc.image hj).prod isCompact_univ).image realSL2FrameHomeomorph.symm.continuous, ?_⟩
  intro g hg
  let z := g • UpperHalfPlane.I
  have hh : δ ≤ z.im := by
    change 1 / (5 * Y) ≤ z.im
    rw [show (1 : ℝ) / (5 * Y) = (1 / 5) / Y by rw [div_div]]
    exact (div_le_iff₀ hY).2 (by simpa only [mul_comm] using hg.2.2.1)
  have hUpper : z.im ≤ 2 / Y := (le_div_iff₀ hY).2 (by simpa only [mul_comm] using hg.2.2.2)
  have hQ : upperHalfPlaneXY z ∈ Q := ⟨hg.2.1, hh,hUpper⟩
  exact ⟨realSL2FrameHomeomorph g,
    ⟨⟨upperHalfPlaneXY z, hQ, upperHalfPlane_strip_leftInv hδ hh⟩, mem_univ _⟩,
    realSL2FrameHomeomorph.left_inv g⟩

set_option maxHeartbeats 5000000 in
private theorem integrable_typeii_shear_frame_product {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A)
    {c : ℝ × ℝ} (hc : c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hS : Function.support (fun z : UnskewCoordinates × ℝ => A (c,z)) ⊆
      unskewedWindowStrip ×ˢ Icc (-1 : ℝ) 1) {Y W : ℝ} (hY : 1 ≤ Y) (hW : 0 < W) (b : ℝ) :
    Integrable (fun p : RealSL2 × ℝ => (scaledFourierKernel W p.2 : ℂ) *
      (physicalFourierPhase p.2 b * unskewedFrameTest Y
        (shearFourierFamily (absorbedShearAmplitude A) c (W * p.2)) p.1)) (realSL2FrameHaar.prod volume) := by
  let F (g : RealSL2) (ξ : ℝ) := physicalFourierPhase ξ b * unskewedFrameTest Y
      (shearFourierFamily (absorbedShearAmplitude A) c (W * ξ)) g
  obtain ⟨K, hK, hK'⟩ := compact_normalized_frame_region (zero_lt_one.trans_le hY)
  have hKm : realSL2FrameHaar K < ⊤ := hK.measure_lt_top
  obtain ⟨C, hC, hB⟩ := shear_fourier_family_common_bound (absorbed_shear_amplitude_smooth hA).continuous
  have hPhase : Continuous (fun ξ : ℝ => physicalFourierPhase ξ b) := by
    unfold physicalFourierPhase
    fun_prop
  have hCoord : Continuous (fun g : RealSL2 => (Y⁻¹, (g • UpperHalfPlane.I).re, Y * (g • UpperHalfPlane.I).im)) := by
    have hbase : Continuous (fun g : RealSL2 => g • UpperHalfPlane.I) := continuous_id.smul continuous_const
    exact continuous_const.prodMk ((UpperHalfPlane.continuous_re.comp hbase).prodMk
      (continuous_const.mul (UpperHalfPlane.continuous_im.comp hbase)))
  let coordinates (p : RealSL2 × ℝ) : ℝ × UnskewCoordinates :=
    (W * p.2, (Y⁻¹, (p.1 • UpperHalfPlane.I).re, Y * (p.1 • UpperHalfPlane.I).im))
  have hCoordinates : Continuous coordinates :=
    (continuous_const.mul continuous_snd).prodMk (hCoord.comp continuous_fst)
  have hFamily := (continuous_shear_fourier_family_joint (absorbed_shear_amplitude_smooth hA) c).comp hCoordinates
  have hT : Continuous (Function.uncurry F) := (hPhase.comp continuous_snd).mul hFamily
  change Integrable (fun p : RealSL2 × ℝ => (scaledFourierKernel W p.2 : ℂ) * F p.1 p.2)
    (realSL2FrameHaar.prod volume)
  refine integrable_shear_kernel_compact_parameter hK.isClosed.measurableSet hKm (C := C) hW F
    hT.aestronglyMeasurable ?_ ?_
  · intro g hg ξ
    have hi := shear_fourier_family_spatial_support (ξ := W * ξ) hA hS
    have hz : unskewedFrameTest Y (shearFourierFamily (absorbedShearAmplitude A) c (W * ξ)) g = 0 := by
      by_contra ha
      exact hg (hK' g (hi ha))
    simp only [F, hz, mul_zero]
  · intro g hg ξ
    let p : UnskewCoordinates := (Y⁻¹, (g • UpperHalfPlane.I).re, Y * (g • UpperHalfPlane.I).im)
    change ‖physicalFourierPhase ξ b * shearFourierFamily (absorbedShearAmplitude A) c (W * ξ) p‖ ≤ C
    rw [norm_mul, physical_fourier_phase_norm, one_mul]
    by_cases hp : p ∈ unskewedWindowStrip
    · exact hB c hc (W * ξ) p (normalized_window_mem_of_inv hY hp)
    · have he : shearFourierFamily (absorbedShearAmplitude A) c (W * ξ) p = 0 := by
        by_contra hn
        exact hp (shear_fourier_family_spatial_support hA hS hn)
      rw [he, norm_zero]
      exact hC

end

noncomputable section
open Filter MeasureTheory Set
open scoped MatrixGroups Topology ContDiff SchwartzMap ENNReal

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem integrable_upper_half_plane_of_top_gram {F : ℝ → ℝ → ℂ}
    (h : Integrable (fun g : RealSL2 => F (realTopGramEntry g) (realCrossGramEntry g)) realSL2FrameHaar) :
    Integrable (fun z : UpperHalfPlane => F (z.im⁻¹) (-(z.re / z.im))) := by
  let J (z : UpperHalfPlane) := F (z.im⁻¹) (-(z.re / z.im))
  let P (g : RealSL2) := J (g • UpperHalfPlane.I)
  have hRot : Integrable (fun g : RealSL2 => P (gramQuarterTurn * g)) realSL2FrameHaar :=
    h.congr (Filter.Eventually.of_forall fun g => by
      change F (realTopGramEntry g) (realCrossGramEntry g) = P (gramQuarterTurn * g)
      have hd := top_gram_coordinates_through_rotation g
      unfold P J
      rw [hd.1, hd.2])
  have hμ := (measurePreserving_mul_left realSL2FrameHaar gramQuarterTurn).integrable_comp_emb
    (Homeomorph.mulLeft gramQuarterTurn).toMeasurableEquiv.measurableEmbedding (g := P)
  have hP : Integrable P realSL2FrameHaar := hμ.mp hRot
  let V (p : UpperHalfPlane × UpperHalfPlaneRotationGroup) := J p.1
  have hV : Integrable V frameProductMeasure :=
    (real_sl2_frame_haar_measurePreserving.integrable_comp_emb
      realSL2FrameHomeomorph.toMeasurableEquiv.measurableEmbedding (g := V)).mp hP
  have hN : frameRotationHaar ≠ 0 := by
    intro he
    have hz : frameRotationHaar Set.univ = 1 := measure_univ
    rw [he] at hz
    simpa using hz
  exact Integrable.of_comp_fst hV hN

set_option maxHeartbeats 900000 in
private theorem typeii_fourier_frame_row_projection (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M R S : ℝ} (hM : 0 < M) (hR : 1 ≤ R) (hRS : R ≤ S) (u : ℝ) (g : RealSL2) :
    let W := 10 * S / M
    let T (ξ : ℝ) := typeIIFourierFrameTest w₁ w₂ ψ R S (W * ξ)
    let D := diagonalSkewFrame (M / R) (div_pos hM (zero_lt_one.trans_le hR))
    let a := realTopGramEntry (D * g)
    let b := realCrossGramEntry (D * g)
    (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * (physicalFourierPhase ξ u * T ξ g)) =
      w₁ (b / R) * ψ (a / M) * w₂ ((b + a * u) / S) := by
  intro W T D a b
  let A := normalizedTypeIIShearAmplitude w₁ w₂ ψ
  let c : ℝ × ℝ := (1 / R ^ 2, R / S)
  let F (a b : ℝ) := w₁ (b / R) * ψ (a / M) * w₂ ((b + a * u) / S)
  let J (ξ : ℝ) := (scaledFourierKernel W ξ : ℂ) * (physicalFourierPhase ξ u * T ξ g)
  have hS₀ := (zero_lt_one.trans_le hR).trans_le hRS
  have hW : 0 < W := by dsimp only [W]; positivity
  change (∫ ξ : ℝ, J ξ) = F a b
  let V := typeIIRealPhysicalShear w₁ w₂ h₂ hψC M R S a b
  have hAt (ξ : ℝ) : T ξ g = normalizedFourierWindow V (W * ξ) := by
    have h := typeii_unskewed_fourier_frame_at_real_gram w₁ w₂ h₁ h₂ hψC hψ hM hR hRS (D * g) (W * ξ)
    change unskewedFrameTest R (shearFourierFamily (absorbedShearAmplitude A) c (W * ξ))
      (D⁻¹ * (D * g)) = _ at h
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at h
  have hInv (ξ : ℝ) : J ξ =
      (scaledFourierKernel W ξ : ℂ) * normalizedFourierWindow V (W * ξ) * physicalFourierPhase ξ u := by
    unfold J
    rw [hAt]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hInv)]
  change (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * normalizedFourierWindow V (W * ξ) *
    Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)) = F a b
  rw [scaled_fourier_window_inversion V hW]
  have ha : 0 < a := (sl2_real_top_gram_relation (D * g)).2.1
  change w₁ (b / R) * ψ (a / M) * w₂ (b / S + Real.exp (Real.log (10 * (a / M))) * (u / W)) = F a b
  rw [Real.exp_log (by positivity)]
  have he : b / S + 10 * (a / M) * (u / W) = (b + a * u) / S := by
    dsimp only [W]
    field_simp [hM.ne', hS₀.ne'] <;> ring
  simpa only [F, he]

set_option maxHeartbeats 850000 in
private theorem haar_integral_of_physical_rows (D : RealSL2) {M : ℝ} (hM : 0 < M)
    (F : ℝ → ℝ → ℂ) (J : RealSL2 → ℝ → ℂ)
    (hJ : Integrable (Function.uncurry J) (realSL2FrameHaar.prod volume))
    (hRow : ∀ g, (∫ ξ : ℝ, J g ξ) = F (realTopGramEntry (D * g)) (realCrossGramEntry (D * g)))
    (hSupport : ∀ a ∉ Icc M (2 * M), ∀ b, F a b = 0) :
      (∫ ξ : ℝ, (∫ g : RealSL2, J g ξ ∂realSL2FrameHaar)) =
      ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ b : ℝ, F a b := by
  let U (g : RealSL2) := F (realTopGramEntry g) (realCrossGramEntry g)
  have hp := measurePreserving_mul_left realSL2FrameHaar D
  have hEmb := (Homeomorph.mulLeft D).toMeasurableEquiv.measurableEmbedding
  have hU : Integrable U realSL2FrameHaar := (hp.integrable_comp_emb hEmb (g := U)).mp
    (hJ.integral_prod_left.congr (Filter.Eventually.of_forall hRow))
  have hQ (a : ℝ) (ha : a ∉ Icc M (2 * M)) : (a⁻¹ : ℝ) • ∫ b : ℝ, F a b = 0 := by
    simp_rw [hSupport a ha]
    simp only [integral_zero, smul_zero]
  calc
    _ = ∫ g : RealSL2, (∫ ξ : ℝ, J g ξ) ∂realSL2FrameHaar := (integral_integral_swap hJ).symm
    _ = ∫ g : RealSL2, U (D * g) ∂realSL2FrameHaar := integral_congr_ae (Filter.Eventually.of_forall hRow)
    _ = ∫ g : RealSL2, U g ∂realSL2FrameHaar := hp.integral_comp hEmb U
    _ = ∫ a : ℝ in Ioi 0, (a⁻¹ : ℝ) • ∫ b : ℝ, F a b :=
      frame_haar_top_gram_integral F (integrable_upper_half_plane_of_top_gram hU)
    _ = _ := by
      let Q (a : ℝ) := (a⁻¹ : ℝ) • ∫ b : ℝ, F a b
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := Q) (s := Ioi 0)
          (fun a ha => hQ a (fun h => ha (hM.trans_le h.1))),
        setIntegral_eq_integral_of_forall_compl_eq_zero (f := Q) (s := Icc M (2 * M)) hQ]

set_option maxHeartbeats 2200000 in

private theorem typeii_fourier_haar_physical_projection (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M R S : ℝ} (hM : 0 < M) (hR : 1 ≤ R) (hRS : R ≤ S) (u : ℝ) :
    let W := 10 * S / M
    let T (ξ : ℝ) := typeIIFourierFrameTest w₁ w₂ ψ R S (W * ξ)
    Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ) * physicalFourierPhase ξ u *
      ∫ g : RealSL2, T ξ g ∂realSL2FrameHaar) ∧
    (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * physicalFourierPhase ξ u *
      ∫ g : RealSL2, T ξ g ∂realSL2FrameHaar) =
      ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) •
        ∫ b : ℝ, w₁ (b / R) * ψ (a / M) * w₂ ((b + a * u) / S) := by
  intro W T
  let A := normalizedTypeIIShearAmplitude w₁ w₂ ψ
  let c : ℝ × ℝ := (1 / R ^ 2, R / S)
  let F (a b : ℝ) := w₁ (b / R) * ψ (a / M) * w₂ ((b + a * u) / S)
  have hR₀ := zero_lt_one.trans_le hR
  have hS₀ := hR₀.trans_le hRS
  have hW : 0 < W := by dsimp only [W]; positivity
  let D := diagonalSkewFrame (M / R) (div_pos hM hR₀)
  have hc : c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < R ^ 2)).mpr
       (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hR 2)⟩,
      ⟨by positivity, (div_le_one hS₀).mpr hRS⟩⟩
  have hA : ContDiff ℝ ∞ A := normalized_typeii_shear_amplitude_smooth w₁ w₂ hψC
  have hSupport := normalized_typeii_shear_amplitude_support w₁ w₂ h₁ h₂ hψ c hc
  let J (g : RealSL2) (ξ : ℝ) := (scaledFourierKernel W ξ : ℂ) *
    (physicalFourierPhase ξ u * T ξ g)
  have hJ : Integrable (Function.uncurry J) (realSL2FrameHaar.prod volume) :=
    integrable_typeii_shear_frame_product (A := A) hA hc hSupport (Y := R) (W := W) hR hW u
  have hFactor (ξ : ℝ) : (∫ g : RealSL2, J g ξ ∂realSL2FrameHaar) =
      (scaledFourierKernel W ξ : ℂ) * physicalFourierPhase ξ u * ∫ g : RealSL2, T ξ g ∂realSL2FrameHaar := by
    simp only [J, mul_assoc, integral_const_mul]
  refine ⟨hJ.integral_prod_right.congr (Filter.Eventually.of_forall hFactor), ?_⟩
  have hv (g : RealSL2) : (∫ ξ : ℝ, J g ξ) = F (realTopGramEntry (D * g)) (realCrossGramEntry (D * g)) :=
    typeii_fourier_frame_row_projection w₁ w₂ h₁ h₂ hψC hψ hM hR hRS u g
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ => (hFactor ξ).symm)]
  apply haar_integral_of_physical_rows D hM F J hJ hv
  intro a ha b
  have hq : ψ (a / M) = 0 := by
    by_contra he
    have hh := hψ he
    exact ha ⟨by simpa only [one_mul] using (le_div_iff₀ hM).mp hh.1, (div_le_iff₀ hM).mp hh.2⟩
  simp only [F, hq, mul_zero, zero_mul]

end

end
end
end
end
end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open MeasureTheory Set Filter LpfBaselineRootPhases
open scoped MatrixGroups Topology ContDiff SchwartzMap FourierTransform ComplexConjugate

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 1600000 in
private theorem typeii_unskewed_fourier_frame_identification (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M R S : ℝ} (hM : 0 < M) (hR : 1 ≤ R) (hRS : R ≤ S) (g : SL2Z) (ξ : ℝ) :
    let D := diagonalSkewFrame (M / R) (div_pos hM (zero_lt_one.trans_le hR))
    let A := normalizedTypeIIShearAmplitude w₁ w₂ ψ
    let c := (1 / R ^ 2, R / S)
    unskewedFrameTest R (shearFourierFamily (absorbedShearAmplitude A) c ξ) (D⁻¹ * realHeegnerMatrix g) =
      normalizedFourierWindow (typeIIPhysicalShear w₁ w₂ h₂ hψC M R S (gramTopCoordinates g)) ξ := by
  have hA : realTopGramEntry (realHeegnerMatrix g) = (gramMatrix g 0 0 : ℤ) := by
    simp [realTopGramEntry, realHeegnerMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  have hB : realCrossGramEntry (realHeegnerMatrix g) = (gramMatrix g 0 1 : ℤ) := by
    simp [realCrossGramEntry, realHeegnerMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hWin : typeIIRealPhysicalShear w₁ w₂ h₂ hψC M R S
      (realTopGramEntry (realHeegnerMatrix g)) (realCrossGramEntry (realHeegnerMatrix g)) =
      typeIIPhysicalShear w₁ w₂ h₂ hψC M R S (gramTopCoordinates g) := by
    rw [hA, hB, typeIIRealPhysicalShear, typeIIPhysicalShear, gramTopCoordinates] <;> (ext t <;> rfl)
  have h := typeii_unskewed_fourier_frame_at_real_gram w₁ w₂ h₁ h₂ hψC hψ hM hR hRS (realHeegnerMatrix g) ξ
  dsimp only at h ⊢
  rwa [hWin] at h

end

noncomputable section
open Filter MeasureTheory Set LpfBaselineRootPhases
open scoped MatrixGroups Topology ContDiff SchwartzMap FourierTransform ComplexConjugate

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private def typeIIFourierLeftFrame (M R : ℝ) (hM : 0 < M) (hR : 0 < R) (u : ℤ) : RealSL2 :=
  (realHeegnerMatrix (lowerTranslation u))⁻¹ * diagonalSkewFrame (M / R) (div_pos hM hR)

private theorem typeii_frame_test_at_cutoff (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2)
    (q : ℕ) {M R S : ℝ} (hM : 0 < M) (hR : 1 ≤ R) (hRS : R ≤ S) (u : ℤ) (p : Fin q) (ξ : ℝ) :
    let W := typeIIFourierFrameTest w₁ w₂ ψ R S ξ
    let x := typeIIFourierLeftFrame M R hM (zero_lt_one.trans_le hR) u
    centeredFrameTestKernel q W (x, realHeegnerMatrix (rootLowerTranslation p)) =
      (∑' γ : CongruenceSubgroup.Gamma0 q, normalizedFourierWindow
        (typeIIPhysicalShear w₁ w₂ h₂ hψC M R S
          (gramTopCoordinates (lowerTranslation u * (γ.val * rootLowerTranslation p)))) ξ) -
      (∫ z, W z ∂realSL2FrameHaar) / ((realSL2FrameHaar (gamma0FrameDomain q)).toReal : ℂ) := by
  intro W x
  let D := diagonalSkewFrame (M / R) (div_pos hM (zero_lt_one.trans_le hR))
  have hF (γ : CongruenceSubgroup.Gamma0 q) :
      x⁻¹ * gamma0RealMatrix q γ * realHeegnerMatrix (rootLowerTranslation p) =
        D⁻¹ * realHeegnerMatrix (lowerTranslation u * (γ.val * rootLowerTranslation p)) := by
    change ((realHeegnerMatrix (lowerTranslation u))⁻¹ * D)⁻¹ *
      realHeegnerMatrix γ.val * realHeegnerMatrix (rootLowerTranslation p) = _
    rw [lpf_inverse_mul, inv_inv]
    simp only [realHeegnerMatrix, map_mul]
    group
  unfold centeredFrameTestKernel centeredAutomorphicKernel
  congr 1
  apply tsum_congr
  intro γ
  rw [hF]
  exact typeii_unskewed_fourier_frame_identification w₁ w₂ h₁ h₂ hψC hψ hM hR hRS _ ξ

end

end
end
end
end
end
noncomputable section
open MeasureTheory Filter Set LpfBaselineRootPhases
open scoped MatrixGroups Topology SchwartzMap FourierTransform ContDiff ComplexConjugate

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 2100000 in
private theorem integrable_typeii_physical_fourier_rows (q : ℕ) [NeZero q]
    (V : Finset ℤ) (T : Finset ℕ) (hT : ∀ m ∈ T, 0 < m) (Z : ℤ → Finset ℤ)
    (u : ℤ → ℤ) (b : ℤ → ℝ) (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2) (hψC : ContDiff ℝ ∞ ψ)
    {M R S : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hCut : ∀ v ∈ V, ∀ m : ℕ, 0 < m → ∀ z : ℤ, (m ∉ T ∨ z ∉ Z v) →
      ψ ((m : ℝ) / M) = 0 ∨ w₁ (((z + u v * (m : ℤ) : ℤ) : ℝ) / R) = 0) :
    let W := 10 * S / M
    let F := typeIIPhysicalShear w₁ w₂ h₂ hψC M R S
    Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ) *
      ∑ v ∈ V, physicalFourierPhase ξ (b v) *
        ∑ p ∈ quadraticRoots q, ∑' γ : CongruenceSubgroup.Gamma0 q,
          normalizedFourierWindow (F (gramTopCoordinates (lowerTranslation (u v) * (γ.val * rootLowerTranslation p))))
            (W * ξ)) := by
  intro W F
  have hW : 0 < W := by dsimp only [W]; positivity
  let Q (v : ℤ) (p : ℕ × ℤ) := F ((p.1 : ℤ), p.2 + u v * (p.1 : ℤ))
  let J (v : ℤ) (p : ℕ × ℤ) (ξ : ℝ) := (scaledFourierKernel W ξ : ℂ) *
    normalizedFourierWindow (Q v p) (W * ξ) * physicalFourierPhase ξ (b v)
  have hJ (v : ℤ) (p : ℕ × ℤ) : Integrable (J v p) := scaled_fourier_window_integrable (Q v p) hW (b v)
  have hI : Integrable (fun ξ : ℝ => ∑ v ∈ V, ∑ p ∈ typeIIPairRootBox q T (Z v), (4 : ℂ) * J v p ξ) :=
    integrable_finsetSum _ (fun v _ => integrable_finsetSum _ (fun p _ => (hJ v p).const_mul _))
  have hRow (v : ℤ) (hv : v ∈ V) (ξ : ℝ) :
      4 * (∑ p ∈ typeIIPairRootBox q T (Z v), normalizedFourierWindow (Q v p) (W * ξ)) =
        ∑ p ∈ quadraticRoots q, ∑' γ : CongruenceSubgroup.Gamma0 q,
          normalizedFourierWindow (F (gramTopCoordinates (lowerTranslation (u v) * (γ.val * rootLowerTranslation p))))
            (W * ξ) := by
    refine typeII_shifted_top_gram_automorphic_sum (Nat.pos_of_ne_zero (NeZero.ne q)) T hT (Z v) (u v)
      (fun p => normalizedFourierWindow (F p) (W * ξ)) ?_
    intro m hm z hz
    have hF : F ((m : ℤ), z + u v * (m : ℤ)) = 0 := by
      apply typeII_physical_shear_eq_zero
      simpa only [Int.cast_natCast] using hCut v hv m hm z hz
    simp only [hF, normalizedFourierWindow, FourierTransform.fourier_zero, SchwartzMap.zero_apply, mul_zero]
  refine hI.congr (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← hRow v hv ξ, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold J
  ring

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open scoped BigOperators

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

private def shearLiftDerivative (v : UnskewCoordinates → UnskewCoordinates)
    (G : UnskewCoordinates × ℝ → ℂ) (z : UnskewCoordinates × ℝ) : ℂ :=
  fderiv ℝ G z (v z.1, 0)

private theorem shear_slice_fderiv {G : UnskewCoordinates × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (p : UnskewCoordinates) (t : ℝ) :
    fderiv ℝ (fun p => G (p, t)) p =
      (fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inl ℝ UnskewCoordinates ℝ) := by
  let B := ContinuousLinearMap.inl ℝ UnskewCoordinates ℝ
  have hB : HasFDerivAt (fun q : UnskewCoordinates => (q, t)) B p := by
    have h := B.hasFDerivAt (x := p) |>.add_const (0, t)
    have he : (fun q : UnskewCoordinates => B q + (0, t)) = fun q => (q, t) := by
      funext q
      change (q + 0, (0 : ℝ) + t) = (q, t)
      simp
    rwa [he] at h
  exact ((hG.differentiable (by simp) (p, t)).hasFDerivAt.comp p hB).fderiv

theorem unskewed_derivative_shear_integral {G : UnskewCoordinates × ℝ → ℂ}
    (hG : ContDiff ℝ ∞ G) (v : UnskewCoordinates → UnskewCoordinates) :
    unskewedDerivative v (shearIntegrate G) = shearIntegrate (shearLiftDerivative v G) := by
  funext p
  let B := ContinuousLinearMap.inl ℝ UnskewCoordinates ℝ
  let F (q : UnskewCoordinates) (t : ℝ) := G (q, t)
  have hF' : Continuous (fun z : UnskewCoordinates × ℝ => fderiv ℝ (fun q => F q z.2) z.1) := by
    have he : (fun z : UnskewCoordinates × ℝ => fderiv ℝ (fun q => F q z.2) z.1) =
        fun z => (fderiv ℝ G z).comp B := funext fun z => shear_slice_fderiv hG z.1 z.2
    rw [he]
    have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
    exact hG'.continuous.clm_comp continuous_const
  have hCS (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : DifferentiableOn ℝ (fun q => F q t) univ := by
    have he : ContDiff ℝ ∞ (fun q : UnskewCoordinates => (q, t)) := contDiff_id.prodMk contDiff_const
    exact ((hG.comp he).differentiable (by simp)).differentiableOn
  have hFD := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
    (F := F) (x₀ := p) (u := univ) (k := Icc (-1 : ℝ) 1) (s := Icc (-1 : ℝ) 1)
    univ_mem isCompact_Icc measurableSet_Icc isCompact_Icc.measure_lt_top.ne Subset.rfl
    hG.continuous.continuousOn hCS hF'.continuousOn
  have he : fderiv ℝ (shearIntegrate G) p =
      ∫ t in Icc (-1 : ℝ) 1, fderiv ℝ (fun q => F q t) p := hFD.fderiv
  change (fderiv ℝ (shearIntegrate G) p) (v p) = _
  rw [he]
  let ev := ContinuousLinearMap.apply ℝ ℂ (v p)
  have hI : IntegrableOn (fun t => fderiv ℝ (fun q => F q t) p) (Icc (-1 : ℝ) 1) :=
    (hF'.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hEval := ev.integral_comp_comm hI
  change (∫ t in Icc (-1 : ℝ) 1, fderiv ℝ (fun q => F q t) p (v p)) =
    (∫ t in Icc (-1 : ℝ) 1, fderiv ℝ (fun q => F q t) p) (v p) at hEval
  rw [← hEval]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    change fderiv ℝ (fun q => G (q, t)) p (v p) = shearLiftDerivative v G (p, t)
    rw [shear_slice_fderiv hG p t]
    rfl)

end

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

private def parametricShearDerivative (v : UnskewCoordinates → UnskewCoordinates)
    (A : ShearNormalizedParams → ℂ) (z : ShearNormalizedParams) : ℂ :=
  fderiv ℝ A z (0, (v z.2.1, 0))

private def parametricShearAngular :=
  parametricShearDerivative (fun p => (0, 1 + p.2.1 ^ 2 - p.1 ^ 2 * p.2.2 ^ 2, 2 * p.2.1 * p.2.2))
private def parametricShearX := parametricShearDerivative (fun _ => (0, 1, 0))
private def parametricShearY := parametricShearDerivative (fun _ => (0, 0, 1))

private def parametricShearLaplacian (A : ShearNormalizedParams → ℂ) (z : ShearNormalizedParams) : ℂ :=
  -(z.2.1.2.2 ^ 2) • (z.2.1.1 ^ 2 • parametricShearX (parametricShearX A) z +
    parametricShearY (parametricShearY A) z)

private theorem parametric_shear_derivative_smooth {v : UnskewCoordinates → UnskewCoordinates}
    (hv : ContDiff ℝ ∞ v) {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (parametricShearDerivative v A) := by
  have h : ContDiff ℝ ∞ (fun z : ShearNormalizedParams => ((0 : ℝ × ℝ), (v z.2.1, (0 : ℝ)))) :=
    contDiff_const.prodMk ((hv.comp (contDiff_fst.comp contDiff_snd)).prodMk contDiff_const)
  exact (hA.fderiv_right (by simp)).clm_apply h

private theorem parametric_shear_angular_smooth {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (parametricShearAngular A) :=
  parametric_shear_derivative_smooth (by fun_prop) hA

private theorem parametric_shear_laplacian_smooth {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (parametricShearLaplacian A) := by
  have hs : ContDiff ℝ ∞ (fun z : ShearNormalizedParams => -(z.2.1.2.2 ^ 2)) := by fun_prop
  have hx₀ : ContDiff ℝ ∞ (fun _ : UnskewCoordinates => ((0, 1, 0) : UnskewCoordinates)) := contDiff_const
  have hy₀ : ContDiff ℝ ∞ (fun _ : UnskewCoordinates => ((0, 0, 1) : UnskewCoordinates)) := contDiff_const
  have hx : ContDiff ℝ ∞ (parametricShearX (parametricShearX A)) :=
    parametric_shear_derivative_smooth hx₀ (parametric_shear_derivative_smooth hx₀ hA)
  have hy : ContDiff ℝ ∞ (parametricShearY (parametricShearY A)) :=
    parametric_shear_derivative_smooth hy₀ (parametric_shear_derivative_smooth hy₀ hA)
  have hw : ContDiff ℝ ∞ (fun z : ShearNormalizedParams => z.2.1.1 ^ 2) := by fun_prop
  exact hs.smul ((hw.smul hx).add hy)

private theorem shear_fourier_slice_smooth (ξ : ℝ) : ContDiff ℝ ∞ (shearFourierPhase ξ) := by
  unfold shearFourierPhase
  have hr : ContDiff ℝ ∞ (fun t : ℝ => -2 * Real.pi * t * ξ) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).cexp

private theorem shear_phase_lift_derivative {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A)
    (v : UnskewCoordinates → UnskewCoordinates) (c : ℝ × ℝ) (ξ : ℝ) (z : UnskewCoordinates × ℝ) :
    shearLiftDerivative v (fun u => shearFourierPhase ξ u.2 * A (c, u)) z =
      shearFourierPhase ξ z.2 * parametricShearDerivative v A (c, z) := by
  let B := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (UnskewCoordinates × ℝ)
  have hB : HasFDerivAt (fun u : UnskewCoordinates × ℝ => (c, u)) B z := by
    have h := B.hasFDerivAt (x := z) |>.const_add (c, 0)
    have he : (fun u : UnskewCoordinates × ℝ => (c, 0) + B u) = fun u => (c, u) := by
      funext u
      change (c + 0, 0 + u) = (c, u)
      simp
    rwa [he] at h
  have hC := ((hA.differentiable (by simp) (c, z)).hasFDerivAt.comp z hB)
  have hP := (((shear_fourier_slice_smooth ξ).differentiable (by simp) z.2).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ UnskewCoordinates ℝ).hasFDerivAt)
  have hD := (hP.mul hC).fderiv
  change (fderiv ℝ ((shearFourierPhase ξ ∘ Prod.snd) * (A ∘ Prod.mk c)) z) (v z.1, 0) = _
  rw [hD]
  simp [B, ContinuousLinearMap.inr, parametricShearDerivative]

private theorem unskewed_fourier_family_derivative {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A)
    (v : UnskewCoordinates → UnskewCoordinates) (c : ℝ × ℝ) (ξ : ℝ) :
    unskewedDerivative v (shearFourierFamily A c ξ) = shearFourierFamily (parametricShearDerivative v A) c ξ := by
  let G (z : UnskewCoordinates × ℝ) := shearFourierPhase ξ z.2 * A (c, z)
  have hG : ContDiff ℝ ∞ G :=
    ((shear_fourier_slice_smooth ξ).comp contDiff_snd).mul (hA.comp (contDiff_const.prodMk contDiff_id))
  change unskewedDerivative v (shearIntegrate G) =
    shearIntegrate (fun z => shearFourierPhase ξ z.2 * parametricShearDerivative v A (c, z))
  rw [unskewed_derivative_shear_integral hG v]
  exact congrArg shearIntegrate (funext fun z => shear_phase_lift_derivative hA v c ξ z)

private theorem unskewed_fourier_family_laplacian {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A)
    (c : ℝ × ℝ) (ξ : ℝ) :
    unskewedLaplacian (shearFourierFamily A c ξ) = shearFourierFamily (parametricShearLaplacian A) c ξ := by
  funext p
  change -(p.2.2 ^ 2) •
    (p.1 ^ 2 • unskewedDerivative (fun _ => (0, 1, 0)) (unskewedDerivative (fun _ => (0, 1, 0)) (shearFourierFamily A c ξ)) p +
      unskewedDerivative (fun _ => (0, 0, 1)) (unskewedDerivative (fun _ => (0, 0, 1)) (shearFourierFamily A c ξ)) p) = _
  rw [unskewed_fourier_family_derivative hA, unskewed_fourier_family_derivative
    (parametric_shear_derivative_smooth contDiff_const hA), unskewed_fourier_family_derivative hA,
    unskewed_fourier_family_derivative (parametric_shear_derivative_smooth contDiff_const hA)]
  let X := parametricShearX (parametricShearX A)
  let Y := parametricShearY (parametricShearY A)
  have hx : ContDiff ℝ ∞ (fun _ : UnskewCoordinates => ((0, 1, 0) : UnskewCoordinates)) := contDiff_const
  have hy : ContDiff ℝ ∞ (fun _ : UnskewCoordinates => ((0, 0, 1) : UnskewCoordinates)) := contDiff_const
  have hX : Continuous X := (parametric_shear_derivative_smooth hx
    (parametric_shear_derivative_smooth hx hA)).continuous
  have hY : Continuous Y := (parametric_shear_derivative_smooth hy
    (parametric_shear_derivative_smooth hy hA)).continuous
  let F (K : ShearNormalizedParams → ℂ) (t : ℝ) := shearFourierPhase ξ t * K (c, (p, t))
  have hInt (K : ShearNormalizedParams → ℂ) (hK : Continuous K) :
      IntegrableOn (F K) (Icc (-1 : ℝ) 1) :=
    (((shear_fourier_slice_smooth ξ).continuous.mul
      (hK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).continuousOn).integrableOn_compact isCompact_Icc
  change -(p.2.2 ^ 2) • (p.1 ^ 2 • (∫ t in Icc (-1 : ℝ) 1, F X t) + ∫ t in Icc (-1 : ℝ) 1, F Y t) =
    ∫ t in Icc (-1 : ℝ) 1, shearFourierPhase ξ t * (-(p.2.2 ^ 2) • (p.1 ^ 2 • X (c, (p, t)) + Y (c, (p, t))))
  let μ := volume.restrict (Icc (-1 : ℝ) 1)
  let V (t : ℝ) := p.1 ^ 2 • F X t
  have hV : Integrable V μ := by
    change Integrable ((p.1 ^ 2 : ℝ) • F X) μ
    exact (hInt X hX).smul (p.1 ^ 2 : ℝ)
  have hS : (∫ t, V t ∂μ) = p.1 ^ 2 • ∫ t, F X t ∂μ := integral_smul (p.1 ^ 2 : ℝ) (F X)
  have he : p.1 ^ 2 • (∫ t, F X t ∂μ) + (∫ t, F Y t ∂μ) = ∫ t, V t + F Y t ∂μ := by
    rw [← hS]
    exact (integral_add (f := V) (g := F Y) hV (hInt Y hY)).symm
  rw [he, ← integral_smul (μ := μ) (-(p.2.2 ^ 2)) (fun t => V t + F Y t)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [V, F, smul_add, mul_add, mul_smul_comm]

private theorem parametric_shear_iterate_smooth (D : (ShearNormalizedParams → ℂ) → ShearNormalizedParams → ℂ)
    (hD : ∀ {A}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ (D A)) {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) (n : ℕ) : ContDiff ℝ ∞ ((D^[n]) A) := by
  induction n with
  | zero => exact hA
  | succ n ih => rw [Function.iterate_succ_apply']; exact hD ih

private theorem unskewed_fourier_family_iterate {A : ShearNormalizedParams → ℂ} (hA : ContDiff ℝ ∞ A)
    (D : (ShearNormalizedParams → ℂ) → ShearNormalizedParams → ℂ)
    (D₁ : (UnskewCoordinates → ℂ) → UnskewCoordinates → ℂ)
    (hD : ∀ {B}, ContDiff ℝ ∞ B → ContDiff ℝ ∞ (D B))
    (hEq : ∀ {B}, ContDiff ℝ ∞ B → ∀ c ξ,
      D₁ (shearFourierFamily B c ξ) = shearFourierFamily (D B) c ξ)
    (c : ℝ × ℝ) (ξ : ℝ) (n : ℕ) :
    (D₁^[n]) (shearFourierFamily A c ξ) = shearFourierFamily ((D^[n]) A) c ξ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact hEq (parametric_shear_iterate_smooth D hD hA n) c ξ

end

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem normalized_fourier_test_uniform_derivatives {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ (ξ : ℝ), ∀ p ∈ normalizedWindowRectangle,
      let F := shearFourierFamily (absorbedShearAmplitude A) c ξ
      ‖F p‖ ≤ C ∧ ‖(unskewedAngular^[32]) F p‖ ≤ C ∧ ‖(unskewedLaplacian^[16]) F p‖ ≤ C := by
  let B := absorbedShearAmplitude A
  have hB := absorbed_shear_amplitude_smooth hA
  obtain ⟨C₀, hC₀, h₀⟩ := shear_fourier_family_common_bound hB.continuous
  obtain ⟨C₁, hC₁, h₁⟩ := shear_fourier_family_common_bound
    (parametric_shear_iterate_smooth parametricShearAngular parametric_shear_angular_smooth hB 32).continuous
  obtain ⟨C₂, hC₂, h₂⟩ := shear_fourier_family_common_bound
    (parametric_shear_iterate_smooth parametricShearLaplacian parametric_shear_laplacian_smooth hB 16).continuous
  refine ⟨max C₀ (max C₁ C₂), hC₀.trans (le_max_left _ _), ?_⟩
  intro c hc ξ p hp F
  have hD₁ := unskewed_fourier_family_iterate hB parametricShearAngular unskewedAngular parametric_shear_angular_smooth
    (fun h c ξ => unskewed_fourier_family_derivative h _ c ξ) c ξ 32
  have hD₂ := unskewed_fourier_family_iterate hB parametricShearLaplacian unskewedLaplacian parametric_shear_laplacian_smooth
    (fun h c ξ => unskewed_fourier_family_laplacian h c ξ) c ξ 16
  change ‖shearFourierFamily B c ξ p‖ ≤ _ ∧
    ‖(unskewedAngular^[32]) (shearFourierFamily B c ξ) p‖ ≤ _ ∧
    ‖(unskewedLaplacian^[16]) (shearFourierFamily B c ξ) p‖ ≤ _
  rw [hD₁, hD₂]
  exact ⟨(h₀ c hc ξ p hp).trans (le_max_left _ _),
    (h₁ c hc ξ p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h₂ c hc ξ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end

end
end
end
end
end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open Set
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section
open Filter MeasureTheory Set LpfBaselineRootPhases
open scoped MatrixGroups Topology ContDiff SchwartzMap FourierTransform ComplexConjugate

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem weighted_point_reference_energy_eq_of_norm {ι : Type*} (q : ℕ) (R : ℝ)
    (J : Finset ι) (x : ι → RealSL2) (a b : ι → ℂ) (h : ∀ i ∈ J, ‖a i‖ = ‖b i‖) :
    finitePointReferenceEnergy q R J x a = finitePointReferenceEnergy q R J x b := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [h i hi, h j hj]

private theorem shear_integrate_smooth {G : UnskewCoordinates × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (shearIntegrate G) := by
  apply contDiff_infty.mpr
  intro n
  have hn : ContDiff ℝ (n : ℕ∞ω) (Function.uncurry (fun (p : UnskewCoordinates) (t : ℝ) => G (p, t))) :=
    hG.of_le (by simp)
  exact hn.parametric_integral isCompact_Icc (Subset.rfl) isCompact_Icc.measure_lt_top.ne

private theorem shear_fourier_family_smooth {A : ShearNormalizedParams → ℂ}
    (hA : ContDiff ℝ ∞ A) (c : ℝ × ℝ) (ξ : ℝ) :
    ContDiff ℝ ∞ (shearFourierFamily A c ξ) :=
  shear_integrate_smooth (((shear_fourier_slice_smooth ξ).comp contDiff_snd).mul
    (hA.comp (contDiff_const.prodMk contDiff_id)))

set_option maxHeartbeats 2800000 in

theorem typeii_centered_fourier_reference_bound (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {M R S Z₀ Z₁ Z₂ : ℝ}
      (hM : 0 < M) (hR : 1 ≤ R) (hRS : R ≤ S),
      1 ≤ Z₀ → 1 ≤ Z₁ → 1 ≤ Z₂ → R ≤ Z₀ * Z₁ * Z₂ →
      ∀ (I : Finset ℤ) (u : ℤ → ℤ) (b : ℤ → ℝ) (ξ : ℝ),
      let x := fun v : ℤ => typeIIFourierLeftFrame M R hM (zero_lt_one.trans_le hR) (u v)
      let y := fun p : Fin q => realHeegnerMatrix (rootLowerTranslation p)
      let W := typeIIFourierFrameTest w₁ w₂ ψ R S ξ
      let E₁ := finitePointReferenceEnergy q Z₁ I x (fun _ => 1)
      let E₂ := finitePointReferenceEnergy q Z₂ (quadraticRoots q) y (fun _ => 1)
      ‖∑ v ∈ I, physicalFourierPhase ξ (b v) *
        ∑ p ∈ quadraticRoots q, centeredFrameTestKernel q W (x v, y p)‖ ≤
        (C * Real.sqrt R * (1 + Real.log R) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η) *
          (Real.sqrt E₁ * Real.sqrt E₂) := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let A := normalizedTypeIIShearAmplitude w₁ w₂ ψ
  let F (i : K × ℝ) := shearFourierFamily (absorbedShearAmplitude A) i.1 i.2
  have hAC : ContDiff ℝ ∞ A := normalized_typeii_shear_amplitude_smooth w₁ w₂ hψC
  have hF (i : K × ℝ) : ContDiff ℝ ∞ (F i) :=
    shear_fourier_family_smooth (absorbed_shear_amplitude_smooth hAC) i.1 i.2
  have hS (i : K × ℝ) : Function.support (F i) ⊆ unskewedWindowStrip :=
    shear_fourier_family_spatial_support hAC (normalized_typeii_shear_amplitude_support w₁ w₂ h₁ h₂ hψ i.1 i.1.property)
  obtain ⟨B, hB, hD⟩ := normalized_fourier_test_uniform_derivatives hAC
  obtain ⟨C, hC, hFrob⟩ := uniform_finite_automorphic_normalized_test F hF hS hB hη
    (fun i p hp => (hD i.1 i.1.property i.2 p hp).1)
    (fun i p hp => (hD i.1 i.1.property i.2 p hp).2.1)
    (fun i p hp => (hD i.1 i.1.property i.2 p hp).2.2)
  refine ⟨C, hC, ?_⟩
  intro q _ M R S Z₀ Z₁ Z₂ hM hR hRS hZ₀ hZ₁ hZ₂ hP I u b ξ x y W E₁ E₂
  have hR₀ := zero_lt_one.trans_le hR
  have hS₀ := hR₀.trans_le hRS
  let c : K := ⟨(1 / R ^ 2, R / S), ⟨⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < R ^ 2)).mpr
    (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hR 2)⟩,
    ⟨by positivity, (div_le_one hS₀).mpr hRS⟩⟩⟩
  let ph (v : ℤ) := conj (physicalFourierPhase ξ (b v))
  have hReference : finitePointReferenceEnergy q Z₁ I x ph = E₁ :=
    weighted_point_reference_energy_eq_of_norm q Z₁ I x ph (fun _ => 1) fun i _ => by
      simp only [ph, Complex.norm_conj, physical_fourier_phase_norm, norm_one]
  have he := hFrob q (c, ξ) hR hZ₀ hZ₁ hZ₂ hP I (quadraticRoots q) x y ph (fun _ => 1)
  have hW : unskewedFrameTest R (F (c, ξ)) = W := rfl
  have hE₂ : finitePointReferenceEnergy q Z₂ (quadraticRoots q) y (fun _ => 1) = E₂ := rfl
  rw [hReference, hE₂, hW] at he
  simpa only [finiteKernelPair, ph, map_star, Complex.conj_conj, mul_one, ← Finset.mul_sum] using he

end

end
end
end
end
end
noncomputable section
open MeasureTheory Filter Set LpfBaselineRootPhases
open scoped MatrixGroups Topology SchwartzMap FourierTransform ContDiff ComplexConjugate

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 2900000 in

theorem typeii_centered_physical_window_le (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {M R S Z₀ Z₁ Z₂ : ℝ}
      (hM : 0 < M) (hR : 1 ≤ R) (hRS : R ≤ S),
      1 ≤ Z₀ → 1 ≤ Z₁ → 1 ≤ Z₂ → R ≤ Z₀ * Z₁ * Z₂ →
      ∀ (V : Finset ℤ) (T : Finset ℕ) (hT : ∀ m ∈ T, 0 < m) (Z : ℤ → Finset ℤ)
        (u : ℤ → ℤ) (b : ℤ → ℝ),
      (∀ v ∈ V, ∀ m : ℕ, 0 < m → ∀ z : ℤ, (m ∉ T ∨ z ∉ Z v) →
        ψ ((m : ℝ) / M) = 0 ∨ w₁ (((z + u v * (m : ℤ) : ℤ) : ℝ) / R) = 0) →
      let x := fun v : ℤ => typeIIFourierLeftFrame M R hM (zero_lt_one.trans_le hR) (u v)
      let y := fun p : Fin q => realHeegnerMatrix (rootLowerTranslation p)
      let E₁ := finitePointReferenceEnergy q Z₁ V x (fun _ => 1)
      let E₂ := finitePointReferenceEnergy q Z₂ (quadraticRoots q) y (fun _ => 1)
      let c := ((quadraticRoots q).card : ℂ) / ((realSL2FrameHaar (gamma0FrameDomain q)).toReal : ℂ)
      let H (v : ℤ) := ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ,
        w₁ (z / R) * ψ (a / M) * w₂ ((z + a * b v) / S)
      ‖4 * (∑ v ∈ V, ∑ p ∈ typeIIPairRootBox q T (Z v),
          let z := ((p.2 + u v * (p.1 : ℤ) : ℤ) : ℝ)
          w₁ (z / R) * ψ ((p.1 : ℝ) / M) * w₂ ((z + (p.1 : ℝ) * b v) / S)) -
        c * (∑ v ∈ V, H v)‖ ≤
        (C * Real.sqrt R * (1 + Real.log R) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η) *
          (Real.sqrt E₁ * Real.sqrt E₂) := by
  obtain ⟨C, hC, hFrob⟩ := typeii_centered_fourier_reference_bound w₁ w₂ h₁ h₂ hψC hψ hη
  refine ⟨Real.pi * C, mul_nonneg Real.pi_pos.le hC, ?_⟩
  intro q _ M R S Z₀ Z₁ Z₂ hM hR hRS hZ₀ hZ₁ hZ₂ hP V T hT Z u b hCut x y E₁ E₂ c H
  have hS := (zero_lt_one.trans_le hR).trans_le hRS
  let W := 10 * S / M
  have hW : 0 < W := by dsimp only [W]; positivity
  let F := typeIIPhysicalShear w₁ w₂ h₂ hψC M R S
  let U (ξ : ℝ) := ∑ v ∈ V, physicalFourierPhase ξ (b v) *
    ∑ p ∈ quadraticRoots q, ∑' γ : CongruenceSubgroup.Gamma0 q,
      normalizedFourierWindow (F (gramTopCoordinates (lowerTranslation (u v) * (γ.val * rootLowerTranslation p))))
        (W * ξ)
  let J (ξ : ℝ) := ∫ g : RealSL2, typeIIFourierFrameTest w₁ w₂ ψ R S (W * ξ) g ∂realSL2FrameHaar
  let A (ξ : ℝ) := c * (∑ v ∈ V, physicalFourierPhase ξ (b v) * J ξ)
  have hU : Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ) * U ξ) :=
    integrable_typeii_physical_fourier_rows q V T hT Z u b w₁ w₂ h₂ hψC hM hS hCut
  have hU' := typeII_physical_fourier_automorphic_identity (Nat.pos_of_ne_zero (NeZero.ne q)) V T hT Z u b
    w₁ w₂ h₂ hψC hM hS hCut
  have hHall (v : ℤ) := typeii_fourier_haar_physical_projection w₁ w₂ h₁ h₂ hψC hψ hM hR hRS (b v)
  have hTerm (ξ : ℝ) : (scaledFourierKernel W ξ : ℂ) * A ξ =
      c * ∑ v ∈ V, (scaledFourierKernel W ξ : ℂ) * physicalFourierPhase ξ (b v) * J ξ := by
    unfold A
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hA : Integrable (fun ξ : ℝ => (scaledFourierKernel W ξ : ℂ) * A ξ) :=
    ((integrable_finsetSum V (fun v _ => (hHall v).1)).const_mul c).congr
      (Filter.Eventually.of_forall fun ξ => (hTerm ξ).symm)
  have hA' : (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * A ξ) = c * ∑ v ∈ V, H v := by
    simp_rw [hTerm, integral_const_mul]
    rw [integral_finsetSum _ (fun v _ => (hHall v).1)]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => (hHall v).2)
  have hB (ξ : ℝ) : ‖U ξ - A ξ‖ ≤
      (C * Real.sqrt R * (1 + Real.log R) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η) *
        (Real.sqrt E₁ * Real.sqrt E₂) := by
    have h := hFrob q hM hR hRS hZ₀ hZ₁ hZ₂ hP V u (fun v => b v / W) (W * ξ)
    change ‖∑ v ∈ V, physicalFourierPhase (W * ξ) (b v / W) *
      ∑ p ∈ quadraticRoots q, centeredFrameTestKernel q (typeIIFourierFrameTest w₁ w₂ ψ R S (W * ξ)) (x v,y p)‖ ≤ _ at h
    simp_rw [scaled_physical_fourier_phase hW] at h
    refine le_trans ?_ h
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    let row (v : ℤ) (p : Fin q) := ∑' γ : CongruenceSubgroup.Gamma0 q,
      normalizedFourierWindow (F (gramTopCoordinates (lowerTranslation (u v) * (γ.val * rootLowerTranslation p))))
        (W * ξ)
    have hCenter (v : ℤ) (p : Fin q) :
        centeredFrameTestKernel q (typeIIFourierFrameTest w₁ w₂ ψ R S (W * ξ)) (x v,y p) =
          row v p - J ξ / ((realSL2FrameHaar (gamma0FrameDomain q)).toReal : ℂ) :=
      typeii_frame_test_at_cutoff w₁ w₂ h₁ h₂ hψC hψ q hM hR hRS (u v) p (W * ξ)
    have hRow (v : ℤ) : (∑ p ∈ quadraticRoots q,
        centeredFrameTestKernel q (typeIIFourierFrameTest w₁ w₂ ψ R S (W * ξ)) (x v,y p)) =
          (∑ p ∈ quadraticRoots q, row v p) - c * J ξ := by
      simp only [hCenter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold c
      ring
    symm
    simp only [hRow, mul_sub, Finset.sum_sub_distrib]
    unfold U A
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  have hFinal := norm_fourier_difference_le hW U A hU hA hB
  change 4 * _ = (∫ ξ : ℝ, (scaledFourierKernel W ξ : ℂ) * U ξ) at hU'
  rw [← hU', hA'] at hFinal
  exact hFinal.trans_eq (by ring)

end

theorem typeII_mixed_reference_profile_le {X R S C θ : ℝ} (hX : 0 < X) (hR : X ≤ R) (hS : X ≤ S)
    (hC : 0 < C) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2) :
    (X ^ 2 / Real.sqrt (R * S)) * (1 + R * S / C) ^ θ ≤ X * (1 + X ^ 2 / C) ^ θ := by
  let t := R * S / X ^ 2
  let A := 1 + X ^ 2 / C
  have hXp : 0 < X ^ 2 := sq_pos_of_ne_zero hX.ne'
  have hRS := mul_le_mul hR hS hX.le (hX.le.trans hR)
  have ht : 1 ≤ t := (one_le_div hXp).2 (by simpa only [pow_two] using hRS)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht₀
  have hA : 0 ≤ A := by unfold A; positivity
  have hProd : X ^ 2 * t = R * S := by
    unfold t
    rw [mul_div_cancel₀ _ hXp.ne']
  have hsEq : Real.sqrt (R * S) = X * Real.sqrt t := by
    rw [← hProd, Real.sqrt_mul hXp.le, Real.sqrt_sq hX.le]
  have hD : 1 + R * S / C ≤ t * A := by
    have hPos : 0 ≤ X ^ 2 / C := by positivity
    calc
      _ = 1 + t * (X ^ 2 / C) := by rw [← hProd]; ring
      _ ≤ _ := by unfold A; nlinarith only [ht]
  have hR₀ : 0 ≤ R := hX.le.trans hR
  have hS₀ : 0 ≤ S := hX.le.trans hS
  have hP := Real.rpow_le_rpow (show 0 ≤ 1 + R * S / C by positivity) hD hθ
  rw [Real.mul_rpow ht₀.le hA] at hP
  have hP₂ : t ^ θ ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht hθ'
  have hBound := hP.trans (mul_le_mul_of_nonneg_right hP₂ (Real.rpow_nonneg hA _))
  rw [hsEq]
  change X ^ 2 / (X * Real.sqrt t) * (1 + R * S / C) ^ θ ≤ X * A ^ θ
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
  field_simp [hX.ne', hs.ne'] <;> ring

private theorem harmonic_real_sum_le (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)) ≤ 1 + Real.log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
    harmonic_le_one_add_log n

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

open Filter MeasureTheory Set
open scoped NNReal Topology Pointwise InnerProductSpace

noncomputable section

private abbrev SkewLowerFactors := (ℕ × ℕ × ℕ) × ℕ × ℕ

private def skewLowerLevelBase (z : ℕ × ℕ × ℕ) : ℕ := z.1 ^ 2 * z.2.1 * z.2.2

theorem typeII_lower_entry_level_fibers {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset SkewLowerFactors) {m : ℕ} (hm : 0 < m) (U W : ℕ)
      (E : ℕ × ℕ × ℕ → ℤ) (hS : ∀ z ∈ S, skewLowerLevelBase z.1 ∣ m ∧ E z.1 ≠ 0 ∧
        z.2.1 ∣ (E z.1).natAbs ∧ (E z.1).natAbs ≤ U ∧
        z.2.2 ∣ z.1.2.1 * z.1.2.2 * z.2.1 ∧ 0 < z.1.2.1 * z.1.2.2 * z.2.1 ∧
        z.1.2.1 * z.1.2.2 * z.2.1 ≤ W),
      (S.card : ℝ) ≤ (m.divisors.card : ℝ) ^ 3 * (C * (U : ℝ) ^ ε) * (C * (W : ℝ) ^ ε) := by
  classical
  obtain ⟨C, hC, hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow hε
  refine ⟨C, hC, fun S m hm U W E hS => ?_⟩
  let K := m.divisors ×ˢ m.divisors ×ˢ m.divisors
  have hMap : (S : Set SkewLowerFactors).MapsTo Prod.fst K := by
    rintro ⟨⟨t, n₀, n₁⟩, n₂, d⟩ hz
    have h := (hS _ hz).1
    change t ^ 2 * n₀ * n₁ ∣ m at h
    change (t, n₀, n₁) ∈ K
    simp only [K, Finset.mem_product]
    refine ⟨Nat.mem_divisors.mpr ⟨(show t ∣ t ^ 2 * n₀ * n₁ from ⟨t * n₀ * n₁, by ring⟩).trans h, hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨(show n₀ ∣ t ^ 2 * n₀ * n₁ from ⟨t ^ 2 * n₁, by ring⟩).trans h, hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans h, hm.ne'⟩⟩
  let P (k : ℕ × ℕ × ℕ) := S.filter (fun z => z.1 = k)
  have hP (k : ℕ × ℕ × ℕ) : ((P k).card : ℝ) ≤ (C * (U : ℝ) ^ ε) * (C * (W : ℝ) ^ ε) := by
    rcases (P k).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨hpS, hpk⟩ := Finset.mem_filter.mp hp
    have hEk : E k ≠ 0 := hpk ▸ (hS p hpS).2.1
    have hBound : (E k).natAbs ≤ U := hpk ▸ (hS p hpS).2.2.2.1
    let l := (E k).natAbs.divisors
    have hl : ((P k : Finset SkewLowerFactors) : Set SkewLowerFactors).MapsTo (fun z => z.2.1) l := by
      intro z hz
      obtain ⟨hzS, hzk⟩ := Finset.mem_filter.mp hz
      exact Nat.mem_divisors.mpr ⟨hzk ▸ (hS z hzS).2.2.1, Int.natAbs_ne_zero.mpr hEk⟩
    have hN (n : ℕ) : (((P k).filter (fun z => z.2.1 = n)).card : ℝ) ≤ C * (W : ℝ) ^ ε := by
      let A := (P k).filter (fun z => z.2.1 = n)
      rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
      · change (A.card : ℝ) ≤ _
        rw [hA, Finset.card_empty, Nat.cast_zero]
        positivity
      obtain ⟨haP, han⟩ : a ∈ P k ∧ a.2.1 = n := Finset.mem_filter.mp ha
      obtain ⟨haS, hak⟩ : a ∈ S ∧ a.1 = k := Finset.mem_filter.mp haP
      let N := k.2.1 * k.2.2 * n
      have hN₀ : 0 < N := by
        simpa only [N, ← hak, ← han] using (hS a haS).2.2.2.2.2.1
      have hNW : N ≤ W := by
        simpa only [N, ← hak, ← han] using (hS a haS).2.2.2.2.2.2
      have hAcard : A.card ≤ N.divisors.card := by
        apply Finset.card_le_card_of_injOn (fun z => z.2.2)
        · intro z hz
          obtain ⟨hzP, hzn⟩ : z ∈ P k ∧ z.2.1 = n := Finset.mem_filter.mp hz
          obtain ⟨hzS, hzk⟩ : z ∈ S ∧ z.1 = k := Finset.mem_filter.mp hzP
          refine Nat.mem_divisors.mpr ⟨?_, hN₀.ne'⟩
          simpa only [N, ← hzk, ← hzn] using (hS z hzS).2.2.2.2.1
        · intro z hz y hy e
          obtain ⟨hzP, hzn⟩ : z ∈ P k ∧ z.2.1 = n := Finset.mem_filter.mp hz
          obtain ⟨_, hzk⟩ : z ∈ S ∧ z.1 = k := Finset.mem_filter.mp hzP
          obtain ⟨hyP, hyn⟩ : y ∈ P k ∧ y.2.1 = n := Finset.mem_filter.mp hy
          obtain ⟨_, hyk⟩ : y ∈ S ∧ y.1 = k := Finset.mem_filter.mp hyP
          exact Prod.ext (hzk.trans hyk.symm) (Prod.ext (hzn.trans hyn.symm) e)
      exact (by exact_mod_cast hAcard : (A.card : ℝ) ≤ (N.divisors.card : ℝ)).trans <|
        (hDiv _ hN₀).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hNW) hε.le) hC.le)
    have hlCard : (l.card : ℝ) ≤ C * (U : ℝ) ^ ε := (hDiv _ (Int.natAbs_pos.mpr hEk)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hBound) hε.le) hC.le)
    rw [Finset.card_eq_sum_card_fiberwise hl, Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ l, C * (W : ℝ) ^ ε := Finset.sum_le_sum fun n _ => hN n
      _ = (l.card : ℝ) * (C * (W : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlCard (by positivity)
  rw [Finset.card_eq_sum_card_fiberwise hMap, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ K, (C * (U : ℝ) ^ ε) * (C * (W : ℝ) ^ ε) := Finset.sum_le_sum fun k _ => hP k
    _ = _ := by simp [K, Finset.sum_const, Finset.card_product, nsmul_eq_mul, pow_succ, mul_assoc]

end

section
open Filter Set

theorem typeII_pseudodiagonal_gcd_split {a b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hD : d ∣ a * b) :
    let e := Nat.gcd d b
    let u := d / e
    let v := b / e
    0 < e ∧ 0 < u ∧ 0 < v ∧ d = u * e ∧ b = v * e ∧ u ∣ a := by
  intro e u v
  have he : 0 < e := Nat.gcd_pos_of_pos_left b hd
  have hD' : u * e = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d b)
  have hB' : v * e = b := Nat.div_mul_cancel (Nat.gcd_dvd_right d b)
  have hu : 0 < u := Nat.pos_of_ne_zero (fun hu => by rw [hu, zero_mul] at hD'; exact hd.ne' hD'.symm)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun hv => by rw [hv, zero_mul] at hB'; exact hb.ne' hB'.symm)
  refine ⟨he, hu, hv, hD'.symm, hB'.symm, ?_⟩
  have hCop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd he
  apply hCop.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right he
  rw [hD', Nat.mul_assoc, hB']
  exact hD

end

noncomputable section
open Filter Set

theorem typeII_pseudodiagonal_shift_divisor_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Finset ℤ) (V N : ℕ) (hT : ∀ v ∈ T, v.natAbs ≤ V),
      (∑ v ∈ T, ∑ w ∈ T,
        (((Finset.Icc 1 N).filter (fun e => e ∣ (w - v).natAbs)).card : ℝ)) ≤
        (T.card : ℝ) * N + (T.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε) := by
  classical
  obtain ⟨C, hC, hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow hε
  refine ⟨C, hC, fun T V N hT => ?_⟩
  let B := C * ((2 * V : ℕ) : ℝ) ^ ε
  have hB : 0 ≤ B := by unfold B; positivity
  have hLocal (v w : ℤ) (hv : v ∈ T) (hw : w ∈ T) :
      (((Finset.Icc 1 N).filter (fun e => e ∣ (w - v).natAbs)).card : ℝ) ≤
        (if w = v then (N : ℝ) else 0) + B := by
    by_cases h : w = v
    · subst w
      simp [Nat.card_Icc, hB]
    · rw [if_neg h, zero_add]
      have hKey : 0 < (w - v).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr h)
      have hBnd : (w - v).natAbs ≤ 2 * V := by
        have h := (Int.natAbs_sub_le w v).trans (Nat.add_le_add (hT w hw) (hT v hv))
        omega
      have hCard : ((Finset.Icc 1 N).filter (fun e => e ∣ (w - v).natAbs)).card ≤ (w - v).natAbs.divisors.card :=
        Finset.card_le_card (fun e he => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2, hKey.ne'⟩)
      calc
        _ ≤ ((w - v).natAbs.divisors.card : ℝ) := by exact_mod_cast hCard
        _ ≤ C * ((w - v).natAbs : ℝ) ^ ε := hDiv _ hKey
        _ ≤ B := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hBnd) hε.le) hC.le
  have hDiag (v : ℤ) (hv : v ∈ T) :
      (∑ w ∈ T, if w = v then (N : ℝ) else 0) = N := by
    classical
    rw [Finset.sum_eq_single_of_mem v hv (fun w hw hwv => if_neg hwv), if_pos rfl]
  calc
    _ ≤ ∑ v ∈ T, ∑ w ∈ T, ((if w = v then (N : ℝ) else 0) + B) :=
      Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hLocal v w hv hw
    _ = (T.card : ℝ) * N + (T.card : ℝ) ^ 2 * B := by
      apply Eq.trans (Finset.sum_congr rfl fun v hv => by
        rw [Finset.sum_add_distrib, hDiag v hv, Finset.sum_const, nsmul_eq_mul])
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

end

noncomputable section
open scoped MatrixGroups

private theorem lower_shear_two_sided_bottom (g : SL2Z) (x y : ℤ) :
    (lowerTranslation (-y) * g * lowerTranslation x) 1 0 =
      g 1 0 - y * g 0 0 + x * g 1 1 - x * y * g 0 1 := by
  change (((lowerTranslation (-y)).val * g.val) * (lowerTranslation x).val) 1 0 = _
  simp [lowerTranslation, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;> ring

theorem typeII_lower_shear_level_iff {s n₁ n₂ : ℕ} (hs : 0 < s)
    (hcop : IsCoprime (n₁ : ℤ) (n₂ : ℤ)) (r v w : ℤ)
    (hr : (n₂ : ℤ) ∣ (n₁ : ℤ) * r - 1) (g : SL2Z) :
    lowerTranslation (-((s : ℤ) * n₁ * w * r)) * g * lowerTranslation ((s : ℤ) * n₁ * v * r)
        ∈ CongruenceSubgroup.Gamma0 (s * n₁ * n₂) ↔
      ∃ c : ℤ, g 1 0 = (s : ℤ) * c ∧ (n₁ : ℤ) ∣ c ∧
        (n₂ : ℤ) ∣ (w * g 0 0 - v * g 1 1 - c + (s : ℤ) * v * w * g 0 1) := by
  let u : ℤ := n₁ * r
  let Q (c : ℤ) := c - u * w * g 0 0 + u * v * g 1 1 - (s : ℤ) * u ^ 2 * v * w * g 0 1
  let C (c : ℤ) := c - w * g 0 0 + v * g 1 1 - (s : ℤ) * v * w * g 0 1
  let γ := lowerTranslation (-((s : ℤ) * n₁ * w * r)) * g * lowerTranslation ((s : ℤ) * n₁ * v * r)
  have hΓ : γ 1 0 = g 1 0 - ((s : ℤ) * u * w) * g 0 0 + ((s : ℤ) * u * v) * g 1 1 -
      ((s : ℤ) * u * v) * ((s : ℤ) * u * w) * g 0 1 := by
    unfold γ
    rw [lower_shear_two_sided_bottom]
    unfold u
    ring
  have hG (c : ℤ) (hc : g 1 0 = (s : ℤ) * c) : γ 1 0 = (s : ℤ) * Q c := by
    rw [hΓ, hc]
    unfold Q
    ring
  have hQ₁ (c : ℤ) : (n₁ : ℤ) ∣ Q c - c := by
    refine ⟨r * (-w * g 0 0 + v * g 1 1 - (s : ℤ) * u * v * w * g 0 1), ?_⟩
    unfold Q u
    ring
  have hQ₂ (c : ℤ) : (n₂ : ℤ) ∣ Q c - C c := by
    obtain ⟨k, hk⟩ := hr
    have hU : u - 1 = (n₂ : ℤ) * k := hk
    refine ⟨k * (-w * g 0 0 + v * g 1 1 - (s : ℤ) * (u + 1) * v * w * g 0 1), ?_⟩
    rw [← mul_assoc, ← hU]
    unfold Q C
    ring
  have hBoth (c : ℤ) : (n₁ : ℤ) * n₂ ∣ Q c ↔ (n₁ : ℤ) ∣ c ∧
      (n₂ : ℤ) ∣ (w * g 0 0 - v * g 1 1 - c + (s : ℤ) * v * w * g 0 1) := by
    have h₁ : (n₁ : ℤ) ∣ Q c ↔ (n₁ : ℤ) ∣ c := by
      constructor
      · intro hh
        simpa only [sub_sub_cancel] using dvd_sub hh (hQ₁ c)
      · intro hh
        simpa only [sub_add_cancel] using dvd_add (hQ₁ c) hh
    have h₂ : (n₂ : ℤ) ∣ Q c ↔ (n₂ : ℤ) ∣ C c := by
      constructor
      · intro hh
        simpa only [sub_sub_cancel] using dvd_sub hh (hQ₂ c)
      · intro hh
        simpa only [sub_add_cancel] using dvd_add (hQ₂ c) hh
    have he : -(C c) = w * g 0 0 - v * g 1 1 - c + (s : ℤ) * v * w * g 0 1 := by
      unfold C
      ring
    rw [← he, dvd_neg, ← h₁, ← h₂]
    exact ⟨fun hh => ⟨(dvd_mul_right _ _).trans hh, (dvd_mul_left _ _).trans hh⟩,
      fun ⟨hh₁, hh₂⟩ => hcop.mul_dvd hh₁ hh₂⟩
  change γ ∈ CongruenceSubgroup.Gamma0 (s * n₁ * n₂) ↔ _
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_mul, Int.natCast_mul]
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  change (s : ℤ) * n₁ * n₂ ∣ γ 1 0 ↔ _
  constructor
  · intro h
    have hsc : (s : ℤ) ∣ γ 1 0 := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans h)
    have hc : (s : ℤ) ∣ g 1 0 := by
      have hz : (s : ℤ) ∣ g 1 0 - γ 1 0 := by
        refine ⟨u * w * g 0 0 - u * v * g 1 1 + (s : ℤ) * u ^ 2 * v * w * g 0 1, ?_⟩
        rw [hΓ]
        ring
      have hg : g 1 0 = γ 1 0 + (g 1 0 - γ 1 0) := by ring
      rw [hg]
      exact dvd_add hsc hz
    obtain ⟨c, hc⟩ := hc
    rw [hG c hc, mul_assoc, mul_dvd_mul_iff_left hs'] at h
    exact ⟨c, hc, (hBoth c).mp h⟩
  · rintro ⟨c, hc, h₁, h₂⟩
    rw [hG c hc, mul_assoc, mul_dvd_mul_iff_left hs']
    exact (hBoth c).mpr ⟨h₁, h₂⟩

end

noncomputable section
open Finset
open scoped Classical

private theorem lower_shear_key_divisor {s n : ℕ} {v w : ℤ} {g : SL2Z}
    (hs : 0 < s) (hc : (s : ℤ) ∣ g 1 0)
    (hn : (n : ℤ) ∣ w * g 0 0 - v * g 1 1 - g 1 0 / s + s * v * w * g 0 1) :
    ((s * n : ℕ) : ℤ) ∣ leftShearKey s v w g := by
  have he : leftShearKey s v w g =
      (s : ℤ) * (w * g 0 0 - v * g 1 1 - g 1 0 / s + s * v * w * g 0 1) := by
    unfold leftShearKey
    have hm := Int.ediv_mul_cancel hc
    linear_combination hm
  rw [he, Nat.cast_mul]
  exact mul_dvd_mul_left _ hn

private theorem lower_shear_key_vanishing_unique {s v w₁ w₂ : ℤ} {g₁ g₂ : SL2Z}
    (hs : s ≠ 0) (h₁ : leftShearKey s v w₁ g₁ = 0) (h₂ : leftShearKey s v w₂ g₂ = 0)
    (hc₁ : g₁ 1 0 = 0) (hc₂ : g₂ 1 0 = 0)
    (hb : g₁ 0 1 = g₂ 0 1) (ha : g₁ 0 0 = g₂ 0 0) : w₁ = w₂ ∧ g₁ = g₂ := by
  obtain ⟨hσ, hd₁⟩ := sl2_diagonal_entries_of_triangular g₁ (Or.inr hc₁)
  obtain ⟨_, hd₂⟩ := sl2_diagonal_entries_of_triangular g₂ (Or.inr hc₂)
  have hd : g₁ 1 1 = g₂ 1 1 := hd₁.trans (ha.trans hd₂.symm)
  have hg : g₁ = g₂ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc₁.trans hc₂.symm
    · exact hd
  subst g₂
  let e := g₁ 0 0
  have he : e ≠ 0 := by rcases hσ with hσ | hσ <;> simp [e, hσ]
  have hh (w : ℤ) (hw : leftShearKey s v w g₁ = 0) :
      e * (w - v) + s * v * w * g₁ 0 1 = 0 := by
    rw [leftShearKey, hc₁, hd₁] at hw
    apply (mul_eq_zero.mp (show s * (e * (w - v) + s * v * w * g₁ 0 1) = 0 by
      unfold e
      linear_combination hw)).resolve_left hs
  have hkey := typeII_diagonal_shift_coefficient_ne_zero he (hh w₁ h₁)
  have hww : (e + s * v * g₁ 0 1) * w₁ = (e + s * v * g₁ 0 1) * w₂ := by
    linear_combination hh w₁ h₁ - hh w₂ h₂
  exact ⟨mul_left_cancel₀ hkey hww, rfl⟩

private theorem lower_shear_key_reduced_upper {s v w : ℤ} {e : ℕ} {g : SL2Z}
    (hs : s ≠ 0) (hes : (e : ℤ) ∣ s) (he : (e : ℤ) ∣ leftShearKey s v w g / s)
    (hc : g 1 0 = 0) : e ∣ (w - v).natAbs := by
  obtain ⟨ha, hd⟩ := sl2_diagonal_entries_of_triangular g (Or.inr hc)
  have hk : leftShearKey s v w g =
      (g 0 0 * (w - v) + s * v * w * g 0 1) * s := by
    rw [leftShearKey, hc, hd]
    ring
  rw [hk, Int.mul_ediv_cancel _ hs] at he
  have hN := ((hes.mul_right v).mul_right w).mul_right (g 0 1)
  have hh := (dvd_add_left hN).mp he
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  rcases ha with h | h
  · simpa only [h, one_mul] using hh
  · simpa only [h, neg_one_mul, dvd_neg] using hh

end

noncomputable section
open Finset
open scoped Classical

private theorem typeii_left_both_congruences_nonzero_level_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftLevel) (g : SL2Z) (v w : ℤ) (H : ℕ),
      g 1 0 ≠ 0 → (g 1 0).natAbs ≤ H →
      (∀ q ∈ S, 0 < leftLevelScale q ∧ 0 < q.first ∧
        ((leftLevelScale q * q.first : ℕ) : ℤ) ∣ g 1 0 ∧
        leftShearKey (leftLevelScale q) v w g ≠ 0 ∧
        (q.second : ℤ) ∣ leftShearKey (leftLevelScale q) v w g ∧
        (leftShearKey (leftLevelScale q) v w g).natAbs ≤ H) →
      (S.card : ℝ) ≤ C * (H : ℝ) ^ ε := by
  obtain ⟨C, hC, hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow (show 0 < ε / 5 by positivity)
  refine ⟨C ^ 5, by positivity, fun S g v w H hc hH hS => ?_⟩
  let P := (g 1 0).natAbs.divisors
  let T := P ×ˢ P ×ˢ P ×ˢ P
  let f (q : TypeIILeftLevel) := (q.auxiliary, q.common, q.t, q.first)
  let B := C * (H : ℝ) ^ (ε / 5)
  have hB : 0 ≤ B := by unfold B; positivity
  have hP : (P.card : ℝ) ≤ B := by
    apply (hDiv _ (Int.natAbs_pos.mpr hc)).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hH) (by positivity : 0 ≤ ε / 5)) hC.le
  have hMap (q : TypeIILeftLevel) (hq : q ∈ S) : f q ∈ T := by
    obtain ⟨_, _, hq, _, _, _⟩ := hS q hq
    have hq : leftLevelScale q * q.first ∣ (g 1 0).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hq)
    have hE : (g 1 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
    have h₁ : q.auxiliary ∣ leftLevelScale q * q.first := ⟨q.common * q.t ^ 2 * q.first, by unfold leftLevelScale; ring⟩
    have h₂ : q.common ∣ leftLevelScale q * q.first := ⟨q.auxiliary * q.t ^ 2 * q.first, by unfold leftLevelScale; ring⟩
    have h₃ : q.t ∣ leftLevelScale q * q.first := ⟨q.auxiliary * q.common * q.t * q.first, by unfold leftLevelScale; ring⟩
    have h₄ : q.first ∣ leftLevelScale q * q.first := dvd_mul_left _ _
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁.trans hq, hE⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₂.trans hq, hE⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₃.trans hq, hE⟩,
          Nat.mem_divisors.mpr ⟨h₄.trans hq, hE⟩⟩⟩⟩
  have hLocal (p : ℕ × ℕ × ℕ × ℕ) : (((S.filter (fun q => f q = p)).card : ℕ) : ℝ) ≤ B := by
    let A := S.filter (fun q => f q = p)
    rcases A.eq_empty_or_nonempty with hA | ⟨q, hq⟩
    · change (A.card : ℝ) ≤ B
      rw [hA, Finset.card_empty, Nat.cast_zero]
      exact hB
    obtain ⟨hqS, hqP⟩ := Finset.mem_filter.mp hq
    let Z := leftShearKey (leftLevelScale q) v w g
    have hZ : Z ≠ 0 := (hS q hqS).2.2.2.1
    have hZH : Z.natAbs ≤ H := (hS q hqS).2.2.2.2.2
    have hCard : A.card ≤ Z.natAbs.divisors.card := by
      apply Finset.card_le_card_of_injOn TypeIILeftLevel.second
      · intro r hr
        obtain ⟨hrS, hrP⟩ := Finset.mem_filter.mp hr
        have hF := hrP.trans hqP.symm
        have hScale : leftLevelScale r = leftLevelScale q := by
          have h₁ := congrArg Prod.fst hF
          have h₂ := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1) hF
          have h₃ := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) hF
          change r.auxiliary = q.auxiliary at h₁
          change r.common = q.common at h₂
          change r.t = q.t at h₃
          simp only [leftLevelScale, h₁, h₂, h₃]
        have hD := (hS r hrS).2.2.2.2.1
        rw [hScale] at hD
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hD),
          Int.natAbs_ne_zero.mpr hZ⟩
      · intro r hr k hk hSame
        have hF := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hk).2.symm
        have h₁ : r.auxiliary = k.auxiliary := congrArg Prod.fst hF
        have h₂ : r.common = k.common := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1) hF
        have h₃ : r.t = k.t := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) hF
        have h₄ : r.first = k.first := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2) hF
        cases r
        cases k
        congr
    refine (show (A.card : ℝ) ≤ Z.natAbs.divisors.card by exact_mod_cast hCard).trans ?_
    exact (hDiv _ (Int.natAbs_pos.mpr hZ)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hZH) (by positivity : 0 ≤ ε / 5)) hC.le)
  have hT : (T.card : ℝ) ≤ B ^ 4 := by
    simp only [T, Finset.card_product, Nat.cast_mul]
    convert pow_le_pow_left₀ (by positivity : 0 ≤ (P.card : ℝ)) hP 4 using 1 <;> ring
  rw [Finset.card_eq_sum_card_fiberwise hMap, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ T, B := Finset.sum_le_sum fun p _ => hLocal p
    _ = (T.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B ^ 4 * B := mul_le_mul_of_nonneg_right hT hB
    _ = C ^ 5 * (H : ℝ) ^ ε := by
      rw [← pow_succ]
      unfold B
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
      congr 1
      norm_num <;> ring

end

noncomputable section
open Finset
open scoped Classical

private theorem typeii_left_both_nonzero_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (H Z : ℕ),
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧ 0 < leftLevelScale p.level ∧ 0 < p.level.first ∧
        leftPointCongruences p ∧ p.relative 0 1 ≠ 0 ∧ p.relative 1 0 ≠ 0 ∧
        leftPointKey p ≠ 0 ∧ (p.relative 1 0).natAbs ≤ H ∧ (leftPointKey p).natAbs ≤ H ∧
        (p.relative 0 0).natAbs + (p.relative 1 1).natAbs ≤ Z) →
      (∑ p ∈ S, (1 + ((p.relative 0 0).natAbs : ℝ) + ((p.relative 1 1).natAbs : ℝ))⁻¹) ≤
        C * (L.card : ℝ) ^ 2 * ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ (2 * ε) := by
  obtain ⟨A, hA, hFib⟩ := typeii_left_both_congruences_nonzero_level_count hε
  obtain ⟨B, hB, hMat⟩ := typeI_off_diagonal_kernel_sum hε
  refine ⟨A * B, by positivity, fun S L H Z hS => ?_⟩
  let G := S.image TypeIILeftPoint.relative
  let U := L ×ˢ L
  let W (g : SL2Z) := (1 + ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ))⁻¹
  let β := (L.card : ℝ) ^ 2 * (A * (H : ℝ) ^ ε)
  have hβ : 0 ≤ β := by unfold β; positivity
  have hMultiplicity (g : SL2Z) : (((S.filter (fun p => p.relative = g)).card : ℕ) : ℝ) ≤ β := by
    let F := S.filter (fun p => p.relative = g)
    let f (p : TypeIILeftPoint) := (p.v,p.w)
    have hMap (p : TypeIILeftPoint) (hp : p ∈ F) : f p ∈ U :=
      Finset.mem_product.mpr ⟨(hS p (Finset.mem_filter.mp hp).1).1,
        (hS p (Finset.mem_filter.mp hp).1).2.1⟩
    have hShift (z : ℤ × ℤ) : (((F.filter (fun p => f p = z)).card : ℕ) : ℝ) ≤ A * (H : ℝ) ^ ε := by
      let Fz := F.filter (fun p => f p = z)
      rcases Fz.eq_empty_or_nonempty with h₀ | ⟨p, hp⟩
      · change (Fz.card : ℝ) ≤ _
        rw [h₀, Finset.card_empty, Nat.cast_zero]
        positivity
      obtain ⟨hpG, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, hpg⟩ := Finset.mem_filter.mp hpG
      have hc : g 1 0 ≠ 0 := hpg ▸ (hS p hpS).2.2.2.2.2.2.1
      have hcH : (g 1 0).natAbs ≤ H := hpg ▸ (hS p hpS).2.2.2.2.2.2.2.2.1
      let Lz := Fz.image TypeIILeftPoint.level
      have hInj : Set.InjOn TypeIILeftPoint.level (Fz : Set TypeIILeftPoint) := by
        intro p hp q hq hpq
        obtain ⟨hpG, hpZ⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqG, hqZ⟩ := Finset.mem_filter.mp hq
        have hvw := hpZ.trans hqZ.symm
        have hv : p.v = q.v := congrArg Prod.fst hvw
        have hw : p.w = q.w := congrArg Prod.snd hvw
        have hg := (Finset.mem_filter.mp hpG).2.trans (Finset.mem_filter.mp hqG).2.symm
        cases p
        cases q
        congr
      change (Fz.card : ℝ) ≤ _
      rw [← Finset.card_image_of_injOn hInj]
      apply hFib Lz g z.1 z.2 H hc hcH
      intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hrG, hz⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrS, hg⟩ := Finset.mem_filter.mp hrG
      obtain ⟨_,_,hs,hfirst,hcon,_,_,hnz,_,hkey,_⟩ := hS r hrS
      have hv : r.v = z.1 := congrArg Prod.fst hz
      have hw : r.w = z.2 := congrArg Prod.snd hz
      have hK : leftPointKey r = leftShearKey (leftLevelScale r.level) z.1 z.2 g := by
        unfold leftPointKey
        rw [hv,hw,hg]
      have hDiv : (r.level.second : ℤ) ∣ leftPointKey r := by
        exact (show (r.level.second : ℤ) ∣ ((leftLevelScale r.level * r.level.second : ℕ) : ℤ) by
          rw [Nat.cast_mul]
          exact dvd_mul_left _ _).trans hcon.2
      exact ⟨hs,hfirst,hg ▸ hcon.1,hK ▸ hnz,hK ▸ hDiv,hK ▸ hkey⟩
    change (F.card : ℝ) ≤ _
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    refine (Finset.sum_le_sum (fun z _ => hShift z)).trans_eq ?_
    simp only [β,U,Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul,pow_two]
  have hWeights := sum_weights_by_fibers S G TypeIILeftPoint.relative W (fun _ => β)
    (fun _ hp => Finset.mem_image_of_mem _ hp) (fun _ _ => by unfold W; positivity)
    (fun g _ => hMultiplicity g)
  let G' := G.image (fun g : SL2Z => ((1 : ℕ),g))
  have hMat' := hMat G' Z H (fun q hq => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨_,_,_,_,_,hb,hc,_,hcH,_,hZ⟩ := hS p hp
    exact ⟨hZ, hb, hc, hcH, by simp⟩)
  have hGeom : (∑ g ∈ G, W g) ≤ B * ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ ε := by
    rw [Finset.sum_image (fun a _ b _ he => congrArg Prod.snd he)] at hMat'
    exact hMat'
  calc
    _ ≤ ∑ g ∈ G, β * W g := hWeights
    _ = β * ∑ g ∈ G, W g := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hGeom hβ).trans_eq (by
      unfold β
      rw [mul_comm (2 : ℝ) ε, Real.rpow_mul (Nat.cast_nonneg H), Real.rpow_two]
      ring)

end

noncomputable section
open Finset
open scoped Classical

private def shiftDivisorIndices (L : Finset ℤ) (N : ℕ) : Finset (Σ _ : ℤ × ℤ, ℕ) :=
  (L ×ˢ L).sigma (fun p => (Finset.Icc 1 N).filter (fun e => e ∣ (p.2 - p.1).natAbs))

private theorem shift_divisor_indices_card {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset ℤ) (V N : ℕ) (hL : ∀ v ∈ L, v.natAbs ≤ V),
      ((shiftDivisorIndices L N).card : ℝ) ≤
        (L.card : ℝ) * N + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε) := by
  obtain ⟨C,hC,hBudget⟩ := typeII_pseudodiagonal_shift_divisor_sum hε
  refine ⟨C,hC,fun L V N hL => ?_⟩
  rw [shiftDivisorIndices,Finset.card_sigma,Nat.cast_sum,Finset.sum_product]
  exact hBudget L V N hL

private theorem sum_upper_entry_of_uniform_fibers {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (Q : Finset κ) (b : ι → ℤ) (f : ι → κ) (B : ℕ) {R A : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : ∀ i ∈ S, (b i).natAbs ≤ B)
    (hMap : ∀ i ∈ S, f i ∈ Q)
    (hFiber : ∀ v ∈ boundedSignedEntries B, ∀ q ∈ Q,
      (((S.filter fun i => b i = v).filter fun i => f i = q).card : ℝ) ≤ A) :
    (∑ i ∈ S, (1 + ((b i).natAbs : ℝ) / R)⁻¹) ≤
      (A * Q.card) * (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  let W (v : ℤ) := (1 + (v.natAbs : ℝ) / R)⁻¹
  have hFiber' (v : ℤ) (hv : v ∈ boundedSignedEntries B) :
      ((S.filter fun i => b i = v).card : ℝ) ≤ A * Q.card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun i hi => hMap i (Finset.mem_filter.mp hi).1), Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ Q, A := Finset.sum_le_sum fun q hq => hFiber v hv q hq
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have h := sum_weights_by_fibers S (boundedSignedEntries B) b W (fun _ => A * Q.card)
    (fun i hi => mem_bounded_signed_entries.mpr (hB i hi)) (fun _ _ => by unfold W; positivity) hFiber'
  exact h.trans (by rw [← Finset.mul_sum]; exact
    mul_le_mul_of_nonneg_left (skew_upper_entry_log_bound B hR) (by positivity))

private theorem nat_divisor_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (S : Finset ι) (f : ι → ℕ) {k H : ℕ}
      (hk : 0 < k) (hH : k ≤ H) (hF : ∀ i ∈ S, f i ∣ k)
      (hInj : Set.InjOn f (S : Set ι)),
      (S.card : ℝ) ≤ C * (H : ℝ) ^ ε := by
  obtain ⟨C,hC,hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow hε
  refine ⟨C,hC,fun S f k H hk hH hF hInj => ?_⟩
  have hCount := Finset.card_le_card_of_injOn f (fun i hi => Nat.mem_divisors.mpr ⟨hF i hi,hk.ne'⟩) hInj
  exact (show (S.card : ℝ) ≤ (k.divisors.card : ℝ) by exact_mod_cast hCount).trans <|
    (hDiv k hk).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hH) hε.le) hC.le)

private theorem left_level_members_of_box (q : TypeIILeftLevel) (T N₀ N₁ N₂ : ℕ) :
    (q.t,q.common,q.first,q.second) ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂ ↔
      q.t ∈ Finset.Icc 1 T ∧ q.common ∈ Finset.Icc 1 N₀ ∧ q.first ∈ Finset.Icc 1 N₁ ∧ q.second ∈ Finset.Icc 1 N₂ := by
  simp only [Finset.mem_product]

end

noncomputable section
open Finset
open scoped MatrixGroups Classical

private def swapLeftLevel (q : TypeIILeftLevel) : TypeIILeftLevel :=
  ⟨q.t,q.common,q.second,q.first,q.auxiliary⟩

private def leftShearSwap (p : TypeIILeftPoint) : TypeIILeftPoint :=
  ⟨swapLeftLevel p.level, -p.v, -p.w,
    lowerTranslation (-(leftLevelScale p.level : ℤ) * p.w) *
      p.relative * lowerTranslation ((leftLevelScale p.level : ℤ) * p.v)⟩

private theorem left_shear_swap_bottom (p : TypeIILeftPoint) :
    (leftShearSwap p).relative 1 0 = -leftPointKey p := by
  change (lowerTranslation (-(leftLevelScale p.level : ℤ) * p.w) *
    p.relative * lowerTranslation ((leftLevelScale p.level : ℤ) * p.v)) 1 0 = _
  rw [neg_mul,lower_shear_two_sided_bottom]
  unfold leftPointKey leftShearKey
  ring

private theorem left_shear_swap_upper (p : TypeIILeftPoint) :
    (leftShearSwap p).relative 0 1 = p.relative 0 1 := by
  change (((lowerTranslation (-(leftLevelScale p.level : ℤ) * p.w)).val * p.relative.val) *
    (lowerTranslation ((leftLevelScale p.level : ℤ) * p.v)).val) 0 1 = _
  simp [lowerTranslation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

private theorem left_shear_swap_involutive : Function.Involutive leftShearSwap := by
  intro p
  have hT (a b : ℤ) : lowerTranslation a * lowerTranslation b = lowerTranslation (a + b) := by
    apply Subtype.ext
    ext i j
    change ((lowerTranslation a).val * (lowerTranslation b).val) i j = (lowerTranslation (a + b)).val i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h0 : lowerTranslation 0 = (1 : SL2Z) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation]
  have hM : (leftShearSwap (leftShearSwap p)).relative = p.relative := by
    let s := (leftLevelScale p.level : ℤ)
    change lowerTranslation (-s * -p.w) *
      (lowerTranslation (-s * p.w) * p.relative * lowerTranslation (s * p.v)) *
      lowerTranslation (s * -p.v) = _
    calc
      _ = (lowerTranslation (-s * -p.w) * lowerTranslation (-s * p.w)) *
        p.relative * (lowerTranslation (s * p.v) * lowerTranslation (s * -p.v)) := by simp only [mul_assoc]
      _ = _ := by rw [hT,hT,show -s * -p.w + -s * p.w = 0 by ring,
        show s * p.v + s * -p.v = 0 by ring,h0,one_mul,mul_one]
  have hL : (leftShearSwap (leftShearSwap p)).level = p.level := by
    cases p
    rfl
  have hv : (leftShearSwap (leftShearSwap p)).v = p.v := neg_neg _
  have hw : (leftShearSwap (leftShearSwap p)).w = p.w := neg_neg _
  cases p with
  | mk q v w g =>
    rcases e : leftShearSwap (leftShearSwap ⟨q,v,w,g⟩) with ⟨q',v',w',g'⟩
    rw [e] at hL hv hw hM
    congr

private theorem left_shear_swap_key (p : TypeIILeftPoint) :
    leftPointKey (leftShearSwap p) = -p.relative 1 0 := by
  have he := left_shear_swap_bottom (leftShearSwap p)
  rw [left_shear_swap_involutive p] at he
  linarith only [he]

private theorem left_shear_swap_congruences (p : TypeIILeftPoint) :
    leftPointCongruences (leftShearSwap p) ↔ leftPointCongruences p := by
  unfold leftPointCongruences
  rw [left_shear_swap_bottom,left_shear_swap_key,dvd_neg,dvd_neg]
  change _ ∧ _ ↔ _ ∧ _
  exact and_comm

end

noncomputable section
open Finset
open scoped Classical

private abbrev UpperPseudoKey := (ℕ × ℕ × ℕ × ℤ) × (Σ _ : ℤ × ℤ, ℕ)

private def upperPseudoKey (p : TypeIILeftPoint) : UpperPseudoKey :=
  ((p.level.t,p.level.common,p.level.first,p.relative 0 0),
    ⟨(p.v,p.w), p.level.auxiliary.gcd p.level.second⟩)

private theorem left_upper_pseudo_gcd_data (p : TypeIILeftPoint)
    (hN : 0 < p.level.second) (hAux : leftAuxiliaryDivides p.level)
    (hS : 0 < leftLevelScale p.level) (hC : leftPointCongruences p)
    (hc : p.relative 1 0 = 0) (hKey : leftPointKey p ≠ 0) :
    let e := p.level.auxiliary.gcd p.level.second
    let d := p.level.auxiliary / e
    let n := p.level.second / e
    0 < e ∧ 0 < d ∧ 0 < n ∧ d ∣ p.level.common * p.level.first ∧
    p.level.auxiliary = d * e ∧ p.level.second = n * e ∧
    e ∣ (p.w - p.v).natAbs ∧ n ∣ (leftPointKey p).natAbs := by
  intro e d n
  obtain ⟨he,hd,hn,hde,hne,hdiv⟩ := typeII_pseudodiagonal_gcd_split hN hAux.1 hAux.2
  have hES : (e : ℤ) ∣ (leftLevelScale p.level : ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    rw [leftLevelScale]
    exact (Nat.gcd_dvd_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hs : (leftLevelScale p.level : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  have hnD : (p.level.second : ℤ) ∣ leftPointKey p / (leftLevelScale p.level : ℤ) := by
    obtain ⟨k,hk⟩ := hC.2
    rw [Nat.cast_mul] at hk
    rw [hk, mul_assoc, mul_comm (leftLevelScale p.level : ℤ),Int.mul_ediv_cancel _ hs]
    exact dvd_mul_right _ _
  have heD : (e : ℤ) ∣ leftPointKey p / (leftLevelScale p.level : ℤ) :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hnD
  have heShift : e ∣ (p.w - p.v).natAbs := lower_shear_key_reduced_upper hs hES heD hc
  have hnNat : p.level.second ∣ (leftPointKey p).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((dvd_mul_left _ _).trans
      (by simpa only [Nat.cast_mul] using hC.2)))
  refine ⟨he,hd,hn,hdiv,hde,hne,heShift,?_⟩
  exact (dvd_mul_right n e).trans (hne ▸ hnNat)

private theorem typeii_left_upper_pseudodiagonal_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V H B : ℕ) {R : ℝ},
      0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧
        p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
        p.level.first ∈ Finset.Icc 1 N₁ ∧ p.level.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧ p.relative 1 0 = 0 ∧
        leftPointKey p ≠ 0 ∧ (leftPointKey p).natAbs ≤ H ∧ p.level.common * p.level.first ≤ H ∧
        (p.relative 0 1).natAbs ≤ B) →
      (∑ p ∈ S, (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹) ≤
      C * (H : ℝ) ^ (2 * ε) * (T * N₀ * N₁ : ℝ) *
        ((L.card : ℝ) * N₂ + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε)) *
        (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  obtain ⟨A,hA,hDiv⟩ := nat_divisor_fiber_bound hε
  obtain ⟨K,hK,hShift⟩ := shift_divisor_indices_card hε
  let C := max (2 * A ^ 2) K
  refine ⟨C,hK.trans_le (le_max_right _ _),fun S L T N₀ N₁ N₂ V H B R hR hL hS => ?_⟩
  let signs : Finset ℤ := {1,-1}
  let Q := (Finset.Icc 1 T ×ˢ Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 N₁ ×ˢ signs) ×ˢ shiftDivisorIndices L N₂
  let b (p : TypeIILeftPoint) := p.relative 0 1
  let d (p : TypeIILeftPoint) := p.level.auxiliary / p.level.auxiliary.gcd p.level.second
  let n (p : TypeIILeftPoint) := p.level.second / p.level.auxiliary.gcd p.level.second
  have hData (p : TypeIILeftPoint) (hp : p ∈ S) :
      let e := p.level.auxiliary.gcd p.level.second
      0 < e ∧ 0 < d p ∧ 0 < n p ∧ d p ∣ p.level.common * p.level.first ∧
        p.level.auxiliary = d p * e ∧ p.level.second = n p * e ∧
        e ∣ (p.w - p.v).natAbs ∧ n p ∣ (leftPointKey p).natAbs := by
    obtain ⟨_,_,ht,h₀,_,h₂,hAux,hcon,hc,hK,_,_,_⟩ := hS p hp
    have ht' : 0 < p.level.t := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp ht).1; omega)
    have h₀' : 0 < p.level.common := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp h₀).1; omega)
    have h₂' : 0 < p.level.second := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp h₂).1; omega)
    exact left_upper_pseudo_gcd_data p h₂' hAux (by unfold leftLevelScale; have := hAux.1; positivity) hcon hc hK
  have hMap (p : TypeIILeftPoint) (hp : p ∈ S) : upperPseudoKey p ∈ Q := by
    obtain ⟨hv,hw,ht,h₀,h₁,h₂,_,_,hc,_,_,_,_⟩ := hS p hp
    obtain ⟨he,_,_,_,_,_,heShift,_⟩ := hData p hp
    have hsign := (sl2_diagonal_entries_of_triangular p.relative (Or.inr hc)).1
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht,
      Finset.mem_product.mpr ⟨h₀, Finset.mem_product.mpr ⟨h₁,?_⟩⟩⟩, ?_⟩
    · simpa only [upperPseudoKey,signs,Finset.mem_insert,Finset.mem_singleton] using hsign
    · apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨hv,hw⟩, Finset.mem_filter.mpr ⟨?_,heShift⟩⟩
      exact Finset.mem_Icc.mpr ⟨he, (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (by
        have := (Finset.mem_Icc.mp h₂).1
        omega))).trans (Finset.mem_Icc.mp h₂).2⟩
  have hFib (j : ℤ) (_ : j ∈ boundedSignedEntries B) (k : UpperPseudoKey) (_ : k ∈ Q) :
      ((((S.filter fun p => b p = j).filter fun p => upperPseudoKey p = k).card : ℕ) : ℝ) ≤
        (A * (H : ℝ) ^ ε) ^ 2 := by
    let F := (S.filter fun p => b p = j).filter fun p => upperPseudoKey p = k
    let U := (k.1.2.1 * k.1.2.2.1).divisors
    let K₀ := A * (H : ℝ) ^ ε
    have hK₀ : 0 ≤ K₀ := by unfold K₀; positivity
    have hCore (p : TypeIILeftPoint) (hp : p ∈ F) :
        p.level.t = k.1.1 ∧ p.level.common = k.1.2.1 ∧ p.level.first = k.1.2.2.1 ∧
          p.relative 0 0 = k.1.2.2.2 ∧ p.v = k.2.1.1 ∧ p.w = k.2.1.2 ∧
          p.level.auxiliary.gcd p.level.second = k.2.2 := by
      have h := (Finset.mem_filter.mp hp).2
      exact ⟨congrArg (fun u : UpperPseudoKey => u.1.1) h,
        congrArg (fun u : UpperPseudoKey => u.1.2.1) h, congrArg (fun u : UpperPseudoKey => u.1.2.2.1) h,
        congrArg (fun u : UpperPseudoKey => u.1.2.2.2) h, congrArg (fun u : UpperPseudoKey => u.2.1.1) h,
        congrArg (fun u : UpperPseudoKey => u.2.1.2) h, congrArg (fun u : UpperPseudoKey => u.2.2) h⟩
    have hF (p : TypeIILeftPoint) (hp : p ∈ F) : p ∈ S ∧ b p = j :=
      Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hNonzero (p : TypeIILeftPoint) (hp : p ∈ F) : 0 < k.1.2.1 * k.1.2.2.1 := by
      obtain ⟨_,h₀,h₁,_,_,_,_⟩ := hCore p hp
      obtain ⟨_,_,_,hN₀,hN₁,_,_,_,_,_,_,_,_⟩ := hS p (hF p hp).1
      rw [← h₀,← h₁]
      exact Nat.mul_pos (Finset.mem_Icc.mp hN₀).1 (Finset.mem_Icc.mp hN₁).1
    have hMap' (p : TypeIILeftPoint) (hp : p ∈ F) : d p ∈ U := by
      obtain ⟨_,h₀,h₁,_,_,_,_⟩ := hCore p hp
      have hd := (hData p (hF p hp).1).2.2.2.1
      rw [h₀,h₁] at hd
      exact Nat.mem_divisors.mpr ⟨hd,(hNonzero p hp).ne'⟩
    have hU : F.Nonempty → (U.card : ℝ) ≤ K₀ := by
      rintro ⟨p,hp⟩
      obtain ⟨_,h₀,h₁,_,_,_,_⟩ := hCore p hp
      have hH := (hS p (hF p hp).1).2.2.2.2.2.2.2.2.2.2.2.1
      rw [h₀,h₁] at hH
      exact hDiv U id (hNonzero p hp) hH (fun _ hu => (Nat.mem_divisors.mp hu).1) (fun _ _ _ _ h => h)
    have hSub (d₀ : ℕ) : ((F.filter fun p => d p = d₀).card : ℝ) ≤ K₀ := by
      let G := F.filter (fun p => d p = d₀)
      rcases G.eq_empty_or_nonempty with hG | ⟨p,hp⟩
      · change (G.card : ℝ) ≤ _
        rw [hG,Finset.card_empty,Nat.cast_zero]
        exact hK₀
      have hEq (r : TypeIILeftPoint) (hr : r ∈ G) :
          leftLevelScale r.level = d₀ * k.2.2 * k.1.2.1 * k.1.1 ^ 2 ∧
            r.relative = p.relative ∧ r.v = p.v ∧ r.w = p.w := by
        obtain ⟨hrF,hrD⟩ := Finset.mem_filter.mp hr
        obtain ⟨ht,h₀,_,ha,hv,hw,he⟩ := hCore r hrF
        obtain ⟨hpF,_⟩ := Finset.mem_filter.mp hp
        obtain ⟨_,_,_,hpa,hpv,hpw,_⟩ := hCore p hpF
        have hrd := (hData r (hF r hrF).1).2.2.2.2.1
        rw [hrD,he] at hrd
        refine ⟨by rw [leftLevelScale,hrd,h₀,ht],?_,hv.trans hpv.symm,hw.trans hpw.symm⟩
        have hrc := (hS r (hF r hrF).1).2.2.2.2.2.2.2.2.1
        have hpc := (hS p (hF p hpF).1).2.2.2.2.2.2.2.2.1
        have htop := ha.trans hpa.symm
        have hbottom := (sl2_diagonal_entries_of_triangular r.relative (Or.inr hrc)).2.trans
          (htop.trans (sl2_diagonal_entries_of_triangular p.relative (Or.inr hpc)).2.symm)
        apply Subtype.ext
        ext i l
        fin_cases i <;> fin_cases l
        · exact htop
        · exact (hF r hrF).2.trans (hF p hpF).2.symm
        · exact hrc.trans hpc.symm
        · exact hbottom
      have hKey (r : TypeIILeftPoint) (hr : r ∈ G) : leftPointKey r = leftPointKey p := by
        obtain ⟨hScale,hg,hv,hw⟩ := hEq r hr
        unfold leftPointKey
        rw [hScale,hg,hv,hw,← (hEq p hp).1]
      have hpS := (hF p (Finset.mem_filter.mp hp).1).1
      have hNz := (hS p hpS).2.2.2.2.2.2.2.2.2.1
      have hH := (hS p hpS).2.2.2.2.2.2.2.2.2.2.1
      apply hDiv G n (Int.natAbs_pos.mpr hNz) hH
      · intro r hr
        obtain ⟨hrF,_⟩ := Finset.mem_filter.mp hr
        rw [← hKey r hr]
        exact (hData r (hF r hrF).1).2.2.2.2.2.2.2
      · intro r hr u hu hNU
        obtain ⟨hrF,hrD⟩ := Finset.mem_filter.mp hr
        obtain ⟨huF,huD⟩ := Finset.mem_filter.mp hu
        obtain ⟨hrt,hr₀,hr₁,_,_,_,hrE⟩ := hCore r hrF
        obtain ⟨hut,hu₀,hu₁,_,_,_,huE⟩ := hCore u huF
        obtain ⟨_,_,_,_,hrAux,hr₂,_,_⟩ := hData r (hF r hrF).1
        obtain ⟨_,_,_,_,huAux,hu₂,_,_⟩ := hData u (hF u huF).1
        have hAux := hrAux.trans (by rw [hrD,hrE,← huE,← huD,← huAux])
        have hSecond := hr₂.trans (by rw [hNU,hrE,← huE,← hu₂])
        have hT := hrt.trans hut.symm
        have h₀ := hr₀.trans hu₀.symm
        have h₁ := hr₁.trans hu₁.symm
        have hLevel : r.level = u.level := by
          cases hR : r.level with
          | mk rt r₀ r₁ r₂ rd =>
            cases hU : u.level with
            | mk ut u₀ u₁ u₂ ud =>
              rw [hR,hU] at hAux hSecond hT h₀ h₁
              congr
        obtain ⟨_,hrM,hrV,hrW⟩ := hEq r hr
        obtain ⟨_,huM,huV,huW⟩ := hEq u hu
        have hg := hrM.trans huM.symm
        have hv := hrV.trans huV.symm
        have hw := hrW.trans huW.symm
        cases r
        cases u
        congr
    change (F.card : ℝ) ≤ K₀ ^ 2
    rcases F.eq_empty_or_nonempty with hF₀ | hFN
    · rw [hF₀,Finset.card_empty,Nat.cast_zero]
      positivity
    rw [Finset.card_eq_sum_card_fiberwise hMap',Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ U, K₀ := Finset.sum_le_sum fun d _ => hSub d
      _ = (U.card : ℝ) * K₀ := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ K₀ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hU hFN) hK₀
  have hIn := sum_upper_entry_of_uniform_fibers S Q b upperPseudoKey B hR (sq_nonneg (A * (H : ℝ) ^ ε))
    (fun p hp => (hS p hp).2.2.2.2.2.2.2.2.2.2.2.2) hMap hFib
  have hQ : (Q.card : ℝ) =
      (2 * (T * N₀ * N₁ : ℝ)) * (shiftDivisorIndices L N₂).card := by
    simp only [Q,Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel,
      show signs.card = 2 by decide,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hShift' :
      ((shiftDivisorIndices L N₂).card : ℝ) ≤
        (L.card : ℝ) * N₂ + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε) := by
    apply (hShift L V N₂ hL).trans
    gcongr
    exact le_max_right _ _
  rw [hQ] at hIn
  have hCoeff : 2 * (A * (H : ℝ) ^ ε) ^ 2 ≤ C * (H : ℝ) ^ (2 * ε) := by
    rw [mul_pow,mul_comm (2 : ℝ) ε,Real.rpow_mul (Nat.cast_nonneg H),Real.rpow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  refine hIn.trans ?_
  have hLog : 0 ≤ 1 + 2 * R * (1 + Real.log (B : ℝ)) := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simpa only [Nat.cast_zero,Real.log_zero,add_zero,mul_one] using
        (show 0 ≤ 1 + 2 * R by positivity)
    · exact add_nonneg zero_le_one (mul_nonneg (by positivity)
        (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hB))))
  rw [show (A * (H : ℝ) ^ ε) ^ 2 * (2 * (T * N₀ * N₁ : ℝ) * (shiftDivisorIndices L N₂).card) =
    (2 * (A * (H : ℝ) ^ ε) ^ 2) * (T * N₀ * N₁ : ℝ) * (shiftDivisorIndices L N₂).card by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hCoeff (by positivity))
    hShift' (Nat.cast_nonneg _) (by positivity)) hLog

end

noncomputable section
open Finset
open scoped Classical

private abbrev DoubleDiagonalKey := (ℕ × ℕ × ℕ × ℕ) × ℤ × ℤ

private def doubleDiagonalKey (p : TypeIILeftPoint) : DoubleDiagonalKey :=
  ((p.level.t,p.level.common,p.level.first,p.level.second),p.v,p.relative 0 0)

private theorem typeii_left_double_diagonal_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ H B : ℕ) {R : ℝ},
      0 < R →
      (∀ p ∈ S, p.v ∈ L ∧ p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
        p.level.first ∈ Finset.Icc 1 N₁ ∧ p.level.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides p.level ∧ p.relative 1 0 = 0 ∧ leftPointKey p = 0 ∧
        p.level.common * p.level.first * p.level.second ≤ H ∧ (p.relative 0 1).natAbs ≤ B) →
      (∑ p ∈ S, (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹) ≤
        C * (H : ℝ) ^ ε * (T * N₀ * N₁ * N₂ : ℝ) * (L.card : ℝ) *
          (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  obtain ⟨A,hA,hDiv⟩ := nat_divisor_fiber_bound hε
  refine ⟨2 * A, by positivity, fun S L T N₀ N₁ N₂ H B R hR hS => ?_⟩
  let signs : Finset ℤ := {1,-1}
  let Q := (Finset.Icc 1 T ×ˢ Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂) ×ˢ L ×ˢ signs
  let b (p : TypeIILeftPoint) := p.relative 0 1
  have hMap (p : TypeIILeftPoint) (hp : p ∈ S) : doubleDiagonalKey p ∈ Q := by
    obtain ⟨hv,ht,h₀,h₁,h₂,_,hc,_,_,_⟩ := hS p hp
    have hDiag := (sl2_diagonal_entries_of_triangular p.relative (Or.inr hc)).1
    exact Finset.mem_product.mpr ⟨(left_level_members_of_box p.level T N₀ N₁ N₂).2 ⟨ht,h₀,h₁,h₂⟩,
      Finset.mem_product.mpr ⟨hv, by simpa only [doubleDiagonalKey,signs,Finset.mem_insert,Finset.mem_singleton] using hDiag⟩⟩
  have hFiber (j : ℤ) (_ : j ∈ boundedSignedEntries B) (k : DoubleDiagonalKey) (_ : k ∈ Q) :
      ((((S.filter fun p => b p = j).filter fun p => doubleDiagonalKey p = k).card : ℕ) : ℝ) ≤
        A * (H : ℝ) ^ ε := by
    let F := (S.filter fun p => b p = j).filter fun p => doubleDiagonalKey p = k
    let P := k.1.2.1 * k.1.2.2.1 * k.1.2.2.2
    rcases F.eq_empty_or_nonempty with hF₀ | ⟨p,hp⟩
    · change (F.card : ℝ) ≤ _
      rw [hF₀,Finset.card_empty,Nat.cast_zero]
      positivity
    have hMain (p : TypeIILeftPoint) (hp : p ∈ F) :
        p ∈ S ∧ p.relative 0 1 = j ∧ p.level.t = k.1.1 ∧ p.level.common = k.1.2.1 ∧
          p.level.first = k.1.2.2.1 ∧ p.level.second = k.1.2.2.2 ∧ p.v = k.2.1 ∧ p.relative 0 0 = k.2.2 := by
      obtain ⟨hpS,hK⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp,bp⟩ := Finset.mem_filter.mp hpS
      exact ⟨hp,bp,congrArg (fun z : DoubleDiagonalKey => z.1.1) hK,
        congrArg (fun z : DoubleDiagonalKey => z.1.2.1) hK,
        congrArg (fun z : DoubleDiagonalKey => z.1.2.2.1) hK,
        congrArg (fun z : DoubleDiagonalKey => z.1.2.2.2) hK,
        congrArg (fun z : DoubleDiagonalKey => z.2.1) hK,congrArg (fun z : DoubleDiagonalKey => z.2.2) hK⟩
    obtain ⟨hpS,_,_,h₀,h₁,h₂,_,_⟩ := hMain p hp
    obtain ⟨_,_,hP₀,hP₁,hP₂,_,_,_,hPoly,_⟩ := hS p hpS
    have hP : 0 < P := by
      unfold P
      rw [← h₀,← h₁,← h₂]
      exact Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hP₀).1 (Finset.mem_Icc.mp hP₁).1)
        (Finset.mem_Icc.mp hP₂).1
    have hPH : P ≤ H := by simpa only [P,← h₀,← h₁,← h₂] using hPoly
    apply hDiv F (fun p => p.level.auxiliary) hP hPH
    · intro r hr
      obtain ⟨hrS,_,_,hr₀,hr₁,hr₂,_,_⟩ := hMain r hr
      simpa only [P,← hr₀,← hr₁,← hr₂] using (hS r hrS).2.2.2.2.2.1.2
    · intro r hr u hu hAux
      change r.level.auxiliary = u.level.auxiliary at hAux
      obtain ⟨hrS,hrb,hrt,hr₀,hr₁,hr₂,hrv,hra⟩ := hMain r hr
      obtain ⟨huS,hub,hut,hu₀,hu₁,hu₂,huv,hua⟩ := hMain u hu
      have hT := hrt.trans hut.symm
      have h₀ := hr₀.trans hu₀.symm
      have h₁ := hr₁.trans hu₁.symm
      have h₂ := hr₂.trans hu₂.symm
      have hLevel : r.level = u.level := by
        cases hR : r.level
        cases hU : u.level
        rw [hR,hU] at hAux hT h₀ h₁ h₂
        congr
      have hv : r.v = u.v := hrv.trans huv.symm
      obtain ⟨_,ht,h₀,_,_,hD,hrc,hrk,_,_⟩ := hS r hrS
      obtain ⟨_,_,_,_,_,_,huc,huk,_,_⟩ := hS u huS
      have hSPos : 0 < leftLevelScale r.level := by
        unfold leftLevelScale
        have := (Finset.mem_Icc.mp ht).1
        have := (Finset.mem_Icc.mp h₀).1
        have := hD.1
        positivity
      have hS' : (leftLevelScale r.level : ℤ) ≠ 0 := by exact_mod_cast hSPos.ne'
      rw [leftPointKey, ← hLevel, ← hv] at huk
      obtain ⟨hw,hg⟩ := lower_shear_key_vanishing_unique hS' hrk huk hrc huc (hrb.trans hub.symm) (hra.trans hua.symm)
      cases r
      cases u
      congr
  have h := sum_upper_entry_of_uniform_fibers S Q b doubleDiagonalKey B hR
    (by positivity : 0 ≤ A * (H : ℝ) ^ ε) (fun p hp => (hS p hp).2.2.2.2.2.2.2.2.2)
    hMap hFiber
  convert h using 1
  simp only [Q,Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel,
    show signs.card = 2 by decide,Nat.cast_mul,Nat.cast_ofNat]
  ring

end

noncomputable section
open Finset
open scoped Classical

private def reducedLowerEntry (p : TypeIILeftPoint) : ℤ := p.relative 1 0 / p.level.auxiliary

private def levelWithoutAuxiliary (q : TypeIILeftLevel) : ℕ := q.common * q.t ^ 2

private theorem left_lower_triangular_reduced_factors (p : TypeIILeftPoint)
    (hA : leftAuxiliaryDivides p.level) (hC : leftPointCongruences p)
    (hb : p.relative 0 1 = 0) (hc : p.relative 1 0 ≠ 0) (hKey : leftPointKey p ≠ 0) :
    let k := reducedLowerEntry p
    let E := (levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - k
    p.relative 1 0 = (p.level.auxiliary : ℤ) * k ∧ k ≠ 0 ∧
      p.level.t ^ 2 * p.level.common * p.level.first ∣ k.natAbs ∧
      leftPointKey p = (p.level.auxiliary : ℤ) * E ∧ E ≠ 0 ∧ p.level.second ∣ E.natAbs := by
  intro k E
  have hA' : (p.level.auxiliary : ℤ) ≠ 0 := by exact_mod_cast hA.1.ne'
  have hs : leftLevelScale p.level = p.level.auxiliary * levelWithoutAuxiliary p.level := by
    unfold leftLevelScale levelWithoutAuxiliary
    ring
  have hDiv : (p.level.auxiliary : ℤ) ∣ p.relative 1 0 := by
    have h := hC.1
    rw [hs, Nat.cast_mul, Nat.cast_mul] at h
    exact (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans h)
  have hEntry := (Int.ediv_mul_cancel hDiv).symm
  rw [mul_comm] at hEntry
  change p.relative 1 0 = (p.level.auxiliary : ℤ) * k at hEntry
  have hk : k ≠ 0 := by
    intro h
    exact hc (by simp [hEntry,h])
  have hLower := hC.1
  rw [hs, Nat.cast_mul,Nat.cast_mul,mul_assoc,hEntry,mul_dvd_mul_iff_left hA'] at hLower
  have hNat : levelWithoutAuxiliary p.level * p.level.first ∣ k.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul]
    exact Int.dvd_natAbs.mpr hLower
  have hE : leftPointKey p = (p.level.auxiliary : ℤ) * E := by
    unfold leftPointKey leftShearKey
    rw [hs, Nat.cast_mul, hb, mul_zero, add_zero, hEntry,
      (sl2_diagonal_entries_of_triangular p.relative (Or.inl hb)).2]
    dsimp only [E]
    ring
  have hEnz : E ≠ 0 := by
    intro h
    exact hKey (by simp [hE,h])
  have hUpper := hC.2
  rw [hE, hs, Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_dvd_mul_iff_left hA'] at hUpper
  refine ⟨hEntry,hk,by simpa only [levelWithoutAuxiliary,mul_comm p.level.common] using hNat,
    hE,hEnz,?_⟩
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((dvd_mul_left _ _).trans hUpper))

private theorem left_lower_triangular_reduced_entry_bound (p : TypeIILeftPoint)
    {D R : ℝ} (hD : 0 < D) (hR : 0 < R) (hAux : D ≤ (p.level.auxiliary : ℝ))
    (hEntry : p.relative 1 0 = (p.level.auxiliary : ℤ) * reducedLowerEntry p)
    (hk : reducedLowerEntry p ≠ 0) :
    (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹ ≤
      (D * R)⁻¹ * ((reducedLowerEntry p).natAbs : ℝ)⁻¹ := by
  let k : ℝ := (reducedLowerEntry p).natAbs
  have hk' : 0 < k := by
    dsimp only [k]
    exact_mod_cast Int.natAbs_pos.mpr hk
  have hcd : ((p.relative 1 0).natAbs : ℝ) = (p.level.auxiliary : ℝ) * k := by
    rw [hEntry,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  rw [hcd,← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAux hR.le) hk'.le
  nlinarith only [h]

end

noncomputable section
open Finset
open LpfBaselineDensity
open scoped Classical

private def lowerFactorTuple (p : TypeIILeftPoint) : SkewLowerFactors :=
  ((p.level.t,p.level.common,p.level.first),p.level.second,p.level.auxiliary)

set_option maxHeartbeats 1900000 in
private theorem typeii_left_lower_triangular_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (H : ℕ) {D R : ℝ},
      0 < D → 0 < R →
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧ leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧
        p.relative 0 1 = 0 ∧ p.relative 1 0 ≠ 0 ∧ leftPointKey p ≠ 0 ∧
        D ≤ (p.level.auxiliary : ℝ) ∧ (reducedLowerEntry p).natAbs ≤ H ∧
        ((levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - reducedLowerEntry p).natAbs ≤ H ∧
        0 < p.level.common * p.level.first * p.level.second ∧ p.level.common * p.level.first * p.level.second ≤ H) →
      (∑ p ∈ S, (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹) ≤
        C * (L.card : ℝ) ^ 2 * (D * R)⁻¹ * (H : ℝ) ^ ε * (1 + Real.log (H : ℝ)) := by
  let e := ε / 5
  have he : 0 < e := div_pos hε (by norm_num)
  obtain ⟨A,hA,hCount⟩ := typeII_lower_entry_level_fibers he
  obtain ⟨B,hB,hDiv⟩ := divisor_count_le_rpow he
  refine ⟨4 * A ^ 2 * B ^ 3, by positivity,fun S L H D R hD hR hS => ?_⟩
  let T := (boundedSignedEntries H).filter (· ≠ 0)
  let signs : Finset ℤ := {1,-1}
  let U := L ×ˢ L ×ˢ signs
  let f (p : TypeIILeftPoint) := (p.v,p.w,p.relative 0 0)
  let K := A ^ 2 * B ^ 3 * (H : ℝ) ^ ε
  let W (k : ℤ) := (D * R)⁻¹ * (k.natAbs : ℝ)⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hData (p : TypeIILeftPoint) (hp : p ∈ S) := by
    obtain ⟨_,_,hAux,hcon,hb,hc,hKey,_,_,_,_,_⟩ := hS p hp
    exact left_lower_triangular_reduced_factors p hAux hcon hb hc hKey
  have hMap (p : TypeIILeftPoint) (hp : p ∈ S) : reducedLowerEntry p ∈ T :=
    Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (hS p hp).2.2.2.2.2.2.2.2.1,(hData p hp).2.1⟩
  have hLocal (k : ℤ) (hk : k ∈ T) :
      (((S.filter (fun p => reducedLowerEntry p = k)).card : ℕ) : ℝ) ≤ 2 * (L.card : ℝ) ^ 2 * K := by
    let F := S.filter (fun p => reducedLowerEntry p = k)
    have hk₀ := Int.natAbs_pos.mpr (Finset.mem_filter.mp hk).2
    have hkH := mem_bounded_signed_entries.mp (Finset.mem_filter.mp hk).1
    have hMap' (p : TypeIILeftPoint) (hp : p ∈ F) : f p ∈ U := by
      obtain ⟨hv,hw,_,_,hb,_,_,_,_,_,_,_⟩ := hS p (Finset.mem_filter.mp hp).1
      have hsgn := (sl2_diagonal_entries_of_triangular p.relative (Or.inl hb)).1
      exact Finset.mem_product.mpr ⟨hv,Finset.mem_product.mpr ⟨hw,by
        simpa only [f,signs,Finset.mem_insert,Finset.mem_singleton] using hsgn⟩⟩
    have hSub (z : ℤ × ℤ × ℤ) :
        (((F.filter (fun p => f p = z)).card : ℕ) : ℝ) ≤ K := by
      let G := F.filter (fun p => f p = z)
      let Q := G.image lowerFactorTuple
      have hCore (p : TypeIILeftPoint) (hp : p ∈ G) :
          p ∈ S ∧ reducedLowerEntry p = k ∧ p.v = z.1 ∧ p.w = z.2.1 ∧ p.relative 0 0 = z.2.2 := by
        obtain ⟨hp,hZ⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
        exact ⟨hp,hk,congrArg Prod.fst hZ,congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) hZ,
          congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) hZ⟩
      have hInj : Set.InjOn lowerFactorTuple (G : Set TypeIILeftPoint) := by
        intro p hp r hr hpq
        obtain ⟨hp,hpK,hpv,hpw,hpa⟩ := hCore p hp
        obtain ⟨hr,hrK,hrv,hrw,hra⟩ := hCore r hr
        have hAux : p.level.auxiliary = r.level.auxiliary := congrArg (fun q : SkewLowerFactors => q.2.2) hpq
        have hEntry := (hData p hp).1
        have hEntry' := (hData r hr).1
        rw [hpK,hAux,← hrK,← hEntry'] at hEntry
        have h₁ : p.level.t = r.level.t := congrArg (fun q : SkewLowerFactors => q.1.1) hpq
        have h₂ : p.level.common = r.level.common := congrArg (fun q : SkewLowerFactors => q.1.2.1) hpq
        have h₃ : p.level.first = r.level.first := congrArg (fun q : SkewLowerFactors => q.1.2.2) hpq
        have h₄ : p.level.second = r.level.second := congrArg (fun q : SkewLowerFactors => q.2.1) hpq
        have hLevel : p.level = r.level := by
          cases hP : p.level
          cases hR : r.level
          rw [hP,hR] at h₁ h₂ h₃ h₄ hAux
          congr
        have hUpper₀ : p.relative 0 1 = 0 := (hS p hp).2.2.2.2.1
        have hUpper₁ : r.relative 0 1 = 0 := (hS r hr).2.2.2.2.1
        have ha : p.relative 0 0 = r.relative 0 0 := hpa.trans hra.symm
        have hg : p.relative = r.relative := by
          apply Subtype.ext
          ext a b
          fin_cases a <;> fin_cases b
          · exact ha
          · exact hUpper₀.trans hUpper₁.symm
          · exact hEntry
          · exact (sl2_diagonal_entries_of_triangular p.relative (Or.inl hUpper₀)).2.trans <|
              ha.trans (sl2_diagonal_entries_of_triangular r.relative (Or.inl hUpper₁)).2.symm
        have hv := hpv.trans hrv.symm
        have hw := hpw.trans hrw.symm
        cases p
        cases r
        congr
      let E (q : ℕ × ℕ × ℕ) := ((q.2.1 * q.1 ^ 2 : ℕ) : ℤ) * z.2.2 * (z.2.1 - z.1) - k
      have hQ (q : SkewLowerFactors) (hq : q ∈ Q) :
          skewLowerLevelBase q.1 ∣ k.natAbs ∧ E q.1 ≠ 0 ∧
          q.2.1 ∣ (E q.1).natAbs ∧ (E q.1).natAbs ≤ H ∧
          q.2.2 ∣ q.1.2.1 * q.1.2.2 * q.2.1 ∧ 0 < q.1.2.1 * q.1.2.2 * q.2.1 ∧
          q.1.2.1 * q.1.2.2 * q.2.1 ≤ H := by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hp,hPk,hv,hw,ha⟩ := hCore p hp
        obtain ⟨_,_,hAux,_,_,_,_,_,_,hE,hN₀,hN⟩ := hS p hp
        obtain ⟨_,_,hLow,_,hEnz,hHigh⟩ := hData p hp
        rw [hPk] at hLow
        have hID : E (lowerFactorTuple p).1 =
            (levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - reducedLowerEntry p := by
          simp only [E,lowerFactorTuple,levelWithoutAuxiliary,hPk,hv,hw,ha]
        exact ⟨hLow,hID.symm ▸ hEnz,hID.symm ▸ hHigh,hID.symm ▸ hE,hAux.2,hN₀,hN⟩
      have h := hCount Q hk₀ H H E hQ
      have hD' : (k.natAbs.divisors.card : ℝ) ≤ B * (H : ℝ) ^ e :=
        (hDiv _ hk₀).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkH) he.le) hB.le)
      change (G.card : ℝ) ≤ K
      rw [← Finset.card_image_of_injOn hInj]
      refine h.trans ?_
      calc
        _ ≤ (B * (H : ℝ) ^ e) ^ 3 * (A * (H : ℝ) ^ e) * (A * (H : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hD' _) (by positivity)) (by positivity)
        _ = K := by
          have hr : ((H : ℝ) ^ e) ^ 5 = (H : ℝ) ^ ε := by
            rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
            congr 1
            unfold e
            push_cast
            ring
          unfold K
          rw [← hr]
          ring
    change (F.card : ℝ) ≤ _
    rw [Finset.card_eq_sum_card_fiberwise hMap',Nat.cast_sum]
    refine (Finset.sum_le_sum (fun u _ => hSub u)).trans_eq ?_
    simp only [U,Finset.sum_const,nsmul_eq_mul,Finset.card_product,show signs.card = 2 by decide,
      Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hC (p : TypeIILeftPoint) (hp : p ∈ S) :
    (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹ ≤ W (reducedLowerEntry p) :=
    left_lower_triangular_reduced_entry_bound p hD hR (hS p hp).2.2.2.2.2.2.2.1
      (hData p hp).1 (hData p hp).2.1
  calc
    _ ≤ ∑ p ∈ S, W (reducedLowerEntry p) := Finset.sum_le_sum hC
    _ ≤ ∑ k ∈ T, (2 * (L.card : ℝ) ^ 2 * K) * W k :=
      sum_weights_by_fibers S T reducedLowerEntry W (fun _ => 2 * (L.card : ℝ) ^ 2 * K)
        hMap (fun k _ => by unfold W; positivity) hLocal
    _ = (2 * (L.card : ℝ) ^ 2 * K * (D * R)⁻¹) * ∑ k ∈ T, (k.natAbs : ℝ)⁻¹ := by
      unfold W
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (signed_nonzero_harmonic_le H) (by positivity)).trans_eq
      (by unfold K; ring)

end

noncomputable section
open Finset
open scoped Classical

private theorem typeii_left_lower_pseudodiagonal_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V H B : ℕ) {R : ℝ},
      0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧
        p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
        p.level.first ∈ Finset.Icc 1 N₁ ∧ p.level.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧ leftPointKey p = 0 ∧
        p.relative 1 0 ≠ 0 ∧ (p.relative 1 0).natAbs ≤ H ∧ p.level.common * p.level.second ≤ H ∧
        (p.relative 0 1).natAbs ≤ B) →
      (∑ p ∈ S, (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹) ≤
      C * (H : ℝ) ^ (2 * ε) * (T * N₀ * N₂ : ℝ) *
        ((L.card : ℝ) * N₁ + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε)) *
        (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  obtain ⟨C,hC,hCount⟩ := typeii_left_upper_pseudodiagonal_weighted hε
  refine ⟨C,hC,fun S L T N₀ N₁ N₂ V H B R hR hL hS => ?_⟩
  let S' := S.image leftShearSwap
  let L' := L.image Neg.neg
  have hCard : L'.card = L.card := Finset.card_image_of_injective _ (neg_injective)
  have hL' : ∀ v ∈ L', Int.natAbs v ≤ V := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    simpa only [Int.natAbs_neg] using hL z hz
  have hData (p : TypeIILeftPoint) (hp : p ∈ S') : p.v ∈ L' ∧ p.w ∈ L' ∧
      p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
      p.level.first ∈ Finset.Icc 1 N₂ ∧ p.level.second ∈ Finset.Icc 1 N₁ ∧
      leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧ p.relative 1 0 = 0 ∧
      leftPointKey p ≠ 0 ∧ (leftPointKey p).natAbs ≤ H ∧ p.level.common * p.level.first ≤ H ∧
      (p.relative 0 1).natAbs ≤ B := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hv,hw,ht,h₀,h₁,h₂,hAux,hCon,hKey,hc,hcH,hProd,hb⟩ := hS q hq
    have hAux' : leftAuxiliaryDivides (swapLeftLevel q.level) := by
      simpa only [leftAuxiliaryDivides,swapLeftLevel,mul_right_comm q.level.common] using hAux
    rw [left_shear_swap_bottom,left_shear_swap_key,left_shear_swap_upper,neg_eq_zero,neg_ne_zero,
      Int.natAbs_neg,left_shear_swap_congruences]
    exact ⟨Finset.mem_image_of_mem _ hv,Finset.mem_image_of_mem _ hw,ht,h₀,h₂,h₁,
      hAux',hCon,hKey,hc,hcH,hProd,hb⟩
  have h := hCount S' L' T N₀ N₂ N₁ V H B hR hL' hData
  unfold S' at h
  rw [Finset.sum_image (left_shear_swap_involutive.injective.injOn)] at h
  simpa only [left_shear_swap_upper,hCard] using h

end

noncomputable section
open Finset
open scoped Classical

private theorem left_box_reduced_keys {L : Finset ℤ} {T N₀ N₁ N₂ Z B H : ℕ} {D : ℝ}
    {p : TypeIILeftPoint} (h : TypeIILeftBox L T N₀ N₁ N₂ Z B H D p)
    (hb : p.relative 0 1 = 0) (hc : p.relative 1 0 ≠ 0) (hk : leftPointKey p ≠ 0) :
    (reducedLowerEntry p).natAbs ≤ H ∧
    ((levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - reducedLowerEntry p).natAbs ≤ H := by
  obtain ⟨hEntry,_,_,hKey,_,_⟩ := left_lower_triangular_reduced_factors p h.auxiliary_divides h.congruences hb hc hk
  have hD : 1 ≤ p.level.auxiliary := h.auxiliary_divides.1
  have hLower := h.lower_bounded
  have hUpper := h.key_bounded
  rw [hEntry,Int.natAbs_mul,Int.natAbs_natCast] at hLower
  rw [hKey,Int.natAbs_mul,Int.natAbs_natCast] at hUpper
  exact ⟨(Nat.le_mul_of_pos_left _ hD).trans hLower,(Nat.le_mul_of_pos_left _ hD).trans hUpper⟩

set_option maxHeartbeats 2600000 in
private theorem typeii_left_weighted_box_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V Z B H : ℕ)
      {D R : ℝ}, 1 ≤ H → 1 ≤ B → 0 < D → 0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, TypeIILeftBox L T N₀ N₁ N₂ Z B H D p) →
      (∑ p ∈ S, (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹) ≤
        C * (((H : ℝ) ^ (2 * ε)) * (T * N₀ * (L.card : ℝ)) *
          ((N₁ : ℝ) * N₂ + (N₁ + (N₂ : ℝ)) * (L.card : ℝ) * (C * ((2 * V : ℕ) : ℝ) ^ ε)) *
          (1 + 2 * R * (1 + Real.log (B : ℝ))) +
          (L.card : ℝ) ^ 2 * ((D * R)⁻¹ * (H : ℝ) ^ ε * (1 + Real.log (H : ℝ)) +
            ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ (2 * ε))) := by
  obtain ⟨A,hA,hTri⟩ := typeii_left_lower_triangular_weighted hε
  obtain ⟨B₀,hB₀,hOff⟩ := typeii_left_both_nonzero_weighted hε
  obtain ⟨C₁,hC₁,hUp⟩ := typeii_left_upper_pseudodiagonal_weighted hε
  obtain ⟨C₂,hC₂,hLow⟩ := typeii_left_lower_pseudodiagonal_weighted hε
  obtain ⟨C₀,hC₀,hDiag⟩ := typeii_left_double_diagonal_weighted hε
  let K := 1 + A + B₀ + C₁ + C₂ + C₀
  let C' := 5 * K
  let C := 3 * C'
  have hK : 1 ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have hC : K ≤ C := by unfold C C'; linarith only [hK]
  refine ⟨C,le_trans hK hC,fun S L T N₀ N₁ N₂ V Z B H D R hH hB hD hR hL hS => ?_⟩
  let W (p : TypeIILeftPoint) := (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹
  let U (p : TypeIILeftPoint) := (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹
  let V₀ (p : TypeIILeftPoint) := (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹
  let J (p : TypeIILeftPoint) := (1 + ((p.relative 0 0).natAbs : ℝ) + ((p.relative 1 1).natAbs : ℝ))⁻¹
  let P := S.filter fun p => p.relative 1 0 = 0
  let Q := S.filter fun p => p.relative 1 0 ≠ 0
  let P₀ := P.filter fun p => leftPointKey p = 0
  let P₁ := P.filter fun p => leftPointKey p ≠ 0
  let Q₀ := Q.filter fun p => leftPointKey p = 0
  let Q₁ := Q.filter fun p => leftPointKey p ≠ 0
  let Q₂ := Q₁.filter fun p => p.relative 0 1 = 0
  let Q₃ := Q₁.filter fun p => p.relative 0 1 ≠ 0
  let G := 1 + 2 * R * (1 + Real.log (B : ℝ))
  let F := (H : ℝ) ^ (2 * ε)
  let K₀ := F * (T * N₀ * (L.card : ℝ)) * ((N₁ : ℝ) * N₂) * G
  let K₁ := F * (T * N₀ * (L.card : ℝ)) * ((L.card : ℝ) * N₁ * (C * ((2 * V : ℕ) : ℝ) ^ ε)) * G
  let K₂ := F * (T * N₀ * (L.card : ℝ)) * ((L.card : ℝ) * N₂ * (C * ((2 * V : ℕ) : ℝ) ^ ε)) * G
  let K₃ := (L.card : ℝ) ^ 2 * ((D * R)⁻¹ * (H : ℝ) ^ ε * (1 + Real.log (H : ℝ)))
  let K₄ := (L.card : ℝ) ^ 2 * (((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ (2 * ε))
  have hG : 0 ≤ G := by
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ B by exact_mod_cast hB)
    unfold G
    positivity
  have hF : (H : ℝ) ^ ε ≤ F := by
    unfold F
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH)
    linarith only [hε]
  have hCn (a : ℝ) (haK : a ≤ K) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) :
      5 * (a * v) ≤ C' * w := by
    unfold C'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul haK hvw hv (zero_le_one.trans hK)) (by norm_num)
  have hBox (p : TypeIILeftPoint) (hp : p ∈ S) : 0 < leftLevelScale p.level ∧ 0 < p.level.first ∧
      0 < p.level.common * p.level.first * p.level.second ∧
      p.level.common * p.level.first ≤ H ∧ p.level.common * p.level.second ≤ H := by
    have h := hS p hp
    have ht : 0 < p.level.t := (Finset.mem_Icc.mp h.time_mem).1
    have hn₀ : 0 < p.level.common := (Finset.mem_Icc.mp h.common_mem).1
    have hn₁ : 0 < p.level.first := (Finset.mem_Icc.mp h.first_mem).1
    have hn₂ : 0 < p.level.second := (Finset.mem_Icc.mp h.second_mem).1
    have hAux := h.auxiliary_divides.1
    refine ⟨by unfold leftLevelScale; positivity,hn₁,by positivity,
      (Nat.le_mul_of_pos_right _ hn₂).trans h.level_bounded,?_⟩
    exact (Nat.le_mul_of_pos_right (p.level.common * p.level.second) hn₁).trans
      (by simpa only [mul_right_comm p.level.common] using h.level_bounded)
  have h₀ := hDiag P₀ L T N₀ N₁ N₂ H B hR (fun p hp => by
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.time_mem,h.common_mem,h.first_mem,h.second_mem,h.auxiliary_divides,
      hc,hKey,h.level_bounded,h.upper_bounded⟩)
  have h₁ := hUp P₁ L T N₀ N₁ N₂ V H B hR hL (fun p hp => by
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.right_mem,h.time_mem,h.common_mem,h.first_mem,h.second_mem,
      h.auxiliary_divides,h.congruences,hc,hKey,h.key_bounded,(hBox p hp).2.2.2.1,h.upper_bounded⟩)
  have h₂ := hLow Q₀ L T N₀ N₁ N₂ V H B hR hL (fun p hp => by
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.right_mem,h.time_mem,h.common_mem,h.first_mem,h.second_mem,
      h.auxiliary_divides,h.congruences,hKey,hc,h.lower_bounded,(hBox p hp).2.2.2.2,h.upper_bounded⟩)
  have h₃ := hTri Q₂ L H hD hR (fun p hp => by
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    have hKeys := left_box_reduced_keys h hb hc hKey
    exact ⟨h.left_mem,h.right_mem,h.auxiliary_divides,h.congruences,hb,hc,hKey,h.auxiliary_lower,
      hKeys.1,hKeys.2,(hBox p hp).2.2.1,h.level_bounded⟩)
  have h₄ := hOff Q₃ L H Z (fun p hp => by
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.right_mem,(hBox p hp).1,(hBox p hp).2.1,h.congruences,hb,hc,hKey,
      h.lower_bounded,h.key_bounded,h.diagonal_bounded⟩)
  have hSum (E : Finset TypeIILeftPoint) (W' : TypeIILeftPoint → ℝ) {a b : ℝ}
      (hE : ∀ p ∈ E, W p ≤ 5 * W' p)
      (hE' : (∑ p ∈ E, W' p) ≤ a) (hab : 5 * a ≤ b) :
      (∑ p ∈ E, W p) ≤ b := calc
    _ ≤ ∑ p ∈ E, 5 * W' p := Finset.sum_le_sum hE
    _ = 5 * ∑ p ∈ E, W' p := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE' (by norm_num)).trans hab
  have hW₀ (p : TypeIILeftPoint) : W p ≤ 5 * U p := (skew_matrix_envelope_branch hR p.relative).1
  have hW₁ (p : TypeIILeftPoint) : W p ≤ 5 * V₀ p := (skew_matrix_envelope_branch hR p.relative).2.1
  have hW₂ (p : TypeIILeftPoint) : W p ≤ 5 * J p := (skew_matrix_envelope_branch hR p.relative).2.2
  have hC₀K : C₀ ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have hC₁K : C₁ ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have hC₂K : C₂ ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have h₀' : (∑ p ∈ P₀, W p) ≤ C' * K₀ := by
    refine hSum P₀ U (fun p _ => hW₀ p) h₀ ?_
    have hNon : 0 ≤ (T * N₀ * (L.card : ℝ)) * ((N₁ : ℝ) * N₂) * G := by positivity
    have h := hCn C₀ hC₀K
      (mul_nonneg (show 0 ≤ (H : ℝ) ^ ε by positivity) hNon)
      (mul_le_mul_of_nonneg_right hF hNon)
    unfold K₀
    convert h using 1 <;> unfold G <;> ring
  have hPseudo (a : ℝ) (ha : 0 < a) (haK : a ≤ K) (n n' : ℕ) :
      5 * (a * F * (T * N₀ * n : ℝ) *
          ((L.card : ℝ) * n' + (L.card : ℝ) ^ 2 * (a * ((2 * V : ℕ) : ℝ) ^ ε)) * G) ≤
      C' * (F * (T * N₀ * (L.card : ℝ)) *
        ((n : ℝ) * n' + (L.card : ℝ) * n * (C * ((2 * V : ℕ) : ℝ) ^ ε)) * G) := by
    let X := F * (T * N₀ * n : ℝ)
    let Y := (L.card : ℝ) * n'
    let E := (L.card : ℝ) ^ 2 * ((2 * V : ℕ) : ℝ) ^ ε
    have hE : 0 ≤ E := by unfold E; positivity
    have hYa : Y + E * a ≤ Y + E * C :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (haK.trans hC) hE))
    have hNon : 0 ≤ X * (Y + E * a) * G := by unfold X Y E; positivity
    have hX : 0 ≤ X := by unfold X; positivity
    have hCmp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hYa hX) hG
    have h := hCn a haK hNon hCmp
    convert h using 1 <;> dsimp only [X,Y,E] <;> push_cast <;> ring
  have h₁' : (∑ p ∈ P₁, W p) ≤ C' * (K₀ + K₁) := by
    refine hSum P₁ U (fun p _ => hW₀ p) h₁ ?_
    exact (hPseudo C₁ hC₁ hC₁K N₁ N₂).trans_eq (by unfold K₀ K₁; ring)
  have h₂' : (∑ p ∈ Q₀, W p) ≤ C' * (K₀ + K₂) := by
    refine hSum Q₀ U (fun p _ => hW₀ p) h₂ ?_
    exact (hPseudo C₂ hC₂ hC₂K N₂ N₁).trans_eq (by unfold K₀ K₂; ring)
  have h₃' : (∑ p ∈ Q₂, W p) ≤ C' * K₃ := by
    refine hSum Q₂ V₀ (fun p _ => hW₁ p) h₃ ?_
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH)
    have h := hCn A (show A ≤ K by unfold K; linarith only [hB₀,hC₁,hC₂,hC₀])
      (show 0 ≤ K₃ by unfold K₃; positivity) (le_refl K₃)
    convert h using 1 <;> unfold K₃ <;> ring
  have h₄' : (∑ p ∈ Q₃, W p) ≤ C' * K₄ := by
    refine hSum Q₃ J (fun p _ => hW₂ p) h₄ ?_
    have h := hCn B₀ (show B₀ ≤ K by unfold K; linarith only [hA,hC₁,hC₂,hC₀])
      (show 0 ≤ K₄ by unfold K₄; positivity) (le_refl K₄)
    convert h using 1 <;> unfold K₄ <;> ring
  have e₀ := Finset.sum_filter_add_sum_filter_not S (fun p => p.relative 1 0 = 0) W
  have e₁ := Finset.sum_filter_add_sum_filter_not P (fun p => leftPointKey p = 0) W
  have e₂ := Finset.sum_filter_add_sum_filter_not Q (fun p => leftPointKey p = 0) W
  have e₃ := Finset.sum_filter_add_sum_filter_not Q₁ (fun p => p.relative 0 1 = 0) W
  change (∑ p ∈ P, W p) + (∑ p ∈ Q, W p) = _ at e₀
  change (∑ p ∈ P₀, W p) + (∑ p ∈ P₁, W p) = _ at e₁
  change (∑ p ∈ Q₀, W p) + (∑ p ∈ Q₁, W p) = _ at e₂
  change (∑ p ∈ Q₂, W p) + (∑ p ∈ Q₃, W p) = _ at e₃
  change (∑ p ∈ S, W p) ≤ _
  rw [← e₀,← e₁,← e₂,← e₃]
  refine (add_le_add (add_le_add h₀' h₁') (add_le_add h₂' (add_le_add h₃' h₄'))).trans ?_
  have hRest : 0 ≤ K₁ + K₂ + K₃ + K₄ := by
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH)
    unfold K₁ K₂ K₃ K₄ F
    positivity
  have hC₀' : C' ≤ C := by unfold C C'; linarith only [hK]
  have h := mul_le_mul_of_nonneg_right hC₀' hRest
  calc
    _ = C * K₀ + C' * (K₁ + K₂ + K₃ + K₄) := by unfold C; ring
    _ ≤ C * (K₀ + K₁ + K₂ + K₃ + K₄) := by linarith only [h]
    _ = _ := by unfold K₀ K₁ K₂ K₃ K₄ F G; ring

end

noncomputable section

private theorem left_skew_height_comparable {r s A : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hA : 1 ≤ A) (hrs : r ≤ A * s) (hsr : s ≤ A * r)
    (g : SL2Z) :
    1 + skewedMatrixHeight r g ≤ A ^ 2 * (1 + skewedMatrixHeight s g) := by
  let a : ℝ := (g 0 0 : ℤ)
  let b : ℝ := (g 0 1 : ℤ)
  let c : ℝ := (g 1 0 : ℤ)
  let d : ℝ := (g 1 1 : ℤ)
  have hA₀ := zero_lt_one.trans_le hA
  have hab : |b / r| ≤ A * |b / s| := by
    rw [abs_div,abs_div,abs_of_pos hr,abs_of_pos hs]
    calc
      |b| / r ≤ |b| * (A / s) := by
        have h : r⁻¹ ≤ A / s := (le_div_iff₀ hs).mpr (by
          rw [inv_mul_eq_div]; exact (div_le_iff₀ hr).mpr hsr)
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (abs_nonneg b)
      _ = _ := by ring
  have hbc : |r * c| ≤ A * |s * c| := by
    rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrs (abs_nonneg c)
  have hb := pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) hbc 2
  rw [mul_pow,sq_abs,sq_abs] at hb hc
  have hA₂ := one_le_pow₀ hA (n := 2)
  have h₀ := mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ a ^ 2 + d ^ 2 + 2 by positivity)
  change 1 + (a ^ 2 + (b / r) ^ 2 + (r * c) ^ 2 + d ^ 2 - 2) / 4 ≤
    A ^ 2 * (1 + (a ^ 2 + (b / s) ^ 2 + (s * c) ^ 2 + d ^ 2 - 2) / 4)
  linarith only [hb,hc,h₀]

private theorem left_skew_envelope_comparable {r s A : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hA : 1 ≤ A) (hrs : r ≤ A * s) (hsr : s ≤ A * r)
    (g : SL2Z) :
    (Real.sqrt (1 + skewedMatrixHeight s g))⁻¹ ≤ A * (Real.sqrt (1 + skewedMatrixHeight r g))⁻¹ := by
  have hC := Real.sqrt_le_sqrt (left_skew_height_comparable hr hs hA hrs hsr g)
  have hA₀ := zero_lt_one.trans_le hA
  rw [Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA₀.le] at hC
  have hPos (t : ℝ) : 0 < 1 + skewedMatrixHeight t g := by
    unfold skewedMatrixHeight
    linarith only [sq_nonneg (((g 0 0 : ℤ) : ℝ)),sq_nonneg (((g 0 1 : ℤ) : ℝ) / t),
      sq_nonneg (t * ((g 1 0 : ℤ) : ℝ)),sq_nonneg (((g 1 1 : ℤ) : ℝ))]
  rw [← one_div,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.sqrt_pos.mpr (hPos s)) (Real.sqrt_pos.mpr (hPos r))).mpr
    (by simpa only [one_mul] using hC)

end

noncomputable section
open Finset
open scoped Classical

private theorem left_reference_polynomial_factors {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    let e := ε / (8 * A)
    0 < e ∧ ∀ (x : ℝ), 1 ≤ x → ∀ (H B V Z : ℕ),
      1 ≤ H → 1 ≤ B → (H : ℝ) ≤ x ^ A → (B : ℝ) ≤ x ^ A → (V : ℝ) ≤ x ^ A → (Z : ℝ) ≤ x ^ A →
      let K := 2 ^ e * (1 + 4 * A / ε)
      (H : ℝ) ^ (2 * e) * (1 + Real.log (B : ℝ)) ≤ K * x ^ ε ∧
      (H : ℝ) ^ (2 * e) * ((2 * V : ℕ) : ℝ) ^ e * (1 + Real.log (B : ℝ)) ≤ K * x ^ ε ∧
      (H : ℝ) ^ e * (1 + Real.log (H : ℝ)) ≤ K * x ^ ε ∧
      ((Z : ℝ) ^ 2 + 1) ^ e * (H : ℝ) ^ (2 * e) ≤ K * x ^ ε := by
  intro e
  have hA₀ := zero_lt_one.trans_le hA
  have he : 0 < e := div_pos hε (by positivity)
  refine ⟨he,?_⟩
  intro x hx H B V Z hH hB hHx hBx hVx hZx K
  have hx₀ := zero_lt_one.trans_le hx
  have hEq : A * e = ε / 8 := by unfold e; field_simp [hA₀.ne']
  have hHalf : 0 < ε / 4 := by positivity
  have hLog (n : ℕ) (hn : 1 ≤ n) (hn' : (n : ℝ) ≤ x ^ A) :
      1 + Real.log (n : ℝ) ≤ (1 + 4 * A / ε) * x ^ (ε / 4) := by
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
    have h := Real.log_le_log hn₀ hn'
    rw [Real.log_rpow hx₀] at h
    have hxL := Real.log_le_rpow_div hx₀.le hHalf
    have hxP := Real.one_le_rpow hx hHalf.le
    have hC := mul_le_mul_of_nonneg_left hxL hA₀.le
    have hE : A * (x ^ (ε / 4) / (ε / 4)) = (4 * A / ε) * x ^ (ε / 4) := by
      field_simp [hε.ne'] <;> ring
    rw [hE] at hC
    nlinarith only [h,hC,hxP]
  have hH₁ : (H : ℝ) ^ e ≤ x ^ (ε / 8) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg H) hHx he.le
    rwa [← Real.rpow_mul hx₀.le,hEq] at h
  have hH₂ : (H : ℝ) ^ (2 * e) ≤ x ^ (ε / 4) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg H) hHx (by positivity : 0 ≤ 2 * e)
    rwa [← Real.rpow_mul hx₀.le,show A * (2 * e) = ε / 4 by linarith only [hEq]] at h
  have hV : ((2 * V : ℕ) : ℝ) ^ e ≤ 2 ^ e * x ^ (ε / 8) := calc
    _ ≤ (2 * x ^ A) ^ e := by
      apply Real.rpow_le_rpow (by positivity) _ he.le
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hVx (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx₀.le,hEq]
  have hZ : ((Z : ℝ) ^ 2 + 1) ^ e ≤ 2 ^ e * x ^ (ε / 4) := calc
    _ ≤ (2 * x ^ (2 * A)) ^ e := by
      apply Real.rpow_le_rpow (by positivity) _ he.le
      have h := pow_le_pow_left₀ (Nat.cast_nonneg Z) hZx 2
      rw [← Real.rpow_mul_natCast hx₀.le,show A * (2 : ℕ) = 2 * A by push_cast; ring] at h
      have h₁ := Real.one_le_rpow hx (show 0 ≤ 2 * A by positivity)
      linarith only [h,h₁]
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hx₀.le,
      show 2 * A * e = ε / 4 by linarith only [hEq]]
  have hB₀ : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hH₀ : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hTwo : 1 ≤ (2 : ℝ) ^ e := Real.one_le_rpow (by norm_num) he.le
  have hK₀ : 1 ≤ 1 + 4 * A / ε := by linarith only [show 0 ≤ 4 * A / ε by positivity]
  have hFinal {t C : ℝ} (ht : t ≤ ε) (hC₀ : 0 ≤ C) (hC : C ≤ K) : C * x ^ t ≤ K * x ^ ε :=
    mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hx ht) (Real.rpow_nonneg hx₀.le _) (hC₀.trans hC)
  have hKt : 1 + 4 * A / ε ≤ K := by unfold K; exact le_mul_of_one_le_left (by positivity) hTwo
  have hKu : (2 : ℝ) ^ e ≤ K := by unfold K; exact le_mul_of_one_le_right (by positivity) hK₀
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ x ^ (ε / 4) * ((1 + 4 * A / ε) * x ^ (ε / 4)) :=
        mul_le_mul hH₂ (hLog B hB hBx) (by positivity) (by positivity)
      _ = (1 + 4 * A / ε) * x ^ (ε / 2) := by
        rw [show ε / 2 = ε / 4 + ε / 4 by ring,Real.rpow_add hx₀]
        ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by positivity) hKt
  · calc
      _ ≤ x ^ (ε / 4) * (2 ^ e * x ^ (ε / 8)) * ((1 + 4 * A / ε) * x ^ (ε / 4)) :=
        mul_le_mul (mul_le_mul hH₂ hV (by positivity) (by positivity)) (hLog B hB hBx)
          (by positivity) (by positivity)
      _ = K * x ^ (5 * ε / 8) := by
        unfold K
        rw [show 5 * ε / 8 = ε / 4 + ε / 8 + ε / 4 by ring, Real.rpow_add hx₀,Real.rpow_add hx₀]
        ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by unfold K; positivity) le_rfl
  · calc
      _ ≤ x ^ (ε / 8) * ((1 + 4 * A / ε) * x ^ (ε / 4)) :=
        mul_le_mul hH₁ (hLog H hH hHx) (by positivity) (by positivity)
      _ = (1 + 4 * A / ε) * x ^ (3 * ε / 8) := by
        rw [show 3 * ε / 8 = ε / 8 + ε / 4 by ring, Real.rpow_add hx₀]
        ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by positivity) hKt
  · calc
      _ ≤ (2 ^ e * x ^ (ε / 4)) * x ^ (ε / 4) := mul_le_mul hZ hH₂ (by positivity) (by positivity)
      _ = 2 ^ e * x ^ (ε / 2) := by rw [mul_assoc, ← Real.rpow_add hx₀]; congr 1 <;> ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by positivity) hKu

end

noncomputable section
open Finset
open scoped Classical

set_option maxHeartbeats 2200000 in
private theorem typeii_left_weighted_power_box {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ), 1 ≤ x →
      ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V Z B H : ℕ) {D R : ℝ},
      1 ≤ H → 1 ≤ B → (H : ℝ) ≤ x ^ A → (B : ℝ) ≤ x ^ A → (V : ℝ) ≤ x ^ A → (Z : ℝ) ≤ x ^ A →
      0 < D → 0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, TypeIILeftBox L T N₀ N₁ N₂ Z B H D p) →
      (∑ p ∈ S, (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹) ≤
        K * x ^ ε * ((T * N₀ * (L.card : ℝ)) * (1 + R) *
          ((N₁ : ℝ) * N₂ + (N₁ + (N₂ : ℝ)) * (L.card : ℝ)) +
          (L.card : ℝ) ^ 2 * ((D * R)⁻¹ + (Z : ℝ) + 1)) := by
  let e := ε / (8 * A)
  obtain ⟨he,hPower⟩ := left_reference_polynomial_factors hε hA
  obtain ⟨C,hC,hCount⟩ := typeii_left_weighted_box_count he
  let K₀ : ℝ := 2 ^ e * (1 + 4 * A / ε)
  have hK : 0 < K₀ := by unfold K₀; positivity
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨2 * C ^ 2 * K₀,by positivity,?_⟩
  intro x hx S L T N₀ N₁ N₂ V Z B H D R hH hB hHx hBx hVx hZx hD hR hL hS
  have h := hCount S L T N₀ N₁ N₂ V Z B H hH hB hD hR hL hS
  obtain ⟨hF,hFV,hTail,hRad⟩ := hPower x hx H B V Z hH hB hHx hBx hVx hZx
  let F := (H : ℝ) ^ (2 * e)
  let G := 1 + 2 * R * (1 + Real.log (B : ℝ))
  let J := (L.card : ℝ)
  let J₀ := T * N₀ * J
  let P := (N₁ : ℝ) * N₂
  let Q := (N₁ + (N₂ : ℝ)) * J
  let X := K₀ * x ^ ε
  let Y := ((2 * V : ℕ) : ℝ) ^ e
  have hLog := Real.log_nonneg (show (1 : ℝ) ≤ B by exact_mod_cast hB)
  have hF₀ : 0 ≤ F := by unfold F; positivity
  have hG₀ : 0 ≤ G := by unfold G; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hJ : 0 ≤ J₀ := by unfold J₀ J; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q J; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hG : G ≤ 2 * (1 + R) * (1 + Real.log (B : ℝ)) := by unfold G; linarith only [hLog]
  have hB₁ : F * G ≤ 2 * (1 + R) * X := calc
    _ ≤ F * (2 * (1 + R) * (1 + Real.log (B : ℝ))) := mul_le_mul_of_nonneg_left hG hF₀
    _ = 2 * (1 + R) * (F * (1 + Real.log (B : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)
  have hB₂ : F * Y * G ≤ 2 * (1 + R) * X := calc
    _ ≤ F * Y * (2 * (1 + R) * (1 + Real.log (B : ℝ))) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = 2 * (1 + R) * (F * Y * (1 + Real.log (B : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFV (by positivity)
  have hMain : F * J₀ * (P + Q * (C * Y)) * G ≤ 2 * C * X * (J₀ * (1 + R) * (P + Q)) := by
    have hPX : F * G ≤ 2 * C * (1 + R) * X := hB₁.trans (by
      have hG' := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2 * (1 + R) * X by positivity)
      nlinarith only [hG'])
    have hP' := mul_le_mul_of_nonneg_right hPX (mul_nonneg hJ hP)
    have hQ' := mul_le_mul_of_nonneg_right hB₂ (show 0 ≤ J₀ * Q * C by positivity)
    linarith only [hP',hQ']
  have hT : (D * R)⁻¹ * (H : ℝ) ^ e * (1 + Real.log (H : ℝ)) +
      ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ e * (H : ℝ) ^ (2 * e) ≤
      X * ((D * R)⁻¹ + (Z : ℝ) + 1) := by
    have hD' := mul_le_mul_of_nonneg_left hTail (show 0 ≤ (D * R)⁻¹ by positivity)
    have hZ' := mul_le_mul_of_nonneg_left hRad (show 0 ≤ (Z : ℝ) + 1 by positivity)
    linarith only [hD',hZ']
  have hT' := mul_le_mul_of_nonneg_left hT (sq_nonneg J)
  have hX' : X ≤ 2 * C * X := by
    have := mul_le_mul_of_nonneg_right hC hX
    linarith only [this,hX]
  have hZT := mul_le_mul_of_nonneg_right hX' (show 0 ≤ J ^ 2 * ((D * R)⁻¹ + (Z : ℝ) + 1) by positivity)
  have hT'' : J ^ 2 * (X * ((D * R)⁻¹ + (Z : ℝ) + 1)) ≤
      2 * C * X * (J ^ 2 * ((D * R)⁻¹ + (Z : ℝ) + 1)) :=
    (le_of_eq (by ring)).trans hZT
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left
    (add_le_add hMain (hT'.trans hT'')) hC₀.le
  convert h' using 1 <;> dsimp only [X,F,J₀,J,P,Q,G,Y] <;> ring

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

open MeasureTheory
open scoped ENNReal NNReal

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups

open Set
open scoped Topology

noncomputable section
open Filter MeasureTheory Set
open scoped MatrixGroups Classical

private theorem typeii_left_point_relative_matrix {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {q : ℕ} (γ : CongruenceSubgroup.Gamma0 q) (u v : ℤ) :
    (typeIIFourierLeftFrame M R hM hR u)⁻¹ * gamma0RealMatrix q γ * typeIIFourierLeftFrame M R hM hR v =
      (diagonalSkewFrame (M / R) (div_pos hM hR))⁻¹ *
        realHeegnerMatrix (lowerTranslation u * γ.val * (lowerTranslation v)⁻¹) *
          diagonalSkewFrame (M / R) (div_pos hM hR) := by
  simp only [typeIIFourierLeftFrame,lpf_inverse_mul, inv_inv, gamma0RealMatrix,
    MonoidHom.comp_apply, Subgroup.subtype_apply,realHeegnerMatrix,map_mul,map_inv]
  group

private theorem left_relative_congruence_support {s n₁ n₂ : ℕ} (hs : 0 < s)
    (hcop : IsCoprime (n₁ : ℤ) (n₂ : ℤ)) (r v w : ℤ) (hr : (n₂ : ℤ) ∣ (n₁ : ℤ) * r - 1)
    (γ : CongruenceSubgroup.Gamma0 (s * n₁ * n₂)) :
    let u (z : ℤ) := (s : ℤ) * n₁ * z * r
    let g := lowerTranslation (u w) * γ.val * (lowerTranslation (u v))⁻¹
    ((s * n₁ : ℕ) : ℤ) ∣ g 1 0 ∧ ((s * n₂ : ℕ) : ℤ) ∣ leftShearKey s v w g := by
  intro u g
  have hT (x y : ℤ) : lowerTranslation x * lowerTranslation y = lowerTranslation (x + y) := by
    apply Subtype.ext
    ext i j
    change ((lowerTranslation x).val * (lowerTranslation y).val) i j = (lowerTranslation (x + y)).val i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have h0 : lowerTranslation 0 = (1 : SL2Z) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation]
  have hA : lowerTranslation (-(u w)) * g * lowerTranslation (u v) = γ.val := by
    unfold g
    rw [show lowerTranslation (-(u w)) * (lowerTranslation (u w) * γ.val * (lowerTranslation (u v))⁻¹) *
      lowerTranslation (u v) = (lowerTranslation (-(u w)) * lowerTranslation (u w)) *
        γ.val * ((lowerTranslation (u v))⁻¹ * lowerTranslation (u v)) by simp only [mul_assoc]]
    rw [hT,neg_add_cancel,h0,inv_mul_cancel,one_mul,mul_one]
  have hΓ : lowerTranslation (-(u w)) * g * lowerTranslation (u v) ∈ CongruenceSubgroup.Gamma0 (s * n₁ * n₂) :=
    hA.symm ▸ γ.property
  obtain ⟨c,hc,h₁,h₂⟩ := (typeII_lower_shear_level_iff hs hcop r v w hr g).mp hΓ
  have h₀ : (s : ℤ) ∣ g 1 0 := ⟨c,hc⟩
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨?_,lower_shear_key_divisor hs h₀ ?_⟩
  · rw [Nat.cast_mul,hc]
    exact mul_dvd_mul_left _ h₁
  · rw [hc,mul_comm (s : ℤ),Int.mul_ediv_cancel _ hs']
    exact h₂

private theorem left_relative_matrix_injective (q : ℕ) (u v : ℤ) :
    Function.Injective (fun γ : CongruenceSubgroup.Gamma0 q =>
      lowerTranslation u * γ.val * (lowerTranslation v)⁻¹) := by
  intro γ δ h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h))

end

noncomputable section
open Finset Set
open scoped Classical MatrixGroups

private def leftReferenceLevel (q : TypeIILeftLevel) : ℕ :=
  leftLevelScale q * q.first * q.second

private def leftReferenceShift (q : TypeIILeftLevel) (inverse v : ℤ) : ℤ :=
  (leftLevelScale q : ℤ) * q.first * v * inverse

private def leftReferenceRelative (q : TypeIILeftLevel) (inverse : ℤ) (vw : ℤ × ℤ)
    (γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) : SL2Z :=
  lowerTranslation (leftReferenceShift q inverse vw.2) * γ.val *
    (lowerTranslation (leftReferenceShift q inverse vw.1))⁻¹

private theorem left_reference_relative_injective (q : TypeIILeftLevel) (inverse : ℤ) (vw : ℤ × ℤ) :
    Function.Injective (leftReferenceRelative q inverse vw) :=
  left_relative_matrix_injective _ _ _

private theorem left_reference_support_finite (q : TypeIILeftLevel) (u : ℤ)
    (vw : ℤ × ℤ) {R : ℝ} (hR : 0 < R) {D : ℕ} (hD : 1 ≤ D) :
    {γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q) |
      skewedMatrixHeight R (leftReferenceRelative q u vw γ) ≤ (D : ℝ) ^ 2}.Finite := by
  have hFinite := (signed_sl2_coordinate_box_finite (6 * D) ⌊3 * R * (D : ℝ)⌋₊ ⌊3 * (D : ℝ) / R⌋₊).preimage
    (left_reference_relative_injective q u vw).injOn
  exact hFinite.subset (fun γ hγ => mem_signed_sl2_coordinate_box_of_radius hD hR hγ)

private def leftReferenceLongScale (M : ℝ) (q : TypeIILeftLevel) : ℝ :=
  M / (max 1 (q.auxiliary * q.t) : ℕ)

private theorem left_reference_long_scale_pos {M : ℝ} (hM : 0 < M) (q : TypeIILeftLevel) :
    0 < leftReferenceLongScale M q := by
  have h : 0 < max 1 (q.auxiliary * q.t) := zero_lt_one.trans_le (le_max_left _ _)
  unfold leftReferenceLongScale
  positivity

private theorem left_reference_long_scale_eq (M : ℝ) (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hd : 0 < q.auxiliary) :
    leftReferenceLongScale M q = M / ((q.auxiliary : ℝ) * q.t) := by
  have h : 1 ≤ q.auxiliary * q.t := Nat.mul_pos hd ht
  rw [leftReferenceLongScale, max_eq_right h, Nat.cast_mul]

private def leftReferenceRadius (M U : ℝ) (q : TypeIILeftLevel) : ℝ :=
  leftReferenceLongScale M q / U

private theorem left_reference_radius_pos {M U : ℝ} (hM : 0 < M) (hU : 0 < U) (q : TypeIILeftLevel) :
    0 < leftReferenceRadius M U q :=
  div_pos (left_reference_long_scale_pos hM q) hU

set_option maxHeartbeats 2100000 in
private theorem left_reference_energies_finite {M U Z : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (hZ : 1 ≤ Z)
    (A : Finset TypeIILeftLevel) (L : TypeIILeftLevel → Finset ℤ) (u : TypeIILeftLevel → ℤ)
    (hS : ∀ q ∈ A, 0 < leftLevelScale q ∧ IsCoprime (q.first : ℤ) (q.second : ℤ) ∧
      (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1) :
    let W (p : TypeIILeftPoint) :=
      let r := leftReferenceRadius M U p.level
      let D := diagonalSkewFrame r (left_reference_radius_pos hM (zero_lt_one.trans_le hU) p.level)
      dyadicReferenceSmoothEnvelope Z (D⁻¹ * realHeegnerMatrix p.relative * D)
    ∃ S : Finset TypeIILeftPoint,
      (∀ p ∈ S, p.level ∈ A ∧ p.v ∈ L p.level ∧ p.w ∈ L p.level ∧ leftPointCongruences p ∧
        skewedMatrixHeight (leftReferenceRadius M U p.level) p.relative ≤ (⌊40 * Z⌋₊ : ℝ) ^ 2) ∧
      (∑ q ∈ A, finitePointReferenceEnergy (leftReferenceLevel q) Z (L q)
        (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
          (left_reference_long_scale_pos hM q) (zero_lt_one.trans_le hU)
          (leftReferenceShift q (u q) v)) (fun _ => 1)) = ∑ p ∈ S, W p := by
  intro W
  let E := ⌊40 * Z⌋₊
  have hE₀ : 1 ≤ E := Nat.le_floor (by change (1 : ℝ) ≤ 40 * Z; linarith only [hZ])
  have hE₁ : 39 * Z ≤ (E : ℝ) := by
    have h := Nat.lt_floor_add_one (40 * Z)
    change 40 * Z < (E : ℝ) + 1 at h
    linarith only [h,hZ]
  have hE₂ : 1440 * Z ^ 2 ≤ (E : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 39 * Z by positivity) hE₁ 2
    nlinarith only [h,sq_nonneg Z]
  let R (q : TypeIILeftLevel) := leftReferenceRadius M U q
  have hR (q : TypeIILeftLevel) : 0 < R q :=
    left_reference_radius_pos hM (zero_lt_one.trans_le hU) q
  let C (q : TypeIILeftLevel) (vw : ℤ × ℤ) :
      Finset (CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) :=
    (left_reference_support_finite q (u q) vw (hR q) hE₀).toFinset
  let F := A.sigma fun q => (L q ×ˢ L q).sigma fun vw => C q vw
  let p (t : (Σ q : TypeIILeftLevel, Σ vw : ℤ × ℤ, CongruenceSubgroup.Gamma0 (leftReferenceLevel q))) :
      TypeIILeftPoint :=
    ⟨t.1, t.2.1.1, t.2.1.2, leftReferenceRelative t.1 (u t.1) t.2.1 t.2.2⟩
  let S := F.image p
  have hInj : Function.Injective p := by
    rintro ⟨q,vw,γ⟩ ⟨q',vw',γ'⟩ h
    have hq : q = q' := congrArg TypeIILeftPoint.level h
    subst q'
    have hShift : vw = vw' := Prod.ext (congrArg TypeIILeftPoint.v h) (congrArg TypeIILeftPoint.w h)
    subst vw'
    have hγ : γ = γ' := left_reference_relative_injective q (u q) vw (congrArg TypeIILeftPoint.relative h)
    subst γ'
    rfl
  refine ⟨S,?_,?_⟩
  · intro a ha
    obtain ⟨⟨q,vw,γ⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hq,ht₁⟩ := Finset.mem_sigma.mp ht
    obtain ⟨hvw,hγ⟩ := Finset.mem_sigma.mp ht₁
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    have hRad := (left_reference_support_finite q (u q) vw (hR q) hE₀).mem_toFinset.mp hγ
    obtain ⟨h₀, h₁, h₂⟩ := hS q hq
    exact ⟨hq,hv,hw,left_relative_congruence_support h₀ h₁ (u q) vw.1 vw.2 h₂ γ,hRad⟩
  · unfold S
    rw [Finset.sum_image hInj.injOn]
    simp only [F,Finset.sum_sigma,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q hq
    unfold finitePointReferenceEnergy
    simp only [norm_one,one_mul,periodized_reference_envelope_eq_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro w hw
    let G (γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) := W (p ⟨q,⟨(v,w),γ⟩⟩)
    have hG (γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) (hγ : γ ∉ C q (v,w)) : G γ = 0 := by
      dsimp only [G,W,p]
      apply dyadic_smooth_envelope_zero_of_large hZ
      rw [frame_radial_real_skew]
      have h : ¬ skewedMatrixHeight (R q) (leftReferenceRelative q (u q) (v,w) γ) ≤ (E : ℝ) ^ 2 :=
        fun h => hγ ((left_reference_support_finite q (u q) (v,w) (hR q) hE₀).mem_toFinset.mpr h)
      exact hE₂.trans (lt_of_not_ge h).le
    have hF : (∑' γ, G γ) = ∑ γ ∈ C q (v,w), G γ :=
      tsum_eq_sum (L := SummationFilter.unconditional _) hG
    rw [← hF]
    apply tsum_congr
    intro γ
    dsimp only [G,W,p]
    rw [typeii_left_point_relative_matrix] <;> rfl

end

noncomputable section

private theorem left_shear_key_nat_abs_bound {s Z B C V : ℕ} {v w : ℤ} {g : SL2Z}
    (hDiag : (g 0 0).natAbs + (g 1 1).natAbs ≤ Z) (hUpper : (g 0 1).natAbs ≤ B)
    (hLower : (g 1 0).natAbs ≤ C) (hv : v.natAbs ≤ V) (hw : w.natAbs ≤ V) :
    (leftShearKey s v w g).natAbs ≤ s * V * Z + C + s ^ 2 * V ^ 2 * B := by
  have hS₁ := Nat.mul_le_mul_right (g 0 0).natAbs (Nat.mul_le_mul_left s hw)
  have hS₂ := Nat.mul_le_mul_right (g 1 1).natAbs (Nat.mul_le_mul_left s hv)
  have hDiag' := Nat.mul_le_mul_left (s * V) hDiag
  have hU := Nat.mul_le_mul (Nat.mul_le_mul_left (s ^ 2) (Nat.mul_le_mul hv hw)) hUpper
  calc
    _ ≤ (((s : ℤ) * w * g 0 0 - (s : ℤ) * v * g 1 1 - g 1 0).natAbs) +
        (((s : ℤ) ^ 2 * v * w * g 0 1).natAbs) := Int.natAbs_add_le _ _
    _ ≤ (((s : ℤ) * w * g 0 0 - (s : ℤ) * v * g 1 1).natAbs) + (g 1 0).natAbs +
        (((s : ℤ) ^ 2 * v * w * g 0 1).natAbs) :=
      Nat.add_le_add_right (Int.natAbs_sub_le _ _) _
    _ ≤ (s * w.natAbs * (g 0 0).natAbs + s * v.natAbs * (g 1 1).natAbs) + (g 1 0).natAbs +
        s ^ 2 * (v.natAbs * w.natAbs) * (g 0 1).natAbs := by
      simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
      have h := Int.natAbs_sub_le ((s : ℤ) * w * g 0 0) ((s : ℤ) * v * g 1 1)
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
      have h' := Nat.add_le_add_right (Nat.add_le_add_right h (g 1 0).natAbs)
        (s ^ 2 * v.natAbs * w.natAbs * (g 0 1).natAbs)
      simpa only [mul_assoc] using h'
    _ ≤ _ := by
      rw [pow_two V]
      have hS := Nat.add_le_add hS₁ hS₂
      rw [← Nat.mul_add] at hS
      exact Nat.add_le_add (Nat.add_le_add (hS.trans hDiag') hLower) hU

private theorem left_reference_dyadic_skew {M U D T : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hD : 1 ≤ D) (hT : 1 ≤ T) (q : TypeIILeftLevel)
    (hDv : (q.auxiliary : ℝ) ∈ Set.Icc D (2 * D))
    (hTv : (q.t : ℝ) ∈ Set.Icc T (2 * T)) :
    let R := M / (D * T * U)
    0 < R ∧ leftReferenceRadius M U q ≤ R ∧ R ≤ 4 * leftReferenceRadius M U q := by
  intro R
  have hD₀ := zero_lt_one.trans_le hD
  have hT₀ := zero_lt_one.trans_le hT
  have hd := hD₀.trans_le hDv.1
  have ht := hT₀.trans_le hTv.1
  have hd' : 0 < q.auxiliary := by exact_mod_cast hd
  have ht' : 0 < q.t := by exact_mod_cast ht
  have hPos : 0 < R := by unfold R; positivity
  unfold leftReferenceRadius
  rw [left_reference_long_scale_eq M q ht' hd',div_div]
  refine ⟨hPos,?_,?_⟩
  · exact div_le_div_of_nonneg_left hM.le (by positivity : 0 < D * T * U)
      (mul_le_mul_of_nonneg_right (mul_le_mul hDv.1 hTv.1 hT₀.le hd.le) hU.le)
  · have h₀ : 0 < (q.auxiliary : ℝ) * q.t * U := by positivity
    have h₁ : 0 < D * T * U := by positivity
    change M / (D * T * U) ≤ 4 * (M / ((q.auxiliary : ℝ) * q.t * U))
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ h₁ h₀).mpr
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul hDv.2 hTv.2 ht.le (by positivity : 0 ≤ 2 * D)) hU.le
    exact (mul_le_mul_of_nonneg_left h hM.le).trans_eq (by ring)

end

noncomputable section
open Set Finset
open scoped MatrixGroups Classical

private def leftReferenceDyadicCut (Z₁ : ℝ) : ℕ := ⌈161 * Z₁⌉₊

private theorem left_reference_radius_into_common_box {r s Z₁ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hZ : 1 ≤ Z₁) (hrs : r ≤ 4 * s) (hsr : s ≤ r) (g : SL2Z)
    (h : skewedMatrixHeight s g ≤ (⌊40 * Z₁⌋₊ : ℝ) ^ 2) :
    skewedMatrixHeight r g ≤ (leftReferenceDyadicCut Z₁ : ℝ) ^ 2 := by
  have h0 := left_skew_height_comparable hr hs (by norm_num : (1 : ℝ) ≤ 4) hrs
    (hsr.trans (le_mul_of_one_le_left hr.le (by norm_num))) g
  have hLower : 161 * Z₁ ≤ leftReferenceDyadicCut Z₁ := Nat.le_ceil _
  have hUpper : (⌊40 * Z₁⌋₊ : ℝ) ≤ 40 * Z₁ := Nat.floor_le (by positivity)
  have h0' := pow_le_pow_left₀ (Nat.cast_nonneg _) hUpper 2
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 161 * Z₁) hLower 2
  have h2 := one_le_pow₀ hZ (n := 2)
  norm_num at h0 h0' h1
  linarith only [h,h0,h0',h1,h2]

set_option maxHeartbeats 2100000 in
private theorem typeii_left_reference_box_power {ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 1 ≤ A₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ), 1 ≤ x → ∀ (A : Finset TypeIILeftLevel) (L : Finset ℤ)
      (V Tlim N₀ N₁ N₂ Smax H : ℕ) {M U Z₁ T D : ℝ},
      (hM : 0 < M) → (hU : 1 ≤ U) → 1 ≤ Z₁ → 1 ≤ T → 1 ≤ D →
      ∀ (Lq : TypeIILeftLevel → Finset ℤ) (u : TypeIILeftLevel → ℤ),
      (∀ v ∈ L, v.natAbs ≤ V) → (∀ q ∈ A, Lq q ⊆ L) →
      (∀ q ∈ A, (q.t : ℝ) ∈ Icc T (2 * T) ∧ (q.auxiliary : ℝ) ∈ Icc D (2 * D) ∧
        q.t ∈ Finset.Icc 1 Tlim ∧ q.common ∈ Finset.Icc 1 N₀ ∧
        q.first ∈ Finset.Icc 1 N₁ ∧ q.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides q ∧ leftLevelScale q ≤ Smax ∧ q.common * q.first * q.second ≤ H ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1) →
      let R := M / (D * T * U)
      let E := leftReferenceDyadicCut Z₁
      let B := max 1 ⌊3 * R * (E : ℝ)⌋₊
      let C := ⌊3 * (E : ℝ) / R⌋₊
      1 ≤ H → Smax * V * (6 * E) + C + Smax ^ 2 * V ^ 2 * B ≤ H →
      (H : ℝ) ≤ x ^ A₀ → (B : ℝ) ≤ x ^ A₀ → (V : ℝ) ≤ x ^ A₀ → ((6 * E : ℕ) : ℝ) ≤ x ^ A₀ →
      (∑ q ∈ A, finitePointReferenceEnergy (leftReferenceLevel q) Z₁ (Lq q)
        (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
          (left_reference_long_scale_pos hM q) (zero_lt_one.trans_le hU) (leftReferenceShift q (u q) v))
        (fun _ => 1)) ≤
        K * x ^ ε * ((Tlim * N₀ * (L.card : ℝ)) * (1 + R) *
          ((N₁ : ℝ) * N₂ + (N₁ + (N₂ : ℝ)) * (L.card : ℝ)) +
          (L.card : ℝ) ^ 2 * ((D * R)⁻¹ + (6 * (E : ℝ)) + 1)) := by
  obtain ⟨K,hK,hCount⟩ := typeii_left_weighted_power_box hε hA₀
  refine ⟨4 * dyadicEnvelopeCoefficient * K,by have := dyadic_envelope_coefficient_pos; positivity,?_⟩
  intro x hx A L V Tlim N₀ N₁ N₂ Smax H M U Z₁ T D hM hU hZ hT hD Lq u hL hLq hA R E B C
    hH hBound hHx hBx hVx hZx
  have hU₀ := zero_lt_one.trans_le hU
  have hR : 0 < R := div_pos hM (by positivity)
  have hHelp (q : TypeIILeftLevel) (hq : q ∈ A) :
      0 < leftLevelScale q ∧ IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 := by
    obtain ⟨_,_,ht,hn₀,_,_,hd,_,_,hcop,hU⟩ := hA q hq
    have ht₀ : 0 < q.t := (Finset.mem_Icc.mp ht).1
    have hn₀' : 0 < q.common := (Finset.mem_Icc.mp hn₀).1
    have hd₀ := hd.1
    exact ⟨by unfold leftLevelScale; positivity,hcop,hU⟩
  obtain ⟨S,hS,hEq⟩ := left_reference_energies_finite hM hU hZ A Lq u hHelp
  have hE : 1 ≤ E := by
    have h₀ : (1 : ℝ) ≤ 161 * Z₁ := by linarith only [hZ]
    exact_mod_cast h₀.trans (Nat.le_ceil (161 * Z₁))
  have hS' (p : TypeIILeftPoint) (hp : p ∈ S) : TypeIILeftBox L Tlim N₀ N₁ N₂ (6 * E) B H D p := by
    obtain ⟨hpA,hv,hw,hCon,hHeight⟩ := hS p hp
    obtain ⟨ht,hd,ht',hn₀,hn₁,hn₂,hAux,hScale,hLevel,hCoprime,hInv⟩ := hA p.level hpA
    have hR' := left_reference_radius_pos hM hU₀ p.level
    obtain ⟨_,hLow,hHigh⟩ := left_reference_dyadic_skew hM hU₀ hD hT p.level hd ht
    have hRad := left_reference_radius_into_common_box hR hR' hZ hHigh hLow p.relative hHeight
    obtain ⟨hDiag,hUpp,hLow'⟩ := typeI_radius_support_entries hR hE p.relative hRad
    have hUpp' : (p.relative 0 1).natAbs ≤ B := hUpp.trans (le_max_right _ _)
    have hCL : C ≤ H := by have := hBound; omega
    have hv' := hLq p.level hpA hv
    have hw' := hLq p.level hpA hw
    have hNat := left_shear_key_nat_abs_bound hDiag hUpp' hLow' (hL _ hv') (hL _ hw')
      (s := leftLevelScale p.level)
    have hK' : (leftPointKey p).natAbs ≤ H := by
      refine hNat.trans (?_ : leftLevelScale p.level * V * (6 * E) + C +
        leftLevelScale p.level ^ 2 * V ^ 2 * B ≤ H)
      exact (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right (6 * E) (Nat.mul_le_mul_right V hScale)) C)
        (Nat.mul_le_mul_right B (Nat.mul_le_mul_right (V ^ 2) (Nat.pow_le_pow_left hScale 2)))).trans hBound
    exact ⟨hv',hw',ht',hn₀,hn₁,hn₂,hAux,hd.1,hCon,hDiag,hUpp',hLow'.trans hCL,hK',hLevel⟩
  rw [hEq]
  have hEnvelope (p : TypeIILeftPoint) (hp : p ∈ S) :
      dyadicReferenceSmoothEnvelope Z₁
        ((diagonalSkewFrame (leftReferenceRadius M U p.level) (left_reference_radius_pos hM hU₀ p.level))⁻¹ *
          realHeegnerMatrix p.relative *
          diagonalSkewFrame (leftReferenceRadius M U p.level) (left_reference_radius_pos hM hU₀ p.level)) ≤
        (4 * dyadicEnvelopeCoefficient) * (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹ := by
    let r := leftReferenceRadius M U p.level
    have hr := left_reference_radius_pos hM hU₀ p.level
    let D₀ := diagonalSkewFrame r hr
    have hBase := dyadic_envelope_div_coefficient_le (R := Z₁) (D₀⁻¹ * realHeegnerMatrix p.relative * D₀)
    rw [frame_radial_real_skew hr] at hBase
    have hBase' := (div_le_iff₀ dyadic_envelope_coefficient_pos).mp hBase
    obtain ⟨_,hLow,hHigh⟩ := left_reference_dyadic_skew hM hU₀ hD hT p.level
      (hA p.level (hS p hp).1).2.1 (hA p.level (hS p hp).1).1
    have hEnv := left_skew_envelope_comparable hR hr (by norm_num : (1 : ℝ) ≤ 4) hHigh
      (hLow.trans (le_mul_of_one_le_left hR.le (by norm_num))) p.relative
    calc
      _ ≤ (Real.sqrt (1 + skewedMatrixHeight r p.relative))⁻¹ * dyadicEnvelopeCoefficient := hBase'
      _ ≤ (4 * (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹) * dyadicEnvelopeCoefficient :=
        mul_le_mul_of_nonneg_right hEnv dyadic_envelope_coefficient_pos.le
      _ = _ := by ring
  refine (Finset.sum_le_sum hEnvelope).trans ?_
  rw [← Finset.mul_sum]
  have h := hCount x hx S L Tlim N₀ N₁ N₂ V (6 * E) B H hH (le_max_left _ _) hHx hBx hVx hZx
    (zero_lt_one.trans_le hD) hR hL hS'
  refine (mul_le_mul_of_nonneg_left h (by have := dyadic_envelope_coefficient_pos; positivity)).trans_eq ?_
  push_cast
  ring

end

noncomputable section
open Set

theorem typeII_physical_first_window_box (w ψ : ℝ → ℂ)
    (hw : Function.support w ⊆ Icc 1 2) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (u : ℤ) :
    let T := Finset.Icc 1 ⌊2 * M⌋₊
    let A := 2 * R + |(u : ℝ)| * (2 * M)
    let Z := Finset.Icc ⌈-A⌉ ⌊A⌋
    (∀ m ∈ T, 0 < m) ∧
      ∀ (m : ℕ), 0 < m → ∀ z : ℤ, (m ∉ T ∨ z ∉ Z) →
        ψ ((m : ℝ) / M) = 0 ∨ w (((z + u * (m : ℤ) : ℤ) : ℝ) / R) = 0 := by
  intro T A Z
  have hT (m : ℕ) (hm : m ∈ T) : 0 < m :=
    Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hm).1
  refine ⟨hT, fun m hm z hz => ?_⟩
  by_contra! h
  have hmUpper := (hψ h.1).2
  have hmu : (m : ℝ) ≤ 2 * M := (div_le_iff₀ hM).mp hmUpper
  have hMemT : m ∈ T := Finset.mem_Icc.mpr
    ⟨hm, (Nat.le_floor_iff (show 0 ≤ 2 * M by positivity)).mpr hmu⟩
  have hP := hw h.2
  have he : ((z + u * (m : ℤ) : ℤ) : ℝ) = (z : ℝ) + (u : ℝ) * (m : ℝ) := by push_cast; ring
  rw [he] at hP
  have hXlow : 0 ≤ (z : ℝ) + (u : ℝ) * (m : ℝ) :=
    hR.le.trans ((one_le_div hR).mp hP.1)
  have hXu := (div_le_iff₀ hR).mp hP.2
  have hZU : |(z : ℝ)| ≤ A := by
    calc
      _ = |((z : ℝ) + (u : ℝ) * (m : ℝ)) - (u : ℝ) * (m : ℝ)| := by congr 1; ring
      _ ≤ |(z : ℝ) + (u : ℝ) * (m : ℝ)| + |(u : ℝ) * (m : ℝ)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg hXlow, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)]
        exact add_le_add hXu (mul_le_mul_of_nonneg_left hmu (abs_nonneg _))
  obtain ⟨hL, hU⟩ := abs_le.mp hZU
  have hMemZ : z ∈ Z := Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hL, Int.le_floor.mpr hU⟩
  exact hz.elim (fun h => h hMemT) (fun h => h hMemZ)

theorem typeII_physical_difference_index_le
    (w₁ w₂ ψ : ℝ → ℂ) (hw₁ : Function.support w₁ ⊆ Icc 1 2)
    (hw₂ : Function.support w₂ ⊆ Icc 1 2) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M R S c m z : ℝ} (hM : 0 < M) (hR : 0 < R) (hRS : R ≤ S) (hc : 0 < c)
    (v : ℤ) (h : w₁ (z / R) * ψ (m / M) * w₂ ((z + m * c * (v : ℝ)) / S) ≠ 0) :
    |(v : ℝ)| ≤ 4 * S / (M * c) := by
  have hS := hR.trans_le hRS
  have h₁ : z / R ∈ Icc (1 : ℝ) 2 := hw₁ (fun h0 => h (by simp only [h0, zero_mul]))
  have h₂ : (z + m * c * (v : ℝ)) / S ∈ Icc (1 : ℝ) 2 := hw₂ (fun h0 => h (by simp only [h0, mul_zero]))
  have hm : m / M ∈ Icc (1 : ℝ) 2 := hψ (fun h0 => h (by simp only [h0, mul_zero, zero_mul]))
  have hMle : M ≤ m := (one_le_div hM).mp hm.1
  have hm₀ := hM.trans_le hMle
  have hz₀ : 0 ≤ z := ((one_le_div hR).mp h₁.1).trans' hR.le
  have hZu : z ≤ 2 * R := (div_le_iff₀ hR).mp h₁.2
  have hL₀ : 0 ≤ z + m * c * (v : ℝ) := ((one_le_div hS).mp h₂.1).trans' hS.le
  have hLu : z + m * c * (v : ℝ) ≤ 2 * S := (div_le_iff₀ hS).mp h₂.2
  have hA : |m * c * (v : ℝ)| ≤ 4 * S := calc
    _ = |(z + m * c * (v : ℝ)) - z| := by congr 1; ring
    _ ≤ |z + m * c * (v : ℝ)| + |z| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hL₀, abs_of_nonneg hz₀]
      linarith only [hLu, hZu, hRS]
  rw [abs_mul, abs_of_nonneg (mul_nonneg hm₀.le hc.le)] at hA
  apply (le_div_iff₀ (mul_pos hM hc)).mpr
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMle hc.le) (abs_nonneg _)).trans
    (by simpa only [mul_comm] using hA)

end

noncomputable section
open Finset Set
open scoped Classical

private def nonzeroSignedEntries (B : ℕ) : Finset ℤ := (boundedSignedEntries B).filter (· ≠ 0)

private theorem card_nonzero_signed_entries (B : ℕ) : (nonzeroSignedEntries B).card = 2 * B := by
  have he : nonzeroSignedEntries B = (boundedSignedEntries B).erase 0 := by
    ext u
    simp only [nonzeroSignedEntries,Finset.mem_filter,Finset.mem_erase, and_comm]
  have hZ : (0 : ℤ) ∈ boundedSignedEntries B := mem_bounded_signed_entries.mpr (by simp)
  rw [he, Finset.card_erase_of_mem hZ, boundedSignedEntries, Int.card_Icc]
  omega

end

noncomputable section
open Filter Finset Set
open scoped Classical Topology

private def leftLevelDyadicCell (q : TypeIILeftLevel) : ℕ × ℕ × ℕ :=
  (Nat.log 2 q.t, Nat.log 2 q.common, Nat.log 2 q.auxiliary)

private theorem natural_log_dyadic_cell {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ∈ Icc ((2 ^ Nat.log 2 n : ℕ) : ℝ) (2 * ((2 ^ Nat.log 2 n : ℕ) : ℝ)) := by
  refine ⟨by exact_mod_cast Nat.pow_log_le_self 2 hn.ne',?_⟩
  have h := (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le
  rw [pow_succ'] at h
  exact_mod_cast h

private theorem left_level_energy_sum_dyadic {S : Finset TypeIILeftLevel} (F : TypeIILeftLevel → ℝ) (X : ℕ)
    (hN : ∀ q ∈ S, q.t ≤ X ∧ q.common ≤ X ∧ q.auxiliary ≤ X) {E : ℝ}
    (hCell : ∀ c : ℕ × ℕ × ℕ, (∑ q ∈ S.filter (fun q => leftLevelDyadicCell q = c), F q) ≤ E) :
    (∑ q ∈ S, F q) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 * E := by
  let H := Finset.range (Nat.log 2 X + 1)
  let I := H ×ˢ (H ×ˢ H)
  have hMaps : (S : Set TypeIILeftLevel).MapsTo leftLevelDyadicCell I := by
    intro q hq
    obtain ⟨hT,hC,hD⟩ := hN q hq
    change leftLevelDyadicCell q ∈ I
    have h (n : ℕ) (hn : n ≤ X) : Nat.log 2 n ∈ H :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hn))
    exact Finset.mem_product.mpr ⟨h _ hT,Finset.mem_product.mpr ⟨h _ hC,h _ hD⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  calc
    _ ≤ ∑ i ∈ I, E := Finset.sum_le_sum fun i _ => hCell i
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,I,Finset.card_product,H,Finset.card_range,Nat.cast_mul]
      ring

private theorem dyadic_left_energy_cell_count_absorption {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ X : ℕ, (X : ℝ) ≤ x ^ A →
      ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 ≤ x ^ ε := by
  let b := ε / 4
  have hb : 0 < b := div_pos hε (by norm_num)
  let C := 1 + A / (Real.log 2 * b)
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_rpow_atTop hb).eventually_ge_atTop (C ^ 3)] with x hx hPow
  intro X hX
  have hx₀ := zero_lt_one.trans hx
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := LpfBaselineDensity.dyadic_nat_log_le_logarithm hx hA.le hX
  have hL := Real.log_le_rpow_div hx₀.le hb
  have hOne := Real.one_le_rpow hx.le hb.le
  have hA₂ : 0 ≤ A / Real.log 2 := div_nonneg hA.le h₂.le
  have hLog : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ C * x ^ b := by
    have h' := mul_le_mul_of_nonneg_left hL hA₂
    refine h.trans ((add_le_add hOne h').trans_eq ?_)
    dsimp only [C]
    rw [add_mul, one_mul]
    ring
  calc
    _ ≤ (C * x ^ b) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLog _
    _ = C ^ 3 * x ^ (b * 3) := by
      rw [mul_pow, show (x ^ b) ^ 3 = x ^ (b * 3) by
        simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hx₀.le b 3).symm]
    _ ≤ x ^ b * x ^ (b * 3) := mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀, show b + b * 3 = ε by unfold b; ring]

end

noncomputable section

theorem typeII_mixed_lower_energy_scales
    {M N U V K T N₀ N₁ N₂ D R L Z₁ : ℝ}
    (hM : 0 < M) (hN : 1 ≤ N) (hMU : M ≤ U) (hUV : U ≤ V)
    (hK : 1 ≤ K) (hV : V ≤ K * M * N) (hVN : V ≤ M * N ^ 2)
    (hT : 1 ≤ T) (hN₀ : 1 ≤ N₀) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hL : 0 ≤ L) (hZ₁ : 0 ≤ Z₁) (hD : 1 ≤ D) (hR : 0 < R) (hR₁ : R ≤ 1)
    (hN₁max : N₁ ≤ 2 * N / (T * N₀)) (hN₂max : N₂ ≤ 2 * N / (T * N₀))
    (hLmax : L ≤ 10 * (V / M) / (T * N₀))
    (hZmax : Z₁ ≤ 1 + M * N ^ 2 / V)
    (hSkew : M / (2 * T * U) ≤ D * R) :
    T * N₀ * L * (1 + R) * (N₁ * N₂ + N₁ * L + N₂ * L) +
      L ^ 2 * ((D * R)⁻¹ + Z₁) ≤
      3200 * K ^ 2 * ((V / M) * N ^ 2) := by
  let A := V / (M * (T * N₀))
  let B := N / (T * N₀)
  let W := M / (D * T * U)
  let Z := M * N ^ 2 / V
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hN₀pos : 0 < N₀ := zero_lt_one.trans_le hN₀
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hU := hM.trans_le hMU
  have hVpos := hU.trans_le hUV
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hW : 0 < W := by unfold W; positivity
  have hZ : 1 ≤ Z := (one_le_div hVpos).mpr hVN
  have hK₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hMainA : L ≤ 10 * A := by
    unfold A
    simpa only [div_mul_eq_div_div, mul_div_assoc] using hLmax
  have hN₁' : N₁ ≤ 2 * B := by unfold B; simpa only [mul_div_assoc] using hN₁max
  have hN₂' : N₂ ≤ 2 * B := by unfold B; simpa only [mul_div_assoc] using hN₂max
  have hBracket : N₁ * N₂ + N₁ * L + N₂ * L ≤ 20 * (B ^ 2 + 2 * B * A) := by
    have h₁ := mul_le_mul hN₁' hN₂' hN₂ (by positivity : 0 ≤ 2 * B)
    have h₂ := mul_le_mul hN₁' hMainA hL (by positivity : 0 ≤ 2 * B)
    have h₃ := mul_le_mul hN₂' hMainA hL (by positivity : 0 ≤ 2 * B)
    nlinarith only [h₁, h₂, h₃, sq_nonneg B]
  have hMain : T * N₀ * L * (1 + R) * (N₁ * N₂ + N₁ * L + N₂ * L) ≤
      400 * (N₀ * T * A * (1 + W) * (B ^ 2 + 2 * B * A)) := by
    have hG := mul_le_mul_of_nonneg_left hMainA (by positivity : 0 ≤ T * N₀)
    have hRW : 1 + R ≤ 2 * (1 + W) := by linarith only [hR₁, hW]
    calc
      _ ≤ ((T * N₀ * (10 * A)) * (2 * (1 + W))) * (20 * (B ^ 2 + 2 * B * A)) :=
        mul_le_mul (mul_le_mul hG hRW (by positivity) (by positivity))
          hBracket (by positivity) (by positivity)
      _ = _ := by ring
  have hInv : (D * R)⁻¹ ≤ 2 * (D * W)⁻¹ := by
    have h := (inv_le_inv₀ (mul_pos hDpos hR) (by positivity : 0 < M / (2 * T * U))).mpr hSkew
    calc
      _ ≤ (M / (2 * T * U))⁻¹ := h
      _ = _ := by unfold W; field_simp [hDpos.ne', hM.ne', hTpos.ne', hU.ne'] <;> ring
  have hTail : L ^ 2 * ((D * R)⁻¹ + Z₁) ≤ 400 * (A ^ 2 * ((D * W)⁻¹ + Z)) := by
    have hZ' : Z₁ ≤ 2 * Z := hZmax.trans (by linarith only [hZ])
    have hTwo : 0 ≤ A ^ 2 * ((D * W)⁻¹ + Z) := by positivity
    calc
      _ ≤ (10 * A) ^ 2 * (2 * (D * W)⁻¹ + 2 * Z) :=
        mul_le_mul (pow_le_pow_left₀ hL hMainA 2) (add_le_add hInv hZ') (by positivity) (by positivity)
      _ = 200 * (A ^ 2 * ((D * W)⁻¹ + Z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hTwo
  have hLong : V ≤ M * N * K ^ 2 := by
    have h := le_mul_of_one_le_right (zero_le_one.trans hK) hK
    rw [← pow_two] at h
    refine (hV.trans_eq (show K * M * N = (M * N) * K by ring)).trans ?_
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hProduct : U * V ≤ (M * N) ^ 2 * K ^ 2 := by
    calc
      U * V ≤ V ^ 2 := by simpa only [pow_two] using (mul_le_mul_of_nonneg_right hUV hVpos.le)
      _ ≤ (K * M * N) ^ 2 := pow_le_pow_left₀ hVpos.le hV 2
      _ = _ := by ring
  have hIdeal := LpfBaselineAux.typeII_mixed_shear_energy_profile hM hNpos hMU hVpos
    hT hN₀ hD hK₂ hLong hProduct
  change N₀ * T * A * (1 + W) * (B ^ 2 + 2 * B * A) +
      A ^ 2 * ((D * W)⁻¹ + Z) ≤ (8 * K ^ 2) * (V / M * N ^ 2) at hIdeal
  exact (add_le_add hMain hTail).trans (by rw [← mul_add]; exact
    (mul_le_mul_of_nonneg_left hIdeal (by norm_num : (0 : ℝ) ≤ 400)).trans_eq (by ring))

end

noncomputable section

private theorem typeii_mixed_left_dyadic_budget
    {M N U V K T N₀ T' N₀' N₁ N₂ D R L Z B : ℝ}
    (hM : 0 < M) (hN : 1 ≤ N) (hMU : M ≤ U) (hUV : U ≤ V)
    (hK : 1 ≤ K) (hV : V ≤ K * M * N) (hVN : V ≤ M * N ^ 2)
    (hT : 1 ≤ T) (hN₀ : 1 ≤ N₀) (hT' : 0 ≤ T') (hN₀' : 0 ≤ N₀')
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hD : 1 ≤ D) (hR : 0 < R) (hR₁ : R ≤ 1) (hB : 1 ≤ B)
    (hTmax : T' ≤ B * T) (hN₀max : N₀' ≤ B * N₀)
    (hN₁max : N₁ ≤ 2 * N / (T * N₀)) (hN₂max : N₂ ≤ 2 * N / (T * N₀))
    (hLmax : L ≤ B * (10 * (V / M) / (T * N₀)))
    (hZmax : Z ≤ B * (1 + M * N ^ 2 / V))
    (hSkew : M / (2 * T * U) ≤ D * R) :
    T' * N₀' * L * (1 + R) * (N₁ * N₂ + (N₁ + N₂) * L) + L ^ 2 * ((D * R)⁻¹ + Z) ≤
      3200 * B ^ 4 * K ^ 2 * (V / M * N ^ 2) := by
  have hB₀ := zero_lt_one.trans_le hB
  let L₀ := L / B
  let Z₀ := Z / B
  have hL₀ : 0 ≤ L₀ := div_nonneg hL hB₀.le
  have hZ₀ : 0 ≤ Z₀ := div_nonneg hZ hB₀.le
  have hLID : L = B * L₀ := by unfold L₀; field_simp [hB₀.ne']
  have hZID : Z = B * Z₀ := by unfold Z₀; field_simp [hB₀.ne']
  have hS := typeII_mixed_lower_energy_scales hM hN hMU hUV hK hV hVN hT hN₀ hN₁ hN₂ hL₀ hZ₀ hD hR hR₁
    hN₁max hN₂max ((div_le_iff₀ hB₀).mpr (by simpa only [mul_comm B] using hLmax))
    ((div_le_iff₀ hB₀).mpr (by simpa only [mul_comm B] using hZmax)) hSkew
  let E₁ := T * N₀ * L₀ * (1 + R) * (N₁ * N₂ + (N₁ + N₂) * L₀)
  let E₂ := L₀ ^ 2 * ((D * R)⁻¹ + Z₀)
  have hD₀ := zero_lt_one.trans_le hD
  have hQ : 0 ≤ (D * R)⁻¹ := by positivity
  have hBracket : N₁ * N₂ + (N₁ + N₂) * L ≤ B * (N₁ * N₂ + (N₁ + N₂) * L₀) := by
    rw [hLID,mul_add]
    have h := mul_le_mul_of_nonneg_right hB (mul_nonneg hN₁ hN₂)
    linarith only [h]
  have hTime : T' * N₀' ≤ (B * T) * (B * N₀) := mul_le_mul hTmax hN₀max hN₀' (by positivity)
  have hE₁ : T' * N₀' * L * (1 + R) * (N₁ * N₂ + (N₁ + N₂) * L) ≤ B ^ 4 * E₁ := calc
    _ ≤ (B * T) * (B * N₀) * L * (1 + R) * (B * (N₁ * N₂ + (N₁ + N₂) * L₀)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTime hL) (by positivity))
        hBracket (by positivity) (by positivity)
    _ = _ := by
      conv_lhs => rw [hLID]
      unfold E₁
      ring
  have hE₂ : L ^ 2 * ((D * R)⁻¹ + Z) ≤ B ^ 4 * E₂ := by
    have hZ' : (D * R)⁻¹ + Z ≤ B * ((D * R)⁻¹ + Z₀) := by
      conv_lhs => rw [hZID]
      rw [mul_add]
      have h := mul_le_mul_of_nonneg_right hB hQ
      linarith only [h]
    calc
      _ ≤ L ^ 2 * (B * ((D * R)⁻¹ + Z₀)) := mul_le_mul_of_nonneg_left hZ' (sq_nonneg _)
      _ = B ^ 3 * E₂ := by
        conv_lhs => rw [hLID]
        unfold E₂
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) (by unfold E₂; positivity)
  have hE : E₁ + E₂ ≤ 3200 * K ^ 2 * (V / M * N ^ 2) := by
    unfold E₁ E₂
    convert hS using 1
    ring
  exact (add_le_add hE₁ hE₂).trans (by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ B ^ 4)).trans_eq (by ring))

end

noncomputable section
open Finset Real

private theorem typeii_mixed_auxiliary_scales {x M N U V : ℝ} (hx : 2 ≤ x) (hM : 0 < M) (hN : 1 ≤ N)
    (hMU : M ≤ U) (hUV : U ≤ V) (hV : V ≤ x ^ (3 : ℕ)) (hNx : N ≤ x) :
    let Z₀ := 1 + U * V / (M * N ^ 2 * (1 + N ^ 2))
    let Z₁ := 1 + M * N ^ 2 / V
    let Z₂ := 1 + N ^ 2
    1 ≤ Z₀ ∧ 1 ≤ Z₁ ∧ 1 ≤ Z₂ ∧ U ≤ Z₀ * Z₁ * Z₂ ∧ Z₁ * Z₂ ≤ x ^ (8 : ℕ) := by
  intro Z₀ Z₁ Z₂
  have hN₀ := zero_lt_one.trans_le hN
  have hU := hM.trans_le hMU
  have hV₀ := hU.trans_le hUV
  have hQ : 0 < M * N ^ 2 * Z₂ := by unfold Z₂; positivity
  have hZ₀ : 1 ≤ Z₀ := le_add_of_nonneg_right (by positivity)
  have hZ₁ : 1 ≤ Z₁ := le_add_of_nonneg_right (by positivity)
  have hZ₂ : 1 ≤ Z₂ := le_add_of_nonneg_right (sq_nonneg N)
  have hProd : U * V / (M * N ^ 2 * Z₂) * (M * N ^ 2 / V) * Z₂ = U := by
    field_simp [hM.ne',hN₀.ne',hV₀.ne',(zero_lt_one.trans_le hZ₂).ne'] <;> ring
  have hWin : U ≤ Z₀ * Z₁ * Z₂ := by
    calc
      U = U * V / (M * N ^ 2 * Z₂) * (M * N ^ 2 / V) * Z₂ := hProd.symm
      _ ≤ Z₀ * Z₁ * Z₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
          (by positivity) (zero_le_one.trans hZ₀)) (zero_le_one.trans hZ₂)
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hN₂ : N ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hN₀.le hNx 2
  have hMN : M * N ^ 2 / V ≤ N ^ 2 := (div_le_iff₀ hV₀).mpr
    (by rw [mul_comm (N ^ 2) V]; exact mul_le_mul_of_nonneg_right (hMU.trans hUV) (sq_nonneg _))
  have hZx : Z₂ ≤ x ^ (3 : ℕ) := by
    have h := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    unfold Z₂
    nlinarith only [h,hN₂,one_le_pow₀ hx₁ (n := 2)]
  have hZ₁x : Z₁ ≤ x ^ (3 : ℕ) := (add_le_add le_rfl hMN).trans hZx
  have hPr := mul_le_mul hZ₁x hZx ((zero_le_one.trans hZ₂)) (pow_nonneg hx₀.le _)
  have h' : x ^ (3 : ℕ) * x ^ (3 : ℕ) ≤ x ^ (8 : ℕ) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hx₁ (by decide)
  exact ⟨hZ₀,hZ₁,hZ₂,hWin,hPr.trans h'⟩

private theorem typeii_mixed_logarithmic_power {x U N M V ν : ℝ} (hx : 2 ≤ x) (hν : 0 < ν)
    (hU : 1 ≤ U) (hUx : U ≤ x ^ (3 : ℕ)) (hN : 1 ≤ N) (hNx : N ≤ x)
    (hM : 0 < M) (hMU : M ≤ U) (hUV : U ≤ V) (hVx : V ≤ x ^ (3 : ℕ)) :
    let ε := ν / 256
    let R := 16 * x ^ (ν / 16)
    let Z₁ := 1 + M * N ^ 2 / V
    let Z₂ := 1 + N ^ 2
    (1 + Real.log U) * (Z₁ * Z₂) ^ ε * x ^ (2 * ε) * R ≤
      (16 * (1 + 384 / ν)) * x ^ (ν / 8) := by
  intro ε R Z₁ Z₂
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have he : 0 ≤ ε := by unfold ε; positivity
  have hZ := typeii_mixed_auxiliary_scales hx hM hN hMU hUV hVx hNx
  have hL := Real.log_le_log (zero_lt_one.trans_le hU) hUx
  rw [Real.log_pow,Nat.cast_ofNat] at hL
  have hℓ := Real.log_le_rpow_div hx₀.le (show 0 < ν / 128 by positivity)
  have hOne := Real.one_le_rpow hx₁ (show (0 : ℝ) ≤ ν / 128 by positivity)
  have hLog : 1 + Real.log U ≤ (1 + 384 / ν) * x ^ (ν / 128) := by
    have h := hℓ.trans_eq (show x ^ (ν / 128) / (ν / 128) = 128 / ν * x ^ (ν / 128) by
      field_simp [hν.ne'] <;> ring)
    rw [add_mul, one_mul, show (384 / ν : ℝ) * x ^ (ν / 128) = 3 * (128 / ν * x ^ (ν / 128)) by ring]
    linarith only [hL,h,hOne]
  have hZ₁₂ : 0 ≤ Z₁ * Z₂ := mul_nonneg (zero_le_one.trans hZ.2.1) (zero_le_one.trans hZ.2.2.1)
  have hZP : (Z₁ * Z₂) ^ ε ≤ x ^ (8 * ε) := by
    have h := Real.rpow_le_rpow hZ₁₂ hZ.2.2.2.2 he
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le, Nat.cast_ofNat] at h
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ (1 + 384 / ν) * x ^ (ν / 128) * x ^ (8 * ε) * x ^ (2 * ε) * R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hLog hZP (Real.rpow_nonneg hZ₁₂ _) (by positivity)) (by positivity)) hR
    _ = (16 * (1 + 384 / ν)) * x ^ (ν / 128 + 8 * ε + 2 * ε + ν / 16) := by
      unfold R
      simp only [Real.rpow_add hx₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by unfold ε; linarith only [hν]))
      (by positivity)

end

noncomputable section

private theorem typeii_left_box_polynomial_budget {x M U V T D N₀ Z₁ : ℝ} (hx : 162 ≤ x)
    (hM : 1 ≤ M) (hMU : M ≤ U) (hUV : U ≤ V) (hVx : V ≤ x ^ (3 : ℕ))
    (hT : T ∈ Set.Icc (1 : ℝ) (x ^ (3 : ℕ))) (hD : D ∈ Set.Icc (1 : ℝ) (x ^ (3 : ℕ)))
    (hN₀ : 1 ≤ N₀) (hZ₁ : Z₁ ∈ Set.Icc (1 : ℝ) (x ^ (3 : ℕ)))
    (Smax : ℕ) (hSmax : (Smax : ℝ) ≤ x ^ (8 : ℕ)) :
    let R := M / (D * T * U)
    let E := leftReferenceDyadicCut Z₁
    let B := max 1 ⌊3 * R * (E : ℝ)⌋₊
    let C := ⌊3 * (E : ℝ) / R⌋₊
    let H := ⌊x ^ (30 : ℕ)⌋₊
    let V₀ := ⌊4 * V / (M * (T * N₀))⌋₊
    1 ≤ H ∧ Smax * V₀ * (6 * E) + C + Smax ^ 2 * V₀ ^ 2 * B ≤ H ∧
      (H : ℝ) ≤ x ^ (30 : ℕ) ∧ (B : ℝ) ≤ x ^ (30 : ℕ) ∧
      (V₀ : ℝ) ≤ x ^ (30 : ℕ) ∧ ((6 * E : ℕ) : ℝ) ≤ x ^ (30 : ℕ) := by
  intro R E B C H V₀
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 162).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hM₀ := zero_lt_one.trans_le hM
  have hT₀ := zero_lt_one.trans_le hT.1
  have hD₀ := zero_lt_one.trans_le hD.1
  have hU := hM₀.trans_le hMU
  have hV := hU.trans_le hUV
  have hRx : 0 < R := div_pos hM₀ (by positivity)
  have hR₁ : R ≤ 1 := (div_le_one (by positivity)).2 (by
    calc
      M ≤ U := hMU
      _ ≤ D * T * U := le_mul_of_one_le_left hU.le (one_le_mul_of_one_le_of_one_le hD.1 hT.1))
  have hE : (E : ℝ) ≤ x ^ (4 : ℕ) := by
    have hZ₀ : 0 ≤ Z₁ := zero_le_one.trans hZ₁.1
    have h₁ := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 161) hZ₀)
    have h₂ := mul_le_mul_of_nonneg_right hx (pow_nonneg hx₀.le 3)
    have h₃ := mul_le_mul_of_nonneg_left hZ₁.2 (show 0 ≤ (161 : ℝ) by norm_num)
    have h₄ := one_le_pow₀ hx₁ (n := 3)
    change (E : ℝ) < 161 * Z₁ + 1 at h₁
    nlinarith only [h₁,h₂,h₃,h₄]
  have h6 : ((6 * E : ℕ) : ℝ) ≤ x ^ (5 : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ x * x ^ (4 : ℕ) := mul_le_mul ((by norm_num : (6 : ℝ) ≤ 162).trans hx) hE
        (Nat.cast_nonneg _) hx₀.le
      _ = _ := by ring
  have hV₀ : (V₀ : ℝ) ≤ x ^ (4 : ℕ) := by
    have hDen : 1 ≤ M * (T * N₀) := one_le_mul_of_one_le_of_one_le hM
      (one_le_mul_of_one_le_of_one_le hT.1 hN₀)
    have hNum : 0 ≤ 4 * V := by positivity
    have hF : (V₀ : ℝ) ≤ 4 * V / (M * (T * N₀)) := Nat.floor_le (by positivity)
    calc
      _ ≤ 4 * V := hF.trans (div_le_self hNum hDen)
      _ ≤ x * x ^ (3 : ℕ) := mul_le_mul ((by norm_num : (4 : ℝ) ≤ 162).trans hx) hVx hV.le hx₀.le
      _ = _ := by ring
  have hB : (B : ℝ) ≤ x ^ (5 : ℕ) := by
    dsimp only [B]
    rw [Nat.cast_max,Nat.cast_one]
    apply max_le (one_le_pow₀ hx₁)
    refine (Nat.floor_le (show 0 ≤ 3 * R * (E : ℝ) by positivity)).trans ?_
    calc
      _ ≤ 3 * (1 : ℝ) * x ^ (4 : ℕ) := mul_le_mul
        (mul_le_mul_of_nonneg_left hR₁ (by norm_num)) hE (Nat.cast_nonneg _) (by norm_num)
      _ ≤ x * x ^ (4 : ℕ) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 162).trans hx) (pow_nonneg hx₀.le _)
      _ = _ := by ring
  have hInv : R⁻¹ ≤ x ^ (9 : ℕ) := by
    dsimp only [R]
    rw [inv_div]
    calc
      _ ≤ D * T * U := div_le_self (by positivity) hM
      _ ≤ x ^ (3 : ℕ) * x ^ (3 : ℕ) * x ^ (3 : ℕ) :=
        mul_le_mul (mul_le_mul hD.2 hT.2 hT₀.le (pow_nonneg hx₀.le _))
          (hUV.trans hVx) hU.le (by positivity)
      _ = _ := by ring
  have hC : (C : ℝ) ≤ x ^ (14 : ℕ) := by
    refine (Nat.floor_le (show 0 ≤ 3 * (E : ℝ) / R by positivity)).trans ?_
    rw [div_eq_mul_inv]
    calc
      _ ≤ (3 * x ^ (4 : ℕ)) * x ^ (9 : ℕ) := mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num))
        hInv (inv_nonneg.mpr hRx.le) (by positivity)
      _ ≤ (x * x ^ (4 : ℕ)) * x ^ (9 : ℕ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 162).trans hx) (pow_nonneg hx₀.le _))
        (pow_nonneg hx₀.le _)
      _ = _ := by ring
  have hFirst : ((Smax * V₀ * (6 * E) : ℕ) : ℝ) ≤ x ^ (17 : ℕ) := by
    push_cast
    have hm := mul_le_mul hSmax hV₀ (Nat.cast_nonneg _) (pow_nonneg hx₀.le _)
    have h := mul_le_mul hm h6 (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hx₀.le 8) (pow_nonneg hx₀.le 4))
    push_cast at h
    convert h using 1 <;> ring
  have hLast : ((Smax ^ 2 * V₀ ^ 2 * B : ℕ) : ℝ) ≤ x ^ (29 : ℕ) := by
    push_cast
    have hm := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hSmax 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hV₀ 2) (sq_nonneg _) (sq_nonneg _)
    have h := mul_le_mul hm hB (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    convert h using 1 <;> ring
  have hPow (n : ℕ) (hn : n ≤ 30) : x ^ n ≤ x ^ (30 : ℕ) := pow_le_pow_right₀ hx₁ hn
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_one] using one_le_pow₀ hx₁ (n := 30)), Nat.le_floor ?_,
    Nat.floor_le (pow_nonneg hx₀.le _),hB.trans (hPow 5 (by decide)),hV₀.trans (hPow 4 (by decide)),
    h6.trans (hPow 5 (by decide))⟩
  push_cast
  calc
    _ ≤ x ^ (17 : ℕ) + x ^ (14 : ℕ) + x ^ (29 : ℕ) := by
      have h := add_le_add (add_le_add hFirst hC) hLast
      push_cast at h
      exact h
    _ ≤ x ^ (29 : ℕ) + x ^ (29 : ℕ) + x ^ (29 : ℕ) :=
      (add_le_add (add_le_add (pow_le_pow_right₀ hx₁ (by decide)) (pow_le_pow_right₀ hx₁ (by decide))) le_rfl)
    _ = 3 * x ^ (29 : ℕ) := by ring
    _ ≤ x * x ^ (29 : ℕ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 162).trans hx) (pow_nonneg hx₀.le 29)
    _ = x ^ (30 : ℕ) := (pow_succ' x 29).symm

end

noncomputable section

private theorem typeII_square_root_shift_dvd_iff (q l t : ℤ) :
    q ∣ (l + q * t) ^ 2 + 1 ↔ q ∣ l ^ 2 + 1 := by
  have hD : q ∣ (l + q * t) ^ 2 - l ^ 2 := by
    use t * (2 * l + q * t)
    ring
  have hEq : (l + q * t) ^ 2 + 1 = (l ^ 2 + 1) + ((l + q * t) ^ 2 - l ^ 2) := by ring
  rw [hEq]
  constructor
  · intro h
    convert dvd_sub h hD using 1 <;> ring
  · intro h
    exact dvd_add h hD

end

noncomputable section
open Finset
open scoped Classical

private theorem typeii_unreduced_shift_root_condition {m b c : ℕ}
    (hbc : b.Coprime c) (r v z : ℤ) (hr : (c : ℤ) ∣ (b : ℤ) * r - 1) :
    let l₁ := z + (m : ℤ) * b * r * v
    let l₂ := l₁ - (m : ℤ) * v
    (((m * b : ℕ) : ℤ) ∣ l₁ ^ 2 + 1 ∧ ((m * c : ℕ) : ℤ) ∣ l₂ ^ 2 + 1) ↔
      (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1) := by
  intro l₁ l₂
  obtain ⟨u, hu⟩ := hr
  have he₁ : l₁ = z + ((m * b : ℕ) : ℤ) * (r * v) := by dsimp only [l₁]; push_cast; ring
  have he₂ : l₂ = z + ((m * c : ℕ) : ℤ) * (u * v) := by
    dsimp only [l₂,l₁]
    push_cast
    linear_combination ((m : ℤ) * v) * hu
  rw [he₁, he₂, typeII_square_root_shift_dvd_iff, typeII_square_root_shift_dvd_iff]
  have hc : (m * b).lcm (m * c) = m * b * c := by
    rw [Nat.lcm_mul_left, hbc.lcm_eq_mul, mul_assoc]
  rw [← Int.coe_lcm_dvd_iff, Int.lcm_natCast_natCast, hc]

private def typeIIPairedIntegerRoots (m b c : ℕ) (P Q : Finset ℤ) : Finset (ℤ × ℤ) :=
  (P ×ˢ Q).filter fun z => (m : ℤ) ∣ z.1 - z.2 ∧
    (((m * b : ℕ) : ℤ) ∣ z.1 ^ 2 + 1) ∧ (((m * c : ℕ) : ℤ) ∣ z.2 ^ 2 + 1)

private def typeIIUnreducedShiftPairs (m b c : ℕ) (r : ℤ) (P Q V : Finset ℤ) : Finset (ℤ × ℤ) :=
  (V.sigma fun v => (P.image fun l => l - (m : ℤ) * b * r * v).filter fun z =>
    z + (m : ℤ) * b * r * v - (m : ℤ) * v ∈ Q ∧ (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1)).image
      fun p => (p.1,p.2)

private theorem typeii_unreduced_shift_mem {m b c : ℕ} {r : ℤ} {P Q V : Finset ℤ} {v z : ℤ} :
    (v,z) ∈ typeIIUnreducedShiftPairs m b c r P Q V ↔
      v ∈ V ∧ z + (m : ℤ) * b * r * v ∈ P ∧ z + (m : ℤ) * b * r * v - (m : ℤ) * v ∈ Q ∧
        (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1) := by
  change _ ↔ _
  simp only [typeIIUnreducedShiftPairs, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v',z'⟩, ⟨hv,⟨⟨l,hl,he⟩,hZ⟩⟩,hV,hz⟩
    dsimp only at hv hZ he hV hz
    subst v'; subst z
    obtain rfl : l = z' + (m : ℤ) * b * r * v := by linarith only [he]
    exact ⟨hv,hl,hZ⟩
  · rintro ⟨hv,h₁,h₂,hZ⟩
    refine ⟨⟨v,z⟩,⟨hv,⟨⟨z + (m : ℤ) * b * r * v,h₁,?_⟩,h₂,hZ⟩⟩,rfl,rfl⟩
    ring

private theorem typeii_shift_root_pair_reindex {m b c : ℕ} (hm : 0 < m) (hbc : b.Coprime c) {r : ℤ}
    (hr : (c : ℤ) ∣ (b : ℤ) * r - 1) (P Q V : Finset ℤ) (F : ℤ → ℤ → ℂ)
    (hV : ∀ l ∈ typeIIPairedIntegerRoots m b c P Q, F l.1 l.2 ≠ 0 → (l.1 - l.2) / (m : ℤ) ∈ V) :
    (∑ l ∈ typeIIPairedIntegerRoots m b c P Q, F l.1 l.2) =
      ∑ i ∈ typeIIUnreducedShiftPairs m b c r P Q V,
        F (i.2 + (m : ℤ) * b * r * i.1) (i.2 + (m : ℤ) * b * r * i.1 - (m : ℤ) * i.1) := by
  let S := typeIIPairedIntegerRoots m b c P Q
  let T := typeIIUnreducedShiftPairs m b c r P Q V
  let T' := S.filter fun l : ℤ × ℤ => (l.1 - l.2) / (m : ℤ) ∈ V
  let g (i : ℤ × ℤ) : ℤ × ℤ := (i.2 + (m : ℤ) * b * r * i.1,
    i.2 + (m : ℤ) * b * r * i.1 - (m : ℤ) * i.1)
  have hm₀ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hgV (i : ℤ × ℤ) : ((g i).1 - (g i).2) / (m : ℤ) = i.1 := by
    have hDiff : (g i).1 - (g i).2 = i.1 * (m : ℤ) := by dsimp only [g]; ring
    rw [hDiff, Int.mul_ediv_cancel _ hm₀]
  have hG (i : ℤ × ℤ) (hi : i ∈ T) : g i ∈ T' := by
    obtain ⟨hv,hP,hQ,hZ⟩ := typeii_unreduced_shift_mem.mp hi
    have hD : (m : ℤ) ∣ (g i).1 - (g i).2 := ⟨i.1, by dsimp only [g]; ring⟩
    have hroot := (typeii_unreduced_shift_root_condition hbc r i.1 i.2 hr).2 hZ
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP,hQ⟩,hD,hroot⟩,
      by rwa [hgV]⟩
  have hInj : Function.Injective g := by
    intro i j hij
    have hV : i.1 = j.1 := (hgV i).symm.trans ((congrArg (fun w : ℤ × ℤ => (w.1 - w.2) / (m : ℤ)) hij).trans (hgV j))
    have hFirst := congrArg Prod.fst hij
    change i.2 + (m : ℤ) * b * r * i.1 = j.2 + (m : ℤ) * b * r * j.1 at hFirst
    rw [hV] at hFirst
    exact Prod.ext hV (add_right_cancel hFirst)
  have hSurj (l : ℤ × ℤ) (hl : l ∈ T') : ∃ i ∈ T, g i = l := by
    obtain ⟨hl',hv⟩ := Finset.mem_filter.mp hl
    obtain ⟨hp,hD,hR₁,hR₂⟩ := Finset.mem_filter.mp hl'
    let v := (l.1 - l.2) / (m : ℤ)
    let z := l.1 - (m : ℤ) * b * r * v
    have hDiff : (m : ℤ) * v = l.1 - l.2 := (mul_comm _ _).trans (Int.ediv_mul_cancel hD)
    have h₁ : z + (m : ℤ) * b * r * v = l.1 := by dsimp only [z]; ring
    have h₂ : z + (m : ℤ) * b * r * v - (m : ℤ) * v = l.2 := by rw [h₁,hDiff]; ring
    have hC := (Finset.mem_product.mp hp)
    have hRoot := (typeii_unreduced_shift_root_condition hbc r v z hr).1
      (show (((m * b : ℕ) : ℤ) ∣ (z + (m : ℤ) * b * r * v) ^ 2 + 1) ∧
        (((m * c : ℕ) : ℤ) ∣ (z + (m : ℤ) * b * r * v - (m : ℤ) * v) ^ 2 + 1) from
        ⟨h₁.symm ▸ hR₁,h₂.symm ▸ hR₂⟩)
    exact ⟨(v,z),typeii_unreduced_shift_mem.mpr ⟨hv,h₁.symm ▸ hC.1,h₂.symm ▸ hC.2,hRoot⟩,Prod.ext h₁ h₂⟩
  have he : (∑ l ∈ S, F l.1 l.2) = ∑ l ∈ T', F l.1 l.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hNot => ?_
    by_contra h
    exact hNot (Finset.mem_filter.mpr ⟨hl,hV l hl h⟩)
  exact he.trans (Finset.sum_bij (s := T) (t := T') (fun i _ => g i) hG
    (fun i _ j _ hij => hInj hij) (fun l hl => by
      obtain ⟨i,hi,he⟩ := hSurj l hl
      exact ⟨i,hi,he⟩) (fun i _ => rfl)).symm

end

noncomputable section
open Finset Set
open scoped Classical

private theorem typeii_unreduced_shift_sum_rows (m b c : ℕ) (r : ℤ) (P Q V : Finset ℤ) (F : ℤ → ℤ → ℂ) :
    (∑ i ∈ typeIIUnreducedShiftPairs m b c r P Q V, F i.1 i.2) =
      ∑ v ∈ V, ∑ z ∈ (P.image fun l => l - (m : ℤ) * b * r * v).filter (fun z =>
        z + (m : ℤ) * b * r * v - (m : ℤ) * v ∈ Q ∧ (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1)), F v z := by
  unfold typeIIUnreducedShiftPairs
  rw [Finset.sum_image (fun p _ q _ h => by cases p; cases q; cases h; rfl),Finset.sum_sigma']

private theorem typeii_sum_of_two_finite_supports {A : Type*} [DecidableEq A] (P Q : Finset A) (F : A → ℂ)
    (hP : ∀ a ∈ Q, a ∉ P → F a = 0) (hQ : ∀ a ∈ P, a ∉ Q → F a = 0) :
    (∑ a ∈ P, F a) = ∑ a ∈ Q, F a := by
  have hl : P ∩ Q ⊆ P := Finset.inter_subset_left
  have hr : P ∩ Q ⊆ Q := Finset.inter_subset_right
  have h₁ : (∑ a ∈ P ∩ Q, F a) = ∑ a ∈ P, F a := Finset.sum_subset hl fun a ha h =>
    hQ a ha (fun hq => h (Finset.mem_inter.mpr ⟨ha,hq⟩))
  have h₂ : (∑ a ∈ P ∩ Q, F a) = ∑ a ∈ Q, F a := Finset.sum_subset hr fun a ha h =>
    hP a ha (fun hp => h (Finset.mem_inter.mpr ⟨hp,ha⟩))
  exact h₁.symm.trans h₂

private theorem cast_integer_outside_window_zero (w : ℝ → ℂ) (hw : Function.support w ⊆ Icc 1 2)
    {U : ℝ} (hU : 0 < U) (l : ℤ) (hl : l ∉ Finset.Icc 0 ⌊2 * U⌋) : w ((l : ℝ) / U) = 0 := by
  by_contra h
  obtain ⟨ha,hb⟩ := hw h
  exact hl (Finset.mem_Icc.mpr ⟨by exact_mod_cast hU.le.trans ((one_le_div hU).mp ha),
    Int.le_floor.mpr ((div_le_iff₀ hU).mp hb)⟩)

set_option maxHeartbeats 1800000 in
private theorem typeii_physical_integer_pair_row (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V)
    {m s b c : ℕ} (hm : 0 < m) (hs : 0 < s) (hbc : b.Coprime c) (r : ℤ) (hr : (c : ℤ) ∣ (b : ℤ) * r - 1)
    (Z : ℤ → Finset ℤ)
    (hCut : ∀ v z : ℤ, z ∉ Z v → ψ ((m : ℝ) / M) = 0 ∨
      w₁ (((z + (m : ℤ) * ((s : ℤ) * b * r * v) : ℤ) : ℝ) / U) = 0) :
    let P := Finset.Icc 0 ⌊2 * U⌋
    let Q := Finset.Icc 0 ⌊2 * V⌋
    let J := nonzeroSignedEntries ⌊4 * V / (M * (s : ℝ))⌋₊
    (∑ l ∈ typeIIPairedIntegerRoots (m * s) b c P Q,
      if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ ((l.2 : ℝ) / V)) =
      ∑ v ∈ J, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
        let L := ((z + (m : ℤ) * ((s : ℤ) * b * r * v) : ℤ) : ℝ)
        w₁ (L / U) * ψ ((m : ℝ) / M) * w₂ ((L - (m : ℝ) * s * (v : ℝ)) / V) := by
  intro P Q J
  let F (l₁ l₂ : ℤ) := if l₁ = l₂ then 0 else w₁ ((l₁ : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ ((l₂ : ℝ) / V)
  have hS : 0 < (s : ℝ) := by exact_mod_cast hs
  have hmS := Nat.mul_pos hm hs
  have hmS' : (0 : ℤ) < (m * s : ℕ) := by exact_mod_cast hmS
  have hSet (l : ℤ × ℤ) (hl : l ∈ typeIIPairedIntegerRoots (m * s) b c P Q) (hF : F l.1 l.2 ≠ 0) :
      (l.1 - l.2) / (m * s : ℕ) ∈ J := by
    have hd := (Finset.mem_filter.mp hl).2.1
    let v := (l.1 - l.2) / (m * s : ℕ)
    have hv : v * ((m * s : ℕ) : ℤ) = l.1 - l.2 := Int.ediv_mul_cancel hd
    have hNe : l.1 ≠ l.2 := by intro he; exact hF (if_pos he)
    have hv₀ : v ≠ 0 := by intro he; rw [he, zero_mul] at hv; exact hNe (sub_eq_zero.mp hv.symm)
    have hReal : (l.2 : ℝ) = (l.1 : ℝ) + (m : ℝ) * s * ((-v : ℤ) : ℝ) := by
      have he : ((v * ((m * s : ℕ) : ℤ) : ℤ) : ℝ) = ((l.1 - l.2 : ℤ) : ℝ) := congrArg Int.cast hv
      push_cast at he ⊢
      linear_combination he
    have hNZ : w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / M) *
        w₂ (((l.1 : ℝ) + (m : ℝ) * s * ((-v : ℤ) : ℝ)) / V) ≠ 0 := by
      rw [← hReal]
      simpa only [F,if_neg hNe] using hF
    have h := typeII_physical_difference_index_le w₁ w₂ ψ h₁ h₂ hψ hM hU hUV hS (-v) hNZ
    have habs : ((v.natAbs : ℕ) : ℝ) ≤ 4 * V / (M * (s : ℝ)) :=
      by simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_neg,abs_neg] using h
    exact Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (Nat.le_floor habs),hv₀⟩
  rw [typeii_shift_root_pair_reindex hmS hbc hr P Q J F hSet]
  let K (v z : ℤ) : ℂ := F (z + ((m * s : ℕ) : ℤ) * b * r * v)
    (z + ((m * s : ℕ) : ℤ) * b * r * v - ((m * s : ℕ) : ℤ) * v)
  change (∑ i ∈ typeIIUnreducedShiftPairs (m * s) b c r P Q J, K i.1 i.2) = _
  rw [typeii_unreduced_shift_sum_rows (m * s) b c r P Q J K]
  refine Finset.sum_congr rfl fun v hv => ?_
  let u := (s : ℤ) * b * r * v
  let A (z : ℤ) := z + (m : ℤ) * u
  let B (z : ℤ) := A z - ((m * s : ℕ) : ℤ) * v
  let G (z : ℤ) := w₁ ((A z : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ ((B z : ℝ) / V)
  have hv₀ := (Finset.mem_filter.mp hv).2
  have hF (z : ℤ) : F (A z) (B z) = G z := by
    have hNe : A z ≠ B z := by
      intro h
      exact mul_ne_zero hmS'.ne' hv₀ (by unfold B at h; linarith only [h])
    exact if_neg hNe
  have hA (z : ℤ) : A z = z + ((m * s : ℕ) : ℤ) * b * r * v := by dsimp only [A,u]; push_cast; ring
  have hB (z : ℤ) : ((B z : ℤ) : ℝ) = (A z : ℝ) - (m : ℝ) * s * (v : ℝ) := by dsimp only [B]; push_cast; ring
  change _ = ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
    w₁ ((A z : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ (((A z : ℝ) - (m : ℝ) * s * (v : ℝ)) / V)
  simp_rw [K, ← hA, show ∀ z, A z - ((m * s : ℕ) : ℤ) * v = B z from fun _ => rfl, hF, ← hB]
  apply typeii_sum_of_two_finite_supports
  · intro z hz hNot
    obtain ⟨_,hDiv⟩ := Finset.mem_filter.mp hz
    by_cases hp : A z ∈ P
    · have hImg : z ∈ P.image (fun l => l - ((m * s : ℕ) : ℤ) * b * r * v) :=
        Finset.mem_image.mpr ⟨A z,hp,by rw [hA]; ring⟩
      have hNotQ : B z ∉ Q := fun hq => hNot (Finset.mem_filter.mpr ⟨hImg,hq,hDiv⟩)
      unfold G
      rw [cast_integer_outside_window_zero w₂ h₂ (hU.trans_le hUV) (B z) hNotQ, mul_zero]
    · unfold G
      rw [cast_integer_outside_window_zero w₁ h₁ hU (A z) hp,zero_mul,zero_mul]
  · intro z hz hNot
    have hDiv := (Finset.mem_filter.mp hz).2.2
    have hNot' : z ∉ Z v := fun h => hNot (Finset.mem_filter.mpr ⟨h,hDiv⟩)
    rcases hCut v z hNot' with h | h
    · simp only [G,h,mul_zero,zero_mul]
    · change w₁ ((A z : ℝ) / U) = 0 at h
      simp only [G,h,zero_mul]

end

noncomputable section
open Filter Finset MeasureTheory Set LpfBaselineRootPhases
open scoped Classical SchwartzMap Topology MatrixGroups

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private def typeIIPhysicalLevelCofactors (M : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2 * M⌋₊

private def typeIIPhysicalLevelRootBox (M U : ℝ) (u : ℤ) : Finset ℤ :=
  let A := 2 * U + |(u : ℝ)| * (2 * M)
  Finset.Icc ⌈-A⌉ ⌊A⌋

private def typeIIPhysicalLevelShifts (M V : ℝ) (q : TypeIILeftLevel) : Finset ℤ :=
  nonzeroSignedEntries ⌊4 * V / (M * ((q.t : ℝ) * q.common))⌋₊

private def typeIIPhysicalLevelShiftSlope (q : TypeIILeftLevel) (v : ℤ) : ℝ :=
  -(leftLevelScale q : ℝ) * (v : ℝ)

private def typeIIPhysicalLevelHaarRow (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (q : TypeIILeftLevel) (v : ℤ) : ℂ :=
  ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ,
    w₁ (z / U) * ψ (a / M) * w₂ ((z + a * typeIIPhysicalLevelShiftSlope q v) / V)

private def typeIIPhysicalLevelRow (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (q : TypeIILeftLevel) (inverse v : ℤ) : ℂ :=
  let P := typeIIPhysicalLevelCofactors M
  let u := leftReferenceShift q inverse v
  let Z := typeIIPhysicalLevelRootBox M U u
  ∑ p ∈ typeIIPairRootBox (leftReferenceLevel q) P Z,
    let z := ((p.2 + u * (p.1 : ℤ) : ℤ) : ℝ)
    w₁ (z / U) * ψ ((p.1 : ℝ) / M) * w₂ ((z + (p.1 : ℝ) * typeIIPhysicalLevelShiftSlope q v) / V)

private def typeIIPhysicalCenteredLevel (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ) (q : TypeIILeftLevel) (inverse : ℤ) : ℂ :=
  let K := leftReferenceLevel q
  let T := typeIIPhysicalLevelShifts M V q
  let m := leftReferenceLongScale M q
  let c := ((quadraticRoots K).card : ℂ) / ((realSL2FrameHaar (gamma0FrameDomain K)).toReal : ℂ)
  4 * (∑ v ∈ T, typeIIPhysicalLevelRow w₁ w₂ ψ m U V q inverse v) -
    c * (∑ v ∈ T, typeIIPhysicalLevelHaarRow w₁ w₂ ψ m U V q v)

private theorem typeii_physical_level_shifts_mem {M V : ℝ} (hM : 0 < M) (hV : 0 ≤ V) {q : TypeIILeftLevel}
    (ht : 0 < q.t) (hn : 0 < q.common) {v : ℤ} (hv : v ∈ typeIIPhysicalLevelShifts M V q) :
    v ≠ 0 ∧ |(v : ℝ)| ≤ 4 * V / (M * ((q.t : ℝ) * q.common)) := by
  obtain ⟨h,hv₀⟩ := Finset.mem_filter.mp hv
  refine ⟨hv₀,?_⟩
  have ht' : 0 < (q.t : ℝ) := by exact_mod_cast ht
  have hn' : 0 < (q.common : ℝ) := by exact_mod_cast hn
  have hN := mem_bounded_signed_entries.mp h
  have hN' : ((v.natAbs : ℕ) : ℝ) ≤ (⌊4 * V / (M * ((q.t : ℝ) * q.common))⌋₊ : ℕ) := by exact_mod_cast hN
  simpa only [Nat.cast_natAbs,Int.cast_abs] using hN'.trans (Nat.floor_le (by positivity))

end

noncomputable section
open Finset Set
open scoped Classical

private def typeIIPhysicalOffDiagonalLevel (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (q : TypeIILeftLevel) : ℂ :=
  let m₀ := leftReferenceLongScale M q
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * U⌋
  let Q : Finset ℤ := Finset.Icc 0 ⌊2 * V⌋
  ∑ m ∈ typeIIPhysicalLevelCofactors m₀,
    ∑ l ∈ typeIIPairedIntegerRoots (m * leftLevelScale q) q.first q.second P Q,
      if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / m₀) * w₂ ((l.2 : ℝ) / V)

private theorem typeii_physical_level_normalized_scale {M : ℝ} (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hd : 0 < q.auxiliary) :
    leftReferenceLongScale M q * (leftLevelScale q : ℝ) = M * ((q.t : ℝ) * q.common) := by
  rw [left_reference_long_scale_eq M q ht hd]
  unfold leftLevelScale
  push_cast
  have ht' : (q.t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd' : (q.auxiliary : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [ht',hd']
  <;> ring

set_option maxHeartbeats 2200000 in
private theorem typeii_physical_offdiagonal_level_reindex (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V) (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hn : 0 < q.common) (hd : 0 < q.auxiliary) (hbc : q.first.Coprime q.second)
    (r : ℤ) (hr : (q.second : ℤ) ∣ (q.first : ℤ) * r - 1) :
    typeIIPhysicalOffDiagonalLevel w₁ w₂ ψ M U V q =
      ∑ v ∈ typeIIPhysicalLevelShifts M V q,
        typeIIPhysicalLevelRow w₁ w₂ ψ (leftReferenceLongScale M q) U V q r v := by
  let m₀ := leftReferenceLongScale M q
  let s := leftLevelScale q
  let b := q.first
  let c := q.second
  let Y := typeIIPhysicalLevelCofactors m₀
  let T := typeIIPhysicalLevelShifts M V q
  let u v := leftReferenceShift q r v
  let Z v := typeIIPhysicalLevelRootBox m₀ U (u v)
  let f (v : ℤ) (m : ℕ) (z : ℤ) : ℂ :=
    let L := ((z + u v * (m : ℤ) : ℤ) : ℝ)
    w₁ (L / U) * ψ ((m : ℝ) / m₀) * w₂ ((L + (m : ℝ) * typeIIPhysicalLevelShiftSlope q v) / V)
  have hm₀ : 0 < m₀ := left_reference_long_scale_pos hM q
  have hs : 0 < s := by
    dsimp only [s,leftLevelScale]
    exact Nat.mul_pos (Nat.mul_pos hd hn) (pow_pos ht _)
  have hC (v z : ℤ) (m : ℕ) :
      z + (m : ℤ) * ((s : ℤ) * q.first * r * v) = z + u v * (m : ℤ) := by
    dsimp only [u,leftReferenceShift,s]
    ring
  have hSlope (v : ℤ) (m : ℕ) : (m : ℝ) * typeIIPhysicalLevelShiftSlope q v = -((m : ℝ) * s * (v : ℝ)) := by
    dsimp only [typeIIPhysicalLevelShiftSlope,s]
    ring
  have hRow (m : ℕ) (hm : m ∈ Y) :
      (∑ l ∈ typeIIPairedIntegerRoots (m * s) b c (Finset.Icc 0 ⌊2 * U⌋) (Finset.Icc 0 ⌊2 * V⌋),
        if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / m₀) * w₂ ((l.2 : ℝ) / V)) =
        ∑ v ∈ T, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1), f v m z := by
    have hm' : 0 < m := zero_lt_one.trans_le (Finset.mem_Icc.mp hm).1
    have hCut (v z : ℤ) (hz : z ∉ Z v) : ψ ((m : ℝ) / m₀) = 0 ∨
        w₁ (((z + (m : ℤ) * ((s : ℤ) * q.first * r * v) : ℤ) : ℝ) / U) = 0 := by
      rw [hC]
      exact (typeII_physical_first_window_box w₁ ψ h₁ hψ hm₀ hU (u v)).2 m hm' z (Or.inr hz)
    have h := typeii_physical_integer_pair_row w₁ w₂ ψ h₁ h₂ hψ hm₀ hU hUV hm' hs hbc r hr Z hCut
    dsimp only at h
    rw [typeii_physical_level_normalized_scale q ht hd] at h
    refine h.trans ?_
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [f,hC,hSlope,sub_eq_add_neg]
  unfold typeIIPhysicalOffDiagonalLevel
  change (∑ m ∈ Y, _) = _
  calc
    _ = ∑ m ∈ Y, ∑ v ∈ T, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
          f v m z := Finset.sum_congr rfl hRow
    _ = ∑ v ∈ T, ∑ m ∈ Y, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
          f v m z := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => ?_
      let H (p : ℕ × ℤ) :=
        if (p.1 : ℤ) * (leftReferenceLevel q : ℤ) ∣ p.2 ^ 2 + 1 then f v p.1 p.2 else 0
      change (∑ m ∈ Y, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1), f v m z) =
        ∑ p ∈ (Y ×ˢ Z v).filter (fun p : ℕ × ℤ =>
          (p.1 : ℤ) * (leftReferenceLevel q : ℤ) ∣ p.2 ^ 2 + 1), f v p.1 p.2
      simp only [Finset.sum_filter]
      change _ = ∑ p ∈ Y ×ˢ Z v, H p
      rw [Finset.sum_product Y (Z v) H]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => ?_
      have he : ((m * s * b * c : ℕ) : ℤ) = (m : ℤ) * (leftReferenceLevel q : ℤ) := by
        dsimp only [leftReferenceLevel,s,b,c]
        push_cast
        ring
      change _ = if (m : ℤ) * (leftReferenceLevel q : ℤ) ∣ z ^ 2 + 1 then f v m z else 0
      rw [he]

end

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Classical Topology

private def typeIIPhysicalHaarCorrelation (F G ψ : ℝ → ℂ) (M s : ℝ) : ℂ :=
  ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ,
    ∑' v : ℤ, if v = 0 then 0 else F z * ψ (a / M) * G (z - a * s * (v : ℝ))

private theorem typeii_haar_physical_row_integrability (F G ψ : ℝ → ℂ) {M C D : ℝ}
    (hM : 0 < M) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc C D) (hψs : Function.support ψ ⊆ Icc 1 2) (u : ℝ) :
    (∀ a : ℝ, Integrable (fun z : ℝ => F z * ψ (a / M) * G (z + a * u))) ∧
    IntegrableOn (fun a : ℝ => (a⁻¹ : ℝ) • ∫ z : ℝ, F z * ψ (a / M) * G (z + a * u)) (Icc M (2 * M)) := by
  have hLocal (a : ℝ) : Integrable (fun z : ℝ => F z * ψ (a / M) * G (z + a * u)) := by
    have hC : Continuous (fun z : ℝ => F z * ψ (a / M) * G (z + a * u)) :=
      (hF.mul_const _).mul (hG.comp (continuous_id.add_const _))
    apply hC.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro z hz
    apply hFs
    intro he
    exact hz (by simp only [he,zero_mul])
  refine ⟨hLocal,?_⟩
  let H (p : ℝ × ℝ) : ℂ := (max p.1 M)⁻¹ • (F p.2 * ψ (p.1 / M) * G (p.2 + p.1 * u))
  have hCont : Continuous H :=
    ((continuous_fst.max continuous_const).inv₀ (fun p => (hM.trans_le (le_max_right _ _)).ne')).smul
      (((hF.comp continuous_snd).mul (hψ.comp (continuous_fst.div_const M))).mul
        (hG.comp (continuous_snd.add (continuous_fst.mul_const u))))
  have hSupp : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (isCompact_Icc : IsCompact (Icc C D)))
    intro p hp
    have ha : p.1 / M ∈ Icc (1 : ℝ) 2 := hψs (fun hz => hp (by simp only [H,hz,mul_zero,zero_mul,smul_zero]))
    have hz : p.2 ∈ Icc C D := hFs (fun hz => hp (by simp only [H,hz,zero_mul,smul_zero]))
    exact ⟨⟨(one_le_div hM).mp ha.1,(div_le_iff₀ hM).mp ha.2⟩,hz⟩
  have hJ : Integrable H ((volume : Measure ℝ).prod volume) := hCont.integrable_of_hasCompactSupport hSupp
  refine hJ.integral_prod_left.integrableOn.congr_fun ?_ measurableSet_Icc
  intro a ha
  change (∫ z : ℝ, H (a,z)) = (a⁻¹ : ℝ) • ∫ z : ℝ, F z * ψ (a / M) * G (z + a * u)
  simp only [H,max_eq_left ha.1,integral_smul]

private theorem typeii_physical_haar_cross_tsum_eq_finite (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2)
    {M U V s : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V) (hs : 0 < s) (a z : ℝ) :
    (∑' v : ℤ, if v = 0 then 0 else w₁ (z / U) * ψ (a / M) * w₂ ((z - a * s * (v : ℝ)) / V)) =
      ∑ v ∈ nonzeroSignedEntries ⌊4 * V / (M * s)⌋₊,
        w₁ (z / U) * ψ (a / M) * w₂ ((z - a * s * (v : ℝ)) / V) := by
  let T := nonzeroSignedEntries ⌊4 * V / (M * s)⌋₊
  have hZero (v : ℤ) (hv : v ∉ T) :
      (if v = 0 then 0 else w₁ (z / U) * ψ (a / M) * w₂ ((z - a * s * (v : ℝ)) / V)) = 0 := by
    by_cases hv₀ : v = 0
    · simp only [if_pos hv₀]
    rw [if_neg hv₀]
    by_contra h
    have h' : w₁ (z / U) * ψ (a / M) * w₂ ((z + a * s * ((-v : ℤ) : ℝ)) / V) ≠ 0 := by
      simpa only [Int.cast_neg,mul_neg,← sub_eq_add_neg] using h
    have hBound := typeII_physical_difference_index_le w₁ w₂ ψ h₁ h₂ hψ hM hU hUV hs (-v) h'
    have hv' : ((v.natAbs : ℕ) : ℝ) ≤ 4 * V / (M * s) := by
      simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_neg,abs_neg] using hBound
    exact hv (Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (Nat.le_floor hv'),hv₀⟩)
  rw [tsum_eq_sum (s := T) hZero]
  exact Finset.sum_congr rfl (fun v hv => if_neg (Finset.mem_filter.mp hv).2)

set_option maxHeartbeats 1700000 in
private theorem typeii_physical_haar_rows_identification (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2) (h₁C : Continuous w₁) (h₂C : Continuous w₂) (hψC : Continuous ψ)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V) (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hn : 0 < q.common) (hd : 0 < q.auxiliary) :
    (∑ v ∈ typeIIPhysicalLevelShifts M V q,
      typeIIPhysicalLevelHaarRow w₁ w₂ ψ (leftReferenceLongScale M q) U V q v) =
      typeIIPhysicalHaarCorrelation (fun z => w₁ (z / U)) (fun z => w₂ (z / V)) ψ
        (leftReferenceLongScale M q) (leftLevelScale q : ℝ) := by
  let m := leftReferenceLongScale M q
  let s := (leftLevelScale q : ℝ)
  let T := typeIIPhysicalLevelShifts M V q
  let F (z : ℝ) := w₁ (z / U)
  let G (z : ℝ) := w₂ (z / V)
  let f (v : ℤ) (a z : ℝ) := F z * ψ (a / m) * G (z - a * s * (v : ℝ))
  have hm : 0 < m := left_reference_long_scale_pos hM q
  have hsN : 0 < leftLevelScale q := Nat.mul_pos (Nat.mul_pos hd hn) (pow_pos ht _)
  have hs : 0 < s := by change (0 : ℝ) < (leftLevelScale q : ℝ); exact_mod_cast hsN
  have hF : Function.support F ⊆ Icc U (2 * U) := by
    intro z hz
    have h := h₁ hz
    exact ⟨(one_le_div hU).mp h.1,(div_le_iff₀ hU).mp h.2⟩
  have hInt (v : ℤ) := typeii_haar_physical_row_integrability F G ψ hm
    (h₁C.comp (continuous_id.div_const U)) (h₂C.comp (continuous_id.div_const V)) hψC hF hψ (-s * (v : ℝ))
  have hEq (v : ℤ) : (fun a z : ℝ => F z * ψ (a / m) * G (z + a * (-s * (v : ℝ)))) = f v := by
    funext a z
    unfold f
    rw [show z + a * (-s * (v : ℝ)) = z - a * s * (v : ℝ) by ring]
  have hInt' (v : ℤ) :
      (∀ a : ℝ, Integrable (f v a)) ∧
      IntegrableOn (fun a : ℝ => (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z) (Icc m (2 * m)) := by
    refine ⟨fun a => ?_, ?_⟩
    · exact (congrFun (hEq v) a) ▸ (hInt v).1 a
    · have hFun := congrArg (fun K : ℝ → ℝ → ℂ => fun a => (a⁻¹ : ℝ) • ∫ z : ℝ, K a z) (hEq v)
      rw [← hFun]
      exact (hInt v).2
  have hWindow : T = nonzeroSignedEntries ⌊4 * V / (m * s)⌋₊ := by
    unfold T typeIIPhysicalLevelShifts m s
    rw [typeii_physical_level_normalized_scale q ht hd]
  have hRow (v : ℤ) : typeIIPhysicalLevelHaarRow w₁ w₂ ψ m U V q v =
      ∫ a : ℝ in Icc m (2 * m), (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z := by
    exact congrArg (fun K : ℝ → ℝ → ℂ => ∫ a : ℝ in Icc m (2 * m), (a⁻¹ : ℝ) • ∫ z : ℝ, K a z) (hEq v)
  change (∑ v ∈ T, typeIIPhysicalLevelHaarRow w₁ w₂ ψ m U V q v) = _
  simp_rw [hRow]
  rw [← integral_finsetSum T (fun v _ => (hInt' v).2)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change (∑ v ∈ T, (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z) =
    (a⁻¹ : ℝ) • ∫ z : ℝ, ∑' v : ℤ, if v = 0 then 0 else f v a z
  rw [← Finset.smul_sum, ← integral_finsetSum T (fun v _ => (hInt' v).1 a)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (∑ v ∈ T, f v a z) = ∑' v : ℤ, if v = 0 then 0 else f v a z
  rw [hWindow]
  exact (typeii_physical_haar_cross_tsum_eq_finite w₁ w₂ ψ h₁ h₂ hψ hm hU hUV hs a z).symm

end

noncomputable section
open scoped Classical

private theorem typeII_multiples_reindex (B d : ℕ) (hd : 0 < d) (F : ℕ → ℂ) :
    (∑ k ∈ (Finset.Ioc 0 B).filter (fun k => d ∣ k), F k) =
      ∑ m ∈ Finset.Ioc 0 (B / d), F (d * m) := by
  symm
  refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨Nat.mul_pos hd hm'.1, by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hm'.2⟩,
      dvd_mul_right _ _⟩
  · intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro k hk
    obtain ⟨hkI, hkD⟩ := Finset.mem_filter.mp hk
    obtain ⟨m, hm⟩ := hkD
    refine ⟨m, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hm.symm⟩
    · by_contra! h
      have hzero : m = 0 := Nat.eq_zero_of_le_zero h
      exact (Nat.ne_of_gt (Finset.mem_Ioc.mp hkI).1) (by simp only [hm, hzero, mul_zero])
    · apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm, ← hm]
      exact (Finset.mem_Ioc.mp hkI).2

theorem typeII_coprime_left_mobius_reindex {Q : ℕ} (hQ : 0 < Q) (B : ℕ) (F : ℕ → ℂ) :
    (∑ k ∈ (Finset.Ioc 0 B).filter (fun k => k.Coprime Q), F k) =
      ∑ d ∈ Q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ Finset.Ioc 0 (B / d), F (d * m) := by
  rw [Finset.sum_filter]
  let S := Finset.Ioc 0 B
  have hC (k : ℕ) (hk : k ∈ S) :
      (∑ d ∈ Q.divisors.filter (fun d => d ∣ k), (ArithmeticFunction.moebius d : ℂ)) =
        if k.Coprime Q then 1 else 0 := by
    have hk₀ := (Finset.mem_Ioc.mp hk).1
    have hEq : Q.divisors.filter (fun d => d ∣ k) = k.divisors.filter (fun d => d ∣ Q) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun hd => ⟨⟨hd.2,hk₀.ne'⟩,hd.1.1⟩,
        fun hd => ⟨⟨hd.2,hQ.ne'⟩,hd.1.1⟩⟩
    rw [hEq]
    have h := LpfBaselinePerron.mobius_sum_coprime_indicator hk₀ Q
    by_cases hc : k.Coprime Q
    · rw [if_pos hc, ← Int.cast_one]
      exact_mod_cast (show (∑ d ∈ k.divisors.filter (fun d => d ∣ Q), (ArithmeticFunction.moebius d : ℤ)) =
        1 from h.trans (if_pos hc))
    · rw [if_neg hc, ← Int.cast_zero]
      exact_mod_cast (show (∑ d ∈ k.divisors.filter (fun d => d ∣ Q), (ArithmeticFunction.moebius d : ℤ)) =
        0 from h.trans (if_neg hc))
  change (∑ k ∈ S, if k.Coprime Q then F k else 0) = _
  calc
    _ = ∑ k ∈ S, ∑ d ∈ Q.divisors, if d ∣ k then (ArithmeticFunction.moebius d : ℂ) * F k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.sum_filter, ← Finset.sum_mul, hC k hk]
      split_ifs <;> simp only [one_mul, zero_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, ← Finset.mul_sum, typeII_multiples_reindex B d (Nat.pos_of_mem_divisors hd)]

end

noncomputable section
open Finset
open scoped Classical

private def typeIIPhysicalOffDiagonalCofactor (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (t a b c m : ℕ) : ℂ :=
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * U⌋
  let Q : Finset ℤ := Finset.Icc 0 ⌊2 * V⌋
  ∑ l ∈ typeIIPairedIntegerRoots (m * a * t ^ 2) b c P Q,
    if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) * t / M) * w₂ ((l.2 : ℝ) / V)

set_option maxHeartbeats 1300000 in
private theorem typeii_mobius_physical_offdiagonal_levels (w₁ w₂ ψ : ℝ → ℂ) {M U V : ℝ} (hM : 0 < M)
    {t a b c : ℕ} (ht : 0 < t) (h₀ : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑ m ∈ (Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊).filter (fun m => m.Coprime (a * b * c)),
      typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t a b c m) =
    ∑ d ∈ (a * b * c).divisors, (ArithmeticFunction.moebius d : ℂ) *
      typeIIPhysicalOffDiagonalLevel w₁ w₂ ψ M U V ⟨t,a,b,c,d⟩ := by
  let D := a * b * c
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos h₀ hb) hc
  rw [typeII_coprime_left_mobius_reindex hD]
  refine Finset.sum_congr rfl fun d hd => congrArg (fun z : ℂ => (ArithmeticFunction.moebius d : ℂ) * z) ?_
  let q : TypeIILeftLevel := ⟨t,a,b,c,d⟩
  let m₀ := leftReferenceLongScale M q
  have hd₀ := Nat.pos_of_mem_divisors hd
  have hRe : m₀ = M / ((d : ℝ) * t) := left_reference_long_scale_eq M q ht hd₀
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hBound : ⌊2 * M / (t : ℝ)⌋₊ / d = ⌊2 * m₀⌋₊ := by
    rw [← Nat.floor_div_natCast,div_div,hRe]
    congr 1
    field_simp [ht₀.ne',hd'.ne'] <;> ring
  have hBox : Finset.Ioc 0 (⌊2 * M / (t : ℝ)⌋₊ / d) = typeIIPhysicalLevelCofactors m₀ := by
    rw [hBound]
    ext m
    exact ⟨fun hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2⟩,
      fun hm => Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2⟩⟩
  rw [hBox]
  unfold typeIIPhysicalOffDiagonalLevel
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold typeIIPhysicalOffDiagonalCofactor
  have hLevel : d * m * a * t ^ 2 = m * leftLevelScale q := by
    dsimp only [q,leftLevelScale]
    ring
  have hψ : ((d * m : ℕ) : ℝ) * (t : ℝ) / M = (m : ℝ) / m₀ := by
    rw [hRe]
    push_cast
    field_simp [hM.ne',ht₀.ne',hd'.ne'] <;> ring
  rw [hLevel,hψ]

end

open Matrix

open MeasureTheory
open scoped ENNReal NNReal

open scoped Pointwise

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped SchwartzMap

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

noncomputable section
open Filter
open scoped Topology Classical

private abbrev TypeIIReferenceIndex := ℕ × ℕ × ℕ × ℕ × ℕ

private def typeIIReferenceBaseLevel (i : TypeIIReferenceIndex) : ℕ :=
  i.1 ^ 2 * i.2.1 * i.2.2.1 * i.2.2.2.1

private def typeIIReferenceLevel (i : TypeIIReferenceIndex) : ℕ :=
  typeIIReferenceBaseLevel i * i.2.2.2.2

private def typeIIReferenceIndexBound (N : ℕ) (i : TypeIIReferenceIndex) : Prop :=
  0 < i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2.1 ∧ 0 < i.2.2.2.2 ∧
    i.1 * i.2.1 * i.2.2.1 ≤ 2 * N ∧ i.1 * i.2.1 * i.2.2.2.1 ≤ 2 * N ∧
    i.2.2.2.2 ∣ i.2.1 * i.2.2.1 * i.2.2.2.1

private def typeIIReferenceDivisorBox (q : ℕ) : Finset TypeIIReferenceIndex :=
  q.divisors ×ˢ (q.divisors ×ˢ (q.divisors ×ˢ (q.divisors ×ˢ q.divisors)))

private theorem typeII_reference_divisor_box_card (q : ℕ) :
    (typeIIReferenceDivisorBox q).card = q.divisors.card ^ 5 := by
  simp only [typeIIReferenceDivisorBox, Finset.card_product]
  ring

private theorem typeII_reference_base_level_bound {N : ℕ} {i : TypeIIReferenceIndex}
    (hi : typeIIReferenceIndexBound N i) :
    0 < typeIIReferenceBaseLevel i ∧ typeIIReferenceBaseLevel i ≤ (2 * N) ^ 2 ∧
      0 < typeIIReferenceLevel i ∧ typeIIReferenceLevel i ≤ (2 * N) ^ 4 := by
  obtain ⟨ht, hn₀, hn₁, hn₂, hd, h₁, h₂, hDiv⟩ := hi
  have hQ : 0 < typeIIReferenceBaseLevel i := by unfold typeIIReferenceBaseLevel; positivity
  have hQl : typeIIReferenceBaseLevel i ≤ (2 * N) ^ 2 := by
    have h₀ : 1 ≤ i.2.1 := Nat.one_le_of_lt hn₀
    calc
      _ ≤ i.2.1 * typeIIReferenceBaseLevel i := by
        simpa only [one_mul] using Nat.mul_le_mul_right (typeIIReferenceBaseLevel i) h₀
      _ = (i.1 * i.2.1 * i.2.2.1) * (i.1 * i.2.1 * i.2.2.2.1) := by
        unfold typeIIReferenceBaseLevel
        ring
      _ ≤ (2 * N) * (2 * N) := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring
  have hD : i.2.2.2.2 ∣ typeIIReferenceBaseLevel i := by
    have he : typeIIReferenceBaseLevel i = i.1 ^ 2 * (i.2.1 * i.2.2.1 * i.2.2.2.1) := by
      unfold typeIIReferenceBaseLevel
      ring
    rw [he]
    exact hDiv.trans (dvd_mul_left _ _)
  refine ⟨hQ, hQl, mul_pos hQ hd, ?_⟩
  calc
    _ ≤ typeIIReferenceBaseLevel i * typeIIReferenceBaseLevel i :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hQ hD)
    _ ≤ (2 * N) ^ 2 * (2 * N) ^ 2 := Nat.mul_le_mul hQl hQl
    _ = _ := by ring

private theorem typeII_reference_base_level_divisor_box {N : ℕ} {i : TypeIIReferenceIndex}
    (hi : typeIIReferenceIndexBound N i) :
    i ∈ typeIIReferenceDivisorBox (typeIIReferenceBaseLevel i) := by
  have hQ : 0 < typeIIReferenceBaseLevel i := (typeII_reference_base_level_bound hi).1
  obtain ⟨ht, hn₀, hn₁, hn₂, hd, _, _, hDiv⟩ := hi
  have hDiv₁ : i.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    use i.1 * i.2.1 * i.2.2.1 * i.2.2.2.1
    ring
  have hDiv₂ : i.2.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    use i.1 ^ 2 * i.2.2.1 * i.2.2.2.1
    ring
  have hDiv₃ : i.2.2.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    use i.1 ^ 2 * i.2.1 * i.2.2.2.1
    ring
  have hDiv₄ : i.2.2.2.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    exact dvd_mul_left _ _
  have hDiv₅ : i.2.2.2.2 ∣ typeIIReferenceBaseLevel i := by
    have he : typeIIReferenceBaseLevel i = i.1 ^ 2 * (i.2.1 * i.2.2.1 * i.2.2.2.1) := by
      unfold typeIIReferenceBaseLevel
      ring
    rw [he]
    exact hDiv.trans (dvd_mul_left _ _)
  simp only [typeIIReferenceDivisorBox, Finset.mem_product, Nat.mem_divisors]
  exact ⟨⟨hDiv₁, hQ.ne'⟩, ⟨hDiv₂, hQ.ne'⟩, ⟨hDiv₃, hQ.ne'⟩, ⟨hDiv₄, hQ.ne'⟩, ⟨hDiv₅, hQ.ne'⟩⟩

theorem typeII_reference_level_support {N : ℕ} (T : Finset TypeIIReferenceIndex)
    (hT : ∀ i ∈ T, typeIIReferenceIndexBound N i) :
    (∀ q ∈ T.image typeIIReferenceBaseLevel, q ∈ Finset.Icc 1 ((2 * N) ^ 2)) ∧
    (∀ q ∈ T.image typeIIReferenceLevel, q ∈ Finset.Icc 1 ((2 * N) ^ 4)) ∧
    (∀ q : ℕ, (T.filter (fun i => typeIIReferenceBaseLevel i = q)).card ≤ q.divisors.card ^ 5) ∧
    (∀ q : ℕ, (T.filter (fun i => typeIIReferenceLevel i = q)).card ≤ q.divisors.card ^ 5) := by
  constructor
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt (typeII_reference_base_level_bound (hT i hi)).1,
      (typeII_reference_base_level_bound (hT i hi)).2.1⟩
  constructor
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt (typeII_reference_base_level_bound (hT i hi)).2.2.1,
      (typeII_reference_base_level_bound (hT i hi)).2.2.2⟩
  constructor
  · intro q
    rw [← typeII_reference_divisor_box_card]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hQ⟩ := Finset.mem_filter.mp hi
    rw [← hQ]
    exact typeII_reference_base_level_divisor_box (hT i hi)
  · intro q
    rw [← typeII_reference_divisor_box_card]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hQ⟩ := Finset.mem_filter.mp hi
    rw [← hQ]
    have hD : typeIIReferenceBaseLevel i ∣ typeIIReferenceLevel i := dvd_mul_right _ _
    have hN := (typeII_reference_base_level_bound (hT i hi)).2.2.1
    have hMono : (typeIIReferenceBaseLevel i).divisors ⊆ (typeIIReferenceLevel i).divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hD, hN.ne'⟩
    dsimp only [typeIIReferenceDivisorBox]
    exact (Finset.product_subset_product hMono (Finset.product_subset_product hMono
      (Finset.product_subset_product hMono (Finset.product_subset_product hMono hMono))))
        (typeII_reference_base_level_divisor_box (hT i hi))

end

noncomputable section
open Filter
open scoped Classical MatrixGroups Topology

set_option maxHeartbeats 1300000 in

theorem typeII_right_heegner_reference_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Z : ℕ) (hZ : 0 < Z) (D : ℝ) (hD : 0 ≤ D)
      (hDiv : ∀ q : ℕ, 0 < q → q ≤ (2 * N) ^ 4 → (q.divisors.card : ℝ) ≤ D)
      (I : Finset TypeIIReferenceIndex) (hI : ∀ i ∈ I, typeIIReferenceIndexBound N i)
      (F : SL2Z → ℝ) (A : Finset SL2Z) (hA : ∀ g ∉ A, F g = 0)
      (hF : ∀ g ∈ A, 0 ≤ F g ∧
        F g ≤ heegnerDetOneKernel (heegnerGramParameters g).1 (heegnerGramParameters g).2 ∧
        detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 ≤ (Z : ℝ)),
      (∑ i ∈ I, rootLevelKernelEnergy (typeIIReferenceLevel i) F) ≤
        D ^ 5 * (8 * ((2 * (N : ℝ)) ^ 2 * D ^ 6) +
          C * (Z : ℝ) ^ (1 / 2 + ε) * (1 + Real.log ((5 * Z + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hHeegner⟩ := heegner_root_kernel_level_average hε
  refine ⟨C, hC, fun N Z hZ D hD hDiv I hI F A hA hF => ?_⟩
  obtain ⟨hBase, hLevel, hBaseFib, hLevelFib⟩ := typeII_reference_level_support I hI
  let J := Finset.Icc 1 ((2 * N) ^ 2)
  let Q := I.image typeIIReferenceLevel
  have hBndBase (q : ℕ) (hq : q ∈ J) : (q.divisors.card : ℝ) ≤ D := by
    have hq' := Finset.mem_Icc.mp hq
    have hGrow : (2 * N) ^ 2 ≤ (2 * N) ^ 4 := by
      cases N with
      | zero => norm_num
      | succ N => exact pow_le_pow_right₀ (by omega : 1 ≤ 2 * (N + 1)) (by decide)
    exact hDiv q (Nat.zero_lt_one.trans_le hq'.1) (hq'.2.trans hGrow)
  have hFibBase (q : ℕ) (hq : q ∈ J) :
      ((I.filter (fun i => typeIIReferenceBaseLevel i = q)).card : ℝ) ≤ D ^ 5 :=
    ((by exact_mod_cast hBaseFib q) :
      ((I.filter (fun i => typeIIReferenceBaseLevel i = q)).card : ℝ) ≤ (q.divisors.card : ℝ) ^ 5).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hBndBase q hq) _)
  have hCardI : (I.card : ℝ) ≤ (2 * (N : ℝ)) ^ 2 * D ^ 5 := by
    have hEq := Finset.card_eq_sum_card_fiberwise (f := typeIIReferenceBaseLevel) (s := I) (t := J)
      (fun i hi => hBase _ (Finset.mem_image_of_mem _ hi))
    rw [hEq, Nat.cast_sum]
    calc
      _ ≤ ∑ q ∈ J, D ^ 5 := Finset.sum_le_sum hFibBase
      _ = _ := by simp [J, Nat.card_Icc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul]
  have hQPos (q : ℕ) (hq : q ∈ Q) : 0 < q :=
    Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp (hLevel q hq)).1
  have hQDiv (q : ℕ) (hq : q ∈ Q) : (q.divisors.card : ℝ) ≤ D :=
    hDiv q (hQPos q hq) (Finset.mem_Icc.mp (hLevel q hq)).2
  have hQRho : (∑ q ∈ Q, (LpfBaselineDensity.rho q : ℝ)) ≤ (2 * (N : ℝ)) ^ 2 * D ^ 6 := by
    have hρ (q : ℕ) (hq : q ∈ Q) : (LpfBaselineDensity.rho q : ℝ) ≤ D :=
      ((by exact_mod_cast LpfBaselineDensity.rho_le_divisor_count q) :
        (LpfBaselineDensity.rho q : ℝ) ≤ (q.divisors.card : ℝ)).trans (hQDiv q hq)
    have hCardQ : (Q.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_image_le
    calc
      _ ≤ ∑ q ∈ Q, D := Finset.sum_le_sum hρ
      _ = (Q.card : ℝ) * D := by simp [nsmul_eq_mul]
      _ ≤ ((2 * (N : ℝ)) ^ 2 * D ^ 5) * D :=
        mul_le_mul_of_nonneg_right (hCardQ.trans hCardI) hD
      _ = _ := by ring
  have hFib (q : ℕ) (hq : q ∈ Q) :
      ((I.filter (fun i => typeIIReferenceLevel i = q)).card : ℝ) ≤ D ^ 5 :=
    ((by exact_mod_cast hLevelFib q) :
      ((I.filter (fun i => typeIIReferenceLevel i = q)).card : ℝ) ≤ (q.divisors.card : ℝ) ^ 5).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hQDiv q hq) _)
  have hF₀ (g : SL2Z) : 0 ≤ F g := by
    by_cases hg : g ∈ A
    · exact (hF g hg).1
    · simp only [hA g hg, le_rfl]
  have hEnergy (q : ℕ) : 0 ≤ rootLevelKernelEnergy q F := by
    unfold rootLevelKernelEnergy
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => tsum_nonneg (fun _ => hF₀ _)))
  have hMain := hHeegner Z hZ Q hQPos F A hA hF
  calc
    _ = ∑ q ∈ Q, ∑ i ∈ I.filter (fun i => typeIIReferenceLevel i = q), rootLevelKernelEnergy q F :=
      (Finset.sum_fiberwise_of_maps_to' (fun _ hi => Finset.mem_image_of_mem _ hi)
        (fun q => rootLevelKernelEnergy q F)).symm
    _ ≤ ∑ q ∈ Q, D ^ 5 * rootLevelKernelEnergy q F := by
      apply Finset.sum_le_sum
      intro q hq
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hFib q hq) (hEnergy q)
    _ = D ^ 5 * (∑ q ∈ Q, rootLevelKernelEnergy q F) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD _)
      exact hMain.trans (add_le_add (mul_le_mul_of_nonneg_left hQRho (show (0 : ℝ) ≤ 8 by norm_num)) le_rfl)

end

noncomputable section
open scoped Classical MatrixGroups

private theorem reference_scaled_nat_pow_rpow {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n)
    (m : ℕ) (s : ℝ) : (A * n ^ m) ^ s = A ^ s * n ^ ((m : ℝ) * s) := by
  rw [Real.mul_rpow hA (pow_nonneg hn _), Real.rpow_mul hn, Real.rpow_natCast]

private theorem reference_scaled_rpow_nat_pow {n : ℝ} (hn : 0 ≤ n)
    (A s : ℝ) (m : ℕ) : (A * n ^ s) ^ m = A ^ m * n ^ (s * (m : ℝ)) := by
  rw [mul_pow, Real.rpow_mul hn, Real.rpow_natCast]

set_option maxHeartbeats 1300000 in

theorem typeII_right_heegner_reference_uniform_power {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Z : ℕ), 0 < N → 0 < Z → (Z : ℝ) ≤ A₀ * (N : ℝ) ^ 4 →
      ∀ (I : Finset TypeIIReferenceIndex), (∀ i ∈ I, typeIIReferenceIndexBound N i) →
      ∀ (F : SL2Z → ℝ) (D : Finset SL2Z), (∀ g ∉ D, F g = 0) →
      (∀ g ∈ D, 0 ≤ F g ∧
        F g ≤ heegnerDetOneKernel (heegnerGramParameters g).1 (heegnerGramParameters g).2 ∧
        detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 ≤ (Z : ℝ)) →
      (∑ i ∈ I, rootLevelKernelEnergy (typeIIReferenceLevel i) F) ≤ C * (N : ℝ) ^ (2 + η) := by
  let δ := η / (100 : ℝ)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨C₁, hC₁, hDivisor⟩ := LpfBaselineDensity.divisor_count_le_rpow hδ
  obtain ⟨C₂, hC₂, hHeegner⟩ := typeII_right_heegner_reference_energy hδ
  let C₃ := C₁ * (16 : ℝ) ^ δ
  let C₄ := 1 + (5 * A₀ + 1) ^ δ / δ
  let C₅ := A₀ ^ (1 / 2 + δ)
  have hC₃ : 0 < C₃ := mul_pos hC₁ (Real.rpow_pos_of_pos (by norm_num) _)
  have hC₄ : 0 < C₄ := by dsimp only [C₄]; positivity
  have hC₅ : 0 < C₅ := Real.rpow_pos_of_pos hA₀ _
  refine ⟨32 * C₃ ^ 11 + C₂ * C₃ ^ 5 * C₅ * C₄, by positivity, ?_⟩
  intro N Z hN hZ hZA I hI F S hS hF
  let n : ℝ := N
  let z : ℝ := Z
  let D := C₃ * n ^ (4 * δ)
  change z ≤ A₀ * n ^ 4 at hZA
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (N : ℝ)
    exact_mod_cast Nat.one_le_of_lt hN
  have hn₀ := zero_lt_one.trans_le hn
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hD : 0 ≤ D := mul_nonneg hC₃.le (Real.rpow_nonneg hn₀.le _)
  have hDiv (q : ℕ) (hq : 0 < q) (hQ : q ≤ (2 * N) ^ 4) :
      (q.divisors.card : ℝ) ≤ D := by
    have hQ' : (q : ℝ) ≤ 16 * n ^ 4 := by
      calc
        _ ≤ ((2 : ℝ) * n) ^ 4 := by
          dsimp only [n]
          exact_mod_cast hQ
        _ = _ := by ring
    calc
      _ ≤ C₁ * (q : ℝ) ^ δ := hDivisor q hq
      _ ≤ C₁ * (16 * n ^ 4) ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ' hδ.le) hC₁.le
      _ = D := by
        rw [reference_scaled_nat_pow_rpow (by norm_num) hn₀.le]
        norm_num only [Nat.cast_ofNat]
        unfold D C₃
        ring
  have hZPower : z ^ (1 / 2 + δ) ≤ C₅ * n ^ (2 + 4 * δ) := by
    refine (Real.rpow_le_rpow hz hZA (by positivity)).trans_eq ?_
    rw [reference_scaled_nat_pow_rpow hA₀.le hn₀.le]
    norm_num only [Nat.cast_ofNat]
    unfold C₅
    congr 1
    ring
  have hEq : ((5 * Z + 1 : ℕ) : ℝ) = 5 * z + 1 := by simp [z]
  have hLog : 1 + Real.log ((5 * Z + 1 : ℕ) : ℝ) ≤ C₄ * n ^ (4 * δ) := by
    have hN₄ : (1 : ℝ) ≤ n ^ 4 := one_le_pow₀ hn
    have hArg : 5 * z + 1 ≤ (5 * A₀ + 1) * n ^ 4 := by
      calc
        _ ≤ 5 * (A₀ * n ^ 4) + n ^ 4 := add_le_add (mul_le_mul_of_nonneg_left hZA (by norm_num)) hN₄
        _ = _ := by ring
    have h₁ : 1 ≤ n ^ (4 * δ) := Real.one_le_rpow hn (by positivity)
    rw [hEq]
    calc
      _ ≤ 1 + (5 * z + 1) ^ δ / δ := by
        gcongr
        exact Real.log_le_rpow_div (by positivity) hδ
      _ ≤ 1 + ((5 * A₀ + 1) * n ^ 4) ^ δ / δ := by
        gcongr
      _ = 1 + ((5 * A₀ + 1) ^ δ / δ) * n ^ (4 * δ) := by
        rw [reference_scaled_nat_pow_rpow (by positivity) hn₀.le]
        norm_num only [Nat.cast_ofNat]
        ring
      _ ≤ C₄ * n ^ (4 * δ) := by dsimp only [C₄]; rw [add_mul, one_mul]; gcongr
  have hMain := hHeegner N Z hZ D hD hDiv I hI F S hS hF
  change (∑ i ∈ I, rootLevelKernelEnergy (typeIIReferenceLevel i) F) ≤
        D ^ 5 * (8 * ((2 * n) ^ 2 * D ^ 6) + C₂ * z ^ (1 / 2 + δ) *
          (1 + Real.log ((5 * Z + 1 : ℕ) : ℝ))) at hMain
  have hZ₀ : 0 ≤ z ^ (1 / 2 + δ) := Real.rpow_nonneg hz _
  have hLog₀ : 0 ≤ 1 + Real.log ((5 * Z + 1 : ℕ) : ℝ) := by
    rw [hEq]
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hz]))
  have hD₅ : D ^ 5 = C₃ ^ 5 * n ^ (20 * δ) := by
    dsimp only [D]
    rw [reference_scaled_rpow_nat_pow hn₀.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hD₁₁ : D ^ 11 = C₃ ^ 11 * n ^ (44 * δ) := by
    dsimp only [D]
    rw [reference_scaled_rpow_nat_pow hn₀.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hDiag : D ^ 5 * (8 * ((2 * n) ^ 2 * D ^ 6)) ≤ 32 * C₃ ^ 11 * n ^ (2 + η) := by
    calc
      _ = (32 * D ^ 11) * n ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      _ = (32 * C₃ ^ 11) * n ^ (44 * δ + 2) := by
        rw [hD₁₁, Real.rpow_add hn₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
        (by dsimp only [δ]; linarith only [hη])) (by positivity)
  have hOff : D ^ 5 * (C₂ * z ^ (1 / 2 + δ) *
        (1 + Real.log ((5 * Z + 1 : ℕ) : ℝ))) ≤
      C₂ * C₃ ^ 5 * C₅ * C₄ * n ^ (2 + η) := by
    calc
      _ ≤ D ^ 5 * (C₂ * (C₅ * n ^ (2 + 4 * δ)) * (C₄ * n ^ (4 * δ))) := by gcongr
      _ = C₂ * C₃ ^ 5 * C₅ * C₄ * n ^ (20 * δ + ((2 + 4 * δ) + 4 * δ)) := by
        rw [hD₅, Real.rpow_add hn₀ (20 * δ) ((2 + 4 * δ) + 4 * δ),
          Real.rpow_add hn₀ (2 + 4 * δ) (4 * δ)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
        (by dsimp only [δ]; linarith only [hη])) (by positivity)
  rw [mul_add] at hMain
  exact hMain.trans ((add_le_add hDiag hOff).trans_eq (by ring))

end

noncomputable section
open Set
open scoped ContDiff

private def typeIICofactorBump (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1) * Real.smoothTransition (2 - t)

private theorem typeii_cofactor_bump_properties :
    ContDiff ℝ ∞ typeIICofactorBump ∧
      Function.support typeIICofactorBump ⊆ Ioo (1 : ℝ) 2 ∧
      (∀ t, 0 ≤ typeIICofactorBump t) ∧
      (∀ t ∈ Ioo (1 : ℝ) 2, 0 < typeIICofactorBump t) := by
  have h₁ : ContDiff ℝ ∞ (fun t : ℝ => t - 1) := contDiff_id.sub contDiff_const
  have h₂ : ContDiff ℝ ∞ (fun t : ℝ => 2 - t) := contDiff_const.sub contDiff_id
  refine ⟨(Real.smoothTransition.contDiff.comp h₁).mul (Real.smoothTransition.contDiff.comp h₂),?_,?_,?_⟩
  · intro t ht
    by_contra h
    apply ht
    change Real.smoothTransition (t - 1) * Real.smoothTransition (2 - t) = 0
    rcases not_and_or.mp (show ¬ (1 < t ∧ t < 2) from h) with h₁ | h₂
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h₁)),zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h₂)),mul_zero]
  · intro t
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · intro t ht
    exact mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr ht.1))
      (Real.smoothTransition.pos_of_pos (sub_pos.mpr ht.2))

private theorem typeii_cofactor_bump_cover :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      1 ≤ A * (typeIICofactorBump (t / (3 / 4)) + typeIICofactorBump (t / (5 / 4))) := by
  let f (t : ℝ) := typeIICofactorBump (t / (3 / 4)) + typeIICofactorBump (t / (5 / 4))
  obtain ⟨hC,_,hN,hP⟩ := typeii_cofactor_bump_properties
  have hf : Continuous f :=
    (hC.continuous.comp (continuous_id.div_const _)).add (hC.continuous.comp (continuous_id.div_const _))
  have hPos (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : 0 < f t := by
    unfold f
    by_cases h : t ≤ 11 / 8
    · exact add_pos_of_pos_of_nonneg (hP _ ⟨by linarith only [ht.1],by linarith only [h]⟩) (hN _)
    · exact add_pos_of_nonneg_of_pos (hN _) (hP _ ⟨by linarith only [lt_of_not_ge h],by linarith only [ht.2]⟩)
  obtain ⟨t,ht,hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hf.continuousOn
  refine ⟨(f t)⁻¹,inv_pos.mpr (hPos t ht),fun s hs => ?_⟩
  have h := hMin hs
  change 1 ≤ (f t)⁻¹ * f s
  rw [inv_mul_eq_div]
  exact (one_le_div (hPos t ht)).mpr h

end

noncomputable section

private theorem typeii_cofactor_smooth_majorizes_moment :
    ∃ A : ℝ, 0 < A ∧ ∀ {M : ℝ}, 0 < M → ∀ (S T : Finset ℕ), S ⊆ T →
      (∀ m ∈ S, (m : ℝ) ∈ Set.Icc M (2 * M)) →
      ∀ F : ℕ → ℝ, (∀ m ∈ T, 0 ≤ F m) →
      (∑ m ∈ S, F m) ≤
        A * ((∑ m ∈ T, typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) * F m) +
          ∑ m ∈ T, typeIICofactorBump ((m : ℝ) / ((5 / 4) * M)) * F m) := by
  obtain ⟨A,hA,hCover⟩ := typeii_cofactor_bump_cover
  have hB := typeii_cofactor_bump_properties.2.2.1
  refine ⟨A,hA,?_⟩
  intro M hM S T hST hS F hF
  have hPoint (m : ℕ) (hm : m ∈ S) :
      1 ≤ A * (typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) +
        typeIICofactorBump ((m : ℝ) / ((5 / 4) * M))) := by
    obtain ⟨h₀,h₁⟩ := hS m hm
    have ht : (m : ℝ) / M ∈ Set.Icc 1 2 := ⟨(le_div_iff₀ hM).mpr (by simpa using h₀),(div_le_iff₀ hM).mpr h₁⟩
    simpa only [div_div,mul_comm M] using hCover _ ht
  calc
    _ ≤ ∑ m ∈ S, (A * (typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) +
        typeIICofactorBump ((m : ℝ) / ((5 / 4) * M)))) * F m := by
      refine Finset.sum_le_sum fun m hm => ?_
      exact le_mul_of_one_le_left (hF m (hST hm)) (hPoint m hm)
    _ ≤ ∑ m ∈ T, (A * (typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) +
        typeIICofactorBump ((m : ℝ) / ((5 / 4) * M)))) * F m :=
      Finset.sum_le_sum_of_subset_of_nonneg hST (fun m hm _ =>
        mul_nonneg (mul_nonneg hA.le (add_nonneg (hB _) (hB _))) (hF m hm))
    _ = _ := by simp only [mul_assoc,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]

end

noncomputable section
open Finset Set LpfBaselineDensity
open scoped Classical

private def typeIISmoothPhysicalMoment (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    (ψ ((m : ℝ) * t / M) : ℂ) * typeIIPhysicalMomentAt T B t m b P F

private theorem typeii_cofactor_padding {M M' : ℝ} (hM' : 0 < M') (hM : M' ≤ M)
    {t : ℕ} (ht : 0 < t) (ψ : ℝ → ℝ) (hψ : Function.support ψ ⊆ Icc 1 2) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊, ψ ((m : ℝ) * t / M') * f m) =
      ∑ m ∈ Finset.Ioc 0 ⌊2 * M' / (t : ℝ)⌋₊, ψ ((m : ℝ) * t / M') * f m := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hFloor : ⌊2 * M' / (t : ℝ)⌋₊ ≤ ⌊2 * M / (t : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) ht'.le)
  refine (Finset.sum_subset (Finset.Ioc_subset_Ioc_right hFloor) (fun m hm hNot => ?_)).symm
  suffices h : ψ ((m : ℝ) * t / M') = 0 by rw [h,zero_mul]
  by_contra h
  have hm' : (m : ℝ) ≤ 2 * M' / (t : ℝ) :=
    (le_div_iff₀ ht').mpr ((div_le_iff₀ hM').mp (hψ h).2)
  exact hNot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,
    (Nat.le_floor_iff (by positivity)).mpr hm'⟩)

set_option maxHeartbeats 1300000 in
private theorem typeii_actual_second_moment_smoothed_cover :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ {S T : Finset ℕ} {B : ℕ},
      (∀ m ∈ S, (m : ℝ) ∈ Icc M (2 * M)) →
      (∀ n ∈ T, Squarefree n) → (∀ n ∈ T, n ≤ B) →
      ∀ (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ),
      (typeIIPhysicalSecondMoment S T b P F).re ≤ C *
        ((typeIISmoothPhysicalMoment T B typeIICofactorBump ((3 / 4) * M) b P F).re +
          (typeIISmoothPhysicalMoment T B typeIICofactorBump ((5 / 4) * M) b P F).re) := by
  obtain ⟨C,hC,hCover⟩ := typeii_cofactor_smooth_majorizes_moment
  refine ⟨C,hC,?_⟩
  intro M hM S T B hS hT hB b P F
  have hS' (m : ℕ) (hm : m ∈ S) : 0 < m := by
    exact_mod_cast hM.trans_le (hS m hm).1
  rw [typeii_physical_second_moment_by_left hS' hT hB]
  unfold typeIISmoothPhysicalMoment
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum (fun t ht => ?_)
  have ht₀ := (Finset.mem_Icc.mp ht).1
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht₀
  let L := typeIIGcdLeft (typeIIGcdSplit S T)
  let S' := typeIILeftCofactors L t
  let U := (5 / 4 : ℝ) * M
  let D := (3 / 4 : ℝ) * M
  let T' := Finset.Ioc 0 ⌊2 * U / (t : ℝ)⌋₊
  let f (m : ℕ) := (typeIIPhysicalMomentAt T B t m b P F).re
  have hL (m : ℕ) (hm : m ∈ S') : 0 < m ∧ (m : ℝ) ∈ Icc (M / t) (2 * (M / t)) := by
    have h := typeii_gcd_left_level hS' hT hB (typeii_mem_left_cofactors.mp hm)
    obtain ⟨hlo,hhi⟩ := hS (m * t) h.2.2.2
    push_cast at hlo hhi
    refine ⟨h.2.2.1,(div_le_iff₀ ht').2 hlo,?_⟩
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ht').2 hhi
  have hST : S' ⊆ T' := by
    intro m hm
    refine Finset.mem_Ioc.mpr ⟨(hL m hm).1, (Nat.le_floor_iff (by unfold U; positivity)).mpr ?_⟩
    refine (hL m hm).2.2.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold U; linarith only [hM]) ht'.le
  have hψ := typeii_cofactor_bump_properties.2.1.trans Ioo_subset_Icc_self
  have h := hCover (div_pos hM ht') S' T' hST (fun m hm => (hL m hm).2) f
    (fun m hm => typeii_physical_moment_at_nonneg hT ht₀ (Finset.mem_Ioc.mp hm).1 b P F)
  have hDiv (c : ℝ) (hc : c ≠ 0) (m : ℕ) :
      (m : ℝ) / (c * (M / t)) = (m : ℝ) * t / (c * M) := by field_simp [hc,hM.ne',ht'.ne']
  simp only [hDiv (3 / 4) (by norm_num),hDiv (5 / 4) (by norm_num)] at h
  change _ ≤ C * ((∑ m ∈ T', typeIICofactorBump ((m : ℝ) * t / D) * f m) +
    ∑ m ∈ T', typeIICofactorBump ((m : ℝ) * t / U) * f m) at h
  rw [typeii_cofactor_padding (M := U) (M' := D) (by unfold D; positivity)
    (by unfold U D; linarith only [hM]) ht₀ typeIICofactorBump hψ f] at h
  exact h

end

noncomputable section
open Finset Set LpfBaselineDensity
open scoped Classical ComplexConjugate

private def typeIIRightPairs (R : Finset ℕ) : Finset TypeIIGcdIndex :=
  typeIIGcdSplit R R

private theorem typeii_sum_right_factor_pairs (R : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ R, ∑ n' ∈ R, F n n') =
      ∑ u ∈ typeIIRightPairs R, F (u.2.1 * u.1) (u.2.2 * u.1) := by
  unfold typeIIRightPairs typeIIGcdSplit
  rw [← Finset.sum_product R R (fun p : ℕ × ℕ => F p.1 p.2),
    Finset.sum_image typeii_gcd_factor_injective.injOn]
  refine Finset.sum_congr rfl fun p _ => ?_
  let i := typeIIGcdFactor p
  have h : (i.2.1 * i.1,i.2.2 * i.1) = p := typeii_gcd_factor_inverse p
  have h₁ : i.2.1 * i.1 = p.1 := congrArg Prod.fst h
  have h₂ : i.2.2 * i.1 = p.2 := congrArg Prod.snd h
  change F p.1 p.2 = F (i.2.1 * i.1) (i.2.2 * i.1)
  rw [h₁,h₂]

private theorem typeii_right_pair_data {R : Finset ℕ} (hR : ∀ n ∈ R, 0 < n)
    {u : TypeIIGcdIndex} (hu : u ∈ typeIIRightPairs R) :
    0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 ∧ u.2.1 * u.1 ∈ R ∧ u.2.2 * u.1 ∈ R ∧
      u.2.1.Coprime u.2.2 ∧ (u.2.1 * u.1).gcd (u.2.2 * u.1) = u.1 := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hn,hn'⟩ := Finset.mem_product.mp hp
  let a := p.1.gcd p.2
  let b := p.1 / a
  let c := p.2 / a
  have hb : b * a = p.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hc : c * a = p.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ (hR _ hn)
  have hb₀ : 0 < b := Nat.pos_of_dvd_of_pos (hb ▸ dvd_mul_right b a) (hR _ hn)
  have hc₀ : 0 < c := Nat.pos_of_dvd_of_pos (hc ▸ dvd_mul_right c a) (hR _ hn')
  refine ⟨ha,hb₀,hc₀,hb.symm ▸ hn,hc.symm ▸ hn',Nat.coprime_div_gcd_div_gcd ha,?_⟩
  change (b * a).gcd (c * a) = a
  rw [hb,hc]

private theorem typeii_coprime_right_pair_iff (m a b c : ℕ) :
    (m.Coprime (b * a) ∧ m.Coprime (c * a)) ↔ m.Coprime (a * b * c) := by
  simp only [Nat.coprime_mul_iff_right]
  tauto

private theorem typeii_right_pairs_after_coprime (R : Finset ℕ) (m : ℕ) :
    typeIIRightPairs (R.filter fun n => m.Coprime n) =
      (typeIIRightPairs R).filter fun u => m.Coprime (u.1 * u.2.1 * u.2.2) := by
  ext u
  constructor
  · intro hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hp₁,hc₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hp₂,hc₂⟩ := Finset.mem_filter.mp h₂
    let i := typeIIGcdFactor p
    have h : (i.2.1 * i.1,i.2.2 * i.1) = p := typeii_gcd_factor_inverse p
    have h₁ : i.2.1 * i.1 = p.1 := congrArg Prod.fst h
    have h₂ : i.2.2 * i.1 = p.2 := congrArg Prod.snd h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_product.mpr ⟨hp₁,hp₂⟩,rfl⟩,?_⟩
    exact (typeii_coprime_right_pair_iff m i.1 i.2.1 i.2.2).mp ⟨h₁.symm ▸ hc₁,h₂.symm ▸ hc₂⟩
  · intro hu
    obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    let i := typeIIGcdFactor p
    have h := typeii_gcd_factor_inverse p
    obtain ⟨hc₁,hc₂⟩ := (typeii_coprime_right_pair_iff m i.1 i.2.1 i.2.2).mpr hc
    exact Finset.mem_image.mpr ⟨p,Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp₁,congrArg Prod.fst h ▸ hc₁⟩,
        Finset.mem_filter.mpr ⟨hp₂,congrArg Prod.snd h ▸ hc₂⟩⟩,rfl⟩

end

noncomputable section
open Finset Set LpfBaselineDensity
open scoped Classical ComplexConjugate

private def typeIIRawOffDiagonal (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
    (ψ w₁ w₂ : ℝ → ℂ) (M U V : ℝ) : ℂ :=
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * U⌋
  let Q : Finset ℤ := Finset.Icc 0 ⌊2 * V⌋
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    ∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ)) *
        (ψ ((m : ℝ) * t / M) * ∑ l ∈ typeIIPairedIntegerRoots (m * t ^ 2 * n.gcd n')
          (n / n.gcd n') (n' / n.gcd n') P Q,
            if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * w₂ ((l.2 : ℝ) / V))

private def typeIIActualLevelMap (p : Σ _ : ℕ, Σ _ : TypeIIGcdIndex, ℕ) : TypeIILeftLevel :=
  ⟨p.1,p.2.1.1,p.2.1.2.1,p.2.1.2.2,p.2.2⟩

private def typeIIActualLevels (T : Finset ℕ) (B : ℕ) : Finset TypeIILeftLevel :=
  ((Finset.Icc 1 B).sigma fun t => (typeIIRightPairs (typeIIAllRight T B t)).sigma
    fun u => (u.1 * u.2.1 * u.2.2).divisors).image typeIIActualLevelMap

private def typeIIActualLevelCoeff (b : ℕ → ℂ) (q : TypeIILeftLevel) : ℂ :=
  b (q.first * q.common * q.t) * conj (b (q.second * q.common * q.t)) *
    (rho q.common : ℂ) * (ArithmeticFunction.moebius q.auxiliary : ℂ)

private theorem typeii_actual_level_map_injective : Function.Injective typeIIActualLevelMap := by
  rintro ⟨t,⟨⟨a,b,c⟩,d⟩⟩ ⟨t',⟨⟨a',b',c'⟩,d'⟩⟩ h
  change TypeIILeftLevel.mk t a b c d = TypeIILeftLevel.mk t' a' b' c' d' at h
  cases h
  rfl

private theorem typeii_offdiag_cofactor_scaled (w₁ w₂ ψ : ℝ → ℂ) {M U V : ℝ}
    (t m : ℕ) (u : TypeIIGcdIndex) :
    (ψ ((m : ℝ) * t / M) * ∑ l ∈ typeIIPairedIntegerRoots (m * u.1 * t ^ 2) u.2.1 u.2.2
      (Finset.Icc 0 ⌊2 * U⌋) (Finset.Icc 0 ⌊2 * V⌋),
      if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * w₂ ((l.2 : ℝ) / V)) =
      typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t u.1 u.2.1 u.2.2 m := by
  rw [Finset.mul_sum]
  unfold typeIIPhysicalOffDiagonalCofactor
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

private theorem typeii_raw_offdiag_by_coprime (T : Finset ℕ) (B t m : ℕ)
    (hT : ∀ n ∈ T, Squarefree n) (b : ℕ → ℂ)
    (ψ w₁ w₂ : ℝ → ℂ) (M U V : ℝ) :
    (∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ)) *
        (ψ ((m : ℝ) * t / M) * ∑ l ∈ typeIIPairedIntegerRoots (m * t ^ 2 * n.gcd n')
          (n / n.gcd n') (n' / n.gcd n') (Finset.Icc 0 ⌊2 * U⌋) (Finset.Icc 0 ⌊2 * V⌋),
            if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * w₂ ((l.2 : ℝ) / V))) =
    ∑ u ∈ (typeIIRightPairs (typeIIAllRight T B t)).filter (fun u => m.Coprime (u.1 * u.2.1 * u.2.2)),
      (b (u.2.1 * u.1 * t) * conj (b (u.2.2 * u.1 * t)) * (rho u.1 : ℂ)) *
        typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t u.1 u.2.1 u.2.2 m := by
  rw [typeii_sum_right_factor_pairs]
  unfold typeIIAllRightCoprime
  rw [typeii_right_pairs_after_coprime]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := typeii_right_pair_data (fun n hn => (typeii_all_right_data hT hn).1) (Finset.mem_filter.mp hu).1
  have ha := h.1
  rw [h.2.2.2.2.2.2, mul_comm u.2.1 u.1, mul_comm u.2.2 u.1,
    Nat.mul_div_cancel_left _ ha,Nat.mul_div_cancel_left _ ha]
  rw [← mul_comm u.2.1 u.1, ← mul_comm u.2.2 u.1]
  rw [show m * t ^ 2 * u.1 = m * u.1 * t ^ 2 by ring]
  rw [typeii_offdiag_cofactor_scaled]

set_option maxHeartbeats 2200000 in
private theorem typeii_raw_offdiag_levels (T : Finset ℕ) (B : ℕ)
    (hT : ∀ n ∈ T, Squarefree n) (b : ℕ → ℂ) (ψ w₁ w₂ : ℝ → ℂ)
    {M U V : ℝ} (hM : 0 < M) :
    typeIIRawOffDiagonal T B b ψ w₁ w₂ M U V =
      ∑ q ∈ typeIIActualLevels T B, typeIIActualLevelCoeff b q * typeIIPhysicalOffDiagonalLevel w₁ w₂ ψ M U V q := by
  unfold typeIIRawOffDiagonal typeIIActualLevels
  dsimp only
  rw [Finset.sum_image typeii_actual_level_map_injective.injOn,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t ht => ?_
  let Y := Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊
  let R := typeIIAllRight T B t
  let I := typeIIRightPairs R
  let A (u : TypeIIGcdIndex) := b (u.2.1 * u.1 * t) * conj (b (u.2.2 * u.1 * t)) * (rho u.1 : ℂ)
  let f (u : TypeIIGcdIndex) (m : ℕ) := typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t u.1 u.2.1 u.2.2 m
  let C (u : TypeIIGcdIndex) := u.1 * u.2.1 * u.2.2
  rw [Finset.sum_sigma]
  calc
    _ = ∑ m ∈ Y, ∑ u ∈ I.filter (fun u => m.Coprime (C u)), A u * f u m :=
      Finset.sum_congr rfl fun m _ => typeii_raw_offdiag_by_coprime T B t m hT b ψ w₁ w₂ M U V
    _ = ∑ u ∈ I, ∑ m ∈ Y.filter (fun m => m.Coprime (C u)), A u * f u m := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨ha,hb,hc,_,_,_,_⟩ := typeii_right_pair_data
        (fun n hn => (typeii_all_right_data hT hn).1) hu
      rw [← Finset.mul_sum]
      have h := typeii_mobius_physical_offdiagonal_levels w₁ w₂ ψ (U := U) (V := V)
        hM (Finset.mem_Icc.mp ht).1 ha hb hc
      change (∑ m ∈ Y.filter _, f u m) = _ at h
      rw [h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by
        dsimp only [typeIIActualLevelCoeff,typeIIActualLevelMap,A]
        ring

end

noncomputable section
open Filter Set MeasureTheory
open scoped Topology SchwartzMap ENNReal

theorem reference_physical_weighted_haar_le (w : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ) {X Y M s A : ℝ}
    (hX : 0 < X) (hY : X ≤ Y) (hM : 0 < M) (hs : 0 < s) (hA : 0 ≤ A)
    (hψ : ∀ t ∈ Set.Icc (1 : ℝ) 2, ‖ψ t‖ ≤ A) :
    let F := LpfBaselineRootPhases.referencePhysicalWindow w hX (hX.trans_le hY)
    ‖∫ m : ℝ in Set.Icc M (2 * M), ((m⁻¹ : ℝ) : ℂ) * ψ (m / M) *
        ∫ u : ℝ, star (F u) * ∑' v : ℤ, if v = 0 then 0 else F (u + (m * s) * (v : ℝ))‖ ≤
      A * ((4 * LpfBaselineRootPhases.schwartzFourierInverseSquareConstant w +
        2 * SchwartzMap.seminorm ℂ 0 0 w) * (2 * X * ∫ u : ℝ, ‖w u‖)) := by
  let C := (4 * LpfBaselineRootPhases.schwartzFourierInverseSquareConstant w +
    2 * SchwartzMap.seminorm ℂ 0 0 w) * (2 * X * ∫ u : ℝ, ‖w u‖)
  let F := LpfBaselineRootPhases.referencePhysicalWindow w hX (hX.trans_le hY)
  let Q (m : ℝ) := ∫ u : ℝ, star (F u) *
    ∑' v : ℤ, if v = 0 then 0 else F (u + (m * s) * (v : ℝ))
  let I := Set.Icc M (2 * M)
  let μ := volume.restrict I
  have hLen : (volume : Measure ℝ) I = ENNReal.ofReal M := by
    unfold I
    rw [Real.volume_Icc, show 2 * M - M = M by ring]
  have hBound : ∀ᵐ m : ℝ ∂μ, ‖((m⁻¹ : ℝ) : ℂ) * ψ (m / M) * Q m‖ ≤ (A * C) / M := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Icc)] with m hm
    have hm₀ : 0 < m := hM.trans_le hm.1
    have hRange : m / M ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨(le_div_iff₀ hM).mpr (by simpa using hm.1), (div_le_iff₀ hM).mpr hm.2⟩
    have hQ : ‖Q m‖ ≤ C := LpfBaselineRootPhases.reference_physical_offdiag_integral_le w hX hY (mul_pos hm₀ hs)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm₀)]
    have hS := mul_le_mul ((inv_le_inv₀ hm₀ hM).mpr hm.1) (hψ _ hRange) (norm_nonneg _) (inv_nonneg.mpr hM.le)
    refine (mul_le_mul hS hQ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hM.le) hA)).trans_eq ?_
    ring
  have hInt : Integrable (fun _ : ℝ => (A * C) / M) μ :=
    integrableOn_const (by rw [hLen]; exact ENNReal.ofReal_ne_top)
  change ‖∫ m : ℝ, ((m⁻¹ : ℝ) : ℂ) * ψ (m / M) * Q m ∂μ‖ ≤ A * C
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hInt hBound).trans_eq ?_)
  rw [integral_const]
  have hμ : μ.real Set.univ = M := by
    unfold μ Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hLen, ENNReal.toReal_ofReal hM.le]
  rw [hμ, smul_eq_mul]
  field_simp [hM.ne']

end

noncomputable section
open Filter MeasureTheory Set LpfBaselineRootPhases
open scoped Classical SchwartzMap Topology ComplexConjugate

private theorem typeii_reference_window_real (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (z : ℝ) :
    star (referencePhysicalWindow w hX hY z) = referencePhysicalWindow w hX hY z := by
  rw [reference_physical_window_apply]
  apply Complex.ext
  · simp
  · simp only [Complex.star_def,Complex.conj_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,hw,mul_zero,
      zero_mul,add_zero,sub_zero,neg_zero]

private theorem typeii_reference_haar_weight_sum (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0) (ψ : ℝ → ℂ)
    {X Y M s : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    let F := referencePhysicalWindow w hX hY
    typeIIPhysicalHaarCorrelation F F ψ M s =
      ∫ a : ℝ in Icc M (2 * M), ((a⁻¹ : ℝ) : ℂ) * ψ (a / M) *
        ∫ z : ℝ, star (F z) * ∑' v : ℤ, if v = 0 then 0 else F (z + (a * s) * (v : ℝ)) := by
  intro F
  have hPoint (a z : ℝ) :
      (∑' v : ℤ, if v = 0 then 0 else F z * ψ (a / M) * F (z - a * s * (v : ℝ))) =
      ψ (a / M) * (star (F z) * ∑' v : ℤ, if v = 0 then 0 else F (z + (a * s) * (v : ℝ))) := by
    let K (v : ℤ) := if v = 0 then 0 else F z * ψ (a / M) * F (z + (a * s) * (v : ℝ))
    have hRev : (∑' v : ℤ, K (-v)) = ∑' v : ℤ, K v := (Equiv.neg ℤ).tsum_eq K
    calc
      _ = ∑' v : ℤ, K (-v) := by
        refine tsum_congr fun v => ?_
        simp only [K,neg_eq_zero,Int.cast_neg,mul_neg,sub_eq_add_neg]
      _ = ∑' v : ℤ, K v := hRev
      _ = _ := by
        have hK (v : ℤ) :
            K v = (ψ (a / M) * star (F z)) * (if v = 0 then 0 else F (z + (a * s) * (v : ℝ))) := by
          have hF : star (F z) = F z := typeii_reference_window_real w hw hX hY z
          unfold K
          rw [hF]
          split_ifs <;> ring
        simp only [hK,tsum_mul_left,mul_assoc]
  unfold typeIIPhysicalHaarCorrelation
  refine setIntegral_congr_fun measurableSet_Icc fun a _ => ?_
  simp only [Algebra.smul_def]
  change ((a⁻¹ : ℝ) : ℂ) * (∫ z : ℝ, ∑' v : ℤ,
      if v = 0 then 0 else F z * ψ (a / M) * F (z - a * s * (v : ℝ))) = _
  have hInner : (∫ z : ℝ, ∑' v : ℤ,
      if v = 0 then 0 else F z * ψ (a / M) * F (z - a * s * (v : ℝ))) =
        ∫ z : ℝ, ψ (a / M) * (star (F z) * ∑' v : ℤ, if v = 0 then 0 else F (z + a * s * (v : ℝ))) :=
    integral_congr_ae (Filter.Eventually.of_forall (hPoint a))
  rw [hInner, integral_const_mul]
  ring

private theorem typeii_reference_haar_correlation_le (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0) (ψ : ℝ → ℂ)
    {X Y M s A : ℝ} (hX : 0 < X) (hY : X ≤ Y) (hM : 0 < M) (hs : 0 < s) (hA : 0 ≤ A)
    (hψ : ∀ t ∈ Icc (1 : ℝ) 2, ‖ψ t‖ ≤ A) :
    let F := referencePhysicalWindow w hX (hX.trans_le hY)
    ‖typeIIPhysicalHaarCorrelation F F ψ M s‖ ≤
      A * ((4 * schwartzFourierInverseSquareConstant w + 2 * SchwartzMap.seminorm ℂ 0 0 w) *
        (2 * X * ∫ u : ℝ, ‖w u‖)) := by
  intro F
  rw [typeii_reference_haar_weight_sum w hw ψ (s := s) (M := M) hX (hX.trans_le hY)]
  exact reference_physical_weighted_haar_le w ψ hX hY hM hs hA hψ

end

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Classical Topology

private def typeIIHaarRow (F G ψ : ℝ → ℂ) (M s : ℝ) (v : ℤ) : ℂ :=
  ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ,
    F z * ψ (a / M) * G (z - a * s * (v : ℝ))

private theorem typeii_haar_row_integrable (F G ψ : ℝ → ℂ) {M C D s : ℝ} (hM : 0 < M)
    (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc C D) (hψs : Function.support ψ ⊆ Icc 1 2) (v : ℤ) :
    (∀ a : ℝ, Integrable (fun z : ℝ => F z * ψ (a / M) * G (z - a * s * (v : ℝ)))) ∧
    IntegrableOn (fun a : ℝ => (a⁻¹ : ℝ) • ∫ z : ℝ,
      F z * ψ (a / M) * G (z - a * s * (v : ℝ))) (Icc M (2 * M)) := by
  simpa only [sub_eq_add_neg, mul_neg, neg_mul, mul_assoc] using
    typeii_haar_physical_row_integrability F G ψ hM hF hG hψ hFs hψs (-s * (v : ℝ))

private theorem typeii_haar_correlation_eq_rows (F G ψ : ℝ → ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    typeIIPhysicalHaarCorrelation F G ψ M s =
      ∑ v ∈ nonzeroSignedEntries ⌊D / (M * s)⌋₊, typeIIHaarRow F G ψ M s v := by
  let V := nonzeroSignedEntries ⌊D / (M * s)⌋₊
  let f (v : ℤ) (a z : ℝ) := F z * ψ (a / M) * G (z - a * s * (v : ℝ))
  have hInt (v : ℤ) := typeii_haar_row_integrable F G ψ hM hF hG hψ hFs hψs (s := s) v
  unfold typeIIPhysicalHaarCorrelation typeIIHaarRow
  change _ = ∑ v ∈ V, ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z
  rw [← integral_finsetSum V (fun v _ => (hInt v).2)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change _ = ∑ v ∈ V, (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z
  rw [← Finset.smul_sum, ← integral_finsetSum V (fun v _ => (hInt v).1 a)]
  apply congrArg (fun z : ℂ => (a⁻¹ : ℝ) • z)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hCut (v : ℤ) (hv : v ∉ V) : (if v = 0 then 0 else f v a z) = 0 := by
    by_cases hv₀ : v = 0
    · simp only [if_pos hv₀]
    rw [if_neg hv₀]
    by_contra hh
    have h : F z * ψ (a / M) * G (z - a * s * (v : ℝ)) ≠ 0 := hh
    obtain ⟨h',hGz⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hFz,hψa⟩ := mul_ne_zero_iff.mp h'
    obtain ⟨hF₁,hF₂⟩ := hFs hFz
    obtain ⟨hG₁,hG₂⟩ := hGs hGz
    have ha := (one_le_div hM).mp (hψs hψa).1
    have hDist : |a * s * (v : ℝ)| ≤ D := abs_le.mpr
      ⟨by linarith only [hF₁,hG₂],by linarith only [hF₂,hG₁]⟩
    have hAS := mul_le_mul_of_nonneg_right ha hs.le
    have hPos := mul_pos hM hs
    have hV : |(v : ℝ)| ≤ D / (M * s) := by
      apply (le_div_iff₀ hPos).2
      rw [abs_mul, abs_of_nonneg (le_trans hPos.le hAS)] at hDist
      rw [mul_comm |(v : ℝ)| (M * s)]
      exact (mul_le_mul_of_nonneg_right hAS (abs_nonneg _)).trans hDist
    exact hv (Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr
      (Nat.le_floor (by simpa only [Nat.cast_natAbs,Int.cast_abs] using hV)),hv₀⟩)
  change (∑' v : ℤ, if v = 0 then 0 else f v a z) = ∑ v ∈ V, f v a z
  rw [tsum_eq_sum (s := V) hCut]
  exact Finset.sum_congr rfl (fun v hv => if_neg (Finset.mem_filter.mp hv).2)

private theorem typeii_haar_row_swap (F G ψ : ℝ → ℂ) (M s : ℝ) (v : ℤ) :
    typeIIHaarRow F G ψ M s v = typeIIHaarRow G F ψ M s (-v) := by
  unfold typeIIHaarRow
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  apply congrArg (fun z : ℂ => (a⁻¹ : ℝ) • z)
  let u := a * s * (v : ℝ)
  let f (z : ℝ) := F z * ψ (a / M) * G (z - u)
  calc
    _ = ∫ z : ℝ, f z := rfl
    _ = ∫ z : ℝ, f (z + u) := (integral_add_right_eq_self f u).symm
    _ = _ := by
      have he (z : ℝ) : z - a * s * ((-v : ℤ) : ℝ) = z + u := by simp [u,sub_eq_add_neg]
      simp only [f,add_sub_cancel_right,he]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by ring)

private theorem typeii_haar_correlation_swap (F G ψ : ℝ → ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    typeIIPhysicalHaarCorrelation F G ψ M s = typeIIPhysicalHaarCorrelation G F ψ M s := by
  rw [typeii_haar_correlation_eq_rows F G ψ hM hs hF hG hψ hFs hGs hψs,
    typeii_haar_correlation_eq_rows G F ψ hM hs hG hF hψ hGs hFs hψs]
  simp_rw [typeii_haar_row_swap F G ψ]
  let V := nonzeroSignedEntries ⌊D / (M * s)⌋₊
  change (∑ v ∈ V, typeIIHaarRow G F ψ M s (-v)) = ∑ v ∈ V, typeIIHaarRow G F ψ M s v
  have hNeg (v : ℤ) : -v ∈ V ↔ v ∈ V := by
    simp only [V, nonzeroSignedEntries,Finset.mem_filter, mem_bounded_signed_entries,
      Int.natAbs_neg]
    exact and_congr_right (fun _ => neg_ne_zero)
  refine Finset.sum_bij (fun v _ => -v) (fun v hv => (hNeg v).mpr hv) ?_ ?_ (fun _ _ => rfl)
  · intro v hv w hw he
    exact neg_injective he
  · intro v hv
    exact ⟨-v,(hNeg v).mpr hv,neg_neg v⟩

private theorem typeii_haar_row_sub_left (F F' G ψ : ℝ → ℂ) (c : ℂ) {M s D : ℝ}
    (hM : 0 < M) (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hF's : Function.support F' ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) (v : ℤ) :
    typeIIHaarRow (fun z => F z - c * F' z) G ψ M s v =
      typeIIHaarRow F G ψ M s v - c * typeIIHaarRow F' G ψ M s v := by
  let f (a z : ℝ) := F z * ψ (a / M) * G (z - a * s * (v : ℝ))
  let g (a z : ℝ) := F' z * ψ (a / M) * G (z - a * s * (v : ℝ))
  have hf := typeii_haar_row_integrable F G ψ hM hF hG hψ hFs hψs (s := s) v
  have hg := typeii_haar_row_integrable F' G ψ hM hF' hG hψ hF's hψs (s := s) v
  have h (a : ℝ) : (a⁻¹ : ℝ) • ∫ z : ℝ, (F z - c * F' z) * ψ (a / M) * G (z - a * s * (v : ℝ)) =
      (a⁻¹ : ℝ) • (∫ z : ℝ, f a z) - c * ((a⁻¹ : ℝ) • ∫ z : ℝ, g a z) := by
    have hFG (z : ℝ) :
        (F z - c * F' z) * ψ (a / M) * G (z - a * s * (v : ℝ)) = f a z - c * g a z := by
      unfold f g
      ring
    simp only [hFG]
    rw [integral_sub (hf.1 a) ((hg.1 a).const_mul c),integral_const_mul]
    simp only [Algebra.smul_def]
    ring
  unfold typeIIHaarRow
  simp only [h]
  rw [integral_sub hf.2 (hg.2.const_mul c), integral_const_mul] <;> rfl

private theorem typeii_haar_correlation_sub_left (F F' G ψ : ℝ → ℂ) (c : ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G)
    (hψ : Continuous ψ) (hFs : Function.support F ⊆ Icc 0 D) (hF's : Function.support F' ⊆ Icc 0 D)
    (hGs : Function.support G ⊆ Icc 0 D) (hψs : Function.support ψ ⊆ Icc 1 2) :
    typeIIPhysicalHaarCorrelation (fun z => F z - c * F' z) G ψ M s =
      typeIIPhysicalHaarCorrelation F G ψ M s - c * typeIIPhysicalHaarCorrelation F' G ψ M s := by
  have hH : Function.support (fun z => F z - c * F' z) ⊆ Icc 0 D := by
    intro z hz
    by_contra h
    have ha : F z = 0 := by by_contra hh; exact h (hFs hh)
    have hb : F' z = 0 := by by_contra hh; exact h (hF's hh)
    exact hz (by simp only [ha,hb,mul_zero,sub_zero])
  have hCont : Continuous (fun z => F z - c * F' z) := hF.sub (continuous_const.mul hF')
  rw [typeii_haar_correlation_eq_rows (fun z => F z - c * F' z) G ψ hM hs hCont hG hψ hH hGs hψs,
    typeii_haar_correlation_eq_rows F G ψ hM hs hF hG hψ hFs hGs hψs,
    typeii_haar_correlation_eq_rows F' G ψ hM hs hF' hG hψ hF's hGs hψs]
  simp_rw [typeii_haar_row_sub_left F F' G ψ c hM hF hF' hG hψ hFs hF's hψs]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem typeii_haar_correlation_difference (F G ψ : ℝ → ℂ) (c : ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    let H (z : ℝ) := F z - c * G z
    typeIIPhysicalHaarCorrelation H H ψ M s =
      typeIIPhysicalHaarCorrelation F F ψ M s - 2 * c * typeIIPhysicalHaarCorrelation F G ψ M s +
        c ^ 2 * typeIIPhysicalHaarCorrelation G G ψ M s := by
  intro H
  have hHC : Continuous H := hF.sub (hG.const_mul c)
  have hH : Function.support H ⊆ Icc 0 D := by
    intro z hz
    by_contra h
    have ha : F z = 0 := by by_contra hh; exact h (hFs hh)
    have hb : G z = 0 := by by_contra hh; exact h (hGs hh)
    exact hz (by simp only [H,ha,hb,mul_zero,sub_zero])
  rw [typeii_haar_correlation_sub_left F G H ψ c hM hs hF hG hHC hψ hFs hGs hH hψs,
    typeii_haar_correlation_swap F H ψ hM hs hF hHC hψ hFs hH hψs,
    typeii_haar_correlation_swap G H ψ hM hs hG hHC hψ hGs hH hψs,
    typeii_haar_correlation_sub_left F G F ψ c hM hs hF hG hF hψ hFs hGs hFs hψs,
    typeii_haar_correlation_sub_left F G G ψ c hM hs hF hG hG hψ hFs hGs hGs hψs,
    typeii_haar_correlation_swap G F ψ hM hs hG hF hψ hGs hFs hψs]
  ring

end

noncomputable section
open Finset LpfBaselineRootPhases
open scoped Classical MatrixGroups

private def typeIILeftReferenceIndex (q : TypeIILeftLevel) : TypeIIReferenceIndex :=
  (q.t,q.common,q.first,q.second,q.auxiliary)

private theorem typeii_left_reference_index_injective : Function.Injective typeIILeftReferenceIndex := by
  rintro ⟨t,n,b,c,d⟩ ⟨t',n',b',c',d'⟩ h
  simp only [typeIILeftReferenceIndex,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

private theorem typeii_left_reference_level_eq (q : TypeIILeftLevel) :
    leftReferenceLevel q = typeIIReferenceLevel (typeIILeftReferenceIndex q) := by
  unfold leftReferenceLevel leftLevelScale typeIIReferenceLevel typeIIReferenceBaseLevel typeIILeftReferenceIndex
  dsimp only
  ring

set_option maxHeartbeats 1300000 in
private theorem typeii_actual_right_reference_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x N : ℝ), 1 ≤ N → N ≤ x → ∀ (I : Finset TypeIILeftLevel),
      (∀ q ∈ I, typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q)) →
      (∑ q ∈ I, finitePointReferenceEnergy (leftReferenceLevel q) (1 + N ^ 2)
        (quadraticRoots (leftReferenceLevel q)) (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)) ≤
        C * x ^ ε * N ^ 2 := by
  obtain ⟨K,hK,hCount⟩ := typeII_right_heegner_reference_uniform_power hε
    (show 0 < (5761 : ℝ) by norm_num)
  let C := dyadicEnvelopeCoefficient * K * (2 : ℝ) ^ (2 + ε)
  have h0 := dyadic_envelope_coefficient_pos
  refine ⟨C,by unfold C; positivity,?_⟩
  intro x N hN hNx I hI
  let J := I.image typeIILeftReferenceIndex
  let n := ⌈N⌉₊
  let R := 1 + N ^ 2
  let Z := ⌈1440 * R ^ 2⌉₊
  have hN₀ := zero_lt_one.trans_le hN
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have h' : N ≤ (n : ℝ) := Nat.le_ceil _
    rw [h,Nat.cast_zero] at h'
    exact hN₀.not_ge h'
  have hnU : (n : ℝ) ≤ 2 * N := by
    have h := Nat.ceil_lt_add_one hN₀.le
    change (n : ℝ) < N + 1 at h
    linarith only [h,hN]
  have hnL : N ≤ (n : ℝ) := Nat.le_ceil _
  have hR : 1 ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have hZ₁ : 1440 * R ^ 2 ≤ (Z : ℝ) := Nat.le_ceil _
  have hZ : 0 < Z := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero] at hZ₁
    exact (show 0 < 1440 * R ^ 2 from by have := zero_lt_one.trans_le hR; positivity).not_ge hZ₁
  have hZA : (Z : ℝ) ≤ 5761 * (n : ℝ) ^ 4 := by
    have hN₂ : 1 ≤ N ^ (2 : ℕ) := one_le_pow₀ hN
    have hR' : R ≤ 2 * N ^ 2 := by dsimp only [R]; linarith only [hN₂]
    have hSq := pow_le_pow_left₀ (zero_le_one.trans hR) hR' 2
    have hN₄ : 1 ≤ N ^ (4 : ℕ) := one_le_pow₀ hN
    have hZ' := Nat.ceil_lt_add_one (show 0 ≤ 1440 * R ^ 2 by positivity)
    have h := mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ) ≤ 1440)
    have hNN := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN₀.le hnL 4) (by norm_num : (0 : ℝ) ≤ 5761)
    change (Z : ℝ) < 1440 * R ^ 2 + 1 at hZ'
    nlinarith only [hZ',h,hN₄,hNN]
  let F (g : SL2Z) := dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g) / dyadicEnvelopeCoefficient
  obtain ⟨A,hNF,hF⟩ := finite_root_reference_normalized_support hR hZ₁
  have hJ (i : TypeIIReferenceIndex) (hi : i ∈ J) : typeIIReferenceIndexBound n i := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact hI q hq
  have hMain := hCount n Z hn hZ hZA J hJ F A hNF hF
  rw [Finset.sum_image typeii_left_reference_index_injective.injOn] at hMain
  simp_rw [finite_root_reference_normalized_energy, typeii_left_reference_level_eq, ← Finset.mul_sum]
  have hx₁ := hN.trans hNx
  calc
    _ ≤ dyadicEnvelopeCoefficient * (K * (n : ℝ) ^ (2 + ε)) := mul_le_mul_of_nonneg_left hMain h0.le
    _ ≤ dyadicEnvelopeCoefficient * (K * (2 * N) ^ (2 + ε)) := by gcongr
    _ = C * N ^ (2 : ℕ) * N ^ ε := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN₀.le, Real.rpow_add hN₀,Real.rpow_two]
      unfold C
      ring
    _ ≤ C * x ^ ε * N ^ 2 := by
      calc
        _ ≤ C * N ^ (2 : ℕ) * x ^ ε := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hN₀.le hNx hε.le) (by unfold C; positivity)
        _ = _ := by ring

end

noncomputable section
open Finset Set LpfBaselineDensity
open scoped Classical ComplexConjugate

private theorem typeii_actual_level_data {T : Finset ℕ} {B : ℕ} {N : ℝ}
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) {q : TypeIILeftLevel}
    (hq : q ∈ typeIIActualLevels T B) :
    typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q) ∧
      q.first * q.common * q.t ∈ T ∧ q.second * q.common * q.t ∈ T ∧
      ((q.t * q.common * q.first : ℕ) : ℝ) ≤ 2 * N ∧
      ((q.t * q.common * q.second : ℕ) : ℝ) ≤ 2 * N ∧ q.first.Coprime q.second := by
  obtain ⟨⟨t,⟨u,d⟩⟩,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ht,hu⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hu,hd⟩ := Finset.mem_sigma.mp hu
  let S := typeIIAllRight T B t
  have h := typeii_right_pair_data (R := S) (fun n hn => (typeii_all_right_data
    (fun i hi => (hT i hi).1) hn).1) hu
  obtain ⟨ha,hb,hc,h₁,h₂,hbc,_⟩ := h
  have h₁T := (typeii_all_right_data (fun i hi => (hT i hi).1) h₁).2.2.1
  have h₂T := (typeii_all_right_data (fun i hi => (hT i hi).1) h₂).2.2.1
  dsimp only [typeIIActualLevelMap,typeIILeftReferenceIndex,typeIIReferenceIndexBound]
  have h₁' : ((t * u.1 * u.2.1 : ℕ) : ℝ) ≤ 2 * N := by
    rw [show t * u.1 * u.2.1 = u.2.1 * u.1 * t by ring]
    exact (hT _ h₁T).2
  have h₂' : ((t * u.1 * u.2.2 : ℕ) : ℝ) ≤ 2 * N := by
    rw [show t * u.1 * u.2.2 = u.2.2 * u.1 * t by ring]
    exact (hT _ h₂T).2
  have hCeil : (2 * N : ℝ) ≤ (↑(2 * ⌈N⌉₊) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil N) (by norm_num)
  exact ⟨⟨(Finset.mem_Icc.mp ht).1,ha,hb,hc,Nat.pos_of_mem_divisors hd,
    by exact_mod_cast h₁'.trans hCeil,by exact_mod_cast h₂'.trans hCeil,(Nat.mem_divisors.mp hd).1⟩,
    h₁T,h₂T,h₁',h₂',hbc⟩

private theorem typeii_actual_inverse_exists {u v : ℕ} (h : u.Coprime v) :
    ∃ r : ℤ, (v : ℤ) ∣ (u : ℤ) * r - 1 := by
  obtain ⟨r,s,hs⟩ := h.isCoprime
  exact ⟨r,-s,by linarith only [hs]⟩

private theorem typeii_actual_level_coeff_bound {T : Finset ℕ} {B : ℕ} {N : ℝ}
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N)
    (b : ℕ → ℂ) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1) {q : TypeIILeftLevel} (hq : q ∈ typeIIActualLevels T B) :
    ‖typeIIActualLevelCoeff b q‖ ≤ (rho q.common : ℝ) := by
  obtain ⟨_,h₁,h₂,_,_,_⟩ := typeii_actual_level_data hT hq
  have hμ : ‖(ArithmeticFunction.moebius q.auxiliary : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast,← Int.cast_abs,← Int.cast_one]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q.auxiliary)
  unfold typeIIActualLevelCoeff
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  have h := mul_le_mul (hb _ h₁) (hb _ h₂) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  calc
    _ ≤ ((1 * 1) * (rho q.common : ℝ)) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hμ (norm_nonneg _) (by positivity)
    _ = _ := by ring

end

noncomputable section
open Filter Finset Set
open scoped Classical Topology MatrixGroups

private theorem typeii_left_reference_level_bounds {q : TypeIILeftLevel} {N : ℕ}
    (hq : typeIIReferenceIndexBound N (typeIILeftReferenceIndex q)) :
    q.t ≤ 2 * N ∧ q.common ≤ 2 * N ∧ q.auxiliary ≤ (2 * N) ^ 2 ∧
      q.common * q.first * q.second ≤ (2 * N) ^ 2 ∧ leftLevelScale q ≤ (2 * N) ^ 4 := by
  have hQ := typeII_reference_base_level_bound hq
  obtain ⟨ht,hn,hb,hc,hd,hL,_,hDiv⟩ := hq
  change 0 < q.t at ht
  change 0 < q.common at hn
  change 0 < q.first at hb
  change 0 < q.second at hc
  change q.t * q.common * q.first ≤ 2 * N at hL
  change 0 < q.auxiliary at hd
  change q.auxiliary ∣ q.common * q.first * q.second at hDiv
  have hP : q.common * q.first * q.second ≤ (2 * N) ^ 2 := by
    refine le_trans ?_ hQ.2.1
    unfold typeIIReferenceBaseLevel typeIILeftReferenceIndex
    dsimp only
    have ht₂ : 1 ≤ q.t ^ 2 := one_le_pow₀ (Nat.succ_le_of_lt ht)
    have h := Nat.mul_le_mul_right (q.common * q.first * q.second) ht₂
    simpa only [one_mul, mul_assoc] using h
  have hS : leftLevelScale q ≤ leftReferenceLevel q := by
    unfold leftReferenceLevel
    exact (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ hc)
  exact ⟨(Nat.le_mul_of_pos_right _ hn).trans ((Nat.le_mul_of_pos_right _ hb).trans hL),
    (Nat.le_mul_of_pos_left _ ht).trans ((Nat.le_mul_of_pos_right _ hb).trans hL),
    (Nat.le_of_dvd (by positivity) hDiv).trans hP,hP,
    hS.trans ((typeii_left_reference_level_eq q).symm ▸ hQ.2.2.2)⟩

set_option maxHeartbeats 3500000 in
private theorem typeii_actual_left_reference_dyadic_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N U V K : ℝ},
      ∀ (hM : 1 ≤ M) (hN : 1 ≤ N) (hMU : M ≤ U), U ≤ V → N ≤ x → V ≤ x ^ (3 : ℕ) →
      1 ≤ K → V ≤ K * M * N → V ≤ M * N ^ 2 →
      ∀ (A : Finset TypeIILeftLevel) (L : TypeIILeftLevel → Finset ℤ) (u : TypeIILeftLevel → ℤ),
      (∀ q ∈ A, typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q) ∧
        ((q.t * q.common * q.first : ℕ) : ℝ) ≤ 2 * N ∧
        ((q.t * q.common * q.second : ℕ) : ℝ) ≤ 2 * N ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 ∧
        ∀ v ∈ L q, v ≠ 0 ∧ |(v : ℝ)| ≤ 4 * V / (M * ((q.t : ℝ) * q.common))) →
      (∑ q ∈ A, finitePointReferenceEnergy (leftReferenceLevel q) (1 + M * N ^ 2 / V) (L q)
        (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
          (left_reference_long_scale_pos (zero_lt_one.trans_le hM) q) (zero_lt_one.trans_le (hM.trans hMU))
          (leftReferenceShift q (u q) v)) (fun _ => 1)) ≤
        C * x ^ ε * (K ^ 2 * (V / M * N ^ 2)) := by
  let δ := ε / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A₀,hA₀,hBox⟩ := typeii_left_reference_box_power hδ (show (1 : ℝ) ≤ 30 by norm_num)
  let Q := (3200 : ℝ) * 1000 ^ (4 : ℕ)
  refine ⟨A₀ * Q,mul_pos hA₀ (by unfold Q; positivity),?_⟩
  filter_upwards [eventually_ge_atTop (162 : ℝ),
    dyadic_left_energy_cell_count_absorption (show (0 : ℝ) < 8 by norm_num) hδ] with x hx hLog
  intro M N U V K hM hN hMU hUV hNx hVx hK hV hVN A L u hA
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 162).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hM₀ := zero_lt_one.trans_le hM
  have hU := hM.trans hMU
  have hU₀ := zero_lt_one.trans_le hU
  have hV₀ := hU₀.trans_le hUV
  have hN₀ := zero_lt_one.trans_le hN
  let n := ⌈N⌉₊
  let Smax := (2 * n) ^ (4 : ℕ)
  let H := ⌊x ^ (30 : ℕ)⌋₊
  let Z₁ := 1 + M * N ^ 2 / V
  have hZ : Z₁ ∈ Icc (1 : ℝ) (x ^ (3 : ℕ)) := by
    have h := typeii_mixed_auxiliary_scales ((by norm_num : (2 : ℝ) ≤ 162).trans hx) hM₀ hN hMU hUV hVx hNx
    refine ⟨h.2.1,?_⟩
    have hMN : M * N ^ 2 / V ≤ N ^ 2 := (div_le_iff₀ hV₀).2 (by
      rw [mul_comm (N ^ 2) V]; exact mul_le_mul_of_nonneg_right (hMU.trans hUV) (sq_nonneg _))
    have hNx₂ := pow_le_pow_left₀ hN₀.le hNx 2
    have hX₂ := one_le_pow₀ hx₁ (n := 2)
    have hX₃ := mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 162).trans hx) (sq_nonneg x)
    dsimp only [Z₁]
    nlinarith only [hMN,hNx₂,hX₂,hX₃]
  have hn : (n : ℝ) ≤ 2 * N := by
    have h := Nat.ceil_lt_add_one hN₀.le
    change (n : ℝ) < N + 1 at h
    linarith only [h,hN]
  have hSmax : (Smax : ℝ) ≤ x ^ (8 : ℕ) := by
    have h₂ : (2 * (n : ℝ)) ≤ x ^ (2 : ℕ) := by
      have h := mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ≤ 162).trans hx) hx₀.le
      linarith only [h,hn,hNx]
    simp only [Smax,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact (pow_le_pow_left₀ (by positivity) h₂ 4).trans_eq (by ring)
  have hTop : (Smax : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast (Nat.le_floor (hSmax.trans (pow_le_pow_right₀ hx₁ (by decide))) : Smax ≤ H)
  have hn₁ : 1 ≤ n := by exact_mod_cast (hN.trans (Nat.le_ceil N))
  have hPoly : ((2 * n : ℕ) : ℝ) ≤ x ^ (3 : ℕ) ∧ (((2 * n) ^ 2 : ℕ) : ℝ) ≤ x ^ (3 : ℕ) := by
    have h₂ : 2 * (n : ℝ) ≤ 4 * x := by linarith only [hn,hNx]
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * n by positivity) h₂ 2
    have h₃ := mul_le_mul_of_nonneg_right ((by norm_num : (16 : ℝ) ≤ 162).trans hx) (sq_nonneg x)
    have h₄ : x ≤ x ^ (2 : ℕ) := by nlinarith only [mul_le_mul_of_nonneg_right hx₁ hx₀.le]
    constructor <;> push_cast <;> nlinarith only [h,h₂,h₃,h₄,sq_nonneg x]
  let E (q : TypeIILeftLevel) := finitePointReferenceEnergy (leftReferenceLevel q) Z₁ (L q)
    (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
      (left_reference_long_scale_pos hM₀ q) hU₀ (leftReferenceShift q (u q) v)) (fun _ => 1)
  let G := A₀ * x ^ δ * (Q * (K ^ 2 * (V / M * N ^ 2)))
  have hG : 0 ≤ G := by unfold G Q; positivity
  have hCell (j : ℕ × ℕ × ℕ) : (∑ q ∈ A.filter (fun q => leftLevelDyadicCell q = j), E q) ≤ G := by
    let S := A.filter (fun q => leftLevelDyadicCell q = j)
    by_cases hS : S = ∅
    · change (∑ q ∈ S, E q) ≤ G
      rw [hS,Finset.sum_empty]
      exact hG
    let Ta : ℕ := 2 ^ j.1
    let Na : ℕ := 2 ^ j.2.1
    let Da : ℕ := 2 ^ j.2.2
    let T : ℝ := Ta
    let N₀ : ℝ := Na
    let D : ℝ := Da
    let W := ⌊4 * V / (M * (T * N₀))⌋₊
    let B := nonzeroSignedEntries W
    let P := ⌊2 * N / (T * N₀)⌋₊
    have hT : 1 ≤ T := by unfold T Ta; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := j.1))
    have hN₀' : 1 ≤ N₀ := by unfold N₀ Na; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := j.2.1))
    have hD : 1 ≤ D := by unfold D Da; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := j.2.2))
    have hDyad (q : TypeIILeftLevel) (hq : q ∈ S) :
        (q.t : ℝ) ∈ Icc T (2 * T) ∧ (q.common : ℝ) ∈ Icc N₀ (2 * N₀) ∧ (q.auxiliary : ℝ) ∈ Icc D (2 * D) := by
      obtain ⟨hqA,hj⟩ := Finset.mem_filter.mp hq
      obtain ⟨ht,hn,_,_,hd,_⟩ := (hA q hqA).1
      have h₁ := congrArg Prod.fst hj
      have h₂ := congrArg (fun c : ℕ × ℕ × ℕ => c.2.1) hj
      have h₃ := congrArg (fun c : ℕ × ℕ × ℕ => c.2.2) hj
      change Nat.log 2 q.t = j.1 at h₁
      change Nat.log 2 q.common = j.2.1 at h₂
      change Nat.log 2 q.auxiliary = j.2.2 at h₃
      change 0 < q.t at ht
      change 0 < q.common at hn
      change 0 < q.auxiliary at hd
      exact ⟨by simpa only [T,Ta,h₁] using natural_log_dyadic_cell ht,
        by simpa only [N₀,Na,h₂] using natural_log_dyadic_cell hn,
        by simpa only [D,Da,h₃] using natural_log_dyadic_cell hd⟩
    obtain ⟨q₀,hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hQ₀ := typeii_left_reference_level_bounds (hA q₀ (Finset.mem_filter.mp hq₀).1).1
    have hTP : T ∈ Icc (1 : ℝ) (x ^ (3 : ℕ)) := ⟨hT,(hDyad _ hq₀).1.1.trans
      ((by exact_mod_cast hQ₀.1 : (q₀.t : ℝ) ≤ ((2 * n : ℕ) : ℝ)).trans hPoly.1)⟩
    have hDP : D ∈ Icc (1 : ℝ) (x ^ (3 : ℕ)) := ⟨hD,(hDyad _ hq₀).2.2.1.trans
      ((by exact_mod_cast hQ₀.2.2.1 : (q₀.auxiliary : ℝ) ≤ (((2 * n) ^ 2 : ℕ) : ℝ)).trans hPoly.2)⟩
    obtain ⟨hH, hBounds, hHx, hBx, hWx, hEx⟩ := typeii_left_box_polynomial_budget hx hM hMU hUV hVx
      hTP hDP hN₀' hZ Smax hSmax
    have hTT := zero_lt_one.trans_le hT
    have hNN := zero_lt_one.trans_le hN₀'
    have hDD := zero_lt_one.trans_le hD
    have hFloor : (P : ℝ) ≤ 2 * N / (T * N₀) := Nat.floor_le (by positivity)
    have hL (q : TypeIILeftLevel) (hq : q ∈ S) : L q ⊆ B := by
      intro v hv
      have h := (hA q (Finset.mem_filter.mp hq).1).2.2.2.2.2 v hv
      have hDen := mul_le_mul (hDyad q hq).1.1 (hDyad q hq).2.1.1 hNN.le (Nat.cast_nonneg _)
      have hBound := h.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hDen hM₀.le))
      refine Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (Nat.le_floor ?_),h.1⟩
      simpa only [Nat.cast_natAbs,Int.cast_abs] using hBound
    have hBar (v : ℤ) (hv : v ∈ B) : v.natAbs ≤ W := mem_bounded_signed_entries.mp (Finset.mem_filter.mp hv).1
    have hSupport  (q : TypeIILeftLevel) (hq : q ∈ S) : (q.t : ℝ) ∈ Icc T (2 * T) ∧
        (q.auxiliary : ℝ) ∈ Icc D (2 * D) ∧ q.t ∈ Finset.Icc 1 (2 * Ta) ∧ q.common ∈ Finset.Icc 1 (2 * Na) ∧
        q.first ∈ Finset.Icc 1 P ∧ q.second ∈ Finset.Icc 1 P ∧ leftAuxiliaryDivides q ∧
        leftLevelScale q ≤ Smax ∧ q.common * q.first * q.second ≤ H ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 := by
      obtain ⟨hI,h₁,h₂,hcop,hInv,_⟩ := hA q (Finset.mem_filter.mp hq).1
      have hReference := typeii_left_reference_level_bounds hI
      obtain ⟨ht,hn,hb,hc,hd,_,_,hDiv⟩ := hI
      obtain ⟨hT',hN',hD'⟩ := hDyad q hq
      have hDen := mul_le_mul hT'.1 hN'.1 hNN.le (Nat.cast_nonneg _)
      have hBound (p : ℕ) (hp : ((q.t * q.common * p : ℕ) : ℝ) ≤ 2 * N) : p ≤ P := by
        apply Nat.le_floor
        apply (le_div_iff₀ (mul_pos hTT hNN)).2
        rw [mul_comm]
        push_cast at hp
        exact (mul_le_mul_of_nonneg_right hDen (Nat.cast_nonneg p)).trans hp
      obtain ⟨_,_,_,hP,hS⟩ := hReference
      have hNH : (2 * n) ^ 2 ≤ H :=
        (pow_le_pow_right₀ (show 1 ≤ 2 * n by omega) (by decide : (2 : ℕ) ≤ 4)).trans (by exact_mod_cast hTop)
      have hTcast : (q.t : ℝ) ≤ 2 * (Ta : ℝ) := hT'.2
      have hNcast : (q.common : ℝ) ≤ 2 * (Na : ℝ) := hN'.2
      exact ⟨hT',hD',Finset.mem_Icc.mpr ⟨ht, by exact_mod_cast hTcast⟩,
        Finset.mem_Icc.mpr ⟨hn,by exact_mod_cast hNcast⟩,
        Finset.mem_Icc.mpr ⟨hb,hBound _ h₁⟩,Finset.mem_Icc.mpr ⟨hc,hBound _ h₂⟩,
        ⟨hd,hDiv⟩,hS,hP.trans hNH,hcop,hInv⟩
    have hPowThirty : x ^ (30 : ℝ) = x ^ (30 : ℕ) := Real.rpow_natCast x 30
    have hMain := hBox x hx₁ S B W (2 * Ta) (2 * Na) P P Smax H hM₀ hU hZ.1 hT hD L u hBar hL hSupport
      hH hBounds (by rw [hPowThirty]; exact hHx) (by rw [hPowThirty]; exact hBx)
      (by rw [hPowThirty]; exact hWx) (by rw [hPowThirty]; exact hEx)
    let R := M / (D * T * U)
    have hR : 0 < R := div_pos hM₀ (by positivity)
    have hR₁ : R ≤ 1 := (div_le_one (by positivity)).2 (hMU.trans
      (le_mul_of_one_le_left hU₀.le (one_le_mul_of_one_le_of_one_le hD hT)))
    have hZmax : 6 * (leftReferenceDyadicCut Z₁ : ℝ) + 1 ≤ 1000 * Z₁ := by
      have hZ₀ : 0 ≤ Z₁ := zero_le_one.trans hZ.1
      have hh := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 161) hZ₀)
      change (leftReferenceDyadicCut Z₁ : ℝ) < 161 * Z₁ + 1 at hh
      linarith only [hh,hZ.1]
    have hLmax : (B.card : ℝ) ≤ 1000 * (10 * (V / M) / (T * N₀)) := by
      have hW : (W : ℝ) ≤ 4 * V / (M * (T * N₀)) := Nat.floor_le (by positivity)
      rw [card_nonzero_signed_entries,Nat.cast_mul,Nat.cast_ofNat]
      have he : 2 * (4 * V / (M * (T * N₀))) = 8 * (V / M) / (T * N₀) := by ring
      have h := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 2)
      rw [he] at h
      refine h.trans ?_
      let t := (V / M) / (T * N₀)
      have ht : 0 ≤ t := by dsimp [t]; positivity
      calc
        _ = 8 * t := by dsimp [t]; ring
        _ ≤ 10000 * t := mul_le_mul_of_nonneg_right (by norm_num) ht
        _ = _ := by dsimp [t]; ring
    have hSkew : M / (2 * T * U) ≤ D * R := by
      have hEq : D * R = M / (T * U) := by unfold R; field_simp [hDD.ne',hTT.ne',hU₀.ne']
      rw [hEq]
      apply div_le_div_of_nonneg_left hM₀.le (by positivity)
      linarith only [show (0 : ℝ) ≤ T * U by positivity]
    have hBudget := typeii_mixed_left_dyadic_budget hM₀ hN hMU hUV hK hV hVN hT hN₀'
      (show (0 : ℝ) ≤ ((2 * Ta : ℕ) : ℝ) from Nat.cast_nonneg _)
      (show (0 : ℝ) ≤ ((2 * Na : ℕ) : ℝ) from Nat.cast_nonneg _)
      (Nat.cast_nonneg P) (Nat.cast_nonneg P) (Nat.cast_nonneg B.card)
      (show 0 ≤ 6 * (leftReferenceDyadicCut Z₁ : ℝ) + 1 by positivity) hD hR hR₁ (by norm_num : (1 : ℝ) ≤ 1000)
      (by push_cast; unfold T; linarith only [Nat.cast_nonneg (α := ℝ) Ta])
      (by push_cast; unfold N₀; linarith only [Nat.cast_nonneg (α := ℝ) Na])
      hFloor hFloor hLmax hZmax hSkew
    change (∑ q ∈ S, E q) ≤ G
    refine hMain.trans ?_
    have hBudget' := mul_le_mul_of_nonneg_left hBudget (mul_nonneg hA₀.le (Real.rpow_nonneg hx₀.le δ))
    simpa only [G, Q, R, add_assoc, mul_assoc] using hBudget'
  have hTotal := left_level_energy_sum_dyadic E Smax (S := A) (fun q hq => by
    have h := typeii_left_reference_level_bounds (hA q hq).1
    have h₂ : (2 * n) ^ 2 ≤ Smax := pow_le_pow_right₀ (show 1 ≤ 2 * n by omega) (by decide)
    have h₁ : 2 * n ≤ (2 * n) ^ 2 := by
      simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ 2 * n by omega) (show (1 : ℕ) ≤ 2 by decide))
    exact ⟨h.1.trans (h₁.trans h₂),h.2.1.trans (h₁.trans h₂),h.2.2.1.trans h₂⟩) hCell
  have hPowEight : x ^ (8 : ℝ) = x ^ (8 : ℕ) := Real.rpow_natCast x 8
  have hLog := hLog Smax (by rw [hPowEight]; exact hSmax)
  refine hTotal.trans ((mul_le_mul_of_nonneg_right hLog hG).trans_eq ?_)
  unfold G
  rw [show ε = δ + δ by unfold δ; ring, Real.rpow_add hx₀]
  ring

end

open scoped BigOperators

theorem typeII_window_diagonal_bound
    (T : Finset ℕ) (d : ℕ → ℝ) (w : ℝ → ℂ) {Y D B δ : ℝ}
    (hY : 1 ≤ Y) (hD : 0 ≤ D) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hd : ∀ m, 0 ≤ d m ∧ d m ≤ D * ((m : ℝ) ^ 2 + 1) ^ (δ / 2))
    (hw : ∀ y, ‖w y‖ ≤ B) (hcut : ∀ y, w y ≠ 0 → y ≤ 2) :
    (∑ m ∈ T, d m * ‖w (m / Y)‖ ^ 2) ≤
      (3 * D * B ^ 2 * (5 : ℝ) ^ (δ / 2)) * Y ^ (1 + δ) := by
  classical
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let S : Finset ℕ := T.filter (fun m : ℕ => w ((m : ℝ) / Y) ≠ 0)
  have hloc (m : ℕ) (hm : m ∈ S) : (m : ℝ) ≤ 2 * Y :=
    (div_le_iff₀ hYpos).mp (hcut _ (Finset.mem_filter.mp hm).2)
  have hS : S ⊆ Finset.range (⌊2 * Y⌋₊ + 1) := by
    intro m hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hloc m hm)))
  have hcard : (S.card : ℝ) ≤ 3 * Y := by
    calc
      (S.card : ℝ) ≤ ((Finset.range (⌊2 * Y⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS
      _ ≤ 2 * Y + 1 := by
        rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.floor_le (show (0 : ℝ) ≤ 2 * Y by positivity)) le_rfl
      _ ≤ _ := by linarith
  have hterm (m : ℕ) (hm : m ∈ S) :
      d m * ‖w (m / Y)‖ ^ 2 ≤ D * (5 : ℝ) ^ (δ / 2) * Y ^ δ * B ^ 2 := by
    have hm2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) (hloc m hm) 2
    have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have hmb : (m : ℝ) ^ 2 + 1 ≤ 5 * Y ^ 2 := by nlinarith
    have hpowY : (Y ^ (2 : ℕ)) ^ (δ / 2) = Y ^ δ := by
      rw [← Real.rpow_natCast_mul hYpos.le]
      congr 1
      push_cast
      ring
    have hdm : d m ≤ D * (5 : ℝ) ^ (δ / 2) * Y ^ δ := by
      refine (hd m).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hmb (by positivity)) hD |>.trans_eq ?_)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg Y), hpowY]
      ring
    exact mul_le_mul hdm (pow_le_pow_left₀ (norm_nonneg _) (hw _) 2)
      (by positivity) (by positivity)
  calc
    (∑ m ∈ T, d m * ‖w (m / Y)‖ ^ 2) =
        ∑ m ∈ S, d m * ‖w (m / Y)‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      split_ifs with h
      · rfl
      · have hzero : w (m / Y) = 0 := not_ne_iff.mp h
        rw [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    _ ≤ ∑ m ∈ S, (D * (5 : ℝ) ^ (δ / 2) * Y ^ δ * B ^ 2) :=
      Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (D * (5 : ℝ) ^ (δ / 2) * Y ^ δ * B ^ 2) := by simp
    _ ≤ (3 * Y) * (D * (5 : ℝ) ^ (δ / 2) * Y ^ δ * B ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [Real.rpow_add hYpos, Real.rpow_one]; ring

theorem typeII_centered_window_diagonal_bound
    (T : Finset ℕ) (d : ℕ → ℝ) (w : ℝ → ℂ) {X Y D B δ : ℝ}
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (hd : ∀ m, 0 ≤ d m ∧ d m ≤ D * ((m : ℝ) ^ 2 + 1) ^ (δ / 2))
    (hw : ∀ y, ‖w y‖ ≤ B) (hcut : ∀ y, w y ≠ 0 → y ≤ 2) :
    (∑ m ∈ T, d m * ‖w (m / X) - (X / Y) • w (m / Y)‖ ^ 2) ≤
      (12 * D * B ^ 2 * (5 : ℝ) ^ (δ / 2)) * X ^ (1 + δ) := by
  let C := 3 * D * B ^ 2 * (5 : ℝ) ^ (δ / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hYpos : 0 < Y := hXpos.trans_le hXY
  have hratio : 0 ≤ X / Y := div_nonneg hXpos.le hYpos.le
  have hscale : (X / Y) ^ 2 * Y ^ (1 + δ) ≤ X ^ (1 + δ) := by
    have hcollapse (z : ℝ) (hz : 0 < z) : z ^ (2 : ℕ) * z ^ (δ - 1) = z ^ (1 + δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hz]
      congr 1
      norm_num
      ring
    calc
      _ = X ^ 2 * Y ^ (δ - 1) := by
        rw [div_pow, ← hcollapse Y hYpos]
        field_simp
      _ ≤ X ^ 2 * X ^ (δ - 1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hXpos hXY (sub_nonpos.mpr hδone)) (sq_nonneg X)
      _ = _ := hcollapse X hXpos
  have hpoint (m : ℕ) :
      d m * ‖w (m / X) - (X / Y) • w (m / Y)‖ ^ 2 ≤
        2 * (d m * ‖w (m / X)‖ ^ 2) +
          (2 * (X / Y) ^ 2) * (d m * ‖w (m / Y)‖ ^ 2) := by
    have htriangle := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (w (m / X)) ((X / Y) • w (m / Y))) 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio] at htriangle
    have hsq : ‖w (m / X) - (X / Y) • w (m / Y)‖ ^ 2 ≤
        2 * ‖w (m / X)‖ ^ 2 + 2 * (X / Y) ^ 2 * ‖w (m / Y)‖ ^ 2 := by
      nlinarith only [htriangle, sq_nonneg (‖w (m / X)‖ - X / Y * ‖w (m / Y)‖)]
    calc
      _ ≤ d m * (2 * ‖w (m / X)‖ ^ 2 + 2 * (X / Y) ^ 2 * ‖w (m / Y)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (hd m).1
      _ = _ := by ring
  have hsingleX := typeII_window_diagonal_bound T d w hX hD hB hδ hd hw hcut
  have hsingleY := typeII_window_diagonal_bound T d w (hX.trans hXY) hD hB hδ hd hw hcut
  calc
    _ ≤ ∑ m ∈ T, (2 * (d m * ‖w (m / X)‖ ^ 2) +
          (2 * (X / Y) ^ 2) * (d m * ‖w (m / Y)‖ ^ 2)) :=
      Finset.sum_le_sum (fun m _ => hpoint m)
    _ = 2 * (∑ m ∈ T, d m * ‖w (m / X)‖ ^ 2) +
          (2 * (X / Y) ^ 2) * (∑ m ∈ T, d m * ‖w (m / Y)‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (C * X ^ (1 + δ)) + (2 * (X / Y) ^ 2) * (C * Y ^ (1 + δ)) :=
      (add_le_add (mul_le_mul_of_nonneg_left hsingleX (by norm_num)))
        (mul_le_mul_of_nonneg_left hsingleY (by positivity))
    _ = (2 * C) * X ^ (1 + δ) + (2 * C) * ((X / Y) ^ 2 * Y ^ (1 + δ)) := by ring
    _ ≤ (2 * C) * X ^ (1 + δ) + (2 * C) * X ^ (1 + δ) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)))
    _ = _ := by dsimp [C]; ring

noncomputable section
open Finset Set LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical SchwartzMap ComplexConjugate

private theorem typeii_diagonal_divisor_weight_bound {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ I : Finset TypeIIReferenceIndex, I ⊆ typeIIReferenceDivisorBox (n ^ 2 + 1) →
      ∀ a : TypeIIReferenceIndex → ℂ,
      (∀ i ∈ I, ‖a i‖ ≤ A * ((n ^ 2 + 1 : ℕ).divisors.card : ℝ)) →
      (∑ i ∈ I, ‖a i‖) ≤ C * ((n : ℝ) ^ 2 + 1) ^ (δ / 2) := by
  let e := δ / 12
  have he : 0 < e := by unfold e; positivity
  obtain ⟨K,hK,hDiv⟩ := divisor_count_le_rpow he
  refine ⟨A * K ^ 6,by positivity,?_⟩
  intro n I hI a ha
  let N := n ^ 2 + 1
  let D := (N.divisors.card : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hCard : (I.card : ℝ) ≤ D ^ (5 : ℕ) := by
    have h := Finset.card_le_card hI
    change I.card ≤ (typeIIReferenceDivisorBox N).card at h
    rw [typeII_reference_divisor_box_card] at h
    change (I.card : ℝ) ≤ (N.divisors.card : ℝ) ^ (5 : ℕ)
    exact_mod_cast h
  calc
    _ ≤ (I.card : ℝ) * (A * D) := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum ha)
    _ ≤ D ^ 5 * (A * D) := mul_le_mul_of_nonneg_right hCard (mul_nonneg hA hD)
    _ = A * D ^ (6 : ℕ) := by ring
    _ ≤ A * (K * (N : ℝ) ^ e) ^ (6 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD (hDiv N hN) _) hA
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hN₀.le,Nat.cast_ofNat,show e * 6 = δ / 2 by unfold e; ring]
      simp only [N,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
      ring

private theorem typeii_actual_centered_diagonal_bound (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (S : Finset ℕ)
      (T : ℕ → Finset TypeIIReferenceIndex) (a : ℕ → TypeIIReferenceIndex → ℂ),
      (∀ n ∈ S, T n ⊆ typeIIReferenceDivisorBox (n ^ 2 + 1)) →
      (∀ n ∈ S, ∀ i ∈ T n, ‖a n i‖ ≤ A * ((n ^ 2 + 1 : ℕ).divisors.card : ℝ)) →
      let F := referencePhysicalWindow w (zero_lt_one.trans_le hX) ((zero_lt_one.trans_le hX).trans_le hXY)
      ‖∑ n ∈ S, ∑ i ∈ T n, a n i * F (n : ℝ) * conj (F (n : ℝ))‖ ≤ C * X ^ (1 + δ) := by
  obtain ⟨D,hD,hDiv⟩ := typeii_diagonal_divisor_weight_bound hA hδ
  let B := SchwartzMap.seminorm ℂ 0 0 w
  let C := 12 * D * B ^ 2 * (5 : ℝ) ^ (δ / 2)
  refine ⟨C,by unfold C B; positivity,?_⟩
  intro X Y hX hXY S T a hT ha F
  let d (n : ℕ) := ∑ i ∈ if n ∈ S then T n else ∅, ‖a n i‖
  have hd (n : ℕ) : 0 ≤ d n ∧ d n ≤ D * ((n : ℝ) ^ 2 + 1) ^ (δ / 2) := by
    refine ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
    by_cases h : n ∈ S
    · simpa only [d,if_pos h] using hDiv n (T n) (hT n h) (a n) (ha n h)
    · simp only [d,if_neg h,Finset.sum_empty]
      positivity
  have hTerm (n : ℕ) (hn : n ∈ S) :
      (∑ i ∈ T n, ‖a n i * F (n : ℝ) * conj (F (n : ℝ))‖) = d n * ‖F (n : ℝ)‖ ^ 2 := by
    simp only [norm_mul, RCLike.norm_conj, d, if_pos hn, pow_two, mul_assoc, Finset.sum_mul]
  have hCut (u : ℝ) (hu : w u ≠ 0) : u ≤ 2 := (hw hu).2
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => (norm_sum_le _ _).trans_eq (hTerm n hn))).trans ?_
  have eq (n : ℕ) : F (n : ℝ) = w ((n : ℝ) / X) - (X / Y) • w ((n : ℝ) / Y) := by
    exact reference_physical_window_apply w _ _ _
  simp_rw [eq]
  exact typeII_centered_window_diagonal_bound S d w hX hXY hD (by unfold B; positivity) hδ.le hδ₁ hd
    (SchwartzMap.norm_le_seminorm ℂ w) hCut

end

noncomputable section
open Finset Set LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ComplexConjugate SchwartzMap

private def typeIIIntegerDiagonal (a n n' : ℕ) (P : Finset ℤ) (F : ℤ → ℂ) : ℂ :=
  ∑ l ∈ P.filter (fun l => (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)),
    F l * conj (F l)

private def typeIIIntegerOffDiagonal (a n n' : ℕ) (P Q : Finset ℤ) (F G : ℤ → ℂ) : ℂ :=
  let d := n.gcd n'
  ∑ l ∈ typeIIPairedIntegerRoots (a * d) (n / d) (n' / d) P Q,
    if l.1 = l.2 then 0 else F l.1 * conj (G l.2)

private theorem typeii_integer_offdiag_double_sum (a n n' : ℕ) (P Q : Finset ℤ) (F G : ℤ → ℂ) :
    typeIIIntegerOffDiagonal a n n' P Q F G =
      ∑ l ∈ P, ∑ l' ∈ Q, if l ≠ l' ∧ ((a * n.gcd n' : ℕ) : ℤ) ∣ l - l' ∧
        (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1)
      then F l * conj (G l') else 0 := by
  let d := n.gcd n'
  let q := a * d
  have hn : q * (n / d) = a * n := by
    dsimp only [q]
    rw [mul_assoc]
    exact congrArg (a * ·) (Nat.mul_div_cancel' (Nat.gcd_dvd_left n n'))
  have hn' : q * (n' / d) = a * n' := by
    dsimp only [q]
    rw [mul_assoc]
    exact congrArg (a * ·) (Nat.mul_div_cancel' (Nat.gcd_dvd_right n n'))
  unfold typeIIIntegerOffDiagonal
  change (∑ l ∈ typeIIPairedIntegerRoots q (n / d) (n' / d) P Q,
    if l.1 = l.2 then 0 else F l.1 * conj (G l.2)) = _
  unfold typeIIPairedIntegerRoots
  simp only [Finset.sum_filter,hn,hn']
  let f (p : ℤ × ℤ) : ℂ :=
    if (q : ℤ) ∣ p.1 - p.2 ∧ (((a * n : ℕ) : ℤ) ∣ p.1 ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ p.2 ^ 2 + 1)
    then if p.1 = p.2 then 0 else F p.1 * conj (G p.2) else 0
  change (∑ p ∈ P ×ˢ Q, f p) = _
  rw [Finset.sum_product P Q f]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  unfold f
  by_cases h : l = l' <;> simp [h,q,d]

private theorem typeii_integer_cross_pair_split (a n n' : ℕ) (P : Finset ℤ) (F : ℤ → ℂ) :
    typeIIIntegerCrossPair a n n' P P F F =
      typeIIIntegerDiagonal a n n' P F + typeIIIntegerOffDiagonal a n n' P P F F := by
  unfold typeIIIntegerCrossPair typeIIIntegerDiagonal
  rw [typeii_integer_offdiag_double_sum,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  let f (l' : ℤ) : ℂ := if ((a * n.gcd n' : ℕ) : ℤ) ∣ l - l' ∧ (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧
    (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1) then F l * conj (F l') else 0
  have hEq : (∑ l' ∈ P, if l = l' then f l' else 0) = f l := by
    rw [Finset.sum_eq_single l (fun k _ h => if_neg (Ne.symm h)) (fun h => (h hl).elim), if_pos rfl]
  have hDiag : f l = if (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)
      then F l * conj (F l) else 0 := by simp [f]
  rw [← hDiag,← hEq,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun l' _ => by by_cases h : l = l' <;> simp [h,f])

private def typeIISmoothedPhysicalDiagonal (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    ∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      ((ψ ((m : ℝ) * t / M) : ℂ) * (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ))) *
        typeIIIntegerDiagonal (m * t ^ 2) n n' P F

private def typeIISmoothedPhysicalOffDiagonal (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F G : ℤ → ℂ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    ∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      ((ψ ((m : ℝ) * t / M) : ℂ) * (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ))) *
        typeIIIntegerOffDiagonal (m * t ^ 2) n n' P P F G

private theorem typeii_smoothed_physical_moment_split (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ) :
    typeIISmoothPhysicalMoment T B ψ M b P F =
      typeIISmoothedPhysicalDiagonal T B ψ M b P F + typeIISmoothedPhysicalOffDiagonal T B ψ M b P F F := by
  unfold typeIISmoothPhysicalMoment typeIIPhysicalMomentAt
    typeIISmoothedPhysicalDiagonal typeIISmoothedPhysicalOffDiagonal
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_cross_pair_split]
  ring

private theorem typeii_integer_offdiag_truncate (a n n' : ℕ) {P P' Q Q' : Finset ℤ}
    (hP : P ⊆ P') (hQ : Q ⊆ Q') (F G : ℤ → ℂ)
    (hF : ∀ l ∈ P', l ∉ P → F l = 0) (hG : ∀ l ∈ Q', l ∉ Q → G l = 0) :
    typeIIIntegerOffDiagonal a n n' P' Q' F G = typeIIIntegerOffDiagonal a n n' P Q F G := by
  unfold typeIIIntegerOffDiagonal typeIIPairedIntegerRoots
  refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.product_subset_product hP hQ))
    (fun ⟨l,l'⟩ h hh => ?_)).symm
  obtain ⟨hPQ,hRoot⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,hl'⟩ := Finset.mem_product.mp hPQ
  by_cases hL : l ∈ P
  · have hR : l' ∉ Q := fun hR => hh (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL,hR⟩,hRoot⟩)
    simp [hG l' hl' hR]
  · simp [hF l hl hL]

private theorem typeii_scaled_weight_outside_window (w : ℝ → ℂ)
    (hSupp : Function.support w ⊆ Icc 1 2) {U : ℝ} (hU : 0 < U) {l : ℤ}
    (hl : l ∉ Finset.Icc 0 ⌊2 * U⌋) : w ((l : ℝ) / U) = 0 := by
  by_contra h
  obtain ⟨hl₁,hl₂⟩ := hSupp h
  have hl₀ : (0 : ℤ) ≤ l := by exact_mod_cast hU.le.trans ((one_le_div hU).mp hl₁)
  exact hl (Finset.mem_Icc.mpr ⟨hl₀,Int.le_floor.mpr ((div_le_iff₀ hU).mp hl₂)⟩)

end

noncomputable section
open Finset Set LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ComplexConjugate SchwartzMap

private theorem typeii_smoothed_offdiag_eq_raw (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (w₁ w₂ : ℝ → ℂ) {U V R : ℝ}
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (h₂R : ∀ z, (w₂ z).im = 0) (hU : 0 < U) (hV : 0 < V) (hUR : U ≤ R) (hVR : V ≤ R) :
    typeIISmoothedPhysicalOffDiagonal T B ψ M b (Finset.Icc 0 ⌊2 * R⌋)
      (fun l => w₁ ((l : ℝ) / U)) (fun l => w₂ ((l : ℝ) / V)) =
      typeIIRawOffDiagonal T B b (fun z => (ψ z : ℂ)) w₁ w₂ M U V := by
  unfold typeIISmoothedPhysicalOffDiagonal typeIIRawOffDiagonal
  dsimp only
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_offdiag_truncate
    (hP := Finset.Icc_subset_Icc_right (Int.floor_mono (by linarith only [hUR])))
    (hQ := Finset.Icc_subset_Icc_right (Int.floor_mono (by linarith only [hVR])))
    (hF := fun l _ hl => typeii_scaled_weight_outside_window w₁ h₁ hU hl)
    (hG := fun l _ hl => typeii_scaled_weight_outside_window w₂ h₂ hV hl)]
  have hConj (z : ℝ) : conj (w₂ z) = w₂ z := by
    apply Complex.ext
    · exact Complex.conj_re _
    · simp only [Complex.conj_im,h₂R,neg_zero]
  unfold typeIIIntegerOffDiagonal
  simp only [hConj]
  ring

private theorem typeii_integer_offdiag_sub_left (a n n' : ℕ) (P Q : Finset ℤ)
    (F F' G : ℤ → ℂ) (c : ℂ) :
    typeIIIntegerOffDiagonal a n n' P Q (fun l => F l - c * F' l) G =
      typeIIIntegerOffDiagonal a n n' P Q F G - c * typeIIIntegerOffDiagonal a n n' P Q F' G := by
  unfold typeIIIntegerOffDiagonal
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p _ => by split_ifs <;> ring)

private theorem typeii_smoothed_offdiag_sub_left (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F F' G : ℤ → ℂ) (c : ℂ) :
    typeIISmoothedPhysicalOffDiagonal T B ψ M b P (fun l => F l - c * F' l) G =
      typeIISmoothedPhysicalOffDiagonal T B ψ M b P F G -
        c * typeIISmoothedPhysicalOffDiagonal T B ψ M b P F' G := by
  unfold typeIISmoothedPhysicalOffDiagonal
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_offdiag_sub_left]
  ring

private theorem typeii_integer_offdiag_swap (a n n' : ℕ) (P Q : Finset ℤ) (F G : ℤ → ℂ) :
    typeIIIntegerOffDiagonal a n' n Q P G F = conj (typeIIIntegerOffDiagonal a n n' P Q F G) := by
  rw [typeii_integer_offdiag_double_sum, typeii_integer_offdiag_double_sum, map_sum (starRingEnd ℂ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun l' _ => ?_
  have h : (l' ≠ l ∧ ((a * n'.gcd n : ℕ) : ℤ) ∣ l' - l ∧
      (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1) ∧ (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1)) ↔
      (l ≠ l' ∧ ((a * n.gcd n' : ℕ) : ℤ) ∣ l - l' ∧
      (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1)) := by
    have hNe : l' ≠ l ↔ l ≠ l' := ne_comm
    rw [Nat.gcd_comm n' n, show l' - l = -(l - l') by ring, dvd_neg, hNe]
    tauto
  simp only [h]
  split_ifs <;> simp [map_mul,mul_comm]

private theorem typeii_smoothed_offdiag_swap (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F G : ℤ → ℂ) :
    typeIISmoothedPhysicalOffDiagonal T B ψ M b P G F =
      conj (typeIISmoothedPhysicalOffDiagonal T B ψ M b P F G) := by
  unfold typeIISmoothedPhysicalOffDiagonal
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum (starRingEnd ℂ),Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_offdiag_swap, Nat.gcd_comm n' n]
  simp only [map_mul,map_natCast,starRingEnd_apply,star_star]
  rw [show star ((ψ ((m : ℝ) * t / M) : ℝ) : ℂ) = (ψ ((m : ℝ) * t / M) : ℂ) from
    Complex.conj_ofReal _]
  ring

private theorem typeii_smoothed_offdiag_difference_re (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F G : ℤ → ℂ) (c : ℝ) :
    let H (l : ℤ) := F l - (c : ℂ) * G l
    let V := typeIISmoothedPhysicalOffDiagonal T B ψ M b P
    (V H H).re = (V F F).re - 2 * c * (V F G).re + c ^ 2 * (V G G).re := by
  intro H V
  have hSub (K : ℤ → ℂ) : V H K = V F K - (c : ℂ) * V G K :=
    typeii_smoothed_offdiag_sub_left T B ψ M b P F G K c
  have hSwap (K K' : ℤ → ℂ) : V K' K = conj (V K K') :=
    typeii_smoothed_offdiag_swap T B ψ M b P K K'
  have hRe (K K' : ℤ → ℂ) : (V K' K).re = (V K K').re := by
    rw [hSwap, Complex.conj_re]
  rw [hSub H]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hRe H F, hRe H G, hSub F, hSub G]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hRe F G]
  ring

end

noncomputable section
open Filter Finset MeasureTheory Set LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ContDiff MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private def typeIILevelHaarCoeff (q : TypeIILeftLevel) : ℂ :=
  ((quadraticRoots (leftReferenceLevel q)).card : ℂ) /
    ((realSL2FrameHaar (gamma0FrameDomain (leftReferenceLevel q))).toReal : ℂ)

private def typeIIActualHaarProjection (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
    (ψ : ℝ → ℂ) (M : ℝ) (F G : ℝ → ℂ) : ℂ :=
  ∑ q ∈ typeIIActualLevels T B, typeIIActualLevelCoeff b q * typeIILevelHaarCoeff q *
    typeIIPhysicalHaarCorrelation F G ψ (leftReferenceLongScale M q) (leftLevelScale q : ℝ)

private theorem typeii_actual_level_coeff_small {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ x : ℝ in atTop, ∀ {N : ℝ}, N ≤ x → ∀ (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ),
      (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) →
      (∀ n ∈ T, ‖b n‖ ≤ 1) →
      ∀ q ∈ typeIIActualLevels T B, ‖typeIIActualLevelCoeff b q‖ ≤ x ^ (ν / 256) := by
  let e := ν / 512
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C,hC,hDiv⟩ := divisor_count_le_rpow he
  have hBig := (tendsto_rpow_atTop he).eventually_ge_atTop (C * (2 : ℝ) ^ e)
  filter_upwards [eventually_ge_atTop (1 : ℝ),hBig] with x hx hBig
  intro N hNx T B b hT hb q hq
  obtain ⟨hI,_,_,hN,_,_⟩ := typeii_actual_level_data hT hq
  have hc : 0 < q.common := hI.2.1
  have hn : q.common ≤ q.t * q.common * q.first :=
    (Nat.le_mul_of_pos_left _ hI.1).trans (Nat.le_mul_of_pos_right _ hI.2.2.1)
  have hcR : (q.common : ℝ) ≤ 2 * x := (by exact_mod_cast hn :
    (q.common : ℝ) ≤ (↑(q.t * q.common * q.first : ℕ) : ℝ)).trans
    (hN.trans (mul_le_mul_of_nonneg_left hNx (by norm_num)))
  have hx₀ := zero_lt_one.trans_le hx
  calc
    _ ≤ (rho q.common : ℝ) := typeii_actual_level_coeff_bound hT b hb hq
    _ ≤ (q.common.divisors.card : ℝ) := by exact_mod_cast rho_le_divisor_count q.common
    _ ≤ C * (q.common : ℝ) ^ e := hDiv q.common hc
    _ ≤ C * (2 * x) ^ e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcR he.le) hC.le
    _ = (C * (2 : ℝ) ^ e) * x ^ e := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le,mul_assoc]
    _ ≤ x ^ e * x ^ e := mul_le_mul_of_nonneg_right hBig (Real.rpow_nonneg hx₀.le _)
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; unfold e; ring

private theorem typeii_offdiag_centered_level_sum (T : Finset ℕ) (B : ℕ) {N : ℝ}
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) (b : ℕ → ℂ) (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2) (h₁C : Continuous w₁) (h₂C : Continuous w₂) (hψC : Continuous ψ)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V)
    (u : TypeIILeftLevel → ℤ)
    (hu : ∀ q ∈ typeIIActualLevels T B, (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1) :
    4 * typeIIRawOffDiagonal T B b ψ w₁ w₂ M U V -
      typeIIActualHaarProjection T B b ψ M (fun z => w₁ (z / U)) (fun z => w₂ (z / V)) =
      ∑ q ∈ typeIIActualLevels T B, typeIIActualLevelCoeff b q *
        typeIIPhysicalCenteredLevel w₁ w₂ ψ M U V q (u q) := by
  rw [typeii_raw_offdiag_levels T B (fun n hn => (hT n hn).1) b ψ w₁ w₂ hM]
  unfold typeIIActualHaarProjection
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hQ,_,_,_,_,hcop⟩ := typeii_actual_level_data hT hq
  have ht : 0 < q.t := hQ.1
  have ha : 0 < q.common := hQ.2.1
  have hd : 0 < q.auxiliary := hQ.2.2.2.2.1
  rw [typeii_physical_offdiagonal_level_reindex w₁ w₂ ψ h₁ h₂ hψ hM hU hUV q ht ha hd hcop (u q) (hu q hq),
    ← typeii_physical_haar_rows_identification w₁ w₂ ψ h₁ h₂ hψ h₁C h₂C hψC hM hU hUV q ht ha hd]
  unfold typeIIPhysicalCenteredLevel typeIILevelHaarCoeff
  ring

end

noncomputable section
open Filter Finset MeasureTheory Set LpfBaselineAux LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private theorem typeii_actual_level_reciprocal (N : ℕ) (A : Finset TypeIILeftLevel)
    (hA : ∀ q ∈ A, typeIIReferenceIndexBound N (typeIILeftReferenceIndex q)) :
    (∑ q ∈ A, (1 : ℝ) / (leftReferenceLevel q : ℝ)) ≤
      (1 + Real.log (((2 * N) ^ 4 : ℕ) : ℝ)) ^ (5 : ℕ) := by
  let K := (2 * N) ^ (4 : ℕ)
  let S := Finset.Icc 1 K
  let T := S ×ˢ (S ×ˢ (S ×ˢ (S ×ˢ S)))
  let w (i : TypeIIReferenceIndex) : ℝ := (1 / (i.1 : ℝ)) *
    (1 / (i.2.1 : ℝ)) * (1 / (i.2.2.1 : ℝ)) * (1 / (i.2.2.2.1 : ℝ)) * (1 / (i.2.2.2.2 : ℝ))
  have hBox : A.image typeIILeftReferenceIndex ⊆ T := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    let j := typeIILeftReferenceIndex q
    have hj := hA q hq
    have hBase := typeII_reference_base_level_bound hj
    have hK : typeIIReferenceBaseLevel j ≤ K := hBase.2.1.trans (by
      unfold K
      have h₂ : 1 ≤ 2 * N :=
        (Nat.mul_pos (Nat.mul_pos hj.1 hj.2.1) hj.2.2.1).trans_le hj.2.2.2.2.2.1
      exact pow_le_pow_right₀ h₂ (by decide))
    have hDiv := typeII_reference_base_level_divisor_box hj
    have hS (d : ℕ) (hd : d ∈ (typeIIReferenceBaseLevel j).divisors) : d ∈ S :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hBase.1 (Nat.dvd_of_mem_divisors hd)).trans hK⟩
    change j ∈ T
    simp only [typeIIReferenceDivisorBox,Finset.mem_product] at hDiv
    exact Finset.mem_product.mpr ⟨hS _ hDiv.1,Finset.mem_product.mpr ⟨hS _ hDiv.2.1,
      Finset.mem_product.mpr ⟨hS _ hDiv.2.2.1,Finset.mem_product.mpr ⟨hS _ hDiv.2.2.2.1,hS _ hDiv.2.2.2.2⟩⟩⟩⟩
  have hPoint (q : TypeIILeftLevel) (hq : q ∈ A) :
      (1 : ℝ) / (leftReferenceLevel q : ℝ) ≤ w (typeIILeftReferenceIndex q) := by
    have hI := hA q hq
    have ht : (1 : ℝ) ≤ q.t := by exact_mod_cast hI.1
    have hA₀ : (0 : ℝ) < q.common := by exact_mod_cast hI.2.1
    have hB₀ : (0 : ℝ) < q.first := by exact_mod_cast hI.2.2.1
    have hC₀ : (0 : ℝ) < q.second := by exact_mod_cast hI.2.2.2.1
    have hD₀ : (0 : ℝ) < q.auxiliary := by exact_mod_cast hI.2.2.2.2.1
    let P := (q.t : ℝ) * q.common * q.first * q.second * q.auxiliary
    have hP : 0 < P := by unfold P; positivity
    have hL : (leftReferenceLevel q : ℝ) = (q.t : ℝ) * P := by
      unfold leftReferenceLevel leftLevelScale P
      push_cast
      ring
    have h := mul_le_mul_of_nonneg_right ht hP.le
    rw [one_mul,← hL] at h
    calc
      _ ≤ 1 / P := one_div_le_one_div_of_le hP h
      _ = _ := by
        unfold P w typeIILeftReferenceIndex
        dsimp only
        field_simp [(zero_lt_one.trans_le ht).ne',hA₀.ne',hB₀.ne',hC₀.ne',hD₀.ne'] <;> ring
  have hSum : (∑ i ∈ T, w i) = (∑ n ∈ S, (1 : ℝ) / n) ^ (5 : ℕ) := by
    unfold T w
    simp only [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  calc
    _ ≤ ∑ q ∈ A, w (typeIILeftReferenceIndex q) := Finset.sum_le_sum hPoint
    _ = ∑ i ∈ A.image typeIILeftReferenceIndex, w i :=
      (Finset.sum_image typeii_left_reference_index_injective.injOn).symm
    _ ≤ ∑ i ∈ T, w i := Finset.sum_le_sum_of_subset_of_nonneg hBox (fun i _ _ => by unfold w; positivity)
    _ = _ := hSum
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
      (harmonic_real_sum_le K) _

set_option maxHeartbeats 2000000 in
private theorem typeii_actual_haar_power (w : 𝓢(ℝ, ℂ)) (hw : ∀ z, (w z).im = 0)
    (ψ : ℝ → ℂ) {A ν : ℝ} (hA : 0 ≤ A) (hψ : ∀ t ∈ Icc (1 : ℝ) 2, ‖ψ t‖ ≤ A) (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N Y : ℝ} (hM : 0 < M) (hN : 1 ≤ N) (hNx : N ≤ x)
      (hx : 0 < x) (hXY : x ≤ Y) (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
      (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1),
      let F := referencePhysicalWindow w hx (hx.trans_le hXY)
      ‖typeIIActualHaarProjection T B b ψ M F F‖ ≤ C * x ^ (1 + ν / 8) := by
  let e := ν / 512
  have he : 0 < e := by unfold e; positivity
  obtain ⟨D,hD,hDiv⟩ := divisor_count_le_rpow he
  let H := 2 * A * (4 * schwartzFourierInverseSquareConstant w + 2 * SchwartzMap.seminorm ℂ 0 0 w) *
    ∫ z : ℝ, ‖w z‖
  have hH : 0 ≤ H := by unfold H schwartzFourierInverseSquareConstant; positivity
  let R := 1 + 4 * (4 : ℝ) ^ e / e
  let C := 32 * H * D * (4 : ℝ) ^ (4 * e) * R ^ 5
  have hC : 0 ≤ C := by unfold C R; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),typeii_actual_level_coeff_small hν] with x hx hCoeff
  intro M N Y hM hN hNx hx₀ hXY T B b hT hb F
  let J := typeIIActualLevels T B
  let K := (2 * ⌈N⌉₊) ^ (4 : ℕ)
  have hI (q : TypeIILeftLevel) (hq : q ∈ J) := (typeii_actual_level_data hT hq).1
  have hCeil : (⌈N⌉₊ : ℝ) ≤ 2 * x := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N from zero_le_one.trans hN)
    linarith only [h,hNx,hx]
  have hQK (q : TypeIILeftLevel) (hq : q ∈ J) : 0 < leftReferenceLevel q ∧ leftReferenceLevel q ≤ K := by
    rw [typeii_left_reference_level_eq]
    exact (typeII_reference_base_level_bound (hI q hq)).2.2
  have hKr : (K : ℝ) ≤ (4 * x) ^ (4 : ℕ) := by
    unfold K
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hCeil]) _
  have hLog : 1 + Real.log (K : ℝ) ≤ R * x ^ e := by
    have hK : 0 < K := by
      unfold K
      have h' : 0 < ⌈N⌉₊ := by exact_mod_cast (zero_lt_one.trans_le (hN.trans (Nat.le_ceil N)))
      exact pow_pos (Nat.mul_pos (by decide) h') _
    have hLn := Real.log_le_log (by exact_mod_cast hK) hKr
    rw [Real.log_pow,Nat.cast_ofNat] at hLn
    have hp := Real.log_le_rpow_div (show 0 ≤ 4 * x by positivity) he
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx₀.le] at hp
    have hX := Real.one_le_rpow hx he.le
    unfold R
    calc
      _ ≤ 1 + 4 * ((4 : ℝ) ^ e * x ^ e / e) := by linarith only [hLn,hp]
      _ ≤ _ := by
        rw [add_mul, one_mul]
        refine (add_le_add hX ?_)
        exact le_of_eq (by ring)
  have hWeight (q : TypeIILeftLevel) (hq : q ∈ J) : ‖typeIILevelHaarCoeff q‖ ≤
      (32 * D * (4 : ℝ) ^ (4 * e) * x ^ (4 * e)) / (leftReferenceLevel q : ℝ) := by
    let k := leftReferenceLevel q
    have hk := (hQK q hq).1
    letI : NeZero k := ⟨hk.ne'⟩
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
    have hV := gamma0_frame_covolume_real_lower k
    have hV₀ := (div_pos hk₀ (by norm_num : (0 : ℝ) < 32)).trans_le hV
    have hRoot : ((quadraticRoots k).card : ℝ) ≤ D * (4 : ℝ) ^ (4 * e) * x ^ (4 * e) := by
      have hρ' := (show (rho k : ℝ) ≤ (k.divisors.card : ℝ) by exact_mod_cast rho_le_divisor_count k).trans
        (hDiv k hk)
      change ((quadraticRoots k).card : ℝ) ≤ D * (k : ℝ) ^ e at hρ'
      refine hρ'.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk₀.le
        ((show (k : ℝ) ≤ (K : ℝ) by exact_mod_cast (hQK q hq).2).trans hKr) he.le) hD.le).trans_eq ?_)
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ 4 * x),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx₀.le]
      push_cast
      ring
    unfold typeIILevelHaarCoeff
    rw [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hV₀.le]
    exact ((div_le_div_of_nonneg_right hRoot hV₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (div_pos hk₀ (by norm_num)) hV)).trans_eq
      (by field_simp [hk₀.ne'] <;> ring)
  have hPoint (q : TypeIILeftLevel) (hq : q ∈ J) :
      ‖typeIIPhysicalHaarCorrelation F F ψ (leftReferenceLongScale M q) (leftLevelScale q : ℝ)‖ ≤ H * x := by
    have hScale : 0 < leftLevelScale q := Nat.mul_pos (Nat.mul_pos (hI q hq).2.2.2.2.1 (hI q hq).2.1)
      (pow_pos (hI q hq).1 _)
    exact (typeii_reference_haar_correlation_le w hw ψ hx₀ hXY (left_reference_long_scale_pos hM q)
      (by exact_mod_cast hScale) hA hψ).trans_eq (by unfold H; ring)
  let D' := 32 * H * D * (4 : ℝ) ^ (4 * e) * (x ^ (ν / 256) * x ^ (4 * e) * x)
  have hD' : 0 ≤ D' := by unfold D'; positivity
  let P (q : TypeIILeftLevel) := typeIIActualLevelCoeff b q * typeIILevelHaarCoeff q *
    typeIIPhysicalHaarCorrelation F F ψ (leftReferenceLongScale M q) (leftLevelScale q : ℝ)
  change ‖∑ q ∈ J, P q‖ ≤ _
  have hTerm (q : TypeIILeftLevel) (hq : q ∈ J) : ‖P q‖ ≤ D' * (leftReferenceLevel q : ℝ)⁻¹ := by
    unfold P
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (hCoeff hNx T B b hT hb q hq) (hWeight q hq) (norm_nonneg _) (by positivity))
      (hPoint q hq) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold D'
    ring
  refine (norm_sum_le J P).trans ((Finset.sum_le_sum hTerm).trans ?_)
  · rw [← Finset.mul_sum]
    have hReciprocal := typeii_actual_level_reciprocal ⌈N⌉₊ J hI
    simp only [one_div] at hReciprocal
    refine (mul_le_mul_of_nonneg_left hReciprocal hD').trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hLog 5) hD').trans ?_
    · exact add_nonneg zero_le_one (Real.log_natCast_nonneg _)
    rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le]
    have hExp : ν / 256 + 4 * e + 1 + e * 5 ≤ 1 + ν / 8 := by unfold e; linarith only [hν]
    calc
      _ = C * x ^ (ν / 256 + 4 * e + 1 + e * 5) := by
        unfold D' C
        simp only [Real.rpow_add hx₀,Real.rpow_one,Nat.cast_ofNat]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hExp) hC

end

noncomputable section
open Finset Set LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ComplexConjugate SchwartzMap

private abbrev TypeIIPhysicalIndex := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

private def typeIIPhysicalIndices (T : Finset ℕ) (B : ℕ) (M : ℝ) : Finset TypeIIPhysicalIndex :=
  (Finset.Icc 1 B).sigma fun t => (Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊).sigma fun m =>
    (typeIIAllRightCoprime T B t m).sigma fun _ => typeIIAllRightCoprime T B t m

private def typeIIDiagonalRoot (i : TypeIIPhysicalIndex) (l : ℤ) : Prop :=
  let t := i.1
  let m := i.2.1
  let n := i.2.2.1
  let n' := i.2.2.2
  (((m * t ^ 2 * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((m * t ^ 2 * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)

private def typeIIDiagonalIndex (i : TypeIIPhysicalIndex) : TypeIIReferenceIndex :=
  (i.1,i.2.1,i.2.2.1,i.2.2.2,1)

private theorem typeii_diagonal_index_injective : Function.Injective typeIIDiagonalIndex := by
  rintro ⟨t,⟨m,⟨n,n'⟩⟩⟩ ⟨u,⟨k,⟨s,s'⟩⟩⟩ h
  simp only [typeIIDiagonalIndex,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := h
  rfl

private def typeIIDiagonalCoeff (ψ : ℝ → ℝ) (M : ℝ) (b : ℕ → ℂ) (i : TypeIIReferenceIndex) : ℂ :=
  let t := i.1
  let m := i.2.1
  let n := i.2.2.1
  let n' := i.2.2.2.1
  (ψ ((m : ℝ) * t / M) : ℂ) * (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ))

private theorem typeii_diagonal_index_support {l : ℕ} {i : TypeIIPhysicalIndex}
    (h : typeIIDiagonalRoot i (l : ℤ)) :
    typeIIDiagonalIndex i ∈ typeIIReferenceDivisorBox (l ^ 2 + 1) := by
  rcases i with ⟨t,⟨m,⟨n,n'⟩⟩⟩
  change (((m * t ^ 2 * n : ℕ) : ℤ) ∣ (l : ℤ) ^ 2 + 1) ∧
    (((m * t ^ 2 * n' : ℕ) : ℤ) ∣ (l : ℤ) ^ 2 + 1) at h
  have h₁ : m * t ^ 2 * n ∣ l ^ 2 + 1 := by exact_mod_cast h.1
  have h₂ : m * t ^ 2 * n' ∣ l ^ 2 + 1 := by exact_mod_cast h.2
  have hT : t ∣ m * t ^ 2 * n := ⟨m * t * n,by ring⟩
  have hM : m ∣ m * t ^ 2 * n := ⟨t ^ 2 * n,by ring⟩
  have hI : n ∣ m * t ^ 2 * n := dvd_mul_left _ _
  have hJ : n' ∣ m * t ^ 2 * n' := dvd_mul_left _ _
  have hZ : l ^ 2 + 1 ≠ 0 := by positivity
  simp only [typeIIDiagonalIndex,typeIIReferenceDivisorBox,Finset.mem_product,Nat.mem_divisors]
  exact ⟨⟨hT.trans h₁,hZ⟩,⟨hM.trans h₁,hZ⟩,⟨hI.trans h₁,hZ⟩,⟨hJ.trans h₂,hZ⟩,⟨one_dvd _,hZ⟩⟩

private theorem typeii_diagonal_index_coeff_bound {T : Finset ℕ} {B l : ℕ} {i : TypeIIPhysicalIndex}
    {M A : ℝ} (ψ : ℝ → ℝ) (hψ : ∀ z, ‖ψ z‖ ≤ A)
    (b : ℕ → ℂ) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1) (hi : i ∈ typeIIPhysicalIndices T B M)
    (hRoot : typeIIDiagonalRoot i (l : ℤ)) :
    ‖typeIIDiagonalCoeff ψ M b (typeIIDiagonalIndex i)‖ ≤ A * ((l ^ 2 + 1 : ℕ).divisors.card : ℝ) := by
  rcases i with ⟨t,⟨m,⟨n,n'⟩⟩⟩
  obtain ⟨_,hi⟩ := Finset.mem_sigma.mp hi
  obtain ⟨_,hi⟩ := Finset.mem_sigma.mp hi
  obtain ⟨hn,hn'⟩ := Finset.mem_sigma.mp hi
  have hT₁ : n * t ∈ T := ((Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2).1
  have hT₂ : n' * t ∈ T := ((Finset.mem_filter.mp (Finset.mem_filter.mp hn').1).2).1
  have hDiv : n.gcd n' ∣ l ^ 2 + 1 := by
    have hD := typeii_diagonal_index_support hRoot
    simp only [typeIIDiagonalIndex,typeIIReferenceDivisorBox,Finset.mem_product,Nat.mem_divisors] at hD
    exact (Nat.gcd_dvd_left n n').trans hD.2.2.1.1
  have hρ : (rho (n.gcd n') : ℝ) ≤ ((l ^ 2 + 1 : ℕ).divisors.card : ℝ) := by
    exact_mod_cast (rho_le_divisor_count (n.gcd n')).trans
      (Finset.card_le_card (Nat.divisors_subset_of_dvd (by positivity) hDiv))
  unfold typeIIDiagonalCoeff
  dsimp only [typeIIDiagonalIndex]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_conj,Complex.norm_real]
  refine (mul_le_mul (hψ _) (mul_le_mul
    (mul_le_mul (hb _ hT₁) (hb _ hT₂) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
    hρ (Nat.cast_nonneg _) (by positivity)) (by positivity) ((norm_nonneg _).trans (hψ 0))).trans_eq ?_
  ring

set_option maxHeartbeats 2000000 in
private theorem typeii_actual_diagonal_power (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
      (T : Finset ℕ) (B : ℕ) (M : ℝ) (ψ : ℝ → ℝ) (hψ : ∀ z, ‖ψ z‖ ≤ A)
      (b : ℕ → ℂ) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1),
      let F := referencePhysicalWindow w (zero_lt_one.trans_le hX) ((zero_lt_one.trans_le hX).trans_le hXY)
      ‖typeIISmoothedPhysicalDiagonal T B ψ M b (Finset.Icc 0 ⌊2 * Y⌋) (fun l => F (l : ℝ))‖ ≤
        C * X ^ (1 + δ) := by
  obtain ⟨C,hC,hBound⟩ := typeii_actual_centered_diagonal_bound w hw hA hδ hδ'
  refine ⟨C,hC,?_⟩
  intro X Y hX hXY T B M ψ hψ b hb F
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let S := P.image Int.toNat
  let J := typeIIPhysicalIndices T B M
  let I (l : ℕ) := (J.filter (fun i => typeIIDiagonalRoot i (l : ℤ))).image typeIIDiagonalIndex
  let c := typeIIDiagonalCoeff ψ M b
  have hSupport (l : ℕ) (_ : l ∈ S) : I l ⊆ typeIIReferenceDivisorBox (l ^ 2 + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact typeii_diagonal_index_support (Finset.mem_filter.mp hp).2
  have hCoeff (l : ℕ) (_ : l ∈ S) (i : TypeIIReferenceIndex) (hi : i ∈ I l) :
      ‖c i‖ ≤ A * ((l ^ 2 + 1 : ℕ).divisors.card : ℝ) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact typeii_diagonal_index_coeff_bound ψ hψ b hb (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hToNat : Set.InjOn Int.toNat (↑P : Set ℤ) := by
    intro l hl l' hl' he
    exact (Int.toNat_of_nonneg (Finset.mem_Icc.mp hl).1).symm.trans
      ((congrArg Int.ofNat he).trans (Int.toNat_of_nonneg (Finset.mem_Icc.mp hl').1))
  have hSum : typeIISmoothedPhysicalDiagonal T B ψ M b P (fun l => F (l : ℝ)) =
      ∑ l ∈ S, ∑ i ∈ I l, c i * F (l : ℝ) * conj (F (l : ℝ)) := by
    let G (p : TypeIIPhysicalIndex) (l : ℤ) : ℂ :=
      c (typeIIDiagonalIndex p) * F (l : ℝ) * conj (F (l : ℝ))
    have hL : typeIISmoothedPhysicalDiagonal T B ψ M b P (fun l => F (l : ℝ)) =
        ∑ p ∈ J, ∑ l ∈ P.filter (fun l => typeIIDiagonalRoot p l), G p l := by
      unfold typeIISmoothedPhysicalDiagonal typeIIIntegerDiagonal J typeIIPhysicalIndices
      simp only [Finset.sum_sigma,Finset.mul_sum,typeIIDiagonalRoot]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
      refine Finset.sum_congr ?_ fun l _ => ?_
      · let pred (l : ℤ) := typeIIDiagonalRoot ⟨t, ⟨m, ⟨n, n'⟩⟩⟩ l
        let decidablePred (l : ℤ) : Decidable (pred l) := by
          change Decidable (((((m * t ^ 2 * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧
            (((m * t ^ 2 * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)))
          infer_instance
        exact @Finset.filter_congr_decidable ℤ P pred decidablePred (fun l => Classical.propDecidable (pred l))
      · dsimp only [G,c,typeIIDiagonalCoeff,typeIIDiagonalIndex]
        ring
    rw [hL]
    unfold S
    rw [Finset.sum_image hToNat]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.sum_filter]
    unfold I
    rw [Finset.sum_image typeii_diagonal_index_injective.injOn]
    have hl' : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (Finset.mem_Icc.mp hl).1
    have hl'' : (l.toNat : ℝ) = (l : ℝ) := by exact_mod_cast hl'
    simp only [G,hl',hl'']
  rw [hSum]
  exact hBound hX hXY S I (fun _ => c) hSupport hCoeff

end

noncomputable section
open Real

theorem typeII_centered_mixed_kernel_bound {ι : Type*} (I : Finset ι) (w L R : ι → ℝ) (F : ι → ℂ)
    {M N X U V θ A B C : ℝ} (hM : 0 < M) (hN : 0 < N) (hX : 0 < X)
    (hU : X ≤ U) (hV : X ≤ V) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : ∀ i, 0 ≤ w i) (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    (hF : ∀ i ∈ I, ‖F i‖ ≤ C * Real.sqrt U * (1 + U * V / (M * N ^ 2 * (1 + N ^ 2))) ^ θ *
      (Real.sqrt (L i) * Real.sqrt (R i)))
    (hSumL : ∑ i ∈ I, w i * L i ≤ A * (V / M * N ^ 2))
    (hSumR : ∑ i ∈ I, w i * R i ≤ B * N ^ 2) :
    (X ^ 2 / (U * V)) * (∑ i ∈ I, w i * ‖F i‖) ≤
      (C * Real.sqrt A * Real.sqrt B) * ((X * N ^ 2 / Real.sqrt M) *
        (1 + X ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ θ) := by
  have hU₀ : 0 < U := hX.trans_le hU
  have hV₀ : 0 < V := hX.trans_le hV
  let Q := M * N ^ 2 * (1 + N ^ 2)
  have hQ : 0 < Q := by unfold Q; positivity
  let H (u v : ℝ) := (1 + u * v / Q) ^ θ
  have hUV : 0 < U * V := mul_pos hU₀ hV₀
  have hS := sum_norm_centered_kernels_of_level_energies I w L R F
    (show 0 ≤ C * Real.sqrt U * H U V by unfold H; positivity) hw hL hR hF hSumL hSumR
  have hTerm : Real.sqrt (A * (V / M * N ^ 2)) * Real.sqrt (B * N ^ 2) =
      (Real.sqrt A * Real.sqrt B) * ((Real.sqrt V / Real.sqrt M) * N ^ 2) := by
    rw [Real.sqrt_mul hA, Real.sqrt_mul (div_nonneg hV₀.le hM.le), Real.sqrt_div hV₀.le,
      Real.sqrt_mul hB, Real.sqrt_sq hN.le]
    ring
  rw [hTerm] at hS
  have hGeom := typeII_mixed_reference_profile_le hX hU hV hQ hθ hθ₁
  change (X ^ 2 / Real.sqrt (U * V)) * H U V ≤ X * (1 + X ^ 2 / Q) ^ θ at hGeom
  let K := C * Real.sqrt A * Real.sqrt B * (N ^ 2 / Real.sqrt M)
  have hK : 0 ≤ K := by unfold K; positivity
  have hIdentity : (X ^ 2 / (U * V)) *
      (C * Real.sqrt U * H U V * ((Real.sqrt A * Real.sqrt B) * ((Real.sqrt V / Real.sqrt M) * N ^ 2))) =
      K * ((X ^ 2 / Real.sqrt (U * V)) * H U V) := by
    have hp : Real.sqrt (U * V) ≠ 0 := (Real.sqrt_pos.mpr hUV).ne'
    have hs : Real.sqrt (U * V) ^ 2 = U * V := Real.sq_sqrt hUV.le
    have hQuot : X ^ 2 * (Real.sqrt U * Real.sqrt V) / (U * V) = X ^ 2 / Real.sqrt (U * V) := by
      rw [← Real.sqrt_mul hU₀.le]
      apply (div_eq_div_iff hUV.ne' hp).mpr
      calc
        _ = X ^ 2 * Real.sqrt (U * V) ^ 2 := by ring
        _ = _ := by rw [hs]
    unfold K
    calc
      _ = K * (X ^ 2 * (Real.sqrt U * Real.sqrt V) / (U * V) * H U V) := by ring
      _ = _ := by rw [hQuot]
  change (X ^ 2 / (U * V)) * (∑ i ∈ I, w i * ‖F i‖) ≤ _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := hIdentity
    _ ≤ K * (X * (1 + X ^ 2 / Q) ^ θ) := mul_le_mul_of_nonneg_left hGeom hK
    _ = _ := by unfold K Q; ring

theorem typeII_spectral_off_diagonal_second_moment {M N X θ : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hX : 0 ≤ X) (hθ : 0 ≤ θ) :
    Real.sqrt (M * ((X * N ^ 2 / Real.sqrt M) * (1 + X ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ θ)) ≤
      M ^ (1 / 4 : ℝ) * N * X ^ (1 / 2 : ℝ) * (1 + X / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ θ := by
  let W := Real.sqrt M * N ^ 2
  have hW : 0 < W := by unfold W; positivity
  have hW₂ : W ^ 2 = M * N ^ 4 := by
    unfold W
    rw [mul_pow, Real.sq_sqrt hM.le, ← pow_mul]
  have hDen : W ^ 2 ≤ M * N ^ 2 * (1 + N ^ 2) := by
    rw [hW₂]
    nlinarith only [show 0 ≤ M * N ^ 2 by positivity]
  have hSq : 1 + X ^ 2 / (M * N ^ 2 * (1 + N ^ 2)) ≤ (1 + X / W) ^ 2 := by
    have hD := div_le_div_of_nonneg_left (sq_nonneg X) (sq_pos_of_pos hW) hDen
    rw [← div_pow] at hD
    nlinarith only [hD, div_nonneg hX hW.le, sq_nonneg (X / W)]
  have hAmp : Real.sqrt ((1 + X ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ θ) ≤ (1 + X / W) ^ θ := by
    calc
      _ ≤ Real.sqrt (((1 + X / W) ^ 2) ^ θ) :=
        Real.sqrt_le_sqrt (Real.rpow_le_rpow (by positivity) hSq hθ)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 + X / W),
          ← Real.rpow_mul (by positivity : 0 ≤ 1 + X / W)]
        congr 1
        norm_num <;> ring
  have hEq : M * (X * N ^ 2 / Real.sqrt M) = Real.sqrt M * (X * N ^ 2) := by
    rw [← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.mpr hM).ne').mpr
    calc
      _ = Real.sqrt M ^ 2 * (X * N ^ 2) := by rw [Real.sq_sqrt hM.le]
      _ = _ := by ring
  rw [← mul_assoc, hEq, Real.sqrt_mul (by positivity : 0 ≤ Real.sqrt M * (X * N ^ 2)),
    Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul hX, Real.sqrt_sq hN.le]
  have hFourth : Real.sqrt (Real.sqrt M) = M ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le]
    norm_num
  rw [hFourth]
  have hW' : W = M ^ (1 / 2 : ℝ) * N ^ 2 := by unfold W; rw [Real.sqrt_eq_rpow]
  rw [hW'] at hAmp
  exact (mul_le_mul_of_nonneg_left hAmp (by positivity)).trans_eq (by rw [Real.sqrt_eq_rpow]; ring)

end

noncomputable section

private theorem typeii_mixed_profile_from_uniform_power {ι : Type*} (I : Finset ι) (w L R : ι → ℝ) (F : ι → ℂ)
    {x M N U V ν A B C : ℝ} (hx : 2 ≤ x) (hν : 0 < ν) (hM : 0 < M) (hN : 1 ≤ N) (hNx : N ≤ x)
    (hxU : x ≤ U) (hMU : M ≤ U) (hUV : U ≤ V) (hVx : V ≤ x ^ (3 : ℕ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i) :
    let ε := ν / 256
    let K := 16 * x ^ (ν / 16)
    let Z₀ := 1 + U * V / (M * N ^ 2 * (1 + N ^ 2))
    let Z₁ := 1 + M * N ^ 2 / V
    let Z₂ := 1 + N ^ 2
    (∀ i ∈ I, ‖F i‖ ≤ C * Real.sqrt U * (1 + Real.log U) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ ε *
      (Real.sqrt (L i) * Real.sqrt (R i))) →
    (∑ i ∈ I, w i * L i) ≤ A * x ^ (2 * ε) * K ^ 2 * (V / M * N ^ 2) →
    (∑ i ∈ I, w i * R i) ≤ B * x ^ (2 * ε) * N ^ 2 →
    (x ^ 2 / (U * V)) * (∑ i ∈ I, w i * ‖F i‖) ≤
      (16 * (1 + 384 / ν) * C * Real.sqrt A * Real.sqrt B) * x ^ (ν / 8) *
        ((x * N ^ 2 / Real.sqrt M) * (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)) := by
  intro ε K Z₀ Z₁ Z₂ hF hSumL hSumR
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hU := hx₁.trans hxU
  have hN₀ := zero_lt_one.trans_le hN
  have hV := hx₀.trans_le (hxU.trans hUV)
  have hLog : 0 ≤ 1 + Real.log U := by linarith only [Real.log_nonneg hU]
  have hK : 0 ≤ K := by unfold K; positivity
  let k := C * (1 + Real.log U) * (Z₁ * Z₂) ^ ε
  let a := A * x ^ (2 * ε) * K ^ 2
  let b := B * x ^ (2 * ε)
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg hC hLog) (Real.rpow_nonneg (by unfold Z₁ Z₂; positivity) _)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hPoint (i : ι) (hi : i ∈ I) : ‖F i‖ ≤ k * Real.sqrt U * Z₀ ^ (1 / 4 : ℝ) *
      (Real.sqrt (L i) * Real.sqrt (R i)) := (hF i hi).trans_eq (by unfold k; ring)
  have h := typeII_centered_mixed_kernel_bound I w L R F hM hN₀ hx₀ hxU (hxU.trans hUV)
    (show 0 ≤ (1 / 4 : ℝ) by norm_num) (by norm_num) ha hb hk hw hL hR hPoint hSumL hSumR
  have hPower (u : ℝ) : Real.sqrt (x ^ (2 * u)) = x ^ u := by
    rw [show 2 * u = u + u by ring, Real.rpow_add hx₀, ← pow_two, Real.sqrt_sq (Real.rpow_nonneg hx₀.le _)]
  have ha' : Real.sqrt a = Real.sqrt A * x ^ ε * K := by
    unfold a
    rw [Real.sqrt_mul (mul_nonneg hA (Real.rpow_nonneg hx₀.le _)),Real.sqrt_mul hA,hPower,Real.sqrt_sq hK]
  have hb' : Real.sqrt b = Real.sqrt B * x ^ ε := by unfold b; rw [Real.sqrt_mul hB,hPower]
  have hAux := typeii_mixed_logarithmic_power hx hν hU (hUV.trans hVx) hN hNx hM hMU hUV hVx
  let R₀ := (x * N ^ 2 / Real.sqrt M) * (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)
  have hR₀ : 0 ≤ R₀ := by unfold R₀; positivity
  have hCoeff : k * Real.sqrt a * Real.sqrt b ≤
      (16 * (1 + 384 / ν) * C * Real.sqrt A * Real.sqrt B) * x ^ (ν / 8) := by
    rw [ha',hb']
    calc
      _ = (C * Real.sqrt A * Real.sqrt B) * ((1 + Real.log U) * (Z₁ * Z₂) ^ ε * x ^ (2 * ε) * K) := by
        unfold k
        rw [show 2 * ε = ε + ε by ring,Real.rpow_add hx₀]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hAux (by positivity)).trans_eq (by ring)
  exact h.trans (mul_le_mul_of_nonneg_right hCoeff hR₀)

end

noncomputable section
open Filter

private theorem typeII_gcd_pair_card_bound (M N : ℕ) (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, 0 < p.1 ∧ p.1 ≤ 2 * N ∧ 0 < p.2 ∧ p.2 * p.1 ≤ 2 * M) :
    (T.card : ℝ) ≤ (2 * (M : ℝ)) * (1 + Real.log (2 * N : ℕ)) := by
  let I := Finset.Icc 1 (2 * N)
  let J (t : ℕ) := Finset.Icc 1 (2 * M / t)
  have hMap (p : ℕ × ℕ) (hp : p ∈ T) : p.1 ∈ I := by
    obtain ⟨ht, hNt, _, _⟩ := hT p hp
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt ht, hNt⟩
  have hF (t : ℕ) : ((T.filter (fun p => p.1 = t)).card : ℝ) ≤ (2 * (M : ℝ)) / t := by
    have hF' : (T.filter (fun p => p.1 = t)).card ≤ (J t).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨hpT, hp₁⟩ := Finset.mem_filter.mp hp
        obtain ⟨ht, _, hm, hMt⟩ := hT p hpT
        refine Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt hm, ?_⟩
        rw [← hp₁]
        exact (Nat.le_div_iff_mul_le ht).mpr hMt
      · intro p hp q hq h₂
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h₂
    have hJ : (J t).card = 2 * M / t := by simp [J, Nat.card_Icc]
    rw [hJ] at hF'
    exact (show ((T.filter (fun p => p.1 = t)).card : ℝ) ≤ ((2 * M / t : ℕ) : ℝ) by
      exact_mod_cast hF').trans (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_div_le (α := ℝ) (m := 2 * M) (n := t)))
  have hCollect := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := I) hMap
  rw [hCollect, Nat.cast_sum]
  calc
    _ ≤ ∑ t ∈ I, (2 * (M : ℝ)) / t := Finset.sum_le_sum fun t _ => hF t
    _ = (2 * (M : ℝ)) * ∑ t ∈ I, 1 / (t : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_real_sum_le (2 * N)) (by positivity)

theorem typeII_left_root_moment_le {η : ℝ} (hη : 0 < η)
    (ρ : ℕ → ℝ) (hρ : ∀ δ : ℝ, 0 < δ → ∃ C > 0, ∀ q > 0, ρ q ≤ C * (q : ℝ) ^ δ) :
    ∃ C > 0, ∀ {X : ℝ} (hX : 1 ≤ X) (M N : ℕ) (hM : (M : ℝ) ≤ X) (hN : (N : ℝ) ≤ X)
      (T : Finset (ℕ × ℕ))
      (hT : ∀ p ∈ T, 0 < p.1 ∧ p.1 ≤ 2 * N ∧ 0 < p.2 ∧ p.2 * p.1 ≤ 2 * M)
      (a : ℕ → ℂ) {A : ℝ} (hA : ∀ p ∈ T, ‖a (p.2 * p.1)‖ ≤ A) (hA₀ : 0 ≤ A),
      ∑ p ∈ T, ρ (p.2 * p.1 ^ 2) * ‖a (p.2 * p.1)‖ ^ 2 ≤ C * (M : ℝ) * X ^ η * A ^ 2 := by
  let δ := η / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D, hD, hR⟩ := hρ δ hδ
  let U := D * (4 : ℝ) ^ δ
  let V := 1 + (2 : ℝ) ^ δ / δ
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨2 * U * V, by positivity, ?_⟩
  intro X hX M N hM hN T hT a A hA hA₀
  have hX₀ := zero_lt_one.trans_le hX
  have hR' (p : ℕ × ℕ) (hp : p ∈ T) : ρ (p.2 * p.1 ^ 2) ≤ U * X ^ (2 * δ) := by
    obtain ⟨ht, hNt, hm, hMt⟩ := hT p hp
    have htCast : (p.1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hNt
    have hMtCast : ((p.2 * p.1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hMt
    have ht' : (p.1 : ℝ) ≤ 2 * X := htCast.trans (mul_le_mul_of_nonneg_left hN (by norm_num))
    have hMt' : ((p.2 * p.1 : ℕ) : ℝ) ≤ 2 * X := hMtCast.trans (mul_le_mul_of_nonneg_left hM (by norm_num))
    have hQ : ((p.2 * p.1 ^ 2 : ℕ) : ℝ) ≤ 4 * X ^ 2 := by
      rw [pow_two, ← mul_assoc, Nat.cast_mul]
      exact (mul_le_mul hMt' ht' (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    calc
      _ ≤ D * ((p.2 * p.1 ^ 2 : ℕ) : ℝ) ^ δ := hR _ (mul_pos hm (pow_pos ht _))
      _ ≤ D * (4 * X ^ 2) ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ hδ.le) hD.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg X), ← Real.rpow_natCast X 2,
          ← Real.rpow_mul hX₀.le]
        push_cast
        unfold U
        ring
  have hLog : 1 + Real.log (2 * N : ℕ) ≤ V * X ^ δ := by
    cases N with
    | zero =>
      have hXp : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
      have hVp : 1 ≤ V := by unfold V; exact le_add_of_nonneg_right (by positivity)
      simpa only [mul_zero, Nat.cast_zero, Real.log_zero, add_zero] using
        one_le_mul_of_one_le_of_one_le hVp hXp
    | succ N =>
      have hPos : (0 : ℝ) < (2 * (N + 1) : ℕ) := by positivity
      have hScale : ((2 * (N + 1) : ℕ) : ℝ) ≤ 2 * X := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hN (by norm_num)
      calc
        _ ≤ 1 + Real.log (2 * X) := add_le_add le_rfl (Real.log_le_log hPos hScale)
        _ ≤ 1 + (2 * X) ^ δ / δ := add_le_add le_rfl (Real.log_le_rpow_div (by positivity) hδ)
        _ = 1 + ((2 : ℝ) ^ δ / δ) * X ^ δ := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX₀.le]
          ring
        _ ≤ _ := by
          unfold V
          rw [add_mul, one_mul]
          exact add_le_add (Real.one_le_rpow hX hδ.le) le_rfl
  have hCard := (typeII_gcd_pair_card_bound M N T hT).trans
    (mul_le_mul_of_nonneg_left hLog (by positivity))
  have hWeight : 0 ≤ (U * X ^ (2 * δ)) * A ^ 2 := by positivity
  calc
    _ ≤ ∑ _p ∈ T, (U * X ^ (2 * δ)) * A ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul (hR' p hp) (pow_le_pow_left₀ (norm_nonneg _) (hA p hp) _) (sq_nonneg _) (by positivity)
    _ = (T.card : ℝ) * ((U * X ^ (2 * δ)) * A ^ 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (M : ℝ) * (V * X ^ δ)) * ((U * X ^ (2 * δ)) * A ^ 2) :=
      mul_le_mul_of_nonneg_right hCard hWeight
    _ = (2 * U * V * (M : ℝ) * A ^ 2) * X ^ (δ + 2 * δ) := by rw [Real.rpow_add hX₀]; ring
    _ ≤ (2 * U * V * (M : ℝ) * A ^ 2) * X ^ η :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by unfold δ; linarith only [hη])) (by positivity)
    _ = _ := by ring

end

noncomputable section
open Real

theorem typeII_bound_of_second_moment_split {M N X θ η A B C₁ C₂ C₃ C₄ L R : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hX : 0 < X) (hθ : 0 ≤ θ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hR₀ : 0 ≤ R)
    (z diag Haar off : ℂ)
    (hCS : ‖z‖ ≤ Real.sqrt L * Real.sqrt R)
    (hL : L ≤ (C₁ * X ^ η * A ^ 2) * M)
    (hR : (R : ℂ) = diag + Haar + off)
    (hDiag : ‖diag‖ ≤ (C₂ * X ^ η * B ^ 2) * X)
    (hHaar : ‖Haar‖ ≤ (C₃ * X ^ η * B ^ 2) * X)
    (hOff : ‖off‖ ≤ (C₄ * X ^ η * B ^ 2) *
      ((X * N ^ 2 / Real.sqrt M) * (1 + X ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ θ)) :
    ‖z‖ ≤ ((Real.sqrt C₁ * (Real.sqrt (C₂ + C₃) + Real.sqrt C₄)) * A * B * X ^ η) *
      (M ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) +
        M ^ (1 / 4 : ℝ) * N * X ^ (1 / 2 : ℝ) * (1 + X / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ θ) := by
  let t : ℝ := X ^ η
  let U := (X * N ^ 2 / Real.sqrt M) * (1 + X ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ θ
  let K := (C₂ + C₃) * X + C₄ * U
  let L₀ := C₁ * t * A ^ 2
  let R₀ := t * B ^ 2
  have ht : 0 ≤ t := Real.rpow_nonneg hX.le _
  have hU : 0 ≤ U := by unfold U; positivity
  have hL₀ : 0 ≤ L₀ := by unfold L₀; positivity
  have hR₀' : 0 ≤ R₀ := by unfold R₀; positivity
  have hR' : R ≤ R₀ * K := by
    have hNorm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR₀]
    rw [hR] at hNorm
    calc
      _ = ‖diag + Haar + off‖ := hNorm.symm
      _ ≤ (‖diag‖ + ‖Haar‖) + ‖off‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add hDiag hHaar) hOff).trans_eq (by
        change (C₂ * t * B ^ 2) * X + (C₃ * t * B ^ 2) * X + (C₄ * t * B ^ 2) * U = R₀ * K
        unfold R₀ K
        ring)
  have hBound : ‖z‖ ≤ Real.sqrt (L₀ * M) * Real.sqrt (R₀ * K) :=
    hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hR') (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  have hFact : Real.sqrt (L₀ * M) * Real.sqrt (R₀ * K) =
      (Real.sqrt C₁ * A * B * t) * Real.sqrt (M * K) := by
    rw [Real.sqrt_mul hL₀, Real.sqrt_mul hR₀']
    have hLeft : Real.sqrt L₀ = Real.sqrt C₁ * Real.sqrt t * A := by
      unfold L₀
      rw [Real.sqrt_mul (mul_nonneg hC₁ ht), Real.sqrt_mul hC₁, Real.sqrt_sq hA]
    have hRight : Real.sqrt R₀ = Real.sqrt t * B := by
      unfold R₀
      rw [Real.sqrt_mul ht, Real.sqrt_sq hB]
    rw [hLeft, hRight]
    calc
      _ = (Real.sqrt C₁ * A * B) * Real.sqrt t ^ 2 * (Real.sqrt M * Real.sqrt K) := by ring
      _ = _ := by rw [Real.sq_sqrt ht, Real.sqrt_mul hM.le]
  rw [hFact] at hBound
  have hK : Real.sqrt (M * K) ≤
      Real.sqrt (C₂ + C₃) * (M ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) +
        Real.sqrt C₄ * (M ^ (1 / 4 : ℝ) * N * X ^ (1 / 2 : ℝ) *
          (1 + X / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ θ) := by
    unfold K
    rw [mul_add, show M * ((C₂ + C₃) * X) = (C₂ + C₃) * (M * X) by ring,
      show M * (C₄ * U) = C₄ * (M * U) by ring]
    have hSub (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
      apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))).mpr
      nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv, mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
    refine (hSub ((C₂ + C₃) * (M * X)) (C₄ * (M * U)) (by positivity) (by positivity)).trans ?_
    rw [Real.sqrt_mul (add_nonneg hC₂ hC₃), Real.sqrt_mul hC₄,
      Real.sqrt_mul hM.le, Real.sqrt_eq_rpow M, Real.sqrt_eq_rpow X]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (typeII_spectral_off_diagonal_second_moment hM hN hX.le hθ)
        (Real.sqrt_nonneg C₄))
  refine hBound.trans ((mul_le_mul_of_nonneg_left hK (by positivity)).trans ?_)
  have hLscale : 0 ≤ M ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by positivity
  have hRscale : 0 ≤ M ^ (1 / 4 : ℝ) * N * X ^ (1 / 2 : ℝ) *
      (1 + X / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ θ := by positivity
  have hCombine {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      a * c + b * d ≤ (a + b) * (c + d) := by
    nlinarith only [mul_nonneg ha hd, mul_nonneg hb hc]
  exact (mul_le_mul_of_nonneg_left
    (hCombine (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hLscale hRscale)
    (by positivity : 0 ≤ Real.sqrt C₁ * A * B * t)).trans_eq (by unfold t; ring)

end

noncomputable section
open Filter
open scoped Topology

theorem typeII_source_profile_with_reference_loss {X M N ν C : ℝ}
    (hX : 1 < X) (hM : 0 < M) (hN : 1 ≤ N) (hMN : N ≤ M) (hν : 0 < ν) (hC : 0 ≤ C)
    (hl : Real.log (M * N) / Real.log X - 1 + ν ≤ Real.log N / Real.log X)
    (hu : Real.log N / Real.log X ≤
      (2 - Real.log (M * N) / Real.log X) / 3 - 2 * ν / 3) :
    C * X ^ (ν / 8) * (M ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) +
      M ^ (1 / 4 : ℝ) * N * X ^ (1 / 2 : ℝ) * (1 + X / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ)) ≤
      (C * (1 + (2 : ℝ) ^ (1 / 4 : ℝ))) * X ^ (1 - ν / 8) := by
  let α := Real.log (M * N) / Real.log X
  let β := Real.log N / Real.log X
  have hX₀ := zero_lt_one.trans hX
  have hN₀ := zero_lt_one.trans_le hN
  have hLog := Real.log_pos hX
  have hNRep : X ^ β = N := by
    unfold β
    rw [Real.rpow_def_of_pos hX₀, mul_comm (Real.log X), div_mul_cancel₀ _ hLog.ne', Real.exp_log hN₀]
  have hAB : α - β = Real.log M / Real.log X := by
    unfold α β
    rw [Real.log_mul hM.ne' hN₀.ne', add_div, add_sub_cancel_right]
  have hMRep : X ^ (α - β) = M := by
    rw [hAB, Real.rpow_def_of_pos hX₀, mul_comm (Real.log X), div_mul_cancel₀ _ hLog.ne', Real.exp_log hM]
  have hβ : 0 ≤ β := div_nonneg (Real.log_nonneg hN) hLog.le
  have hAB₀ : 0 ≤ α - β := by rw [hAB]; exact div_nonneg (Real.log_nonneg (hN.trans hMN)) hLog.le
  have h₁ : α - 1 + 2 * (ν / 2) ≤ β := by change α - 1 + ν ≤ β at hl; linarith only [hl]
  have h₂ : β ≤ (2 - α) / 3 - 4 * (ν / 2) / 3 := by
    change β ≤ (2 - α) / 3 - 2 * ν / 3 at hu
    linarith only [hu]
  have hS := LpfBaselineAux.typeII_spectral_profiles_le hX.le hβ hAB₀
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by positivity : 0 ≤ ν / 2) h₁ h₂
  dsimp only at hS
  rw [hMRep, hNRep, show 1 - (1 - 2 * (1 / 4 : ℝ)) * (ν / 2) = 1 - ν / 4 by ring] at hS
  refine (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ C * X ^ (ν / 8))).trans_eq ?_
  rw [show C * X ^ (ν / 8) * ((1 + (2 : ℝ) ^ (1 / 4 : ℝ)) * X ^ (1 - ν / 4)) =
    (C * (1 + (2 : ℝ) ^ (1 / 4 : ℝ))) * (X ^ (ν / 8) * X ^ (1 - ν / 4)) by ring,
    ← Real.rpow_add hX₀]
  congr 2
  ring

end

noncomputable section
open Filter Finset MeasureTheory Set LpfBaselineRootPhases
open scoped Classical SchwartzMap Topology MatrixGroups ContDiff

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 3800000 in
private theorem typeii_actual_mixed_physical_centered_bound (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N U V : ℝ},
      1 ≤ M → 1 ≤ N → N ≤ x → x ≤ U → M ≤ U → U ≤ V → V ≤ x ^ (3 : ℕ) →
      V ≤ (16 * x ^ (ν / 16)) * M * N → V ≤ M * N ^ 2 →
      ∀ (A : Finset TypeIILeftLevel) (u : TypeIILeftLevel → ℤ) (a : TypeIILeftLevel → ℂ),
      (∀ q ∈ A, typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q) ∧
        ((q.t * q.common * q.first : ℕ) : ℝ) ≤ 2 * N ∧ ((q.t * q.common * q.second : ℕ) : ℝ) ≤ 2 * N ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 ∧ ‖a q‖ ≤ x ^ (ν / 256)) →
      (x ^ 2 / (U * V)) * (∑ q ∈ A, ‖a q‖ * ‖typeIIPhysicalCenteredLevel w₁ w₂ ψ M U V q (u q)‖) ≤
        C * x ^ (ν / 8) * ((x * N ^ 2 / Real.sqrt M) *
          (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)) := by
  let ε := ν / 256
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hKernel⟩ := typeii_centered_physical_window_le w₁ w₂ h₁ h₂ hψC hψ hε
  obtain ⟨L,hL,hLeft⟩ := typeii_actual_left_reference_dyadic_power hε
  obtain ⟨R,hR,hRight⟩ := typeii_actual_right_reference_power hε
  refine ⟨16 * (1 + 384 / ν) * C * Real.sqrt L * Real.sqrt R, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),hLeft] with x hx hLeft
  intro M N U V hM hN hNx hxU hMU hUV hVx hVK hVN A u a hA
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hU := hx₁.trans hxU
  have hU₀ := zero_lt_one.trans_le hU
  have hM₀ := zero_lt_one.trans_le hM
  have hV := hU₀.trans_le hUV
  let K := 16 * x ^ (ν / 16)
  let Z₀ := 1 + U * V / (M * N ^ 2 * (1 + N ^ 2))
  let Z₁ := 1 + M * N ^ 2 / V
  let Z₂ := 1 + N ^ 2
  obtain ⟨hZ₀,hZ₁,hZ₂,hProd,_⟩ := typeii_mixed_auxiliary_scales hx hM₀ hN hMU hUV hVx hNx
  have hK : 1 ≤ K := by
    have h := Real.one_le_rpow hx₁ (show 0 ≤ ν / 16 by positivity)
    unfold K
    linarith only [h]
  let T := typeIIPhysicalLevelShifts M V
  let L' (q : TypeIILeftLevel) := finitePointReferenceEnergy (leftReferenceLevel q) Z₁ (T q)
    (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
      (left_reference_long_scale_pos hM₀ q) hU₀ (leftReferenceShift q (u q) v)) (fun _ => 1)
  let R' (q : TypeIILeftLevel) := finitePointReferenceEnergy (leftReferenceLevel q) Z₂ (quadraticRoots (leftReferenceLevel q))
    (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)
  let F (q : TypeIILeftLevel) := typeIIPhysicalCenteredLevel w₁ w₂ ψ M U V q (u q)
  have hL' (q) : 0 ≤ L' q := finite_point_reference_energy_nonnegative _ hZ₁ _ _ _
  have hR' (q) : 0 ≤ R' q := finite_point_reference_energy_nonnegative _ hZ₂ _ _ _
  have hPoint (q : TypeIILeftLevel) (hq : q ∈ A) : ‖F q‖ ≤ C * Real.sqrt U * (1 + Real.log U) *
      Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ ε * (Real.sqrt (L' q) * Real.sqrt (R' q)) := by
    have hLevel : 0 < leftReferenceLevel q := (typeii_left_reference_level_eq q).symm ▸
      (typeII_reference_base_level_bound (hA q hq).1).2.2.1
    letI : NeZero (leftReferenceLevel q) := ⟨hLevel.ne'⟩
    let M' := leftReferenceLongScale M q
    let hM' : 0 < M' := left_reference_long_scale_pos hM₀ q
    let v₁ := leftReferenceShift q (u q)
    let v₂ := typeIIPhysicalLevelShiftSlope q
    let S' := typeIIPhysicalLevelCofactors M'
    let Z' := fun v : ℤ => typeIIPhysicalLevelRootBox M' U (v₁ v)
    have hS' : ∀ m ∈ S', 0 < m := fun m hm => zero_lt_one.trans_le (Finset.mem_Icc.mp hm).1
    have hBox : ∀ v ∈ T q, ∀ m : ℕ, 0 < m → ∀ z : ℤ, (m ∉ S' ∨ z ∉ Z' v) →
        ψ ((m : ℝ) / M') = 0 ∨ w₁ (((z + v₁ v * (m : ℤ) : ℤ) : ℝ) / U) = 0 :=
      fun v _ => (typeII_physical_first_window_box w₁ ψ h₁ hψ hM' hU₀ (v₁ v)).2
    exact hKernel (leftReferenceLevel q) hM' hU hUV hZ₀ hZ₁ hZ₂ hProd (T q) S' hS' Z' v₁ v₂ hBox
  have hLeft' := hLeft hM hN hMU hUV hNx hVx hK hVK hVN A T u (fun q hq => by
    obtain ⟨hI,hq₁,hq₂,hcop,hInv,_⟩ := hA q hq
    obtain ⟨ht,hn,_,_,_,_⟩ := hI
    exact ⟨(hA q hq).1,hq₁,hq₂,hcop,hInv,fun v hv => typeii_physical_level_shifts_mem hM₀ hV.le ht hn hv⟩)
  have hRight' := hRight x N hN hNx A (fun q hq => (hA q hq).1)
  have hWeight (E : TypeIILeftLevel → ℝ) (hE : ∀ q, 0 ≤ E q) :
      (∑ q ∈ A, ‖a q‖ * E q) ≤ x ^ ε * ∑ q ∈ A, E q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hA q hq).2.2.2.2.2 (hE q)
  have hEl : (∑ q ∈ A, ‖a q‖ * L' q) ≤ L * x ^ (2 * ε) * K ^ 2 * (V / M * N ^ 2) := by
    refine (hWeight L' hL').trans ((mul_le_mul_of_nonneg_left hLeft' (Real.rpow_nonneg hx₀.le ε)).trans_eq ?_)
    rw [show 2 * ε = ε + ε by ring,Real.rpow_add hx₀]
    ring
  have hEr : (∑ q ∈ A, ‖a q‖ * R' q) ≤ R * x ^ (2 * ε) * N ^ 2 := by
    refine (hWeight R' hR').trans ((mul_le_mul_of_nonneg_left hRight' (Real.rpow_nonneg hx₀.le ε)).trans_eq ?_)
    rw [show 2 * ε = ε + ε by ring,Real.rpow_add hx₀]
    ring
  exact typeii_mixed_profile_from_uniform_power A (fun q => ‖a q‖) L' R' F hx hν hM₀ hN hNx
    hxU hMU hUV hVx hL.le hR.le hC (fun q => norm_nonneg _) hL' hR' hPoint hEl hEr

end

noncomputable section
open Filter Finset MeasureTheory Set LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ContDiff MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 2200000 in
private theorem typeii_mixed_offdiag_error_power (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N U V : ℝ},
      1 ≤ M → 1 ≤ N → N ≤ x → x ≤ U → M ≤ U → U ≤ V → V ≤ x ^ (3 : ℕ) →
      V ≤ (16 * x ^ (ν / 16)) * M * N → V ≤ M * N ^ 2 →
      ∀ (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ),
        (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) → (∀ n ∈ T, ‖b n‖ ≤ 1) →
      (x ^ 2 / (U * V)) * ‖4 * typeIIRawOffDiagonal T B b ψ w₁ w₂ M U V -
        typeIIActualHaarProjection T B b ψ M (fun z => w₁ (z / U)) (fun z => w₂ (z / V))‖ ≤
      C * x ^ (ν / 8) * ((x * N ^ 2 / Real.sqrt M) *
        (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := typeii_actual_mixed_physical_centered_bound w₁ w₂ h₁ h₂ hψC hψ hν
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hBound,typeii_actual_level_coeff_small hν] with x hx hBound hCoeff
  intro M N U V hM hN hNx hXU hMU hUV hVx hVK hVN T B b hT hb
  let A := typeIIActualLevels T B
  have hInv (q : TypeIILeftLevel) (hq : q ∈ A) :
      ∃ r : ℤ, (q.second : ℤ) ∣ (q.first : ℤ) * r - 1 :=
    typeii_actual_inverse_exists (typeii_actual_level_data hT hq).2.2.2.2.2
  let u (q : TypeIILeftLevel) := if hq : q ∈ A then (hInv q hq).choose else 0
  have hu (q : TypeIILeftLevel) (hq : q ∈ A) : (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 := by
    simpa only [u,dif_pos hq] using (hInv q hq).choose_spec
  have hM' := zero_lt_one.trans_le hM
  have hU := zero_lt_one.trans_le (hx.trans hXU)
  rw [typeii_offdiag_centered_level_sum T B hT b w₁ w₂ ψ h₁ h₂ hψ w₁.continuous w₂.continuous
    hψC.continuous hM' hU hUV u hu]
  have hScale : 0 ≤ x ^ 2 / (U * V) := div_nonneg (sq_nonneg x) (mul_nonneg hU.le (hU.le.trans hUV))
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hScale).trans ?_
  simp only [norm_mul]
  refine hBound hM hN hNx hXU hMU hUV hVx hVK hVN A u (typeIIActualLevelCoeff b) (fun q hq => ?_)
  obtain ⟨hI,_,_,hL,hR,hCop⟩ := typeii_actual_level_data hT hq
  exact ⟨hI,hL,hR,hCop.isCoprime,hu q hq,hCoeff hNx T B b hT hb q hq⟩

end

noncomputable section
open Filter Finset MeasureTheory Set LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ContDiff MatrixGroups SchwartzMap Topology

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

private def typeIIOffProfile (x M N : ℝ) : ℝ :=
  (x * N ^ 2 / Real.sqrt M) * (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)

private theorem typeii_actual_haar_difference (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
    (F G ψ : ℝ → ℂ) (c : ℂ) {M N D : ℝ} (hM : 0 < M)
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) (hF : Continuous F) (hG : Continuous G)
    (hψ : Continuous ψ) (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    let H (z : ℝ) := F z - c * G z
    typeIIActualHaarProjection T B b ψ M H H =
      typeIIActualHaarProjection T B b ψ M F F - 2 * c * typeIIActualHaarProjection T B b ψ M F G +
        c ^ 2 * typeIIActualHaarProjection T B b ψ M G G := by
  intro H
  unfold typeIIActualHaarProjection
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have h := (typeii_actual_level_data hT hq).1
  have hs : 0 < leftLevelScale q := Nat.mul_pos (Nat.mul_pos h.2.2.2.2.1 h.2.1) (pow_pos h.1 _)
  rw [typeii_haar_correlation_difference F G ψ c (left_reference_long_scale_pos hM q) (by exact_mod_cast hs)
    hF hG hψ hFs hGs hψs]
  ring

private theorem typeii_scaled_window_support (w : ℝ → ℂ) (hw : Function.support w ⊆ Icc 1 2)
    {U Y : ℝ} (hU : 0 < U) (hUY : U ≤ Y) :
    Function.support (fun z : ℝ => w (z / U)) ⊆ Icc 0 (2 * Y) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := hw hz
  exact ⟨hU.le.trans ((one_le_div hU).mp h₁),
    ((div_le_iff₀ hU).mp h₂).trans (mul_le_mul_of_nonneg_left hUY (by norm_num))⟩

set_option maxHeartbeats 4500000 in
private theorem typeii_smoothed_second_moment_power (w : 𝓢(ℝ, ℂ))
    (hwr : ∀ z, (w z).im = 0) (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2)
    (ψ : ℝ → ℝ) (hψC : ContDiff ℝ ∞ ψ) (hψs : Function.support ψ ⊆ Icc 1 2)
    {A ν : ℝ} (hA : 0 ≤ A) (hψ : ∀ z, ‖ψ z‖ ≤ A) (hν : 0 < ν) (hν' : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N Y : ℝ},
      1 ≤ M → 1 ≤ N → N ≤ x → M ≤ x → x ≤ Y → Y ≤ x ^ (3 : ℕ) →
      Y ≤ (16 * x ^ (ν / 16)) * M * N → Y ≤ M * N ^ 2 →
      ∀ (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ),
        (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) → (∀ n ∈ T, ‖b n‖ ≤ 1) →
      ∀ hx : 0 < x, ∀ hXY : x ≤ Y,
        let F := referencePhysicalWindow w hx (hx.trans_le hXY)
        (typeIISmoothPhysicalMoment T B ψ M b (Finset.Icc 0 ⌊2 * Y⌋) (fun l => F (l : ℝ))).re ≤
          C * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by
  let Ψ (z : ℝ) := (ψ z : ℂ)
  have hΨs : Function.support Ψ ⊆ Icc 1 2 := by
    intro z hz
    exact hψs (fun h => hz (by simp only [Ψ,h,Complex.ofReal_zero]))
  have hΨC : ContDiff ℝ ∞ Ψ := Complex.ofRealCLM.contDiff.comp hψC
  have hΨ (z : ℝ) (_ : z ∈ Icc (1 : ℝ) 2) : ‖Ψ z‖ ≤ A := by simpa only [Ψ,Complex.norm_real] using hψ z
  obtain ⟨K,hK,hOff⟩ := typeii_mixed_offdiag_error_power w w hws hws hΨC hΨs hν
  obtain ⟨D,hD,hDiag⟩ := typeii_actual_diagonal_power w hws hA (by positivity : 0 < ν / 8)
    (by linarith only [hν'] : ν / 8 ≤ 1)
  obtain ⟨L,hL,hHaar⟩ := typeii_actual_haar_power w hwr Ψ hA hΨ hν
  refine ⟨D + L + K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hOff,hHaar] with x hx hOff hHaar
  intro M N Y hM hN hNx hMx hXY hYx hVK hVN T B b hT hb hx₀ hXY' F
  let Y₀ := hx₀.trans_le hXY
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let c := x / Y
  let Sz (U : ℝ) (z : ℝ) := w (z / U)
  let Raw (U V : ℝ) := typeIIRawOffDiagonal T B b Ψ w w M U V
  let Haar (U V : ℝ) := typeIIActualHaarProjection T B b Ψ M (Sz U) (Sz V)
  let Err (U V : ℝ) := 4 * Raw U V - Haar U V
  let R := K * x ^ (ν / 8) * typeIIOffProfile x M N
  have hc : 0 ≤ c := div_nonneg hx₀.le Y₀.le
  have hR : 0 ≤ R := by unfold R typeIIOffProfile; positivity
  have hD₁ := hDiag hx hXY T B M ψ hψ b hb
  have hL₁ := hHaar (zero_lt_one.trans_le hM) hN hNx hx₀ hXY T B b hT hb
  have hE₁ := hOff hM hN hNx le_rfl hMx le_rfl (hXY.trans hYx) (hXY.trans hVK) (hXY.trans hVN) T B b hT hb
  have hE₂ := hOff hM hN hNx le_rfl hMx hXY hYx hVK hVN T B b hT hb
  have hE₃ := hOff hM hN hNx hXY (hMx.trans hXY) le_rfl hYx hVK hVN T B b hT hb
  have he₁ : ‖Err x x‖ ≤ R := by
    simpa only [Err,Raw,Haar,Sz,R,typeIIOffProfile,pow_two,div_self (mul_ne_zero hx₀.ne' hx₀.ne'),one_mul] using hE₁
  have he₂ : c * ‖Err x Y‖ ≤ R := by
    have he : x ^ 2 / (x * Y) = c := by unfold c; field_simp [hx₀.ne',Y₀.ne'] <;> ring
    simpa only [Err,Raw,Haar,Sz,R,typeIIOffProfile,he] using hE₂
  have he₃ : c ^ 2 * ‖Err Y Y‖ ≤ R := by
    have hc₂ : c ^ 2 = x ^ 2 / (Y * Y) := by dsimp [c]; rw [div_pow, pow_two Y]
    rw [hc₂]
    exact hE₃
  have hF (z : ℝ) : F z = Sz x z - (c : ℂ) * Sz Y z :=
    reference_physical_window_apply w hx₀ (hx₀.trans_le hXY') z
  have hHR := congrArg Complex.re (typeii_actual_haar_difference T B b (Sz x) (Sz Y) Ψ (c : ℂ)
    (zero_lt_one.trans_le hM) hT (w.continuous.comp (continuous_id.div_const x))
    (w.continuous.comp (continuous_id.div_const Y)) hΨC.continuous
    (typeii_scaled_window_support w hws hx₀ hXY) (typeii_scaled_window_support w hws Y₀ le_rfl) hΨs)
  have hC₂ : ((2 : ℂ) * (c : ℂ)) = ((2 * c : ℝ) : ℂ) := by push_cast; rfl
  have hFfun : (fun z : ℝ => Sz x z - (c : ℂ) * Sz Y z) = (fun z => F z) := funext fun z => (hF z).symm
  simp only [hFfun,hC₂,← Complex.ofReal_pow,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hHR
  have hOffR := typeii_smoothed_offdiag_difference_re T B ψ M b P (fun l => Sz x l) (fun l => Sz Y l) c
  have hFR (l : ℤ) : Sz x l - (c : ℂ) * Sz Y l = F l := (hF l).symm
  simp only [hFR] at hOffR
  rw [typeii_smoothed_offdiag_eq_raw T B ψ M b w w hws hws hwr hx₀ hx₀ hXY hXY,
    typeii_smoothed_offdiag_eq_raw T B ψ M b w w hws hws hwr hx₀ Y₀ hXY le_rfl,
    typeii_smoothed_offdiag_eq_raw T B ψ M b w w hws hws hwr Y₀ Y₀ le_rfl le_rfl] at hOffR
  have hWin (U V : ℝ) : (Err U V).re = 4 * (Raw U V).re - (Haar U V).re := by
    have hre : (4 : ℂ).re = 4 := by norm_num
    have him : (4 : ℂ).im = 0 := by norm_num
    simp only [Err, Complex.sub_re, Complex.mul_re, hre, him, zero_mul, sub_zero]
  have hExx : (Err x x).re ≤ R := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans he₁)
  have hExy : -(c * (Err x Y).re) ≤ R := by
    have h : -(Err x Y).re ≤ ‖Err x Y‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    simpa only [mul_neg] using (mul_le_mul_of_nonneg_left h hc).trans he₂
  have hEyy : c ^ 2 * (Err Y Y).re ≤ R :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (sq_nonneg c)).trans he₃
  have hX : 0 ≤ typeIIOffProfile x M N := by unfold typeIIOffProfile; positivity
  have hHaarRe := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hL₁)
  have hDiagRe := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hD₁)
  rw [typeii_smoothed_physical_moment_split,Complex.add_re]
  have hE := (show (typeIISmoothedPhysicalOffDiagonal T B ψ M b P (fun l => F l) (fun l => F l)).re ≤
      L * x ^ (1 + ν / 8) + R by
    simp only [hWin] at hExx hExy hEyy
    change _ = (Raw x x).re - 2 * c * (Raw x Y).re + c ^ 2 * (Raw Y Y).re at hOffR
    change _ = (Haar x x).re - 2 * c * (Haar x Y).re + c ^ 2 * (Haar Y Y).re at hHR
    nlinarith only [hOffR,hHR,hExx,hExy,hEyy,hHaarRe,
      mul_nonneg hL (Real.rpow_nonneg hx₀.le (1 + ν / 8))])
  refine (add_le_add hDiagRe hE).trans ?_
  rw [Real.rpow_add hx₀,Real.rpow_one]
  unfold R
  nlinarith only [mul_nonneg hD (mul_nonneg (Real.rpow_nonneg hx₀.le (ν / 8)) hX),
    mul_nonneg hL (mul_nonneg (Real.rpow_nonneg hx₀.le (ν / 8)) hX),
    mul_nonneg hK (mul_nonneg (Real.rpow_nonneg hx₀.le (ν / 8)) hx₀.le)]

end

noncomputable section
open Filter Finset Set LpfBaselineAux LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ContDiff SchwartzMap Topology

private theorem typeii_off_profile_rescale {x M N c : ℝ} (hx : 0 < x) (hM : 0 < M) (hN : 0 < N)
    (hc : 1 / 2 ≤ c) :
    typeIIOffProfile x (c * M) N ≤ 4 * typeIIOffProfile x M N := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc
  have hc' : 1 / 2 ≤ Real.sqrt c := by
    apply (Real.le_sqrt (by norm_num) hc₀.le).mpr
    linarith only [hc]
  have hS : Real.sqrt M / 2 ≤ Real.sqrt (c * M) := by
    rw [Real.sqrt_mul hc₀.le,div_eq_mul_inv,mul_comm (Real.sqrt M)]
    exact mul_le_mul_of_nonneg_right (by convert hc' using 1 <;> norm_num) (Real.sqrt_nonneg M)
  have h1 : x * N ^ 2 / Real.sqrt (c * M) ≤ 2 * (x * N ^ 2 / Real.sqrt M) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < Real.sqrt M / 2) hS).trans_eq ?_
    field_simp [(Real.sqrt_pos_of_pos hM).ne'] <;> ring
  let u := x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))
  let v := x ^ 2 / ((c * M) * N ^ 2 * (1 + N ^ 2))
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have h2 : v ≤ 2 * u := by
    unfold u v
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ M * N ^ 2 * (1 + N ^ 2) by positivity)
    calc
      _ ≤ x ^ 2 / ((1 / 2 : ℝ) * (M * N ^ 2 * (1 + N ^ 2))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (h.trans_eq (by ring))
      _ = _ := by field_simp [hM.ne',hN.ne',show 1 + N ^ 2 ≠ 0 by positivity] <;> ring
  have hPow : (1 + v) ^ (1 / 4 : ℝ) ≤ 2 * (1 + u) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (2 * (1 + u)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [h2]) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + u) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        have hTwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = _ := Real.rpow_one _
        exact mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg (by positivity) _)
  unfold typeIIOffProfile
  exact (mul_le_mul h1 hPow (Real.rpow_nonneg (by positivity : 0 ≤ 1 + v) _) (by positivity)).trans_eq (by ring)

private theorem typeii_actual_first_moment_power {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N : ℝ}, 1 ≤ N → N ≤ M → M ≤ x →
      ∀ (S T : Finset ℕ) (a : ℕ → ℂ),
        (∀ m ∈ S, (m : ℝ) ∈ Ioc M (2 * M)) →
        (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) →
        (∀ m ∈ S, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
      (∑ j ∈ typeIIGcdLeft (typeIIGcdSplit S T), (rho (j.2 * j.1 ^ 2) : ℝ) * ‖a (j.2 * j.1)‖ ^ 2) ≤
        C * x ^ (ν / 8) * M := by
  have hρ (δ : ℝ) (hδ : 0 < δ) : ∃ K > 0, ∀ q > 0, (rho q : ℝ) ≤ K * (q : ℝ) ^ δ := by
    obtain ⟨K,hK,hDiv⟩ := divisor_count_le_rpow hδ
    refine ⟨K + 1,by positivity,fun q hq => ?_⟩
    exact ((by exact_mod_cast rho_le_divisor_count q : (rho q : ℝ) ≤ (q.divisors.card : ℝ)).trans
      (hDiv q hq)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let e := ν / 128
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A,hA,hDiv⟩ := divisor_count_le_rpow he
  obtain ⟨C,hC,hCount⟩ := typeII_left_root_moment_le (by positivity : 0 < ν / 16) (fun n => (rho n : ℝ)) hρ
  let C₀ := C * 2 * (2 : ℝ) ^ (ν / 16)
  refine ⟨C₀,by unfold C₀; positivity,?_⟩
  have hBig := (tendsto_rpow_atTop (show 0 < 2 * e by positivity)).eventually_ge_atTop (A ^ 2 * (2 : ℝ) ^ (2 * e))
  filter_upwards [eventually_ge_atTop (1 : ℝ),hBig] with x hx hxA
  intro M N hN hNM hMx S T a hS hT ha
  let L := typeIIGcdLeft (typeIIGcdSplit S T)
  let B := ⌊2 * N⌋₊
  let U := ⌈M⌉₊
  let V := ⌈N⌉₊
  have hM := hN.trans hNM
  have hNx := hNM.trans hMx
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  have hx₀ := zero_lt_one.trans_le hx
  have hS' (m : ℕ) (hm : m ∈ S) : 0 < m := by exact_mod_cast hM₀.trans (hS m hm).1
  have hB (n : ℕ) (hn : n ∈ T) : n ≤ B := Nat.le_floor (hT n hn).2
  have hBC : B ≤ 2 * V := by
    have h : 2 * N ≤ ((2 * V : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil N) (by norm_num)
    simpa only [B,Nat.floor_natCast] using Nat.floor_mono h
  have hU : (U : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one hM₀.le).le.trans (by linarith only [hM])
  have hV : (V : ℝ) ≤ 2 * N := (Nat.ceil_lt_add_one hN₀.le).le.trans (by linarith only [hN])
  have hData (j : ℕ × ℕ) (hj : j ∈ L) :=
    typeii_gcd_left_level hS' (fun n hn => (hT n hn).1) hB hj
  have hLeft (j : ℕ × ℕ) (hj : j ∈ L) :
      0 < j.1 ∧ j.1 ≤ 2 * V ∧ 0 < j.2 ∧ j.2 * j.1 ≤ 2 * U := by
    obtain ⟨ht,htB,hm,hmS⟩ := hData j hj
    refine ⟨ht,htB.trans hBC,hm,?_⟩
    have hMul : 2 * M ≤ ((2 * U : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil M) (by norm_num)
    exact_mod_cast (hS _ hmS).2.trans hMul
  have hNorm (j : ℕ × ℕ) (hj : j ∈ L) : ‖a (j.2 * j.1)‖ ≤ x ^ (ν / 32) := by
    obtain ⟨ht,_,hm,hmS⟩ := hData j hj
    let n := j.2 * j.1
    have hn : 0 < n := Nat.mul_pos hm ht
    have hN' : (n : ℝ) ≤ 2 * x := (hS n hmS).2.trans (mul_le_mul_of_nonneg_left hMx (by norm_num))
    calc
      _ ≤ (n.divisors.card : ℝ) ^ 2 := ha n hmS
      _ ≤ (A * (2 * x) ^ e) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((hDiv n hn).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hN' he.le) hA.le)) _
      _ = (A ^ 2 * (2 : ℝ) ^ (2 * e)) * x ^ (2 * e) := by
        rw [mul_pow,← Real.rpow_mul_natCast (by positivity),Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le]
        push_cast
        ring
      _ ≤ x ^ (2 * e) * x ^ (2 * e) := mul_le_mul_of_nonneg_right hxA (Real.rpow_nonneg hx₀.le _)
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; unfold e; ring
  have h := hCount (show 1 ≤ 2 * x by linarith only [hx]) U V
    (hU.trans (by linarith only [hMx])) (hV.trans (by linarith only [hNx])) L hLeft a hNorm
    (Real.rpow_nonneg hx₀.le _)
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hC.le)
    (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le,← Real.rpow_mul_natCast hx₀.le]
  unfold C₀
  have heq : x ^ (ν / 16) * x ^ (ν / 32 * ↑(2 : ℕ)) = x ^ (ν / 8) := by
    rw [← Real.rpow_add hx₀]; congr 1; push_cast; ring
  rw [show C * (2 * M) * ((2 : ℝ) ^ (ν / 16) * x ^ (ν / 16)) * x ^ (ν / 32 * ↑(2 : ℕ)) =
    (C * 2 * (2 : ℝ) ^ (ν / 16)) * (x ^ (ν / 16) * x ^ (ν / 32 * ↑(2 : ℕ))) * M by ring,heq]

private theorem typeii_power_from_positive_moments {x M N ν C D L R : ℝ}
    (hx : 0 < x) (hM : 0 < M) (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (z : ℂ) (hCS : ‖z‖ ≤ Real.sqrt L * Real.sqrt R)
    (hL : L ≤ C * x ^ (ν / 8) * M)
    (hRight : R ≤ D * x ^ (ν / 8) * (x + typeIIOffProfile x M N)) :
    ‖z‖ ≤
      (Real.sqrt C * (Real.sqrt D + Real.sqrt D)) * x ^ (ν / 8) *
        (M ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) +
          M ^ (1 / 4 : ℝ) * N * x ^ (1 / 2 : ℝ) *
            (1 + x / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ)) := by
  let D₀ := min R (D * x ^ (ν / 8) * x)
  let E := R - D₀
  have hD₀ : 0 ≤ D₀ := le_min hR (by positivity)
  have hE : 0 ≤ E := sub_nonneg.mpr (min_le_left _ _)
  have hD₀' : D₀ ≤ D * x ^ (ν / 8) * x := min_le_right _ _
  have hE' : E ≤ D * x ^ (ν / 8) * typeIIOffProfile x M N := by
    unfold E D₀
    rcases le_total R (D * x ^ (ν / 8) * x) with h | h
    · rw [min_eq_left h,sub_self]
      unfold typeIIOffProfile
      positivity
    · rw [min_eq_right h]
      linarith only [hRight]
  have hSum : (R : ℂ) = (D₀ : ℂ) + (0 : ℂ) + (E : ℂ) := by
    simp only [add_zero,← Complex.ofReal_add]
    congr 1
    unfold E
    ring
  have h := typeII_bound_of_second_moment_split (θ := 1 / 4) (η := ν / 8) (A := 1) (B := 1)
    (C₁ := C) (C₂ := D) (C₃ := 0) (C₄ := D) hM hN hx (by norm_num)
    zero_le_one zero_le_one hC hD le_rfl hD hR z (D₀ : ℂ) 0 (E : ℂ) hCS
    (by simpa only [one_pow,mul_one] using hL) hSum
    (by simpa only [Complex.norm_real,Real.norm_of_nonneg hD₀,one_pow,mul_one] using hD₀')
    (by simp) (by simpa only [Complex.norm_real,Real.norm_of_nonneg hE,one_pow,mul_one,typeIIOffProfile] using hE')
  simpa only [add_zero,mul_one] using h

private theorem typeii_moment_profile_at_double {x M N : ℝ} (hx : 0 < x) (hM : 0 < M) (hN : 0 < N) :
    M ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) +
      M ^ (1 / 4 : ℝ) * N * x ^ (1 / 2 : ℝ) * (1 + x / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) ≤
    M ^ (1 / 2 : ℝ) * (2 * x) ^ (1 / 2 : ℝ) +
      M ^ (1 / 4 : ℝ) * N * (2 * x) ^ (1 / 2 : ℝ) *
        (1 + (2 * x) / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) := by
  have h : x ≤ 2 * x := by linarith only [hx]
  have hPow := Real.rpow_le_rpow hx.le h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine add_le_add (mul_le_mul_of_nonneg_left hPow (by positivity)) ?_
  have hLeft := mul_le_mul_of_nonneg_left hPow (show 0 ≤ M ^ (1 / 4 : ℝ) * N by positivity)
  have hRight : (1 + x / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) ≤
    (1 + (2 * x) / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (add_le_add (le_refl (1 : ℝ))
      (div_le_div_of_nonneg_right h (show 0 ≤ M ^ (1 / 2 : ℝ) * N ^ 2 by positivity))) (by norm_num)
  exact mul_le_mul hLeft hRight (by positivity) (by positivity)

end

noncomputable section
open Filter Finset MeasureTheory Set LpfBaselineAux LpfBaselineDensity LpfBaselineRootPhases
open scoped Classical ContDiff SchwartzMap Topology

private theorem typeii_cofactor_bump_norm_le_one (z : ℝ) : ‖typeIICofactorBump z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (typeii_cofactor_bump_properties.2.2.1 z)]
  unfold typeIICofactorBump
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (by norm_num)

set_option maxHeartbeats 4500000 in
private theorem typeii_actual_reference_rectangle_power (w : 𝓢(ℝ, ℂ))
    (hwr : ∀ z, (w z).im = 0) (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) {ν : ℝ}
    (hν : 0 < ν) (hν' : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ M N : ℝ, 1 ≤ N → N ≤ M → 2 * x ≤ M * N →
      let α := Real.log (M * N) / Real.log (2 * x)
      let β := Real.log N / Real.log (2 * x)
      α - 1 + ν ≤ β → β ≤ (2 - α) / 3 - 2 * ν / 3 →
      ∀ S T : Finset ℕ, (∀ m ∈ S, (m : ℝ) ∈ Ioc M (2 * M)) →
        (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ∈ Icc N (2 * N)) →
        ∀ a b : ℕ → ℂ, (∀ m ∈ S, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ n ∈ T, ‖b n‖ ≤ 1) →
          let Y := typeIIReferenceScale x M N ν
          ‖∑ m ∈ S, ∑ n ∈ T, a m * b n *
            (smoothedCount w x (m * n) - (x / Y : ℝ) * smoothedCount w Y (m * n))‖ ≤
            C * x ^ (1 - ν / 8) := by
  let ψ := typeIICofactorBump
  have hψs : Function.support ψ ⊆ Icc 1 2 := typeii_cofactor_bump_properties.2.1.trans Ioo_subset_Icc_self
  obtain ⟨C,hC,hLeft⟩ := typeii_actual_first_moment_power hν
  obtain ⟨D,hD,hRight⟩ := typeii_smoothed_second_moment_power w hwr hws ψ
    typeii_cofactor_bump_properties.1 hψs zero_le_one typeii_cofactor_bump_norm_le_one hν hν'
  obtain ⟨A,hA,hCover⟩ := typeii_actual_second_moment_smoothed_cover
  let K := 8 * A * D
  let U := Real.sqrt C * (Real.sqrt K + Real.sqrt K)
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨2 * U * (1 + (2 : ℝ) ^ (1 / 4 : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),typeii_smooth_reference_scales hν,hLeft,hRight] with x hx hScale hLeft hRight
  intro M N hN hNM hP α β hl hu S T hS hT a b ha hb Y
  have hx₀ := zero_lt_one.trans_le hx
  have hM := hN.trans hNM
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  obtain ⟨hNx,hXY,hYx,hSc⟩ := hScale hN hNM hP hl hu
  have hMx : M ≤ x := by simpa only [one_mul] using (hSc 1 (by norm_num)).2.1
  let P₀ : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let F := referencePhysicalWindow w hx₀ (hx₀.trans_le hXY)
  let G (l : ℤ) := F (l : ℝ)
  let B := ⌊2 * N⌋₊
  have hT' (n : ℕ) (hn : n ∈ T) : Squarefree n ∧ (n : ℝ) ≤ 2 * N := ⟨(hT n hn).1,(hT n hn).2.2⟩
  have hTB (n : ℕ) (hn : n ∈ T) : n ≤ B := Nat.le_floor (hT' n hn).2
  have hS' (m : ℕ) (hm : m ∈ S) : 0 < m := by exact_mod_cast hM₀.trans (hS m hm).1
  have hMoment := hCover hM₀ (fun m hm => ⟨(hS m hm).1.le,(hS m hm).2⟩)
    (fun n hn => (hT' n hn).1) hTB b P₀ G
  have hWindow (c : ℝ) (hc : c ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
      (typeIISmoothPhysicalMoment T B ψ (c * M) b P₀ G).re ≤
        4 * D * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by
    obtain ⟨hM',hMx',hYK',hYN'⟩ := hSc c hc
    have h1 := hRight hM' hN hNx hMx' hXY hYx hYK' hYN' T B b hT' hb hx₀ hXY
    have h2 := typeii_off_profile_rescale hx₀ hM₀ hN₀ ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans hc.1)
    refine h1.trans ?_
    calc
      _ ≤ D * x ^ (ν / 8) * (x + 4 * typeIIOffProfile x M N) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl x) h2) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hx₀.le (ν / 8))) hx₀.le]
  have hR : (typeIIPhysicalSecondMoment S T b P₀ G).re ≤
      K * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := hMoment.trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hWindow (3 / 4) (by norm_num))
      (hWindow (5 / 4) (by norm_num))) hA.le).trans_eq (by unfold K; ring))
  obtain ⟨hR₀,hCS⟩ := typeii_actual_root_second_moment S T hS' (fun n hn => (hT' n hn).1) B hTB a b P₀ G
  have hL := hLeft hN hNM hMx S T a hS hT' ha
  let z := ∑ m ∈ S, ∑ n ∈ T, a m * b n * typeIIPhysicalRootCount P₀ G (m * n)
  have hC₀ := typeii_power_from_positive_moments hx₀ hM₀ hN₀ hC (by unfold K; positivity) hR₀ z hCS hL hR
  have hDouble := typeii_moment_profile_at_double hx₀ hM₀ hN₀
  have hX : 1 < 2 * x := by linarith only [hx]
  have hPow : x ^ (ν / 8) ≤ (2 * x) ^ (ν / 8) :=
    Real.rpow_le_rpow hx₀.le (by linarith only [hx]) (by positivity)
  have hProfile := typeII_source_profile_with_reference_loss hX hM₀ hN hNM hν
    hU hl hu
  have hZ : ‖z‖ ≤ U * (1 + (2 : ℝ) ^ (1 / 4 : ℝ)) * (2 * x) ^ (1 - ν / 8) := by
    refine hC₀.trans ?_
    refine (mul_le_mul_of_nonneg_left hDouble (mul_nonneg hU (Real.rpow_nonneg hx₀.le (ν / 8)))).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hU) (by positivity)).trans hProfile
  have hXpow : (2 * x) ^ (1 - ν / 8) ≤ 2 * x ^ (1 - ν / 8) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le]
    have hTwo : (2 : ℝ) ^ (1 - ν / 8) ≤ 2 := calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hν])
      _ = _ := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hx₀.le _)
  have hId (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ T) :
      smoothedCount w x (m * n) - ((x / Y : ℝ) : ℂ) * smoothedCount w Y (m * n) =
        typeIIPhysicalRootCount P₀ G (m * n) := by
    letI : NeZero (m * n) := ⟨(Nat.mul_pos (hS' m hm) (Nat.pos_of_ne_zero (hT' n hn).1.ne_zero)).ne'⟩
    refine (typeii_reference_window_over_root_classes w hx₀ hXY hws (m * n)).trans ?_
    exact typeii_integer_sum_over_root_classes (m * n) P₀ G
  have hTot : (∑ m ∈ S, ∑ n ∈ T, a m * b n *
      (smoothedCount w x (m * n) - ((x / Y : ℝ) : ℂ) * smoothedCount w Y (m * n))) = z := by
    exact Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => congrArg (a m * b n * ·) (hId m hm n hn)))
  rw [hTot]
  exact hZ.trans ((mul_le_mul_of_nonneg_left hXpow (by positivity)).trans_eq (by ring))

end

noncomputable section
open Filter MeasureTheory Set LpfBaselineDensity LpfBaselineRootPhases
open scoped SchwartzMap Topology

set_option maxHeartbeats 1800000 in
private theorem quadratic_sieve_uniform_analytic_power
    {r ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (w : 𝓢(ℝ, ℂ)) (hwr : ∀ t, (w t).im = 0)
    (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    (∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      smoothRootTypeIDiscrepancy w x r P ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - ν / 16)) ∧
    (∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (realRootWindowError w x ((∫ t, (w t).re) * x) k : ℂ))
        x ν 1 (x ^ (1 - ν / 16))) := by
  obtain ⟨C,hC,hII⟩ := typeii_actual_reference_rectangle_power w hwr hws hν (hν'.trans (by norm_num))
  have hPositive : 0 < ν / 8 := div_pos hν (by norm_num)
  have hSmall : ν / 8 ≤ 1 := by linarith only [hν']
  have hSource := fundamental_typeii_source_of_reference_power (ν := ν) (d := ν / 8)
    w hwr hν hPositive hSmall hC hII
  have hHalf : ν / 8 / 2 = ν / 16 := by ring
  rw [hHalf] at hSource
  refine ⟨?_, hSource⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),uniform_typei_sieve_power hr hr₂ hν hν' w hws] with x hx hI
  intro P hP hP'
  exact (hI P hP hP').trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hν]))

end

end Conjectures.QuadraticPrimes.LpfBaselineMatrices

open Conjectures.QuadraticPrimes.LpfBaselineDensity Conjectures.QuadraticPrimes.LpfBaselineMatrices in
open scoped SchwartzMap Topology in
theorem Conjectures.QuadraticPrimes.lpfBaselineAnalyticAssembly
    (hNumeric : gridListSum 256 recursiveGridCellSaving = 152523463059783) :
    ∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 1323 < p ^ 1000 := by
  let r : ℝ := 5 / 4
  let ν : ℝ := 1 / 10 ^ 20
  have hr : 1 < r := by norm_num [r]
  have hr₂ : r ^ 2 ≤ 2 := by norm_num [r]
  have hν : 0 < ν := by norm_num [ν]
  apply endpoint_of_uniform_quadratic_sieve_power hr hr₂ hν (le_refl ν)
  · exact recursive_grid_logarithmic_blocks_eventually_lower hr hNumeric
  · intro w hw hSupp hI
    have hws := hSupp.trans Set.Ioc_subset_Icc_self
    have hν' : ν ≤ 1 / 100 := by norm_num [ν]
    exact ⟨ν / 16,by positivity,quadratic_sieve_uniform_analytic_power hr hr₂ hν hν' w (fun t => (hw t).1) hws⟩

namespace Conjectures.QuadraticPrimes.LpfBaselineDensity

/- Exact cell values for indices 0 through 85. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_0 : recursiveGridCellSaving 0 = 705670681976 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_1 : recursiveGridCellSaving 1 = 710167116270 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_2 : recursiveGridCellSaving 2 = 714597492093 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_3 : recursiveGridCellSaving 3 = 718943573863 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_4 : recursiveGridCellSaving 4 = 723212782332 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_5 : recursiveGridCellSaving 5 = 727407706731 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_6 : recursiveGridCellSaving 6 = 731527226144 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_7 : recursiveGridCellSaving 7 = 735570245395 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_8 : recursiveGridCellSaving 8 = 739535013481 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_9 : recursiveGridCellSaving 9 = 743413983746 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_10 : recursiveGridCellSaving 10 = 747207837240 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_11 : recursiveGridCellSaving 11 = 750945740498 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_12 : recursiveGridCellSaving 12 = 754637266305 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_13 : recursiveGridCellSaving 13 = 758158441235 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_14 : recursiveGridCellSaving 14 = 761692360914 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_15 : recursiveGridCellSaving 15 = 765067125858 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_16 : recursiveGridCellSaving 16 = 768434485284 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_17 : recursiveGridCellSaving 17 = 771760794744 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_18 : recursiveGridCellSaving 18 = 774835307775 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_19 : recursiveGridCellSaving 19 = 778005532847 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_20 : recursiveGridCellSaving 20 = 780951423161 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_21 : recursiveGridCellSaving 21 = 784059107973 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_22 : recursiveGridCellSaving 22 = 786871801476 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_23 : recursiveGridCellSaving 23 = 789592999949 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_24 : recursiveGridCellSaving 24 = 792348526962 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_25 : recursiveGridCellSaving 25 = 795024894605 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_26 : recursiveGridCellSaving 26 = 797487038529 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_27 : recursiveGridCellSaving 27 = 800058330213 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_28 : recursiveGridCellSaving 28 = 802328365901 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_29 : recursiveGridCellSaving 29 = 804653646656 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_30 : recursiveGridCellSaving 30 = 807050613133 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_31 : recursiveGridCellSaving 31 = 809036880443 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_32 : recursiveGridCellSaving 32 = 811108533848 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_33 : recursiveGridCellSaving 33 = 813272341593 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_34 : recursiveGridCellSaving 34 = 815158338399 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_35 : recursiveGridCellSaving 35 = 817037195443 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_36 : recursiveGridCellSaving 36 = 818827687150 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_37 : recursiveGridCellSaving 37 = 820251654946 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_38 : recursiveGridCellSaving 38 = 821990607619 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_39 : recursiveGridCellSaving 39 = 823634806450 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_40 : recursiveGridCellSaving 40 = 824852894658 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_41 : recursiveGridCellSaving 41 = 826319386855 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_42 : recursiveGridCellSaving 42 = 827455844423 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_43 : recursiveGridCellSaving 43 = 828628977958 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_44 : recursiveGridCellSaving 44 = 829843627285 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_45 : recursiveGridCellSaving 45 = 830821357691 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_46 : recursiveGridCellSaving 46 = 831734529462 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_47 : recursiveGridCellSaving 47 = 832642513707 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_48 : recursiveGridCellSaving 48 = 833045877932 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_49 : recursiveGridCellSaving 49 = 834115099326 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_50 : recursiveGridCellSaving 50 = 834772610333 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_51 : recursiveGridCellSaving 51 = 834863458109 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_52 : recursiveGridCellSaving 52 = 835451319631 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_53 : recursiveGridCellSaving 53 = 836200066711 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_54 : recursiveGridCellSaving 54 = 836143984429 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_55 : recursiveGridCellSaving 55 = 836135953622 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_56 : recursiveGridCellSaving 56 = 836400306965 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_57 : recursiveGridCellSaving 57 = 836558745183 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_58 : recursiveGridCellSaving 58 = 836426866613 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_59 : recursiveGridCellSaving 59 = 836570687295 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_60 : recursiveGridCellSaving 60 = 836648273467 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_61 : recursiveGridCellSaving 61 = 835540328727 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_62 : recursiveGridCellSaving 62 = 835248972436 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_63 : recursiveGridCellSaving 63 = 834677823071 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_64 : recursiveGridCellSaving 64 = 834104992284 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_65 : recursiveGridCellSaving 65 = 833908545146 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_66 : recursiveGridCellSaving 66 = 832828835662 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_67 : recursiveGridCellSaving 67 = 831832666118 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_68 : recursiveGridCellSaving 68 = 830912365016 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_69 : recursiveGridCellSaving 69 = 829925965447 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_70 : recursiveGridCellSaving 70 = 829322299107 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_71 : recursiveGridCellSaving 71 = 827700834320 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_72 : recursiveGridCellSaving 72 = 826665271237 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_73 : recursiveGridCellSaving 73 = 825231043972 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_74 : recursiveGridCellSaving 74 = 824038810705 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_75 : recursiveGridCellSaving 75 = 821917839636 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_76 : recursiveGridCellSaving 76 = 820221456298 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_77 : recursiveGridCellSaving 77 = 818943732525 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_78 : recursiveGridCellSaving 78 = 817264927748 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_79 : recursiveGridCellSaving 79 = 814685932226 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_80 : recursiveGridCellSaving 80 = 812532084227 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_81 : recursiveGridCellSaving 81 = 811134535130 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_82 : recursiveGridCellSaving 82 = 810011514771 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_83 : recursiveGridCellSaving 83 = 806320292713 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_84 : recursiveGridCellSaving 84 = 804582867104 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem recursive_grid_value_85 : recursiveGridCellSaving 85 = 802742109459 := by
  decide +kernel

end Conjectures.QuadraticPrimes.LpfBaselineDensity
