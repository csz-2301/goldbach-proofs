import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset MeasureTheory

namespace Conjectures.Goldbach.B22DensityExponents_aux

/-- The exponent in the fourth-moment character estimate for a fixed zero strip. -/
noncomputable def fourthMomentExponent (α β σ density : ℝ) : ℝ :=
  σ + (1 - σ) * α + β * (3 * density / 4 - 1 / 2)

theorem first_strip_bound {α β σ : ℝ} (hα : α ≤ 1/4 + 1/75)
    (hβlo : 1/3 ≤ β) (hβhi : β ≤ 1/2) (hσhi : σ ≤ 3/4) :
    fourthMomentExponent α β σ (3 * (1 - σ) / (2 - σ)) ≤ 959/1200 := by
  let D := 3 * (1 - σ) / (2 - σ)
  have hden : 0 < 2 - σ := by linarith
  have hα' : (1 - σ) * α ≤ (1 - σ) * (1/4 + 1/75) :=
    mul_le_mul_of_nonneg_left hα (by linarith)
  unfold fourthMomentExponent
  change σ + (1 - σ) * α + β * (3 * D / 4 - 1 / 2) ≤ _
  rcases le_or_gt σ (5/7 : ℝ) with hσ | hσ
  · have hDlo : 2/3 ≤ D := by
      dsimp only [D]
      apply (le_div_iff₀ hden).mpr
      linarith
    have hβ' : β * (3 * D / 4 - 1 / 2) ≤ (1/2 : ℝ) * (3 * D / 4 - 1 / 2) :=
      mul_le_mul_of_nonneg_right hβhi (by linarith)
    have hDhi : D ≤ 2/3 + (49/27 : ℝ) * (5/7 - σ) := by
      dsimp only [D]
      apply (div_le_iff₀ hden).mpr
      nlinarith only [sq_nonneg (5/7 - σ)]
    linarith only [hα', hβ', hDhi, hσ]
  · have hDhi : D ≤ 2/3 := by
      dsimp only [D]
      apply (div_le_iff₀ hden).mpr
      linarith
    have hβ' : β * (3 * D / 4 - 1 / 2) ≤ (1/3 : ℝ) * (3 * D / 4 - 1 / 2) :=
      mul_le_mul_of_nonpos_right hβlo (by linarith)
    have hD' : D ≤ 3/5 + (48/25 : ℝ) * (3/4 - σ) := by
      dsimp only [D]
      apply (div_le_iff₀ hden).mpr
      nlinarith only [sq_nonneg (3/4 - σ)]
    linarith only [hα', hβ', hD', hσhi]

theorem middle_strip_bound {α β σ : ℝ} (hα : α ≤ 1/4 + 1/75)
    (hβ : 1/3 ≤ β) (hσlo : 3/4 ≤ σ) (hσhi : σ ≤ 5/6) :
    fourthMomentExponent α β σ (3 * (1 - σ) / (3 * σ - 1)) ≤ 959/1200 := by
  let D := 3 * (1 - σ) / (3 * σ - 1)
  have hden : 0 < 3 * σ - 1 := by linarith
  have hα' : (1 - σ) * α ≤ (1 - σ) * (1/4 + 1/75) :=
    mul_le_mul_of_nonneg_left hα (by linarith)
  have hDhi : D ≤ 3/5 - (16/5 : ℝ) * (σ - 3/4) := by
    dsimp only [D]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hσlo) (sub_nonneg.mpr hσhi)]
  have hβ' : β * (3 * D / 4 - 1 / 2) ≤ (1/3 : ℝ) * (3 * D / 4 - 1 / 2) :=
    mul_le_mul_of_nonpos_right hβ (by linarith)
  unfold fourthMomentExponent
  change σ + (1 - σ) * α + β * (3 * D / 4 - 1 / 2) ≤ _
  linarith only [hα', hβ', hDhi, hσlo]

theorem top_strip_bound {α β σ : ℝ} (hα : 1/4 ≤ α) (hβ : 1/3 ≤ β)
    (hσlo : 5/6 ≤ σ) (hσhi : σ ≤ 1) :
    σ * (1 - α) + (α + 1/16) / 2 + β * (2 * (1 - σ) - 1/3) ≤ 229/288 := by
  have hα' := mul_le_mul_of_nonpos_right hα (show 1/2 - σ ≤ 0 by linarith)
  have hβ' := mul_le_mul_of_nonpos_right hβ (show 2 * (1 - σ) - 1/3 ≤ 0 by linarith)
  linarith only [hα', hβ', hσhi]

theorem type_one_strip_bound {α : ℝ} (hα : 1/4 + 1/75 ≤ α) :
    1 - α + 1/16 ≤ 959/1200 := by linarith

/-- The square-energy counting argument is independent of how it was obtained. -/
theorem count_le_of_energy {ι : Type*} (I : Finset ι) (a : ι → ℝ) {t E : ℝ}
    (ht : 0 < t) (hE : ∑ j ∈ I, (a j)^2 ≤ E) :
    (((I.filter fun j => t < |a j|).card : ℕ) : ℝ) ≤ E / t^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  calc
    _ = ∑ j ∈ I.filter (fun j => t < |a j|), t^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ I.filter (fun j => t < |a j|), (a j)^2 := by
      refine sum_le_sum fun j hj => ?_
      simpa only [sq_abs] using (pow_le_pow_left₀ ht.le (mem_filter.mp hj).2.le 2)
    _ ≤ ∑ j ∈ I, (a j)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => sq_nonneg _)
    _ ≤ E := hE

/-- The Fourier coefficient counting step on the same unit interval used by B22. -/
theorem count_fourier_coeff_le (I : Finset ℤ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {t : ℝ} (ht : 0 < t) :
    ((I.filter fun k => t < ‖fourierCoeffOn zero_lt_one f k‖).card : ℝ) ≤
      (∫ x in (0 : ℝ)..1, ‖f x‖^2) / t^2 := by
  have hs := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) hf
  have henergy : (∑ k ∈ I, ‖fourierCoeffOn zero_lt_one f k‖^2) ≤
      ∫ x in (0 : ℝ)..1, ‖f x‖^2 := by
    calc
      _ ≤ ∑' k : ℤ, ‖fourierCoeffOn zero_lt_one f k‖^2 :=
        hs.summable.sum_le_tsum I (fun k _ => sq_nonneg _)
      _ = _ := by simpa using hs.tsum_eq
  simpa only [abs_of_nonneg (norm_nonneg _)] using
    count_le_of_energy I (fun k => ‖fourierCoeffOn zero_lt_one f k‖) ht henergy

end Conjectures.Goldbach.B22DensityExponents_aux

open Conjectures.Goldbach.B22DensityExponents_aux in
/-- The fixed-scale exceptional count once the analytic square-energy input is supplied. -/
theorem Conjectures.Goldbach.B22DensityExponents {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    {Y K ε : ℝ} (hY : 0 < Y)
    (hE : ∑ j ∈ I, (a j)^2 ≤ K * Y^(1 + 2 * (959/1200 : ℝ) + ε)) :
    (((I.filter fun j => Y < |a j|).card : ℕ) : ℝ) ≤ K * Y^(359/600 + ε) := by
  apply (count_le_of_energy I a hY hE).trans_eq
  rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hY]
  congr 2
  push_cast
  ring
