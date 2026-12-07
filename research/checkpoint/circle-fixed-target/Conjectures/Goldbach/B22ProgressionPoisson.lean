import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace Conjectures.Goldbach.B22ProgressionPoisson_aux

theorem fourier_scale (f : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (h : ℝ) :
    𝓕 (fun x => f (s * x)) h = (s : ℂ)⁻¹ * 𝓕 f (h / s) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let g := fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * (h / s)) * Complex.I) * f x
  calc
    _ = ∫ x : ℝ, g (s * x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [g, smul_eq_mul]
      rw [show -2 * Real.pi * (s * x) * (h / s) = -2 * Real.pi * x * h by field_simp]
    _ = (s : ℂ)⁻¹ * ∫ x : ℝ, g x := by
      rw [Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr hs.le),
        Complex.real_smul, Complex.ofReal_inv]
    _ = _ := by simp only [g, smul_eq_mul]

end Conjectures.Goldbach.B22ProgressionPoisson_aux

/-- Poisson summation on an arithmetic progression with spacing s and shift r. -/
theorem Conjectures.Goldbach.B22ProgressionPoisson (f : 𝓢(ℝ, ℂ)) {s : ℝ} (hs : 0 < s)
    (r : ℝ) :
    (∑' j : ℤ, f (r + s * (j : ℝ))) =
      ∑' h : ℤ, (s : ℂ)⁻¹ * 𝓕 (f : ℝ → ℂ) ((h : ℝ) / s) *
        fourier h ((r / s : ℝ) : UnitAddCircle) := by
  let u : ℝˣ := Units.mk0 s hs.ne'
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.unitsEquivAut ℝ u) f
  have hg (x : ℝ) : g x = f (s * x) := by
    simp [g, u, Function.comp_apply, mul_comm]
  have hFourier : 𝓕 (g : ℝ → ℂ) =
      fun h => (s : ℂ)⁻¹ * 𝓕 (f : ℝ → ℂ) (h / s) := by
    funext h
    rw [show (g : ℝ → ℂ) = fun x => f (s * x) from funext hg]
    exact Conjectures.Goldbach.B22ProgressionPoisson_aux.fourier_scale _ hs h
  calc
    _ = ∑' j : ℤ, g (r / s + (j : ℝ)) := by
      refine tsum_congr fun j => ?_
      rw [hg, show s * (r / s + (j : ℝ)) = r + s * (j : ℝ) by field_simp]
    _ = _ := by
      rw [SchwartzMap.tsum_eq_tsum_fourier]
      simp only [SchwartzMap.fourier_coe, hFourier]
