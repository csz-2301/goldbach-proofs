import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped MatrixGroups

namespace CircleFixedTarget

/-- Complete a primitive integer column to a determinant-one frame by Bézout. -/
def targetFrame (x y : ℤ) (h : Int.gcd x y = 1) : SL(2, ℤ) :=
  .mk !![x, -Int.gcdB x y; y, Int.gcdA x y] (by
    rw [Matrix.det_fin_two_of]
    have hb := Int.gcd_eq_gcd_ab x y
    rw [h, Int.natCast_one] at hb
    linear_combination -hb)

/-- The choice of the second columns does not affect the fixed-target readout. -/
theorem framed_target_iff (N : ℕ) (s t p r : ℤ) (X Y : SL(2, ℤ))
    (hx₀ : X 0 0 = s) (hx₁ : X 1 0 = t) (hy₀ : Y 0 0 = -r) (hy₁ : Y 1 0 = p)
    (hpos : 0 < s * p + t * r) (hbound : s * p + t * r < 2 * (N : ℤ)) :
    X⁻¹ * Y ∈ CongruenceSubgroup.Gamma0 N ↔ s * p + t * r = (N : ℤ) := by
  have hentry : (X⁻¹ * Y) 1 0 = s * p + t * r := by
    change ((X⁻¹).val * Y.val) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl X]
    simp [hx₀, hx₁, hy₀, hy₁]
    ring
  rw [CongruenceSubgroup.Gamma0_mem, hentry, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨?_, fun h => h ▸ dvd_refl _⟩
  rintro ⟨k, hk⟩
  have hN : 0 < (N : ℤ) := by linarith only [hpos, hbound]
  rw [hk] at hpos hbound
  have hk₀ : 0 < k := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hN.le h)) hpos
  have hk₂ : k < 2 := by
    by_contra! h
    rw [mul_comm 2] at hbound
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h hN.le)) hbound
  have hk₁ : k = 1 := by omega
  simpa [hk₁] using hk

theorem b22_gamma0_fixed_target (N : ℕ) (s t p r : ℤ)
    (hShort : Int.gcd s t = 1) (hLong : Int.gcd (-r) p = 1)
    (hpos : 0 < s * p + t * r) (hbound : s * p + t * r < 2 * (N : ℤ)) :
    (targetFrame s t hShort)⁻¹ * targetFrame (-r) p hLong ∈ CongruenceSubgroup.Gamma0 N ↔
      s * p + t * r = (N : ℤ) :=
  framed_target_iff N s t p r _ _ rfl rfl rfl rfl hpos hbound

end CircleFixedTarget
