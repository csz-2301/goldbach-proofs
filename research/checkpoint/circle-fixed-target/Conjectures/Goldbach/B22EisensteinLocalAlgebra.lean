import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.B22EisensteinLocalAlgebra_aux

variable {K : Type*} [Field K]

/-- The translate of the local spherical section at valuation v, with z = p^S. -/
def sectionValue (z : K) (j v : ℤ) : K := z ^ (j - 2 * max (j - v) 0)

theorem section_difference {z : K} (hz : z ≠ 0) (j v : ℤ) :
    sectionValue z j v - z⁻¹ * sectionValue z (j - 1) v =
      if j ≤ v then z ^ j * (1 - z ^ (-2 : ℤ)) else 0 := by
  unfold sectionValue
  split_ifs with h
  · rw [max_eq_right (show j - v ≤ 0 by omega), max_eq_right (show j - 1 - v ≤ 0 by omega)]
    simp only [mul_zero, sub_zero, mul_sub, mul_one]
    rw [← zpow_neg_one z, ← zpow_add₀ hz, ← zpow_add₀ hz]
    congr 2
    omega
  · rw [max_eq_left (show 0 ≤ j - v by omega), max_eq_left (show 0 ≤ j - 1 - v by omega)]
    rw [← zpow_neg_one z, ← zpow_add₀ hz]
    apply sub_eq_zero.mpr
    congr 1
    omega

/-- The numerator relation obtained by multiplying by a Fricke matrix. -/
theorem fricke_forward {a b h j A B C D : ℤ} (hscale : b * h - a * j = 1)
    (hdet : A * D - a * b * C * B = 1) :
    b * (A + a * B) * (a * C * j + D * h) - a * (b * C + D) * (A * j + b * B * h) = 1 := by
  linear_combination (A * D - a * b * C * B) * hscale + hdet

/-- Explicit recovery of the integral matrix from a Fricke numerator tuple. -/
theorem fricke_inverse {a b h j v q z w : ℤ} (hscale : b * h - a * j = 1)
    (hdet : b * v * w - a * q * z = 1) :
    let A := b * v * h - a * z
    let B := z - v * j
    let C := q * h - w
    let D := b * w - a * q * j
    A * D - a * b * C * B = 1 ∧
      A + a * B = v ∧ b * C + D = q ∧ A * j + b * B * h = z ∧ a * C * j + D * h = w := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (b * v * w - a * q * z) * hscale + hdet
  · linear_combination v * hscale
  · linear_combination q * hscale
  · linear_combination z * hscale
  · linear_combination w * hscale

end Conjectures.Goldbach.B22EisensteinLocalAlgebra_aux

open Conjectures.Goldbach.B22EisensteinLocalAlgebra_aux in
/-- Triangular subtraction isolates the valuation indicator in the local section. -/
theorem Conjectures.Goldbach.B22EisensteinLocalAlgebra {K : Type*} [Field K] {z : K}
    (hz : z ≠ 0) (j v : ℤ) :
    sectionValue z j v - z⁻¹ * sectionValue z (j - 1) v =
      if j ≤ v then z ^ j * (1 - z ^ (-2 : ℤ)) else 0 :=
  section_difference hz j v
