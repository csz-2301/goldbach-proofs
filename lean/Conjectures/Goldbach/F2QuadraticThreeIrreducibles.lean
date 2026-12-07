import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Ring

open Polynomial

theorem Conjectures.Goldbach.F2QuadraticThreeIrreducibles : (by
    classical
    exact ∃ g h u : Polynomial (ZMod 2), Irreducible g ∧ Irreducible h ∧ Irreducible u ∧
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) = g + h + u) := by
  refine ⟨X ^ 2 + X + 1, X + 1, X, ?_, ?_, irreducible_X, ?_⟩
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · have h : natDegree ((X : Polynomial (ZMod 2)) ^ 2 + X + 1) = 2 := by
        simpa using (natDegree_quadratic (a := (1 : ZMod 2)) (b := 1) (c := 1) one_ne_zero)
      rw [h, Finset.mem_Icc]
      decide
    · intro x
      have h : ∀ a : ZMod 2, a ^ 2 + a + 1 ≠ 0 := by decide
      simpa only [IsRoot, eval_add, eval_pow, eval_X, eval_one] using h x
  · apply irreducible_of_degree_eq_one
    simpa using (degree_X_add_C (1 : ZMod 2))
  · have e : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using
        congrArg (C : ZMod 2 →+* Polynomial (ZMod 2)) (show (1 : ZMod 2) + 1 = 0 by decide)
    have h : (X : Polynomial (ZMod 2)) + X = 0 := by
      simpa only [add_mul, one_mul, zero_mul] using congrArg (fun a => a * X) e
    calc
      _ = X ^ 2 + X + (X + X) + (1 + 1) := by rw [h, e, add_zero, add_zero]
      _ = _ := by ring
