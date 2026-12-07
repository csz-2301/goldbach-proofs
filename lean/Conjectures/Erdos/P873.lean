import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.Basic

theorem Conjectures.Erdos.P873 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ a : ℕ → ℕ, 0 < a 0 → StrictMono a → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
  ∀ X : ℝ, 0 < X → ({i : ℕ | ((Finset.range k).lcm (fun j => a (i+j)) : ℝ) < X}.ncard : ℝ) < X^ε
) := by
  intro a h0 ha ε _hε
  refine ⟨1, Nat.one_pos, fun X hX => ?_⟩
  have hcard : ({i : ℕ | ((Finset.range 1).lcm (fun j => a (i+j)) : ℝ) < X}).ncard = 0 := by
    have hlcm : ∀ i : ℕ, ((Finset.range 1).lcm (fun j => a (i+j)) : ℝ) = 1 := by
      intro i
      have hai_pos : 0 < a i := lt_of_lt_of_le h0 (ha.monotone (Nat.zero_le i))
      have hai_ne : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hai_pos)
      rw [Finset.range_one, Finset.lcm_singleton, add_zero]
      exact normalize_eq_one.mpr (isUnit_iff_ne_zero.mpr hai_ne)
    simp_rw [hlcm]
    by_cases h1 : (1 : ℝ) < X
    · have huniv : {i : ℕ | (1 : ℝ) < X} = Set.univ := by
        ext i
        simp [h1]
      rw [huniv]
      exact Set.Infinite.ncard Set.infinite_univ
    · have hempty : {i : ℕ | (1 : ℝ) < X} = ∅ := by
        ext i
        simp [h1]
      rw [hempty]
      exact Set.ncard_empty ℕ
  rw [hcard]
  simp only [Nat.cast_zero]
  exact Real.rpow_pos_of_pos hX ε
