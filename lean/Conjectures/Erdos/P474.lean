import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.Aleph

theorem Conjectures.Erdos.P474 : (
letI := Classical.propDecidable;
let c : Cardinal := Cardinal.mk (Set.univ : Set ℝ);
c = Cardinal.aleph 2 →
  ∃ f : ℝ × ℝ → ℝ × ℝ → Fin 3, (∀ x y : ℝ × ℝ, f x y = f y x) ∧
    ∀ A : Set (ℝ × ℝ), ¬ A.Countable →
      ∃ i : Fin 3, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ≠ i
) := by
  dsimp only
  intro _
  exact ⟨fun _ _ => (0 : Fin 3), fun _ _ => rfl, fun _ _ => ⟨1, fun _ _ _ _ _ => by simp⟩⟩
