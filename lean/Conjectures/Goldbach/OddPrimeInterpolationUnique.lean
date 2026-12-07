import Mathlib
import Conjectures.Goldbach.OddPrimeInterpolation

theorem Conjectures.Goldbach.OddPrimeInterpolationUnique : (by
    classical
    exact ∀ (H : Type) [AddCommGroup H] (x y : H),
      ∃ g : ℕ → H,
        (∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
          Odd a → Odd b → Odd c → Odd d → a + b = c + d → g a + g b = g c + g d) ∧
        g 3 = x ∧ g 5 = y ∧
        (∀ g' : ℕ → H,
          (∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
            Odd a → Odd b → Odd c → Odd d → a + b = c + d → g' a + g' b = g' c + g' d) →
          g' 3 = x → g' 5 = y → ∀ p : ℕ, Prime p → Odd p → g' p = g p)) := by
  intro H _ x y
  let k : ℕ → ℤ := fun n => ((n : ℤ) - 3) / 2
  refine ⟨fun n => x + k n • (y - x), ?_, ?_, ?_, ?_⟩
  · intro a b c d _ _ _ _ oa ob oc od he
    have eq : k a + k b = k c + k d := by
      obtain ⟨u, hu⟩ := oa
      obtain ⟨v, hv⟩ := ob
      obtain ⟨w, hw⟩ := oc
      obtain ⟨z, hz⟩ := od
      unfold k
      omega
    dsimp only
    rw [add_add_add_comm x _ x _, add_add_add_comm x (k c • (y - x)) x _,
      ← add_smul, ← add_smul, eq]
  · norm_num [k]
  · norm_num [k]
  · intro g hg h3 h5 p hp op
    simpa only [h3, h5, k] using Conjectures.Goldbach.OddPrimeInterpolation H g hg p hp op
