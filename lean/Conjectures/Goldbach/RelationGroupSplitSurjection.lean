import Mathlib

theorem Conjectures.Goldbach.RelationGroupSplitSurjection : (by
    classical
    exact ∃ φ : ℕ → ℤ × ℤ,
      (∀ p : ℕ, φ p = (1 - ((p : ℤ) - 3) / 2, ((p : ℤ) - 3) / 2)) ∧
      (∀ p q p' q' : ℕ, Prime p → Prime q → Prime p' → Prime q' →
        Odd p → Odd q → Odd p' → Odd q' → p + q = p' + q' → φ p + φ q = φ p' + φ q')) := by
  classical
  refine ⟨fun p => (1 - ((p : ℤ) - 3) / 2, ((p : ℤ) - 3) / 2), ?_, ?_⟩
  · intro p
    rfl
  · intro p q p' q' hp hq hp' hq' hop hoq hop' hoq' hsum
    have hdiv : ∀ m : ℕ, Odd m → (2 : ℤ) ∣ ((m : ℤ) - 3) := by
      intro m hm
      obtain ⟨k, hk⟩ := hm
      exact ⟨(k : ℤ) - 1, by rw [hk]; push_cast; ring⟩
    have h3 : ∀ m : ℕ, Odd m → (2 : ℤ) * (((m : ℤ) - 3) / 2) = (m : ℤ) - 3 := fun m hm =>
      Int.mul_ediv_cancel' (hdiv m hm)
    have hcast : (p : ℤ) + (q : ℤ) = (p' : ℤ) + (q' : ℤ) := by exact_mod_cast hsum
    have h2 : (2 : ℤ) * (((p : ℤ) - 3) / 2 + ((q : ℤ) - 3) / 2) =
        (2 : ℤ) * (((p' : ℤ) - 3) / 2 + ((q' : ℤ) - 3) / 2) := by
      rw [mul_add, mul_add, h3 p hop, h3 q hoq]
      have h3' : (2 : ℤ) * (((p' : ℤ) - 3) / 2) = (p' : ℤ) - 3 :=
        Int.mul_ediv_cancel' (hdiv p' hop')
      have h3'' : (2 : ℤ) * (((q' : ℤ) - 3) / 2) = (q' : ℤ) - 3 :=
        Int.mul_ediv_cancel' (hdiv q' hoq')
      rw [h3', h3'']
      linarith
    have hab : ((p : ℤ) - 3) / 2 + ((q : ℤ) - 3) / 2 =
        ((p' : ℤ) - 3) / 2 + ((q' : ℤ) - 3) / 2 :=
      mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
    apply Prod.ext
    · simp only [Prod.fst_add]
      linarith
    · simp only [Prod.snd_add]
      linarith

