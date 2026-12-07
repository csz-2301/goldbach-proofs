import Mathlib

theorem Conjectures.Goldbach.TdParity : (by
    classical
    exact ∀ (d n : ℕ), n % 2 ≠ d % 2 →
      ((Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1))).filter
        (fun f : Fin d → ℕ => (∀ i : Fin d, Prime (f i) ∧ Odd (f i)) ∧
          (∑ i : Fin d, f i) = n)).card = 0) := by
  classical
  intro d n hpar
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hcond
  obtain ⟨hodd, hsum⟩ := hcond
  have h1 : ∀ i : Fin d, ((f i : ℕ) : ZMod 2) = 1 := fun i =>
    Odd.natCast_zmod_two (hodd i).2
  have h2 : ((∑ i : Fin d, f i : ℕ) : ZMod 2) = ((d : ℕ) : ZMod 2) := by
    rw [Nat.cast_sum]
    calc ∑ i : Fin d, ((f i : ℕ) : ZMod 2) = ∑ _i : Fin d, (1 : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact h1 i
      _ = ((d : ℕ) : ZMod 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          simp
  have h3 : ((n : ℕ) : ZMod 2) = ((d : ℕ) : ZMod 2) := by
    rw [← hsum]
    exact h2
  exact hpar ((ZMod.natCast_eq_natCast_iff' n d 2).mp h3)

