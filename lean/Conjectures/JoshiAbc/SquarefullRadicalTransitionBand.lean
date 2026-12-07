import Mathlib
import Conjectures.JoshiAbc.SquarefullRadicalSingleLog3

theorem Conjectures.JoshiAbc.SquarefullRadicalTransitionBand : (by
  classical
  exact
    let log₂ (x : ℝ) := Real.log (max 3 (Real.log x))
    let log₃ (x : ℝ) := Real.log (max 3 (log₂ x))
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a+b=c →
      let m := a*b*c
      let R : ℕ := m.primeFactors.prod id
      let S : ℕ := (m.primeFactors.filter (fun p => 2 ≤ m.factorization p)).prod id
      let lr := Real.log ((R : ℝ)+2)
      let ls := Real.log ((S : ℝ)+2)
      Real.sqrt lr / 2 ≤ ls → ls ≤ 2 * Real.sqrt lr →
      Real.log (c : ℝ) ≤ Real.exp (C * Real.log ((S : ℝ)+2) *
        (log₃ ((S : ℝ)+2) / log₂ ((S : ℝ)+2))) * (Real.log ((R : ℝ)+2))^3) := by
  classical
  obtain ⟨C, hC, hmain⟩ := Conjectures.JoshiAbc.SquarefullRadicalSingleLog3
  exact ⟨C, hC, fun a b c ha hb hab hsum _ _ => hmain a b c ha hb hab hsum⟩
