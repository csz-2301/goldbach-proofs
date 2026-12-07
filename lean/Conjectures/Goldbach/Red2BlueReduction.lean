import Mathlib

theorem Conjectures.Goldbach.Red2BlueReduction : (by
  classical
  exact
    let scale := fun X : ℕ => (((Finset.range X).filter Nat.Prime).card : ℝ) / Real.log (Real.log ((X : ℝ) + 16))
    let pass := fun (X : ℕ) (w : ℕ → ℝ) (mu : Bool) (E : ℝ) =>
      ∀ l u : ℕ, l ≤ u → u ≤ X → ∀ q d : ℕ, 0 < q → 0 < d →
        (q : ℝ) ≤ Real.log ((X : ℝ) + 2) → (d : ℝ) ≤ Real.log ((X : ℝ) + 2) →
        ∀ r : ℕ, r < q → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          let value := fun n : ℕ => X - n
          let S := (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d^2 ∣ value n)
          |∑ n ∈ S, w n * (let m := value n / d^2
            if mu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
            else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ E
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ b : Bool, pass N (fun _ => 1) b (scale N)) →
    (∀ N : ℕ, 4 ≤ N → Even N →
      (∀ p : ℕ, p < N → p.Prime → ¬(N-p).Prime) →
      ¬ (∀ b : Bool, pass N (fun _ => 1) b (scale N))) →
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p : ℕ, p.Prime ∧ p < N ∧ (N-p).Prime)) := by
  classical
  intro scale pass
  rintro ⟨N₀, hblue⟩ hmiss
  refine ⟨max N₀ 4, ?_⟩
  intro N hN hEven
  by_contra hno
  have h4 : 4 ≤ N := le_trans (le_max_right N₀ 4) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 4) hN
  exact hmiss N h4 hEven (by
    intro p hp hpp hnp
    exact hno ⟨p, hpp, hp, hnp⟩) (hblue N hN0 hEven)
