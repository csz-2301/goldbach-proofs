import Conjectures.QuadraticPrimes.MassToIncrement
import Conjectures.QuadraticPrimes.SmallPrimeMass
import Conjectures.QuadraticPrimes.MiddlePrimeSaving

/-
Uses the accepted Goldbach proofs community modules MassToIncrement and
SmallPrimeMass, and aaronzhu-dev's accepted MiddlePrimeSaving.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/55d60f0c2dbeacd090c79923c2aba3445e9ed486
-/

theorem Conjectures.QuadraticPrimes.LpfFirstIncrement :
    ∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 132301 < p ^ 100000 := by
  exact Conjectures.QuadraticPrimes.MassToIncrement
    Conjectures.QuadraticPrimes.SmallPrimeMass
    Conjectures.QuadraticPrimes.MiddlePrimeSaving
