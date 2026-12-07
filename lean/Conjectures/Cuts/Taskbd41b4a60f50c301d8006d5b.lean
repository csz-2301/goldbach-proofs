import Mathlib
import Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b.EvenSmall
import Conjectures.Cuts.Task6cbdaf9711f03fb9f6b25767
import Conjectures.Cuts.Task580dd51523aef959cff5e8b9
import Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b.OddPrime

theorem Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro q a n hq3 hq105 hq30 ha hcop hn
  by_cases he : Even q
  · by_cases h10 : q ≤ 10
    · exact Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b.EvenSmall
        q a n hq3 hq105 hq30 he h10 ha hcop hn
    · exact Conjectures.Cuts.Task6cbdaf9711f03fb9f6b25767
        q a n hq3 hq105 hq30 he (lt_of_not_ge h10) ha hcop hn
  · have ho : Odd q := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    by_cases hp : Nat.Prime q
    · exact Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b.OddPrime
        q a n hq3 hq105 hq30 ho hp ha hcop hn
    · exact Conjectures.Cuts.Task580dd51523aef959cff5e8b9
        q a n hq3 hq105 hq30 ho hp ha hcop hn
