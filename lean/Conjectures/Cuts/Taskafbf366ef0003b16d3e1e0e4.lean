import Mathlib
import Conjectures.Cuts.Taskafbf366ef0003b16d3e1e0e4.InnerMain
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b

theorem Conjectures.Cuts.Taskafbf366ef0003b16d3e1e0e4 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) := by
  dsimp only
  intro x2 hx12 hx15
  rcases le_or_gt x2 ((10 : ℝ) ^ (14 : ℕ)) with h14 | h14
  · exact Conjectures.Cuts.Taskafbf366ef0003b16d3e1e0e4.InnerMain.innerMainThm x2 hx12 hx15 h14
  · exact Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b x2 hx12 hx15 h14.le
