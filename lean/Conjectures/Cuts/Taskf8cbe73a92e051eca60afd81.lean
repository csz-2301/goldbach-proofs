import Mathlib
import Conjectures.Cuts.Taskf8cbe73a92e051eca60afd81.InnerMain
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b

theorem Conjectures.Cuts.Taskf8cbe73a92e051eca60afd81 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) := by
  intro x1 hx12 _hx100
  rcases le_or_gt x1 ((10 : ℝ) ^ (14 : ℕ)) with h14 | h14
  · exact Conjectures.Cuts.Taskf8cbe73a92e051eca60afd81.InnerMain.innerMainThm x1 hx12 (le_trans h14 (by norm_num)) h14
  · rcases le_or_gt x1 ((10 : ℝ) ^ (15 : ℕ)) with h15 | h15
    · exact Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b x1 hx12 h15 h14.le
    · exact (Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b x1 h15).1
