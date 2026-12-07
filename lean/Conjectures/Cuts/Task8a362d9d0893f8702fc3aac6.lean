import Mathlib
import Conjectures.Cuts.Task8a362d9d0893f8702fc3aac6.InnerMain
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
import Conjectures.Cuts.Task913e3e1bdaccb4eacdd208cc

theorem Conjectures.Cuts.Task8a362d9d0893f8702fc3aac6 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) := by
  dsimp only
  intro x2 hx12
  rcases le_or_gt x2 ((10 : ℕ) ^ (14 : ℕ)) with h14 | h14
  · have h15 : x2 ≤ (10 : ℕ) ^ (15 : ℕ) := le_trans h14 (by norm_num)
    have h := Conjectures.Cuts.Task8a362d9d0893f8702fc3aac6.InnerMain.innerMainThm (x2 : ℝ)
      (by exact_mod_cast hx12) (by exact_mod_cast h15) (by exact_mod_cast h14)
    simpa only [Nat.ceil_natCast] using h
  · rcases le_or_gt x2 ((10 : ℕ) ^ (15 : ℕ)) with h15 | h15
    · have h := Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b (x2 : ℝ)
        (by exact_mod_cast hx12) (by exact_mod_cast h15) (by exact_mod_cast h14.le)
      simpa only [Nat.ceil_natCast] using h
    · exact Conjectures.Cuts.Task913e3e1bdaccb4eacdd208cc x2 h15
