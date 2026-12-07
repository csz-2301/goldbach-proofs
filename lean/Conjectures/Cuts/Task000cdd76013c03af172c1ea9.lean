import Mathlib
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P35
import Conjectures.Cuts.Task7e2611df8d15610ba31960b9
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b

-- The module Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc is carried in this folder (files Carriedac47ff30P01 to Carriedac47ff30P35, credit lines inside); its final theorem is Carriedac47ff30.main.
-- L-goldbach-cut-000cdd76013c03af172c1ea9: a corollary of the lower Mertens bound supplied by module Carriedac47ff30.main
-- (named only in the adapter lemmas below). Other verified modules used: Task7e2611df8d15610ba31960b9 (yxydw98), Task647b6b0fc8cb8af726d26c3b (jiwangyihao), Task19b04fac3280ad8fa6b00a0b (xzx34).

namespace MLK000cdd76

/- ADAPTER: the only lemmas that depend on the statement of the trigger module. Trigger form: real argument, 10^12 < x <= 10^15 and x <= 10^14 (statement of ac47ff30). -/
theorem trig (x : ℝ) (h1 : (10 : ℝ) ^ (12 : ℕ) < x) (h2 : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / (p.1 : ℝ)) + (1 : ℝ) / (p.1 : ℝ))) - 2964e-9 / Real.log x ≤ ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have h := Carriedac47ff30.main x h1 (le_trans h2 (by norm_num)) h2
  exact h

theorem low15 (x : ℝ) (h1 : (10 : ℝ) ^ (12 : ℕ) < x) (h2 : x ≤ (10 : ℝ) ^ (15 : ℕ)) :
    Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / (p.1 : ℝ)) + (1 : ℝ) / (p.1 : ℝ))) - 2964e-9 / Real.log x ≤ ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  by_cases h : x ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact trig x h1 h
  · have h' := Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b x h1 h2 (not_le.mp h).le
    exact h'

theorem lowAll (x : ℝ) (h1 : (10 : ℝ) ^ (12 : ℕ) < x) :
    Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / (p.1 : ℝ)) + (1 : ℝ) / (p.1 : ℝ))) - 2964e-9 / Real.log x ≤ ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  by_cases h : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact low15 x h1 h
  · have h' := (Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b x (not_le.mp h)).1
    exact h'

theorem exp100_gt : (10 : ℝ) ^ (15 : ℕ) < Real.exp (100 : ℝ) := by
  have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h10 := pow_lt_pow_left₀ h2 (by norm_num) (by decide : 10 ≠ 0)
  rw [← Real.exp_nat_mul] at h10
  norm_num at h10
  have h100 := pow_lt_pow_left₀ h10 (by norm_num) (by decide : 10 ≠ 0)
  rw [← Real.exp_nat_mul] at h100
  norm_num at h100 ⊢
  linarith only [h100]

theorem upAll (x : ℝ) (h1 : (10 : ℝ) ^ (12 : ℕ) < x) :
    ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / (p.1 : ℝ)) + (1 : ℝ) / (p.1 : ℝ))) + 6836e-9 / Real.log x := by
  by_cases h : x ≤ Real.exp (100 : ℝ)
  · have h' := Conjectures.Cuts.Task7e2611df8d15610ba31960b9 x h1 h
    exact h'
  · have h15 : (10 : ℝ) ^ (15 : ℕ) < x := lt_trans exp100_gt (not_le.mp h)
    have h' := (Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b x h15).2
    exact h'

end MLK000cdd76

theorem Conjectures.Cuts.Task000cdd76013c03af172c1ea9 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  intro x1 x2 h1 h2
  exact ⟨MLK000cdd76.low15 x2 h1 h2, MLK000cdd76.upAll x2 h1⟩
