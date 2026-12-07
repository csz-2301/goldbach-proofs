import Mathlib
import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P35
import Conjectures.Cuts.Task2677fc7831c997f6b9ec9485
import Conjectures.Cuts.Task7e2611df8d15610ba31960b9
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b

-- The module Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc is carried in this folder (files Carriedac47ff30P01 to Carriedac47ff30P35, credit lines inside); its final theorem is Carriedac47ff30.main.
-- L-goldbach-cut-bfd05d31f16b427f2832968b: a corollary of the lower Mertens bound supplied by module Carriedac47ff30.main
-- (named only in the adapter lemmas below). Other verified modules used: Task2677fc7831c997f6b9ec9485 (alexa-lin), Task7e2611df8d15610ba31960b9 (yxydw98), Task647b6b0fc8cb8af726d26c3b (jiwangyihao), Task19b04fac3280ad8fa6b00a0b (xzx34).

namespace MLKbfd05d31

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

end MLKbfd05d31

theorem Conjectures.Cuts.Taskbfd05d31f16b427f2832968b : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), (2 : ℝ) ≤ x4 → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ≤ Real.log (Real.log x4) + x1 + x3 x4) := by
  intro x1 x2 x3 x4 h2
  by_cases hle : x4 ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact Conjectures.Cuts.Task2677fc7831c997f6b9ec9485 x4 h2 hle
  · have hgt : (10 : ℝ) ^ (12 : ℕ) < x4 := not_le.mp hle
    refine ⟨MLKbfd05d31.lowAll x4 hgt, ?_⟩
    show _ ≤ _ + (if x4 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x4 else if Real.log x4 > (10 : ℝ) then (2 : ℝ) / (√x4 * Real.log x4) else if Real.log x4 > 8.9 then 1614e-6 else (1 : ℝ))
    rw [ite_eq_left hgt]
    exact MLKbfd05d31.upAll x4 hgt
