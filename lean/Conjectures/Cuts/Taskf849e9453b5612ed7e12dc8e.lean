import Mathlib
import Main
import Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e.Lower12to14
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
import Conjectures.Cuts.Task7e2611df8d15610ba31960b9
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
-- Assembles L-goldbach-cut-f849e9453b5612ed7e12dc8e (Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e) from verified modules:
-- * (10^12, 10^14] lower bound: adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc
--   (commit 9c24ce3d2) by @hansontang in Taskf849e9453b5612ed7e12dc8e/*.lean.
-- * Remaining ranges: verified community modules on origin/main.

private lemma ten_pow_15_le_exp_100 : (10 : ℝ) ^ (15 : ℕ) ≤ Real.exp (100 : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (10 : ℝ) ^ (15 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 100
    _ = Real.exp (100 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num

private lemma tail_bounds {x : ℝ} (hx12 : (10 : ℝ) ^ (12 : ℕ) < x) :
    Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / (p.1 : ℝ)) + (1 : ℝ) / (p.1 : ℝ))) -
        2964e-9 / Real.log x ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ∧
    ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / (p.1 : ℝ)) + (1 : ℝ) / (p.1 : ℝ))) +
        6836e-9 / Real.log x := by
  by_cases hx15 : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · have hup := Conjectures.Cuts.Task7e2611df8d15610ba31960b9 x hx12
      (hx15.trans ten_pow_15_le_exp_100)
    have hlo :
        Real.log (Real.log x) +
          (Real.eulerMascheroniConstant +
            ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / (p.1 : ℝ)) + (1 : ℝ) / (p.1 : ℝ))) -
          2964e-9 / Real.log x ≤
        ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
      by_cases hx14 : x ≤ (10 : ℝ) ^ (14 : ℕ)
      · have h := Mac47.lower_12_14
        dsimp only at h
        exact h x hx12 hx15 hx14
      · have h := Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
        dsimp only at h
        exact h x hx12 hx15 (le_of_not_ge hx14)
    exact ⟨hlo, hup⟩
  · have h := Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
    dsimp only at h
    exact h x (lt_of_not_ge hx15)

theorem Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → Real.log x2 ≤ (136 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  dsimp only
  intro x hx12 _hlog
  exact tail_bounds hx12
