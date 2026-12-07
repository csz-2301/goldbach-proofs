import Mathlib
import Conjectures.Cuts.Task00d8203ec3951bd1b1ea9803
import Conjectures.Cuts.Taske4683fb8c796ebc7d5ab377e.InnerMain
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
import Conjectures.Cuts.Task913e3e1bdaccb4eacdd208cc

private theorem mertens_real_gt_1e15 (x : ℝ) (hx15 : (10 : ℝ) ^ (15 : ℕ) < x) :
    Real.log (Real.log x) +
      (Real.eulerMascheroniConstant +
        ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑p) + (1 : ℝ) / ↑↑p)) -
      2964e-9 / Real.log x ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / ↑p := by
  have hceil :
      Real.log (Real.log x) - 2964e-9 / Real.log x ≤
        Real.log (Real.log ↑⌈x⌉₊) - 2964e-9 / Real.log ↑⌈x⌉₊ := by
    have h10 : (1 : ℝ) < (10 : ℝ) ^ (15 : ℕ) := by norm_num
    have hx1 : 1 < x := lt_trans h10 hx15
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlog : Real.log x ≤ Real.log ↑⌈x⌉₊ := Real.log_le_log hx0 (Nat.le_ceil x)
    have hpos : 0 < Real.log x := Real.log_pos hx1
    have hlog2 : Real.log (Real.log x) ≤ Real.log (Real.log ↑⌈x⌉₊) :=
      Real.log_le_log hpos hlog
    have hdiv : 2964e-9 / Real.log ↑⌈x⌉₊ ≤ 2964e-9 / Real.log x :=
      div_le_div_of_nonneg_left (by norm_num) hpos hlog
    linarith
  have h913 := Conjectures.Cuts.Task913e3e1bdaccb4eacdd208cc ⌈x⌉₊
    (Nat.lt_ceil.mpr (by norm_num at hx15 ⊢; exact hx15))
  linarith

theorem Conjectures.Cuts.Taske4683fb8c796ebc7d5ab377e :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; ∀ (x3 : ℝ), Real.exp (10 : ℝ) < x3 → Real.log (Real.log x3) + x1 - x2 x3 ≤ ∑ x5 ∈ Finset.range ⌈x3⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro x3 hx10
  rcases le_or_gt x3 ((10 : ℝ) ^ (12 : ℕ)) with h12 | h12
  · exact (Conjectures.Cuts.Task00d8203ec3951bd1b1ea9803 x3 hx10 h12).1
  · rcases le_or_gt x3 ((10 : ℝ) ^ (14 : ℕ)) with h14 | h14
    · exact Conjectures.Cuts.Taske4683fb8c796ebc7d5ab377e.InnerMain.innerMainThm x3 h12 (le_trans h14 (by norm_num)) h14
    · rcases le_or_gt x3 ((10 : ℝ) ^ (15 : ℕ)) with h15 | h15
      · exact Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b x3 h12 h15 h14.le
      · exact mertens_real_gt_1e15 x3 h15
