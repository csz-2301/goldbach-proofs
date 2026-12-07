import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.OddPerfect.RoughStartRadicalPrefix

namespace OddPerfectLeastPrime

open Finset

private noncomputable def F (r : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 ^ r) - x ^ (2 ^ (r - 1))

private lemma pow_two_eq_add_self {r : ℕ} (hr : 1 ≤ r) :
    2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
  have h : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [h, pow_succ]
  ring

private lemma F_eq_sq_sub {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    F r x = (x ^ (2 ^ (r - 1))) ^ 2 - x ^ (2 ^ (r - 1)) := by
  unfold F
  rw [pow_two_eq_add_self hr, pow_add, sq]

private lemma F_mono {r : ℕ} (hr : 1 ≤ r) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    F r x ≤ F r y := by
  rw [F_eq_sq_sub hr, F_eq_sq_sub hr]
  set u := x ^ (2 ^ (r - 1))
  set v := y ^ (2 ^ (r - 1))
  have hu : 1 ≤ u := one_le_pow₀ hx
  have huv : u ≤ v := pow_le_pow_left₀ (by linarith) hxy _
  nlinarith

private lemma F_pow_two_pow {r l : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    F r (x ^ (2 ^ l)) = F (r + l) x := by
  unfold F
  rw [← pow_mul, ← pow_mul]
  have h1 : 2 ^ l * 2 ^ r = 2 ^ (r + l) := by rw [← pow_add, add_comm]
  have h2 : 2 ^ l * 2 ^ (r - 1) = 2 ^ (r + l - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, h2]

private lemma mul_F_le_F {r : ℕ} (hr : 1 ≤ r) {d α T : ℝ}
    (hd : 1 ≤ d) (hα : 1 ≤ α) (hT : 1 ≤ T) (hbound : d * α ^ (2 ^ r) ≤ T ^ (2 ^ r)) :
    d * F r α ≤ F r T := by
  rw [F_eq_sq_sub hr, F_eq_sq_sub hr]
  set X := α ^ (2 ^ (r - 1))
  set Y := T ^ (2 ^ (r - 1))
  have hX : 1 ≤ X := one_le_pow₀ hα
  have hY : 1 ≤ Y := one_le_pow₀ hT
  have hsq : d * X ^ 2 ≤ Y ^ 2 := by
    simpa only [X, Y, ← pow_mul, show 2 ^ (r - 1) * 2 = 2 ^ r by
      rw [pow_two_eq_add_self hr]; ring] using hbound
  rcases le_or_gt Y (d * X) with hle | hlt
  · nlinarith
  · have hXY : X ≤ Y := by nlinarith
    have hdX2 : d * X ^ 2 ≤ d * X * Y := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hXY (by positivity)
    nlinarith

private lemma log_one_sub_inv_step {y z : ℝ} (hy : 1 < y) (hz : 1 < z) :
    (Real.log y - Real.log z) / (y - 1) ≤ Real.log (1 - 1 / y) - Real.log (1 - 1 / z) := by
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hz1 : 0 < z - 1 := by linarith
  have h1 : Real.log ((y * (z - 1)) / (z * (y - 1))) ≤ (y * (z - 1)) / (z * (y - 1)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (y / z) ≤ y / z - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2' : Real.log (y / z) / (y - 1) ≤ (y / z - 1) / (y - 1) :=
    div_le_div_of_nonneg_right h2 hy1.le
  have hlog1 : Real.log ((y * (z - 1)) / (z * (y - 1))) =
      Real.log (1 - 1 / z) - Real.log (1 - 1 / y) := by
    have heq : (y * (z - 1)) / (z * (y - 1)) = (1 - 1 / z) / (1 - 1 / y) := by
      field_simp
    have hzne : 1 - 1 / z ≠ 0 := (sub_pos.mpr ((div_lt_one hz0).mpr hz)).ne'
    have hyne : 1 - 1 / y ≠ 0 := (sub_pos.mpr ((div_lt_one hy0).mpr hy)).ne'
    rw [heq, Real.log_div hzne hyne]
  have hlog2 : Real.log (y / z) = Real.log y - Real.log z :=
    Real.log_div hy0.ne' hz0.ne'
  have hcancel : ((y * (z - 1)) / (z * (y - 1)) - 1) + (y / z - 1) / (y - 1) = 0 := by
    field_simp
    ring
  rw [hlog1] at h1
  rw [hlog2] at h2'
  linarith

private lemma abel_sum (m : ℕ) (c d : ℕ → ℝ) :
    ∑ i ∈ range (m + 1), c i * d i =
      c m * (∑ i ∈ range (m + 1), d i) +
      ∑ l ∈ range m, (c l - c (l + 1)) * (∑ i ∈ range (l + 1), d i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := fun l => (c l - c (l + 1)) * _),
      sum_range_succ (f := d) (n := m + 1)]
    ring

private lemma cook_lemma_strict {k : ℕ} (hk : 1 ≤ k) {z y : ℕ → ℝ}
    (hz1 : ∀ i < k, 1 < z i) (hy1 : ∀ i < k, 1 < y i)
    (hymono : ∀ i j, i ≤ j → j < k → y i ≤ y j)
    (hpref : ∀ l, 1 ≤ l → l ≤ k → ∏ i ∈ range l, z i < ∏ i ∈ range l, y i) :
    ∏ i ∈ range k, (1 - 1 / z i) < ∏ i ∈ range k, (1 - 1 / y i) := by
  have hzpos : ∀ i ∈ range k, 0 < z i := fun i hi => by linarith [hz1 i (mem_range.mp hi)]
  have hypos : ∀ i ∈ range k, 0 < y i := fun i hi => by linarith [hy1 i (mem_range.mp hi)]
  have hz1sub : ∀ i ∈ range k, 0 < 1 - 1 / z i := fun i hi => by
    have := hz1 i (mem_range.mp hi)
    rw [sub_pos, div_lt_one (by linarith)]
    exact this
  have hy1sub : ∀ i ∈ range k, 0 < 1 - 1 / y i := fun i hi => by
    have := hy1 i (mem_range.mp hi)
    rw [sub_pos, div_lt_one (by linarith)]
    exact this
  have hprodz : 0 < ∏ i ∈ range k, (1 - 1 / z i) := prod_pos hz1sub
  have hprody : 0 < ∏ i ∈ range k, (1 - 1 / y i) := prod_pos hy1sub
  rw [← Real.log_lt_log_iff hprodz hprody,
    Real.log_prod (fun i hi => (hz1sub i hi).ne'),
    Real.log_prod (fun i hi => (hy1sub i hi).ne')]
  have hstep : ∑ i ∈ range k, (1 / (y i - 1)) * (Real.log (y i) - Real.log (z i)) ≤
      ∑ i ∈ range k, (Real.log (1 - 1 / y i) - Real.log (1 - 1 / z i)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    simpa only [one_div_mul_eq_div] using log_one_sub_inv_step (hy1 i hi') (hz1 i hi')
  have hdiff_pos : ∀ l, 1 ≤ l → l ≤ k →
      0 < ∑ i ∈ range l, (Real.log (y i) - Real.log (z i)) := by
    intro l hl1 hlk
    have hzp : 0 < ∏ i ∈ range l, z i := prod_pos (fun i hi => hzpos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk)))
    have hyp : 0 < ∏ i ∈ range l, y i := prod_pos (fun i hi => hypos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk)))
    have hlt := (Real.log_lt_log_iff hzp hyp).mpr (hpref l hl1 hlk)
    rw [Real.log_prod (fun i hi => (hzpos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk))).ne'),
      Real.log_prod (fun i hi => (hypos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk))).ne')] at hlt
    rw [sum_sub_distrib]
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have habel := abel_sum m (fun i => 1 / (y i - 1)) (fun i => Real.log (y i) - Real.log (z i))
  have hlast : 0 < (1 / (y m - 1)) * ∑ i ∈ range (m + 1), (Real.log (y i) - Real.log (z i)) := by
    apply mul_pos
    · have := hy1 m (by omega)
      positivity
    · exact hdiff_pos (m + 1) (by omega) le_rfl
  have hrest : 0 ≤ ∑ l ∈ range m, (1 / (y l - 1) - 1 / (y (l + 1) - 1)) *
      ∑ i ∈ range (l + 1), (Real.log (y i) - Real.log (z i)) := by
    apply sum_nonneg
    intro l hl
    have hl' := mem_range.mp hl
    apply mul_nonneg
    · have hyl : 0 < y l - 1 := by linarith [hy1 l (by omega)]
      have hyl1 : 0 < y (l + 1) - 1 := by linarith [hy1 (l + 1) (by omega)]
      have hle : y l - 1 ≤ y (l + 1) - 1 := by linarith [hymono l (l + 1) (by omega) (by omega)]
      have := one_div_le_one_div_of_le hyl hle
      linarith
    · exact (hdiff_pos (l + 1) (by omega) (by omega)).le
  rw [sum_sub_distrib] at hstep
  linarith

private lemma exists_prefix_prod_le {k : ℕ} (hk : 1 ≤ k) {z y : ℕ → ℝ}
    (hz1 : ∀ i < k, 1 < z i) (hy1 : ∀ i < k, 1 < y i)
    (hymono : ∀ i j, i ≤ j → j < k → y i ≤ y j)
    (hprod : ∏ i ∈ range k, (1 - 1 / y i) ≤ ∏ i ∈ range k, (1 - 1 / z i)) :
    ∃ l, 1 ≤ l ∧ l ≤ k ∧ ∏ i ∈ range l, y i ≤ ∏ i ∈ range l, z i := by
  by_contra h
  push Not at h
  exact not_lt_of_ge hprod (cook_lemma_strict hk hz1 hy1 hymono h)

private noncomputable def cal (r : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  if i + 1 < r then 1 + α ^ (2 ^ i) else α ^ (2 ^ i)

private lemma cal_gt_one {r : ℕ} {α : ℝ} (hα : 2 ≤ α) (i : ℕ) :
    1 < cal r α i := by
  unfold cal
  have hp : 2 ≤ α ^ (2 ^ i) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ α ^ 1 := by linarith
      _ ≤ α ^ (2 ^ i) := pow_le_pow_right₀ (by linarith) (Nat.one_le_two_pow)
  split_ifs <;> linarith

private lemma prod_cal_prefix {r : ℕ} {α : ℝ} {l : ℕ} (hl : l < r) :
    (α - 1) * ∏ i ∈ range l, cal r α i = α ^ (2 ^ l) - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, ← mul_assoc, ih (by omega)]
    have hlt : l + 1 < r := hl
    simp only [cal, hlt, ↓reduceIte]
    rw [pow_succ, pow_mul, sq]
    ring

private lemma prod_cal_full {r : ℕ} (hr : 1 ≤ r) (α : ℝ) :
    (α - 1) * ∏ i ∈ range r, cal r α i = F r α := by
  have hsplit : ∏ i ∈ range r, cal r α i = (∏ i ∈ range (r - 1), cal r α i) * cal r α (r - 1) := by
    rw [← prod_range_succ, Nat.sub_add_cancel hr]
  rw [hsplit, ← mul_assoc, prod_cal_prefix (by omega)]
  have hnot : ¬ ((r - 1) + 1 < r) := by omega
  simp only [cal, hnot, ↓reduceIte]
  rw [F_eq_sq_sub hr]
  ring

private lemma sum_two_pow (m : ℕ) : ∑ i ∈ range m, 2 ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

private lemma prod_one_sub_inv_cal {r : ℕ} (hr : 1 ≤ r) {α : ℝ} (hα : 2 ≤ α) :
    ∏ i ∈ range r, (1 - 1 / cal r α i) = (α - 1) / α := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hterm : ∀ i ∈ range (r - 1),
      1 - 1 / cal r α i = α ^ (2 ^ i) / cal r α i := by
    intro i hi
    have hi' : i + 1 < r := by have := mem_range.mp hi; omega
    simp only [cal, hi', ↓reduceIte]
    have hpos : 0 < 1 + α ^ (2 ^ i) := by positivity
    field_simp
    ring
  have hsplit : ∏ i ∈ range r, (1 - 1 / cal r α i) =
      (∏ i ∈ range (r - 1), (1 - 1 / cal r α i)) * (1 - 1 / cal r α (r - 1)) := by
    rw [← prod_range_succ, Nat.sub_add_cancel hr]
  rw [hsplit, prod_congr rfl hterm, prod_div_distrib]
  have hnum : ∏ i ∈ range (r - 1), α ^ (2 ^ i) = α ^ (2 ^ (r - 1) - 1) := by
    rw [prod_pow_eq_pow_sum, sum_two_pow]
  have hden_eq := prod_cal_prefix (r := r) (α := α) (l := r - 1) (by omega)
  have hlast_cal : cal r α (r - 1) = α ^ (2 ^ (r - 1)) := by
    have hnot : ¬ (r - 1 + 1 < r) := by omega
    simp only [cal, hnot, ↓reduceIte]
  have hpow_split : α ^ (2 ^ (r - 1)) = α * α ^ (2 ^ (r - 1) - 1) := by
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_comm]
  rw [hnum, hlast_cal]
  have hpow_ne : α ^ (2 ^ (r - 1) - 1) ≠ 0 := pow_ne_zero _ hα0.ne'
  have hsub_ne : α ^ (2 ^ (r - 1)) - 1 ≠ 0 := by
    have : 2 ≤ α ^ (2 ^ (r - 1)) := by
      calc (2 : ℝ) ≤ α ^ 1 := by simp [hα]
        _ ≤ α ^ (2 ^ (r - 1)) := pow_le_pow_right₀ (by linarith) Nat.one_le_two_pow
    linarith
  have hden_val : ∏ i ∈ range (r - 1), cal r α i = (α ^ (2 ^ (r - 1)) - 1) / (α - 1) := by
    rw [eq_div_iff hα1.ne', mul_comm]
    exact hden_eq
  rw [hden_val, hpow_split]
  have hsub_ne' : α * α ^ (2 ^ (r - 1) - 1) - 1 ≠ 0 := by rwa [← hpow_split]
  have hsub_ne'' : α ^ (2 ^ (r - 1) - 1) * α - 1 ≠ 0 := by rwa [mul_comm]
  field_simp [hsub_ne', hsub_ne'']

private lemma prod_le_one_range (n : ℕ) (f : ℕ → ℝ)
    (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i ≤ 1) :
    ∏ i ∈ range n, f i ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have hprev := ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
    have hprev0 : 0 ≤ ∏ i ∈ range n, f i := prod_nonneg (fun i hi => h0 i (by have := mem_range.mp hi; omega))
    have hfn0 := h0 n (by omega)
    have hfn1 := h1 n (by omega)
    nlinarith

private lemma usual_bound :
    ∀ r : ℕ, 1 ≤ r →
    ∀ (a b : ℕ), 1 ≤ a → a < b →
    ∀ (y : ℕ → ℕ), (∀ i < r, 2 ≤ y i) →
    (∀ i j, i ≤ j → j < r → y i ≤ y j) →
    (∏ i ∈ range r, (1 - 1 / (y i : ℝ))) ≤ (a : ℝ) / b →
    (a : ℝ) / b < (∏ i ∈ range (r - 1), (1 - 1 / (y i : ℝ))) →
    (a : ℝ) * ∏ i ∈ range r, (y i : ℝ) ≤ F r ((a : ℝ) + 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr a b ha hab y hy2 hymono hle hgt
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hα : (2 : ℝ) ≤ (a : ℝ) + 1 := by linarith
    have hfrac : (a : ℝ) / b ≤ ((a : ℝ) + 1 - 1) / ((a : ℝ) + 1) := by
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      rw [add_sub_cancel_right]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hab'
    have hprod_le : ∏ i ∈ range r, (1 - 1 / (y i : ℝ)) ≤
        ∏ i ∈ range r, (1 - 1 / cal r ((a : ℝ) + 1) i) := by
      rw [prod_one_sub_inv_cal hr hα]
      exact hle.trans hfrac
    obtain ⟨l, hl1, hlr, hpref⟩ := exists_prefix_prod_le (z := cal r ((a : ℝ) + 1)) (y := fun i => (y i : ℝ)) hr
      (fun i _ => cal_gt_one hα i)
      (fun i hi => by exact_mod_cast (show 1 < y i by have := hy2 i hi; omega))
      (fun i j hij hj => by exact_mod_cast hymono i j hij hj)
      hprod_le
    rcases eq_or_lt_of_le hlr with rfl | hlt
    · have hfull := prod_cal_full hr ((a : ℝ) + 1)
      rw [add_sub_cancel_right] at hfull
      calc (a : ℝ) * ∏ i ∈ range l, (y i : ℝ)
          ≤ (a : ℝ) * ∏ i ∈ range l, cal l ((a : ℝ) + 1) i :=
            mul_le_mul_of_nonneg_left hpref (by positivity)
        _ = F l ((a : ℝ) + 1) := hfull
    · let a' : ℕ := a * ∏ i ∈ range l, y i
      let b' : ℕ := b * ∏ i ∈ range l, (y i - 1)
      have hy_pos : ∀ i ∈ range r, 0 < y i := fun i hi => by have := hy2 i (mem_range.mp hi); omega
      have hy_sub_pos : ∀ i ∈ range r, 0 < y i - 1 := fun i hi => by have := hy2 i (mem_range.mp hi); omega
      have h1sub_eq : ∀ i ∈ range r, (1 - 1 / (y i : ℝ)) = ((y i - 1 : ℕ) : ℝ) / (y i : ℝ) := by
        intro i hi
        have h2 := hy2 i (mem_range.mp hi)
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hyne : (y i : ℝ) ≠ 0 := by exact_mod_cast (show y i ≠ 0 by omega)
        field_simp
      have hpref_prod_eq : ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) =
          (∏ i ∈ range l, ((y i - 1 : ℕ) : ℝ)) / (∏ i ∈ range l, (y i : ℝ)) := by
        rw [← prod_div_distrib]
        exact prod_congr rfl (fun i hi => h1sub_eq i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))
      have hpref_pos : 0 < ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) :=
        prod_pos (fun i hi => by
          have h2 : (2 : ℝ) ≤ y i := by exact_mod_cast hy2 i (lt_trans (mem_range.mp hi) hlt)
          rw [sub_pos, div_lt_one (by linarith)]; linarith)
      have hmid_le : ∏ i ∈ range (r - 1), (1 - 1 / (y i : ℝ)) ≤
          ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) := by
        have hsplit : r - 1 = l + (r - 1 - l) := by omega
        rw [hsplit, prod_range_add]
        have htail_le : ∏ i ∈ range (r - 1 - l), (1 - 1 / (y (l + i) : ℝ)) ≤ 1 := by
          apply prod_le_one_range
          · intro i hi
            have h2 : (2 : ℝ) ≤ y (l + i) := by exact_mod_cast hy2 (l + i) (by omega)
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          · intro i hi
            have h2 : (2 : ℝ) ≤ y (l + i) := by exact_mod_cast hy2 (l + i) (by omega)
            linarith [show (0 : ℝ) < 1 / (y (l + i) : ℝ) by positivity]
        nlinarith
      have hgt_pref : (a : ℝ) / b < ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) := lt_of_lt_of_le hgt hmid_le
      have ha'1 : 1 ≤ a' := by
        apply Nat.mul_pos (by omega)
        exact Finset.prod_pos (fun i hi => hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))
      have ha'b' : a' < b' := by
        have hR : (a' : ℝ) < (b' : ℝ) := by
          simp only [a', b', Nat.cast_mul, Nat.cast_prod]
          rw [hpref_prod_eq] at hgt_pref
          have hden1 : 0 < ∏ i ∈ range l, (y i : ℝ) :=
            prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))
          rw [div_lt_div_iff₀ hbR hden1] at hgt_pref
          linarith
        exact_mod_cast hR
      have htail_eq : (a' : ℝ) / b' = ((a : ℝ) / b) / (∏ i ∈ range l, (1 - 1 / (y i : ℝ))) := by
        simp only [a', b', Nat.cast_mul, Nat.cast_prod, hpref_prod_eq]
        have hden1 : (∏ i ∈ range l, (y i : ℝ)) ≠ 0 :=
          (prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))).ne'
        have hden2 : (∏ i ∈ range l, ((y i - 1 : ℕ) : ℝ)) ≠ 0 :=
          (prod_pos (fun i hi => by exact_mod_cast hy_sub_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))).ne'
        field_simp
      have htail_le : ∏ i ∈ range (r - l), (1 - 1 / (y (l + i) : ℝ)) ≤ (a' : ℝ) / b' := by
        rw [htail_eq, le_div_iff₀ hpref_pos, mul_comm, ← prod_range_add, Nat.add_sub_of_le hlt.le]
        exact hle
      have htail_gt : (a' : ℝ) / b' < ∏ i ∈ range (r - l - 1), (1 - 1 / (y (l + i) : ℝ)) := by
        rw [htail_eq, div_lt_iff₀ hpref_pos, mul_comm, ← prod_range_add,
          show l + (r - l - 1) = r - 1 by omega]
        exact hgt
      have hsub := ih (r - l) (by omega) (by omega) a' b' ha'1 ha'b'
        (fun i => y (l + i))
        (fun i hi => hy2 (l + i) (by omega))
        (fun i j hij hj => hymono (l + i) (l + j) (by omega) (by omega))
        htail_le htail_gt
      have hprod_split : (a : ℝ) * ∏ i ∈ range r, (y i : ℝ) =
          (a' : ℝ) * ∏ i ∈ range (r - l), (y (l + i) : ℝ) := by
        have hr_eq : r = l + (r - l) := by omega
        conv_lhs => rw [hr_eq, prod_range_add]
        simp only [a', Nat.cast_mul, Nat.cast_prod]
        ring
      have ha'_bound : (a' : ℝ) + 1 ≤ ((a : ℝ) + 1) ^ (2 ^ l) := by
        have hcal_pref := prod_cal_prefix (r := r) (α := (a : ℝ) + 1) hlt
        rw [add_sub_cancel_right] at hcal_pref
        have ha'_le : (a' : ℝ) ≤ (a : ℝ) * ∏ i ∈ range l, cal r ((a : ℝ) + 1) i := by
          simp only [a', Nat.cast_mul, Nat.cast_prod]
          exact mul_le_mul_of_nonneg_left hpref (by positivity)
        linarith
      calc (a : ℝ) * ∏ i ∈ range r, (y i : ℝ)
          = (a' : ℝ) * ∏ i ∈ range (r - l), (y (l + i) : ℝ) := hprod_split
        _ ≤ F (r - l) ((a' : ℝ) + 1) := hsub
        _ ≤ F (r - l) (((a : ℝ) + 1) ^ (2 ^ l)) :=
            F_mono (by omega) (by exact_mod_cast (show 1 ≤ a' + 1 by omega)) ha'_bound
        _ = F r ((a : ℝ) + 1) := by
            rw [F_pow_two_pow (by omega), Nat.sub_add_cancel hlt.le]

private lemma stone_theorem1 {m : ℕ} (hm : 1 ≤ m) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    {y : ℕ → ℕ} (hy2 : ∀ i < m, 2 ≤ y i)
    (hymono : ∀ i j, i ≤ j → j < m → y i ≤ y j)
    (hle : (∏ i ∈ range m, (1 - 1 / (y i : ℝ))) ≤ (a : ℝ) / ((a : ℝ) + d))
    (hgt : (a : ℝ) / ((a : ℝ) + d) < (∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)))) :
    ∃ κ, 1 ≤ κ ∧ κ ≤ m ∧
      (∏ i ∈ range κ, (y i : ℝ) ≤ ∏ i ∈ range κ, cal m (((a : ℝ) + d) / d) i) ∧
      (∀ T : ℝ, 1 ≤ T → (d : ℝ) * (((a : ℝ) + d) / d) ^ (2 ^ κ) ≤ T ^ (2 ^ κ) →
        (a : ℝ) * ∏ i ∈ range m, (y i : ℝ) ≤ F m T) := by
  set α : ℝ := ((a : ℝ) + d) / d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα2 : 2 ≤ α := by
    rw [show α = ((a : ℝ) + d) / d from rfl, le_div_iff₀ hd0]
    have hda' : (d : ℝ) ≤ a := by exact_mod_cast hda
    linarith
  have hα_sub : α - 1 = (a : ℝ) / d := by
    dsimp only [α]
    field_simp
    ring
  have hcal_prod : ∏ i ∈ range m, (1 - 1 / cal m α i) = (a : ℝ) / ((a : ℝ) + d) := by
    rw [prod_one_sub_inv_cal hm hα2, hα_sub]
    dsimp only [α]
    field_simp
  obtain ⟨κ, hκ1, hκm, hκpref⟩ := exists_prefix_prod_le (z := cal m α) (y := fun i => (y i : ℝ)) hm
    (fun i _ => cal_gt_one hα2 i)
    (fun i hi => by exact_mod_cast (show 1 < y i by have := hy2 i hi; omega))
    (fun i j hij hj => by exact_mod_cast hymono i j hij hj)
    (by rw [hcal_prod]; exact hle)
  refine ⟨κ, hκ1, hκm, hκpref, ?_⟩
  intro T hT hbound
  rcases eq_or_lt_of_le hκm with rfl | hκlt
  · have hfull := prod_cal_full hm α
    rw [hα_sub] at hfull
    have ha_eq : (a : ℝ) * ∏ i ∈ range κ, cal κ α i = (d : ℝ) * F κ α := by
      have : (a : ℝ) / d * ∏ i ∈ range κ, cal κ α i = F κ α := hfull
      have h' := congrArg (fun t => (d : ℝ) * t) this
      rw [← mul_assoc, mul_div_cancel₀ _ hd0.ne'] at h'
      exact h'
    calc (a : ℝ) * ∏ i ∈ range κ, (y i : ℝ)
        ≤ (a : ℝ) * ∏ i ∈ range κ, cal κ α i :=
          mul_le_mul_of_nonneg_left hκpref (by positivity)
      _ = (d : ℝ) * F κ α := ha_eq
      _ ≤ F κ T := mul_F_le_F hm hd1 (by linarith) hT hbound
  · let a' : ℕ := a * ∏ i ∈ range κ, y i
    let b' : ℕ := (a + d) * ∏ i ∈ range κ, (y i - 1)
    have hy_pos : ∀ i ∈ range m, 0 < y i := fun i hi => by have := hy2 i (mem_range.mp hi); omega
    have hy_sub_pos : ∀ i ∈ range m, 0 < y i - 1 := fun i hi => by have := hy2 i (mem_range.mp hi); omega
    have h1sub_eq : ∀ i ∈ range m, (1 - 1 / (y i : ℝ)) = ((y i - 1 : ℕ) : ℝ) / (y i : ℝ) := by
      intro i hi
      have h2 := hy2 i (mem_range.mp hi)
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hyne : (y i : ℝ) ≠ 0 := by exact_mod_cast (show y i ≠ 0 by omega)
      field_simp
    have hpref_prod_eq : ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) =
        (∏ i ∈ range κ, ((y i - 1 : ℕ) : ℝ)) / (∏ i ∈ range κ, (y i : ℝ)) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl (fun i hi => h1sub_eq i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))
    have hpref_pos : 0 < ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) :=
      prod_pos (fun i hi => by
        have h2 : (2 : ℝ) ≤ y i := by exact_mod_cast hy2 i (lt_trans (mem_range.mp hi) hκlt)
        rw [sub_pos, div_lt_one (by linarith)]; linarith)
    have hmid_le : ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)) ≤
        ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) := by
      have hsplit : m - 1 = κ + (m - 1 - κ) := by omega
      rw [hsplit, prod_range_add]
      have htail_le : ∏ i ∈ range (m - 1 - κ), (1 - 1 / (y (κ + i) : ℝ)) ≤ 1 := by
        apply prod_le_one_range
        · intro i hi
          have h2 : (2 : ℝ) ≤ y (κ + i) := by exact_mod_cast hy2 (κ + i) (by omega)
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
        · intro i hi
          have h2 : (2 : ℝ) ≤ y (κ + i) := by exact_mod_cast hy2 (κ + i) (by omega)
          linarith [show (0 : ℝ) < 1 / (y (κ + i) : ℝ) by positivity]
      nlinarith
    have hgt_pref : (a : ℝ) / ((a : ℝ) + d) < ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) :=
      lt_of_lt_of_le hgt hmid_le
    have ha'1 : 1 ≤ a' := by
      apply Nat.mul_pos (by omega)
      exact Finset.prod_pos (fun i hi => hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))
    have ha'b' : a' < b' := by
      have hR : (a' : ℝ) < (b' : ℝ) := by
        simp only [a', b', Nat.cast_mul, Nat.cast_add, Nat.cast_prod]
        rw [hpref_prod_eq] at hgt_pref
        have hden1 : 0 < ∏ i ∈ range κ, (y i : ℝ) :=
          prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))
        rw [div_lt_div_iff₀ (by positivity) hden1] at hgt_pref
        linarith
      exact_mod_cast hR
    have htail_eq : (a' : ℝ) / b' = ((a : ℝ) / ((a : ℝ) + d)) / (∏ i ∈ range κ, (1 - 1 / (y i : ℝ))) := by
      simp only [a', b', Nat.cast_mul, Nat.cast_add, Nat.cast_prod, hpref_prod_eq]
      have hden1 : (∏ i ∈ range κ, (y i : ℝ)) ≠ 0 :=
        (prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))).ne'
      have hden2 : (∏ i ∈ range κ, ((y i - 1 : ℕ) : ℝ)) ≠ 0 :=
        (prod_pos (fun i hi => by exact_mod_cast hy_sub_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))).ne'
      field_simp
    have htail_le : ∏ i ∈ range (m - κ), (1 - 1 / (y (κ + i) : ℝ)) ≤ (a' : ℝ) / b' := by
      rw [htail_eq, le_div_iff₀ hpref_pos, mul_comm, ← prod_range_add, Nat.add_sub_of_le hκlt.le]
      exact hle
    have htail_gt : (a' : ℝ) / b' < ∏ i ∈ range (m - κ - 1), (1 - 1 / (y (κ + i) : ℝ)) := by
      rw [htail_eq, div_lt_iff₀ hpref_pos, mul_comm, ← prod_range_add,
        show κ + (m - κ - 1) = m - 1 by omega]
      exact hgt
    have hsub := usual_bound (m - κ) (by omega) a' b' ha'1 ha'b'
      (fun i => y (κ + i))
      (fun i hi => hy2 (κ + i) (by omega))
      (fun i j hij hj => hymono (κ + i) (κ + j) (by omega) (by omega))
      htail_le htail_gt
    have hprod_split : (a : ℝ) * ∏ i ∈ range m, (y i : ℝ) =
        (a' : ℝ) * ∏ i ∈ range (m - κ), (y (κ + i) : ℝ) := by
      have hm_eq : m = κ + (m - κ) := by omega
      conv_lhs => rw [hm_eq, prod_range_add]
      simp only [a', Nat.cast_mul, Nat.cast_prod]
      ring
    have ha'_bound : (a' : ℝ) + 1 ≤ T ^ (2 ^ κ) := by
      have hcal_pref := prod_cal_prefix (r := m) (α := α) hκlt
      rw [hα_sub] at hcal_pref
      have ha_cal : (a : ℝ) * ∏ i ∈ range κ, cal m α i = (d : ℝ) * (α ^ (2 ^ κ) - 1) := by
        have h' := congrArg (fun t => (d : ℝ) * t) hcal_pref
        rw [← mul_assoc, mul_div_cancel₀ _ hd0.ne'] at h'
        exact h'
      have ha'_le : (a' : ℝ) ≤ (a : ℝ) * ∏ i ∈ range κ, cal m α i := by
        simp only [a', Nat.cast_mul, Nat.cast_prod]
        exact mul_le_mul_of_nonneg_left hκpref (by positivity)
      linarith
    calc (a : ℝ) * ∏ i ∈ range m, (y i : ℝ)
        = (a' : ℝ) * ∏ i ∈ range (m - κ), (y (κ + i) : ℝ) := hprod_split
      _ ≤ F (m - κ) ((a' : ℝ) + 1) := hsub
      _ ≤ F (m - κ) (T ^ (2 ^ κ)) :=
          F_mono (by omega) (by exact_mod_cast (show 1 ≤ a' + 1 by omega)) ha'_bound
      _ = F m T := by
          rw [F_pow_two_pow (by omega), Nat.sub_add_cancel hκlt.le]

private lemma prod_cal_le_ratio_mul_pow {m κ : ℕ} (hκ1 : 1 ≤ κ) (hκm : κ ≤ m)
    {α : ℝ} (hα : 2 ≤ α) :
    ∏ i ∈ range κ, cal m α i ≤ α ^ (2 ^ κ) / (α - 1) := by
  have hα1 : 0 < α - 1 := by linarith
  rw [le_div_iff₀ hα1, mul_comm]
  rcases eq_or_lt_of_le hκm with rfl | hlt
  · rw [prod_cal_full hκ1 α, F]
    have : 0 ≤ α ^ (2 ^ (κ - 1)) := by positivity
    linarith
  · rw [prod_cal_prefix hlt]
    linarith

private lemma bernoulli_sub (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hnx : 0 ≤ (n : ℝ) * x * x := by positivity
    nlinarith

private lemma four_mul_le_two_pow_pred {s : ℕ} (hs : 6 ≤ s) :
    4 * s ≤ 2 ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [h1, pow_succ]
    omega

private lemma half_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hinv : Real.log (1 / (1 + x)) ≤ 1 / (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [one_div, Real.log_inv, ← one_div] at hinv
  have hfrac : 1 / (1 + x) - 1 ≤ -(x / 2) := by
    rw [div_sub_one hpos.ne']
    have h1 : 1 - (1 + x) = -x := by ring
    rw [h1, neg_div]
    have hle : x / 2 ≤ x / (1 + x) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith
    linarith
  linarith

end OddPerfectLeastPrime

open OddPerfectLeastPrime Finset

theorem Conjectures.OddPerfect.LeastPrimeRadicalPrefix :
(
by
  classical
  exact
    let product := fun A : Finset ℕ => ∏ p ∈ A, (1 - (1 : ℚ) / p)
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℕ) (hne : A.Nonempty),
      (∀ p ∈ A, 5 ≤ p ∧ p.Prime) →
      product A ≤ 1 / 2 → (1 : ℚ) / 2 < product (A.erase (A.max' hne)) →
      let p : ℝ := A.min' hne
      let t := min (if 5 ∈ A then (8/5 : ℝ) else 3/2) (1 + C*Real.log p/p)
      (∏ q ∈ A, (q : ℝ)) ≤ t ^ (2 ^ A.card) - t ^ (2 ^ (A.card - 1))
) := by
  classical
  dsimp only
  refine ⟨20, by norm_num, ?_⟩
  intro A hne hA hleQ hgtQ
  set pNat : ℕ := A.min' hne
  set p : ℝ := (pNat : ℝ)
  set t0 : ℝ := if 5 ∈ A then (8 / 5 : ℝ) else 3 / 2
  set t1 : ℝ := 1 + 20 * Real.log p / p
  by_cases hcmp : t0 ≤ t1
  · rw [min_eq_left hcmp]
    have hbaseQ := Conjectures.OddPerfect.RoughStartRadicalPrefix A hne hA hleQ hgtQ
    have hbaseR : ((∏ q ∈ A, (q : ℚ) : ℚ) : ℝ) ≤
        (((if 5 ∈ A then (8 / 5 : ℚ) else 3 / 2) ^ (2 ^ A.card) -
          (if 5 ∈ A then (8 / 5 : ℚ) else 3 / 2) ^ (2 ^ (A.card - 1)) : ℚ) : ℝ) := by
      exact_mod_cast hbaseQ
    by_cases h5 : 5 ∈ A
    · simp only [t0, h5, ↓reduceIte] at hbaseR ⊢
      simpa using hbaseR
    · simp only [t0, h5, ↓reduceIte] at hbaseR ⊢
      simpa using hbaseR
  · push Not at hcmp
    rw [min_eq_right hcmp.le]
    have hp_mem : pNat ∈ A := A.min'_mem hne
    have hp_ge5 : 5 ≤ pNat := (hA pNat hp_mem).1
    have hp_ge5R : (5 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast hp_ge5
    have hp_posR : (0 : ℝ) < p := by linarith
    have hlog5 : (1 : ℝ) < Real.log 5 := by
      have hexp : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact hexp
    have hlogp_gt1 : (1 : ℝ) < Real.log p :=
      lt_of_lt_of_le hlog5 (Real.log_le_log (by norm_num) hp_ge5R)
    have ht0_le : t0 ≤ 8 / 5 := by
      dsimp only [t0]
      split_ifs <;> norm_num
    have hx_lt : 20 * Real.log p / p < 3 / 5 := by
      dsimp only [t1] at hcmp
      linarith
    have hp_ge34 : 34 ≤ pNat := by
      have h20p : 20 / p < 3 / 5 := by
        have h1 : 20 / p < 20 * Real.log p / p := by
          rw [div_lt_div_iff_of_pos_right hp_posR]
          linarith
        exact lt_trans h1 hx_lt
      have hpR : (33 : ℝ) < p := by
        rw [div_lt_iff₀ hp_posR] at h20p
        linarith
      have hpNat33 : 33 < pNat := by dsimp only [p] at hpR; exact_mod_cast hpR
      omega
    -- Sort A into pseq
    let k := A.card
    let e : Fin k ↪o ℕ := A.orderEmbOfFin rfl
    let pseq : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else 0
    have he_mem : ∀ i : Fin k, e i ∈ A := fun i => A.orderEmbOfFin_mem rfl i
    have he_surj : ∀ q ∈ A, ∃ j : Fin k, e j = q := by
      intro q hq
      have : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hq
      exact this
    have hk1 : 1 ≤ k := hne.card_pos
    have hprod_A_eq : ∀ f : ℕ → ℝ, ∏ q ∈ A, f q = ∏ i ∈ range k, f (pseq i) := by
      intro f
      have hset : A = (range k).image pseq := by
        ext q
        simp only [mem_image, mem_range]
        constructor
        · intro hq
          obtain ⟨j, rfl⟩ := he_surj q hq
          exact ⟨j.val, j.isLt, by simp [pseq, j.isLt]⟩
        · rintro ⟨i, hi, rfl⟩
          simp only [pseq, hi, ↓reduceDIte]
          exact he_mem ⟨i, hi⟩
      rw [hset, prod_image]
      intro i hi j hj hij
      have hik := mem_range.mp hi
      have hjk := mem_range.mp hj
      simp only [pseq, hik, hjk, ↓reduceDIte] at hij
      exact congrArg Fin.val (e.injective hij)
    have hmax_eq : A.max' hne = e ⟨k - 1, by omega⟩ := by
      apply le_antisymm
      · apply max'_le
        intro q hq
        obtain ⟨j, rfl⟩ := he_surj q hq
        exact e.monotone (show j ≤ ⟨k - 1, by omega⟩ by show j.val ≤ k - 1; have := j.isLt; omega)
      · exact le_max' A _ (he_mem ⟨k - 1, by omega⟩)
    have hprod_erase_eq : ∀ f : ℕ → ℝ,
        ∏ q ∈ A.erase (A.max' hne), f q = ∏ i ∈ range (k - 1), f (pseq i) := by
      intro f
      have hset : A.erase (A.max' hne) = (range (k - 1)).image pseq := by
        ext x
        simp only [mem_erase, mem_image, mem_range]
        constructor
        · rintro ⟨hne_max, hxA⟩
          obtain ⟨j, rfl⟩ := he_surj x hxA
          refine ⟨j.val, ?_, by simp [pseq, j.isLt]⟩
          by_contra hge
          have hjlt := j.isLt
          have hjlast : j = ⟨k - 1, by omega⟩ := by
            apply Fin.ext; change j.val = k - 1; omega
          exact hne_max (by rw [hmax_eq, hjlast])
        · rintro ⟨i, hi, rfl⟩
          have hik : i < k := by omega
          simp only [pseq, hik, ↓reduceDIte]
          refine ⟨?_, he_mem ⟨i, hik⟩⟩
          rw [hmax_eq]
          exact (e.strictMono (show (⟨i, hik⟩ : Fin k) < ⟨k - 1, by omega⟩ by simp; omega)).ne
      rw [hset, prod_image]
      intro i hi j hj hij
      have hik : i < k := by have := mem_range.mp hi; omega
      have hjk : j < k := by have := mem_range.mp hj; omega
      simp only [pseq, hik, hjk, ↓reduceDIte] at hij
      exact congrArg Fin.val (e.injective hij)
    have hleR : ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) ≤ 1 / 2 := by
      have hQ : ((∏ q ∈ A, (1 - (1 : ℚ) / q) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hleQ
      simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_ofNat] at hQ
      rwa [hprod_A_eq] at hQ
    have hgtR : (1 : ℝ) / 2 < ∏ i ∈ range (k - 1), (1 - 1 / (pseq i : ℝ)) := by
      have hQ : ((1 / 2 : ℚ) : ℝ) < ((∏ q ∈ A.erase (A.max' hne), (1 - (1 : ℚ) / q) : ℚ) : ℝ) := by
        exact_mod_cast hgtQ
      simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_ofNat] at hQ
      rwa [hprod_erase_eq] at hQ
    have hpseq_ge_p : ∀ i < k, pNat ≤ pseq i := by
      intro i hi
      simp only [pseq, hi, ↓reduceDIte]
      exact A.min'_le _ (he_mem ⟨i, hi⟩)
    have hpseq_mono : ∀ i j, i ≤ j → j < k → pseq i ≤ pseq j := by
      intro i j hij hj
      have hi : i < k := by omega
      simp only [pseq, hi, hj, ↓reduceDIte]
      exact e.monotone (show (⟨i, hi⟩ : Fin k) ≤ ⟨j, hj⟩ by exact hij)
    -- Lower bound k via Bernoulli inequality: pNat <= 2 * k
    have hp_le_2k : pNat ≤ 2 * k := by
      have h1 : (1 - 1 / p) ^ k ≤ ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) := by
        calc (1 - 1 / p) ^ k = ∏ _i ∈ range k, (1 - 1 / p) := by rw [prod_const, card_range]
          _ ≤ ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) := by
              apply Finset.prod_le_prod₀
              · intro _ _
                rw [sub_nonneg, div_le_one hp_posR]
                linarith
              · intro i hi
                have hpi : p ≤ (pseq i : ℝ) := by dsimp only [p]; exact_mod_cast hpseq_ge_p i (mem_range.mp hi)
                have := one_div_le_one_div_of_le hp_posR hpi
                linarith
      have hbern : 1 - (k : ℝ) * (1 / p) ≤ (1 - 1 / p) ^ k :=
        bernoulli_sub k (by positivity) (by rw [div_le_one hp_posR]; linarith)
      have hcomb : 1 - (k : ℝ) / p ≤ 1 / 2 := by
        have : (k : ℝ) * (1 / p) = (k : ℝ) / p := by ring
        linarith
      have hpR : p ≤ 2 * (k : ℝ) := by
        have h2 : 1 / 2 ≤ (k : ℝ) / p := by linarith
        rw [le_div_iff₀ hp_posR] at h2
        linarith
      dsimp only [p] at hpR
      exact_mod_cast hpR
    -- Choose s = Nat.log 2 pNat + 1
    let s : ℕ := Nat.log 2 pNat + 1
    have hs_ge6 : 6 ≤ s := by
      have hlog5_nat : 5 ≤ Nat.log 2 pNat :=
        Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 5 ≤ pNat)
      omega
    have hp_le_2s : pNat ≤ 2 ^ s :=
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) pNat).le
    have h2spred_le_p : 2 ^ (s - 1) ≤ pNat := by
      have hsub : s - 1 = Nat.log 2 pNat := by omega
      rw [hsub]
      exact Nat.pow_log_le_self 2 (by omega)
    have h2s_le_2p : 2 ^ s ≤ 2 * pNat := by
      have hs_eq : s = (s - 1) + 1 := by omega
      rw [hs_eq, pow_succ, mul_comm]
      omega
    have h4s_le_p : 4 * s ≤ pNat :=
      le_trans (four_mul_le_two_pow_pred hs_ge6) h2spred_le_p
    have hs_lt_k : s < k := by omega
    -- Peel off the first s primes into Stone's Theorem 1
    let m : ℕ := k - s
    have hm1 : 1 ≤ m := by omega
    let y : ℕ → ℕ := fun j => pseq (s + j)
    have hy2 : ∀ j < m, 2 ≤ y j := fun j hj => by
      dsimp only [y]
      have := hpseq_ge_p (s + j) (by omega)
      omega
    have hymono : ∀ i j, i ≤ j → j < m → y i ≤ y j := fun i j hij hj =>
      hpseq_mono (s + i) (s + j) (by omega) (by omega)
    let a : ℕ := ∏ i ∈ range s, pseq i
    let b : ℕ := 2 * ∏ i ∈ range s, (pseq i - 1)
    have hpseq_pos : ∀ i ∈ range s, 0 < pseq i := fun i hi => by
      have := hpseq_ge_p i (by have := mem_range.mp hi; omega); omega
    have hpseq_sub_pos : ∀ i ∈ range s, 0 < pseq i - 1 := fun i hi => by
      have := hpseq_ge_p i (by have := mem_range.mp hi; omega); omega
    have ha1 : 1 ≤ a := Finset.prod_pos hpseq_pos
    have hpref_eq : ∏ i ∈ range s, (1 - 1 / (pseq i : ℝ)) = (b : ℝ) / (2 * (a : ℝ)) := by
      have hterm : ∀ i ∈ range s, 1 - 1 / (pseq i : ℝ) = ((pseq i - 1 : ℕ) : ℝ) / (pseq i : ℝ) := by
        intro i hi
        have hge := hpseq_ge_p i (by have := mem_range.mp hi; omega)
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hne0 : (pseq i : ℝ) ≠ 0 := by exact_mod_cast (show pseq i ≠ 0 by omega)
        field_simp
      rw [prod_congr rfl hterm, prod_div_distrib]
      simp only [a, b, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
      have ha_ne : (∏ i ∈ range s, (pseq i : ℝ)) ≠ 0 :=
        (prod_pos (fun i hi => by exact_mod_cast hpseq_pos i hi)).ne'
      field_simp
    have hpref_ge : (3 : ℝ) / 4 ≤ ∏ i ∈ range s, (1 - 1 / (pseq i : ℝ)) := by
      have h1 : (1 - 1 / p) ^ s ≤ ∏ i ∈ range s, (1 - 1 / (pseq i : ℝ)) := by
        calc (1 - 1 / p) ^ s = ∏ _i ∈ range s, (1 - 1 / p) := by rw [prod_const, card_range]
          _ ≤ ∏ i ∈ range s, (1 - 1 / (pseq i : ℝ)) := by
              apply Finset.prod_le_prod₀
              · intro _ _
                rw [sub_nonneg, div_le_one hp_posR]
                linarith
              · intro i hi
                have hpi : p ≤ (pseq i : ℝ) := by
                  dsimp only [p]
                  exact_mod_cast hpseq_ge_p i (by have := mem_range.mp hi; omega)
                have := one_div_le_one_div_of_le hp_posR hpi
                linarith
      have hbern : 1 - (s : ℝ) * (1 / p) ≤ (1 - 1 / p) ^ s :=
        bernoulli_sub s (by positivity) (by rw [div_le_one hp_posR]; linarith)
      have hs_div : (s : ℝ) * (1 / p) ≤ 1 / 4 := by
        have h4sR : 4 * (s : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast h4s_le_p
        rw [mul_one_div, div_le_iff₀ hp_posR]
        linarith
      linarith
    have h3a_le_2b : 3 * a ≤ 2 * b := by
      have hR : (3 : ℝ) * a ≤ 2 * b := by
        rw [hpref_eq] at hpref_ge
        have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a)] at hpref_ge
        linarith
      exact_mod_cast hR
    have hb_lt_2a : b ≤ 2 * a := by
      dsimp only [a, b]
      have hprod_le : ∏ i ∈ range s, (pseq i - 1) ≤ ∏ i ∈ range s, pseq i :=
        Finset.prod_le_prod fun i _ => Nat.sub_le _ _
      omega
    let d : ℕ := b - a
    have hd1 : 1 ≤ d := by omega
    have hda : d ≤ a := by omega
    have ha_le_2d : a ≤ 2 * d := by omega
    have had_eq : (a : ℝ) + d = (b : ℝ) := by
      have hnat : a + d = b := by omega
      exact_mod_cast hnat
    have hle_tail : ∏ j ∈ range m, (1 - 1 / (y j : ℝ)) ≤ (a : ℝ) / ((a : ℝ) + d) := by
      have hk_eq : k = s + m := by omega
      have hsplit := hleR
      rw [hk_eq, prod_range_add, hpref_eq, ← had_eq] at hsplit
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have had0 : (0 : ℝ) < (a : ℝ) + d := by positivity
      rw [le_div_iff₀ had0]
      have h' := mul_le_mul_of_nonneg_left hsplit (show (0 : ℝ) ≤ 2 * a by positivity)
      have hcancel : (2 * (a : ℝ)) * (((a : ℝ) + d) / (2 * a) * ∏ j ∈ range m, (1 - 1 / (pseq (s + j) : ℝ))) =
          ((a : ℝ) + d) * ∏ j ∈ range m, (1 - 1 / (y j : ℝ)) := by
        dsimp only [y]; field_simp
      rw [hcancel] at h'
      linarith
    have hgt_tail : (a : ℝ) / ((a : ℝ) + d) < ∏ j ∈ range (m - 1), (1 - 1 / (y j : ℝ)) := by
      have hk_eq : k - 1 = s + (m - 1) := by omega
      have hsplit := hgtR
      rw [hk_eq, prod_range_add, hpref_eq, ← had_eq] at hsplit
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have had0 : (0 : ℝ) < (a : ℝ) + d := by positivity
      rw [div_lt_iff₀ had0]
      have h' := mul_lt_mul_of_pos_left hsplit (show (0 : ℝ) < 2 * a by positivity)
      have hcancel : (2 * (a : ℝ)) * (((a : ℝ) + d) / (2 * a) * ∏ j ∈ range (m - 1), (1 - 1 / (pseq (s + j) : ℝ))) =
          ((a : ℝ) + d) * ∏ j ∈ range (m - 1), (1 - 1 / (y j : ℝ)) := by
        dsimp only [y]; field_simp
      rw [hcancel] at h'
      linarith
    obtain ⟨κ, hκ1, hκm, hκpref, hstone⟩ :=
      stone_theorem1 hm1 ha1 hd1 hda hy2 hymono hle_tail hgt_tail
    set α : ℝ := ((a : ℝ) + d) / d
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hα2 : 2 ≤ α := by
      rw [show α = ((a : ℝ) + d) / d from rfl, le_div_iff₀ hd0]
      have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
      linarith
    have hα_le3 : α ≤ 3 := by
      rw [show α = ((a : ℝ) + d) / d from rfl, div_le_iff₀ hd0]
      have ha2dR : (a : ℝ) ≤ 2 * d := by exact_mod_cast ha_le_2d
      linarith
    have hpref_pow : ∏ j ∈ range κ, (y j : ℝ) ≤ α ^ (2 ^ κ) := by
      have h1 := prod_cal_le_ratio_mul_pow hκ1 hκm hα2
      have h2 : α ^ (2 ^ κ) / (α - 1) ≤ α ^ (2 ^ κ) := div_le_self (by positivity) (by linarith)
      exact hκpref.trans (h1.trans h2)
    -- Bound d^κ <= α^(s * 2^κ) via pseq(s - 1)
    let ps : ℕ := pseq (s - 1)
    have hd_le_ps : (d : ℝ) ≤ (ps : ℝ) ^ s := by
      have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
      have ha_le : (a : ℝ) ≤ (ps : ℝ) ^ s := by
        simp only [a, Nat.cast_prod]
        calc ∏ i ∈ range s, (pseq i : ℝ)
            ≤ ∏ _i ∈ range s, (ps : ℝ) := by
              apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
              intro i hi
              have hi' := mem_range.mp hi
              exact_mod_cast hpseq_mono i (s - 1) (by omega) (by omega)
          _ = (ps : ℝ) ^ s := by rw [prod_const, card_range]
      exact hdaR.trans ha_le
    have hps_pow_le : (ps : ℝ) ^ κ ≤ α ^ (2 ^ κ) := by
      have h1 : (ps : ℝ) ^ κ ≤ ∏ j ∈ range κ, (y j : ℝ) := by
        calc (ps : ℝ) ^ κ = ∏ _j ∈ range κ, (ps : ℝ) := by rw [prod_const, card_range]
          _ ≤ ∏ j ∈ range κ, (y j : ℝ) := by
              apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
              intro j hj
              have hj' : j < m := lt_of_lt_of_le (mem_range.mp hj) hκm
              exact_mod_cast hpseq_mono (s - 1) (s + j) (by omega) (by omega)
      exact h1.trans hpref_pow
    have hd_pow_le : (d : ℝ) ^ κ ≤ α ^ (s * 2 ^ κ) := by
      calc (d : ℝ) ^ κ ≤ ((ps : ℝ) ^ s) ^ κ := pow_le_pow_left₀ (by positivity) hd_le_ps κ
        _ = ((ps : ℝ) ^ κ) ^ s := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (α ^ (2 ^ κ)) ^ s := pow_le_pow_left₀ (by positivity) hps_pow_le s
        _ = α ^ (s * 2 ^ κ) := by rw [← pow_mul, mul_comm]
    -- Show 3^(s + 1) <= t1^(2^s)
    have ht1_ge1 : (1 : ℝ) ≤ t1 := by
      dsimp only [t1]
      have : 0 ≤ 20 * Real.log p / p := by positivity
      linarith
    have h3_le_t1 : (3 : ℝ) ^ (s + 1) ≤ t1 ^ (2 ^ s) := by
      have h3_le_12p2 : (3 : ℝ) ^ (s + 1) ≤ 12 * p ^ 2 := by
        have h34 : (3 : ℝ) ^ s ≤ (4 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
        have h4eq : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2sR : (2 : ℝ) ^ s ≤ 2 * p := by dsimp only [p]; exact_mod_cast h2s_le_2p
        have hsq : ((2 : ℝ) ^ s) ^ 2 ≤ (2 * p) ^ 2 := pow_le_pow_left₀ (by positivity) h2sR 2
        calc (3 : ℝ) ^ (s + 1) = 3 * (3 : ℝ) ^ s := by rw [pow_succ, mul_comm]
          _ ≤ 3 * (4 : ℝ) ^ s := by linarith
          _ = 3 * ((2 : ℝ) ^ s) ^ 2 := by rw [h4eq]
          _ ≤ 3 * (2 * p) ^ 2 := by linarith
          _ = 12 * p ^ 2 := by ring
      have h12p2_le_p10 : 12 * p ^ 2 ≤ p ^ 10 := by
        have hp34R : (34 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast hp_ge34
        have hp2_pos : (0 : ℝ) ≤ p ^ 2 := by positivity
        have h12_le : (12 : ℝ) ≤ p ^ 8 := by
          calc (12 : ℝ) ≤ 34 := by norm_num
            _ ≤ p ^ 1 := by simp [hp34R]
            _ ≤ p ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc 12 * p ^ 2 ≤ p ^ 8 * p ^ 2 := mul_le_mul_of_nonneg_right h12_le hp2_pos
          _ = p ^ 10 := by rw [← pow_add]
      have hp10_le_t1p : p ^ 10 ≤ t1 ^ pNat := by
        have ht1_pos : (0 : ℝ) < t1 := by linarith
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        have hx0 : 0 ≤ 20 * Real.log p / p := by positivity
        have hx1 : 20 * Real.log p / p ≤ 1 := by linarith
        have hlog_t1 : (20 * Real.log p / p) / 2 ≤ Real.log t1 :=
          half_mul_le_log_one_add hx0 hx1
        have hmul : p * ((20 * Real.log p / p) / 2) ≤ (pNat : ℝ) * Real.log t1 :=
          mul_le_mul_of_nonneg_left hlog_t1 hp_posR.le
        have hsimp : p * ((20 * Real.log p / p) / 2) = 10 * Real.log p := by
          field_simp
          ring
        rw [hsimp] at hmul
        push_cast
        linarith
      have ht1p_le_t1s : t1 ^ pNat ≤ t1 ^ (2 ^ s) :=
        pow_le_pow_right₀ ht1_ge1 hp_le_2s
      exact h3_le_12p2.trans (h12p2_le_p10.trans (hp10_le_t1p.trans ht1p_le_t1s))
    -- Apply Stone's Theorem 1 with T = t1^(2^s)
    set T : ℝ := t1 ^ (2 ^ s)
    have hT1 : (1 : ℝ) ≤ T := one_le_pow₀ ht1_ge1
    have hα_le_T : α ^ (s + κ) ≤ T ^ κ := by
      have hsk : s + κ ≤ κ * (s + 1) := by
        have : s ≤ κ * s := Nat.le_mul_of_pos_left s (by omega)
        linarith
      calc α ^ (s + κ) ≤ (3 : ℝ) ^ (s + κ) := pow_le_pow_left₀ (by linarith) hα_le3 _
        _ ≤ (3 : ℝ) ^ (κ * (s + 1)) := pow_le_pow_right₀ (by norm_num) hsk
        _ = ((3 : ℝ) ^ (s + 1)) ^ κ := by rw [mul_comm, pow_mul]
        _ ≤ T ^ κ := pow_le_pow_left₀ (by positivity) h3_le_t1 κ
    have hstone_cond : (d : ℝ) * α ^ (2 ^ κ) ≤ T ^ (2 ^ κ) := by
      refine le_of_pow_le_pow_left₀ (by omega : κ ≠ 0) (by positivity) ?_
      calc ((d : ℝ) * α ^ (2 ^ κ)) ^ κ
          = (d : ℝ) ^ κ * (α ^ (2 ^ κ)) ^ κ := mul_pow _ _ _
        _ ≤ α ^ (s * 2 ^ κ) * (α ^ (2 ^ κ)) ^ κ :=
            mul_le_mul_of_nonneg_right hd_pow_le (by positivity)
        _ = (α ^ (s + κ)) ^ (2 ^ κ) := by
            rw [← pow_mul, ← pow_add, ← pow_mul]
            congr 1; ring
        _ ≤ (T ^ κ) ^ (2 ^ κ) := pow_le_pow_left₀ (by positivity) hα_le_T _
        _ = (T ^ (2 ^ κ)) ^ κ := by rw [← pow_mul T κ (2 ^ κ), ← pow_mul T (2 ^ κ) κ, mul_comm]
    have hmain := hstone T hT1 hstone_cond
    have hFT : F m T = t1 ^ (2 ^ k) - t1 ^ (2 ^ (k - 1)) := by
      dsimp only [T]
      rw [F_pow_two_pow hm1]
      have hms : m + s = k := by omega
      rw [hms, F]
    have hprod_A_real : (∏ q ∈ A, (q : ℝ)) = (a : ℝ) * ∏ j ∈ range m, (y j : ℝ) := by
      rw [hprod_A_eq (fun q => (q : ℝ))]
      have hk_eq : k = s + m := by omega
      rw [hk_eq, prod_range_add]
      simp only [a, y, Nat.cast_prod]
    rw [hprod_A_real, ← hFT]
    exact hmain
