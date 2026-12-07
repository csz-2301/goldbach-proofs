import Mathlib
import Conjectures.Cuts.Task405ad22f3ddbf08b772029c0
import Conjectures.Cuts.Taskab70c3fc1420bf39af00120b

namespace MK63ea67f6M23

noncomputable def M0 : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))

noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (p : ℝ)

def LB (x : ℝ) : Prop := Real.log (Real.log x) + M0 - 2964e-9 / Real.log x ≤ S ⌈x⌉₊

def UH (x : ℝ) : Prop := S ⌈x⌉₊ ≤ Real.log (Real.log x) + M0 + 6836e-9 / Real.log x

def UM (x : ℝ) : Prop := S ⌈x⌉₊ ≤ Real.log (Real.log x) + M0 + (2 : ℝ) / (√x * Real.log x)

noncomputable def EH (x : ℝ) : ℝ := if x > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x else if Real.log x > (10 : ℝ) then (2 : ℝ) / (√x * Real.log x) else if Real.log x > 8.9 then 1614e-6 else (1 : ℝ)

def UP (x : ℝ) : Prop := S ⌈x⌉₊ ≤ Real.log (Real.log x) + M0 + EH x

def LBN (n : ℕ) : Prop := Real.log (Real.log (n : ℝ)) + M0 - 2964e-9 / Real.log (n : ℝ) ≤ S n

def UHN (n : ℕ) : Prop := S (n + 1) ≤ Real.log (Real.log (n : ℝ)) + M0 + 6836e-9 / Real.log (n : ℝ)

def UMN (n : ℕ) : Prop := S (n + 1) ≤ Real.log (Real.log (n : ℝ)) + M0 + (2 : ℝ) / (√(n : ℝ) * Real.log (n : ℝ))

def LBC (x : ℝ) : Prop := Real.log (Real.log (⌈x⌉₊ : ℝ)) + M0 - 2964e-9 / Real.log x ≤ S ⌈x⌉₊

theorem exp10_gt : (22026 : ℝ) < Real.exp 10 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : (22026 : ℝ) < (2.7182818283 : ℝ) ^ 10 := by norm_num
  linarith

theorem exp10_lt : Real.exp 10 < (22027 : ℝ) := by
  have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have h4 : (2.7182818286 : ℝ) ^ 10 < 22027 := by norm_num
  linarith

theorem pow_le_exp_nat (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul]; simp
  rw [h2]
  exact pow_le_pow_left₀ (by norm_num) h1 k

theorem log_gt_ten {x : ℝ} (h : Real.exp 10 < x) : Real.log x > 10 := by
  have h0 : 0 < x := lt_trans (Real.exp_pos 10) h
  exact (Real.lt_log_iff_exp_lt h0).mpr h

theorem S_mono {m n : ℕ} (h : m ≤ n) : S m ≤ S n := by
  unfold S
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 h, hp.2⟩
  · intro p _ _
    positivity

theorem ceil_eq_succ {n : ℕ} {x : ℝ} (h1 : (n : ℝ) < x) (h2 : x ≤ (n : ℝ) + 1) : ⌈x⌉₊ = n + 1 := by
  rw [Nat.ceil_eq_iff (by omega)]
  constructor
  · simpa using h1
  · push_cast; exact h2

theorem gl_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Real.log (Real.log a) - 2964e-9 / Real.log a ≤ Real.log (Real.log b) - 2964e-9 / Real.log b := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have h1 : Real.log (Real.log a) ≤ Real.log (Real.log b) := Real.log_le_log hla hlab
  have h2 : 2964e-9 / Real.log b ≤ 2964e-9 / Real.log a :=
    div_le_div_of_nonneg_left (by norm_num) hla hlab
  linarith

theorem LB_of_LBN {x : ℝ} (hx : 1 < x) (h : LBN ⌈x⌉₊) : LB x := by
  unfold LBN at h; unfold LB
  have := gl_mono hx (Nat.le_ceil x)
  linarith

theorem LBN_of_LB {n : ℕ} (h : LB (n : ℝ)) : LBN n := by
  unfold LB at h; unfold LBN
  rwa [Nat.ceil_natCast] at h

theorem LBC_of_LBN {x : ℝ} (hx : 1 < x) (h : LBN ⌈x⌉₊) : LBC x := by
  unfold LBN at h; unfold LBC
  have hla : 0 < Real.log x := Real.log_pos hx
  have hlab : Real.log x ≤ Real.log (⌈x⌉₊ : ℝ) := Real.log_le_log (by linarith) (Nat.le_ceil x)
  have h2 : 2964e-9 / Real.log (⌈x⌉₊ : ℝ) ≤ 2964e-9 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hla hlab
  linarith

theorem LBN_of_LBC {n : ℕ} (h : LBC (n : ℝ)) : LBN n := by
  unfold LBC at h; unfold LBN
  rwa [Nat.ceil_natCast] at h

theorem fh_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log a) + 6836e-9 / Real.log a ≤ Real.log (Real.log b) + 6836e-9 / Real.log b := by
  have ha0 : 0 < a := by linarith
  have he : Real.exp 1 < a := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) ha
  have hu1 : 1 < Real.log a := by rwa [Real.lt_log_iff_exp_lt ha0]
  have hu : 0 < Real.log a := by linarith
  have huv : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hv : 0 < Real.log b := by linarith
  have h1 : 1 - Real.log a / Real.log b ≤ Real.log (Real.log b) - Real.log (Real.log a) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne', inv_div] at this
    exact this
  have hnn : 0 ≤ 1 - Real.log a / Real.log b := sub_nonneg.mpr ((div_le_one hv).mpr huv)
  have hc : 6836e-9 / Real.log a ≤ 1 := (div_le_one hu).mpr (le_trans (by norm_num) hu1.le)
  have hid : 6836e-9 / Real.log a - 6836e-9 / Real.log b =
      6836e-9 / Real.log a * (1 - Real.log a / Real.log b) := by
    field_simp
  have := mul_le_of_le_one_left hnn hc
  linarith

theorem fm_mono {s t : ℝ} (hs : (22026 : ℝ) ≤ s) (hst : s ≤ t) :
    Real.log (Real.log s) + (2 : ℝ) / (√s * Real.log s) ≤ Real.log (Real.log t) + (2 : ℝ) / (√t * Real.log t) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have he9 : Real.exp 9 < 22026 := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h2 : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : Real.exp 1 ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have h4 : (2.7182818286 : ℝ) ^ 9 < 22026 := by norm_num
    linarith
  have hLs : 9 < Real.log s := by
    rw [Real.lt_log_iff_exp_lt hs0]; linarith
  have hLst : Real.log s ≤ Real.log t := Real.log_le_log hs0 hst
  set Ls := Real.log s with hLsdef
  set Lt := Real.log t with hLtdef
  have hLs0 : 0 < Ls := by linarith
  have hLt0 : 0 < Lt := by linarith
  set y := Lt - Ls with hy
  have hy0 : 0 ≤ y := by linarith
  set a := √s with ha
  set b := √t with hb
  have ha148 : 148 ≤ a := by
    rw [ha, Real.le_sqrt (by norm_num) hs0.le]; nlinarith
  have hab : a ≤ b := Real.sqrt_le_sqrt hst
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hr : 1 - y / 2 ≤ a / b := by
    have hdiv : a / b = √(s / t) := by rw [ha, hb, Real.sqrt_div' s ht0.le]
    have hlog : Real.log (s / t) = -y := by
      rw [Real.log_div hs0.ne' ht0.ne', hy]; ring
    have hexp : √(s / t) = Real.exp (-y / 2) := by
      have hpos : 0 < √(s / t) := Real.sqrt_pos.mpr (div_pos hs0 ht0)
      rw [← Real.exp_log hpos, Real.log_sqrt (div_pos hs0 ht0).le, hlog]
    rw [hdiv, hexp]
    have := Real.add_one_le_exp (-y / 2)
    linarith
  have h1 : y / Lt ≤ Real.log Lt - Real.log Ls := by
    have hq : 0 < Lt / Ls := div_pos hLt0 hLs0
    have := Real.one_sub_inv_le_log_of_pos hq
    rw [Real.log_div hLt0.ne' hLs0.ne', inv_div] at this
    have e : 1 - Ls / Lt = y / Lt := by
      rw [hy]; field_simp
    linarith
  have h2 : 2 / (a * Ls) - 2 / (b * Lt) ≤ y / Lt := by
    have key : (2 / (a * Ls) - 2 / (b * Lt)) * Lt = (2 / a) * (1 - a / b + y / Ls) := by
      rw [hy]; field_simp; ring
    have hbound : (2 / a) * (1 - a / b + y / Ls) ≤ y := by
      have hya : y / Ls ≤ y / 9 := div_le_div_of_nonneg_left hy0 (by norm_num) hLs.le
      have h2a : 2 / a ≤ 2 / 148 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha148
      have hin : 1 - a / b + y / Ls ≤ y / 2 + y / 9 := by linarith
      have hin0 : 0 ≤ 1 - a / b + y / Ls := by
        have : a / b ≤ 1 := (div_le_one hb0).mpr hab
        have : 0 ≤ y / Ls := div_nonneg hy0 hLs0.le
        linarith
      calc (2 / a) * (1 - a / b + y / Ls) ≤ (2 / 148) * (y / 2 + y / 9) := by
            apply mul_le_mul h2a hin hin0 (by norm_num)
        _ ≤ y := by nlinarith
    have : (2 / (a * Ls) - 2 / (b * Lt)) * Lt ≤ y := by rw [key]; exact hbound
    rw [le_div_iff₀ hLt0]
    exact this
  linarith

theorem pred_lt {x : ℝ} (hx : 1 < x) : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x ∧ ⌈x⌉₊ - 1 + 1 = ⌈x⌉₊ := by
  have hc : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil x
    rw [h0] at this
    norm_num at this
    linarith)
  have h1 : ⌈x⌉₊ - 1 + 1 = ⌈x⌉₊ := by omega
  refine ⟨?_, h1⟩
  have h2 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h1
    simpa using this
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

theorem UH_of_UHN {x : ℝ} (hx : 4 < x) (h : UHN (⌈x⌉₊ - 1)) : UH x := by
  unfold UHN at h; unfold UH
  obtain ⟨hlt, h1⟩ := pred_lt (by linarith : 1 < x)
  rw [h1] at h
  have h3 : (3 : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    have h4 : (4 : ℕ) < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hx)
    have : 3 ≤ ⌈x⌉₊ - 1 := by omega
    exact_mod_cast this
  have := fh_mono h3 hlt.le
  linarith

theorem UM_of_UMN {x : ℝ} (hx : 22026 < x) (h : UMN (⌈x⌉₊ - 1)) : UM x := by
  unfold UMN at h; unfold UM
  obtain ⟨hlt, h1⟩ := pred_lt (by linarith : 1 < x)
  rw [h1] at h
  have h3 : (22026 : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    have h4 : (22026 : ℕ) < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hx)
    have : 22026 ≤ ⌈x⌉₊ - 1 := by omega
    exact_mod_cast this
  have := fm_mono h3 hlt.le
  linarith

theorem UH_of_shift {x : ℝ} (hx : 4 < x)
    (h : S ⌈x⌉₊ ≤ Real.log (Real.log ((⌈x⌉₊ - (1 : ℕ) : ℕ) : ℝ)) + M0 + 6836e-9 / Real.log ((⌈x⌉₊ - (1 : ℕ) : ℕ) : ℝ)) : UH x := by
  apply UH_of_UHN hx
  unfold UHN
  rw [(pred_lt (by linarith : 1 < x)).2]
  exact h

theorem UM_of_shift {x : ℝ} (hx : 22026 < x)
    (h : S ⌈x⌉₊ ≤ Real.log (Real.log ((⌈x⌉₊ - (1 : ℕ) : ℕ) : ℝ)) + M0 + (2 : ℝ) / (√((⌈x⌉₊ - (1 : ℕ) : ℕ) : ℝ) * Real.log ((⌈x⌉₊ - (1 : ℕ) : ℕ) : ℝ))) : UM x := by
  apply UM_of_UMN hx
  unfold UMN
  rw [(pred_lt (by linarith : 1 < x)).2]
  exact h

theorem e19_lt_exp100 : (10 : ℝ) ^ (19 : ℕ) < Real.exp 100 := by
  have h5 : (10 : ℝ) < Real.exp 5 := by
    have h := pow_le_exp_nat 5
    have h3 : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
    rw [h3] at h
    have h4 : (2 : ℝ) ^ (5 : ℕ) = 32 := by norm_num
    rw [h4] at h
    linarith
  have h100 : Real.exp 100 = Real.exp 5 ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h100]
  calc (10 : ℝ) ^ (19 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ < Real.exp 5 ^ 20 := pow_lt_pow_left₀ h5 (by norm_num) (by norm_num)

theorem log_le_of_le_exp {x y : ℝ} (h0 : 0 < x) (h : x ≤ Real.exp y) : Real.log x ≤ y :=
  (Real.log_le_iff_le_exp h0).mpr h

theorem LB_of_named {x : ℝ} (h : Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ S ⌈x⌉₊) : LB x := by
  unfold LB
  rw [show (2964e-9 : ℝ) = (2.964e-6 : ℝ) by norm_num]
  exact h

theorem named_of_LB {x : ℝ} (h : LB x) : Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ S ⌈x⌉₊ := by
  unfold LB at h
  rw [show (2964e-9 : ℝ) = (2.964e-6 : ℝ) by norm_num] at h
  exact h

theorem UH_of_named {x : ℝ} (h : S ⌈x⌉₊ ≤ Real.log (Real.log x) + M0 + (6.836e-6 : ℝ) / Real.log x) : UH x := by
  unfold UH
  rw [show (6836e-9 : ℝ) = (6.836e-6 : ℝ) by norm_num]
  exact h

theorem named_of_UH {x : ℝ} (h : UH x) : S ⌈x⌉₊ ≤ Real.log (Real.log x) + M0 + (6.836e-6 : ℝ) / Real.log x := by
  unfold UH at h
  rw [show (6836e-9 : ℝ) = (6.836e-6 : ℝ) by norm_num] at h
  exact h

theorem le_of_right_limit {c n : ℝ} {F : ℝ → ℝ} (hF : ContinuousAt F n)
    (h : ∀ x : ℝ, n < x → x ≤ n + 1 → c ≤ F x) : c ≤ F n := by
  have ht : Filter.Tendsto F (nhdsWithin n (Set.Ioi n)) (nhds (F n)) :=
    hF.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  have hmem : Set.Ioc n (n + 1) ∈ nhdsWithin n (Set.Ioi n) := Ioc_mem_nhdsGT (by linarith)
  filter_upwards [hmem] with x hx
  exact h x hx.1 hx.2

theorem UHN_of_UH {n : ℕ} (hn : 2 ≤ n) (h : ∀ x : ℝ, (n : ℝ) < x → x ≤ (n : ℝ) + 1 → UH x) : UHN n := by
  unfold UHN
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hc1 : ContinuousAt Real.log (n : ℝ) := Real.continuousAt_log (by linarith)
  have hc : ContinuousAt (fun x : ℝ => Real.log (Real.log x) + M0 + 6836e-9 / Real.log x) (n : ℝ) :=
    ((hc1.log hlog.ne').add continuousAt_const).add (continuousAt_const.div hc1 hlog.ne')
  refine le_of_right_limit (F := fun x : ℝ => Real.log (Real.log x) + M0 + 6836e-9 / Real.log x) hc ?_
  intro x hx1 hx2
  have := h x hx1 hx2
  unfold UH at this
  rwa [ceil_eq_succ hx1 hx2] at this

theorem UMN_of_UM {n : ℕ} (hn : 2 ≤ n) (h : ∀ x : ℝ, (n : ℝ) < x → x ≤ (n : ℝ) + 1 → UM x) : UMN n := by
  unfold UMN
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hc1 : ContinuousAt Real.log (n : ℝ) := Real.continuousAt_log (by linarith)
  have hc2 : ContinuousAt (fun x : ℝ => √x) (n : ℝ) := Real.continuous_sqrt.continuousAt
  have hc : ContinuousAt (fun x : ℝ => Real.log (Real.log x) + M0 + (2 : ℝ) / (√x * Real.log x)) (n : ℝ) :=
    ((hc1.log hlog.ne').add continuousAt_const).add
      (continuousAt_const.div (hc2.mul hc1) (mul_pos hsq hlog).ne')
  refine le_of_right_limit (F := fun x : ℝ => Real.log (Real.log x) + M0 + (2 : ℝ) / (√x * Real.log x)) hc ?_
  intro x hx1 hx2
  have := h x hx1 hx2
  unfold UM at this
  rwa [ceil_eq_succ hx1 hx2] at this

theorem UP_of_UH {x : ℝ} (h : (10 : ℝ) ^ (12 : ℕ) < x) (hu : UH x) : UP x := by
  unfold UH at hu; unfold UP EH
  rw [if_pos h]
  exact hu

theorem UH_of_UP {x : ℝ} (h : (10 : ℝ) ^ (12 : ℕ) < x) (hu : UP x) : UH x := by
  unfold UP EH at hu; unfold UH
  rw [if_pos h] at hu
  exact hu

theorem UP_of_UM {x : ℝ} (h1 : Real.exp 10 < x) (h2 : x ≤ (10 : ℝ) ^ (12 : ℕ)) (hu : UM x) : UP x := by
  unfold UM at hu; unfold UP EH
  rw [if_neg (not_lt.mpr h2), if_pos (log_gt_ten h1)]
  exact hu

theorem UM_of_UP {x : ℝ} (h1 : Real.exp 10 < x) (h2 : x ≤ (10 : ℝ) ^ (12 : ℕ)) (hu : UP x) : UM x := by
  unfold UP EH at hu; unfold UM
  rw [if_neg (not_lt.mpr h2), if_pos (log_gt_ten h1)] at hu
  exact hu

theorem S_succ_of_not_prime {n : ℕ} (h : ¬ Nat.Prime n) : S (n + 1) = S n := by
  unfold S
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

theorem S_succ_of_prime {n : ℕ} (h : Nat.Prime n) : S (n + 1) = S n + (1 : ℝ) / (n : ℝ) := by
  unfold S
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h, Finset.sum_insert (by simp), add_comm]

theorem LB_at_1e12 (h : LB ((10 : ℝ) ^ (12 : ℕ) + 1)) : LB ((10 : ℝ) ^ (12 : ℕ)) := by
  unfold LB at h ⊢
  have e1 : ⌈((10 : ℝ) ^ (12 : ℕ) + 1)⌉₊ = 10 ^ 12 + 1 := by
    have : ((10 : ℝ) ^ (12 : ℕ) + 1) = ((10 ^ 12 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
  have e2 : ⌈((10 : ℝ) ^ (12 : ℕ))⌉₊ = 10 ^ 12 := by
    have : ((10 : ℝ) ^ (12 : ℕ)) = ((10 ^ 12 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
  have hnp : ¬ Nat.Prime (10 ^ 12) := by norm_num
  rw [e1, S_succ_of_not_prime hnp] at h
  rw [e2]
  have := gl_mono (a := (10 : ℝ) ^ (12 : ℕ)) (b := (10 : ℝ) ^ (12 : ℕ) + 1) (by norm_num) (by norm_num)
  linarith

theorem UMN_22026 (h : UM (22028 : ℝ)) : UMN 22026 := by
  unfold UM at h; unfold UMN
  have e1 : ⌈(22028 : ℝ)⌉₊ = 22027 + 1 := by
    have : (22028 : ℝ) = ((22028 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  have hp : Nat.Prime 22027 := by norm_num
  rw [e1, S_succ_of_prime hp] at h
  have hmono : (2 : ℝ) / (√(22028 : ℝ) * Real.log (22028 : ℝ)) ≤ (2 : ℝ) / (√((22026 : ℕ) : ℝ) * Real.log ((22026 : ℕ) : ℝ)) := by
    have hc : ((22026 : ℕ) : ℝ) = (22026 : ℝ) := by norm_num
    rw [hc]
    have h1 : √(22026 : ℝ) ≤ √(22028 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.log (22026 : ℝ) ≤ Real.log (22028 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
    have h3 : 0 < √(22026 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have h4 : 0 < Real.log (22026 : ℝ) := Real.log_pos (by norm_num)
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos h3 h4)
    exact mul_le_mul h1 h2 h4.le (by linarith)
  have hll : Real.log (Real.log (22028 : ℝ)) ≤ Real.log (Real.log ((22026 : ℕ) : ℝ)) + 1 / (22027 : ℝ) := by
    have hc : ((22026 : ℕ) : ℝ) = (22026 : ℝ) := by norm_num
    rw [hc]
    have he4 : Real.exp 4 < 22026 := by
      have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have h3 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      have h4 : (2.7182818286 : ℝ) ^ 4 < 22026 := by norm_num
      linarith
    have h4 : 4 < Real.log (22026 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact he4
    have h5 : Real.log (22028 : ℝ) - Real.log (22026 : ℝ) ≤ 22028 / 22026 - 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 22028 / 22026 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at this
      exact this
    have hpos : 0 < Real.log (22028 : ℝ) := Real.log_pos (by norm_num)
    have h6 : Real.log (Real.log (22028 : ℝ)) - Real.log (Real.log (22026 : ℝ)) ≤
        Real.log (22028 : ℝ) / Real.log (22026 : ℝ) - 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos hpos (by linarith : (0 : ℝ) < Real.log (22026 : ℝ)))
      rw [Real.log_div hpos.ne' (by linarith)] at this
      exact this
    have h7 : Real.log (22028 : ℝ) / Real.log (22026 : ℝ) - 1 ≤ (1 / 44052 : ℝ) := by
      have hne : Real.log (22026 : ℝ) ≠ 0 := by linarith
      rw [div_sub_one hne, div_le_iff₀ (by linarith)]
      have h9 : (1 / 44052 : ℝ) * 4 ≤ 1 / 44052 * Real.log (22026 : ℝ) :=
        mul_le_mul_of_nonneg_left h4.le (by norm_num)
      have h10 : (22028 / 22026 - 1 : ℝ) = 1 / 44052 * 4 := by norm_num
      linarith
    have h8 : (1 / 44052 : ℝ) ≤ 1 / 22027 := by norm_num
    linarith
  have hcast : ((22027 : ℕ) : ℝ) = (22027 : ℝ) := by norm_num
  rw [hcast] at h
  show S (22026 + 1) ≤ _
  linarith

end MK63ea67f6M23

theorem Conjectures.Cuts.Task63ea67f602b30f267663471d : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp (10 : ℝ) < x4 → x4 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7 ∧ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7 ≤ Real.log (Real.log x4) + x1 + x3 x4) := by
  have f1 : ∀ x : ℝ, Real.exp (10 : ℝ) < x → x ≤ (10 : ℝ) ^ (6 : ℕ) → MK63ea67f6M23.LB x :=
    fun x h1 h2 => (Conjectures.Cuts.Task405ad22f3ddbf08b772029c0 x h1 h2).1
  have f2 : ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) < x → x ≤ (10 : ℝ) ^ (12 : ℕ) → MK63ea67f6M23.LB x :=
    fun x h1 h2 => MK63ea67f6M23.LB_of_LBN (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100]) (Conjectures.Cuts.Taskab70c3fc1420bf39af00120b ⌈x⌉₊ (Nat.lt_ceil.mpr (by exact_mod_cast h1)) (Nat.ceil_le.mpr (by exact_mod_cast h2))).1
  have f3 : ∀ x : ℝ, Real.exp (10 : ℝ) < x → x ≤ (10 : ℝ) ^ (6 : ℕ) → MK63ea67f6M23.UM x :=
    fun x h1 h2 => (Conjectures.Cuts.Task405ad22f3ddbf08b772029c0 x h1 h2).2
  have f4 : ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) < x → x ≤ (10 : ℝ) ^ (12 : ℕ) → MK63ea67f6M23.UM x :=
    fun x h1 h2 => MK63ea67f6M23.UM_of_shift (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100]) (Conjectures.Cuts.Taskab70c3fc1420bf39af00120b ⌈x⌉₊ (Nat.lt_ceil.mpr (by exact_mod_cast h1)) (Nat.ceil_le.mpr (by exact_mod_cast h2))).2
  try dsimp only
  intro x h1 h2
  have kL : MK63ea67f6M23.LB x := by
    by_cases hc1 : x ≤ (10 : ℝ) ^ (6 : ℕ)
    · exact f1 x (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100]) hc1
    · push_neg at hc1
      exact f2 x (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100]) (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100])
  have kM : MK63ea67f6M23.UM x := by
    by_cases hc2 : x ≤ (10 : ℝ) ^ (6 : ℕ)
    · exact f3 x (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100]) hc2
    · push_neg at hc2
      exact f4 x (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100]) (by linarith [MK63ea67f6M23.exp10_gt, MK63ea67f6M23.exp10_lt, MK63ea67f6M23.e19_lt_exp100])
  exact ⟨kL, MK63ea67f6M23.UP_of_UM h1 h2 kM⟩
