import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod41
open Finset
namespace Erdos561
def noTrigBCap (b u v : ℕ) : ℕ :=
  if u = v then b / 2 else b
private lemma mul_div_bound_of_le_div {n d q : ℕ} (h : q ≤ n / d) : d * q ≤ n :=
  le_trans (Nat.mul_le_mul_left d h) (Nat.mul_div_le n d)
lemma noTrig_trigger_zero_surplus {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y) :
    let B := noTrigBCap b u v
    (2 * w + 1 - (w + 1 - x) + (B - (w + 1 - x))) / (u + 1) < x ∨
    (2 * w + 1 - (w + 1 - y) + (B - (w + 1 - y))) / (v + 1) < y := by
  intro B
  by_contra h
  push Not at h
  rcases h with ⟨hR, hB⟩
  have hR_mul : (u + 1) * x ≤ 2 * w + 1 - (w + 1 - x) + (B - (w + 1 - x)) :=
    mul_div_bound_of_le_div hR
  have hB_mul : (v + 1) * y ≤ 2 * w + 1 - (w + 1 - y) + (B - (w + 1 - y)) :=
    mul_div_bound_of_le_div hB
  rw [Nat.add_mul, one_mul] at hR_mul hB_mul
  have hR_simp : u * x ≤ w + (B - (w + 1 - x)) := by omega
  have hB_simp : v * y ≤ w + (B - (w + 1 - y)) := by omega
  have hB_le : B ≤ b := by dsimp only [B, noTrigBCap]; split_ifs <;> omega
  by_cases hu2 : u = 2
  · by_cases hv2 : v = 2
    · have hB_half : 3 * B ≤ w - 1 := by
        dsimp only [B, noTrigBCap]; rw [if_pos (by omega)]; omega
      have hx2 : 2 * x ≤ w := by
        rw [hu2] at hR_simp
        by_cases hbt : B ≤ w + 1 - x
        · have : B - (w + 1 - x) = 0 := by omega
          omega
        · omega
      have hy2 : 2 * y ≤ w := by
        rw [hv2] at hB_simp
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega
    · have hv3 : 3 ≤ v := by omega
      have hx3 : 3 * x ≤ 2 * w := by
        rw [hu2] at hR_simp
        by_cases hbt : B ≤ w + 1 - x
        · have : B - (w + 1 - x) = 0 := by omega
          omega
        · omega
      have hy3 : 3 * y ≤ w := by
        have h3y : 3 * y ≤ v * y := Nat.mul_le_mul_right y hv3
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega
  · have hu3 : 3 ≤ u := by omega
    have hx3 : 3 * x ≤ w := by
      have h3x : 3 * x ≤ u * x := Nat.mul_le_mul_right x hu3
      by_cases hbt : B ≤ w + 1 - x
      · have : B - (w + 1 - x) = 0 := by omega
        omega
      · omega
    by_cases hv2 : v = 2
    · have hy3 : 3 * y ≤ 2 * w := by
        rw [hv2] at hB_simp
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega
    · have hv3 : 3 ≤ v := by omega
      have hy3 : 3 * y ≤ w := by
        have h3y : 3 * y ≤ v * y := Nat.mul_le_mul_right y hv3
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega
def noTrigSurplus (w b u v E : ℕ) : ℕ :=
  max (if b ≤ 1 then E else 0)
    (if 3 ≤ u ∧ 3 ≤ v then (w + 3 * E + 2) / 6
     else if (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2) then (w + 6 * E + 11) / 36
     else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then E / 5
     else E / 4)
def SmartTriggerWithSurplus (w b u v x y s : ℕ) : Prop :=
  (∃ t : ℕ, t < y ∧ t ≤ 2 * w + 1 ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (u + 1) < x ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (u + 1) + t + s ≤ w) ∨
  (∃ t : ℕ, t < x ∧ t ≤ 2 * w + 1 ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (v + 1) < y ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (v + 1) + t + s ≤ w)
lemma noTrig_trigger_bstar_le_1 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : b ≤ 1)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y (x + y - 1 - w) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  have hux : (u + 1) * x ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hxQ
  have hvy : (v + 1) * y ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hyQ
  have h3x : 3 * x ≤ 2 * w + 2 := le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (by omega)
  have h3y : 3 * y ≤ 2 * w + 2 := le_trans (Nat.mul_le_mul_right y (by omega : 3 ≤ v + 1)) (by omega)
  have hEs_x : E ≤ w + 1 - x := by omega
  have hEs_y : E ≤ w + 1 - y := by omega
  set tR := w + 1 - x - E
  set tB := w + 1 - y - E
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : (u + 1) * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        mul_div_bound_of_le_div hR
      have hB_mul : (v + 1) * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        mul_div_bound_of_le_div hB
      have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
      have hzero : noTrigBCap b u v - tR = 0 ∧ noTrigBCap b u v - tB = 0 := by
        by_cases huv : u = v
        · have hB0 : noTrigBCap b u v = 0 := by unfold noTrigBCap; rw [if_pos huv]; omega
          omega
        · have h3or : 3 ≤ u ∨ 3 ≤ v := by omega
          rcases h3or with hu3 | hv3
          · have h4x : 4 * x ≤ 2 * w + 2 :=
              le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) (by omega)
            omega
          · have h4y : 4 * y ≤ 2 * w + 2 :=
              le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (by omega)
            omega
      rw [hzero.1, add_zero] at hR_mul
      rw [hzero.2, add_zero] at hB_mul
      have h3x' : 3 * x ≤ 2 * w + 1 - tR :=
        le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) hR_mul
      have h3y' : 3 * y ≤ 2 * w + 1 - tB :=
        le_trans (Nat.mul_le_mul_right y (by omega : 3 ≤ v + 1)) hB_mul
      omega
lemma noTrig_trigger_ge3_ge3 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : 3 ≤ u) (hv : 3 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((w + 3 * (x + y - 1 - w) + 2) / 6) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := (w + 3 * E + 2) / 6
  have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
  have h4x : 4 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) (mul_div_bound_of_le_div hxQ)
  have h4y : 4 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hyQ)
  have hs_x : s ≤ w + 1 - x := by omega
  have hs_y : s ≤ w + 1 - y := by omega
  set tR := w + 1 - x - s
  set tB := w + 1 - y - s
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : 4 * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) (mul_div_bound_of_le_div hR)
      have hB_mul : 4 * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hB)
      have h3x_le : 3 * x ≤ w + 3 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tR
        · have : noTrigBCap b u v - tR = 0 := by omega
          omega
        · omega
      have h3y_le : 3 * y ≤ w + 3 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tB
        · have : noTrigBCap b u v - tB = 0 := by omega
          omega
        · omega
      omega
lemma noTrig_trigger_2_ge4 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : u = 2) (hv : 4 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((w + 6 * (x + y - 1 - w) + 11) / 36) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := (w + 6 * E + 11) / 36
  have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
  have h3x : 3 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hxQ)
  have h5y : 5 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 5 ≤ v + 1)) (mul_div_bound_of_le_div hyQ)
  have hs_x : s ≤ w + 1 - x := by omega
  have hs_y : s ≤ w + 1 - y := by omega
  set tR := w + 1 - x - s
  set tB := w + 1 - y - s
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : 3 * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hR)
      have hB_mul : 5 * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        le_trans (Nat.mul_le_mul_right y (by omega : 5 ≤ v + 1)) (mul_div_bound_of_le_div hB)
      have h3x_le : 3 * x ≤ 2 * w + 6 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tR
        · have : noTrigBCap b u v - tR = 0 := by omega
          omega
        · omega
      have h4y_le : 4 * y ≤ w + 4 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tB
        · have : noTrigBCap b u v - tB = 0 := by omega
          omega
        · omega
      omega
lemma noTrig_trigger_2_3 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : u = 2) (hv : v = 3) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((x + y - 1 - w) / 5) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := E / 5
  have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
  have h3x : 3 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hxQ)
  have h4y : 4 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hyQ)
  have hs_x : s ≤ w + 1 - x := by omega
  have hs_y : s ≤ w + 1 - y := by omega
  set tR := w + 1 - x - s
  set tB := w + 1 - y - s
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : 3 * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hR)
      have hB_mul : 4 * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hB)
      have h3x_le : 3 * x ≤ 2 * w + 6 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tR
        · have : noTrigBCap b u v - tR = 0 := by omega
          omega
        · omega
      have h3y_le : 3 * y ≤ w + 3 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tB
        · have : noTrigBCap b u v - tB = 0 := by omega
          omega
        · omega
      omega
lemma noTrig_trigger_2_2 {w b u v x y : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : u = 2) (hv : v = 2) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((x + y - 1 - w) / 4) := by
  subst hu; subst hv
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := E / 4
  have hB_half : 3 * noTrigBCap b 2 2 ≤ w - 1 := by
    unfold noTrigBCap; rw [if_pos rfl]; omega
  have h3x : 3 * x ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hxQ
  have h3y : 3 * y ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hyQ
  have hq0_le : (2 * w + 1 + noTrigBCap b 2 2) / 3 + s ≤ w := by
    have hq3 : 3 * ((2 * w + 1 + noTrigBCap b 2 2) / 3) ≤ 2 * w + 1 + noTrigBCap b 2 2 :=
      Nat.mul_div_le (2 * w + 1 + noTrigBCap b 2 2) 3
    omega
  by_cases hxs : w + 1 - x < s
  · left
    refine ⟨0, by omega, by omega, ?_, ?_⟩
    · rw [Nat.sub_zero, Nat.sub_zero]; omega
    · rw [Nat.sub_zero, Nat.sub_zero, add_zero]; exact hq0_le
  · by_cases hys : w + 1 - y < s
    · right
      refine ⟨0, by omega, by omega, ?_, ?_⟩
      · rw [Nat.sub_zero, Nat.sub_zero]; omega
      · rw [Nat.sub_zero, Nat.sub_zero, add_zero]; exact hq0_le
    · push Not at hxs hys
      set tR := w + 1 - x - s
      set tB := w + 1 - y - s
      by_cases hR : (2 * w + 1 - tR + (noTrigBCap b 2 2 - tR)) / 3 < x
      · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
      · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b 2 2 - tB)) / 3 < y
        · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
        · exfalso
          push Not at hR hB
          have hR_mul : 3 * x ≤ 2 * w + 1 - tR + (noTrigBCap b 2 2 - tR) :=
            mul_div_bound_of_le_div hR
          have hB_mul : 3 * y ≤ 2 * w + 1 - tB + (noTrigBCap b 2 2 - tB) :=
            mul_div_bound_of_le_div hB
          have h4s : 4 * s ≤ E := Nat.mul_div_le E 4
          clear hxQ hyQ hq0_le hR hB h3x h3y hb
          generalize hBeq : noTrigBCap b 2 2 = B at hB_half hR_mul hB_mul
          have hR_case : 2 * x ≤ w + s ∨ x + 1 ≤ 2 * s + B := by
            by_cases hbt : B ≤ tR
            · left; have : B - tR = 0 := Nat.sub_eq_zero_of_le hbt; omega
            · right; omega
          have hB_case : 2 * y ≤ w + s ∨ y + 1 ≤ 2 * s + B := by
            by_cases hbt : B ≤ tB
            · left; have : B - tB = 0 := Nat.sub_eq_zero_of_le hbt; omega
            · right; omega
          rcases hR_case with hRA | hRB <;> rcases hB_case with hBA | hBB <;> omega
lemma smartTriggerWithSurplus_symm {w b u v x y s : ℕ}
    (h : SmartTriggerWithSurplus w b u v x y s) :
    SmartTriggerWithSurplus w b v u y x s := by
  unfold SmartTriggerWithSurplus noTrigBCap at h ⊢
  have heq : (if u = v then b / 2 else b) = (if v = u then b / 2 else b) := by
    by_cases huv : u = v
    · rw [if_pos huv, if_pos huv.symm]
    · rw [if_neg huv, if_neg (Ne.symm huv)]
  rw [heq] at h
  exact h.symm
theorem noTrig_trigger_surplus {w b u v x y : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y (noTrigSurplus w b u v (x + y - 1 - w)) := by
  set E := x + y - 1 - w
  have hmain : SmartTriggerWithSurplus w b u v x y
      (if 3 ≤ u ∧ 3 ≤ v then (w + 3 * E + 2) / 6
       else if (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2) then (w + 6 * E + 11) / 36
       else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then E / 5
       else E / 4) := by
    by_cases h33 : 3 ≤ u ∧ 3 ≤ v
    · rw [if_pos h33]
      exact noTrig_trigger_ge3_ge3 hw hb h33.1 h33.2 hx hy hsum hxQ hyQ
    · rw [if_neg h33]
      by_cases h24 : (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2)
      · rw [if_pos h24]
        rcases h24 with ⟨rfl, hv4⟩ | ⟨hu4, rfl⟩
        · exact noTrig_trigger_2_ge4 hw hb rfl hv4 hx hy hsum hxQ hyQ
        · have hsw := noTrig_trigger_2_ge4 hw hb rfl hu4 hy hx (by omega) hyQ hxQ
          have hE : y + x - 1 - w = E := by omega
          rw [hE] at hsw
          exact smartTriggerWithSurplus_symm hsw
      · rw [if_neg h24]
        by_cases h23 : (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
        · rw [if_pos h23]
          rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact noTrig_trigger_2_3 hw hb rfl rfl hx hy hsum hxQ hyQ
          · have hsw := noTrig_trigger_2_3 hw hb rfl rfl hy hx (by omega) hyQ hxQ
            have hE : y + x - 1 - w = E := by omega
            rw [hE] at hsw
            exact smartTriggerWithSurplus_symm hsw
        · rw [if_neg h23]
          have hu2 : u = 2 := by omega
          have hv2 : v = 2 := by omega
          exact noTrig_trigger_2_2 hw hb hu2 hv2 hx hy hsum hxQ hyQ
  unfold noTrigSurplus
  by_cases hb1 : b ≤ 1
  · simp only [hb1, ↓reduceIte]
    by_cases hle : E ≤ (if 3 ≤ u ∧ 3 ≤ v then (w + 3 * E + 2) / 6
        else if (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2) then (w + 6 * E + 11) / 36
        else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then E / 5
        else E / 4)
    · rwa [Nat.max_eq_right hle]
    · rw [Nat.max_eq_left (by omega)]
      exact noTrig_trigger_bstar_le_1 hw hb1 hu hv hx hy hsum hxQ hyQ
  · simp only [hb1, ↓reduceIte, Nat.zero_max]
    exact hmain
end Erdos561
end Mod41
section Mod42
open Finset
namespace Erdos561
lemma sum_Icc_split_at {D M : ℕ} (hMD : M ≤ D) (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + ∑ h ∈ Finset.Icc (M + 1) D, f h := by
  have hunion : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.sum_union hdisj]
lemma trig_C1_dpZ_arith {D M Δ E_const need eH : ℕ} (hMD : M ≤ D)
    (hBonus : need ≤ E_const) (W W' tau : ℕ → ℕ)
    (hdpZ : (∑ h ∈ Finset.Icc 1 M, W' h) + ∑ h ∈ Finset.Icc (M + 1) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hhi : ∀ h ∈ Finset.Icc (M + 1) D, W h ≤ Δ + tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  rw [sum_Icc_split_at hMD W]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have h2 : ∑ h ∈ Finset.Icc (M + 1) D, W h ≤ (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, W h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tau h) := Finset.sum_le_sum hhi
      _ = (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : D + 1 - (M + 1) = D - M := by omega
          rw [this]
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  omega
end Erdos561
end Mod42
section Mod43
open Finset
namespace Erdos561
lemma w_sub_q2_of_b {D b w₂ b₂ : ℕ} (hD5 : 5 ≤ D) (hb : 3 * b < D)
    (hw₂ : D ≤ 2 * w₂) (hb₂ : 3 * b₂ < D) :
    1 ≤ w₂ - (2 * w₂ + 1 + b₂) / 3 ∧ b ≤ 6 * (w₂ - (2 * w₂ + 1 + b₂) / 3) + 1 := by
  have h1 : 3 * ((2 * w₂ + 1 + b₂) / 3) ≤ 2 * w₂ + 1 + b₂ := Nat.mul_div_le _ 3
  omega
lemma smart_div_target {w B d z opp G_s G_o tgt : ℕ}
    (hd : 3 ≤ d) (hBw : B ≤ 2 * w + 1) (hz : 1 ≤ z) (hopp : 1 ≤ opp)
    (h0_ok : 2 * w + 1 + B < d * (z + G_s) → tgt + (2 * w + 1 + B) / d ≤ w + G_s + G_o)
    (h1_ok : 2 * w + 1 < B + d * (z + G_s) → d * (z + G_s) ≤ 2 * w + 1 + B →
      2 * tgt + B + 1 + 2 * z ≤ d * (z + G_s) + 2 * G_o ∧
      2 * w + 3 + B < d * (z + G_s) + 2 * (opp + G_o))
    (h2_ok : B + d * (z + G_s) ≤ 2 * w + 1 →
      tgt + w + 1 + z ≤ d * (z + G_s) + G_o ∧
      2 * w + 2 < d * (z + G_s) + (opp + G_o)) :
    ∃ t, t ≤ 2 * w + 1 ∧ t < opp + G_o ∧
      (2 * w + 1 - t + (B - t)) / d < z + G_s ∧
      tgt ≤ w + G_s + G_o - (2 * w + 1 - t + (B - t)) / d - t := by
  set P := d * (z + G_s)
  have hP_pos : 3 ≤ P := by
    have : 3 * 1 ≤ d * (z + G_s) := Nat.mul_le_mul hd (by omega)
    omega
  by_cases h0 : 2 * w + 1 + B < P
  · have hdiv : (2 * w + 1 + B) / d < z + G_s := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; exact h0
    have hok := h0_ok h0
    refine ⟨0, by omega, by omega, by simpa only [Nat.sub_zero] using hdiv, ?_⟩
    simp only [Nat.sub_zero]; omega
  · by_cases h1 : 2 * w + 1 < B + P
    · have ⟨ha, hb⟩ := h1_ok h1 (by omega)
      set t := (2 * w + 1 + B - P) / 2 + 1
      have h2t_hi : 2 * t ≤ 2 * w + 3 + B - P := by omega
      have h2t_lo : 2 * w + 2 + B - P ≤ 2 * t := by omega
      have ht_le_B : t ≤ B := by omega
      have hdiv : (2 * w + 1 - t + (B - t)) / d < z + G_s := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; omega
      have hdiv_le : (2 * w + 1 - t + (B - t)) / d ≤ z + G_s - 1 := by omega
      exact ⟨t, by omega, by omega, hdiv, by omega⟩
    · have ⟨ha, hb⟩ := h2_ok (by omega)
      set t := 2 * w + 2 - P
      have hBt : B < t := by omega
      have hB0 : B - t = 0 := by omega
      have hdiv : (2 * w + 1 - t + (B - t)) / d < z + G_s := by
        rw [hB0, add_zero, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; omega
      have hdiv_le : (2 * w + 1 - t + (B - t)) / d ≤ z + G_s - 1 := by omega
      exact ⟨t, by omega, by omega, hdiv, by omega⟩
lemma smart_two_tier_target {w B d z opp G_s G_o c_diff S tgt : ℕ}
    (hd : 3 ≤ d) (hBw : B ≤ 2 * w + 1) (_hz : 1 ≤ z) (hopp : 1 ≤ opp)
    (hS : S + c_diff = d * (z + G_s)) (hS_pos : 1 ≤ S)
    (h0_ok : 2 * w + 1 + B < S → tgt + (2 * w + 1 + B + c_diff) / d ≤ w + G_s + G_o)
    (h1_ok : 2 * w + 1 < B + S → S ≤ 2 * w + 1 + B →
      2 * tgt + B + 1 + 2 * z ≤ S + 2 * G_o ∧
      2 * w + 3 + B < S + 2 * (opp + G_o))
    (h2_ok : B + S ≤ 2 * w + 1 →
      tgt + w + 1 + z ≤ S + G_o ∧
      2 * w + 2 < S + (opp + G_o)) :
    ∃ t, t ≤ 2 * w + 1 ∧ t < opp + G_o ∧
      2 * w + 1 - t + (B - t) + c_diff < d * (z + G_s) ∧
      tgt ≤ w + G_s + G_o - (2 * w + 1 - t + (B - t) + c_diff) / d - t := by
  by_cases h0 : 2 * w + 1 + B < S
  · have hok := h0_ok h0
    refine ⟨0, by omega, by omega, by simp only [Nat.sub_zero]; omega, ?_⟩
    simp only [Nat.sub_zero]; omega
  · by_cases h1 : 2 * w + 1 < B + S
    · have ⟨ha, hb⟩ := h1_ok h1 (by omega)
      set t := (2 * w + 1 + B - S) / 2 + 1
      have h2t_hi : 2 * t ≤ 2 * w + 3 + B - S := by omega
      have h2t_lo : 2 * w + 2 + B - S ≤ 2 * t := by omega
      have ht_le_B : t ≤ B := by omega
      have hVlt : 2 * w + 1 - t + (B - t) + c_diff < d * (z + G_s) := by omega
      have hdiv_lt : (2 * w + 1 - t + (B - t) + c_diff) / d < z + G_s := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; exact hVlt
      exact ⟨t, by omega, by omega, hVlt, by omega⟩
    · have ⟨ha, hb⟩ := h2_ok (by omega)
      set t := 2 * w + 2 - S
      have hBt : B < t := by omega
      have hB0 : B - t = 0 := by omega
      have hVlt : 2 * w + 1 - t + (B - t) + c_diff < d * (z + G_s) := by omega
      have hdiv_lt : (2 * w + 1 - t + (B - t) + c_diff) / d < z + G_s := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; exact hVlt
      exact ⟨t, by omega, by omega, hVlt, by omega⟩
lemma multi_smart_exists_t_ge_E_u2_vge5 {w b v x y G_R G_B : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hv : 5 ≤ v)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧
      (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧
      (2 * w + 1 - t + (b - t)) / (v + 1) < y + G_B ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / (v + 1) - t) := by
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hyv : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1))
  have hy6 : 6 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 6 ≤ v + 1)) hyv
  have h6P : 6 * (y + G_B) ≤ (v + 1) * (y + G_B) := Nat.mul_le_mul_right _ (by omega)
  have hE : (x + y - 1 - w) + w + 1 = x + y := by omega
  generalize x + y - 1 - w = E at hE ⊢
  clear hx hy hyv
  by_cases hB : (2 * w + 1 < b + (v + 1) * (y + G_B) → (v + 1) * (y + G_B) ≤ 2 * w + 1 + b →
      2 * E + b + 1 + 2 * y ≤ (v + 1) * (y + G_B) + 2 * G_R) ∧
      (b + (v + 1) * (y + G_B) ≤ 2 * w + 1 → E + w + 1 + y ≤ (v + 1) * (y + G_B) + G_R)
  · right
    have hres := smart_div_target (w := w) (B := b) (d := v + 1) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := E) (by omega) (by omega) (by omega) (by omega)
      (fun _ => by
        have hdiv : (2 * w + 1 + b) / (v + 1) ≤ (2 * w + 1 + b) / 6 := Nat.div_le_div_left (by omega) (by omega)
        have h6 := Nat.mul_div_le (2 * w + 1 + b) 6; linarith)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩
  · left
    have hfail : (2 * w + 1 < b + (v + 1) * (y + G_B) ∧ (v + 1) * (y + G_B) ≤ 2 * w + 1 + b ∧
        (v + 1) * (y + G_B) + 2 * G_R < 2 * E + b + 1 + 2 * y) ∨
        (b + (v + 1) * (y + G_B) ≤ 2 * w + 1 ∧ (v + 1) * (y + G_B) + G_R < E + w + 1 + y) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    rcases hfail with ⟨hf1, hf2, hf3⟩ | ⟨hf1, hf2⟩
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; linarith)
        (fun _ _ => ⟨by linarith, by linarith⟩) (fun _ => ⟨by linarith, by linarith⟩)
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; linarith)
        (fun _ _ => ⟨by linarith, by linarith⟩) (fun _ => ⟨by linarith, by linarith⟩)
lemma multi_smart_exists_t_ge_E_u2_v4 {w b x y G_R G_B : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / 5)
    (hsum : w + 2 ≤ x + y)
    (hG : b ≤ 1 ∨ b ≤ 6 * (G_R + G_B) + 1) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧
      (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧
      (2 * w + 1 - t + (b - t)) / 5 < y + G_B ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 5 - t) := by
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy5 : 5 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy) (Nat.mul_div_le _ 5)
  have hE : (x + y - 1 - w) + w + 1 = x + y := by omega
  generalize x + y - 1 - w = E at hE ⊢
  clear hx hy
  by_cases hB : (2 * w + 1 < b + 5 * (y + G_B) → 5 * (y + G_B) ≤ 2 * w + 1 + b →
      2 * E + b + 1 + 2 * y ≤ 5 * (y + G_B) + 2 * G_R) ∧
      (b + 5 * (y + G_B) ≤ 2 * w + 1 → E + w + 1 + y ≤ 5 * (y + G_B) + G_R)
  · right
    have hres := smart_div_target (w := w) (B := b) (d := 5) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := E) (by omega) (by omega) (by omega) (by omega)
      (fun _ => by have h5 := Nat.mul_div_le (2 * w + 1 + b) 5; linarith)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩
  · left
    have hfail : (2 * w + 1 < b + 5 * (y + G_B) ∧ 5 * (y + G_B) ≤ 2 * w + 1 + b ∧
        5 * (y + G_B) + 2 * G_R < 2 * E + b + 1 + 2 * y) ∨
        (b + 5 * (y + G_B) ≤ 2 * w + 1 ∧ 5 * (y + G_B) + G_R < E + w + 1 + y) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    rcases hfail with ⟨hf1, hf2, hf3⟩ | ⟨hf1, hf2⟩
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; rcases hG with hG | hG <;> linarith)
        (fun _ _ => ⟨by rcases hG with hG | hG <;> linarith, by rcases hG with hG | hG <;> linarith⟩)
        (fun _ => ⟨by linarith, by linarith⟩)
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; rcases hG with hG | hG <;> linarith)
        (fun _ _ => ⟨by rcases hG with hG | hG <;> linarith, by rcases hG with hG | hG <;> linarith⟩)
        (fun _ => ⟨by linarith, by linarith⟩)
lemma noTrigSurplus_ge_E_of_ge3 {w b u v x y : ℕ}
    (hb : 3 * b < 2 * w) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1)) :
    x + y - 1 - w ≤ (w + 3 * (x + y - 1 - w) + 2) / 6 := by
  have hx4 : 4 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1))
      (le_trans (Nat.mul_le_mul_left (u + 1) hx) (Nat.mul_div_le _ (u + 1)))
  have hy4 : 4 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1))
      (le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1)))
  omega
end Erdos561
end Mod43
section Mod44
namespace Erdos561
lemma smart_div_target_or_fail {w B d z opp G_s G_o tgt : ℕ}
    (hd : 3 ≤ d) (hBw : B ≤ 2 * w + 1) (hz : 1 ≤ z) (hopp : 1 ≤ opp)
    (hsum : w + 2 ≤ z + opp) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < opp + G_o ∧
      (2 * w + 1 - t + (B - t)) / d < z + G_s ∧
      tgt ≤ w + G_s + G_o - (2 * w + 1 - t + (B - t)) / d - t) ∨
    (2 * w + 1 + B < d * (z + G_s) ∧ d * (w + G_s + G_o + 1) ≤ d * tgt + (2 * w + 1 + B)) ∨
    (2 * w + 1 < B + d * (z + G_s) ∧ d * (z + G_s) ≤ 2 * w + 1 + B ∧
      d * (z + G_s) + 2 * G_o < 2 * tgt + B + 1 + 2 * z) ∨
    (B + d * (z + G_s) ≤ 2 * w + 1 ∧ d * (z + G_s) + G_o < tgt + w + 1 + z) := by
  by_cases h0 : 2 * w + 1 + B < d * (z + G_s)
  · by_cases h0ok : tgt + (2 * w + 1 + B) / d ≤ w + G_s + G_o
    · left
      exact smart_div_target hd hBw hz hopp (fun _ => h0ok) (fun _ h => absurd h (by omega))
        (fun h => absurd h (by omega))
    · right; left
      have hdm := Nat.mul_div_le (2 * w + 1 + B) d
      have hlt : w + G_s + G_o + 1 ≤ tgt + (2 * w + 1 + B) / d := by omega
      have hmul : d * (w + G_s + G_o + 1) ≤ d * tgt + d * ((2 * w + 1 + B) / d) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d hlt
      exact ⟨h0, le_trans hmul (Nat.add_le_add_left hdm (d * tgt))⟩
  · by_cases h1 : 2 * w + 1 < B + d * (z + G_s)
    · by_cases h1ok : 2 * tgt + B + 1 + 2 * z ≤ d * (z + G_s) + 2 * G_o
      · left
        exact smart_div_target hd hBw hz hopp (fun h => absurd h h0)
          (fun _ _ => ⟨h1ok, by linarith⟩) (fun h => absurd h (by omega))
      · right; right; left; exact ⟨h1, by omega, by omega⟩
    · by_cases h2ok : tgt + w + 1 + z ≤ d * (z + G_s) + G_o
      · left
        exact smart_div_target hd hBw hz hopp (fun h => absurd h h0)
          (fun h _ => absurd h h1) (fun _ => ⟨h2ok, by linarith⟩)
      · right; right; right; exact ⟨by omega, by omega⟩
def PairFail22 (w _b bh E G tgt : ℕ) : Prop :=
  (w + 3 * G + 2 ≤ 3 * tgt + bh) ∨
  (9 * (w + 1 + E + G) ≤ 6 * (2 * w + 1 + bh) ∧ (w + 1 + E) + 5 * G ≤ 4 * tgt + 2 * bh) ∨
  (9 * (w + 1 + E + G) + 6 * bh ≤ 6 * (2 * w + 1) ∧ 4 * (w + 1 + E) + 8 * G ≤ 4 * (tgt + w)) ∨
  (9 * (w + 1 + E + G) ≤ 6 * (2 * w + 1) ∧ 2 * (w + 1 + E) + 7 * G ≤ 5 * tgt + 2 * bh + w)
lemma smart_pair22_or_fail {w b bh x y G_R G_B tgt : ℕ}
    (hBw : bh ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (bh - t)) / 3 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bh - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (bh - t)) / 3 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bh - t)) / 3 - t) ∨
    PairFail22 w b bh (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := bh) (d := 3) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl hBw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := bh) (d := 3) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) le_rfl hBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail22
  · left; omega
  · left; omega
  · left; omega
  · left; omega
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩
  · left; omega
  · right; right; right; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
def PairFail33 (w b E G tgt : ℕ) : Prop :=
  (2 * w + 4 * G + 3 ≤ 4 * tgt + b) ∨
  (16 * (w + 1 + E + G) ≤ 8 * (2 * w + 1 + b) ∧ 4 * (w + 1 + E) + 12 * G ≤ 8 * tgt + 4 * b) ∨
  (16 * (w + 1 + E + G) + 8 * b ≤ 8 * (2 * w + 1) ∧ 9 * (w + 1 + E) + 15 * G ≤ 6 * (tgt + w)) ∨
  (16 * (w + 1 + E + G) ≤ 8 * (2 * w + 1) ∧ 6 * (w + 1 + E) + 14 * G ≤ 8 * tgt + 3 * b + 2 * w)
lemma smart_pair33_or_fail {w b x y G_R G_B tgt : ℕ}
    (hBw : b ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (b - t)) / 4 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 4 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (b - t)) / 4 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 4 - t) ∨
    PairFail33 w b (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := b) (d := 4) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) (by omega) hBw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := b) (d := 4) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) hBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail33
  · left; omega
  · left; omega
  · left; omega
  · left; omega
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩
  · left; omega
  · right; right; right; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
def PairFail23 (w b bR bB E G tgt : ℕ) : Prop :=
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 2 * w + 4 * G + 3 ≤ 4 * tgt + bB) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 6 * (w + 1 + E) + 6 * G ≤ 3 * (2 * tgt + bB) + 2 * (2 * w + 1 + b)) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 9 * (w + 1 + E) + 3 * G ≤ 3 * (tgt + w) + 3 * (2 * w + 1 + b)) ∨
  (2 * w + 4 * G + 3 ≤ 4 * tgt + bB ∧ 4 * (w + 1 + E) + 8 * G ≤ 4 * (2 * tgt + bR) + (2 * w + 1 + b)) ∨
  (2 * w + 4 * G + 3 ≤ 4 * tgt + bB ∧ 8 * (w + 1 + E) + 4 * G ≤ 4 * (tgt + w) + 2 * (2 * w + 1 + b)) ∨
  (12 * (w + 1 + E + G) ≤ 4 * (2 * w + 1 + bR) + 3 * (2 * w + 1 + bB) ∧
    2 * (w + 1 + E) + 8 * G ≤ 6 * tgt + 2 * bR + bB) ∨
  (12 * (w + 1 + E + G) + 4 * bR + 3 * bB ≤ 7 * (2 * w + 1) ∧
    6 * (w + 1 + E) + 11 * G ≤ 5 * (tgt + w)) ∨
  (12 * (w + 1 + E + G) + 3 * bB ≤ 7 * (2 * w + 1) + 4 * bR ∧
    3 * (w + 1 + E) + 10 * G ≤ 7 * tgt + 3 * bR + w) ∨
  (12 * (w + 1 + E + G) + 4 * bR ≤ 7 * (2 * w + 1) + 3 * bB ∧
    4 * (w + 1 + E) + 10 * G ≤ 6 * tgt + 2 * bB + 2 * w)
lemma smart_pair23_or_fail {w b bR bB x y G_R G_B tgt : ℕ}
    (hbRw : bR ≤ 2 * w + 1) (hbBw : bB ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxQ : 3 * x ≤ 2 * w + 1 + b) (hyQ : 4 * y ≤ 2 * w + 1 + b) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (bB - t)) / 4 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bB - t)) / 4 - t) ∨
    PairFail23 w b bR bB (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := bR) (d := 3) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl hbRw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := bB) (d := 4) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) hbBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail23
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩
def PairFail24 (w b bR bB E G tgt : ℕ) : Prop :=
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 3 * w + 5 * G + 4 ≤ 5 * tgt + bB) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 9 * (w + 1 + E) + 6 * G ≤ 3 * (2 * tgt + bB) + 3 * (2 * w + 1 + b)) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 12 * (w + 1 + E) + 3 * G ≤ 3 * (tgt + w) + 4 * (2 * w + 1 + b)) ∨
  (3 * w + 5 * G + 4 ≤ 5 * tgt + bB ∧ 5 * (w + 1 + E) + 10 * G ≤ 5 * (2 * tgt + bR) + (2 * w + 1 + b)) ∨
  (3 * w + 5 * G + 4 ≤ 5 * tgt + bB ∧ 10 * (w + 1 + E) + 5 * G ≤ 5 * (tgt + w) + 2 * (2 * w + 1 + b)) ∨
  (15 * (w + 1 + E + G) ≤ 5 * (2 * w + 1 + bR) + 3 * (2 * w + 1 + bB) ∧
    3 * (w + 1 + E) + 11 * G ≤ 8 * tgt + 3 * bR + bB) ∨
  (15 * (w + 1 + E + G) + 5 * bR + 3 * bB ≤ 8 * (2 * w + 1) ∧
    8 * (w + 1 + E) + 14 * G ≤ 6 * (tgt + w)) ∨
  (15 * (w + 1 + E + G) + 3 * bB ≤ 8 * (2 * w + 1) + 5 * bR ∧
    4 * (w + 1 + E) + 13 * G ≤ 9 * tgt + 4 * bR + w) ∨
  (15 * (w + 1 + E + G) + 5 * bR ≤ 8 * (2 * w + 1) + 3 * bB ∧
    6 * (w + 1 + E) + 13 * G ≤ 7 * tgt + 2 * bB + 3 * w)
lemma smart_pair24_or_fail {w b bR bB x y G_R G_B tgt : ℕ}
    (hbRw : bR ≤ 2 * w + 1) (hbBw : bB ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxQ : 3 * x ≤ 2 * w + 1 + b) (hyQ : 5 * y ≤ 2 * w + 1 + b) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (bB - t)) / 5 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bB - t)) / 5 - t) ∨
    PairFail24 w b bR bB (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := bR) (d := 3) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl hbRw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := bB) (d := 5) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) hbBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail24
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩
private lemma pair_G_bon_cases {w₁ b₁ w₂ b₂ G₁ G₂ bon : ℕ}
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1)) :
    (w₁ = w₂ ∧ b₁ = 0 ∧ b₂ = 0 ∧ 1 ≤ bon) ∨
    (w₁ = w₂ ∧ b₁ = b₂ ∧ 2 ≤ bon ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1) ∨
    (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1 ∧
      ((b₁ = 0 ∧ b₂ = 0 ∧ 1 ≤ bon) ∨ 2 ≤ bon)) := by
  rcases hK with ⟨rfl, rfl, h0 | hG⟩ | hdiff
  · left; exact ⟨rfl, h0, h0, hbon1⟩
  · by_cases hb0 : b₁ = 0
    · left; exact ⟨rfl, hb0, hb0, hbon1⟩
    · right; left; exact ⟨rfl, rfl, hbon2 (Or.inl (by omega)), hG.1, hG.2⟩
  · right; right
    by_cases hb0 : b₁ = 0 ∧ b₂ = 0
    · exact ⟨hdiff.1, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2, Or.inl ⟨hb0.1, hb0.2, hbon1⟩⟩
    · exact ⟨hdiff.1, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2, Or.inr (hbon2 (by omega))⟩
set_option maxHeartbeats 600000 in
private lemma noTrig_pair_4_5_u2_same {w b bR₁ bB₁ bR₂ bB₂ E₁ E₂ G₁ G₂ bon t1 t2 : ℕ}
    (hb : 3 * b < 2 * w) (hbRB₁ : bR₁ + bB₁ ≤ b) (hbRB₂ : bR₂ + bB₂ ≤ b)
    (hE₁_hi : 12 * (w + 1 + E₁) ≤ 7 * (2 * w + 1 + b))
    (hE₂_hi : 15 * (w + 1 + E₂) ≤ 8 * (2 * w + 1 + b))
    (h1s : t1 + bon = E₂ + 1) (h2s : t2 + bon = E₁)
    (hbon : (b = 0 ∧ 1 ≤ bon) ∨ (2 ≤ bon ∧ b ≤ 6 * G₁ + 1 ∧ b ≤ 6 * G₂ + 1))
    (hf1 : PairFail23 w b bR₁ bB₁ E₁ G₁ t1)
    (hf2 : PairFail24 w b bR₂ bB₂ E₂ G₂ t2) : False := by
  dsimp only [PairFail23, PairFail24] at hf1 hf2
  rcases hbon with ⟨rfl, hbon⟩ | ⟨hbon, hG1, hG2⟩
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith
set_option maxHeartbeats 600000 in
private lemma noTrig_pair_4_5_u2_diff {w₁ b₁ bR₁ bB₁ w₂ b₂ bR₂ bB₂ E₁ E₂ G₁ G₂ bon t1 t2 : ℕ}
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbRB₁ : bR₁ + bB₁ ≤ b₁) (hbRB₂ : bR₂ + bB₂ ≤ b₂)
    (hE₁_hi : 12 * (w₁ + 1 + E₁) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₂_hi : 15 * (w₂ + 1 + E₂) ≤ 8 * (2 * w₂ + 1 + b₂))
    (h1s : t1 + bon = E₂ + 1) (h2s : t2 + bon = E₁)
    (hG1w : 3 * G₁ + b₂ + 1 ≥ w₂) (hG2w : 3 * G₂ + b₁ + 1 ≥ w₁)
    (hG1 : b₁ ≤ 6 * G₁ + 1) (hG2 : b₂ ≤ 6 * G₂ + 1)
    (hbon : (b₁ = 0 ∧ b₂ = 0 ∧ 1 ≤ bon) ∨ 2 ≤ bon)
    (hf1 : PairFail23 w₁ b₁ bR₁ bB₁ E₁ G₁ t1)
    (hf2 : PairFail24 w₂ b₂ bR₂ bB₂ E₂ G₂ t2) : False := by
  dsimp only [PairFail23, PairFail24] at hf1 hf2
  rcases hbon with ⟨rfl, rfl, hbon⟩ | hbon
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith
theorem noTrig_pair_4_5_u2_false {w₁ b₁ bR₁ bB₁ w₂ b₂ bR₂ bB₂ E₁ E₂ G₁ G₂ bon : ℕ}
    (_hw₁ : 3 ≤ w₁) (_hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbRB₁ : bR₁ + bB₁ ≤ b₁) (hbRB₂ : bR₂ + bB₂ ≤ b₂)
    (_hE₁_pos : 1 ≤ E₁) (_hE₂_pos : 1 ≤ E₂) (_hE21 : E₂ ≤ E₁)
    (hE₁_hi : 12 * (w₁ + 1 + E₁) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₂_hi : 15 * (w₂ + 1 + E₂) ≤ 8 * (2 * w₂ + 1 + b₂))
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1))
    (ht1 : bon ≤ E₂) (ht2 : bon + 1 ≤ E₁)
    (hf1 : PairFail23 w₁ b₁ bR₁ bB₁ E₁ G₁ (E₂ + 1 - bon))
    (hf2 : PairFail24 w₂ b₂ bR₂ bB₂ E₂ G₂ (E₁ - bon)) : False := by
  have h1s : (E₂ + 1 - bon) + bon = E₂ + 1 := by omega
  have h2s : (E₁ - bon) + bon = E₁ := by omega
  rcases pair_G_bon_cases hbon1 hbon2 hK with
    ⟨rfl, rfl, rfl, hbon⟩ | ⟨rfl, rfl, hbon, hG1, hG2⟩ | ⟨hG1w, hG2w, hG1, hG2, hbon⟩
  · exact noTrig_pair_4_5_u2_same hb₁ hbRB₁ hbRB₂ hE₁_hi hE₂_hi h1s h2s (Or.inl ⟨rfl, hbon⟩) hf1 hf2
  · exact noTrig_pair_4_5_u2_same hb₁ hbRB₁ hbRB₂ hE₁_hi hE₂_hi h1s h2s (Or.inr ⟨hbon, hG1, hG2⟩) hf1 hf2
  · exact noTrig_pair_4_5_u2_diff hb₁ hb₁₂ hb₂₁ hb₂ hbRB₁ hbRB₂ hE₁_hi hE₂_hi h1s h2s hG1w hG2w hG1 hG2 hbon hf1 hf2
set_option maxHeartbeats 600000 in
theorem noTrig_pair_4_5_ge3_false {w₁ b₁ w₂ b₂ E₁ E₂ G₁ G₂ bon : ℕ}
    (_hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (_hE₁_pos : 1 ≤ E₁) (hE₂_pos : 1 ≤ E₂) (hE21 : E₂ ≤ E₁)
    (hE₁_hi : 12 * (w₁ + 1 + E₁) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₂_hi : 2 * (w₂ + 1 + E₂) ≤ 2 * w₂ + 1 + b₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1))
    (ht1 : bon ≤ E₂) (ht2 : bon + 1 ≤ E₁)
    (hf1 : PairFail23 w₁ b₁ b₁ b₁ E₁ G₁ (E₂ + 1 - bon))
    (hf2 : PairFail33 w₂ b₂ E₂ G₂ (E₁ - bon)) : False := by
  have h1s : (E₂ + 1 - bon) + bon = E₂ + 1 := by omega
  have h2s : (E₁ - bon) + bon = E₁ := by omega
  generalize E₂ - bon = t1 at h1s hf1
  generalize E₁ - bon = t2 at h2s hf2
  dsimp only [PairFail23, PairFail33] at hf1 hf2
  have hKc := pair_G_bon_cases hbon1 hbon2 hK
  clear hK hbon1 hbon2
  rcases hKc with ⟨rfl, rfl, _, hbon⟩ | ⟨rfl, rfl, hbon, hG1, hG2⟩ | ⟨hG1w, hG2w, hG1, hG2, hbon⟩
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rcases hbon with ⟨rfl, rfl, hbon⟩ | hbon
    · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
theorem noTrig_ge5_ge3_surp_ge_E_add_G_false {w b E G : ℕ}
    (hb : 3 * b < 2 * w) (hE_hi : 2 * (w + 1 + E) ≤ 2 * w + 1 + b)
    (hf : PairFail33 w b E G (E + G)) : False := by
  dsimp only [PairFail33] at hf
  rcases hf with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
theorem noTrig_ge5_u2_surp_ge_G_add_1_false {w b bR bB E G : ℕ}
    (hb : 3 * b < 2 * w) (hbRB : bR + bB ≤ b) (hE1 : 1 ≤ E)
    (hE_hi : 15 * (w + 1 + E) ≤ 8 * (2 * w + 1 + b))
    (hf : PairFail24 w b bR bB E G (G + 1)) : False := by
  dsimp only [PairFail24] at hf
  rcases hf with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
theorem noTrig_h4_multi_bRB_add_G_false {w b bR bB E G₁ G₃ : ℕ}
    (hb : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hE_hi : 12 * (w + 1 + E) ≤ 7 * (2 * w + 1 + b))
    (hG1 : b ≤ 6 * G₁ + 1) (hG3 : b ≤ 6 * G₃ + 1)
    (ht : G₃ + 2 ≤ E)
    (hf : PairFail23 w b bR bB E G₁ (E - (G₃ + 2))) : False := by
  have hts : (E - (G₃ + 2)) + (G₃ + 2) = E := by omega
  generalize E - (G₃ + 2) = t at hts hf
  dsimp only [PairFail23] at hf
  rcases hf with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
end Erdos561
end Mod44
section Mod45
namespace Erdos561
open Finset
private lemma sum_range_prefix_mul_eq_abel (w c : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range (i + 1), c j) * w i =
      ∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j m, w i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun i => (∑ j ∈ Finset.range (i + 1), c j) * w i),
        Finset.sum_range_succ (f := fun j => c j * (∑ i ∈ Finset.Ico j (m + 1), w i)), ih]
    have hstep : ∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j (m + 1), w i) =
        (∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j m, w i)) +
        (∑ j ∈ Finset.range m, c j * w m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < m := Finset.mem_range.mp hj
      have hIco : Finset.Ico j (m + 1) = insert m (Finset.Ico j m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), mul_add, add_comm]
    have hlast : Finset.Ico m (m + 1) = {m} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hstep, hlast, Finset.sum_singleton, Finset.sum_range_succ, add_mul, Finset.sum_mul]
    ring
lemma greedy_peel_abel_arith {M q S E : ℕ} (hM2 : 2 ≤ M)
    (w e c : ℕ → ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j < q → w i ≤ w j)
    (hc_sum : ∑ j ∈ Finset.range q, c j ≤ M)
    (hpre : ∀ m ≤ q,
      S + ∑ i ∈ Finset.range m, ((∑ j ∈ Finset.range (i + 1), c j) * w i + e i) ≤
        (∑ j ∈ Finset.range m, c j * (2 * w j - 1)) + E) :
    (S + ∑ i ∈ Finset.range q, e i ≤ E) ∨
    (∃ m < q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ 2 * (q - m) ≤ M + 2) := by
  have hbank : ∀ m ≤ q, (m = 0 ∨ c (m - 1) = 0) → S + ∑ i ∈ Finset.range m, e i ≤ E := by
    intro m hm hzero
    have h1 := hpre m hm
    rw [Finset.sum_add_distrib, sum_range_prefix_mul_eq_abel w c m] at h1
    have hdom : ∑ j ∈ Finset.range m, c j * (2 * w j - 1) ≤
        ∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j m, w i) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjlt : j < m := Finset.mem_range.mp hj
      by_cases hlast : j + 1 = m
      · rcases hzero with rfl | hcz
        · omega
        · have : j = m - 1 := by omega
          rw [this, hcz]; simp
      · refine Nat.mul_le_mul_left _ ?_
        have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.Ico j m := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_Ico]; rcases hx with rfl | rfl <;> omega
        have hle := Finset.sum_le_sum_of_subset (f := w) hsub
        rw [Finset.sum_pair (by omega : j ≠ j + 1)] at hle
        have hm12 := hmono j (j + 1) (by omega) (by omega)
        omega
    omega
  by_cases hq2 : q ≤ 2
  · by_cases hq0 : q = 0
    · left; subst hq0; simpa using hbank 0 le_rfl (Or.inl rfl)
    · right; exact ⟨0, by omega, by simpa using hbank 0 (by omega) (Or.inl rfl), by omega⟩
  let zeros := (Finset.range (q + 1)).filter (fun m => m = 0 ∨ c (m - 1) = 0)
  have h0_mem : 0 ∈ zeros := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  set m := zeros.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ zeros := Finset.max'_mem zeros ⟨0, h0_mem⟩
  have hm_le : m ≤ q := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega
  have hm_prop : m = 0 ∨ c (m - 1) = 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_pos_after : ∀ j : ℕ, m ≤ j → j < q → 1 ≤ c j := by
    intro j hmj hjq
    by_contra h0
    have hcz : c j = 0 := by omega
    have hj1_mem : j + 1 ∈ zeros :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr (by simpa using hcz)⟩
    have := Finset.le_max' zeros (j + 1) hj1_mem
    omega
  by_cases hmq : m = q
  · left; exact hbank q le_rfl (by rwa [← hmq])
  · have hm_lt : m < q := by omega
    by_cases hqm1 : q - m = 1
    · right; exact ⟨m, hm_lt, hbank m hm_le hm_prop, by omega⟩
    · by_cases htail_le : c (q - 1) ≤ ∑ j ∈ Finset.range (q - 2), c j
      · left
        have h1 := hpre q le_rfl
        rw [Finset.sum_add_distrib, sum_range_prefix_mul_eq_abel w c q] at h1
        have hsum_all : ∑ j ∈ Finset.range q,
              (c j * (2 * w j - 1) + if j < q - 2 then c j * (w (q - 1) - 1) else 0) ≤
            ∑ j ∈ Finset.range q,
              (c j * (∑ i ∈ Finset.Ico j q, w i) + if j = q - 1 then c j * (w (q - 1) - 1) else 0) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjlt : j < q := Finset.mem_range.mp hj
          by_cases hj1 : j < q - 2
          · have hjne : j ≠ q - 1 := by omega
            simp only [hj1, hjne, ↓reduceIte, add_zero]
            rw [← mul_add]; refine Nat.mul_le_mul_left _ ?_
            have hsub : ({j, j + 1, q - 1} : Finset ℕ) ⊆ Finset.Ico j q := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_Ico]; rcases hx with rfl | rfl | rfl <;> omega
            have hle := Finset.sum_le_sum_of_subset (f := w) hsub
            rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : j + 1 ≠ q - 1)] at hle
            have hm1 := hmono j (j + 1) (by omega) (by omega)
            omega
          · by_cases hj2 : j = q - 2
            · have hjne : j ≠ q - 1 := by omega
              simp only [hj1, hjne, ↓reduceIte, add_zero]
              refine Nat.mul_le_mul_left _ ?_
              have hsub : ({j, q - 1} : Finset ℕ) ⊆ Finset.Ico j q := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                simp only [Finset.mem_Ico]; rcases hx with rfl | rfl <;> omega
              have hle := Finset.sum_le_sum_of_subset (f := w) hsub
              rw [Finset.sum_pair (by omega : j ≠ q - 1)] at hle
              have hm1 := hmono j (q - 1) (by omega) (by omega)
              omega
            · have hj3 : j = q - 1 := by omega
              subst hj3
              simp only [show ¬ (q - 1 < q - 2) by omega, ↓reduceIte, add_zero]
              rw [← mul_add]; refine Nat.mul_le_mul_left _ ?_
              have hsing : Finset.Ico (q - 1) q = {q - 1} := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
              rw [hsing, Finset.sum_singleton]; omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
        have hlhs_ex : ∑ j ∈ Finset.range q, (if j < q - 2 then c j * (w (q - 1) - 1) else 0) =
            (∑ j ∈ Finset.range (q - 2), c j) * (w (q - 1) - 1) := by
          rw [← Finset.sum_filter, Finset.sum_mul]
          have hfilt : (Finset.range q).filter (fun j => j < q - 2) = Finset.range (q - 2) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
        have hrhs_ex : ∑ j ∈ Finset.range q, (if j = q - 1 then c j * (w (q - 1) - 1) else 0) =
            c (q - 1) * (w (q - 1) - 1) := by
          rw [Finset.sum_eq_single (q - 1)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [hlhs_ex, hrhs_ex] at hsum_all
        have hmul_le : c (q - 1) * (w (q - 1) - 1) ≤ (∑ j ∈ Finset.range (q - 2), c j) * (w (q - 1) - 1) :=
          Nat.mul_le_mul_right _ htail_le
        omega
      · right
        refine ⟨m, hm_lt, hbank m hm_le hm_prop, ?_⟩
        have htake_ge : q - 2 - m ≤ ∑ j ∈ Finset.range (q - 2), c j := by
          calc q - 2 - m = (Finset.Ico m (q - 2)).card := by rw [Nat.card_Ico]
            _ = ∑ _j ∈ Finset.Ico m (q - 2), 1 := by simp
            _ ≤ ∑ j ∈ Finset.Ico m (q - 2), c j :=
                Finset.sum_le_sum (fun j hj => hm_pos_after j (Finset.mem_Ico.mp hj).1 (by
                  have := (Finset.mem_Ico.mp hj).2; omega))
            _ ≤ ∑ j ∈ Finset.range (q - 2), c j :=
                Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
        have hcs_full : (∑ j ∈ Finset.range (q - 2), c j) + c (q - 2) + c (q - 1) =
            ∑ j ∈ Finset.range q, c j := by
          have hq1 : q = (q - 1) + 1 := by omega
          have hq2' : q - 1 = (q - 2) + 1 := by omega
          conv_rhs => rw [hq1, Finset.sum_range_succ, hq2', Finset.sum_range_succ]
          rw [← hq2']
        have hcq2 : 1 ≤ c (q - 2) := hm_pos_after (q - 2) (by omega) (by omega)
        omega
lemma greedy_peel_alpha1_close {M q S E tau : ℕ} (hM3 : 3 ≤ M)
    (e : ℕ → ℕ)
    (he_le : ∀ i < q, e i ≤ M / 2)
    (htau : M * tau ≤ 2 * ∑ i ∈ Finset.range q, e i)
    (hres : (S + ∑ i ∈ Finset.range q, e i ≤ E) ∨
      (∃ m < q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ 2 * (q - m) ≤ M + 2)) :
    S + tau ≤ E + (if M = 3 then 1 else M / 2 + 1) := by
  rcases hres with hall | ⟨m, hmq, hbank, hqm⟩
  · have htau_le : tau ≤ ∑ i ∈ Finset.range q, e i := by
      have : M * tau ≤ M * ∑ i ∈ Finset.range q, e i :=
        le_trans htau (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_left this (by omega)
    split_ifs <;> omega
  · have hsplit : ∑ i ∈ Finset.range q, e i =
        (∑ i ∈ Finset.range m, e i) + ∑ i ∈ Finset.Ico m q, e i := by
      have hu : Finset.range q = Finset.range m ∪ Finset.Ico m q := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range m) (Finset.Ico m q) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hu, Finset.sum_union hd]
    have hdrop_le : ∑ i ∈ Finset.Ico m q, e i ≤ (q - m) * (M / 2) := by
      calc ∑ i ∈ Finset.Ico m q, e i ≤ ∑ _i ∈ Finset.Ico m q, (M / 2) :=
            Finset.sum_le_sum (fun i hi => he_le i (Finset.mem_Ico.mp hi).2)
        _ = (q - m) * (M / 2) := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
    split_ifs with hM3eq
    · subst hM3eq
      have : ∑ i ∈ Finset.Ico m q, e i ≤ 2 := by
        have h2 : (q - m) * (3 / 2) ≤ 2 := by omega
        omega
      omega
    · have hM4 : 4 ≤ M := by omega
      have hqm' : q - m ≤ M / 2 + 1 := by omega
      have hdrop2 : 2 * ∑ i ∈ Finset.Ico m q, e i ≤ M * (M / 2 + 1) := by
        calc 2 * ∑ i ∈ Finset.Ico m q, e i ≤ 2 * ((q - m) * (M / 2)) := Nat.mul_le_mul_left 2 hdrop_le
          _ = (q - m) * (2 * (M / 2)) := by ring
          _ ≤ (M / 2 + 1) * M := Nat.mul_le_mul hqm' (by omega)
          _ = M * (M / 2 + 1) := Nat.mul_comm _ _
      have h2t : 2 * ∑ i ∈ Finset.range m, e i ≤ M * ∑ i ∈ Finset.range m, e i :=
        Nat.mul_le_mul_right _ (by omega)
      have hMtau : M * tau ≤ M * ((∑ i ∈ Finset.range m, e i) + (M / 2 + 1)) := by
        rw [Nat.mul_add]; omega
      have htau_le := Nat.le_of_mul_le_mul_left hMtau (by omega : 0 < M)
      omega
lemma greedy_peel_alpha_ge3_close {M q S E tau : ℕ} (hM5 : 5 ≤ M) (hM7 : M ≤ 7)
    (e : ℕ → ℕ) (he_pos : ∀ i < q, 1 ≤ e i) (htau : tau ≤ q)
    (hres : (S + ∑ i ∈ Finset.range q, e i ≤ E) ∨
      (∃ m < q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ 2 * (q - m) ≤ M + 2)) :
    S + tau ≤ E + 4 := by
  rcases hres with hall | ⟨m, hmq, hbank, hqm⟩
  · have hq_le : q ≤ ∑ i ∈ Finset.range q, e i := by
      calc q = ∑ _i ∈ Finset.range q, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range q, e i := Finset.sum_le_sum (fun i hi => he_pos i (Finset.mem_range.mp hi))
    omega
  · have hm_le : m ≤ ∑ i ∈ Finset.range m, e i := by
      calc m = ∑ _i ∈ Finset.range m, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range m, e i :=
            Finset.sum_le_sum (fun i hi => he_pos i (by have := Finset.mem_range.mp hi; omega))
    omega
lemma noTrig_ge3_ge3_pairs {w b u v x y : ℕ}
    (hb : 3 * b < 2 * w)
    (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hE : w + 2 ≤ x + y) :
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 4) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3) := by
  have hx' : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hx) (Nat.mul_div_le _ _)
  have hy' : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hy) (Nat.mul_div_le _ _)
  by_cases hu4 : 4 ≤ u
  · by_cases hv5 : 5 ≤ v
    · have h5x : 5 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 5 ≤ u + 1)) hx'
      have h6y : 6 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 6 ≤ v + 1)) hy'
      omega
    · by_cases hu5 : 5 ≤ u
      · have h6x : 6 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 6 ≤ u + 1)) hx'
        have h4y : 4 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) hy'
        by_cases hv4 : 4 ≤ v
        · have h5y : 5 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 5 ≤ v + 1)) hy'
          omega
        · have hv3 : v = 3 := by omega
          by_cases hu7 : 7 ≤ u
          · have h8x : 8 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 8 ≤ u + 1)) hx'
            omega
          · by_cases hu6 : u = 6
            · right; right; right; right; exact ⟨hu6, hv3⟩
            · exfalso; apply hnotEE; subst hv3; have hu5' : u = 5 := by omega
              subst hu5'; exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
      · have hu4' : u = 4 := by omega
        by_cases hv4 : v = 4
        · right; right; left; exact ⟨hu4', hv4⟩
        · right; left; exact ⟨hu4', by omega⟩
  · have hu3 : u = 3 := by omega
    by_cases hv7 : 7 ≤ v
    · have h4x : 4 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) hx'
      have h8y : 8 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 8 ≤ v + 1)) hy'
      omega
    · by_cases hv4 : v = 4
      · left; exact ⟨hu3, hv4⟩
      · by_cases hv6 : v = 6
        · right; right; right; left; exact ⟨hu3, hv6⟩
        · exfalso; apply hnotEE; subst hu3
          have : v = 3 ∨ v = 5 := by omega
          rcases this with rfl | rfl
          · exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
          · exact ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩
set_option maxHeartbeats 600000 in
lemma noTrig_singleBad_surp_u2 {w b M x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hM4 : 4 ≤ M) (hM22 : M ≤ 22)
    (hbon1 : 1 ≤ bonus) (hbon_b : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / (M + 1))
    (hE_gt : bonus < x + y - 1 - w) (hbRB : bR + bB ≤ b) :
    (M / 2 + 1 ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / 3 < x ∧
      M / 2 + 1 ≤ (w - (2 * w + 1 - t + (bR - t)) / 3 - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (M + 1) < y ∧
      M / 2 + 1 ≤ (w - (2 * w + 1 - t + (bB - t)) / (M + 1) - t) + bonus) := by
  by_cases htriv : M / 2 + 1 ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := M / 2 + 1 - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = M / 2 + 1 := by dsimp only [tgt]; omega
  have hxy : bonus + w + 2 ≤ x + y := by omega
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hyM : (M + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (M + 1) hy) (Nat.mul_div_le _ (M + 1))
  have hx_pos : 1 ≤ x := by
    have : 5 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
    omega
  have hy_pos : 1 ≤ y := by omega
  clear hx hy hE_gt
  by_cases hR :
      (2 * w + 1 + bR < 3 * x → tgt + (2 * w + 1 + bR) / 3 ≤ w) ∧
      (2 * w + 1 < bR + 3 * x → 3 * x ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x ≤ 3 * x) ∧
      (bR + 3 * x ≤ 2 * w + 1 → tgt + w + 1 + x ≤ 3 * x)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := 3) (z := x) (opp := y)
      (G_s := 0) (G_o := 0) (tgt := tgt) le_rfl (by omega) hx_pos hy_pos
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨hR.2.1 h1 h2, by have := hR.2.1 h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨hR.2.2 h2, by have := hR.2.2 h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩
  · right
    have hfR : (2 * w + 1 + bR < 3 * x ∧ w < tgt + (2 * w + 1 + bR) / 3) ∨
        (2 * w + 1 < bR + 3 * x ∧ 3 * x ≤ 2 * w + 1 + bR ∧ 3 * x < 2 * tgt + bR + 1 + 2 * x) ∨
        (bR + 3 * x ≤ 2 * w + 1 ∧ 3 * x < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hqR : 3 * ((2 * w + 1 + bR) / 3) ≤ 2 * w + 1 + bR := Nat.mul_div_le _ 3
    have hqB : (M + 1) * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := Nat.mul_div_le _ (M + 1)
    have hbuck :
        (5 * y ≤ (M + 1) * y ∧ 5 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 2 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 1 ∧ 2 ≤ bonus)) ∨
        (6 * y ≤ (M + 1) * y ∧ 6 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 2 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 1 ∧ 2 ≤ bonus)) ∨
        (7 * y ≤ (M + 1) * y ∧ 7 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 3 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 2 ∧ 2 ≤ bonus)) ∨
        (8 * y ≤ (M + 1) * y ∧ 8 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 3 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 2 ∧ 2 ≤ bonus)) ∨
        (9 * y ≤ (M + 1) * y ∧ 9 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          1 ≤ b ∧ tgt ≤ 4 ∧ 2 ≤ bonus) ∨
        (13 * y ≤ (M + 1) * y ∧ 13 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          1 ≤ b ∧ tgt ≤ 7 ∧ 2 ≤ bonus) ∨
        (18 * y ≤ (M + 1) * y ∧ 18 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          1 ≤ b ∧ tgt ≤ 10 ∧ 2 ≤ bonus) := by
      have hmul_q : ∀ d : ℕ, d ≤ M + 1 → d * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB :=
        fun d hd => le_trans (Nat.mul_le_mul_right _ hd) hqB
      have hb0_or : (b = 0 ∧ 1 ≤ bonus) ∨ (1 ≤ b ∧ 2 ≤ bonus) := by
        by_cases hb0 : b = 0; exact Or.inl ⟨hb0, hbon1⟩; exact Or.inr ⟨by omega, hbon_b (by omega)⟩
      by_cases hM4' : M = 4
      · left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 5 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      by_cases hM5' : M = 5
      · right; left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 6 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      by_cases hM6' : M = 6
      · right; right; left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 7 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      by_cases hM7' : M = 7
      · right; right; right; left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 8 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      have hb_pos : 1 ≤ b := by
        have h9y : 9 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        omega
      have hbon2 : 2 ≤ bonus := hbon_b hb_pos
      by_cases hM11 : M ≤ 11
      · right; right; right; right; left
        exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 9 (by omega), hb_pos, by omega, hbon2⟩
      by_cases hM16 : M ≤ 16
      · right; right; right; right; right; left
        exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 13 (by omega), hb_pos, by omega, hbon2⟩
      · right; right; right; right; right; right
        exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 18 (by omega), hb_pos, by omega, hbon2⟩
    have h0B : 2 * w + 1 + bB < (M + 1) * y → tgt + (2 * w + 1 + bB) / (M + 1) ≤ w := by
      intro _
      rcases hbuck with ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ |
          ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + (M + 1) * y → (M + 1) * y ≤ 2 * w + 1 + bB →
        2 * tgt + bB + 1 + 2 * y ≤ (M + 1) * y := by
      intro _ _
      rcases hbuck with ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ |
          ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + (M + 1) * y ≤ 2 * w + 1 → tgt + w + 1 + y ≤ (M + 1) * y := by
      intro _
      rcases hbuck with ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ |
          ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := M + 1) (z := y) (opp := x)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by omega) (by omega) hy_pos hx_pos
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨h1B h1 h2, by have := h1B h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨h2B h2, by have := h2B h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩
lemma noTrig_singleBad_surp_ge3 {w b u v x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (huv : (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 4) ∨ (u = 3 ∧ v = 6))
    (hbon1 : 1 ≤ bonus) (hbon_b : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hE_gt : bonus < x + y - 1 - w) (hbRB : bR + bB ≤ b) :
    (4 ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / (u + 1) < x ∧
      4 ≤ (w - (2 * w + 1 - t + (bR - t)) / (u + 1) - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (v + 1) < y ∧
      4 ≤ (w - (2 * w + 1 - t + (bB - t)) / (v + 1) - t) + bonus) := by
  by_cases htriv : 4 ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := 4 - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = 4 := by dsimp only [tgt]; omega
  have hxy : bonus + w + 2 ≤ x + y := by omega
  have hx' : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hx) (Nat.mul_div_le _ _)
  have hy' : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hy) (Nat.mul_div_le _ _)
  have hx_pos : 1 ≤ x := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hy_pos : 1 ≤ y := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  clear hx hy hE_gt
  by_cases hR :
      (2 * w + 1 + bR < (u + 1) * x → tgt + (2 * w + 1 + bR) / (u + 1) ≤ w) ∧
      (2 * w + 1 < bR + (u + 1) * x → (u + 1) * x ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x ≤ (u + 1) * x) ∧
      (bR + (u + 1) * x ≤ 2 * w + 1 → tgt + w + 1 + x ≤ (u + 1) * x)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := u + 1) (z := x) (opp := y)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by omega) hx_pos hy_pos
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨hR.2.1 h1 h2, by have := hR.2.1 h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨hR.2.2 h2, by have := hR.2.2 h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩
  · right
    have hfR : (2 * w + 1 + bR < (u + 1) * x ∧ w < tgt + (2 * w + 1 + bR) / (u + 1)) ∨
        (2 * w + 1 < bR + (u + 1) * x ∧ (u + 1) * x ≤ 2 * w + 1 + bR ∧ (u + 1) * x < 2 * tgt + bR + 1 + 2 * x) ∨
        (bR + (u + 1) * x ≤ 2 * w + 1 ∧ (u + 1) * x < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hqR : (u + 1) * ((2 * w + 1 + bR) / (u + 1)) ≤ 2 * w + 1 + bR := Nat.mul_div_le _ (u + 1)
    have hqB : (v + 1) * ((2 * w + 1 + bB) / (v + 1)) ≤ 2 * w + 1 + bB := Nat.mul_div_le _ (v + 1)
    have hb0_or : (b = 0 ∧ 1 ≤ bonus) ∨ (1 ≤ b ∧ 2 ≤ bonus) := by
      by_cases hb0 : b = 0; exact Or.inl ⟨hb0, hbon1⟩; exact Or.inr ⟨by omega, hbon_b (by omega)⟩
    have h0B : 2 * w + 1 + bB < (v + 1) * y → tgt + (2 * w + 1 + bB) / (v + 1) ≤ w := by
      intro _
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + (v + 1) * y → (v + 1) * y ≤ 2 * w + 1 + bB →
        2 * tgt + bB + 1 + 2 * y ≤ (v + 1) * y := by
      intro _ _
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + (v + 1) * y ≤ 2 * w + 1 → tgt + w + 1 + y ≤ (v + 1) * y := by
      intro _
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := v + 1) (z := y) (opp := x)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by omega) hy_pos hx_pos
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨h1B h1 h2, by have := h1B h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨h2B h2, by have := h2B h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩
end Erdos561
end Mod45
section Mod46
namespace Erdos561
lemma noTrig_h_le_23 {w b u v h x y : ℕ}
    (hb : 3 * b < 2 * w) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (huv : u + v = h + 1)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hsum : w + 2 ≤ x + y) :
    h ≤ 23 := by
  by_contra hgt; push Not at hgt
  have hxm : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (u + 1) hx) (Nat.mul_div_le _ (u + 1))
  have hym : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1))
  have hsym : ∀ a₁ a₂ p q, 2 ≤ a₁ → a₁ ≤ a₂ → a₁ + a₂ = h + 1 →
      (a₁ + 1) * p ≤ 2 * w + 1 + b → (a₂ + 1) * q ≤ 2 * w + 1 + b → w + 2 ≤ p + q → False := by
    intro a₁ a₂ p q ha1 hle ha12 hp hq hspq
    by_cases h2 : a₁ = 2
    · have hp3 : 3 * p ≤ 2 * w + 1 + b := by simpa [h2] using hp
      have hq24 : 24 * q ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right q (by omega : 24 ≤ a₂ + 1)) hq
      omega
    · have hp4 : 4 * p ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right p (by omega : 4 ≤ a₁ + 1)) hp
      have hq14 : 14 * q ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right q (by omega : 14 ≤ a₂ + 1)) hq
      omega
  by_cases hle : u ≤ v
  · exact hsym u v x y hu2 hle huv hxm hym hsum
  · exact hsym v u y x hv2 (by omega) (by omega) hym hxm (by omega)
end Erdos561
end Mod46
