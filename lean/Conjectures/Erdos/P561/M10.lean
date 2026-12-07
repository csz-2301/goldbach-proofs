import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P561.M03
import Conjectures.Erdos.P561.M09
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod47
namespace Erdos561
private lemma add_le_sub_pos_c {a b c d : ℕ} (ha : 1 ≤ a) (h : a ≤ b - c - d) :
    a + c + d ≤ b := by omega
set_option maxHeartbeats 800000 in
lemma noTrig_ge6_skip_surp_u2 {w b M x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hM5 : 5 ≤ M) (hM22 : M ≤ 22)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / (M + 1))
    (hsum : w + 2 ≤ x + y) (hbRB : bR + bB ≤ b) :
    let E := x + y - 1 - w
    let slack := M / 2 + 1
    (E + slack ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / 3 < x ∧
      E + slack ≤ (w - (2 * w + 1 - t + (bR - t)) / 3 - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (M + 1) < y ∧
      E + slack ≤ (w - (2 * w + 1 - t + (bB - t)) / (M + 1) - t) + bonus) := by
  intro E slack
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hyM : (M + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (M + 1) hy) (Nat.mul_div_le _ (M + 1))
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  have hsl_hi : 2 * slack ≤ M + 2 := by dsimp only [slack]; omega
  clear hx hy
  by_cases htriv : E + slack ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := E + slack - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = E + slack := by dsimp only [tgt]; omega
  clear_value tgt
  have hbon_b : b = 0 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ 2 ≤ bonus := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  by_cases hR :
      (2 * w + 1 + bR < 3 * x → tgt + (2 * w + 1 + bR) / 3 ≤ w) ∧
      (2 * w + 1 < bR + 3 * x → 3 * x ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x ≤ 3 * x) ∧
      (bR + 3 * x ≤ 2 * w + 1 → tgt + w + 1 + x ≤ 3 * x)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := 3) (z := x) (opp := y)
      (G_s := 0) (G_o := 0) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => ⟨by simpa using hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bR - t)) / 3 = q at h4' ⊢; omega
  · right
    have hfR : (2 * w + 1 + bR < 3 * x ∧ w < tgt + (2 * w + 1 + bR) / 3) ∨
        (2 * w + 1 < bR + 3 * x ∧ 3 * x ≤ 2 * w + 1 + bR ∧ 3 * x < 2 * tgt + bR + 1 + 2 * x) ∨
        (bR + 3 * x ≤ 2 * w + 1 ∧ 3 * x < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hq3R := Nat.mul_div_le (2 * w + 1 + bR) 3
    generalize (2 * w + 1 + bR) / 3 = q3R at hq3R hfR
    have hMb : (M = 5 ∧ 6 * y ≤ 2 * w + 1 + b ∧ slack = 3) ∨
        (M = 6 ∧ 7 * y ≤ 2 * w + 1 + b ∧ slack = 4) ∨
        (M = 7 ∧ 8 * y ≤ 2 * w + 1 + b ∧ slack = 4) ∨
        (8 ≤ M ∧ M ≤ 11 ∧ 9 * y ≤ 2 * w + 1 + b ∧ slack ≤ 6) ∨
        (12 ≤ M ∧ M ≤ 16 ∧ 13 * y ≤ 2 * w + 1 + b ∧ slack ≤ 9) ∨
        (17 ≤ M ∧ M ≤ 21 ∧ 18 * y ≤ 2 * w + 1 + b ∧ slack ≤ 11) ∨
        (M = 22 ∧ 23 * y ≤ 2 * w + 1 + b ∧ slack = 12) := by
      by_cases h5 : M = 5
      · exact Or.inl ⟨h5, by simpa [h5] using hyM, by simp [slack, h5]⟩
      by_cases h6 : M = 6
      · exact Or.inr (Or.inl ⟨h6, by simpa [h6] using hyM, by simp [slack, h6]⟩)
      by_cases h7 : M = 7
      · exact Or.inr (Or.inr (Or.inl ⟨h7, by simpa [h7] using hyM, by simp [slack, h7]⟩))
      by_cases h11 : M ≤ 11
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h11,
          le_trans (Nat.mul_le_mul_right y (by omega : 9 ≤ M + 1)) hyM, by omega⟩)))
      by_cases h16 : M ≤ 16
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h16,
          le_trans (Nat.mul_le_mul_right y (by omega : 13 ≤ M + 1)) hyM, by omega⟩))))
      by_cases h21 : M ≤ 21
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h21,
          le_trans (Nat.mul_le_mul_right y (by omega : 18 ≤ M + 1)) hyM, by omega⟩)))))
      have h22 : M = 22 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h22, by simpa [h22] using hyM, by simp [slack, h22]⟩)))))
    have hqB : (M + 1) * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := Nat.mul_div_le _ (M + 1)
    have h0B : 2 * w + 1 + bB < (M + 1) * y → tgt + (2 * w + 1 + bB) / (M + 1) ≤ w := by
      intro _
      have hqB6 : 6 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB :=
        le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ M + 1)) hqB
      have hqB9 : 8 ≤ M → 9 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := fun h =>
        le_trans (Nat.mul_le_mul_right _ (by omega : 9 ≤ M + 1)) hqB
      have hqB13 : 12 ≤ M → 13 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := fun h =>
        le_trans (Nat.mul_le_mul_right _ (by omega : 13 ≤ M + 1)) hqB
      have hqB18 : 17 ≤ M → 18 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := fun h =>
        le_trans (Nat.mul_le_mul_right _ (by omega : 18 ≤ M + 1)) hqB
      rcases hMb with ⟨h5, h6y, hsl⟩ | ⟨h6, h7y, hsl⟩ | ⟨h7, h8y, hsl⟩ | ⟨h8, _, h9y, hsl⟩ | ⟨h12, _, h13y, hsl⟩ | ⟨h17, _, h18y, hsl⟩ | ⟨h22, h23y, hsl⟩
      · rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hqB7 : 7 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := by rw [h6] at hqB ⊢; exact hqB
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hqB8 : 8 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := by rw [h7] at hqB ⊢; exact hqB
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have := hqB9 h8
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have := hqB13 h12
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have := hqB18 h17
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hqB23 : 23 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := by rw [h22] at hqB ⊢; exact hqB
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + (M + 1) * y → (M + 1) * y ≤ 2 * w + 1 + bB →
        2 * tgt + bB + 1 + 2 * y ≤ (M + 1) * y := by
      intro _ _
      rcases hMb with ⟨h5, h6y, hsl⟩ | ⟨h6, h7y, hsl⟩ | ⟨h7, h8y, hsl⟩ | ⟨h8, _, h9y, hsl⟩ | ⟨h12, _, h13y, hsl⟩ | ⟨h17, _, h18y, hsl⟩ | ⟨h22, h23y, hsl⟩
      · have hMy : (M + 1) * y = 6 * y := by rw [h5]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 7 * y := by rw [h6]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 8 * y := by rw [h7]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 9 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 13 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 18 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 23 * y := by rw [h22]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + (M + 1) * y ≤ 2 * w + 1 → tgt + w + 1 + y ≤ (M + 1) * y := by
      intro _
      rcases hMb with ⟨h5, h6y, hsl⟩ | ⟨h6, h7y, hsl⟩ | ⟨h7, h8y, hsl⟩ | ⟨h8, _, h9y, hsl⟩ | ⟨h12, _, h13y, hsl⟩ | ⟨h17, _, h18y, hsl⟩ | ⟨h22, h23y, hsl⟩
      · have hMy : (M + 1) * y = 6 * y := by rw [h5]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> omega
      · have hMy : (M + 1) * y = 7 * y := by rw [h6]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩
        · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> omega
        · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩
          · omega
          · by_contra hlt; push Not at hlt
            have hlo : 8 * E + 5 ≤ 3 * y := by linarith
            have hhi : 3 * y ≤ 4 * E + 10 := by linarith
            have hE1 : E = 1 := by omega
            rw [hE1] at hlo hhi; omega
          · omega
      · have hMy : (M + 1) * y = 8 * y := by rw [h7]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 9 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 13 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 18 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 23 * y := by rw [h22]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := M + 1) (z := y) (opp := x)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bB - t)) / (M + 1) = q at h4' ⊢; omega
set_option maxHeartbeats 600000 in
lemma noTrig_ge6_skip_surp_ge3 {w b u v x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (huv : (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 4) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hsum : w + 2 ≤ x + y) (hbRB : bR + bB ≤ b) :
    let E := x + y - 1 - w
    (E + 4 ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / (u + 1) < x ∧
      E + 4 ≤ (w - (2 * w + 1 - t + (bR - t)) / (u + 1) - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (v + 1) < y ∧
      E + 4 ≤ (w - (2 * w + 1 - t + (bB - t)) / (v + 1) - t) + bonus) := by
  intro E
  have hxm : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (u + 1) hx) (Nat.mul_div_le _ (u + 1))
  have hym : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1))
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  clear hx hy
  by_cases htriv : E + 4 ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := E + 4 - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = E + 4 := by dsimp only [tgt]; omega
  clear_value tgt
  have hbon_b : b = 0 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ 2 ≤ bonus := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  have hcore : ∀ (d e a c p q : ℕ),
      ((d = 4 ∧ e = 5) ∨ (d = 5 ∧ e = 4) ∨ (d = 5 ∧ e = 5) ∨ (d = 4 ∧ e = 7) ∨ (d = 7 ∧ e = 4)) →
      d * a ≤ 2 * w + 1 + b → e * c ≤ 2 * w + 1 + b →
      E + w + 1 = a + c → p + q ≤ b →
      (∃ t, t ≤ 2 * w + 1 ∧ t < c ∧ (2 * w + 1 - t + (p - t)) / d < a ∧
        E + 4 ≤ (w - (2 * w + 1 - t + (p - t)) / d - t) + bonus) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < a ∧ (2 * w + 1 - t + (q - t)) / e < c ∧
        E + 4 ≤ (w - (2 * w + 1 - t + (q - t)) / e - t) + bonus) := by
    intro d e a c p q hde ha hc hEa hpq
    by_cases hR :
        (2 * w + 1 + p < d * a → tgt + (2 * w + 1 + p) / d ≤ w) ∧
        (2 * w + 1 < p + d * a → d * a ≤ 2 * w + 1 + p → 2 * tgt + p + 1 + 2 * a ≤ d * a) ∧
        (p + d * a ≤ 2 * w + 1 → tgt + w + 1 + a ≤ d * a)
    · left
      have hres := smart_div_target (w := w) (B := p) (d := d) (z := a) (opp := c)
        (G_s := 0) (G_o := 0) (tgt := tgt)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (fun h0 => by simpa using hR.1 h0)
        (fun h1 h2 => ⟨by simpa using hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
        (fun h2 => ⟨by simpa using hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
      rcases hres with ⟨t, h1, h2, h3, h4⟩
      simp only [add_zero] at h2 h3 h4
      have h4' := add_le_sub_pos_c ht_pos h4
      refine ⟨t, h1, h2, h3, ?_⟩
      generalize (2 * w + 1 - t + (p - t)) / d = q0 at h4' ⊢; omega
    · right
      have hfR : (2 * w + 1 + p < d * a ∧ w < tgt + (2 * w + 1 + p) / d) ∨
          (2 * w + 1 < p + d * a ∧ d * a ≤ 2 * w + 1 + p ∧ d * a < 2 * tgt + p + 1 + 2 * a) ∨
          (p + d * a ≤ 2 * w + 1 ∧ d * a < tgt + w + 1 + a) := by
        by_contra hn; push Not at hn
        exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
      clear hR
      have hqd := Nat.mul_div_le (2 * w + 1 + p) d
      have hqe := Nat.mul_div_le (2 * w + 1 + q) e
      have h0B : 2 * w + 1 + q < e * c → tgt + (2 * w + 1 + q) / e ≤ w := by
        intro _
        rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have h1B : 2 * w + 1 < q + e * c → e * c ≤ 2 * w + 1 + q → 2 * tgt + q + 1 + 2 * c ≤ e * c := by
        intro _ _
        rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have h2B : q + e * c ≤ 2 * w + 1 → tgt + w + 1 + c ≤ e * c := by
        intro _
        rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have hres := smart_div_target (w := w) (B := q) (d := e) (z := c) (opp := a)
        (G_s := 0) (G_o := 0) (tgt := tgt)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (fun h0 => by simpa using h0B h0)
        (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
        (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
      rcases hres with ⟨t, h1, h2, h3, h4⟩
      simp only [add_zero] at h2 h3 h4
      have h4' := add_le_sub_pos_c ht_pos h4
      refine ⟨t, h1, h2, h3, ?_⟩
      generalize (2 * w + 1 - t + (q - t)) / e = q0 at h4' ⊢; omega
  exact hcore (u + 1) (v + 1) x y bR bB
    (by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    hxm hym hE_eq hbRB
lemma noTrig_b0_E4_le_w_sub_q2 {w : ℕ} (hw : 3 ≤ w) :
    (2 * w + 1) / 3 + (2 * w + 1) / 4 - 1 - w ≤ w - (2 * w + 1) / 3 := by omega
lemma noTrig_h4_untrapped_s2_arith {w b G x₂ y₃ bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hG : b ≤ 6 * G + 1)
    (hx₂ : x₂ ≤ (2 * w + 1 + b) / 3) (hy₃ : y₃ ≤ (2 * w + 1 + b) / 4)
    (hsum : w + 2 ≤ x₂ + y₃) (hbRB : bR + bB ≤ b) :
    let E₄ := x₂ + y₃ - 1 - w
    let s₂ := w + G - (2 * w + 1 + b) / 3
    (E₄ ≤ s₂ + 1) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₃ ∧ (2 * w + 1 - t + (bR - t)) / 3 < x₂ ∧
      E₄ ≤ (w - (2 * w + 1 - t + (bR - t)) / 3 - t) + s₂ + 1) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₂ ∧ (2 * w + 1 - t + (bB - t)) / 4 < y₃ ∧
      E₄ ≤ (w - (2 * w + 1 - t + (bB - t)) / 4 - t) + s₂ + 1) := by
  intro E₄ s₂
  have hx23 : 3 * x₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy34 : 4 * y₃ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 4 hy₃) (Nat.mul_div_le _ 4)
  have hq2 := Nat.mul_div_le (2 * w + 1 + b) 3
  have hE_eq : E₄ + w + 1 = x₂ + y₃ := by dsimp only [E₄]; omega
  have hs2_ge : 3 * s₂ + 2 * w + 1 + b ≥ 3 * (w + G) := by dsimp only [s₂]; omega
  clear hx₂ hy₃
  by_cases htriv : E₄ ≤ s₂ + 1
  · exact Or.inl htriv
  right
  set tgt := E₄ - (s₂ + 1)
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + s₂ + 1 = E₄ := by dsimp only [tgt]; omega
  clear_value tgt
  by_cases hR :
      (2 * w + 1 + bR < 3 * x₂ → tgt + (2 * w + 1 + bR) / 3 ≤ w) ∧
      (2 * w + 1 < bR + 3 * x₂ → 3 * x₂ ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x₂ ≤ 3 * x₂) ∧
      (bR + 3 * x₂ ≤ 2 * w + 1 → tgt + w + 1 + x₂ ≤ 3 * x₂)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := 3) (z := x₂) (opp := y₃)
      (G_s := 0) (G_o := 0) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => ⟨by simpa using hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bR - t)) / 3 = q at h4' ⊢; omega
  · right
    have hfR : (2 * w + 1 + bR < 3 * x₂ ∧ w < tgt + (2 * w + 1 + bR) / 3) ∨
        (2 * w + 1 < bR + 3 * x₂ ∧ 3 * x₂ ≤ 2 * w + 1 + bR ∧ 3 * x₂ < 2 * tgt + bR + 1 + 2 * x₂) ∨
        (bR + 3 * x₂ ≤ 2 * w + 1 ∧ 3 * x₂ < tgt + w + 1 + x₂) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hq3R := Nat.mul_div_le (2 * w + 1 + bR) 3
    have hq4B := Nat.mul_div_le (2 * w + 1 + bB) 4
    have h0B : 2 * w + 1 + bB < 4 * y₃ → tgt + (2 * w + 1 + bB) / 4 ≤ w := by
      intro _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + 4 * y₃ → 4 * y₃ ≤ 2 * w + 1 + bB → 2 * tgt + bB + 1 + 2 * y₃ ≤ 4 * y₃ := by
      intro _ _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + 4 * y₃ ≤ 2 * w + 1 → tgt + w + 1 + y₃ ≤ 4 * y₃ := by
      intro _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := 4) (z := y₃) (opp := x₂)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bB - t)) / 4 = q at h4' ⊢; omega
end Erdos561
end Mod47
section Mod48
namespace Erdos561
lemma noTrig_s1_5_b0_surp {w x y : ℕ} (hw : 3 ≤ w)
    (hx : x ≤ (2 * w + 1) / 3) (hy : y ≤ (2 * w + 1) / 5) (hsum : w + 2 ≤ x + y) :
    let E := x + y - 1 - w
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t) / 3 < x ∧
      E + 2 ≤ w - (2 * w + 1 - t) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t) / 5 < y ∧
      E + 2 ≤ w - (2 * w + 1 - t) / 5 - t) := by
  intro E
  have hx3 : 3 * x ≤ 2 * w + 1 := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy5 : 5 * y ≤ 2 * w + 1 := le_trans (Nat.mul_le_mul_left 5 hy) (Nat.mul_div_le _ 5)
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  right
  have hres := smart_div_target (w := w) (B := 0) (d := 5) (z := y) (opp := x)
    (G_s := 0) (G_o := 0) (tgt := E + 2) (by omega) (by omega) (by omega) (by omega)
    (fun h0 => by omega)
    (fun h1 h2 => by omega)
    (fun h2 => ⟨by linarith, by linarith⟩)
  rcases hres with ⟨t, h1, h2, h3, h4⟩
  simp only [Nat.zero_sub, add_zero] at h2 h3 h4
  exact ⟨t, h1, h2, h3, h4⟩
lemma noTrig_s1_5_multi_surp {w b x y G_R G_B : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hb1 : 1 ≤ b)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / 5)
    (hsum : w + 2 ≤ x + y) (hG : b ≤ 6 * (G_R + G_B) + 1) :
    let E := x + y - 1 - w
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      E + 1 ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (b - t)) / 5 < y + G_B ∧
      E + 1 ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 5 - t) := by
  intro E
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy5 : 5 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy) (Nat.mul_div_le _ 5)
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  clear hx hy
  by_cases hB :
      (2 * w + 1 + b < 5 * (y + G_B) → E + 1 + (2 * w + 1 + b) / 5 ≤ w + G_B + G_R) ∧
      (2 * w + 1 < b + 5 * (y + G_B) → 5 * (y + G_B) ≤ 2 * w + 1 + b →
        2 * (E + 1) + b + 1 + 2 * y ≤ 5 * (y + G_B) + 2 * G_R) ∧
      (b + 5 * (y + G_B) ≤ 2 * w + 1 → E + 1 + w + 1 + y ≤ 5 * (y + G_B) + G_R)
  · right
    have hres := smart_div_target (w := w) (B := b) (d := 5) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := E + 1) (by omega) (by omega) (by omega) (by omega)
      hB.1
      (fun h1 h2 => ⟨hB.2.1 h1 h2, by have := hB.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2.2 h2, by have := hB.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩
  · left
    have hfB : (2 * w + 1 + b < 5 * (y + G_B) ∧ w + G_B + G_R < E + 1 + (2 * w + 1 + b) / 5) ∨
        (2 * w + 1 < b + 5 * (y + G_B) ∧ 5 * (y + G_B) ≤ 2 * w + 1 + b ∧
          5 * (y + G_B) + 2 * G_R < 2 * (E + 1) + b + 1 + 2 * y) ∨
        (b + 5 * (y + G_B) ≤ 2 * w + 1 ∧ 5 * (y + G_B) + G_R < E + 1 + w + 1 + y) := by
      by_contra hn; push Not at hn
      exact hB ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hB
    have hq5 := Nat.mul_div_le (2 * w + 1 + b) 5
    have hq3 := Nat.mul_div_le (2 * w + 1 + b) 3
    have h0R : 2 * w + 1 + b < 3 * (x + G_R) → E + 1 + (2 * w + 1 + b) / 3 ≤ w + G_R + G_B := by
      intro _; rcases hfB with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1R : 2 * w + 1 < b + 3 * (x + G_R) → 3 * (x + G_R) ≤ 2 * w + 1 + b →
        2 * (E + 1) + b + 1 + 2 * x ≤ 3 * (x + G_R) + 2 * G_B := by
      intro _ _; rcases hfB with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2R : b + 3 * (x + G_R) ≤ 2 * w + 1 → E + 1 + w + 1 + x ≤ 3 * (x + G_R) + G_B := by
      intro _; rcases hfB with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
      (G_s := G_R) (G_o := G_B) (tgt := E + 1) le_rfl (by omega) (by omega) (by omega)
      h0R (fun h1 h2 => ⟨h1R h1 h2, by have := h1R h1 h2; linarith⟩)
      (fun h2 => ⟨h2R h2, by have := h2R h2; linarith⟩)
end Erdos561
end Mod48
section Mod49
namespace Erdos561
lemma nat_log2_add_one_le {M k : ℕ} (hM1 : 1 ≤ M) (hM : M < 2 ^ k) : Nat.log 2 M + 1 ≤ k := by
  have hlt : Nat.log 2 M < k := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hM
  omega
def BRBFail (w b d x y Gx Gy tgt q : ℕ) : Prop :=
  (2 * w + 1 + b < d * (x + Gx) ∧ w + Gx + Gy < tgt + q) ∨
  (2 * w + 1 < b + d * (x + Gx) ∧ d * (x + Gx) ≤ 2 * w + 1 + b ∧
    (d * (x + Gx) + 2 * Gy < 2 * tgt + b + 1 + 2 * x ∨ d * (x + Gx) + 2 * (y + Gy) ≤ 2 * w + 3 + b)) ∨
  (b + d * (x + Gx) ≤ 2 * w + 1 ∧
    (d * (x + Gx) + (y + Gy) ≤ 2 * w + 2 ∨ d * (x + Gx) + Gy < tgt + w + 1 + x))
private lemma smart_div_one_side {w b d x y Gx Gy tgt : ℕ}
    (hd : 3 ≤ d) (hbw : b ≤ 2 * w + 1) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + Gy ∧ (2 * w + 1 - t + (b - t)) / d < x + Gx ∧
        tgt ≤ w + Gx + Gy - (2 * w + 1 - t + (b - t)) / d - t) ∨
    BRBFail w b d x y Gx Gy tgt ((2 * w + 1 + b) / d) := by
  by_cases h0 : 2 * w + 1 + b < d * (x + Gx)
  · by_cases hs : tgt + (2 * w + 1 + b) / d ≤ w + Gx + Gy
    · left
      have hdiv : (2 * w + 1 + b) / d < x + Gx := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (x + Gx) d]; exact h0
      exact ⟨0, by omega, by omega, by simpa only [Nat.sub_zero] using hdiv, by simp only [Nat.sub_zero]; omega⟩
    · exact Or.inr (Or.inl ⟨h0, by omega⟩)
  · by_cases h1 : 2 * w + 1 < b + d * (x + Gx)
    · by_cases hs : 2 * tgt + b + 1 + 2 * x ≤ d * (x + Gx) + 2 * Gy ∧ 2 * w + 3 + b < d * (x + Gx) + 2 * (y + Gy)
      · exact Or.inl (smart_div_target hd hbw hx hy (fun h => absurd h (by omega))
          (fun _ _ => hs) (fun h => absurd h (by omega)))
      · refine Or.inr (Or.inr (Or.inl ⟨h1, by omega, ?_⟩))
        by_contra hc; push Not at hc; exact hs ⟨by omega, by omega⟩
    · by_cases hs : 2 * w + 2 < d * (x + Gx) + (y + Gy) ∧ tgt + w + 1 + x ≤ d * (x + Gx) + Gy
      · left
        have hmul : 3 ≤ d * (x + Gx) := by
          have := Nat.mul_le_mul hd (show 1 ≤ x + Gx by omega); omega
        refine ⟨2 * w + 2 - d * (x + Gx), by omega, by omega, ?_, ?_⟩
        · have hsub : 2 * w + 1 - (2 * w + 2 - d * (x + Gx)) + (b - (2 * w + 2 - d * (x + Gx))) =
              d * (x + Gx) - 1 := by omega
          rw [hsub, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (x + Gx) d]; omega
        · have hsub : 2 * w + 1 - (2 * w + 2 - d * (x + Gx)) + (b - (2 * w + 2 - d * (x + Gx))) =
              d * (x + Gx) - 1 := by omega
          rw [hsub]
          have hdiv : (d * (x + Gx) - 1) / d < x + Gx := by
            rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (x + Gx) d]; omega
          omega
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
        by_contra hc; push Not at hc; exact hs ⟨by omega, by omega⟩
lemma smart_div_bRB_choice {w bR bB dR dB x y GR GB tgt : ℕ}
    (hdR : 3 ≤ dR) (hdB : 3 ≤ dB) (hbRw : bR ≤ 2 * w + 1) (hbBw : bB ≤ 2 * w + 1)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hfail : BRBFail w bR dR x y GR GB tgt ((2 * w + 1 + bR) / dR) →
      BRBFail w bB dB y x GB GR tgt ((2 * w + 1 + bB) / dB) → False) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  rcases smart_div_one_side hdR hbRw hx hy (Gx := GR) (Gy := GB) (tgt := tgt) with hR | hRf
  · exact Or.inl hR
  · rcases smart_div_one_side hdB hbBw hy hx (Gx := GB) (Gy := GR) (tgt := tgt) with ⟨t, h1, h2, h3, h4⟩ | hBf
    · exact Or.inr ⟨t, h1, h2, h3, by omega⟩
    · exact False.elim (hfail hRf hBf)
private lemma trig_A1a_M3_core {w b bR bB GR GB x y bonus q3 q4 q4R q3B T : ℕ}
    (h3b : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx : x ≤ q4) (hy : y ≤ q3)
    (h3q : 3 * q3 ≤ 2 * w + 1 + b) (h4q : 4 * q4 ≤ 2 * w + 1 + b)
    (h4R : 4 * q4R ≤ 2 * w + 1 + bR) (h3B : 3 * q3B ≤ 2 * w + 1 + bB)
    (hT : T + 2 * w + bonus = x + y + q3)
    (hR : BRBFail w bR 4 x y GR GB T q4R)
    (hB : BRBFail w bB 3 y x GB GR T q3B) :
    False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3 | hR3⟩ | ⟨hR1, hR2 | hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3 | hB3⟩ | ⟨hB1, hB2 | hB2⟩ <;>
  linarith
lemma trig_A1a_M3_arith {w b bR bB GR GB x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 4) (hy_hi : y ≤ (2 * w + 1 + b) / 3)
    (hE_gt : (w - (2 * w + 1 + b) / 3) + bonus < x + y - 1 - w) :
    let tgt := (x + y - 1 - w) + 1 - (w - (2 * w + 1 + b) / 3) - bonus
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 4 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 4 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 3 < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 3 - t) := by
  intro tgt
  set q3 := (2 * w + 1 + b) / 3
  set q4 := (2 * w + 1 + b) / 4
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * q4 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; omega
  have hbon := hbon2 hb1
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hT : tgt + 2 * w + bonus = x + y + q3 := by omega
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact trig_A1a_M3_core h3b hbRB hG hbon hx_hi hy_hi h3q h4q (Nat.mul_div_le _ 4) (Nat.mul_div_le _ 3) hT hR hB
lemma trig_A1a_Mge4_arith {w b u_t u₁ v₁ bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w)
    (hut2 : 2 ≤ u_t) (hu1 : 2 ≤ u₁) (hv1 : 2 ≤ v₁) (hM4 : 4 ≤ u₁ + v₁ - 2)
    (hnotEE : ¬ (Even (u₁ - 1) ∧ Even (v₁ - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hE_gt : (w - (2 * w + 1 + b) / (u_t + 1)) + bonus <
      (2 * w + 1 + b) / (u₁ + 1) + (2 * w + 1 + b) / (v₁ + 1) - 1 - w) :
    let M := u₁ + v₁ - 2
    Nat.log 2 M + 1 + (if u₁ = 2 ∨ v₁ = 2 then 0 else 1) ≤
      (w - (2 * w + 1 + b) / (u_t + 1)) + bonus := by
  intro M
  have hqu : (2 * w + 1 + b) / (u_t + 1) ≤ (2 * w + 1 + b) / 3 := Nat.div_le_div_left (by omega) (by omega)
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hsum_q : (2 * w + 1 + b) / (u₁ + 1) + (2 * w + 1 + b) / (v₁ + 1) ≤
      (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
    by_cases h1 : u₁ = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by omega)
      rw [h1]; omega
    · by_cases h2 : v₁ = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by omega)
        rw [h2]; omega
      · have h5 : 4 ≤ u₁ ∨ 4 ≤ v₁ := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u₁ = 3 by omega]; decide, by rw [show v₁ = 3 by omega]; decide⟩
        rcases h5 with h5 | h5
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by omega); omega
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; omega
  have hbon := hbon2 hb1
  have hSrem1 : 1 ≤ w - (2 * w + 1 + b) / (u_t + 1) := by omega
  by_cases hu2v2 : u₁ = 2 ∨ v₁ = 2
  · rw [if_pos hu2v2, add_zero]
    by_cases hM7 : M ≤ 7
    · have hl := nat_log2_add_one_le (M := M) (k := 3) (by omega) (by norm_num; omega); omega
    · have hM15 : M ≤ 15 := by
        by_contra hgt; push Not at hgt
        rcases hu2v2 with h1 | h1
        · have hvq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ v₁ + 1) (by omega)
          have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
          rw [h1] at hE_gt; omega
        · have huq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ u₁ + 1) (by omega)
          have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
          rw [h1] at hE_gt; omega
      have hl := nat_log2_add_one_le (M := M) (k := 4) (by omega) (by norm_num; omega)
      have hSrem2 : 2 ≤ w - (2 * w + 1 + b) / (u_t + 1) := by
        by_contra hlt; push Not at hlt
        rcases hu2v2 with h1 | h1
        · have hvq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ v₁ + 1) (by omega)
          have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
          rw [h1] at hE_gt; omega
        · have huq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ u₁ + 1) (by omega)
          have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
          rw [h1] at hE_gt; omega
      omega
  · rw [if_neg hu2v2]
    have hM7 : M ≤ 7 := by
      by_contra hgt; push Not at hgt
      have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
      have h6 : 6 ≤ u₁ ∨ 6 ≤ v₁ := by
        by_contra hno; push Not at hno
        exact hnotEE ⟨by rw [show u₁ = 5 by omega]; decide, by rw [show v₁ = 5 by omega]; decide⟩
      rcases h6 with h6 | h6
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by omega); omega
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ v₁ + 1) (by omega); omega
    have hl := nat_log2_add_one_le (M := M) (k := 3) (by omega) (by norm_num; omega)
    have hSrem2 : 2 ≤ w - (2 * w + 1 + b) / (u_t + 1) := by
      by_contra hlt; push Not at hlt
      have h5 : 4 ≤ u₁ ∨ 4 ≤ v₁ := by
        by_contra hno; push Not at hno
        exact hnotEE ⟨by rw [show u₁ = 3 by omega]; decide, by rw [show v₁ = 3 by omega]; decide⟩
      rcases h5 with h5 | h5
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by omega); omega
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by omega); omega
    omega
end Erdos561
end Mod49
section Mod50
namespace Erdos561
lemma lift_bRB_div {w bR bB dR dB dR' dB' x y GR GB tgt : ℕ}
    (hdR : 3 ≤ dR) (hdB : 3 ≤ dB) (hR : dR ≤ dR') (hB : dB ≤ dB')
    (h : (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
        (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t)) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR' < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR' - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB' < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB' - t) := by
  rcases h with ⟨t, h1, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩
  · left
    have hdiv := Nat.div_le_div_left (a := 2 * w + 1 - t + (bR - t)) hR (by omega)
    exact ⟨t, h1, h2, by omega, by omega⟩
  · right
    have hdiv := Nat.div_le_div_left (a := 2 * w + 1 - t + (bB - t)) hB (by omega)
    exact ⟨t, h1, h2, by omega, by omega⟩
def BRBFailLin (w b d x y Gx Gy T : ℕ) : Prop :=
  (2 * w + 1 + b < d * (x + Gx) ∧ d * (w + Gx + Gy + 1) ≤ d * T + 2 * w + 1 + b) ∨
  (2 * w + 1 < b + d * (x + Gx) ∧ d * (x + Gx) ≤ 2 * w + 1 + b ∧
    d * (x + Gx) + 2 * Gy < 2 * T + b + 1 + 2 * x) ∨
  (2 * w + 1 < b + d * (x + Gx) ∧ d * (x + Gx) ≤ 2 * w + 1 + b ∧
    d * (x + Gx) + 2 * (y + Gy) ≤ 2 * w + 3 + b) ∨
  (b + d * (x + Gx) ≤ 2 * w + 1 ∧ d * (x + Gx) + (y + Gy) ≤ 2 * w + 2) ∨
  (b + d * (x + Gx) ≤ 2 * w + 1 ∧ d * (x + Gx) + Gy < T + w + 1 + x)
lemma brbFail_to_lin {w b d x y Gx Gy T q : ℕ}
    (hdq : d * q ≤ 2 * w + 1 + b) (h : BRBFail w b d x y Gx Gy T q) :
    BRBFailLin w b d x y Gx Gy T := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2 | h2⟩
  · left; refine ⟨h1, ?_⟩
    have hmul : d * (w + Gx + Gy + 1) ≤ d * (T + q) := Nat.mul_le_mul_left d h2
    linarith only [hmul, hdq]
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
lemma nat_log2_add2_lin {M w : ℕ} (hw3 : 3 ≤ w) (hM : M ≤ 2 * w - 2) :
    8 * (Nat.log 2 M + 2) ≤ w + 39 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  by_cases h7 : 7 ≤ Nat.log 2 M
  · have hpow := Nat.pow_log_le_self 2 hM0
    have haux : ∀ k, 7 ≤ k → 16 * (k + 2) ≤ 2 ^ k + 76 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2n : 128 ≤ 2 ^ n := by
          calc 128 = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        rw [Nat.pow_succ]; omega
    have := haux (Nat.log 2 M) h7; omega
  · by_cases h5 : Nat.log 2 M ≤ 2
    · omega
    · have hpow := Nat.pow_log_le_self 2 hM0
      have hcases : Nat.log 2 M = 3 ∨ Nat.log 2 M = 4 ∨ Nat.log 2 M = 5 ∨ Nat.log 2 M = 6 := by omega
      rcases hcases with h | h | h | h <;> (rw [h] at hpow ⊢; norm_num at hpow; omega)
lemma trig_htrig3_S4_wsubq5_arith {w b G u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hbG : b = 0 ∨ b ≤ 6 * G + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + G - (2 * w + 1 + b) / 3) + (w - (2 * w + 1 + b) / 5) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); rw [h1]; omega
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega); rw [h2]; omega
      · have h4 : 4 ≤ u ∨ 4 ≤ v := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
        rcases h4 with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); omega
  rcases hbG with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have hbon := hbon2 (by omega); omega
lemma trig_htrig3_s0_ge6_Shr_arith {w b G u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hbG : b = 0 ∨ b ≤ 6 * G + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs6 : 7 ≤ u + v)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + G - (2 * w + 1 + b) / 3) + (w - (2 * w + 1 + b) / 6) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      max ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6) ((2 * w + 1 + b) / 4 + (2 * w + 1 + b) / 5) := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v + 1) (by omega)
      rw [h1]; exact le_trans (by omega) (le_max_left ..)
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ u + 1) (by omega)
        rw [h2]; exact le_trans (by omega) (le_max_left ..)
      · rcases (show 4 ≤ u ∨ 4 ≤ v by omega) with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega)
          exact le_trans (by omega) (le_max_right ..)
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega)
          exact le_trans (by omega) (le_max_right ..)
  rcases hbG with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have hbon := hbon2 (by omega); omega
end Erdos561
end Mod50
section Mod51
namespace Erdos561
private lemma bRB_35_7w12_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 12 * T + 15 ≤ 3 * w + 2 * b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
lemma trig_s1_E_le_7w12_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (7 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q_hi : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q_hi : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; simp only [add_zero] at hx_hi hy5 hE_gt h3q_hi h5q_hi; omega
  have hbon := hbon2 hb1
  have hGt : b ≤ 6 * Gt + 1 := hbGt.resolve_left (by omega)
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by dsimp only [q3] at hE_gt ⊢; omega
  have h12 : 12 * ((7 * w + 3) / 12) ≤ 7 * w + 3 := Nat.mul_div_le _ 12
  have hT : 12 * tgt + 15 ≤ 3 * w + 2 * b := by dsimp only [tgt, q3] at *; omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_7w12_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
private lemma bRB_36_8w12_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 12 * T + 15 ≤ 4 * w + 2 * b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
lemma trig_s1_E_le_8w12_arith {w b bR bB dR dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hdR3 : 3 ≤ dR) (hdB3 : 3 ≤ dB) (hd_sum : 9 ≤ dR + dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / dR) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (8 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  have h3q_hi : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; simp only [add_zero] at hx_hi hy_hi hE_gt h3q_hi
    have h4q : 4 * ((2 * w + 1) / 4) ≤ 2 * w + 1 := Nat.mul_div_le _ 4
    have h5q : 5 * ((2 * w + 1) / 5) ≤ 2 * w + 1 := Nat.mul_div_le _ 5
    have h6q : 6 * ((2 * w + 1) / 6) ≤ 2 * w + 1 := Nat.mul_div_le _ 6
    by_cases h1 : dR = 3
    · have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 6 ≤ dB) (by omega); rw [h1] at hx_hi; omega
    · by_cases h2 : dB = 3
      · have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 6 ≤ dR) (by omega); rw [h2] at hy_hi; omega
      · rcases (show 5 ≤ dR ∨ 5 ≤ dB by omega) with h5 | h5
        · have := Nat.div_le_div_left (a := 2 * w + 1) h5 (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 4 ≤ dB) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 4 ≤ dR) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1) h5 (by omega); omega
  have hbon := hbon2 hb1
  have hGt : b ≤ 6 * Gt + 1 := hbGt.resolve_left (by omega)
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by dsimp only [q3] at hE_gt ⊢; omega
  have h12 : 12 * ((8 * w + 3) / 12) ≤ 8 * w + 3 := Nat.mul_div_le _ 12
  have hT : 12 * tgt + 15 ≤ 4 * w + 2 * b := by dsimp only [tgt, q3] at *; omega
  by_cases h1 : dR = 3
  · refine lift_bRB_div (by norm_num) (by norm_num) hdR3 (by omega : 6 ≤ dB) ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 6 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    exact bRB_36_8w12_core h3b2 hbRB hG (by rw [h1] at hx_hi; omega) h6y hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)
  · by_cases h2 : dB = 3
    · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 6 ≤ dR) hdB3 ?_
      have h6x : 6 * x ≤ 2 * w + 1 + b := by
        have := le_trans hx_hi (Nat.div_le_div_left (by omega : 6 ≤ dR) (by omega))
        have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
      have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 3) (dB := 6)
        (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
          bRB_36_8w12_core h3b2 (by omega) (by omega) (by rw [h2] at hy_hi; omega) h6x (by omega) hT
            (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB))
      rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
      · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
      · exact Or.inl ⟨t, a1, a2, a3, by omega⟩
    · exfalso
      rcases (show 5 ≤ dB ∨ 5 ≤ dR by omega) with h5 | h5
      · have h4x : 4 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left (by omega : 4 ≤ dR) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5y : 5 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        linarith only [h3b2, h4x, h5y, hE]
      · have h4y : 4 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left (by omega : 4 ≤ dB) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5x : 5 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        linarith only [h3b2, h4y, h5x, hE]
lemma trig_s1_K2_bdry4_arith {w b w2 b2 Gt u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + Gt - (2 * w + 1 + b) / 3) + (w2 - (2 * w2 + 1 + b2) / 5) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h5q2 : 5 * ((2 * w2 + 1 + b2) / 5) ≤ 2 * w2 + 1 + b2 := Nat.mul_div_le _ 5
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); rw [h1]; omega
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega); rw [h2]; omega
      · have h4 : 4 ≤ u ∨ 4 ≤ v := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
        rcases h4 with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); omega
  rcases hbGt with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega
lemma trig_s1_K2_bdry5_arith {w b w2 b2 Gt u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs6 : 7 ≤ u + v)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + Gt - (2 * w + 1 + b) / 3) + (w2 - (2 * w2 + 1 + b2) / 4) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  have h4q2 : 4 * ((2 * w2 + 1 + b2) / 4) ≤ 2 * w2 + 1 + b2 := Nat.mul_div_le _ 4
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      max ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6) ((2 * w + 1 + b) / 4 + (2 * w + 1 + b) / 5) := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v + 1) (by omega)
      rw [h1]; exact le_trans (by omega) (le_max_left ..)
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ u + 1) (by omega)
        rw [h2]; exact le_trans (by omega) (le_max_left ..)
      · rcases (show 4 ≤ u ∨ 4 ≤ v by omega) with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega)
          exact le_trans (by omega) (le_max_right ..)
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega)
          exact le_trans (by omega) (le_max_right ..)
  rcases hbGt with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega
lemma trig_s1_w4_trig_M3_arith {w b w2 b2 G4 u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (hbG4 : b = 0 ∨ b ≤ 6 * G4 + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w - (2 * w + 1 + b) / 3) + (w2 + G4 - (2 * w2 + 1 + b2 / 2) / 3) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h3q2 : 3 * ((2 * w2 + 1 + b2 / 2) / 3) ≤ 2 * w2 + 1 + b2 / 2 := Nat.mul_div_le _ 3
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); rw [h1]; omega
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega); rw [h2]; omega
      · have h4 : 4 ≤ u ∨ 4 ≤ v := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
        rcases h4 with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); omega
  rcases hbG4 with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega
lemma trig_s1_h5_trig_Mge4_arith {w b w2 b2 G' M bonus : ℕ}
    (hw3 : 3 ≤ w) (hw2_3 : 3 ≤ w2) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2)
    (h3b2' : 3 * b2 + 2 ≤ 2 * w2) (hM1 : 1 ≤ M) (hM : M ≤ 2 * w - 2)
    (hbG' : b = 0 ∨ b ≤ 6 * G' + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    (b - 1) / 2 + (Nat.log 2 M + 2) ≤
      (w - (2 * w + 1 + b) / 3) + (w2 + G' - (2 * w2 + 1 + b2 / 2) / 4) + bonus := by
  have hlog := nat_log2_add2_lin hw3 hM
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q2 : 4 * ((2 * w2 + 1 + b2 / 2) / 4) ≤ 2 * w2 + 1 + b2 / 2 := Nat.mul_div_le _ 4
  have hlog_sm : ∀ k, M < 2 ^ k → Nat.log 2 M + 1 ≤ k := fun k hk =>
    nat_log2_add_one_le (M := M) (k := k) hM1 hk
  have hb_bon : b = 0 ∨ (1 ≤ b ∧ b ≤ 6 * G' + 1 ∧ 2 ≤ bonus) := by
    rcases hbG' with rfl | hG
    · exact Or.inl rfl
    · by_cases hb0 : b = 0
      · exact Or.inl hb0
      · exact Or.inr ⟨by omega, hG, hbon2 (by omega)⟩
  rcases hb_bon with rfl | ⟨hb1, hG, hbon⟩
  · by_cases hw16 : 16 ≤ w
    · omega
    · by_cases hw9 : 9 ≤ w
      · have := hlog_sm 5 (by norm_num; omega); omega
      · by_cases hw5 : 5 ≤ w
        · have := hlog_sm 4 (by norm_num; omega); omega
        · have := hlog_sm 3 (by norm_num; omega); omega
  · by_cases hw16 : 16 ≤ w
    · omega
    · by_cases hw9 : 9 ≤ w
      · have := hlog_sm 5 (by norm_num; omega); omega
      · by_cases hw5 : 5 ≤ w
        · have := hlog_sm 4 (by norm_num; omega); omega
        · have := hlog_sm 3 (by norm_num; omega); omega
private lemma bRB_s1_gt_b5_c36 {w b bR bB GR GB Gmin x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hGmin : Gmin ≤ GR + GB)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : w + 2 ≤ x + y)
    (hT : 3 * T + b ≤ w + 3 * Gmin + 1)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
private lemma bRB_s1_gt_b5_c45 {w b bR bB GR GB Gmin x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hGmin : Gmin ≤ GR + GB)
    (hx : 4 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : w + 2 ≤ x + y)
    (hT : 3 * T + b ≤ w + 3 * Gmin + 1)
    (hR : BRBFailLin w bR 4 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
lemma trig_s1_s1_ge6_surp_arith {w b bR bB dR dB GR GB x y : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hdR3 : 3 ≤ dR) (hdB3 : 3 ≤ dB) (hd_sum : 9 ≤ dR + dB)
    (hG : b ≤ 6 * (GR + GB) + 1)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / dR) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE : w + 2 ≤ x + y) :
    let tgt := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  set q3 := (2 * w + 1 + b) / 3
  set Gmin := (b + 4) / 6
  have h3q_lo : 2 * w + 1 + b ≤ 3 * q3 + 2 := by dsimp only [q3]; omega
  have hGmin : Gmin ≤ GR + GB := by dsimp only [Gmin]; omega
  have hT : 3 * tgt + b ≤ w + 3 * Gmin + 1 := by dsimp only [tgt, q3, Gmin] at *; omega
  by_cases h1 : dR = 3
  · refine lift_bRB_div (by norm_num) (by norm_num) hdR3 (by omega : 6 ≤ dB) ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 6 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    exact bRB_s1_gt_b5_c36 h3b2 hbRB hG hGmin (by rw [h1] at hx_hi; omega) h6y hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)
  · by_cases h2 : dB = 3
    · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 6 ≤ dR) hdB3 ?_
      have h6x : 6 * x ≤ 2 * w + 1 + b := by
        have := le_trans hx_hi (Nat.div_le_div_left (by omega : 6 ≤ dR) (by omega))
        have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
      have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 3) (dB := 6)
        (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
          bRB_s1_gt_b5_c36 h3b2 (by omega) (by omega) (by omega) (by rw [h2] at hy_hi; omega) h6x (by omega) hT
            (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB))
      rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
      · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
      · exact Or.inl ⟨t, a1, a2, a3, by omega⟩
    · rcases (show 5 ≤ dB ∨ 5 ≤ dR by omega) with h5 | h5
      · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 4 ≤ dR) h5 ?_
        refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
        intro hR hB
        have h4x : 4 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left (by omega : 4 ≤ dR) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5y : 5 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        exact bRB_s1_gt_b5_c45 h3b2 hbRB hG hGmin h4x h5y hE hT
          (brbFail_to_lin (Nat.mul_div_le _ 4) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
      · refine lift_bRB_div (by norm_num) (by norm_num) h5 (by omega : 4 ≤ dB) ?_
        have h4y : 4 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left (by omega : 4 ≤ dB) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5x : 5 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 4) (dB := 5)
          (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
          (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
            bRB_s1_gt_b5_c45 h3b2 (by omega) (by omega) (by omega) h4y h5x (by omega) hT
              (brbFail_to_lin (Nat.mul_div_le _ 4) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB))
        rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
        · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
        · exact Or.inl ⟨t, a1, a2, a3, by omega⟩
private lemma bRB_35_opt1_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 14 ≤ 6 * (x + y))
    (hT : 3 * T + 6 ≤ w)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
lemma trig_s1_opt1_S2_arith {w b bRt bBt bR bB dB GR GB Gt x y bonus S_ex : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b)
    (hbRtBt : bRt + bBt ≤ b) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hSex : (b + 4) / 6 ≤ S_ex)
    (hE_gt : (w + Gt - (2 * w + 1 + bRt) / 3) + S_ex + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + bRt) / 3
    let E3m := (2 * w + 1 + bBt) / 3 - 1
    let tgt := E3m - S3 - S_ex - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E3m tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qRt := (2 * w + 1 + bRt) / 3
  set qBt := (2 * w + 1 + bBt) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqRt : 3 * qRt ≤ 2 * w + 1 + bRt := Nat.mul_div_le _ 3
  have hqBt : 3 * qBt ≤ 2 * w + 1 + bBt := Nat.mul_div_le _ 3
  have hSex6 : b ≤ 6 * S_ex + 1 := by omega
  have hE : 8 * w + 14 ≤ 6 * (x + y) := by
    have hq_le : qRt ≤ q3 := Nat.div_le_div_right (by omega)
    have h1 : (w + Gt - q3) + S_ex + bonus < (x + y - 1 - w) + 1 :=
      lt_of_le_of_lt (by have := Nat.sub_le_sub_left hq_le (w + Gt); omega) hE_gt
    have hq3_le : q3 ≤ w + Gt := by omega
    have h1' : 2 * w + Gt + S_ex + bonus + 1 ≤ x + y + q3 := by omega
    linarith only [h1', h3q, hGt, hSex6, hbon]
  have hT : 3 * tgt + 6 ≤ w := by
    have hS3_eq : S3 = w + Gt - qRt := rfl
    have hE3_eq : E3m = qBt - 1 := rfl
    have hT_eq : tgt = E3m - S3 - S_ex - bonus := rfl
    clear hE_gt hSex hy_hi hx_hi hy5 h5q h3q
    omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_opt1_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
private lemma bRB_35_opt1_s1_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 3 * T + 5 ≤ b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
lemma trig_s1_opt1_s1_arith {w b bRt bBt bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b)
    (hbRtBt : bRt + bBt ≤ b) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + bRt) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + bRt) / 3
    let E3m := (2 * w + 1 + bBt) / 3 - 1
    let S1 := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    let tgt := E3m - S3 - S1 - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E3m S1 tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qRt := (2 * w + 1 + bRt) / 3
  set qBt := (2 * w + 1 + bBt) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqRt : 3 * qRt ≤ 2 * w + 1 + bRt := Nat.mul_div_le _ 3
  have hqBt : 3 * qBt ≤ 2 * w + 1 + bBt := Nat.mul_div_le _ 3
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by
    have hq_le : qRt ≤ q3 := Nat.div_le_div_right (by omega)
    have h1 : (w + Gt - q3) + bonus < (x + y - 1 - w) + 1 :=
      lt_of_le_of_lt (by have := Nat.sub_le_sub_left hq_le (w + Gt); omega) hE_gt
    have hq3_le : q3 ≤ w + Gt := by omega
    have h1' : 2 * w + Gt + bonus + 1 ≤ x + y + q3 := by omega
    linarith only [h1', h3q, hGt, hbon]
  have hT : 3 * tgt + 5 ≤ b := by
    have hS3_eq : S3 = w + Gt - qRt := rfl
    have hE3_eq : E3m = qBt - 1 := rfl
    have hS1_eq : S1 = w + (b + 4) / 6 - q3 := rfl
    have hT_eq : tgt = E3m - S3 - S1 - bonus := rfl
    clear hE_gt hy_hi hx_hi hy5 h5q
    omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_opt1_s1_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
private lemma bRB_35_opt1_half_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y))
    (hT : 6 * T + 12 ≤ 2 * w + b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
lemma trig_s1_opt1_s1_half_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b / 2) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + b / 2) / 3
    let S1 := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    let tgt := (w - 1) - S3 - S1 - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 S1 tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qh := (2 * w + 1 + b / 2) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqh : 3 * qh ≤ 2 * w + 1 + b / 2 := Nat.mul_div_le _ 3
  have hE : 8 * w + 15 ≤ 6 * (x + y) := by
    have h2 : qh ≤ w + Gt := by omega
    have h3 : 2 * w + Gt + bonus + 1 ≤ x + y + qh := by omega
    have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le _ 2
    linarith only [h3, hqh, hGt, hbon, hb2]
  have hT : 6 * tgt + 12 ≤ 2 * w + b := by
    have hS3_eq : S3 = w + Gt - qh := rfl
    have hS1_eq : S1 = w + (b + 4) / 6 - q3 := rfl
    have hT_eq : tgt = (w - 1) - S3 - S1 - bonus := rfl
    clear hE_gt hy_hi hx_hi hy5 h5q
    omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_opt1_half_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
private lemma nat_log2_add1_lin16 {M w : ℕ} (hw3 : 3 ≤ w) (hM : M ≤ 2 * w - 2) :
    16 * (Nat.log 2 M + 1) ≤ w + 80 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  by_cases h8 : 8 ≤ Nat.log 2 M
  · have hpow := Nat.pow_log_le_self 2 hM0
    have haux : ∀ k, 8 ≤ k → 32 * (k + 1) ≤ 2 ^ k + 158 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2n : 256 ≤ 2 ^ n := by
          calc 256 = 2 ^ 8 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        rw [Nat.pow_succ]; omega
    have := haux (Nat.log 2 M) h8; omega
  · by_cases h3 : Nat.log 2 M ≤ 3
    · omega
    · have hpow := Nat.pow_log_le_self 2 hM0
      have hcases : Nat.log 2 M = 4 ∨ Nat.log 2 M = 5 ∨ Nat.log 2 M = 6 ∨ Nat.log 2 M = 7 := by omega
      rcases hcases with h | h | h | h <;> (rw [h] at hpow ⊢; norm_num at hpow; omega)
private lemma bRB_35_duelBC_core {w b bRt bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRt : bRt ≤ b) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 + b ≤ 6 * (x + y) + 2 * bRt)
    (hT : 54 * T ≤ 16 * w + 6 * bRt + 24)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
private lemma bRB_36_duelBC_core {w b bRt bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRt : bRt ≤ b) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 + b ≤ 6 * (x + y) + 2 * bRt)
    (hT : 864 * T ≤ 274 * w + 96 * bRt + 1440)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
private lemma bRB_35_duelY_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y))
    (hT : 27 * T ≤ 11 * w + 12)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
private lemma duel_mul_max_le {k a b c d M : ℕ}
    (ha : k * a ≤ M) (hb : k * b ≤ M) (hc : k * c ≤ M) (hd : k * d ≤ M) :
    k * max (max a b) (max c d) ≤ M := by
  rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
  · rcases max_choice a b with h2 | h2 <;> rw [h2] <;> assumption
  · rcases max_choice c d with h2 | h2 <;> rw [h2] <;> assumption
lemma trig_s1_opt2_duel_half_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hdB5 : 5 ≤ dB) (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b / 2) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + b / 2) / 3
    let E2m := (8 * w + 1) / 9 - 1
    let E3m := w - 1
    let sl := Nat.log 2 (dB - 1) + 1
    let t1 := sl - bonus
    let t2 := (E2m + sl - S3 - 2 * bonus + 1) / 2
    let t3 := (E3m + sl - S3 - 2 * bonus + 1) / 2
    let t4 := (E2m + E3m + sl - 2 * S3 - 3 * bonus + 2) / 3
    let tgt := max (max t1 t2) (max t3 t4)
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E2m E3m sl t1 t2 t3 t4 tgt
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qh := (2 * w + 1 + b / 2) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqh : 3 * qh ≤ 2 * w + 1 + b / 2 := Nat.mul_div_le _ 3
  have hE : 8 * w + 15 ≤ 6 * (x + y) := by
    have h1 : (w + Gt - qh) + bonus < (x + y - 1 - w) + 1 := hE_gt
    have h2 : qh ≤ w + Gt := by omega
    have h3 : 2 * w + Gt + bonus < x + y + qh := by omega
    have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le _ 2
    linarith only [h3, hqh, hGt, hbon, hb2]
  have hd5 : dB = 5 := by
    by_contra hne
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 6 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    linarith only [h3b2, hx_hi, h3q, h6y, hE]
  have hsl3 : sl = 3 := by dsimp only [sl]; rw [hd5]; decide
  have hE2 : 9 * E2m + 8 ≤ 8 * w := by
    have : 9 * ((8 * w + 1) / 9) ≤ 8 * w + 1 := Nat.mul_div_le _ 9
    dsimp only [E2m]; omega
  have hS3 : 6 * S3 + 6 ≥ 2 * w := by
    have h1 : S3 + qh = w + Gt := by dsimp only [S3]; omega
    have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le _ 2
    omega
  have hbw : 4 * w + 30 ≤ 8 * b := by
    have h3x : 3 * x ≤ 2 * w + 1 + b := by linarith only [hx_hi, h3q]
    have h5y : 5 * y ≤ 2 * w + 1 + b := by linarith only [hy5, h5q]
    linarith only [h3x, h5y, hE]
  have ht1 : 27 * t1 ≤ 11 * w + 12 := by
    have : t1 = 3 - bonus := by dsimp only [t1]; rw [hsl3]
    omega
  have ht2 : 27 * t2 ≤ 11 * w + 12 := by
    have h2 : 2 * t2 ≤ E2m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
    rw [hsl3] at h2; omega
  have ht3 : 27 * t3 ≤ 11 * w + 12 := by
    have h2 : 2 * t3 ≤ E3m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
    rw [hsl3] at h2
    have hE3 : E3m = w - 1 := rfl
    omega
  have ht4 : 27 * t4 ≤ 11 * w + 12 := by
    have h3 : 3 * t4 ≤ E2m + E3m + sl - 2 * S3 - 3 * bonus + 2 := Nat.mul_div_le _ 3
    rw [hsl3] at h3
    have hE3 : E3m = w - 1 := rfl
    omega
  have hT : 27 * tgt ≤ 11 * w + 12 := duel_mul_max_le ht1 ht2 ht3 ht4
  rw [hd5]
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_duelY_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
lemma trig_s1_opt2_duel_bRB_arith {w b bRt bBt bR bB dB GR GB Gt x y bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b)
    (hbRtBt : bRt + bBt ≤ b) (hbRB : bR + bB ≤ b)
    (hdB5 : 5 ≤ dB) (hM : dB - 1 ≤ 2 * w - 2)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + bRt) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + bRt) / 3
    let E2m := (8 * w + 1) / 9 - 1
    let E3m := (2 * w + 1 + bBt) / 3 - 1
    let sl := Nat.log 2 (dB - 1) + 1
    let t1 := sl - bonus
    let t2 := (E2m + sl - S3 - 2 * bonus + 1) / 2
    let t3 := (E3m + sl - S3 - 2 * bonus + 1) / 2
    let t4 := (E2m + E3m + sl - 2 * S3 - 3 * bonus + 2) / 3
    let tgt := max (max t1 t2) (max t3 t4)
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E2m E3m sl t1 t2 t3 t4 tgt
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qRt := (2 * w + 1 + bRt) / 3
  set qBt := (2 * w + 1 + bBt) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqRt : 3 * qRt ≤ 2 * w + 1 + bRt := Nat.mul_div_le _ 3
  have hqBt : 3 * qBt ≤ 2 * w + 1 + bBt := Nat.mul_div_le _ 3
  have hsl16 : 16 * sl ≤ w + 80 := nat_log2_add1_lin16 hw3 hM
  have hE : 8 * w + 15 + b ≤ 6 * (x + y) + 2 * bRt := by
    have h1 : (w + Gt - qRt) + bonus < (x + y - 1 - w) + 1 := hE_gt
    have h2 : qRt ≤ w + Gt := by omega
    have h3 : 2 * w + Gt + bonus < x + y + qRt := by omega
    linarith only [h3, hqRt, hGt, hbon]
  have hE2 : 9 * E2m + 8 ≤ 8 * w := by
    have : 9 * ((8 * w + 1) / 9) ≤ 8 * w + 1 := Nat.mul_div_le _ 9
    dsimp only [E2m]; omega
  have hE3 : 3 * E3m + 2 ≤ 2 * w + bBt := by dsimp only [E3m]; omega
  have hS3 : 6 * S3 + 2 * bRt + 3 ≥ 2 * w + b := by
    have h1 : S3 + qRt = w + Gt := by dsimp only [S3]; omega
    omega
  have hbw : 8 * w + 59 ≤ 21 * b := by
    have h3x : 3 * x ≤ 2 * w + 1 + b := by linarith only [hx_hi, h3q]
    have h5y : 5 * y ≤ 2 * w + 1 + b := by linarith only [hy5, h5q]
    linarith only [h3x, h5y, hE, hbRtBt]
  by_cases hd5 : dB = 5
  · have hsl3 : sl = 3 := by dsimp only [sl]; rw [hd5]; decide
    have ht1 : 54 * t1 ≤ 16 * w + 6 * bRt + 24 := by
      have : t1 = 3 - bonus := by dsimp only [t1]; rw [hsl3]
      omega
    have ht2 : 54 * t2 ≤ 16 * w + 6 * bRt + 24 := by
      have h2 : 2 * t2 ≤ E2m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      rw [hsl3] at h2; omega
    have ht3 : 54 * t3 ≤ 16 * w + 6 * bRt + 24 := by
      have h2 : 2 * t3 ≤ E3m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      rw [hsl3] at h2; omega
    have ht4 : 54 * t4 ≤ 16 * w + 6 * bRt + 24 := by
      have h3 : 3 * t4 ≤ E2m + E3m + sl - 2 * S3 - 3 * bonus + 2 := Nat.mul_div_le _ 3
      rw [hsl3] at h3; omega
    have hT : 54 * tgt ≤ 16 * w + 6 * bRt + 24 := duel_mul_max_le ht1 ht2 ht3 ht4
    rw [hd5]
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    exact bRB_35_duelBC_core h3b2 (by omega) hbRB hG (by omega) (by omega) hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
  · have hd6 : 6 ≤ dB := by omega
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left hd6 (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    have ht1 : 864 * t1 ≤ 274 * w + 96 * bRt + 1440 := by
      have : t1 ≤ sl - bonus := le_rfl
      omega
    have ht2 : 864 * t2 ≤ 274 * w + 96 * bRt + 1440 := by
      have h2 : 2 * t2 ≤ E2m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      omega
    have ht3 : 864 * t3 ≤ 274 * w + 96 * bRt + 1440 := by
      have h2 : 2 * t3 ≤ E3m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      omega
    have ht4 : 864 * t4 ≤ 274 * w + 96 * bRt + 1440 := by
      have h3 : 3 * t4 ≤ E2m + E3m + sl - 2 * S3 - 3 * bonus + 2 := Nat.mul_div_le _ 3
      omega
    have hT : 864 * tgt ≤ 274 * w + 96 * bRt + 1440 := duel_mul_max_le ht1 ht2 ht3 ht4
    refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hd6 ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    exact bRB_36_duelBC_core h3b2 (by omega) hbRB hG (by omega) h6y hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)
private lemma bRB_35_halfb_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 2 * T ≤ b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith
lemma trig_s1_s0_ge5_halfb_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (b - 1) / 2
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
    subst hb0; simp only [add_zero] at hx_hi hy5 hE_gt h3q h5q; omega
  have hbon := hbon2 hb1
  have hGt : b ≤ 6 * Gt + 1 := hbGt.resolve_left (by omega)
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by dsimp only [q3] at hE_gt ⊢; omega
  have hT : 2 * tgt ≤ b := by dsimp only [tgt]; omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_halfb_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
end Erdos561
end Mod51
section Mod52
namespace Erdos561
theorem fitBdry_eleven_arithmetic {w k m P W t : ℕ}
    (ws : m≤k) (ks : k≤w) (ps : m≤P) (narrow : m≤(2*m+4)/3+6)
    (budget : P+k+t+8≤W)
    (pen :
      (w-(5*(2*w+1)/12+1))+(k-(5*(2*k+1)/12+1))+(m-(5*(2*m+1)/12+1))≤t ∨
      (w-(2*w+4)/3)+(k-(2*k+4)/3)+(m-(2*m+4)/3)≤t+(2*w+4)/10 ∨
      (w-(2*w+4)/4)+(k-(2*k+4)/4)+(m-(2*m+4)/4)≤t+(2*w+4)/6) :
    2*((2*k+4)/3)≤W ∧ (2*k+4)/3+P+m≤W := by
  rcases pen with pure|two|three <;> omega
end Erdos561
end Mod52
section Mod53
open Finset SimpleGraph
open scoped Classical
namespace Erdos561.FitBdryDegreeBounds
set_option maxHeartbeats 2000000 in
private theorem rational_fiber {N t : ℕ} (L : Finset (Fin (t+1))) {S P : Finset (Fin N)} (sub : P⊆S) :
    ((univ : Finset (Fin N → Fin (t+1))).filter (fun f => S.filter (fun x => f x∈L)=P)).card =
      L.card^P.card*((t+1)-L.card)^(S.card-P.card)*(t+1)^(N-S.card) := by
  classical
  let allowed (x : Fin N) : Finset (Fin (t+1)) :=
    if x∈S then (if x∈P then L else univ\L) else univ
  have eq : (univ : Finset (Fin N → Fin (t+1))).filter (fun f => S.filter (fun x => f x∈L)=P) =
      Fintype.piFinset allowed := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro same x
      by_cases xs : x∈S
      · have iff := Finset.ext_iff.mp same x
        simp only [mem_filter,xs,true_and] at iff
        by_cases xp : x∈P <;> simp_all [allowed]
      · simp [allowed,xs]
    · intro good
      ext x
      have := good x
      by_cases xs : x∈S <;> by_cases xp : x∈P <;> simp_all [allowed]
      exact xs (sub xp)
  have pcard (x) : (allowed x).card = if x∈S then (if x∈P then L.card else (t+1)-L.card) else t+1 := by
    simp only [allowed]
    split_ifs <;> simp [card_sdiff_of_subset (subset_univ L)]
  rw [eq,Fintype.card_piFinset]
  simp_rw [pcard]
  rw [Finset.prod_ite]
  have inside : (univ : Finset (Fin N)).filter (·∈S)=S := by ext; simp
  have outside : (univ : Finset (Fin N)).filter (·∉S)=univ\S := by ext; simp
  rw [inside,outside,Finset.prod_ite,prod_const,prod_const,prod_const]
  have rem : S.filter (·∉P)=S\P := by ext; simp
  have part : S.filter (·∈P)=P := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp fun h => sub h
  rw [part,rem,card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ _),Finset.card_univ,Fintype.card_fin]
set_option maxHeartbeats 2000000 in
private theorem rational_bad {N t r : ℕ} (L : Finset (Fin (t+1))) (S : Finset (Fin N)) (z : Fin N) (out : z∉S) :
    ((univ : Finset (Fin N → Fin (t+1))).filter
      (fun f => f z∉L ∧ (S.filter (fun x => f x∈L)).card < r)).card =
    (∑ i ∈ range r, S.card.choose i * (L.card^i*((t+1)-L.card)^(S.card-i)))*((t+1)-L.card)*(t+1)^(N-(S.card+1)) := by
  classical
  let F := (univ : Finset (Fin N → Fin (t+1))).filter (fun f => f z∉L)
  let chooseZero (f : Fin N → Fin (t+1)) := S.filter (fun x => f x∈L)
  have slice (i) : ((F.filter (fun f => (chooseZero f).card=i))).card =
      S.card.choose i*((L.card^i*((t+1)-L.card)^(S.card-i))*((t+1)-L.card))*(t+1)^(N-(S.card+1)) := by
    have sum := sum_card_fiberwise_eq_card_filter F (S.powersetCard i) chooseZero
    have eq : F.filter (fun f => chooseZero f ∈ S.powersetCard i) = F.filter (fun f => (chooseZero f).card=i) := by
      ext f
      simp only [mem_filter,mem_powersetCard,chooseZero,filter_subset,true_and]
    rw [← eq,← sum]
    calc ∑ P ∈ S.powersetCard i, (F.filter (fun f => chooseZero f=P)).card =
         ∑ _P ∈ S.powersetCard i, (((L.card^i*((t+1)-L.card)^(S.card-i))*((t+1)-L.card))*(t+1)^(N-(S.card+1))) := by
           apply sum_congr rfl
           intro P hP
           obtain ⟨sub,count⟩ := mem_powersetCard.mp hP
           rw [← count]
           have fix := rational_fiber L (N:=N) (P:=P) (S:=insert z S) (sub.trans (subset_insert ..))
           have eq : F.filter (fun f => chooseZero f=P) =
               (univ : Finset (Fin N→Fin (t+1))).filter (fun f => (insert z S).filter (fun x => f x∈L)=P) := by
             ext f
             simp only [F,mem_filter,mem_univ,true_and,chooseZero]
             by_cases z0 : f z∈L
             · have outP : z∉P := fun zp => out (sub zp)
               simp only [z0,not_true_eq_false,false_and,false_iff]
               intro same
               exact outP (same ▸ mem_filter.mpr ⟨mem_insert_self z S,z0⟩)
             · simp [Finset.filter_insert,z0]
           have cardP := card_le_card sub
           rw [eq,fix,card_insert_of_notMem out]
           rw [show S.card+1-P.card=S.card-P.card+1 by omega,pow_succ]
           ring
      _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]; simp only [Nat.cast_id]; ring
  have sum := sum_card_fiberwise_eq_card_filter F (range r) (fun f => (chooseZero f).card)
  simp only [mem_range] at sum
  have e : (univ.filter (fun f : Fin N→Fin (t+1) => f z∉L ∧ (chooseZero f).card<r)) =
      F.filter (fun f => (chooseZero f).card<r) := by ext; simp [F]
  change (univ.filter (fun f : Fin N→Fin (t+1) => f z∉L ∧ (chooseZero f).card<r)).card=_
  rw [e]
  simp_rw [← sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simpa only [Nat.mul_assoc] using slice i
set_option maxHeartbeats 2000000 in
theorem vertex_neighbor_cover_rational {N t r den : ℕ} (L : Finset (Fin (t+1))) (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (d cost : Fin N → ℕ) (dpos : ∀ z∈K, 1≤d z) (full : ∀ z∈K, d z≤degIn G K z)
    (rate : ∀ z∈K, den*(L.card*(t+1)^(d z)+((t+1)-L.card)*∑ i∈range r, (d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i))) ≤ cost z*(t+1)^(d z+1)) :
    ∃ Q⊆K, den*Q.card≤ ∑ z∈K,cost z ∧ ∀ z∈K, z∉Q → r≤degIn G Q z := by
  classical
  by_cases nonempty : K.Nonempty
  swap
  · have empty := not_nonempty_iff_eq_empty.mp nonempty
    subst K
    exact ⟨∅,by simp,by simp,by simp⟩
  let A := Fin N → Fin (t+1)
  let F := (univ : Finset A)
  let seed (f : A) := K.filter (fun z => f z∈L)
  let bad (f : A) := K.filter (fun z => f z∉L ∧ degIn G (seed f) z<r)
  let cover (f : A) := seed f ∪ bad f
  have enough (x) (hx : x∈K) : d x+1≤N := by
    have deg : (K.filter (G.Adj x)).card≤K.card := card_le_card (filter_subset ..)
    have cap := card_le_univ K
    rw [Fintype.card_fin] at cap
    have out : x∉K.filter (G.Adj x) := by simp
    have lhs := card_le_card (insert_subset hx (filter_subset (G.Adj x) K))
    rw [card_insert_of_notMem out] at lhs
    have := full x hx
    change d x≤(K.filter (G.Adj x)).card at this
    omega
  have one (z : Fin N) : (F.filter (fun f => f z∈L)).card=L.card*(t+1)^(N-1) := by
    have total := sum_card_fiberwise_eq_card_filter F L (fun f => f z)
    rw [←total]
    calc ∑ i∈L, (F.filter (fun f => f z=i)).card = ∑ _i∈L,(t+1)^(N-1) := by
           apply sum_congr rfl
           intro i _
           have h := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin (t+1))) z (mem_univ i)
           simpa only [Fintype.piFinset_univ,card_univ,Fintype.card_fin] using h
         _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  have few (z : Fin N) (zh : z∈K) : (F.filter (fun f => f z∉L ∧ degIn G (seed f) z<r)).card ≤
      (∑ i∈range r, (d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i)))*((t+1)-L.card)*(t+1)^(N-(d z+1)) := by
    have deg : d z≤(K.filter (G.Adj z)).card := full z zh
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq deg
    have zout : z∉S := fun zs => G.loopless.irrefl _ (mem_filter.mp (sub zs)).2
    have b := rational_bad L (r:=r) S z zout
    rw [card] at b
    apply le_trans _ b.le
    apply card_le_card
    intro f hf
    have lt := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,lt.1,?_⟩
    refine lt_of_le_of_lt (card_le_card ?_) lt.2
    intro x hx
    obtain ⟨sx,col⟩ := mem_filter.mp hx
    obtain ⟨kx,adj⟩ := mem_filter.mp (sub sx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨kx,col⟩,adj⟩
  have localRate (z) (hz : z∈K) :
      den*((F.filter (fun f => f z∈L)).card+(F.filter (fun f => f z∉L ∧ degIn G (seed f) z<r)).card) ≤ cost z*F.card := by
    have sizeable := enough z hz
    have positive := dpos z hz
    have split : (t+1)^(N-1)=(t+1)^(d z)*(t+1)^(N-(d z+1)) := by rw [← pow_add];congr 1;omega
    have fact : (t+1)^N=(t+1)^(d z+1)*(t+1)^(N-(d z+1)) := by rw [←pow_add,Nat.add_sub_of_le sizeable]
    have size : F.card=(t+1)^N := by simp [F,A]
    rw [one,split,size,fact]
    calc _ ≤ den*(L.card*((t+1)^(d z)*(t+1)^(N-(d z+1)))+
        (∑ i∈range r,(d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i)))*((t+1)-L.card)*(t+1)^(N-(d z+1))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (few z hz) _)
        _ = (den*(L.card*(t+1)^(d z)+((t+1)-L.card)*∑ i∈range r,(d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i))))*(t+1)^(N-(d z+1)) := by ring
        _ ≤ (cost z*(t+1)^(d z+1))*(t+1)^(N-(d z+1)) := Nat.mul_le_mul_right _ (rate z hz)
        _ = _ := by ring
  have sumSeed : (∑ f∈F, (seed f).card) = ∑ z∈K, (F.filter (fun f => f z∈L)).card := by
    simp only [seed,card_filter]
    rw [sum_comm]
  have sumBad : (∑ f∈F, (bad f).card) = ∑ z∈K, (F.filter (fun f => f z∉L ∧ degIn G (seed f) z<r)).card := by
    simp only [bad,card_filter]
    rw [sum_comm]
  have total := (sum_le_sum (s:=F) (fun f _ => card_union_le (seed f) (bad f))).trans_eq (sum_add_distrib ..)
  change ∑ f∈F,(cover f).card ≤ _ at total
  rw [sumSeed,sumBad,←Finset.sum_add_distrib] at total
  have scaled := sum_le_sum localRate
  rw [←Finset.mul_sum,←Finset.sum_mul] at scaled
  have bound := (Nat.mul_le_mul_left den total).trans scaled
  obtain ⟨f,_,best⟩ := exists_min_image F (fun f => (cover f).card) univ_nonempty
  have le := sum_le_sum (s:=F) (fun g hg => best g hg)
  simp only [sum_const,nsmul_eq_mul] at le
  have pos : 0<F.card := card_pos.mpr univ_nonempty
  refine ⟨cover f,union_subset (filter_subset ..) (filter_subset ..),?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc den*(cover f).card*F.card = den*(F.card*(cover f).card) := by ring
         _ ≤ den*(∑ f∈F,(cover f).card) := Nat.mul_le_mul_left _ le
         _ ≤ _ := bound
  · intro z hz out
    have good : r ≤ degIn G (seed f) z := by
      by_contra! small
      by_cases seed : f z∈L
      · exact out (mem_union_left _ (mem_filter.mpr ⟨hz,seed⟩))
      · exact out (mem_union_right _ (mem_filter.mpr ⟨hz,seed,small⟩))
    exact good.trans (card_le_card (filter_subset_filter _ (subset_union_left (s₁:=seed f) (s₂:=bad f))))
end Erdos561.FitBdryDegreeBounds
end Mod53
section Mod54
open Finset
namespace Erdos561
open scoped Classical
lemma gap2_sum_step_eq {a1 : ℕ} {x : ℕ → ℕ}
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 a1, (x k - x (k + 1)) = x 1 := by
  induction a1 with
  | zero => simp [hzero]
  | succ m ih =>
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [h1, Finset.sum_insert hnot]
    cases m with
    | zero => simp [hzero]
    | succ m' =>
      have hrec : ∑ k ∈ Finset.Icc 1 (m' + 1), (x k - x (k + 1)) + x (m' + 2) = x 1 := by
        have hstep : ∀ n (f : ℕ → ℕ), (∀ k, 1 ≤ k → k ≤ n → f (k + 1) ≤ f k) →
            ∑ k ∈ Finset.Icc 1 n, (f k - f (k + 1)) + f (n + 1) = f 1 := by
          intro n f hf
          induction n with
          | zero => simp
          | succ n' ihn =>
            have hI : Finset.Icc 1 (n' + 1) = insert (n' + 1) (Finset.Icc 1 n') := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnm : n' + 1 ∉ Finset.Icc 1 n' := by simp
            rw [hI, Finset.sum_insert hnm]
            have hle := hf (n' + 1) (by omega) (le_rfl)
            have hprev := ihn (fun k hk1 hk2 => hf k hk1 (by omega))
            omega
        exact hstep (m' + 1) x (fun k hk1 hk2 => hant k hk1 (by omega))
      have hle := hant (m' + 2) (by omega) le_rfl
      have h0 : x (m' + 2 + 1) = 0 := hzero
      change ∑ k ∈ Finset.Icc 1 (m' + 1), (x k - x (k + 1)) + x (m' + 2) = x 1 at hrec
      change (x (m' + 2) - x (m' + 2 + 1)) + ∑ k ∈ Finset.Icc 1 (m' + 1), (x k - x (k + 1)) = x 1
      omega
lemma gap2_sum_step_tail_eq {a1 u : ℕ} {x : ℕ → ℕ}
    (hu1 : 1 ≤ u) (hua : u ≤ a1)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc u a1, (x k - x (k + 1)) = x u := by
  have hshift : ∑ k ∈ Finset.Icc u a1, (x k - x (k + 1)) =
      ∑ j ∈ Finset.Icc 1 (a1 + 1 - u), (x (j + u - 1) - x (j + u)) := by
    refine Finset.sum_bij (fun k _ => k + 1 - u) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      refine ⟨j + u - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact congrArg₂ (· - ·) (congrArg x (by omega)) (congrArg x (by omega))
  rw [hshift]
  have h := gap2_sum_step_eq (a1 := a1 + 1 - u) (x := fun j => x (j + u - 1))
    (fun k hk1 hk2 => by
      have heq : k + 1 + u - 1 = (k + u - 1) + 1 := by omega
      rw [heq]; exact hant (k + u - 1) (by omega) (by omega))
    (by
      have heq : a1 + 1 - u + 1 + u - 1 = a1 + 1 := by omega
      rw [heq]; exact hzero)
  have h1 : 1 + u - 1 = u := by omega
  rw [h1] at h
  convert h using 2 with j hj
  have hj1 := (Finset.mem_Icc.mp hj).1
  have heq : j + 1 + u - 1 = j + u := by omega
  rw [heq]
lemma gap2_sum_mul_step_eq {a1 : ℕ} {x : ℕ → ℕ}
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 a1, k * (x k - x (k + 1)) = ∑ u ∈ Finset.Icc 1 a1, x u := by
  calc ∑ k ∈ Finset.Icc 1 a1, k * (x k - x (k + 1))
      = ∑ k ∈ Finset.Icc 1 a1, ∑ _u ∈ Finset.Icc 1 k, (x k - x (k + 1)) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    _ = ∑ k ∈ Finset.Icc 1 a1, ∑ u ∈ Finset.Icc 1 a1, if u ≤ k then x k - x (k + 1) else 0 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u; simp only [Finset.mem_Icc, Finset.mem_filter]
          have := (Finset.mem_Icc.mp hk).2; omega
    _ = ∑ u ∈ Finset.Icc 1 a1, ∑ k ∈ Finset.Icc 1 a1, if u ≤ k then x k - x (k + 1) else 0 :=
          Finset.sum_comm
    _ = ∑ u ∈ Finset.Icc 1 a1, ∑ k ∈ Finset.Icc u a1, (x k - x (k + 1)) := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
          have := (Finset.mem_Icc.mp hu).1; omega
    _ = ∑ u ∈ Finset.Icc 1 a1, x u :=
          Finset.sum_congr rfl (fun u hu =>
            gap2_sum_step_tail_eq (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2 hant hzero)
lemma gap2_sum_x_at_u_eq {a1 : ℕ} {x : ℕ → ℕ} (I : Finset ℕ) (u : ℕ → ℕ)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k)
    (hzero0 : x 0 = 0) (hzero_gt : ∀ j, a1 < j → x j = 0) :
    ∑ h ∈ I, x (u h) =
      ∑ k ∈ Finset.Icc 1 a1, (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card * (x k - x (k + 1)) := by
  have hzero : x (a1 + 1) = 0 := hzero_gt (a1 + 1) (by omega)
  calc ∑ h ∈ I, x (u h)
      = ∑ h ∈ I, ∑ k ∈ Finset.Icc 1 a1, if 1 ≤ u h ∧ u h ≤ k then x k - x (k + 1) else 0 := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          by_cases h1 : 1 ≤ u h ∧ u h ≤ a1
          · rw [← Finset.sum_filter]
            have hflt : (Finset.Icc 1 a1).filter (fun k => 1 ≤ u h ∧ u h ≤ k) = Finset.Icc (u h) a1 := by
              ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hflt]
            exact (gap2_sum_step_tail_eq h1.1 h1.2 hant hzero).symm
          · have hx0 : x (u h) = 0 := by
              by_cases hu0 : u h = 0
              · rw [hu0, hzero0]
              · exact hzero_gt (u h) (by omega)
            rw [hx0, eq_comm]
            refine Finset.sum_eq_zero (fun k hk => ?_)
            have hk2 := (Finset.mem_Icc.mp hk).2
            rw [if_neg]; omega
    _ = ∑ k ∈ Finset.Icc 1 a1, ∑ h ∈ I, if 1 ≤ u h ∧ u h ≤ k then x k - x (k + 1) else 0 :=
          Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 a1, (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card * (x k - x (k + 1)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
lemma gap2_sum_P_le_excess_add_S {a1 : ℕ} {x : ℕ → ℕ} (P : ℕ → ℕ)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 a1, P k * (x k - x (k + 1)) ≤
      (∑ k ∈ Finset.Icc 1 a1, (P k - k) * (x k - x (k + 1))) + ∑ u ∈ Finset.Icc 1 a1, x u := by
  rw [← gap2_sum_mul_step_eq hant hzero, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
lemma gap2_sum_excess_add_bad_le {a1 M : ℕ} {x P : ℕ → ℕ}
    (hPle : ∀ k ∈ Finset.Icc 1 a1, P k - k ≤ M)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    (∑ k ∈ Finset.Icc 1 a1, (P k - k) * (x k - x (k + 1))) +
      (∑ k ∈ (Finset.Icc 1 a1).filter (fun k => P k - k < M), (x k - x (k + 1))) ≤ M * x 1 := by
  rw [← gap2_sum_step_eq hant hzero, Finset.mul_sum]
  have hflt : ∑ k ∈ (Finset.Icc 1 a1).filter (fun k => P k - k < M), (x k - x (k + 1)) =
      ∑ k ∈ Finset.Icc 1 a1, if P k - k < M then x k - x (k + 1) else 0 := Finset.sum_filter ..
  rw [hflt, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hle := hPle k hk
  by_cases hlt : P k - k < M
  · rw [if_pos hlt]
    have : (P k - k + 1) * (x k - x (k + 1)) ≤ M * (x k - x (k + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  · rw [if_neg hlt, add_zero]
    exact Nat.mul_le_mul_right _ hle
theorem gap2_prefix_sum_le {D a1 b1 δ : ℕ} (I : Finset ℕ) (hI : I ⊆ Finset.Icc 1 D)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ I, (u h = 0 ∨ a1 < u h) ∨ (v h = 0 ∨ b1 < v h) ∨ h + 1 + δ ≤ u h + v h)
    {k ℓ : ℕ} (hka : k ≤ a1) (hℓb : ℓ ≤ b1) :
    (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card +
      (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card ≤
      I.card + (k + ℓ - 1 - δ) := by
  set A := I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)
  set B := I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)
  have hcard : A.card + B.card = (A ∪ B).card + (A ∩ B).card := (Finset.card_union_add_card_inter A B).symm
  have hunion : (A ∪ B).card ≤ I.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter : A ∩ B ⊆ Finset.Icc 1 (k + ℓ - 1 - δ) := by
    intro h hh
    have hA := (Finset.mem_inter.mp hh).1
    have hB := (Finset.mem_inter.mp hh).2
    have hhI : h ∈ I := (Finset.mem_filter.mp hA).1
    have hu_bd := (Finset.mem_filter.mp hA).2
    have hv_bd := (Finset.mem_filter.mp hB).2
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp (hI hhI)).1
    rcases huv h hhI with hu_out | hv_out | hsum
    · omega
    · omega
    · exact Finset.mem_Icc.mpr ⟨hh1, by omega⟩
  have hcard_inter : (A ∩ B).card ≤ k + ℓ - 1 - δ := by
    calc (A ∩ B).card ≤ (Finset.Icc 1 (k + ℓ - 1 - δ)).card := Finset.card_le_card hinter
      _ = k + ℓ - 1 - δ := by rw [Nat.card_Icc]; omega
  omega
lemma gap2_thm33_of_four_le {D w s t Sa Sb e Ma Mb : ℕ}
    (hD : 4 ≤ D) (hs : s ≤ w) (ht : t ≤ w)
    (hSa : Sa + s ≤ 2 * w + 1) (hSb : Sb + t ≤ 2 * w + 1)
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) (hSb_e : Sb + s + t ≤ 2 * w + 2 + e)
    (hMa : Ma ≤ D - 2) (hMb : Mb ≤ D - 2) (hMsum : Ma + Mb ≤ D - 1) :
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
  have ordered {s t Sa Sb Ma Mb : ℕ} (order : t ≤ s) (hs : s ≤ w)
      (fit : Sa + s ≤ 2 * w + 1) (edge : Sb + s + t ≤ 2 * w + 2 + e)
      (cap : Ma ≤ d + 2) (total : Ma + Mb ≤ d + 3) :
      Ma * s + Mb * t + Sa + Sb ≤ (4 + d) * w + e + 3 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le order
    have left := Nat.mul_le_mul_right x cap
    have both := Nat.mul_le_mul_right t total
    have rest := Nat.mul_le_mul_left d hs
    nlinarith only [left, both, rest, fit, edge]
  rcases le_total t s with h | h
  · exact ordered h hs hSa hSb_e (by omega) (by omega)
  · have := ordered h ht hSb (by omega : Sa + t + s ≤ 2 * w + 2 + e)
      (by omega : Mb ≤ d + 2) (by omega : Mb + Ma ≤ d + 3)
    omega
theorem gap2_thm33_close {D w s t Sa Sb e Ma Mb : ℕ}
    (hD : 5 ≤ D) (hs : s ≤ w) (ht : t ≤ w) :
    (hst : w + 2 ≤ s + t) →
    (hSa : Sa + s ≤ 2 * w + 1) → (hSb : Sb + t ≤ 2 * w + 1) →
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) → (hSb_e : Sb + s + t ≤ 2 * w + 2 + e) →
    (hMa : Ma ≤ D - 2) → (hMb : Mb ≤ D - 2) → (hMsum : Ma + Mb ≤ D - 1) →
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + D := by
  intro _ hSa hSb hSa_e hSb_e hMa hMb hMsum
  have := gap2_thm33_of_four_le (by omega) hs ht hSa hSb hSa_e hSb_e hMa hMb hMsum
  omega
theorem gap2_eb1_close {D w s t Sa Sb e bonus Ma Mb : ℕ}
    (hD : 2 ≤ D) (hs : s ≤ w) (ht : t ≤ w) (hbonus : 1 ≤ bonus)
    (heb1 : Sa + Sb ≤ 2 * w + 1 + e)
    (hcase : Ma + Mb ≤ D - 2 ∨ (Ma + Mb ≤ D - 1 ∧ w ≤ D)) :
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + bonus + D := by
  have hMt : Ma * s + Mb * t ≤ (Ma + Mb) * w := by
    calc Ma * s + Mb * t ≤ Ma * w + Mb * w :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
      _ = (Ma + Mb) * w := (Nat.add_mul _ _ _).symm
  rcases hcase with hle2 | ⟨hle1, hwD⟩
  · have h1 : (Ma + Mb) * w ≤ (D - 2) * w := Nat.mul_le_mul_right w hle2
    have hDw : (D - 2) * w + 2 * w = D * w := by
      calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul _ _ _).symm
        _ = D * w := by rw [Nat.sub_add_cancel hD]
    omega
  · have h1 : (Ma + Mb) * w ≤ (D - 1) * w := Nat.mul_le_mul_right w hle1
    have hDw : (D - 1) * w + w = D * w := by
      calc (D - 1) * w + w = (D - 1 + 1) * w := by rw [Nat.add_mul, one_mul]
        _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
    omega
lemma gap2_tight_b {D w s t Sa Sb e bonus Ma Mb Abad Bbad : ℕ}
    (hD : 2 ≤ D) (hs : s ≤ w) (ht : t ≤ w)
    (hMsum : Ma + Mb = D - 1)
    (heb1 : Sa + Sb ≤ 2 * w + 1 + e)
    (hnot : ¬ (Ma * s + Mb * t + Sa + Sb - (Abad + Bbad) ≤ D * w + e + bonus + D)) :
    Abad + Bbad + Ma * (w - s) + Mb * (w - t) + D + bonus ≤ w + 1 := by
  have h1 : Ma * s + Ma * (w - s) = Ma * w := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hs]
  have h2 : Mb * t + Mb * (w - t) = Mb * w := by
    rw [← Nat.mul_add, Nat.add_sub_of_le ht]
  have h3 : Ma * w + Mb * w = (D - 1) * w := by
    rw [← Nat.add_mul, hMsum]
  have hDw : (D - 1) * w + w = D * w := by
    calc (D - 1) * w + w = (D - 1 + 1) * w := by rw [Nat.add_mul, one_mul]
      _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
  omega
theorem gap2_mega_miracle_close {D w z X2 Sb_r e r Ma1 sumW : ℕ}
    (hr3 : 3 ≤ r) (hrD : r + 1 ≤ D) (hMa : r ≤ Ma1)
    (hmiracle : sumW + Ma1 * z + D ≤ D * w + X2 + Sb_r)
    (hmega : 2 * Sb_r + (r - 1) * X2 ≤ 2 * e + 2 * r * z + 2 * (r - 1) + 3) :
    sumW ≤ D * w + e := by
  have h1 : 2 * X2 ≤ (r - 1) * X2 := Nat.mul_le_mul_right X2 (by omega)
  have h2 : 2 * r * z ≤ 2 * (Ma1 * z) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right z hMa)
  omega
def gap2Q (w bstar u : ℕ) : ℕ := (2 * w + 1 + bstar) / (u + 1)
lemma gap2Q_mul_le (w bstar u : ℕ) : (u + 1) * gap2Q w bstar u ≤ 2 * w + 1 + bstar :=
  Nat.mul_div_le (2 * w + 1 + bstar) (u + 1)
lemma gap2Q_anti (w bstar : ℕ) {u1 u2 : ℕ} (h : u1 ≤ u2) :
    gap2Q w bstar u2 ≤ gap2Q w bstar u1 :=
  Nat.div_le_div_left (by omega) (by omega)
end Erdos561
end Mod54
section Mod55
namespace Erdos561
lemma fitBdry_k0_bothFit_yD_pos_arith {D w b s yD S_lo S_hi B_hi z2 Z_hi : ℕ}
    (hD5 : 5 ≤ D) (_hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hyD1 : 1 ≤ yD) (h6yD : 6 * yD ≤ 2 * w + 1)
    (hdom : 1000000 * s ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hpdom : 360 * s + 360 * yD ≤ 149 * (2 * w + 1) + 48 * b + 360)
    (hpack : (D / 2 + 1) * S_lo + (D / 2 - 1) * (S_hi + yD) ≤
      (D / 2 - 1) * (w + 1 + (w + 1 - s) + b + z2))
    (hmaxcut : S_hi ≤ (D - 1 - D / 2) * (w + 1 - s) + B_hi + Z_hi)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    S_lo + S_hi + yD ≤ (D - 1) * (w + 1 - s) + z2 + Z_hi := by
  set c := w + 1 - s
  set m := D / 2
  have hm2 : 2 ≤ m := by omega
  have hcm1 : 1 ≤ c := by omega
  have hcore : (m + 1) * (S_lo + S_hi + yD) ≤
      (m - 1) * (w + 1 + c + b + z2) + 2 * (S_hi + yD) := by
    have h1 : (m + 1) * (S_lo + S_hi + yD) =
        ((m + 1) * S_lo + (m - 1) * (S_hi + yD)) + 2 * (S_hi + yD) := by
      have hm_eq : m + 1 = (m - 1) + 2 := by omega
      calc (m + 1) * (S_lo + S_hi + yD)
          = (m + 1) * S_lo + ((m - 1) + 2) * (S_hi + yD) := by rw [← hm_eq]; ring
        _ = ((m + 1) * S_lo + (m - 1) * (S_hi + yD)) + 2 * (S_hi + yD) := by ring
    omega
  have hsub : (m + 1) * (S_lo + S_hi + yD) ≤
      (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi + yD) + (m - 1) * z2 + 2 * Z_hi := by
    have h2 : 2 * S_hi ≤ 2 * ((D - 1 - m) * c + B_hi + Z_hi) := Nat.mul_le_mul_left 2 hmaxcut
    have h3 : (m - 1) * (w + 1 + c + b + z2) = (m - 1) * (w + 1 + c + b) + (m - 1) * z2 := by ring
    have h4 : 2 * ((D - 1 - m) * c + B_hi + Z_hi) + 2 * yD =
        2 * ((D - 1 - m) * c + B_hi + yD) + 2 * Z_hi := by ring
    omega
  have hcoeff : (m + 1) * (D - 1) = (m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2) := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D - 1 by omega]; ring
  suffices hmain : (m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD ≤ ((m - 1) * D + 2) * c + m by
    have hz_le : (m - 1) * z2 + 2 * Z_hi ≤ (m + 1) * (z2 + Z_hi) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right z2 (by omega)) (Nat.mul_le_mul_right Z_hi (by omega))
    have hrhs : (m + 1) * ((D - 1) * c + z2 + Z_hi) + m =
        ((m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * D + 2) * c + m) + (m + 1) * (z2 + Z_hi) := by
      calc (m + 1) * ((D - 1) * c + z2 + Z_hi) + m
          = ((m + 1) * (D - 1)) * c + m + (m + 1) * (z2 + Z_hi) := by ring
        _ = ((m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2)) * c + m + (m + 1) * (z2 + Z_hi) := by rw [hcoeff]
        _ = ((m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * D + 2) * c + m) + (m + 1) * (z2 + Z_hi) := by ring
    have hexp : (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi + yD) =
        (m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD) := by ring
    have hfin : (m + 1) * (S_lo + S_hi + yD) ≤ (m + 1) * ((D - 1) * c + z2 + Z_hi) + m := by omega
    have hdiv : S_lo + S_hi + yD ≤ ((m + 1) * ((D - 1) * c + z2 + Z_hi) + m) / (m + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hfin)
    have hdiv_eq : ((m + 1) * ((D - 1) * c + z2 + Z_hi) + m) / (m + 1) = (D - 1) * c + z2 + Z_hi := by
      rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero]
    omega
  clear hpack hmaxcut hcore hsub hcoeff S_lo S_hi z2 Z_hi
  have hc_dom : 164702 * w + 582351 ≤ 1000000 * c + 50421 * b := by omega
  have hc_pdom : 62 * w + 360 * yD ≤ 360 * c + 149 + 48 * b := by omega
  by_cases hD5eq : D = 5
  · subst hD5eq
    have hb1 : b = 1 := by omega
    subst hb1
    have hm_eq : m = 2 := by omega
    rw [hm_eq]
    have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
    by_cases hw13 : w ≤ 13 <;> omega
  · by_cases hD6eq : D = 6
    · subst hD6eq
      have hb0 : b = 0 := by omega
      subst hb0
      have hm_eq : m = 3 := by omega
      rw [hm_eq]
      have hBhi0 : B_hi = 0 := by simpa using hBhi
      by_cases hw10 : w ≤ 10 <;> omega
    · by_cases hD7eq : D = 7
      · subst hD7eq
        have hb1 : b = 1 := by omega
        subst hb1
        have hm_eq : m = 3 := by omega
        rw [hm_eq]
        have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
        by_cases hw10 : w ≤ 10 <;> omega
      · have hD8 : 8 ≤ D := by omega
        have hm4 : 4 ≤ m := by omega
        have h2yD_le : 3 * (2 * yD) ≤ 2 * w + 1 := by omega
        have h1 : 164702 * ((m - 1) * D + 2) * w + 582351 * ((m - 1) * D + 2) ≤
            1000000 * (((m - 1) * D + 2) * c) + 50421 * ((m - 1) * D + 2) * b := by
          have := Nat.mul_le_mul_left ((m - 1) * D + 2) hc_dom
          nlinarith
        by_cases hD18 : D ≤ 18
        · have hBhi_D : 2 * B_hi ≤ ((D - 1) / 3 + 1) * ((D - 1) / 3) :=
            le_trans hBhi (Nat.mul_le_mul (by omega) (by omega))
          have hm_def : m = D / 2 := rfl
          rw [hm_def] at *
          clear hm_def m hdom hpdom hc_pdom _hs1 hs_le hyD1 h6yD hDb_par hcm1 hBhi h1 hm2 hm4
          interval_cases D <;> omega
        · have hD19 : 19 ≤ D := by omega
          have hm9 : 9 ≤ m := by omega
          have hBb_mw : 9 * (2 * B_hi) ≤ 6 * (m - 1) * w := by
            have h1' : 3 * (2 * B_hi) ≤ 3 * (m - 1) * b :=
              calc 3 * (2 * B_hi) ≤ 3 * ((b + 1) * b) := Nat.mul_le_mul_left 3 hBhi
                _ = (3 * b + 3) * b := by ring
                _ ≤ 3 * (m - 1) * b := Nat.mul_le_mul_right b (by omega)
            have h2' : 3 * b ≤ 2 * w := by omega
            calc 9 * (2 * B_hi) = 3 * (3 * (2 * B_hi)) := by ring
              _ ≤ 3 * (3 * (m - 1) * b) := Nat.mul_le_mul_left 3 h1'
              _ = 3 * (m - 1) * (3 * b) := by ring
              _ ≤ 3 * (m - 1) * (2 * w) := Nat.mul_le_mul_left _ h2'
              _ = 6 * (m - 1) * w := by ring
          have hmb_mw : 3 * ((m - 1) * b) ≤ 2 * (m - 1) * w :=
            calc 3 * ((m - 1) * b) = (m - 1) * (3 * b) := by ring
              _ ≤ (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * (m - 1) * w := by ring
          have hDb_mw : 3 * (((m - 1) * D + 2) * b) ≤ 2 * (((m - 1) * D + 2) * w) :=
            calc 3 * (((m - 1) * D + 2) * b) = ((m - 1) * D + 2) * (3 * b) := by ring
              _ ≤ ((m - 1) * D + 2) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * (((m - 1) * D + 2) * w) := by ring
          have h19m_base : 19 * (m - 1) ≤ (m - 1) * D := by
            rw [mul_comm 19]; exact Nat.mul_le_mul_left (m - 1) hD19
          have h19m : 19 * (m - 1) * w ≤ (m - 1) * D * w :=
            Nat.mul_le_mul_right w h19m_base
          have h1' : 3 * (164702 * ((m - 1) * D + 2) * w + 582351 * ((m - 1) * D + 2)) ≤
              3 * (1000000 * (((m - 1) * D + 2) * c)) + 50421 * (3 * (((m - 1) * D + 2) * b)) := by
            have := Nat.mul_le_mul_left 3 h1
            linarith
          have h1'' : 393264 * (((m - 1) * D + 2) * w) + 1747053 * ((m - 1) * D + 2) ≤
              3000000 * (((m - 1) * D + 2) * c) := by
            have hA : 3 * (164702 * ((m - 1) * D + 2) * w) = 494106 * (((m - 1) * D + 2) * w) := by ring
            have hB : 50421 * (2 * (((m - 1) * D + 2) * w)) = 100842 * (((m - 1) * D + 2) * w) := by ring
            have hC : 50421 * (3 * (((m - 1) * D + 2) * b)) ≤ 100842 * (((m - 1) * D + 2) * w) := by
              rw [← hB]; exact Nat.mul_le_mul_left 50421 hDb_mw
            linarith
          have hLHS_bound : 9 * ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD) ≤
              21 * ((m - 1) * w) + 9 * (m - 1) + 6 * w + 3 := by
            have hA : 9 * ((m - 1) * (w + 1 + b)) = 9 * ((m - 1) * w) + 9 * (m - 1) + 3 * (3 * ((m - 1) * b)) := by ring
            have hB : 9 * (2 * yD) = 3 * (3 * (2 * yD)) := by ring
            linarith
          have hD_exp : ((m - 1) * D + 2) * w = (m - 1) * D * w + 2 * w := by ring
          have h19mw : 19 * ((m - 1) * w) ≤ (m - 1) * D * w := by
            simpa [Nat.mul_assoc] using h19m
          have hfinal : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD)) ≤
              3000000 * (9 * (((m - 1) * D + 2) * c + m)) := by
            have hstep1 : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD)) ≤
                63000000 * ((m - 1) * w) + 27000000 * (m - 1) + 18000000 * w + 9000000 := by linarith
            have hstep2 : 9 * (393264 * (((m - 1) * D + 2) * w) + 1747053 * ((m - 1) * D + 2)) ≤
                3000000 * (9 * (((m - 1) * D + 2) * c)) := by linarith
            have hstep3 : 19 * (m - 1) ≤ (m - 1) * D := h19m_base
            have h8w : 8 * w ≤ (m - 1) * w := Nat.mul_le_mul_right w (by omega)
            linarith
          exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hfinal (by omega)) (by omega)
lemma fitBdry_K2_per_comp_D5 {wK bK UK : ℕ} (hw3 : 3 ≤ wK) (hb1 : bK ≤ 1)
    (hUK : 1000000 * UK ≤ 417649 * (2 * wK + 1) + 50421 * bK) :
    61 * UK ≤ 10 * (4 * wK + 1 + 2 * (wK - (2 * wK + 1 + bK) / 6)) := by
  by_cases hw20 : wK ≤ 20
  · interval_cases wK <;> omega
  · omega
private lemma fitBdry_yD_zero_D9_core {D w b Ustar Bonus B_hi : ℕ}
    (hD9 : 9 ≤ D) (h3b : 3 * b < D) (hD2w : D ≤ 2 * w) (hBonus1 : 1 ≤ Bonus)
    (hBhi : 2 * B_hi ≤ (b + 1) * b)
    (hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b) :
    (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤
      (D / 2 - 1) * (D - 2) * (w + 1 - Ustar) + (D / 2 + 1) * Bonus + D / 2 := by
  by_cases hD20 : D ≤ 20
  · have hb_le : b ≤ (D - 1) / 3 := by omega
    have hBhi_D : 2 * B_hi ≤ ((D - 1) / 3 + 1) * ((D - 1) / 3) :=
      le_trans hBhi (Nat.mul_le_mul (by omega) (by omega))
    clear hBhi
    interval_cases D <;> linarith
  · set m := D / 2
    have hD21 : 21 ≤ D := by omega
    have hm10 : 10 ≤ m := by omega
    have hBb_mw : 9 * (2 * B_hi) ≤ 6 * (m - 1) * w := by
      have h1' : 3 * (2 * B_hi) ≤ 3 * (m - 1) * b :=
        calc 3 * (2 * B_hi) ≤ 3 * ((b + 1) * b) := Nat.mul_le_mul_left 3 hBhi
          _ = (3 * b + 3) * b := by ring
          _ ≤ 3 * (m - 1) * b := Nat.mul_le_mul_right b (by omega)
      calc 9 * (2 * B_hi) = 3 * (3 * (2 * B_hi)) := by ring
        _ ≤ 3 * (3 * (m - 1) * b) := Nat.mul_le_mul_left 3 h1'
        _ = 3 * (m - 1) * (3 * b) := by ring
        _ ≤ 3 * (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (m - 1) * w := by ring
    have hmb_mw : 3 * ((m - 1) * b) ≤ 2 * (m - 1) * w :=
      calc 3 * ((m - 1) * b) = (m - 1) * (3 * b) := by ring
        _ ≤ (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (m - 1) * w := by ring
    have hDb_mw : 3 * ((m - 1) * (D - 2) * b) ≤ 2 * ((m - 1) * (D - 2) * w) :=
      calc 3 * ((m - 1) * (D - 2) * b) = (m - 1) * (D - 2) * (3 * b) := by ring
        _ ≤ (m - 1) * (D - 2) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((m - 1) * (D - 2) * w) := by ring
    have h19m : 19 * (m - 1) ≤ (m - 1) * (D - 2) := by
      rw [mul_comm 19]; exact Nat.mul_le_mul_left (m - 1) (by omega)
    have h19mw : 19 * ((m - 1) * w) ≤ (m - 1) * (D - 2) * w := by
      have := Nat.mul_le_mul_right w h19m; linarith
    have h1 := Nat.mul_le_mul_left ((m - 1) * (D - 2)) hcU
    have h1'' : 393264 * ((m - 1) * (D - 2) * w) + 1747053 * ((m - 1) * (D - 2)) ≤
        3000000 * ((m - 1) * (D - 2) * (w + 1 - Ustar)) := by
      have h3 := Nat.mul_le_mul_left 3 h1
      have hA : 3 * ((m - 1) * (D - 2) * (164702 * w + 582351)) =
          494106 * ((m - 1) * (D - 2) * w) + 1747053 * ((m - 1) * (D - 2)) := by ring
      have hB : 3 * ((m - 1) * (D - 2) * (1000000 * (w + 1 - Ustar) + 50421 * b)) =
          3000000 * ((m - 1) * (D - 2) * (w + 1 - Ustar)) + 50421 * (3 * ((m - 1) * (D - 2) * b)) := by ring
      have hC : 50421 * (3 * ((m - 1) * (D - 2) * b)) ≤ 100842 * ((m - 1) * (D - 2) * w) := by
        have := Nat.mul_le_mul_left 50421 hDb_mw; linarith
      linarith
    have hLHS_bound : 9 * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
        21 * ((m - 1) * w) + 9 * (m - 1) := by
      have hA : 9 * ((m - 1) * (w + 1 + b)) = 9 * ((m - 1) * w) + 9 * (m - 1) + 3 * (3 * ((m - 1) * b)) := by ring
      linarith
    have hfinal : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
        3000000 * (9 * ((m - 1) * (D - 2) * (w + 1 - Ustar))) := by
      have hstep1 : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
          63000000 * ((m - 1) * w) + 27000000 * (m - 1) := by linarith
      have hstep2 : 9 * (393264 * ((m - 1) * (D - 2) * w) + 1747053 * ((m - 1) * (D - 2))) ≤
          3000000 * (9 * ((m - 1) * (D - 2) * (w + 1 - Ustar))) := by linarith
      linarith
    have hfin' := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hfinal (by omega)) (by omega)
    omega
lemma fitBdry_k0_bothFit_yD_zero_arith
    {D w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus SumY B_hi Z_lo Z_hi : ℕ}
    (hD5 : 5 ≤ D) (hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (hB2_6 : D = 6 → B2 = 0) (hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2_5 : D = 5 → 61 * UK2 ≤ 10 * (4 * W2 + nK2 + 2 * (W2 - capK2)))
    (hUK2_6 : 6 ≤ D → 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hSumY : (D / 2 + 1) * SumY ≤
      (D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
      2 * (D - D / 2) * (W2 + X) +
      2 * ((D - 1 - D / 2) * (w + 1 - s) + B_hi) - 2 * dD +
      (D / 2 + 1) * (Z_lo + Z_hi))
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    SumY ≤ (D - 1) * (W2 + X + (w + 1 - s)) + Bonus + Z_lo + Z_hi := by
  set c := w + 1 - s
  set m := D / 2
  have hm2 : 2 ≤ m := by omega
  have hcm1 : 1 ≤ c := by omega
  have hcoeff_W2 : (m + 1) * (D - 1) = (m - 1) * 2 + 2 * (D - m) + (m - 1) * (D - 1) := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D by omega]; ring
  have hcoeff_X : (m + 1) * (D - 1) = (m - 1) + 2 * (D - m) + (m - 1) * D := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D by omega]; ring
  have hcoeff_c : (m + 1) * (D - 1) = (m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2) := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D - 1 by omega]; ring
  suffices hmain : (m - 1) * (w + 1 + b + nK2 + B2) + 2 * B_hi ≤
      ((m - 1) * D + 2) * c + (m - 1) * (D - 1) * W2 + (m - 1) * D * X + 2 * dD + (m + 1) * Bonus + m by
    have h1 : (m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m =
        ((m - 1) * (2 * W2 + c + X) + 2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c) +
         ((m - 1) * D + 2) * c + (m - 1) * (D - 1) * W2 + (m - 1) * D * X + (m + 1) * Bonus + m) +
        (m + 1) * (Z_lo + Z_hi) := by
      have hw2' : (m + 1) * (D - 1) * W2 = ((m - 1) * 2 + 2 * (D - m) + (m - 1) * (D - 1)) * W2 :=
        congrArg (· * W2) hcoeff_W2
      have hx' : (m + 1) * (D - 1) * X = ((m - 1) + 2 * (D - m) + (m - 1) * D) * X :=
        congrArg (· * X) hcoeff_X
      have hc' : (m + 1) * (D - 1) * c = ((m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2)) * c :=
        congrArg (· * c) hcoeff_c
      calc (m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m
          = (m + 1) * (D - 1) * W2 + (m + 1) * (D - 1) * X + (m + 1) * (D - 1) * c +
            (m + 1) * Bonus + m + (m + 1) * (Z_lo + Z_hi) := by ring
        _ = ((m - 1) * 2 + 2 * (D - m) + (m - 1) * (D - 1)) * W2 +
            ((m - 1) + 2 * (D - m) + (m - 1) * D) * X +
            ((m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2)) * c +
            (m + 1) * Bonus + m + (m + 1) * (Z_lo + Z_hi) := by rw [hw2', hx', hc']
        _ = ((m - 1) * (2 * W2 + c + X) + 2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c) +
             ((m - 1) * D + 2) * c + (m - 1) * (D - 1) * W2 + (m - 1) * D * X + (m + 1) * Bonus + m) +
            (m + 1) * (Z_lo + Z_hi) := by ring
    have hexp : (m - 1) * (2 * W2 + nK2 + B2 + w + 1 + c + X + b) +
        2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c + B_hi) =
        ((m - 1) * (2 * W2 + c + X) + 2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c)) +
        ((m - 1) * (w + 1 + b + nK2 + B2) + 2 * B_hi) := by ring
    have hfin : (m + 1) * SumY ≤ (m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m := by omega
    have hdiv : SumY ≤ ((m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m) / (m + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hfin)
    have hdiv_eq : ((m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m) / (m + 1) =
        (D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi := by
      rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero]
    omega
  clear hSumY hcoeff_W2 hcoeff_X hcoeff_c SumY Z_lo Z_hi
  have hc_def : c + s = w + 1 := by omega
  by_cases hD5eq : D = 5
  · subst hD5eq
    have hb1 : b = 1 := by omega
    subst hb1
    have hm_eq : m = 2 := by omega
    rw [hm_eq]
    have hUK2 := hUK2_5 rfl
    have hB2_le : B2 ≤ nK2 := by simpa using hB2
    have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
    rcases hdD_cap with hs_le_U | hcap
    · linarith
    · by_cases hX_ge : s - 1 - Ustar ≤ X
      · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
        rw [hmin] at hcap
        have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
        have hW2c : (W2 - capK2) + capK2 = W2 := Nat.sub_add_cancel hcapK2_le
        linarith
      · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
        rw [hmin] at hcap
        have hcap' : W2 + X ≤ dD + capK2 := by omega
        have hW2c : (W2 - capK2) + capK2 = W2 := Nat.sub_add_cancel hcapK2_le
        linarith
  · have hD6 : 6 ≤ D := by omega
    have hUK2 := hUK2_6 hD6
    have hm3 : 3 ≤ m := by omega
    by_cases hD6eq : D = 6
    · subst hD6eq
      have hb0 : b = 0 := by omega
      subst hb0
      have hm_eq : m = 3 := by omega
      rw [hm_eq]
      have hB2_0 : B2 = 0 := hB2_6 rfl
      subst hB2_0
      have hBhi0 : B_hi = 0 := by simpa using hBhi
      rcases hdD_cap with hs_le_U | hcap
      · linarith
      · by_cases hX_ge : s - 1 - Ustar ≤ X
        · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
          rw [hmin] at hcap
          have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
          linarith
        · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
          rw [hmin] at hcap
          have hcap' : W2 + X ≤ dD + capK2 := by omega
          linarith
    · by_cases hD7eq : D = 7
      · subst hD7eq
        have hb1 : b = 1 := by omega
        subst hb1
        have hm_eq : m = 3 := by omega
        rw [hm_eq]
        have hB2_le : B2 ≤ 2 * nK2 := by simpa using hB2
        have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
        rcases hdD_cap with hs_le_U | hcap
        · linarith
        · by_cases hX_ge : s - 1 - Ustar ≤ X
          · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
            rw [hmin] at hcap
            have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
            linarith
          · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
            rw [hmin] at hcap
            have hcap' : W2 + X ≤ dD + capK2 := by omega
            linarith
      · by_cases hD8eq : D = 8
        · subst hD8eq
          have hb2 : b ≤ 2 := by omega
          have hm_eq : m = 4 := by omega
          rw [hm_eq]
          have hB2_le : B2 ≤ 2 * nK2 := by simpa using hB2
          have hBhi_le : 2 * B_hi ≤ 6 := le_trans hBhi (Nat.mul_le_mul (show b + 1 ≤ 3 by omega) (show b ≤ 2 by omega))
          rcases hdD_cap with hs_le_U | hcap
          · linarith
          · by_cases hX_ge : s - 1 - Ustar ≤ X
            · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
              rw [hmin] at hcap
              have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
              linarith
            · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
              rw [hmin] at hcap
              have hcap' : W2 + X ≤ dD + capK2 := by omega
              linarith
        · have hD9 : 9 ≤ D := by omega
          have hm4 : 4 ≤ m := by omega
          have hW2_cancel : (m - 1) * (nK2 + B2) + (m - 1) * (D - 2) * UK2 ≤ (m - 1) * (D - 1) * W2 := by
            have h1 : 1000000 * ((D - 2) * UK2) ≤ 835298 * ((D - 2) * W2) + 417649 * ((D - 2) * nK2) + 50421 * ((D - 2) * B2) := by
              have hmul := Nat.mul_le_mul_left (D - 2) hUK2
              have hA : (D - 2) * (1000000 * UK2) = 1000000 * ((D - 2) * UK2) := by ring
              have hB : (D - 2) * (417649 * (2 * W2 + nK2) + 50421 * B2) =
                  835298 * ((D - 2) * W2) + 417649 * ((D - 2) * nK2) + 50421 * ((D - 2) * B2) := by ring
              linarith
            have h2 : (D - 2) * nK2 ≤ 2 * W2 :=
              le_trans (Nat.mul_le_mul_right nK2 (by omega : D - 2 ≤ D)) hDnK2
            have h3 : 3 * B2 ≤ D * nK2 :=
              calc 3 * B2 ≤ 3 * ((D - 1) / 3 * nK2) := Nat.mul_le_mul_left 3 hB2
                _ = 3 * ((D - 1) / 3) * nK2 := by ring
                _ ≤ D * nK2 := Nat.mul_le_mul_right nK2 (by omega)
            have h4 : 3 * B2 ≤ 2 * W2 := by omega
            have h4' : 3 * ((D - 2) * B2) ≤ 2 * ((D - 2) * W2) :=
              calc 3 * ((D - 2) * B2) = (D - 2) * (3 * B2) := by ring
                _ ≤ (D - 2) * (2 * W2) := Nat.mul_le_mul_left (D - 2) h4
                _ = 2 * ((D - 2) * W2) := by ring
            have h7W : 7 * W2 ≤ (D - 2) * W2 := Nat.mul_le_mul_right W2 (by omega)
            have hDw : (D - 1) * W2 = (D - 2) * W2 + W2 := by
              conv_lhs => rw [show D - 1 = (D - 2) + 1 by omega, Nat.add_mul, one_mul]
            have h5 : (D - 2) * UK2 + nK2 + B2 ≤ (D - 1) * W2 := by linarith
            have h6 := Nat.mul_le_mul_left (m - 1) h5
            have hA : (m - 1) * ((D - 2) * UK2 + nK2 + B2) = (m - 1) * (nK2 + B2) + (m - 1) * (D - 2) * UK2 := by ring
            have hB : (m - 1) * ((D - 1) * W2) = (m - 1) * (D - 1) * W2 := by ring
            linarith
          have hdom_mul : (m - 1) * (D - 2) * s ≤
              (m - 1) * (D - 2) * Ustar + (m - 1) * (D - 2) * UK2 + (m - 1) * (D - 2) * X := by
            have := Nat.mul_le_mul_left ((m - 1) * (D - 2)) hdom_fail
            linarith
          have hc_ge : (m - 1) * (D - 2) * (w + 1 - Ustar) ≤
              ((m - 1) * D + 2) * c + (m - 1) * (D - 2) * UK2 + (m - 1) * (D - 2) * X := by
            have h1 : (m - 1) * (D - 2) ≤ (m - 1) * D + 2 :=
              le_trans (Nat.mul_le_mul_left (m - 1) (by omega : D - 2 ≤ D)) (Nat.le_add_right _ 2)
            have h2 : (m - 1) * (D - 2) * c ≤ ((m - 1) * D + 2) * c := Nat.mul_le_mul_right c h1
            have h3 : (m - 1) * (D - 2) * (w + 1) = (m - 1) * (D - 2) * c + (m - 1) * (D - 2) * s := by
              rw [← Nat.mul_add]; congr 1; omega
            by_cases hUw : Ustar ≤ w + 1
            · have : (m - 1) * (D - 2) * (w + 1 - Ustar) + (m - 1) * (D - 2) * Ustar =
                  (m - 1) * (D - 2) * (w + 1) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hUw]
              omega
            · have : w + 1 - Ustar = 0 := by omega
              rw [this, mul_zero]; exact Nat.zero_le _
          have hX_ge : (m - 1) * (D - 2) * X ≤ (m - 1) * D * X :=
            Nat.mul_le_mul_right X (Nat.mul_le_mul_left (m - 1) (by omega))
          suffices hcore : (m - 1) * (w + 1 + b) + 2 * B_hi ≤
              (m - 1) * (D - 2) * (w + 1 - Ustar) + (m + 1) * Bonus + m by
            have hdist : (m - 1) * (w + 1 + b + nK2 + B2) = (m - 1) * (w + 1 + b) + (m - 1) * (nK2 + B2) := by ring
            omega
          have hBonus1 : 1 ≤ Bonus := by omega
          clear hW2_cancel hdom_mul hc_ge hX_ge hUK2 hUK2_5 hUK2_6 hDnK2 hB2 hB2_6 hnB hBonus hcapK2_le hcapK2_D hdom_fail hdD_le hdD_cap W2 nK2 B2 dD UK2 capK2 X
          have hUw_le : Ustar ≤ w := by omega
          have hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b := by omega
          exact fitBdry_yD_zero_D9_core hD9 h3b hD2w hBonus1 hBhi hcU
end Erdos561
end Mod55
