import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Erdos.P561.M04
import Conjectures.Erdos.P561.M07
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M10
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod59
open Finset
namespace Erdos561
private lemma a2iii_q2_add_q10_le_w {D w bstar : ℕ} (hD : 11 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) : gap2Q w bstar 2 + gap2Q w bstar 10 ≤ w := by
  have h2 := gap2Q_mul_le w bstar 2
  have h10 := gap2Q_mul_le w bstar 10
  omega
private lemma a2iii_q2_add_q5_le_w_of_bstar1 {w bstar : ℕ} (hb : bstar ≤ 1) :
    gap2Q w bstar 2 + gap2Q w bstar 5 ≤ w + 1 := by
  have h2 := gap2Q_mul_le w bstar 2
  have h5 := gap2Q_mul_le w bstar 5
  omega
private lemma a2iii_q3_add_q3_le_w_of_bstar1 {w bstar : ℕ} (hb : bstar ≤ 1) :
    gap2Q w bstar 3 + gap2Q w bstar 3 ≤ w + 1 := by
  have h3 := gap2Q_mul_le w bstar 3
  omega
private lemma a2iii_q2_lower (w bstar : ℕ) : 2 * w + 1 + bstar ≤ 3 * gap2Q w bstar 2 + 2 := by
  unfold gap2Q; omega
private lemma a2iii_x2_le_q2 {w bstar s x2 : ℕ} (hs : x2 ≤ s) (hfit : 2 * s + x2 ≤ 2 * w + 1) :
    x2 ≤ gap2Q w bstar 2 := by
  have := a2iii_q2_lower w bstar; omega
private lemma a2iii_q3_add_q4_le {w bstar : ℕ} (hw : 6 ≤ w) :
    gap2Q w bstar 3 + gap2Q w bstar 4 ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by
  unfold gap2Q; omega
private lemma a2iii_sum_Icc_le_neg_card {a b : ℕ} {f : ℕ → ℤ}
    (hf : ∀ h ∈ Finset.Icc a b, f h ≤ -1) :
    ∑ h ∈ Finset.Icc a b, f h ≤ -((Finset.Icc a b).card : ℤ) := by
  calc ∑ h ∈ Finset.Icc a b, f h ≤ ∑ _h ∈ Finset.Icc a b, (-1 : ℤ) := Finset.sum_le_sum hf
    _ = -((Finset.Icc a b).card : ℤ) := by simp
private lemma a2iii_Icc_4_split {D : ℕ} (hD6 : 6 ≤ D) :
    Finset.Icc 4 (D - 1) = insert 4 (insert 5 (Finset.Icc 6 (D - 1))) := by
  ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma a2iii_Icc_1_D_split {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      f 1 + f 2 + f 3 + (∑ h ∈ Finset.Icc 4 (D - 1), f h) + f D := by
  have h1 : Finset.Icc 1 D = insert 1 (insert 2 (insert 3 (insert D (Finset.Icc 4 (D - 1))))) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  ring
private lemma a2iii_sum_Icc_4_split {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ)
    (h11 : ∀ h ∈ Finset.Icc 11 (D - 1), f h ≤ -1) :
    ∑ h ∈ Finset.Icc 4 (D - 1), f h ≤
      (∑ h ∈ Finset.Icc 4 (min (D - 1) 10), f h) - ((D - 11 : ℕ) : ℤ) := by
  by_cases hD11 : D ≤ 11
  · have hmin : min (D - 1) 10 = D - 1 := Nat.min_eq_left (by omega)
    rw [hmin, show D - 11 = 0 by omega]; simp
  · have hU : Finset.Icc 4 (D - 1) = Finset.Icc 4 10 ∪ Finset.Icc 11 (D - 1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 4 10) (Finset.Icc 11 (D - 1)) := by
      rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hmin : min (D - 1) 10 = 10 := Nat.min_eq_right (by omega)
    rw [hmin, hU, Finset.sum_union hdj]
    have ht := a2iii_sum_Icc_le_neg_card h11
    have hcard : (Finset.Icc 11 (D - 1)).card = D - 11 := by rw [Nat.card_Icc]; omega
    rw [hcard] at ht; linarith
private lemma a2iii_sum_Icc_4_10_bound {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ)
    (e4 e5 e6 e7 e8 e9 e10 : ℤ)
    (h4 : 4 ≤ D - 1 → f 4 ≤ e4) (h5 : 5 ≤ D - 1 → f 5 ≤ e5)
    (h6 : 6 ≤ D - 1 → f 6 ≤ e6) (h7 : 7 ≤ D - 1 → f 7 ≤ e7)
    (h8 : 8 ≤ D - 1 → f 8 ≤ e8) (h9 : 9 ≤ D - 1 → f 9 ≤ e9)
    (h10 : 10 ≤ D - 1 → f 10 ≤ e10) :
    ∑ h ∈ Finset.Icc 4 (min (D - 1) 10), f h ≤
      e4 + (if 6 ≤ D then e5 else 0) + (if 7 ≤ D then e6 else 0) +
      (if 8 ≤ D then e7 else 0) + (if 9 ≤ D then e8 else 0) +
      (if 10 ≤ D then e9 else 0) + (if 11 ≤ D then e10 else 0) := by
  have hle : min (D - 1) 10 = 4 ∨ min (D - 1) 10 = 5 ∨ min (D - 1) 10 = 6 ∨
      min (D - 1) 10 = 7 ∨ min (D - 1) 10 = 8 ∨ min (D - 1) 10 = 9 ∨ min (D - 1) 10 = 10 := by omega
  rcases hle with hm | hm | hm | hm | hm | hm | hm <;> rw [hm]
  · have hD5 : D = 5 := by omega
    subst hD5; simp only [Finset.Icc_self, Finset.sum_singleton]
    have := h4 (by omega); simp; linarith
  · have hD6 : D = 6 := by omega
    subst hD6; rw [show Finset.Icc 4 5 = {4, 5} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); simp; linarith
  · have hD7 : D = 7 := by omega
    subst hD7; rw [show Finset.Icc 4 6 = {4, 5, 6} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); simp; linarith
  · have hD8 : D = 8 := by omega
    subst hD8; rw [show Finset.Icc 4 7 = {4, 5, 6, 7} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega); simp; linarith
  · have hD9 : D = 9 := by omega
    subst hD9; rw [show Finset.Icc 4 8 = {4, 5, 6, 7, 8} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega); have := h8 (by omega)
    simp; linarith
  · have hD10 : D = 10 := by omega
    subst hD10; rw [show Finset.Icc 4 9 = {4, 5, 6, 7, 8, 9} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega)
    have := h8 (by omega); have := h9 (by omega); simp; linarith
  · have hD11 : 11 ≤ D := by omega
    rw [show Finset.Icc 4 10 = {4, 5, 6, 7, 8, 9, 10} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (9 : ℕ) ∉ ({10} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega)
    have := h8 (by omega); have := h9 (by omega); have := h10 (by omega)
    simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
      show 9 ≤ D by omega, show 10 ≤ D by omega, hD11, ↓reduceIte]
    linarith
private lemma a2iii_tail_6_10_le_one {D w bstar : ℕ} (hD : 11 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) :
    let e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
    let e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
    let e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
    let e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
    let e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
    e6 + e7 + e8 + e9 + e10 - ((D - 11 : ℕ) : ℤ) ≤ 1 ∧
      5 * (e6 + e7 + e8 + e9 + e10 - ((D - 11 : ℕ) : ℤ)) ≤ -9 * (bstar : ℤ) + 55 := by
  intro e6 e7 e8 e9 e10
  have h2 := gap2Q_mul_le w bstar 2
  have h5 := gap2Q_mul_le w bstar 5
  have h6 := gap2Q_mul_le w bstar 6
  have h7 := gap2Q_mul_le w bstar 7
  have h8 := gap2Q_mul_le w bstar 8
  have h9 := gap2Q_mul_le w bstar 9
  have he6 : 2 * e6 ≤ (bstar : ℤ) + 1 := by dsimp only [e6]; omega
  have he7 : 21 * e7 ≤ 7 * (bstar : ℤ) := by dsimp only [e7]; omega
  have he8 : 24 * e8 ≤ 5 * (bstar : ℤ) := by dsimp only [e8]; omega
  have he9 : 9 * e9 ≤ (bstar : ℤ) := by dsimp only [e9]; omega
  have he10 : 30 * e10 ≤ (bstar : ℤ) := by dsimp only [e10]; omega
  have hD_b : (3 : ℤ) * bstar - 10 ≤ ((D - 11 : ℕ) : ℤ) := by omega
  refine ⟨?_, by omega⟩
  by_cases hb4 : bstar ≤ 4
  · have hz : e7 = 0 ∧ e8 = 0 ∧ e9 = 0 ∧ e10 = 0 := by dsimp only [e7, e8, e9, e10]; omega
    omega
  · by_cases hb7 : bstar ≤ 7
    · have hz : e8 = 0 ∧ e9 = 0 ∧ e10 = 0 := by dsimp only [e8, e9, e10]; omega
      omega
    · omega
theorem gap2_a2iii_sub1_Ma_le_two {D w s x2 Ma : ℕ}
    (hD : 5 ≤ D) (hMa1 : 1 ≤ Ma) (hs : x2 ≤ s) (hsw : s ≤ w)
    (hfit : 2 * s + x2 ≤ 2 * w + 1)
    (htight : (s - x2) + Ma * (w - s) + D ≤ w + 1) :
    Ma ≤ 2 ∧ D - 1 ≤ x2 ∧ 3 * x2 ≤ 2 * w + 1 ∧ (Ma = 2 → w - s + D ≤ x2 + 1) := by
  have h3x : 3 * x2 ≤ 2 * w + 1 := by omega
  have hMa2 : Ma ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ Ma := by omega
    have hmul : 3 * (w - s) ≤ Ma * (w - s) := Nat.mul_le_mul_right (w - s) h3
    omega
  have hx2D : D - 1 ≤ x2 := by
    have h1 : 1 * (w - s) ≤ Ma * (w - s) := Nat.mul_le_mul_right (w - s) hMa1
    omega
  refine ⟨hMa2, hx2D, h3x, fun h2 => ?_⟩
  subst h2; omega
set_option maxHeartbeats 400000 in
private lemma gap2_a2iii_sub1_ygt_core {D w bstar x2 s mb q2 q3 q4 q6 : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq2_lo : 2 * w + 1 + bstar ≤ 3 * q2 + 2)
    (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar) (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 ≤ 2 * w + 1)
    (hmb : 3 * mb ≤ 3 * w - q2)
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : d1 ≤ -1)
    (hd2 : d2 ≤ (mb : ℤ) - w ∨ d2 ≤ (q2 : ℤ) - w)
    (hd3 : d3 ≤ (mb : ℤ) - w ∨ d3 ≤ (q2 : ℤ) - w ∨ (x2 + q2 + 1 ≤ w ∧ d3 ≤ -1) ∨
      (w - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + q3 - 1 - w)
    (hb5 : b5 ≤ -1 ∨ b5 ≤ (x2 : ℤ) + q4 - 1 - w ∨ b5 ≤ (q3 : ℤ) + q3 - 1 - w)
    (hbD : (bstar ≤ 1 ∧ (bD ≤ -1 ∨ bD ≤ (x2 : ℤ) + q4 - 1 - w ∨ bD ≤ (q3 : ℤ) + q3 - 1 - w)) ∨
      (8 ≤ D ∧ (bD ≤ -1 ∨ bD ≤ (q3 : ℤ) + q6 - 1 - w)))
    (htail : (bstar ≤ 1 ∧ (tail ≤ 0 ∨ (D = 5 ∧ b5 = -1 ∧ tail = 1))) ∨
      (8 ≤ D ∧ tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (5 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq2_lo' : 2 * (w : ℤ) + 1 + bstar ≤ 3 * q2 + 2 := by exact_mod_cast hq2_lo
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 ≤ 2 * w + 1 := by exact_mod_cast hfit
  have hmb' : 3 * (mb : ℤ) ≤ 3 * w - q2 := by
    have hq2w : q2 ≤ 3 * w := by omega
    have h1' : (3 * mb : ℤ) ≤ ((3 * w - q2 : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub hq2w] at h1'; linarith
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd2' : 3 * d2 ≤ -(q2 : ℤ) + 1 := by
    rcases hd2 with h | h <;> linarith
  have hd3' : 3 * d3 ≤ -(q2 : ℤ) + 1 ∨ ((x2 : ℤ) + q2 + 1 ≤ w ∧ d3 ≤ -1) ∨
      ((w : ℤ) - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2) := by
    rcases hd3 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨by exact_mod_cast h1, h2⟩)
    · exact Or.inr (Or.inr ⟨by
        have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub hsw] at h1'; linarith, h2⟩)
  have hbD' : ((bstar : ℤ) ≤ 1 ∧ (bD ≤ -1 ∨ bD ≤ (x2 : ℤ) + q4 - 1 - w ∨ bD ≤ (q3 : ℤ) + q3 - 1 - w)) ∨
      ((8 : ℤ) ≤ D ∧ (bD ≤ -1 ∨ bD ≤ (q3 : ℤ) + q6 - 1 - w)) := by
    rcases hbD with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by exact_mod_cast h1, h2⟩
    · exact Or.inr ⟨by exact_mod_cast h1, h2⟩
  have htail' : ((bstar : ℤ) ≤ 1 ∧ (tail ≤ 0 ∨ (b5 = -1 ∧ tail = 1))) ∨
      ((8 : ℤ) ≤ D ∧ tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) := by
    rcases htail with ⟨h1, h2 | ⟨_, h2a, h2b⟩⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by exact_mod_cast h1, Or.inl h2⟩
    · exact Or.inl ⟨by exact_mod_cast h1, Or.inr ⟨h2a, h2b⟩⟩
    · exact Or.inr ⟨by exact_mod_cast h1, h2, h3⟩
  clear hD hw hb hq2 hq2_lo hq3 hq4 hq6 hx2D hs hsw hfit hmb hd2 hd3 hbD htail
  rcases htail' with ⟨hb1, ht0 | ⟨hb5e, ht1⟩⟩ | ⟨hD8, ht1, ht2⟩
  · rcases hbD' with ⟨_, hD_c⟩ | ⟨hD8, hD_c⟩
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv | hDv <;> linarith
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
  · rcases hbD' with ⟨_, hD_c⟩ | ⟨hD8, hD_c⟩
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hD_c with hDv | hDv | hDv <;> linarith
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hD_c with hDv | hDv <;> linarith
  · rcases hbD' with ⟨hb1, hD_c⟩ | ⟨_, hD_c⟩
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv | hDv <;> linarith
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
theorem gap2_a2iii_sub1_ygt {D w bstar x2 s mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 ≤ 2 * w + 1)
    (hmb : 3 * mb ≤ 3 * w - gap2Q w bstar 2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h2 : δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∨ δ 2 - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - w)
    (h3 : δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨ δ 3 - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - w ∨
      (x2 + gap2Q w bstar 2 + 1 ≤ w ∧ δ 3 - (w : ℤ) ≤ -1) ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else if h = 6 then (((gap2Q w bstar 3 + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
           else -1)))
    (hD_bd : (bstar ≤ 1 ∧ δ D - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + gap2Q w bstar (D - 1) - 1 : ℕ) : ℤ) - w)
          (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w))) ∨
      (8 ≤ D ∧ δ D - (w : ℤ) ≤ max (-1 : ℤ)
        (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq2_lo := a2iii_q2_lower w bstar
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  have hq3_pos : 1 ≤ gap2Q w bstar 3 := by unfold gap2Q; omega
  have hq34 := a2iii_q3_add_q4_le (bstar := bstar) (by omega : 6 ≤ w)
  have hx2q : x2 ≤ gap2Q w bstar 2 := a2iii_x2_le_q2 hs hfit
  rw [a2iii_Icc_1_D_split hD]
  have h11 : ∀ h ∈ Finset.Icc 11 (D - 1), δ h - (w : ℤ) ≤ -1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
    have hD11 : 11 ≤ D := Nat.le_of_lt (Nat.lt_of_le_of_lt hh1 (Nat.lt_of_le_of_lt hh2 (Nat.sub_lt (by omega) (by decide))))
    have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 10 < 11) hh1))
    have hq210 := a2iii_q2_add_q10_le_w hD11 hw hb
    have hm := hmid h (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 11) hh1, hh2⟩)
    clear hmid hD_bd h1 h2 h3
    refine le_trans hm (max_le le_rfl (max_le (by omega) ?_))
    split_ifs <;> omega
  have htail := a2iii_sum_Icc_4_split hD (fun h => δ h - (w : ℤ)) h11
  set e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
  set e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
  set e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
  set e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
  set e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
  have h410 := a2iii_sum_Icc_4_10_bound hD (fun h => δ h - (w : ℤ))
    (δ 4 - (w : ℤ)) (if 6 ≤ D then δ 5 - (w : ℤ) else -1) e6 e7 e8 e9 e10
    (fun _ => le_rfl)
    (fun hh => by simp only [show 6 ≤ D from Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hh (Nat.sub_lt (lt_of_lt_of_le (by decide) hD) (by decide))), ↓reduceIte]; exact le_rfl)
    (fun hh => by have hm := hmid 6 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (6 - 1 : ℕ) = 5 by rfl, show ¬(6 = 5) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e6]; omega)
    (fun hh => by have hm := hmid 7 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (7 - 1 : ℕ) = 6 by rfl, show ¬(7 = 5) by decide, show ¬(7 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e7]; omega)
    (fun hh => by have hm := hmid 8 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (8 - 1 : ℕ) = 7 by rfl, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e8]; omega)
    (fun hh => by have hm := hmid 9 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (9 - 1 : ℕ) = 8 by rfl, show ¬(9 = 5) by decide, show ¬(9 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e9]; omega)
    (fun hh => by have hm := hmid 10 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (10 - 1 : ℕ) = 9 by rfl, show ¬(10 = 5) by decide, show ¬(10 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e10]; omega)
  set b5v : ℤ := if 6 ≤ D then δ 5 - (w : ℤ) else -1
  set tail : ℤ := (if 7 ≤ D then e6 else 0) + (if 8 ≤ D then e7 else 0) +
      (if 9 ≤ D then e8 else 0) + (if 10 ≤ D then e9 else 0) +
      (if 11 ≤ D then e10 else 0) - ((D - 11 : ℕ) : ℤ) + (if 6 ≤ D then 0 else 1)
  have hsum_split : ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ (δ 4 - (w : ℤ)) + b5v + tail := by
    dsimp only [b5v, tail] at h410 ⊢
    by_cases h6 : 6 ≤ D <;> simp only [h6, ↓reduceIte] at h410 ⊢ <;> linarith
  have hb4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + gap2Q w bstar 3 - 1 - w := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4le⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h11 htail h410 hsum_split e6 e7 e8 e9 e10 b5v tail
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (by omega)
      · exact Or.inl h
  have hb5 : b5v ≤ -1 ∨ b5v ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∨
      b5v ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 3 - 1 - w := by
    dsimp only [b5v]
    by_cases h6 : 6 ≤ D
    · simp only [h6, ↓reduceIte]
      have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) h6)
      have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, h5le⟩)
      simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm
      clear hmid hD_bd h1 h2 h3 h11 htail h410 hsum_split hb4 e6 e7 e8 e9 e10 tail
      rcases le_max_iff.mp hm with h | h
      · exact Or.inl h
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
    · simp only [h6, ↓reduceIte]; exact Or.inl le_rfl
  have hbD : (bstar ≤ 1 ∧ (δ D - (w : ℤ) ≤ -1 ∨ δ D - (w : ℤ) ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∨
        δ D - (w : ℤ) ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 3 - 1 - w)) ∨
      (8 ≤ D ∧ (δ D - (w : ℤ) ≤ -1 ∨ δ D - (w : ℤ) ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 6 - 1 - w)) := by
    rcases hD_bd with ⟨hb1, hle⟩ | ⟨hD8, hle⟩
    · left; refine ⟨hb1, ?_⟩
      have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
      have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 4 := gap2Q_anti w bstar h4le
      clear hmid h1 h2 h3 h11 htail h410 hsum_split hb4 hb5 e6 e7 e8 e9 e10 b5v tail
      rcases le_max_iff.mp hle with h | h
      · exact Or.inl h
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
    · right; refine ⟨hD8, ?_⟩
      have h6le : 6 ≤ D - 2 := Nat.le_sub_of_add_le hD8
      have hqDm2 : gap2Q w bstar (D - 2) ≤ gap2Q w bstar 6 := gap2Q_anti w bstar h6le
      clear hmid h1 h2 h3 h11 htail h410 hsum_split hb4 hb5 e6 e7 e8 e9 e10 b5v tail
      rcases le_max_iff.mp hle with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  have htail_bd : (bstar ≤ 1 ∧ (tail ≤ 0 ∨ (D = 5 ∧ b5v = -1 ∧ tail = 1))) ∨
      (8 ≤ D ∧ tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) := by
    clear hmid hD_bd h1 h2 h3 h11 htail h410 hsum_split hb4 hb5 hbD
    by_cases hD7 : D ≤ 7
    · left; refine ⟨hb7 hD7, ?_⟩
      have hb1 := hb7 hD7
      have h60 : e6 = 0 := by dsimp only [e6]; omega
      have h70 : e7 = 0 := by dsimp only [e7]; omega
      have h80 : e8 = 0 := by dsimp only [e8]; omega
      have h90 : e9 = 0 := by dsimp only [e9]; omega
      have h100 : e10 = 0 := by dsimp only [e10]; omega
      by_cases hD6 : 6 ≤ D
      · left; dsimp only [tail]
        simp only [h60, h70, h80, h90, h100, hD6, show D - 11 = 0 by omega, ite_self, Nat.cast_zero, add_zero, sub_zero, ↓reduceIte]
        exact le_rfl
      · right; refine ⟨by omega, ?_, ?_⟩
        · dsimp only [b5v]; simp only [hD6, ↓reduceIte]
        · dsimp only [tail]
          simp only [h60, h70, h80, h90, h100, hD6, show D - 11 = 0 by omega, ite_self, Nat.cast_zero, add_zero, sub_zero, zero_add, ↓reduceIte]
    · by_cases hD10 : D ≤ 10
      · right; refine ⟨by omega, ?_⟩
        have hb3 : bstar ≤ 3 := by omega
        have h70 : e7 = 0 := by dsimp only [e7]; omega
        have h80 : e8 = 0 := by dsimp only [e8]; omega
        have h90 : e9 = 0 := by dsimp only [e9]; omega
        have h100 : e10 = 0 := by dsimp only [e10]; omega
        have h6_1 : e6 ≤ 1 := by dsimp only [e6]; omega
        dsimp only [tail]
        simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, h70, h80, h90, h100, show D - 11 = 0 by omega,
          ite_self, Nat.cast_zero, add_zero, sub_zero, ↓reduceIte]
        exact ⟨h6_1, by linarith⟩
      · push Not at hD10
        right; refine ⟨by omega, ?_⟩
        have h := a2iii_tail_6_10_le_one hD10 hw hb
        dsimp only [tail]
        simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
          show 9 ≤ D by omega, show 10 ≤ D by omega, show 11 ≤ D by omega, ↓reduceIte, add_zero]
        exact ⟨h.1, by linarith [h.2]⟩
  have hcore := gap2_a2iii_sub1_ygt_core hD hw hb hq2 hq2_lo hq3 hq4 hq6 hx2D hs hsw hfit hmb
    (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) b5v (δ D - (w : ℤ)) tail
    h1 h2 h3 hb4 hb5 hbD htail_bd
  linarith
set_option maxHeartbeats 800000 in
private lemma gap2_a2iii_sub1_yle_core_bstar1 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 bD : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (hd2 : d2 ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2))
    (hd3 : (d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
        d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      d3 ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hD_c : bD ≤ (q2 : ℤ) - 1 - w ∨
      (bD ≤ (x2 : ℤ) + q4 - 1 - w ∧ bD ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (bD ≤ (y2 : ℤ) + q4 - 1 - w ∧ bD ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      bD ≤ (x3p : ℤ) + y3p - 1 - w) :
    d1 + d2 + d3 + b4 + bD ≤ 0 := by
  have hD' : (5 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb1' : (bstar : ℤ) ≤ 1 := by exact_mod_cast hb1
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have hd2' : d2 ≤ (mb : ℤ) - w ∨ ((w : ℤ) - s + D ≤ x2 + 1 ∧ (t : ℤ) + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2) := by
    rcases hd2 with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, by exact_mod_cast h2, h3⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  have hd3' : (d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
      (d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2)) ∧
      ((x3p : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb)) ∨
      d3 ≤ (mb : ℤ) - w ∨
      ((w : ℤ) - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases hd3 with ⟨h30, h3a, h3b⟩ | h3m | ⟨hws, h3i⟩
    · left; refine ⟨h30, ?_, ?_⟩
      · by_cases hpa : 2 * w + 2 - (2 * s + x2) ≤ y3p
        · left
          have hsub : ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) = (y3p : ℤ) - (2 * w + 2 - (2 * s + x2)) := by
            rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)]; push_cast; ring
          linarith
        · right
          have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2) : ℕ) : ℤ) := by exact_mod_cast (le_of_not_ge hpa)
          rw [Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
      · by_cases hx0 : x3p = 0
        · exact Or.inl (by exact_mod_cast hx0)
        · have h3bv := h3b (by omega)
          by_cases hsub : mb + 1 ≤ x3p + t
          · right; left
            have heq : ((x3p + t - mb - 1 : ℕ) : ℤ) = (x3p : ℤ) + t - mb - 1 := by
              rw [show x3p + t - mb - 1 = (x3p + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
            linarith
          · right; right
            have h1' : ((x3p + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3p + t ≤ mb by omega)
            push_cast at h1'; linarith
    · exact Or.inr (Or.inl h3m)
    · right; right; refine ⟨?_, h3i⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast hws
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  clear hD hw hb1 hq2 hq3 hq4 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd2 hd3
  rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases hd2' with h2 | ⟨hws2, htx2, h2⟩ <;>
    rcases hd3' with ⟨h30, h3a, h3b⟩ | h3m | ⟨hws3, h3i⟩
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
set_option maxHeartbeats 1200000 in
private lemma gap2_a2iii_sub1_yle_core_large_h2_mb {D w bstar q2 q3 q4 q6 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (h2 : d2 ≤ (mb : ℤ) - w)
    (hd3 : d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
      d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (htail1 : tail ≤ 1) (htail2 : 5 * tail ≤ -9 * (bstar : ℤ) + 55)
    (hbD_u : bD ≤ (q2 : ℤ) - 1 - w ∨ (bD ≤ (q3 : ℤ) + q6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (8 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have h30 := hd3.1
  have h3a' : d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2) := by
    by_cases hpa : 2 * w + 2 - (2 * s + x2) ≤ y3p
    · left
      have hsub : ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) = (y3p : ℤ) - (2 * w + 2 - (2 * s + x2)) := by
        rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)]; push_cast; ring
      linarith [hd3.2.1]
    · right
      have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2) : ℕ) : ℤ) := by exact_mod_cast (le_of_not_ge hpa)
      rw [Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
  have h3b' : (x3p : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb := by
    by_cases hx0 : x3p = 0
    · exact Or.inl (by exact_mod_cast hx0)
    · have h3bv := hd3.2.2 (by omega)
      by_cases hsub : mb + 1 ≤ x3p + t
      · right; left
        have heq : ((x3p + t - mb - 1 : ℕ) : ℤ) = (x3p : ℤ) + t - mb - 1 := by
          rw [show x3p + t - mb - 1 = (x3p + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
        linarith
      · right; right
        have h1' : ((x3p + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3p + t ≤ mb by omega)
        push_cast at h1'; linarith
  clear hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd3
  rcases hbD_u with hDv | ⟨hDa, hDb⟩
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith
set_option maxHeartbeats 1200000 in
private lemma gap2_a2iii_sub1_yle_core_large_h2_iso {D w bstar q2 q3 q4 q6 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (hws2 : w - s + D ≤ x2 + 1) (htx2 : t + x2 ≤ s + y2) (h2 : d2 ≤ (w : ℤ) - s + 1 - x2)
    (hd3 : d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
      d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (htail1 : tail ≤ 1) (htail2 : 5 * tail ≤ -9 * (bstar : ℤ) + 55)
    (hbD_u : bD ≤ (q2 : ℤ) - 1 - w ∨ (bD ≤ (q3 : ℤ) + q6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (8 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hws2' : (w : ℤ) - s + D ≤ x2 + 1 := by
    have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast hws2
    push_cast [Nat.cast_sub hsw] at h1'; linarith
  have htx2' : (t : ℤ) + x2 ≤ s + y2 := by exact_mod_cast htx2
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have h30 := hd3.1
  have h3a' : d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2) := by
    by_cases hpa : 2 * w + 2 - (2 * s + x2) ≤ y3p
    · left
      have hsub : ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) = (y3p : ℤ) - (2 * w + 2 - (2 * s + x2)) := by
        rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)]; push_cast; ring
      linarith [hd3.2.1]
    · right
      have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2) : ℕ) : ℤ) := by exact_mod_cast (le_of_not_ge hpa)
      rw [Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
  have h3b' : (x3p : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb := by
    by_cases hx0 : x3p = 0
    · exact Or.inl (by exact_mod_cast hx0)
    · have h3bv := hd3.2.2 (by omega)
      by_cases hsub : mb + 1 ≤ x3p + t
      · right; left
        have heq : ((x3p + t - mb - 1 : ℕ) : ℤ) = (x3p : ℤ) + t - mb - 1 := by
          rw [show x3p + t - mb - 1 = (x3p + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
        linarith
      · right; right
        have h1' : ((x3p + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3p + t ≤ mb by omega)
        push_cast at h1'; linarith
  clear hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd3 hws2 htx2
  rcases hbD_u with hDv | ⟨hDa, hDb⟩
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith
set_option maxHeartbeats 800000 in
private lemma gap2_a2iii_sub1_yle_core_large_alt {D w bstar q2 q3 q4 q6 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (hd2 : d2 ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2))
    (hd3 : d3 ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (htail1 : tail ≤ 1) (htail2 : 5 * tail ≤ -9 * (bstar : ℤ) + 55)
    (hbD_u : bD ≤ (q2 : ℤ) - 1 - w ∨ (bD ≤ (q3 : ℤ) + q6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (8 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have hd2' : d2 ≤ (mb : ℤ) - w ∨ ((w : ℤ) - s + D ≤ x2 + 1 ∧ (t : ℤ) + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2) := by
    rcases hd2 with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, by exact_mod_cast h2, h3⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  have hd3' : d3 ≤ (mb : ℤ) - w ∨ ((w : ℤ) - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases hd3 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, h2⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  clear hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd2 hd3
  rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases hd2' with h2 | ⟨hws2, htx2, h2⟩ <;>
    rcases hd3' with h3m | ⟨hws3, h3i⟩ <;> rcases hb4 with h4 | h4 | h4 <;>
    rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> rcases hbD_u with hDv | ⟨hDa, hDb⟩ <;> linarith
set_option maxHeartbeats 400000 in
theorem gap2_a2iii_sub1_yle_bstar1 {D w bstar s t x2 y2 x3p y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ δ 2 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2))
    (h3 : (δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
        δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w) else -1))))
    (hD_bd : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (max (((x2 + min (gap2Q w bstar (D - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (D - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (((x3p + y3p - 1 : ℕ) : ℤ) - w)))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq33 := a2iii_q3_add_q3_le_w_of_bstar1 (w := w) hb1
  have hq25 := a2iii_q2_add_q5_le_w_of_bstar1 (w := w) hb1
  have hfit2 : 2 * s + x2 ≤ 2 * w + 1 := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hx2q : x2 ≤ gap2Q w bstar 2 := a2iii_x2_le_q2 hs hfit2
  have hx3_x2 : x3p ≤ x2 := le_trans hx3 (min_le_left _ _)
  have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
  have hy3_y2 : y3p ≤ y2 := le_trans hy3 (min_le_left _ _)
  have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
  have h3' : (δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w ∧
      δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases h3 with ⟨a, b, c⟩ | h | h
    · left; refine ⟨by clear hmid hD_bd h1 h2; omega, by clear hmid hD_bd h1 h2; omega,
        fun hx => by have := c hx; clear hmid hD_bd h1 h2; omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hd1 : (δ 1 - (w : ℤ) ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (δ 1 - (w : ℤ) ≤ (t : ℤ) - 1 - w ∧ s ≤ t) := by
    by_cases hst : t ≤ s
    · left; refine ⟨?_, hst⟩; have hm : (max s t : ℤ) = (s : ℤ) := max_eq_left (Int.ofNat_le.mpr hst); rwa [hm] at h1
    · right; refine ⟨?_, le_of_not_ge hst⟩; have hm : (max s t : ℤ) = (t : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hst)); rwa [hm] at h1
  have hb4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4le⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h3' hd1
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl (by omega))
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl h
  have hD_ch_of_le : ∀ z : ℤ,
      z ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (max (((x2 + min (gap2Q w bstar 4) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar 4) x3p - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w))) →
      z ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (z ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ z ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (z ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ z ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      z ≤ (x3p : ℤ) + y3p - 1 - w := by
    intro z hz
    clear hmid hD_bd h1 h2 h3 h3' hd1 hb4
    rcases le_max_iff.mp hz with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · by_cases h0 : x3p + y3p = 0
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hD_le5 : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (max (((x2 + min (gap2Q w bstar 4) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar 4) x3p - 1 : ℕ) : ℤ) - w)
          (((x3p + y3p - 1 : ℕ) : ℤ) - w))) := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
    have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 4 := gap2Q_anti w bstar h4le
    have hmy : min (gap2Q w bstar (D - 1)) y3p ≤ min (gap2Q w bstar 4) y3p := min_le_min hqDm1 le_rfl
    have hmx : min (gap2Q w bstar (D - 1)) x3p ≤ min (gap2Q w bstar 4) x3p := min_le_min hqDm1 le_rfl
    clear hmid h1 h2 h3 h3' hd1 hb4 hD_ch_of_le
    refine le_trans hD_bd (max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_)))
    · exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [a2iii_Icc_1_D_split hD]
  by_cases hD5 : D = 5
  · subst hD5
    rw [show (5 - 1 : ℕ) = 4 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have hcore := gap2_a2iii_sub1_yle_core_bstar1 hD hw hb1 hq2 hq3 hq4 hx2D hs hsw hfit ht htw hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ))
      hd1 h2 h3' hb4 (hD_ch_of_le _ hD_le5)
    linarith
  · have hD6 : 6 ≤ D := Nat.succ_le_of_lt (lt_of_le_of_ne hD (Ne.symm hD5))
    rw [a2iii_Icc_4_split hD6, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h6_sum : ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - (w : ℤ)) ≤ 0 := by
      refine Finset.sum_nonpos (fun h hh => ?_)
      have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
      have h5le : 5 ≤ h - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) hh1)
      have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 5 := gap2Q_anti w bstar h5le
      have hmy : min (gap2Q w bstar (h - 1)) y3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqh
      have hmx : min (gap2Q w bstar (h - 1)) x3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqh
      have hm := hmid h (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 6) hh1, hh2⟩)
      clear hmid hD_bd h1 h2 h3 h3' hd1 hb4 hD_ch_of_le hD_le5
      refine le_trans hm (max_le (by omega) (max_le (by omega) (max_le (by omega) ?_)))
      split_ifs <;> omega
    have hD0 : δ D - (w : ℤ) ≤ 0 := by
      have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) hD6)
      have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 5 := gap2Q_anti w bstar h5le
      have hmy : min (gap2Q w bstar (D - 1)) y3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqDm1
      have hmx : min (gap2Q w bstar (D - 1)) x3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqDm1
      clear hmid h1 h2 h3 h3' hd1 hb4 hD_ch_of_le hD_le5 h6_sum
      refine le_trans hD_bd (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))
    have h5D_le : (δ 5 - (w : ℤ)) + (δ D - (w : ℤ)) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (max (((x2 + min (gap2Q w bstar 4) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar 4) x3p - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w))) := by
      have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) hD6)
      have h5 := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, h5le⟩)
      simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at h5
      rcases le_max_iff.mp h5 with h5m1 | h5r
      · linarith [hD_le5]
      · exact le_trans (by linarith) (le_max_right _ _)
    have hcore := gap2_a2iii_sub1_yle_core_bstar1 hD hw hb1 hq2 hq3 hq4 hx2D hs hsw hfit ht htw hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) ((δ 5 - (w : ℤ)) + (δ D - (w : ℤ)))
      hd1 h2 h3' hb4 (hD_ch_of_le _ h5D_le)
    linarith
private lemma a2iii_sub1_tail_bound {D w bstar : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) :
    let e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
    let e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
    let e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
    let e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
    let e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
    let tail : ℤ := (if 7 ≤ D then e6 else 0) + (if 8 ≤ D then e7 else 0) +
      (if 9 ≤ D then e8 else 0) + (if 10 ≤ D then e9 else 0) +
      (if 11 ≤ D then e10 else 0) - ((D - 11 : ℕ) : ℤ)
    tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55 := by
  intro e6 e7 e8 e9 e10 tail
  have hq2 := gap2Q_mul_le w bstar 2
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  by_cases hD10 : D ≤ 10
  · have hb3 : bstar ≤ 3 := by omega
    have h70 : e7 = 0 := by dsimp only [e7]; omega
    have h80 : e8 = 0 := by dsimp only [e8]; omega
    have h90 : e9 = 0 := by dsimp only [e9]; omega
    have h100 : e10 = 0 := by dsimp only [e10]; omega
    have h6_1 : e6 ≤ 1 := by dsimp only [e6]; omega
    dsimp only [tail]
    simp only [show 7 ≤ D by omega, h70, h80, h90, h100, show D - 11 = 0 by omega,
      ite_self, Nat.cast_zero, add_zero, sub_zero, ↓reduceIte]
    exact ⟨h6_1, by linarith⟩
  · push Not at hD10
    have h := a2iii_tail_6_10_le_one hD10 hw hb
    dsimp only [tail]
    simp only [show 7 ≤ D by omega, show 8 ≤ D by omega, show 9 ≤ D by omega,
      show 10 ≤ D by omega, show 11 ≤ D by omega, ↓reduceIte]
    exact ⟨h.1, by linarith [h.2]⟩
set_option maxHeartbeats 800000 in
private lemma a2iii_sub1_sum_4_le {D w bstar x2 y2 x3p y3p : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hx3_q3 : x3p ≤ gap2Q w bstar 3) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (δ : ℕ → ℤ)
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
               (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1)))) :
    ∃ tail : ℤ, (tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) ∧
      ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ (δ 4 - (w : ℤ)) + (δ 5 - (w : ℤ)) + tail := by
  have hq34 := a2iii_q3_add_q4_le (bstar := bstar) (le_trans (by decide : 6 ≤ 9) (le_trans (Nat.succ_le_succ hD) hw))
  have hD5 : 5 ≤ D := le_trans (by decide : 5 ≤ 8) hD
  have h11 : ∀ h ∈ Finset.Icc 11 (D - 1), δ h - (w : ℤ) ≤ -1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
    have hD11 : 11 ≤ D := Nat.le_of_lt (Nat.lt_of_le_of_lt hh1 (Nat.lt_of_le_of_lt hh2 (Nat.sub_lt (lt_of_lt_of_le (by decide) hD) (by decide))))
    have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 10 < 11) hh1))
    have hq210 := a2iii_q2_add_q10_le_w hD11 hw hb
    have hm := hmid h (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 11) hh1, hh2⟩)
    clear hmid
    refine le_trans hm (max_le le_rfl (max_le (by omega) (max_le (by omega) ?_)))
    split_ifs <;> omega
  have htail := a2iii_sum_Icc_4_split hD5 (fun h => δ h - (w : ℤ)) h11
  have hstep : ∀ k (hk : 6 ≤ k) (hkD : k ≤ D - 1),
      δ k - (w : ℤ) ≤ ((gap2Q w bstar 2 + gap2Q w bstar (k - 1) - 1 - w : ℕ) : ℤ) := fun k hk hkD => by
    have hm := hmid k (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 6) hk, hkD⟩)
    have hne5 : ¬(k = 5) := by omega
    simp only [hne5, ↓reduceIte] at hm
    clear hmid h11 htail
    refine le_trans hm (max_le (by omega) (max_le (by omega) (max_le (by omega) ?_)))
    split_ifs with h6
    · subst h6; simp only [show (6 - 1 : ℕ) = 5 by rfl]; refine max_le (by omega) (by omega)
    · omega
  have h410 := a2iii_sum_Icc_4_10_bound hD5 (fun h => δ h - (w : ℤ))
    (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ))
    ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
    (fun _ => le_rfl) (fun _ => le_rfl)
    (fun hh => hstep 6 le_rfl hh) (fun hh => hstep 7 (by decide) hh)
    (fun hh => hstep 8 (by decide) hh) (fun hh => hstep 9 (by decide) hh)
    (fun hh => hstep 10 (by decide) hh)
  simp only [le_trans (by decide : 6 ≤ 8) hD, ↓reduceIte] at h410
  refine ⟨_, a2iii_sub1_tail_bound hD hw hb, by linarith⟩
set_option maxHeartbeats 600000 in
theorem gap2_a2iii_sub1_yle_large {D w bstar s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ δ 2 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2))
    (h3 : (δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
        δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
               (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))))
    (hD_bd : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (min (((gap2Q w bstar 3 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w) (((x3p + y3p - 1 : ℕ) : ℤ) - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq6 := gap2Q_mul_le w bstar 6
  have hfit2 : 2 * s + x2 ≤ 2 * w + 1 := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hx2q : x2 ≤ gap2Q w bstar 2 := a2iii_x2_le_q2 hs hfit2
  have hx3_x2 : x3p ≤ x2 := le_trans hx3 (min_le_left _ _)
  have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
  have hy3_y2 : y3p ≤ y2 := le_trans hy3 (min_le_left _ _)
  have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
  have h3' : (δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w ∧
      δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases h3 with ⟨a, b, c⟩ | h | h
    · left; refine ⟨by clear hmid hD_bd h1 h2; omega, by clear hmid hD_bd h1 h2; omega,
        fun hx => by have := c hx; clear hmid hD_bd h1 h2; omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hD5 : 5 ≤ D := le_trans (by decide : 5 ≤ 8) hD
  rw [a2iii_Icc_1_D_split hD5]
  obtain ⟨tail, htail_bd, hsum_split⟩ := a2iii_sub1_sum_4_le hD hw hb hx2q hy2q hx3_q3 hy3_q3 δ hmid
  have hd1 : (δ 1 - (w : ℤ) ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (δ 1 - (w : ℤ) ≤ (t : ℤ) - 1 - w ∧ s ≤ t) := by
    by_cases hst : t ≤ s
    · left; refine ⟨?_, hst⟩; have hm : (max s t : ℤ) = (s : ℤ) := max_eq_left (Int.ofNat_le.mpr hst); rwa [hm] at h1
    · right; refine ⟨?_, le_of_not_ge hst⟩; have hm : (max s t : ℤ) = (t : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hst)); rwa [hm] at h1
  have hb4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 8) hD)
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4le⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h3' hsum_split htail_bd hd1
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl (by omega))
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl h
  have hb5 : δ 5 - (w : ℤ) ≤ -1 ∨
      (δ 5 - (w : ℤ) ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ δ 5 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (δ 5 - (w : ℤ) ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ δ 5 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      δ 5 - (w : ℤ) ≤ (x3p : ℤ) + y3p - 1 - w := by
    have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 8) hD)
    have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, h5le⟩)
    simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h3' hsum_split htail_bd hd1 hb4
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · by_cases h0 : x3p + y3p = 0
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hbD_u : δ D - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (δ D - (w : ℤ) ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 6 - 1 - w ∧ δ D - (w : ℤ) ≤ (x3p : ℤ) + y3p - 1 - w) := by
    clear hmid h1 h2 h3 h3' hsum_split htail_bd hd1 hb4 hb5
    rcases le_max_iff.mp hD_bd with h | h
    · exact Or.inl h
    · by_cases h0 : x3p + y3p = 0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
  have hcore : (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) + (δ 4 - (w : ℤ)) + (δ 5 - (w : ℤ)) + tail + (δ D - (w : ℤ)) ≤ 0 := by
    rcases h3' with h3_22 | h3_alt
    · rcases h2 with h2_mb | ⟨hws2, htx2, h2_iso⟩
      · exact gap2_a2iii_sub1_yle_core_large_h2_mb hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit
          ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
          (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ)) tail
          hd1 h2_mb h3_22 hb4 hb5 htail_bd.1 htail_bd.2 hbD_u
      · exact gap2_a2iii_sub1_yle_core_large_h2_iso hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit
          ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
          (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ)) tail
          hd1 hws2 htx2 h2_iso h3_22 hb4 hb5 htail_bd.1 htail_bd.2 hbD_u
    · exact gap2_a2iii_sub1_yle_core_large_alt hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit
        ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
        (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ)) tail
        hd1 h2 h3_alt hb4 hb5 htail_bd.1 htail_bd.2 hbD_u
  linarith
set_option maxHeartbeats 800000 in
private lemma gap2_a2iii_b1_3_ma1_core_le {w bstar q2 q3 s t x2 x3 x4 x5 y2 y3p mb : ℕ}
    (hw : 6 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hs : x2 ≤ s) (hsw : s ≤ w) (hx3 : x3 ≤ x2) (hx4 : x4 ≤ x3) (hx5 : x5 ≤ x4)
    (hfit : 2 * s + x2 + x3 + x4 + x5 ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 d4 d5 dD : ℤ)
    (hd1 : d1 ≤ -1)
    (h23 : ((d2 ≤ (s : ℤ) + y2 - 1 - w ∧ d2 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) ∧
        ((d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
          d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4)) : ℕ) : ℤ) - w ∧
          (1 ≤ x3 → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3 + t - mb - 1 : ℕ) : ℤ) - w)) ∨
         (1 ≤ x3 ∧ d3 ≤ (mb : ℤ) - w) ∨ (x2 + y2 ≤ t ∧ d3 ≤ -1))) ∨
      (s + y2 ≤ x2 + t ∧ ((1 ≤ x2 ∧ d2 ≤ (mb : ℤ) - w) ∨ (x2 = 0 ∧ d2 ≤ -1)) ∧
        d3 ≤ (s : ℤ) + y3p - 1 - w ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4))
    (hd4 : d4 ≤ -1 ∨ d4 ≤ (x3 : ℤ) + y2 - 1 - w ∨ d4 ≤ (x2 : ℤ) + y3p - 1 - w)
    (hd5D : (d5 = 0 ∧ (dD ≤ (x4 : ℤ) + y2 - 1 - w ∨ dD ≤ (x3 : ℤ) + y3p - 1 - w)) ∨
      ((d5 ≤ -1 ∨ d5 ≤ (x4 : ℤ) + y2 - 1 - w ∨ d5 ≤ (x3 : ℤ) + y3p - 1 - w) ∧
       (dD ≤ (x5 : ℤ) + y2 - 1 - w ∨ dD ≤ (x4 : ℤ) + y3p - 1 - w))) :
    d1 + d2 + d3 + d4 + d5 + dD ≤ 0 := by
  have hw' : (6 : ℤ) ≤ w := by exact_mod_cast hw
  have hb1' : (bstar : ℤ) ≤ 1 := by exact_mod_cast hb1
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hx3' : (x3 : ℤ) ≤ x2 := by exact_mod_cast hx3
  have hx4' : (x4 : ℤ) ≤ x3 := by exact_mod_cast hx4
  have hx5' : (x5 : ℤ) ≤ x4 := by exact_mod_cast hx5
  have hfit' : 2 * (s : ℤ) + x2 + x3 + x4 + x5 ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx5_nn : (0 : ℤ) ≤ x5 := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have h23' : ((d2 ≤ (s : ℤ) + y2 - 1 - w ∧ d2 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) ∧
      ((d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
        (d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4))) - w ∨
          (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2 + x3 + x4)) ∧
        ((x3 : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3 - t + mb - w ∨ (x3 : ℤ) + t ≤ mb)) ∨
       d3 ≤ (mb : ℤ) - w ∨ ((x2 : ℤ) + y2 ≤ t ∧ d3 ≤ -1))) ∨
      ((s : ℤ) + y2 ≤ x2 + t ∧ (d2 ≤ (mb : ℤ) - w ∨ ((x2 : ℤ) = 0 ∧ d2 ≤ -1)) ∧
        d3 ≤ (s : ℤ) + y3p - 1 - w ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) := by
    rcases h23 with ⟨⟨h2a, h2b⟩, ⟨h30, h3a, h3b⟩ | ⟨_, h3m⟩ | ⟨hxy, h3m⟩⟩ | ⟨hopt, h2c, h3a, h3b⟩
    · left; refine ⟨⟨h2a, h2b⟩, Or.inl ⟨h30, ?_, ?_⟩⟩
      · by_cases hpa : 2 * w + 2 - (2 * s + x2 + x3 + x4) ≤ y3p
        · left
          have hsub : ((y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4)) : ℕ) : ℤ) =
              (y3p : ℤ) - (2 * w + 2 - (2 * s + x2 + x3 + x4)) := by
            rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 + x3 + x4 ≤ 2 * w + 2)]; push_cast; ring
          linarith
        · right
          have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2 + x3 + x4) : ℕ) : ℤ) := by
            exact_mod_cast (le_of_not_ge hpa)
          rw [Nat.cast_sub (by omega : 2 * s + x2 + x3 + x4 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
      · by_cases hx0 : x3 = 0
        · exact Or.inl (by exact_mod_cast hx0)
        · have h3bv := h3b (by omega)
          by_cases hsub : mb + 1 ≤ x3 + t
          · right; left
            have heq : ((x3 + t - mb - 1 : ℕ) : ℤ) = (x3 : ℤ) + t - mb - 1 := by
              rw [show x3 + t - mb - 1 = (x3 + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
            linarith
          · right; right
            have h1' : ((x3 + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3 + t ≤ mb by omega)
            push_cast at h1'; linarith
    · exact Or.inl ⟨⟨h2a, h2b⟩, Or.inr (Or.inl h3m)⟩
    · exact Or.inl ⟨⟨h2a, h2b⟩, Or.inr (Or.inr ⟨by exact_mod_cast hxy, h3m⟩)⟩
    · right; refine ⟨by exact_mod_cast hopt, ?_, h3a, h3b⟩
      rcases h2c with ⟨_, h⟩ | ⟨h0, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨by exact_mod_cast h0, h⟩
  clear hw hb1 hq2 hq3 hs hsw hx3 hx4 hx5 hfit ht htw hy2q hy3_y2 hy3_q3 hmb h23
  rcases hd5D with ⟨rfl, hD_c⟩ | ⟨h5_c, hD_c⟩
  · rcases h23' with ⟨⟨h2a, h2b⟩, ⟨h30, h3a, h3b⟩ | h3m | ⟨hxy, h3m⟩⟩ | ⟨hopt, h2c, h3a, h3b⟩
    · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
        rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases h2c with h2 | ⟨hx0, h2⟩ <;> rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
  · rcases h23' with ⟨⟨h2a, h2b⟩, ⟨h30, h3a, h3b⟩ | h3m | ⟨hxy, h3m⟩⟩ | ⟨hopt, h2c, h3a, h3b⟩
    · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
        rcases hd4 with h4 | h4 | h4 <;> rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases h2c with h2 | ⟨hx0, h2⟩ <;> rcases hd4 with h4 | h4 | h4 <;>
        rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
theorem gap2_a2iii_sub2_b1_3_ma1_le {D w bstar s t x2 x3 x4 x5 y2 y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (hx3 : x3 ≤ x2) (hx4 : x4 ≤ x3) (hx5 : x5 ≤ x4)
    (hfit : 2 * s + x2 + x3 + x4 + x5 ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h23 : ((δ 2 - (w : ℤ) ≤ (s : ℤ) + y2 - 1 - w ∧ δ 2 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) ∧
        ((δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w ∧
          δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4)) : ℕ) : ℤ) - w ∧
          (1 ≤ x3 → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3 + t - mb - 1 : ℕ) : ℤ) - w)) ∨
         (1 ≤ x3 ∧ δ 3 - (w : ℤ) ≤ (mb : ℤ) - w) ∨ (x2 + y2 ≤ t ∧ δ 3 - (w : ℤ) ≤ -1))) ∨
      (s + y2 ≤ x2 + t ∧ ((1 ≤ x2 ∧ δ 2 - (w : ℤ) ≤ (mb : ℤ) - w) ∨ (x2 = 0 ∧ δ 2 - (w : ℤ) ≤ -1)) ∧
        δ 3 - (w : ℤ) ≤ (s : ℤ) + y3p - 1 - w ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3 - x4))
    (h4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x3 : ℤ) + y2 - 1 - w ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w)
    (h5 : 6 ≤ D → (δ 5 - (w : ℤ) ≤ -1 ∨ δ 5 - (w : ℤ) ≤ (x4 : ℤ) + y2 - 1 - w ∨ δ 5 - (w : ℤ) ≤ (x3 : ℤ) + y3p - 1 - w))
    (h6 : ∀ h ∈ Finset.Icc 6 (D - 1), δ h - (w : ℤ) ≤ -1)
    (hD_bd : (D = 5 ∧ (δ 5 - (w : ℤ) ≤ (x4 : ℤ) + y2 - 1 - w ∨ δ 5 - (w : ℤ) ≤ (x3 : ℤ) + y3p - 1 - w)) ∨
      (6 ≤ D ∧ (δ D - (w : ℤ) ≤ (x5 : ℤ) + y2 - 1 - w ∨ δ D - (w : ℤ) ≤ (x4 : ℤ) + y3p - 1 - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  rw [a2iii_Icc_1_D_split hD]
  rcases hD_bd with ⟨rfl, h5D⟩ | ⟨hD6, h6D⟩
  · rw [show (5 - 1 : ℕ) = 4 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have hcore := gap2_a2iii_b1_3_ma1_core_le (by omega) hb1 hq2 hq3 hs hsw hx3 hx4 hx5 hfit
      ht htw hy2q hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) 0 (δ 5 - (w : ℤ))
      h1 h23 h4 (Or.inl ⟨rfl, h5D⟩)
    linarith
  · have hU : Finset.Icc 4 (D - 1) = insert 4 (insert 5 (Finset.Icc 6 (D - 1))) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h6s : ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - (w : ℤ)) ≤ 0 :=
      Finset.sum_nonpos (fun h hh => le_trans (h6 h hh) (by decide))
    have hcore := gap2_a2iii_b1_3_ma1_core_le (by omega) hb1 hq2 hq3 hs hsw hx3 hx4 hx5 hfit
      ht htw hy2q hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ))
      h1 h23 h4 (Or.inr ⟨h5 hD6, h6D⟩)
    linarith
end Erdos561
end Mod59
section Mod60
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma hasABColoring_zero_left {N : ℕ} {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] {β : ℕ}
    (hdeg : ∀ v : Fin N, H.degree v ≤ β) : HasABColoring H 0 β :=
  hasABColoring_left_zero H β hdeg
lemma hasABColoring_zero_right {N : ℕ} {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] {α : ℕ}
    (hdeg : ∀ v : Fin N, H.degree v ≤ α) : HasABColoring H α 0 :=
  hasABColoring_right_zero H α hdeg
private lemma crossEdges_mono_graph {N : ℕ} {M H : SimpleGraph (Fin N)} (hMH : M ≤ H)
    (A B : Finset (Fin N)) :
    (crossEdges M A B).card ≤ (crossEdges H A B).card := by
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [crossEdges, Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨hp.1, hMH hp.2⟩
private lemma crossEdges_biUnion_left {N : ℕ} (H : SimpleGraph (Fin N))
    (Cs : Finset (Finset (Fin N))) (hdisj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id)
    (B : Finset (Fin N)) :
    (crossEdges H (Cs.biUnion id) B).card = ∑ C ∈ Cs, (crossEdges H C B).card := by
  have heq : crossEdges H (Cs.biUnion id) B = Cs.biUnion (fun C => crossEdges H C B) := by
    ext ⟨u, v⟩
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨⟨C, hC, huC⟩, hvB⟩, hadj⟩; exact ⟨C, hC, ⟨⟨huC, hvB⟩, hadj⟩⟩
    · rintro ⟨C, hC, ⟨⟨huC, hvB⟩, hadj⟩⟩; exact ⟨⟨⟨C, hC, huC⟩, hvB⟩, hadj⟩
  rw [heq, Finset.card_biUnion]
  intro C₁ hC₁ C₂ hC₂ hne
  change Disjoint (crossEdges H C₁ B) (crossEdges H C₂ B)
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  simp only [crossEdges, Finset.mem_filter, Finset.mem_product] at h1 h2
  exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) h1.1.1 h2.1.1
private lemma sum_deg_eq_crossEdges_C_S_T {N : ℕ} (H : SimpleGraph (Fin N))
    {S T C : Finset (Fin N)} (hST : Disjoint S T) (hCsub : C ⊆ Finset.univ \ (S ∪ T))
    (hCcomp : ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), H.Adj u w → w ∈ C) :
    ∑ v ∈ C, H.degree v = (crossEdges H C C).card + (crossEdges H C S).card + (crossEdges H C T).card := by
  have h1 : ∑ v ∈ C, H.degree v = (crossEdges H C Finset.univ).card :=
    sum_degree_eq_crossEdges_univ H C
  have h2 : crossEdges H C Finset.univ = crossEdges H C C ∪ crossEdges H C S ∪ crossEdges H C T := by
    ext ⟨u, v⟩
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_union]
    constructor
    · rintro ⟨huC, hadj⟩
      by_cases hvS : v ∈ S
      · exact Or.inl (Or.inr ⟨⟨huC, hvS⟩, hadj⟩)
      · by_cases hvT : v ∈ T
        · exact Or.inr ⟨⟨huC, hvT⟩, hadj⟩
        · have hvY : v ∈ Finset.univ \ (S ∪ T) := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
            exact ⟨hvS, hvT⟩
          exact Or.inl (Or.inl ⟨⟨huC, hCcomp u huC v hvY hadj⟩, hadj⟩)
    · rintro ((⟨⟨huC, _⟩, hadj⟩ | ⟨⟨huC, _⟩, hadj⟩) | ⟨⟨huC, _⟩, hadj⟩) <;> exact ⟨huC, hadj⟩
  have hCS : Disjoint C S := Finset.disjoint_left.mpr (fun v hvC hvS => by
    have := (Finset.mem_sdiff.mp (hCsub hvC)).2; exact this (Finset.mem_union_left _ hvS))
  have hCT : Disjoint C T := Finset.disjoint_left.mpr (fun v hvC hvT => by
    have := (Finset.mem_sdiff.mp (hCsub hvC)).2; exact this (Finset.mem_union_right _ hvT))
  have hd1 : Disjoint (crossEdges H C C) (crossEdges H C S) := Finset.disjoint_left.mpr (fun p h1 h2 => by
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp hCS h1.1.2 h2.1.2)
  have hd2 : Disjoint (crossEdges H C C ∪ crossEdges H C S) (crossEdges H C T) :=
    Finset.disjoint_left.mpr (fun p h1 h2 => by
      simp only [crossEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at h1 h2
      rcases h1 with h1 | h1
      · exact Finset.disjoint_left.mp hCT h1.1.2 h2.1.2
      · exact Finset.disjoint_left.mp hST h1.1.2 h2.1.2)
  rw [h1, h2, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
set_option maxHeartbeats 400000 in
theorem exists_maxDeg_nu_eq_of_not_hasABColoring {N α β : ℕ} {H : SimpleGraph (Fin N)}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hdeg : ∀ v : Fin N, H.degree v ≤ α + β)
    (hno : ¬ HasABColoring H α β) :
    ∃ v : Fin N, H.degree v = α + β ∧ matchingNum (deleteVertexEdges H v) = matchingNum H := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  by_cases hex : ∃ v : Fin N, H.degree v = α + β ∧ M.degree v = 0
  · obtain ⟨v, hdv, hMv0⟩ := hex
    refine ⟨v, hdv, le_antisymm (matchingNum_deleteVertexEdges_le H v) ?_⟩
    rw [← hMcard]
    refine le_matchingNum_of_hasMatchingOfSize ⟨M, ?_, hMdeg, rfl⟩
    intro x y hxy
    refine ⟨hMle hxy, ?_, ?_⟩
    · rintro rfl
      have hpos : 1 ≤ M.degree x := by
        rw [← M.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hxy⟩
      omega
    · rintro rfl
      have hpos : 1 ≤ M.degree y := by
        rw [← M.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset ..).mpr hxy.symm⟩
      omega
  ·
    exfalso
    push Not at hex
    have hMcov : ∀ v : Fin N, H.degree v = α + β → M.degree v = 1 := fun v hv => by
      have h1 := hMdeg v; have h2 := hex v hv; omega
    have hHM_deg : ∀ v : Fin N, (H \ M).degree v ≤ α + β - 1 := fun v => by
      have hpart : (H \ M).degree v + M.degree v = H.degree v := by
        rw [← (H \ M).card_neighborFinset_eq_degree, ← M.card_neighborFinset_eq_degree,
            ← H.card_neighborFinset_eq_degree]
        have hu : (H \ M).neighborFinset v ∪ M.neighborFinset v = H.neighborFinset v := by
          ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
          exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hMle h2),
                 fun h => by by_cases hM : M.Adj v w; exact Or.inr hM; exact Or.inl ⟨h, hM⟩⟩
        have hd : Disjoint ((H \ M).neighborFinset v) (M.neighborFinset v) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          rw [mem_neighborFinset, sdiff_adj] at h1; rw [mem_neighborFinset] at h2
          exact h1.2 h2
        rw [← Finset.card_union_of_disjoint hd, hu]
      by_cases htop : H.degree v = α + β
      · have := hMcov v htop; omega
      · have := hdeg v; omega
    have hadd_M_left : ∀ a b : ℕ, HasABColoring (H \ M) a b → HasABColoring H (a + 1) b := by
      intro a b ⟨R', hR'le, hR'deg, hB'deg⟩
      refine ⟨R' ⊔ M, sup_le (le_trans hR'le sdiff_le) hMle, fun v => ?_, fun v => ?_⟩
      · have hsub : (R' ⊔ M).neighborFinset v ⊆ R'.neighborFinset v ∪ M.neighborFinset v := by
          intro w hw; simp only [Finset.mem_union, mem_neighborFinset, sup_adj] at hw ⊢; exact hw
        calc (R' ⊔ M).degree v = ((R' ⊔ M).neighborFinset v).card :=
                ((R' ⊔ M).card_neighborFinset_eq_degree v).symm
          _ ≤ (R'.neighborFinset v ∪ M.neighborFinset v).card := Finset.card_le_card hsub
          _ ≤ (R'.neighborFinset v).card + (M.neighborFinset v).card := Finset.card_union_le _ _
          _ = R'.degree v + M.degree v := by rw [R'.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree]
          _ ≤ a + 1 := Nat.add_le_add (hR'deg v) (hMdeg v)
      · have hsub : (H \ (R' ⊔ M)).neighborFinset v ⊆ ((H \ M) \ R').neighborFinset v := by
          intro w hw; simp only [mem_neighborFinset, sdiff_adj, sup_adj, not_or] at hw ⊢
          exact ⟨⟨hw.1, hw.2.2⟩, hw.2.1⟩
        calc (H \ (R' ⊔ M)).degree v = ((H \ (R' ⊔ M)).neighborFinset v).card :=
                ((H \ (R' ⊔ M)).card_neighborFinset_eq_degree v).symm
          _ ≤ (((H \ M) \ R').neighborFinset v).card := Finset.card_le_card hsub
          _ = ((H \ M) \ R').degree v := ((H \ M) \ R').card_neighborFinset_eq_degree v
          _ ≤ b := hB'deg v
    rcases Nat.even_or_odd α with ⟨p, hp⟩ | ⟨p, hp⟩
    · rcases Nat.even_or_odd β with ⟨q, hq⟩ | ⟨q, hq⟩
      ·
        have hcol := hasABColoring_even_even H p q (fun v => by have := hdeg v; omega)
        rw [show 2 * p = α by omega, show 2 * q = β by omega] at hcol
        exact hno hcol
      ·
        have hcol' := hasABColoring_even_even (H \ M) p q (fun v => by have := hHM_deg v; omega)
        have hcol'' := hadd_M_left (2 * q) (2 * p) ((hasABColoring_comm _ _ _).mp hcol')
        have hcol := (hasABColoring_comm H _ _).mp hcol''
        rw [show 2 * p = α by omega, show 2 * q + 1 = β by omega] at hcol
        exact hno hcol
    · rcases Nat.even_or_odd β with ⟨q, hq⟩ | ⟨q, hq⟩
      ·
        have hcol' := hasABColoring_even_even (H \ M) p q (fun v => by have := hHM_deg v; omega)
        have hcol := hadd_M_left (2 * p) (2 * q) hcol'
        rw [show 2 * p + 1 = α by omega, show 2 * q = β by omega] at hcol
        exact hno hcol
      ·
        have hα2 : 2 ≤ α := by
          by_contra hlt; push Not at hlt
          have h1 : α = 1 := by omega
          subst h1
          exact hno (hadd_M_left 0 β (hasABColoring_zero_left (fun v => by
            have hle := hHM_deg v; rw [Nat.add_sub_cancel_left] at hle; exact hle)))
        have hβ2 : 2 ≤ β := by
          by_contra hlt; push Not at hlt
          have h1 : β = 1 := by omega
          subst h1
          have hcol' := hasABColoring_zero_left (H := H \ M) (β := α) (fun v => by
            have hle := hHM_deg v; rw [Nat.add_sub_cancel] at hle; exact hle)
          exact hno ((hasABColoring_comm H α 1).mpr (hadd_M_left 0 α hcol'))
        have hodd_β : Odd β := ⟨q, hq⟩
        obtain ⟨S, T, Cs, hST, hCsub, _, hCdisj, hCcomp, hCdeg, hlov, hCpar⟩ :=
          lovasz_ab_factor_criterion_parity N H α β hα hβ hdeg hno
        set C_all := Cs.biUnion id
        have hCall_sub : C_all ⊆ Finset.univ \ (S ∪ T) := by
          intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨C, hC, hvC⟩; exact hCsub C hC hvC
        let pS : Finset (Fin N) → ℕ := fun C => (crossEdges M C S).card
        let pT : Finset (Fin N) → ℕ := fun C => (crossEdges M C T).card
        let eS : Finset (Fin N) → ℕ := fun C => (crossEdges H C S).card
        let eT : Finset (Fin N) → ℕ := fun C => (crossEdges H C T).card
        have hpS_le : ∀ C, pS C ≤ eS C := fun C => crossEdges_mono_graph hMle C S
        have hpT_le : ∀ C, pT C ≤ eT C := fun C => crossEdges_mono_graph hMle C T
        have hC_e_even : ∀ C ∈ Cs, Even (eS C + eT C) := by
          intro C hC
          have hsum := sum_deg_eq_crossEdges_C_S_T H hST (hCsub C hC) (hCcomp C hC)
          have hdeg_sum : ∑ v ∈ C, H.degree v = (α + β) * C.card := by
            rw [Finset.sum_congr rfl (fun v hv => hCdeg C hC v hv), Finset.sum_const, smul_eq_mul, mul_comm]
          have hself := crossEdges_self_even H C
          have hab_even : α + β = 2 * (p + q + 1) := by omega
          rcases hself with ⟨s, hs⟩
          dsimp only [eS, eT]
          rw [hdeg_sum, hab_even, mul_assoc] at hsum
          exact ⟨(p + q + 1) * C.card - s, by omega⟩
        have hC_p_par : ∀ C ∈ Cs, C.card % 2 = (pS C + pT C) % 2 := by
          intro C hC
          have hcompM : ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), M.Adj u w → w ∈ C :=
            fun u hu w hw hadj => hCcomp C hC u hu w hw (hMle hadj)
          have hsum := sum_deg_eq_crossEdges_C_S_T M hST (hCsub C hC) hcompM
          have hdeg_sum : ∑ v ∈ C, M.degree v = C.card := by
            rw [Finset.sum_congr rfl (fun v hv => hMcov v (hCdeg C hC v hv)), Finset.sum_const, smul_eq_mul, mul_one]
          rcases crossEdges_self_even M C with ⟨s, hs⟩
          dsimp only [pS, pT]
          omega
        let Cs_even := Cs.filter (fun C => Even C.card)
        let Cs_odd := Cs.filter (fun C => ¬ Even C.card)
        let Cs_me := Cs_even.filter (fun C => Odd (pS C))
        let Cs_kS := Cs_odd.filter (fun C => Odd (pS C))
        let Cs_kT := Cs_odd.filter (fun C => ¬ Odd (pS C))
        have hCs_split : Cs.card = Cs_even.card + Cs_odd.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hodd_split : Cs_odd.card = Cs_kS.card + Cs_kT.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hS_Cs_diff : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kS.card ≤
            ∑ C ∈ Cs, ((eS C : ℤ) - pS C) := by
          have h1 : ∀ C ∈ Cs, ((if Even C.card ∧ ¬ Odd (pS C) then 1 else 0 : ℤ) +
              (if ¬ Even C.card ∧ Odd (pS C) then 1 else 0 : ℤ)) ≤ (eS C : ℤ) - pS C := by
            intro C hC
            have hpar := hCpar C hC
            have hle := hpS_le C
            by_cases hEv : Even C.card
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
              · rw [if_pos ⟨hEv, hpO⟩, if_neg (by tauto)]
                rcases hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩
                rcases Nat.not_odd_iff_even.mp hpO with ⟨u, hu⟩
                dsimp only [eS, pS] at hle hu ⊢
                have hmul : β * C.card = 2 * (β * r) := by rw [hr]; ring
                omega
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_pos ⟨hEv, hpO⟩]
                rcases Nat.not_even_iff_odd.mp hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩; rcases hpO with ⟨u, hu⟩
                dsimp only [eS, pS] at hle hu ⊢
                have hmul : β * C.card = 2 * (2 * q * r + q + r) + 1 := by rw [hq, hr]; ring
                omega
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
          have hsum := Finset.sum_le_sum h1
          rw [Finset.sum_add_distrib] at hsum
          have heq1 : (∑ C ∈ Cs, (if Even C.card ∧ ¬ Odd (pS C) then (1 : ℤ) else 0)) =
              (Cs_even.card : ℤ) - Cs_me.card := by
            rw [Finset.sum_boole]
            have hcard : (Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C))).card + Cs_me.card = Cs_even.card := by
              have hfilt : Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C)) =
                  Cs_even.filter (fun C => ¬ Odd (pS C)) := by
                ext C; simp only [Cs_even, Finset.mem_filter]; tauto
              rw [hfilt, add_comm]
              exact Finset.card_filter_add_card_filter_not _
            omega
          have heq2 : (∑ C ∈ Cs, (if ¬ Even C.card ∧ Odd (pS C) then (1 : ℤ) else 0)) = (Cs_kS.card : ℤ) := by
            rw [Finset.sum_boole]
            have hfilt : Cs.filter (fun C => ¬ Even C.card ∧ Odd (pS C)) = Cs_kS := by
              ext C; simp only [Cs_kS, Cs_odd, Finset.mem_filter]; tauto
            rw [hfilt]
          linarith
        have hT_Cs_diff : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kT.card ≤
            ∑ C ∈ Cs, ((eT C : ℤ) - pT C) := by
          have h1 : ∀ C ∈ Cs, ((if Even C.card ∧ ¬ Odd (pS C) then 1 else 0 : ℤ) +
              (if ¬ Even C.card ∧ ¬ Odd (pS C) then 1 else 0 : ℤ)) ≤ (eT C : ℤ) - pT C := by
            intro C hC
            have hpar := hCpar C hC
            have heEv := hC_e_even C hC
            have hpP := hC_p_par C hC
            have hle := hpT_le C
            by_cases hEv : Even C.card
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
              · rw [if_pos ⟨hEv, hpO⟩, if_neg (by tauto)]
                rcases hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩; rcases heEv with ⟨w, hw⟩
                rcases Nat.not_odd_iff_even.mp hpO with ⟨u, hu⟩
                dsimp only [eS, eT, pS, pT] at hw hpP hle hu ⊢
                have hmul : β * C.card = 2 * (β * r) := by rw [hr]; ring
                omega
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
              · rw [if_neg (by tauto), if_pos ⟨hEv, hpO⟩]
                rcases Nat.not_even_iff_odd.mp hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩; rcases heEv with ⟨w, hw⟩
                rcases Nat.not_odd_iff_even.mp hpO with ⟨u, hu⟩
                dsimp only [eS, eT, pS, pT] at hw hpP hle hu ⊢
                have hmul : β * C.card = 2 * (2 * q * r + q + r) + 1 := by rw [hq, hr]; ring
                omega
          have hsum := Finset.sum_le_sum h1
          rw [Finset.sum_add_distrib] at hsum
          have heq1 : (∑ C ∈ Cs, (if Even C.card ∧ ¬ Odd (pS C) then (1 : ℤ) else 0)) =
              (Cs_even.card : ℤ) - Cs_me.card := by
            rw [Finset.sum_boole]
            have hcard : (Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C))).card + Cs_me.card = Cs_even.card := by
              have hfilt : Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C)) =
                  Cs_even.filter (fun C => ¬ Odd (pS C)) := by
                ext C; simp only [Cs_even, Finset.mem_filter]; tauto
              rw [hfilt, add_comm]; exact Finset.card_filter_add_card_filter_not _
            omega
          have heq2 : (∑ C ∈ Cs, (if ¬ Even C.card ∧ ¬ Odd (pS C) then (1 : ℤ) else 0)) = (Cs_kT.card : ℤ) := by
            rw [Finset.sum_boole]
            have hfilt : Cs.filter (fun C => ¬ Even C.card ∧ ¬ Odd (pS C)) = Cs_kT := by
              ext C; simp only [Cs_kT, Cs_odd, Finset.mem_filter]; tauto
            rw [hfilt]
          linarith
        have hme_kS_le : Cs_me.card + Cs_kS.card ≤ ∑ C ∈ Cs, pS C := by
          have hdisj_mk : Disjoint Cs_me Cs_kS := Finset.disjoint_left.mpr (fun C h1 h2 => by
            simp only [Cs_me, Cs_kS, Cs_even, Cs_odd, Finset.mem_filter] at h1 h2; exact h2.1.2 h1.1.2)
          have hsub_mk : Cs_me ∪ Cs_kS ⊆ Cs := Finset.union_subset
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          calc Cs_me.card + Cs_kS.card = (Cs_me ∪ Cs_kS).card := (Finset.card_union_of_disjoint hdisj_mk).symm
            _ = ∑ _C ∈ Cs_me ∪ Cs_kS, 1 := by simp
            _ ≤ ∑ C ∈ Cs_me ∪ Cs_kS, pS C := Finset.sum_le_sum (fun C hC => by
                rcases Finset.mem_union.mp hC with h1 | h2
                · rcases (Finset.mem_filter.mp h1).2 with ⟨u, hu⟩; omega
                · rcases (Finset.mem_filter.mp h2).2 with ⟨u, hu⟩; omega)
            _ ≤ ∑ C ∈ Cs, pS C := Finset.sum_le_sum_of_subset hsub_mk
        have hme_kT_le : Cs_me.card + Cs_kT.card ≤ ∑ C ∈ Cs, pT C := by
          have hdisj_mk : Disjoint Cs_me Cs_kT := Finset.disjoint_left.mpr (fun C h1 h2 => by
            simp only [Cs_me, Cs_kT, Cs_even, Cs_odd, Finset.mem_filter] at h1 h2; exact h2.1.2 h1.1.2)
          have hsub_mk : Cs_me ∪ Cs_kT ⊆ Cs := Finset.union_subset
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          calc Cs_me.card + Cs_kT.card = (Cs_me ∪ Cs_kT).card := (Finset.card_union_of_disjoint hdisj_mk).symm
            _ = ∑ _C ∈ Cs_me ∪ Cs_kT, 1 := by simp
            _ ≤ ∑ C ∈ Cs_me ∪ Cs_kT, pT C := Finset.sum_le_sum (fun C hC => by
                have hCmem : C ∈ Cs := hsub_mk hC
                have hpP := hC_p_par C hCmem
                rcases Finset.mem_union.mp hC with h1 | h2
                · have hEv := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                  have hpO := (Finset.mem_filter.mp h1).2
                  rcases hEv with ⟨r, hr⟩; rcases hpO with ⟨u, hu⟩; omega
                · have hOd := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
                  have hpEv := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp h2).2
                  rcases hOd with ⟨r, hr⟩; rcases hpEv with ⟨u, hu⟩; omega)
            _ ≤ ∑ C ∈ Cs, pT C := Finset.sum_le_sum_of_subset hsub_mk
        have hvert_bd : ∀ (v : Fin N) (B : Finset (Fin N)),
            (B.filter (H.Adj v)).card ≤ (α + β - 1) + (B.filter (M.Adj v)).card := by
          intro v B
          by_cases hM1 : 1 ≤ (B.filter (M.Adj v)).card
          · have hle : (B.filter (H.Adj v)).card ≤ H.degree v := by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2)
            have := hdeg v; omega
          · by_cases htop : H.degree v = α + β
            · have hMv1 := hMcov v htop
              rw [← M.card_neighborFinset_eq_degree] at hMv1
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset v).card)
              have hwM : M.Adj v w := (mem_neighborFinset ..).mp hw
              have hwNotB : w ∉ B := fun hwB => by
                have : 1 ≤ (B.filter (M.Adj v)).card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwB, hwM⟩⟩
                omega
              have hsub : B.filter (H.Adj v) ⊆ (H.neighborFinset v).erase w := by
                intro u hu; rw [Finset.mem_erase, mem_neighborFinset]
                exact ⟨fun heq => hwNotB (heq ▸ (Finset.mem_filter.mp hu).1), (Finset.mem_filter.mp hu).2⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr (hMle hwM)),
                  H.card_neighborFinset_eq_degree] at hle
              omega
            · have hle : (B.filter (H.Adj v)).card ≤ H.degree v := by
                rw [← H.card_neighborFinset_eq_degree]
                exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2)
              have := hdeg v; omega
        have heS_sum : ∑ C ∈ Cs, eS C = (crossEdges H S C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left H Cs hCdisj S]
        have hpS_sum : ∑ C ∈ Cs, pS C = (crossEdges M S C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left M Cs hCdisj S]
        have heT_sum : ∑ C ∈ Cs, eT C = (crossEdges H T C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left H Cs hCdisj T]
        have hpT_sum : ∑ C ∈ Cs, pT C = (crossEdges M T C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left M Cs hCdisj T]
        have hdisj_Call_T : Disjoint C_all T := Finset.disjoint_left.mpr (fun v hvC hvT =>
          (Finset.mem_sdiff.mp (hCall_sub hvC)).2 (Finset.mem_union_right _ hvT))
        have hdisj_Call_S : Disjoint C_all S := Finset.disjoint_left.mpr (fun v hvC hvS =>
          (Finset.mem_sdiff.mp (hCall_sub hvC)).2 (Finset.mem_union_left _ hvS))
        have hS_side : ((crossEdges H S C_all).card : ℤ) + (crossEdges H S T).card -
            ((crossEdges M S C_all).card + (crossEdges M S T).card) ≤
            ((α + β - 1 : ℕ) : ℤ) * S.card := by
          have hH := crossEdges_union_right H S C_all T hdisj_Call_T
          have hM := crossEdges_union_right M S C_all T hdisj_Call_T
          have hHs := card_crossEdges_eq_sum H S (C_all ∪ T)
          have hMs := card_crossEdges_eq_sum M S (C_all ∪ T)
          have hsum : ∑ v ∈ S, ((C_all ∪ T).filter (H.Adj v)).card ≤
              ∑ v ∈ S, ((α + β - 1) + ((C_all ∪ T).filter (M.Adj v)).card) :=
            Finset.sum_le_sum (fun v _ => hvert_bd v (C_all ∪ T))
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
          have hH' : (crossEdges H S C_all).card + (crossEdges H S T).card =
              ∑ v ∈ S, ((C_all ∪ T).filter (H.Adj v)).card := hH.symm.trans hHs
          have hM' : (crossEdges M S C_all).card + (crossEdges M S T).card =
              ∑ v ∈ S, ((C_all ∪ T).filter (M.Adj v)).card := hM.symm.trans hMs
          omega
        have hMpS_le_S : (crossEdges M S C_all).card + (crossEdges M S T).card ≤ S.card := by
          rw [← crossEdges_union_right M S C_all T hdisj_Call_T, card_crossEdges_eq_sum]
          calc ∑ v ∈ S, ((C_all ∪ T).filter (M.Adj v)).card
              ≤ ∑ v ∈ S, M.degree v := Finset.sum_le_sum (fun v _ => by
                rw [← M.card_neighborFinset_eq_degree]
                exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2))
            _ ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
            _ = S.card := by simp
        let T₁ := T.filter (fun t => H.degree t ≤ β)
        let T₂ := T.filter (fun t => ¬ H.degree t ≤ β)
        have hT_disj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr (fun t h1 h2 =>
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
        have hT_union : T = T₁ ∪ T₂ := by
          ext t; simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]; tauto
        let D₁ : ℕ := ∑ t ∈ T₁, H.degree t
        let pT₁ : ℕ := ∑ t ∈ T₁, ((C_all ∪ S).filter (M.Adj t)).card
        have hpT₁_le_D₁ : pT₁ ≤ D₁ := Finset.sum_le_sum (fun t _ => by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (hMle (Finset.mem_filter.mp hw).2)))
        have hMpT_le : (crossEdges M T C_all).card + (crossEdges M S T).card ≤ T₂.card + pT₁ := by
          have hM' : (crossEdges M T C_all).card + (crossEdges M S T).card =
              pT₁ + ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card := by
            rw [crossEdges_symm M S T, ← crossEdges_union_right M T C_all S hdisj_Call_S,
                card_crossEdges_eq_sum, hT_union, Finset.sum_union hT_disj]
          have h2 : ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card ≤ T₂.card := by
            calc ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card
                ≤ ∑ t ∈ T₂, M.degree t := Finset.sum_le_sum (fun t _ => by
                  rw [← M.card_neighborFinset_eq_degree]
                  exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2))
              _ ≤ ∑ _t ∈ T₂, 1 := Finset.sum_le_sum (fun t _ => hMdeg t)
              _ = T₂.card := by simp
          omega
        have hT_side : ((crossEdges H T C_all).card : ℤ) + (crossEdges H S T).card -
            ((crossEdges M T C_all).card + (crossEdges M S T).card) ≤
            ((α + β - 1 : ℕ) : ℤ) * T₂.card + D₁ - pT₁ := by
          have hH' : (crossEdges H T C_all).card + (crossEdges H S T).card =
              (∑ t ∈ T₁, ((C_all ∪ S).filter (H.Adj t)).card) +
              (∑ t ∈ T₂, ((C_all ∪ S).filter (H.Adj t)).card) := by
            rw [crossEdges_symm H S T, ← crossEdges_union_right H T C_all S hdisj_Call_S,
                card_crossEdges_eq_sum, hT_union, Finset.sum_union hT_disj]
          have hM' : (crossEdges M T C_all).card + (crossEdges M S T).card =
              pT₁ + (∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card) := by
            rw [crossEdges_symm M S T, ← crossEdges_union_right M T C_all S hdisj_Call_S,
                card_crossEdges_eq_sum, hT_union, Finset.sum_union hT_disj]
          have h1 : ∑ t ∈ T₁, ((C_all ∪ S).filter (H.Adj t)).card ≤ D₁ :=
            Finset.sum_le_sum (fun t _ => by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2))
          have h2 : ∑ t ∈ T₂, ((C_all ∪ S).filter (H.Adj t)).card ≤
              (α + β - 1) * T₂.card + ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card := by
            calc ∑ t ∈ T₂, ((C_all ∪ S).filter (H.Adj t)).card
                ≤ ∑ t ∈ T₂, ((α + β - 1) + ((C_all ∪ S).filter (M.Adj t)).card) :=
                  Finset.sum_le_sum (fun t _ => hvert_bd t (C_all ∪ S))
              _ = (α + β - 1) * T₂.card + ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        have hlov_eq : lovaszA H α β S T =
            (α : ℤ) * S.card + (β : ℤ) * T₂.card + D₁ - (crossEdges H S T).card := by
          unfold lovaszA
          rw [hT_union, Finset.sum_union hT_disj]
          have h1 : ∑ t ∈ T₁, (min (H.degree t) β : ℤ) = (D₁ : ℤ) := by
            dsimp only [D₁]; push_cast
            exact Finset.sum_congr rfl (fun t ht => by
              exact_mod_cast min_eq_left (Finset.mem_filter.mp ht).2)
          have h2 : ∑ t ∈ T₂, (min (H.degree t) β : ℤ) = (β : ℤ) * T₂.card := by
            rw [Finset.sum_congr rfl (fun t ht => show (min (H.degree t) β : ℤ) = β from by
                  have hlt := (Finset.mem_filter.mp ht).2
                  exact_mod_cast min_eq_right (by omega : β ≤ H.degree t)),
                Finset.sum_const, nsmul_eq_mul, mul_comm]
          linarith
        have hS_sum_Z : ∑ C ∈ Cs, ((eS C : ℤ) - pS C) =
            ((crossEdges H S C_all).card : ℤ) - (crossEdges M S C_all).card := by
          rw [Finset.sum_sub_distrib]; norm_cast; rw [heS_sum, hpS_sum]
        have hT_sum_Z : ∑ C ∈ Cs, ((eT C : ℤ) - pT C) =
            ((crossEdges H T C_all).card : ℤ) - (crossEdges M T C_all).card := by
          rw [Finset.sum_sub_distrib]; norm_cast; rw [heT_sum, hpT_sum]
        have hα1_eq : ((α + β - 1 : ℕ) : ℤ) = (α : ℤ) + β - 1 := by omega
        rw [hα1_eq] at hS_side hT_side
        have hcomb_S : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kS.card + (crossEdges H S T).card -
            (crossEdges M S T).card ≤ ((α : ℤ) + β - 1) * S.card := by linarith
        have hcomb_T : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kT.card + (crossEdges H S T).card -
            (crossEdges M S T).card ≤ ((α : ℤ) + β - 1) * T₂.card + D₁ - pT₁ := by linarith
        have hmeS_Z : (Cs_me.card : ℤ) + Cs_kS.card + (crossEdges M S T).card ≤ S.card := by
          have : Cs_me.card + Cs_kS.card + (crossEdges M S T).card ≤ S.card := by omega
          exact_mod_cast this
        have hmeT_Z : (Cs_me.card : ℤ) + Cs_kT.card + (crossEdges M S T).card ≤ T₂.card + pT₁ := by
          have : Cs_me.card + Cs_kT.card + (crossEdges M S T).card ≤ T₂.card + pT₁ := by omega
          exact_mod_cast this
        have hpD_Z : (pT₁ : ℤ) ≤ D₁ := by exact_mod_cast hpT₁_le_D₁
        have hCs_Z : (Cs.card : ℤ) = (Cs_even.card : ℤ) + Cs_kS.card + Cs_kT.card := by omega
        have hαm_nn : (0 : ℤ) ≤ (α : ℤ) - 1 := by omega
        have hβm_nn : (0 : ℤ) ≤ (β : ℤ) - 1 := by omega
        have hm1 := mul_le_mul_of_nonneg_left hcomb_S hαm_nn
        have hm2 := mul_le_mul_of_nonneg_left hcomb_T hβm_nn
        have hm3 := mul_le_mul_of_nonneg_left hmeS_Z hβm_nn
        have hm4 := mul_le_mul_of_nonneg_left hmeT_Z hαm_nn
        have hm5 := mul_le_mul_of_nonneg_left hpD_Z hαm_nn
        have hm6 : ((α : ℤ) + β - 2) * (lovaszA H α β S T + 1) ≤ ((α : ℤ) + β - 2) * Cs.card :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [hlov_eq, hCs_Z] at hm6
        have hpos_ab : (0 : ℤ) < (α : ℤ) + β - 2 := by omega
        have hpT1_nn : (0 : ℤ) ≤ pT₁ := Nat.cast_nonneg pT₁
        have hm7 : (0 : ℤ) ≤ ((β : ℤ) - 1) * pT₁ := mul_nonneg hβm_nn hpT1_nn
        ring_nf at hm1 hm2 hm3 hm4 hm5 hm6 hm7
        linarith
theorem exists_unmatched_maxDeg_of_not_hasABColoring {N d α β : ℕ} {G : SimpleGraph (Fin N)}
    (hsum : α + β = d)
    (hdeg : ∀ v : Fin N, G.degree v ≤ d)
    (hnot : ¬ HasABColoring G α β) :
    ∃ v₀ : Fin N, G.degree v₀ = d ∧ matchingNum (deleteVertexEdges G v₀) = matchingNum G := by
  subst d
  cases α with
  | zero => exact (hnot (hasABColoring_zero_left (by simpa using hdeg))).elim
  | succ α =>
    cases β with
    | zero => exact (hnot (hasABColoring_zero_right (by simpa using hdeg))).elim
    | succ β => exact exists_maxDeg_nu_eq_of_not_hasABColoring (by omega) (by omega) hdeg hnot
theorem simultaneous_nu_tauAB_peel {N : ℕ} (H : SimpleGraph (Fin N)) (K : ℕ)
    (α β : ℕ → ℕ) (hsum : ∀ h ∈ Finset.Icc 2 K, α h + β h = h - 1) :
    matchingNum H + ∑ h ∈ Finset.Icc 2 K, tauAB H (α h) (β h) ≤ H.edgeSet.ncard := by
  suffices hgen : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = m →
      matchingNum G + ∑ h ∈ Finset.Icc 2 K, tauAB G (α h) (β h) ≤ G.edgeSet.ncard from
    hgen H.edgeSet.ncard H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hGm
    by_cases hG0 : G.edgeSet.ncard = 0
    · have hGbot : G = ⊥ := by
        ext x y; simp only [bot_adj, iff_false]
        intro hadj
        have hpos : 0 < G.edgeSet.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(x, y), hadj⟩
        omega
      subst hGbot
      have hnu0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
        obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have : M = ⊥ := le_bot_iff.mp hMle
        subst this; simp at hMc; omega
      have hsum0 : ∑ h ∈ Finset.Icc 2 K, tauAB (⊥ : SimpleGraph (Fin N)) (α h) (β h) = 0 :=
        Finset.sum_eq_zero (fun h _ => tauAB_eq_zero_of_hasABColoring
          ⟨⊥, bot_le, fun v => by simp, fun v => by
            have h0 : ((⊥ : SimpleGraph (Fin N)) \ ⊥).degree v = 0 := by
              rw [← ((⊥ : SimpleGraph (Fin N)) \ ⊥).card_neighborFinset_eq_degree, Finset.card_eq_zero,
                  Finset.eq_empty_iff_forall_notMem]
              intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1
            omega⟩)
      omega
    ·
      have hNpos : (Finset.univ : Finset (Fin N)).Nonempty := by
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hG0
        induction e using Sym2.ind with | _ x y => exact ⟨x, Finset.mem_univ x⟩
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) hNpos
      set d := G.degree v₀
      have hd_le : ∀ v : Fin N, G.degree v ≤ d := fun v => hv₀_max v (Finset.mem_univ v)
      have hd_pos : 1 ≤ d := by
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hG0
        induction e using Sym2.ind with
        | _ x y =>
          have h1 : 1 ≤ G.degree x := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr he⟩
          have := hd_le x; omega
      have hhi_zero : ∀ h ∈ Finset.Icc 2 K, d + 2 ≤ h → tauAB G (α h) (β h) = 0 := fun h hh hge => by
        have hs := hsum h hh
        exact tauAB_eq_zero_of_hasABColoring (hasABColoring_of_deg_lt_add (fun v => by have := hd_le v; omega))
      have hsplit_sum : ∀ (v : Fin N) (c : ℕ),
          (∀ h ∈ Finset.Icc 2 K, c < h → tauAB G (α h) (β h) = 0) →
          ∑ h ∈ Finset.Icc 2 K, tauAB G (α h) (β h) ≤
            (∑ h ∈ Finset.Icc 2 K, tauAB (deleteVertexEdges G v) (α h) (β h)) + (c - 1) := by
        intro v c hzero
        calc ∑ h ∈ Finset.Icc 2 K, tauAB G (α h) (β h)
            ≤ ∑ h ∈ Finset.Icc 2 K, (tauAB (deleteVertexEdges G v) (α h) (β h) + if h ≤ c then 1 else 0) := by
              refine Finset.sum_le_sum (fun h hh => ?_)
              by_cases hle : h ≤ c
              · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (α h) (β h)
              · rw [if_neg hle, add_zero, hzero h hh (by omega)]; exact Nat.zero_le _
          _ = (∑ h ∈ Finset.Icc 2 K, tauAB (deleteVertexEdges G v) (α h) (β h)) +
              ((Finset.Icc 2 K).filter (fun h => h ≤ c)).card := by
              rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
          _ ≤ (∑ h ∈ Finset.Icc 2 K, tauAB (deleteVertexEdges G v) (α h) (β h)) + (c - 1) := by
              refine Nat.add_le_add_left ?_ _
              have hsub : (Finset.Icc 2 K).filter (fun h => h ≤ c) ⊆ Finset.Icc 2 c := fun h hh => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; exact ⟨hh.1.1, hh.2⟩
              calc ((Finset.Icc 2 K).filter (fun h => h ≤ c)).card
                  ≤ (Finset.Icc 2 c).card := Finset.card_le_card hsub
                _ = c - 1 := by rw [Nat.card_Icc]; omega
      by_cases htop0 : K < d + 1 ∨ tauAB G (α (d + 1)) (β (d + 1)) = 0
      · have hzero_d : ∀ h ∈ Finset.Icc 2 K, d < h → tauAB G (α h) (β h) = 0 := fun h hh hgt => by
          by_cases heq : h = d + 1
          · subst heq
            rcases htop0 with hlt | hz
            · have := (Finset.mem_Icc.mp hh).2; omega
            · exact hz
          · exact hhi_zero h hh (by omega)
        have hstep := hsplit_sum v₀ d hzero_d
        have hnu := matchingNum_le_deleteVertexEdges_succ G v₀
        have hedge := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
        have hih := ih (deleteVertexEdges G v₀).edgeSet.ncard (by omega) (deleteVertexEdges G v₀) rfl
        omega
      ·
        push Not at htop0
        have hmem_d1 : d + 1 ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨by omega, htop0.1⟩
        have hsum_d1 : α (d + 1) + β (d + 1) = d := by
          have := hsum (d + 1) hmem_d1; omega
        have hnoCol : ¬ HasABColoring G (α (d + 1)) (β (d + 1)) := fun hcol =>
          htop0.2 (tauAB_eq_zero_of_hasABColoring hcol)
        obtain ⟨v, hdv, hnu_eq⟩ :=
          exists_unmatched_maxDeg_of_not_hasABColoring hsum_d1 hd_le hnoCol
        have hstep := hsplit_sum v (d + 1) (fun h hh hgt => hhi_zero h hh (by omega))
        have hedge := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        have hih := ih (deleteVertexEdges G v).edgeSet.ncard (by omega) (deleteVertexEdges G v) rfl
        omega
theorem greedy_maxDeg_peel {N : ℕ} (H : SimpleGraph (Fin N)) (q : ℕ) (hq : q ≤ N) :
    ∃ (U : Finset (Fin N)) (ds : List ℕ),
      U.card = q ∧
      ds.length = q ∧
      H.edgeSet.ncard = ds.sum + (deleteVertsEdges H U).edgeSet.ncard ∧
      (∀ d ∈ ds, ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ d) ∧
      (∀ h : ℕ, 2 ≤ h →
        tauAB H 0 (h - 1) ≤ ds.countP (fun d => h ≤ d) + tauAB (deleteVertsEdges H U) 0 (h - 1)) := by
  induction q generalizing H with
  | zero =>
    have hdel0 := deleteVertsEdges_empty H
    refine ⟨∅, [], by simp, by simp, by rw [hdel0]; simp, ?_, ?_⟩
    · intro d hd; cases hd
    · intro h _; rw [hdel0]; simp
  | succ q ih =>
    obtain ⟨U', ds', hU'card, hds'len, hU'edge, hU'deg, hU'tau⟩ := ih H (by omega)
    set H' := deleteVertsEdges H U'
    have hrem_ne : (Finset.univ \ U').Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U'), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image (Finset.univ \ U') (fun w => H'.degree w) hrem_ne
    have hu_notU' : u ∉ U' := (Finset.mem_sdiff.mp hu_mem).2
    have hu_ge_all : ∀ w : Fin N, H'.degree w ≤ H'.degree u := fun w => by
      by_cases hw : w ∈ U'
      · have h0 : H'.degree w = 0 := by
          rw [← H'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; rw [mem_neighborFinset] at hz; exact hz.2.1 hw
        omega
      · exact hu_max w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
    have hdel_eq : deleteVertsEdges H (insert u U') = deleteVertexEdges H' u := by
      ext x y
      simp only [H', deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]
      tauto
    have hedge_u := edgeSet_ncard_eq_degree_add_deleteVertexEdges H' u
    refine ⟨insert u U', H'.degree u :: ds',
      by rw [Finset.card_insert_of_notMem hu_notU', hU'card],
      by simp [hds'len],
      by rw [hdel_eq, List.sum_cons]; omega,
      ?_, ?_⟩
    · intro d hd w
      have hw_le : (deleteVertsEdges H (insert u U')).degree w ≤ H'.degree w := by
        rw [hdel_eq]
        rw [← (deleteVertexEdges H' u).card_neighborFinset_eq_degree, ← H'.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun z hz => by
          rw [mem_neighborFinset] at hz ⊢; exact hz.1)
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact le_trans hw_le (hu_ge_all w)
      · exact le_trans hw_le (hU'deg d hd' w)
    · intro h hh
      rw [List.countP_cons, hdel_eq]
      by_cases hhu : h ≤ H'.degree u
      · simp only [decide_eq_true hhu, ↓reduceIte]
        have hstep := tauAB_le_deleteVertexEdges_succ H' u 0 (h - 1)
        have hprev := hU'tau h hh
        omega
      · simp only [decide_eq_false hhu, Bool.false_eq_true, ↓reduceIte]
        have h0 : tauAB H' 0 (h - 1) = 0 :=
          tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_left (fun w => by have := hu_ge_all w; omega))
        have hprev := hU'tau h hh
        omega
lemma matchingNum_add_tauK_one_le_edges {N : ℕ} (H : SimpleGraph (Fin N)) :
    matchingNum H + tauK H 1 ≤ H.edgeSet.ncard := by
  have bound := simultaneous_nu_tauAB_peel H 2 (fun _ => 1) (fun _ => 0)
    (fun h hh => by have := Finset.mem_Icc.mp hh; omega)
  simpa only [Finset.Icc_self, Finset.sum_singleton, tauK] using bound
end Erdos561
end Mod60
section Mod61
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
lemma layerW_one_le_lenFam (F : Finset (List ℕ × List ℕ)) :
    layerW F 1 ≤ lenFam F := by
  calc layerW F 1 ≤ (Finset.Icc 2 (lenFam F + 1)).card := Finset.card_filter_le ..
    _ = lenFam F := by rw [Nat.card_Icc]; omega
lemma exists_tauAB_ge_layerW {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ α β : ℕ, α + β = h - 1 ∧ layerW F h ≤ tauAB G α β := by
  by_cases hne : F.Nonempty
  · rw [layerW_eq_sup_singleton hF h (by omega)]
    obtain ⟨p, hpF, hpmax⟩ := Finset.exists_mem_eq_sup F hne (fun q => layerW {q} h)
    rw [hpmax]
    by_cases h0 : layerW {p} h = 0
    · exact ⟨h - 1, 0, by omega, by omega⟩
    · have hp1 := (hF p hpF).1
      have hp2 := (hF p hpF).2
      obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
        layerW_singleton_achieved hp1 hp2 (h := h) (by omega) (Nat.pos_of_ne_zero h0)
      have htau := tauAB_ge_of_arrows (hG p hpF) hu1 hv1 hAu hBv
      exact ⟨u - 1, v - 1, by omega, by rw [hWeq]; exact htau⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨h - 1, 0, by omega, ?_⟩
    simp [layerW, lenFam]
noncomputable def layerT {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : ℕ :=
  (Finset.Icc 0 k).sup (fun α => tauAB G α (k - α))
lemma exists_tauAB_eq_layerT {N : ℕ} (H : SimpleGraph (Fin N)) (k : ℕ) :
    ∃ a b, a + b = k ∧ tauAB H a b = layerT H k := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 k)
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ (fun j => tauAB H j (k - j))
  exact ⟨a, k - a, Nat.add_sub_of_le (Finset.mem_Icc.mp ha).2, he.symm⟩
lemma layerW_succ_le_layerT {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (k : ℕ) (hk : 1 ≤ k) :
    layerW F (k + 1) ≤ layerT G k := by
  obtain ⟨α', β', hsum, hle⟩ := exists_tauAB_ge_layerW hF hG (h := k + 1) (by omega)
  have hβ' : β' = k - α' := by omega
  subst hβ'
  have hmem : α' ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  exact le_trans hle (Finset.le_sup (f := fun α => tauAB G α (k - α)) hmem)
private lemma sum_succ_Icc (f : ℕ → ℕ) (D : ℕ) :
    ∑ h ∈ Finset.Icc 2 (D + 1), f h = ∑ k ∈ Finset.Icc 1 D, f (k + 1) := by
  simpa only [Finset.Ico_add_one_right_eq_Icc] using (Finset.sum_Ico_add' f 1 (D + 1) 1).symm
theorem universal_tau_layer_le_edges {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) :
    matchingNum G + ∑ k ∈ Finset.Icc 1 D, layerT G k ≤ G.edgeSet.ncard := by
  choose a b hab hτ using exists_tauAB_eq_layerT G
  have bound := simultaneous_nu_tauAB_peel G (D + 1) (fun h => a (h - 1))
    (fun h => b (h - 1)) (fun h _ => hab (h - 1))
  simpa only [sum_succ_Icc, Nat.add_sub_cancel, hτ] using bound
theorem arrowsFam_nu_add_sum_layerW_le_edges {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F) (K : ℕ) :
    matchingNum G + ∑ h ∈ Finset.Icc 2 K, layerW F h ≤ G.edgeSet.ncard := by
  cases K with
  | zero => simpa using universal_tau_layer_le_edges G 0
  | succ D =>
    rw [sum_succ_Icc]
    exact (Nat.add_le_add_left (Finset.sum_le_sum
      (fun k hk => layerW_succ_le_layerT hF hG k (Finset.mem_Icc.mp hk).1)) _).trans
        (universal_tau_layer_le_edges G D)
end Erdos561
end Mod61
section Mod62
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def excessSum (a : List ℕ) : ℕ :=
  ∑ i : Fin a.length, (a[i] - 1)
lemma mul_countGe_le_excessSum {a' : List ℕ} (_ha' : IsValidSeq a') {U : ℕ} (hU2 : 2 ≤ U) :
    (U - 1) * countGe a' U ≤ excessSum a' := by
  unfold excessSum
  rw [countGe_eq_card_fin]
  set S := Finset.univ.filter (fun i : Fin a'.length => U ≤ a'[i])
  calc (U - 1) * S.card = ∑ _i ∈ S, (U - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, (a'[i] - 1) := Finset.sum_le_sum (fun i hi => by
        have := (Finset.mem_filter.mp hi).2; omega)
    _ ≤ ∑ i : Fin a'.length, (a'[i] - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
noncomputable def bdryEdgeCount {N : ℕ} (H : SimpleGraph (Fin N)) (K : Finset (Fin N)) : ℕ :=
  (H.edgeFinset.filter (fun e => ∃ v ∈ K, v ∈ e)).card
theorem greedy_peel_deg_ge_exact {N : ℕ} (H : SimpleGraph (Fin N)) {d_min : ℕ} (hd : 1 ≤ d_min) (p : ℕ) :
    ∃ U : Finset (Fin N),
      U.card ≤ p ∧
      (∀ u ∈ U, d_min ≤ H.degree u) ∧
      d_min * U.card + (deleteVertsEdges H U).edgeSet.ncard ≤ H.edgeSet.ncard ∧
      (U.card = p ∨ ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ d_min - 1) := by
  induction p generalizing H with
  | zero => exact ⟨∅, le_rfl, fun _ h => by simp at h, by simp [deleteVertsEdges_empty], Or.inl rfl⟩
  | succ p ih =>
    by_cases hex : ∃ v : Fin N, d_min ≤ H.degree v
    · obtain ⟨v, hv⟩ := hex
      have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
      obtain ⟨U', hU'c, hU'pos, hU'e, hU'end⟩ := ih (deleteVertexEdges H v)
      have hv_not : v ∉ U' := fun hvU => by
        have hpos := hU'pos v hvU
        have h0 : (deleteVertexEdges H v).degree v = 0 := by
          rw [← (deleteVertexEdges H v).card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 rfl
        omega
      refine ⟨insert v U', ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hv_not]; omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · omega
        · exact le_trans (hU'pos u hu') (degree_le_of_le (deleteVertexEdges_le H v))
      · rw [Finset.card_insert_of_notMem hv_not, deleteVertsEdges_insert_left]
        have hmul : d_min * (U'.card + 1) = d_min * U'.card + d_min := by rw [Nat.mul_add, mul_one]
        omega
      · rw [Finset.card_insert_of_notMem hv_not, deleteVertsEdges_insert_left]
        rcases hU'end with hcard | hdeg
        · exact Or.inl (by omega)
        · exact Or.inr hdeg
    · push Not at hex
      exact ⟨∅, Nat.zero_le _, fun _ h => by simp at h, by simp [deleteVertsEdges_empty],
        Or.inr (fun v => by rw [deleteVertsEdges_empty]; have := hex v; omega)⟩
theorem greedy_peel_deg_ge {N : ℕ} (H : SimpleGraph (Fin N)) {d_min : ℕ} (hd : 1 ≤ d_min) (p : ℕ) :
    ∃ U : Finset (Fin N),
      U.card ≤ p ∧
      (∀ u ∈ U, 1 ≤ H.degree u) ∧
      d_min * U.card + (deleteVertsEdges H U).edgeSet.ncard ≤ H.edgeSet.ncard ∧
      (U.card = p ∨ ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ d_min - 1) := by
  obtain ⟨U, size, deg, edges, stop⟩ := greedy_peel_deg_ge_exact H hd p
  exact ⟨U, size, fun u hu => hd.trans (deg u hu), edges, stop⟩
lemma blue_starForest_le_starCover {N : ℕ} {B H₂ : SimpleGraph (Fin N)}
    {Ks₂ : Finset (Finset (Fin N))} {X U₂ : Finset (Fin N)} {b : List ℕ}
    (hb : IsValidSeq b)
    (hB_cov : ∀ x y, B.Adj x y →
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∨ y ∈ U₂ ∨ H₂.Adj x y)
    (c : (starForestL b).Copy B) :
    b.length ≤ (∑ K ∈ Ks₂, K.card / 2) + X.card + U₂.card + H₂.edgeSet.ncard := by
  let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
  let I_U := (Finset.univ \ I_X).filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U₂)
  let I_K := (Finset.univ \ (I_X ∪ I_U)).filter (fun i : Fin b.length =>
    ∃ l : Fin b[i], ∃ K ∈ Ks₂, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  let I_H := Finset.univ \ (I_X ∪ I_U ∪ I_K)
  have hIX : I_X.card ≤ X.card := by
    have hex : ∀ i : {i // i ∈ I_X}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ X := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_X} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_X.card = Fintype.card {i // i ∈ I_X} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ X.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIU : I_U.card ≤ U₂.card := by
    have hex : ∀ i : {i // i ∈ I_U}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ U₂ := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_U} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_U.card = Fintype.card {i // i ∈ I_U} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ U₂.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIK : I_K.card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
    let RK : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    have hsub : I_K ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
      intro i hi; obtain ⟨l, K, hK, hc0, hcl⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l,
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l), K, hK, hc0, hcl⟩
    have h2 := star_absorb_le_half_sum (R_K := RK) c (fun _ _ h => h.2)
    have h1 := Finset.card_le_card hsub
    have h3 : (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
      convert h2
    exact le_trans h1 h3
  have hIH : I_H.card ≤ H₂.edgeSet.ncard := by
    let f : Fin b.length → Sym2 (Fin N) := fun i =>
      let l₀ : Fin b[i] := ⟨0, isValidSeq_pos hb i⟩
      s(c ⟨i, 0⟩, c ⟨i, l₀.succ⟩)
    have hfinj : Function.Injective f := fun i₁ i₂ hEq => by
      dsimp only [f] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact congrArg Sigma.fst (c.injective h0)
      · exact congrArg Sigma.fst (c.injective h0)
    have hsub : I_H.image f ⊆ H₂.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [mem_edgeFinset]
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnotU : i ∉ I_U := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotK : i ∉ I_K := fun h => hnot (Finset.mem_union_right _ h)
      let l₀ : Fin b[i] := ⟨0, isValidSeq_pos hb i⟩
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l₀)
      rcases hB_cov _ _ hadj with hK | hxX | hyX | hxU | hyU | hH2
      · exfalso; exact hnotK (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_union.mp h).elim hnotX hnotU⟩, l₀, hK⟩)
      · exfalso; exact hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hxX⟩)
      · exfalso; exact hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hyX⟩)
      · exfalso; exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotX⟩, 0, hxU⟩)
      · exfalso; exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotX⟩, l₀.succ, hyU⟩)
      · exact hH2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj] at hle
    have heq : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
    omega
  have hcov : (Finset.univ : Finset (Fin b.length)) ⊆ I_X ∪ I_U ∪ I_K ∪ I_H := fun i hi => by
    by_cases h : i ∈ I_X ∪ I_U ∪ I_K
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  have hle := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le (I_X ∪ I_U ∪ I_K) I_H
  have hu2 := Finset.card_union_le (I_X ∪ I_U) I_K
  have hu3 := Finset.card_union_le I_X I_U
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega
set_option maxHeartbeats 400000 in
theorem red_Kstar_HR_edge_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {K_star : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let a' := a.drop W₁
    (excessSum a' + a'.length ≤ 2 * (K_star.card / 2) + H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard - bdryEdgeCount H_R K_star) := by
  intro W₁ a'
  let RK₁ : SimpleGraph (Fin N) :=
    { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
  let I₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hI₁_le : I₁.card ≤ W₁ := by
    dsimp only [I₁, W₁]; convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
  let I_rem := Finset.univ \ I₁
  have ha'_len : a'.length ≤ I_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₁)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change I_rem.card + I₁.card = a.length at h1
    rw [List.length_drop]; omega
  have hsort_idx_le : ∀ (j : Fin a'.length),
      ((I_rem.sort (· ≤ ·))[j.val]'(by rw [I_rem.length_sort]; omega)).val ≤ W₁ + j.val := by
    intro j; set L := I_rem.sort (· ≤ ·)
    have hLlen : L.length = I_rem.card := I_rem.length_sort (· ≤ ·)
    have hstrict : L.Pairwise (· < ·) := by
      have hP := I_rem.pairwise_sort (· ≤ ·); have hnd := I_rem.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hP ⊢
      intro p q hp hq hpq
      have hne : L[p] ≠ L[q] := fun hEq => by
        have hfin : (⟨p, hp⟩ : Fin L.length) = ⟨q, hq⟩ := List.nodup_iff_injective_getElem.mp hnd hEq
        exact Nat.ne_of_lt hpq (congrArg Fin.val hfin)
      exact lt_of_le_of_ne (hP p q hp hq hpq) hne
    have haux : ∀ (M : List (Fin a.length)), M.Pairwise (· < ·) →
        ∀ k (hk : k < M.length), (M[k]'hk).val + (M.length - 1 - k) ≤ a.length - 1 := by
      intro M; induction M with
      | nil => intro _ _ hk; simp at hk
      | cons x xs ih =>
        intro hP k hk; rw [List.pairwise_cons] at hP
        cases k with
        | zero =>
          cases xs with
          | nil => simp only [List.length_singleton, List.getElem_cons_zero]; have := x.isLt; omega
          | cons y ys =>
            have h1 := ih hP.2 0 (by simp); have hxy : x.val < y.val := hP.1 y (List.mem_cons_self ..)
            simp only [List.length_cons, List.getElem_cons_zero] at h1 ⊢; omega
        | succ k' =>
          have hk' : k' < xs.length := by simp at hk; omega
          have h1 := ih hP.2 k' hk'
          simp only [List.length_cons, List.getElem_cons_succ]; omega
    have hbd := haux L hstrict j.val (by omega)
    have ha'_eq : a'.length = a.length - W₁ := List.length_drop
    have hjlt := j.isLt
    dsimp only [L] at hbd hLlen; omega
  have hsum_rem_ge : excessSum a' + a'.length ≤ ∑ i ∈ I_rem, a[i] ∧
      excessSum a' + 2 * a'.length ≤ ∑ i ∈ I_rem, (1 + a[i]) := by
    set L := I_rem.sort (· ≤ ·); have hLlen : L.length = I_rem.card := I_rem.length_sort (· ≤ ·)
    have hnd := I_rem.sort_nodup (· ≤ ·)
    let g : Fin a'.length → Fin a.length := fun j => L[j.val]'(by omega)
    have hginj : Function.Injective g := fun j₁ j₂ hEq => by
      have hfin : (⟨j₁.val, by omega⟩ : Fin L.length) = ⟨j₂.val, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hnd hEq
      exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
    have hgmem : ∀ j : Fin a'.length, g j ∈ I_rem := fun j => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hdrop_len : a'.length = a.length - W₁ := List.length_drop
    have hget_le : ∀ j : Fin a'.length, a'[j] ≤ a[g j] := fun j => by
      have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
      have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
      change a'[j.val]'(j.isLt) ≤ a[g j]
      rw [ha'j]
      exact isValidSeq_antitone ha (show g j ≤ ⟨W₁ + j.val, hjW⟩ from Fin.mk_le_mk.mpr (hsort_idx_le j))
    have h1 : ∑ j : Fin a'.length, a'[j] = excessSum a' + a'.length := by
      unfold excessSum
      have hpos : ∀ j : Fin a'.length, 1 ≤ a'[j] := fun j => by
        have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
        have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
        change 1 ≤ a'[j.val]'(j.isLt); rw [ha'j]; exact isValidSeq_pos ha ⟨W₁ + j.val, hjW⟩
      calc ∑ j : Fin a'.length, a'[j] = ∑ j : Fin a'.length, ((a'[j] - 1) + 1) :=
            Finset.sum_congr rfl (fun j _ => by have := hpos j; omega)
        _ = (∑ j : Fin a'.length, (a'[j] - 1)) + ∑ _j : Fin a'.length, 1 := Finset.sum_add_distrib
        _ = excessSum a' + a'.length := by simp [excessSum]
    have hsum1 : ∑ j : Fin a'.length, a'[j] ≤ ∑ i ∈ I_rem, a[i] := by
      calc ∑ j : Fin a'.length, a'[j] ≤ ∑ j : Fin a'.length, a[g j] := Finset.sum_le_sum (fun j _ => hget_le j)
        _ = ∑ i ∈ Finset.univ.image g, a[i] := (Finset.sum_image (fun x _ y _ h => hginj h)).symm
        _ ≤ ∑ i ∈ I_rem, a[i] := Finset.sum_le_sum_of_subset (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact hgmem j)
    have hsum2 : ∑ i ∈ I_rem, (1 + a[i]) = I_rem.card + ∑ i ∈ I_rem, a[i] := by rw [Finset.sum_add_distrib]; simp
    omega
  let I_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_O := I_rem \ I_K
  let usedE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
  have hused_disj : (I_rem : Set (Fin a.length)).PairwiseDisjoint usedE := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨l1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨l2, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
  have hused_sub : I_rem.biUnion usedE ⊆ H_R.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
    exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
  have hused_card : ∀ i ∈ I_rem, (usedE i).card =
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card := by
    intro i _
    refine Finset.card_image_of_injOn (fun l1 _ l2 _ hEq => ?_)
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
    · exfalso; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm
  have hIO_all : ∀ i ∈ I_O, (usedE i).card = a[i] := by
    intro i hi; have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
    rw [hused_card i hi_rem]
    have hall : (Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with hK1 | ⟨hc0K, _⟩ | hHR
      · exfalso; exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, hK1⟩)
      · exact absurd hc0K hnotK
      · exact hHR
    rw [hall, Finset.card_univ, Fintype.card_fin]
  let V_in : Fin a.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => c ⟨i, l.succ⟩))
  have hV_disj : (I_K : Set (Fin a.length)).PairwiseDisjoint V_in := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
    have hfst : ∀ k, v ∈ V_in k → ∃ l : Fin (a[k] + 1), c ⟨k, l⟩ = v := fun k hvk => by
      rcases Finset.mem_insert.mp hvk with rfl | h2
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l1, h1⟩ := hfst i hv1; obtain ⟨l2, h2⟩ := hfst j hv2
    exact hij (congrArg Sigma.fst (c.injective (h1.trans h2.symm)))
  have hV_sub : I_K.biUnion V_in ⊆ K_star := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    have hi_rem := (Finset.mem_filter.mp hi).1
    rcases Finset.mem_insert.mp hvi with rfl | h2
    · exact (Finset.mem_filter.mp hi).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with hK1 | ⟨_, hclK⟩ | hHR
      · exfalso; exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, hK1⟩)
      · exact hclK
      · exact absurd hHR (Finset.mem_filter.mp hl).2
  have hV_card : ∀ i ∈ I_K, (V_in i).card = 1 + a[i] - (usedE i).card := by
    intro i hi; have hi_rem := (Finset.mem_filter.mp hi).1
    have hnotmem : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
        (fun l => c ⟨i, l.succ⟩) := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hfinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    dsimp only [V_in]
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hfinj, hused_card i hi_rem]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    simp only [Finset.card_univ, Fintype.card_fin] at hpart; omega
  have hIK_verts : ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) ≤ K_star.card := by
    calc ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) = ∑ i ∈ I_K, (V_in i).card := Finset.sum_congr rfl (fun i hi => (hV_card i hi).symm)
      _ = (I_K.biUnion V_in).card := (Finset.card_biUnion hV_disj).symm
      _ ≤ K_star.card := Finset.card_le_card hV_sub
  have heHR_ge : ∑ i ∈ I_rem, (usedE i).card ≤ H_R.edgeSet.ncard := by
    have h1 := Finset.card_biUnion hused_disj
    have h2 := Finset.card_le_card hused_sub
    have h3 : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_R.coe_edgeFinset]
    omega
  have hle1 : ∀ i ∈ I_K, (usedE i).card ≤ a[i] := fun i hi => by
    rw [hused_card i (Finset.mem_filter.mp hi).1]; exact le_trans (Finset.card_filter_le _ _) (by simp)
  constructor
  · have hpart_sum : ∑ i ∈ I_K, a[i] + ∑ i ∈ I_O, a[i] = ∑ i ∈ I_rem, a[i] := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    have hpart_used : ∑ i ∈ I_K, (usedE i).card + ∑ i ∈ I_O, (usedE i).card = ∑ i ∈ I_rem, (usedE i).card := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    have hIO_eq : ∑ i ∈ I_O, (usedE i).card = ∑ i ∈ I_O, a[i] := Finset.sum_congr rfl hIO_all
    have hIK_diff : ∑ i ∈ I_K, a[i] - ∑ i ∈ I_K, (usedE i).card ≤ 2 * (K_star.card / 2) := by
      by_cases hIK0 : I_K = ∅
      · simp [hIK0]
      · have hIK_pos : 1 ≤ I_K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIK0)
        have hsum_add : ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) + ∑ i ∈ I_K, (usedE i).card =
            I_K.card + ∑ i ∈ I_K, a[i] := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i ∈ I_K, (1 + a[i] - (usedE i).card + (usedE i).card)
              = ∑ i ∈ I_K, (1 + a[i]) := Finset.sum_congr rfl (fun i hi => by have := hle1 i hi; omega)
            _ = I_K.card + ∑ i ∈ I_K, a[i] := by rw [Finset.sum_add_distrib]; simp
        omega
    omega
  · intro hHR_deg
    have hIO_eq1 : ∀ i ∈ I_O, a[i] = 1 := fun i hi => by
      have hi_rem := (Finset.mem_sdiff.mp hi).1; have hpos := isValidSeq_pos ha i
      have hall := hIO_all i hi; rw [hused_card i hi_rem] at hall
      have hdeg_ge : a[i] ≤ H_R.degree (c ⟨i, 0⟩) := by
        rw [← H_R.card_neighborFinset_eq_degree]
        have hsub : ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
            (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩; rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hl).2
        have hfinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hfinj, hall] at hle
        exact hle
      have := hHR_deg (c ⟨i, 0⟩); omega
    let I_Ob := I_O.filter (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩ ∈ K_star)
    let I_Oo := I_O \ I_Ob
    have hV_both : (∑ i ∈ I_K, (1 + a[i] - (usedE i).card)) + I_Ob.card ≤ K_star.card := by
      let V_Ob : Finset (Fin N) := I_Ob.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩)
      have hdisj_KO : Disjoint (I_K.biUnion V_in) V_Ob := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨i, hiK, hvi⟩
        rcases Finset.mem_image.mp hv2 with ⟨j, hjOb, hEq⟩
        have hfst : ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = v := by
          rcases Finset.mem_insert.mp hvi with rfl | h2
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨l1, h1⟩ := hfst
        have hij : i = j := congrArg Sigma.fst (c.injective (h1.trans hEq.symm))
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hjOb).1).2 (hij ▸ hiK)
      have hsub : I_K.biUnion V_in ∪ V_Ob ⊆ K_star :=
        Finset.union_subset hV_sub (fun v hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
      have hVOb_card : V_Ob.card = I_Ob.card :=
        Finset.card_image_of_injective _ (fun i₁ i₂ h => congrArg Sigma.fst (c.injective h))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_KO, Finset.card_biUnion hV_disj, hVOb_card] at hle
      have hsum_eq : ∑ i ∈ I_K, (V_in i).card = ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) := Finset.sum_congr rfl hV_card
      omega
    have hbdry_ge : (∑ i ∈ I_K, (usedE i).card) + I_Ob.card ≤ bdryEdgeCount H_R K_star := by
      have hsub : (I_K ∪ I_Ob).biUnion usedE ⊆ H_R.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
        intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
        rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2, ?_⟩
        rcases Finset.mem_union.mp hi with hiK | hiOb
        · exact ⟨c ⟨i, 0⟩, (Finset.mem_filter.mp hiK).2, Sym2.mem_mk_left _ _⟩
        · have ha1 := hIO_eq1 i (Finset.mem_filter.mp hiOb).1
          have hl0 : l.succ = ⟨1, by have := isValidSeq_pos ha i; omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; have := l.isLt; omega)
          exact ⟨c ⟨i, l.succ⟩, hl0 ▸ (Finset.mem_filter.mp hiOb).2, Sym2.mem_mk_right _ _⟩
      have hdisj_sub : ((I_K ∪ I_Ob : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint usedE := fun i hi j hj hij =>
        hused_disj (by rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with h | h; exact (Finset.mem_filter.mp h).1; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
          (by rcases Finset.mem_union.mp (Finset.mem_coe.mp hj) with h | h; exact (Finset.mem_filter.mp h).1; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1) hij
      have hdisj_KO : Disjoint I_K I_Ob := Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj_sub, Finset.sum_union hdisj_KO] at hle
      have hOb_sum : ∑ i ∈ I_Ob, (usedE i).card = I_Ob.card := by
        calc ∑ i ∈ I_Ob, (usedE i).card = ∑ _i ∈ I_Ob, 1 := Finset.sum_congr rfl (fun i hi => by
              rw [hIO_all i (Finset.mem_filter.mp hi).1, hIO_eq1 i (Finset.mem_filter.mp hi).1])
          _ = I_Ob.card := by simp
      unfold bdryEdgeCount; omega
    have hout_le : I_Oo.card ≤ H_R.edgeSet.ncard - bdryEdgeCount H_R K_star := by
      have hsub : I_Oo.biUnion usedE ⊆ H_R.edgeFinset.filter (fun e => ¬ ∃ v ∈ K_star, v ∈ e) := by
        intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
        rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
        have hiO := (Finset.mem_sdiff.mp hi).1; have hi_rem := (Finset.mem_sdiff.mp hiO).1
        have hnotK0 : c ⟨i, 0⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp hiO).2 (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
        have ha1 := hIO_eq1 i hiO
        have hl0 : l.succ = ⟨1, by have := isValidSeq_pos ha i; omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; have := l.isLt; omega)
        have hnotK1 : c ⟨i, l.succ⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiO, hl0 ▸ h⟩)
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2, ?_⟩
        rintro ⟨v, hvK, hve⟩; rcases Sym2.mem_iff.mp hve with rfl | rfl; exact hnotK0 hvK; exact hnotK1 hvK
      have hdisj_sub : (I_Oo : Set (Fin a.length)).PairwiseDisjoint usedE := fun i hi j hj hij =>
        hused_disj (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1 hij
      have hle := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj_sub] at hle
      have hOo_sum : ∑ i ∈ I_Oo, (usedE i).card = I_Oo.card := by
        calc ∑ i ∈ I_Oo, (usedE i).card = ∑ _i ∈ I_Oo, 1 := Finset.sum_congr rfl (fun i hi => by
              rw [hIO_all i (Finset.mem_sdiff.mp hi).1, hIO_eq1 i (Finset.mem_sdiff.mp hi).1])
          _ = I_Oo.card := by simp
      have hpart := Finset.card_filter_add_card_filter_not (s := H_R.edgeFinset) (p := fun e => ∃ v ∈ K_star, v ∈ e)
      have heq : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_R.coe_edgeFinset]
      unfold bdryEdgeCount; omega
    have hsum_rem_split : ∑ i ∈ I_rem, (1 + a[i]) = (∑ i ∈ I_K, (1 + a[i])) + 2 * I_Ob.card + 2 * I_Oo.card := by
      have h1 : ∑ i ∈ I_K, (1 + a[i]) + ∑ i ∈ I_O, (1 + a[i]) = ∑ i ∈ I_rem, (1 + a[i]) := by
        rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
      have h2 : ∑ i ∈ I_O, (1 + a[i]) = 2 * I_O.card := by
        calc ∑ i ∈ I_O, (1 + a[i]) = ∑ _i ∈ I_O, 2 := Finset.sum_congr rfl (fun i hi => by have := hIO_eq1 i hi; omega)
          _ = 2 * I_O.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hOb_sub : I_Ob ⊆ I_O := Finset.filter_subset _ I_O
      have h3 : I_Oo.card + I_Ob.card = I_O.card := Finset.card_sdiff_add_card_eq_card hOb_sub
      omega
    have hIK_add : ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) + ∑ i ∈ I_K, (usedE i).card = ∑ i ∈ I_K, (1 + a[i]) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by have := hle1 i hi; omega)
    have hbdry_le_e : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
      have heq : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_R.coe_edgeFinset]
      unfold bdryEdgeCount; exact le_trans (Finset.card_filter_le _ _) (le_of_eq heq)
    omega
theorem deg_le_two_matching_drop {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) (p : ℕ) :
    ∃ W : Finset (Fin N), W.card ≤ p ∧
      (matchingNum (deleteVertsEdges H W) = 0 ∨
        tauK H 1 + matchingNum (deleteVertsEdges H W) + p ≤ H.edgeSet.ncard) := by
  induction p generalizing H with
  | zero =>
    refine ⟨∅, le_rfl, Or.inr ?_⟩
    simpa only [deleteVertsEdges_empty, Nat.add_zero, Nat.zero_add, Nat.add_comm] using
      matchingNum_add_tauK_one_le_edges H
  | succ p ih =>
    by_cases he0 : H.edgeSet.ncard = 0
    · refine ⟨∅, Nat.zero_le _, Or.inl ?_⟩
      obtain ⟨M, hMG, _, hMcard⟩ := hasMatchingOfSize_matchingNum (deleteVertsEdges H ∅)
      have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (le_trans hMG (deleteVertsEdges_le H ∅))) (Set.toFinite _)
      omega
    · by_cases hex2 : ∃ v : Fin N, H.degree v = 2
      · obtain ⟨v, hv⟩ := hex2
        have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
        have hdeg' : ∀ w, (deleteVertexEdges H v).degree w ≤ 2 := fun w =>
          le_trans (degree_le_of_le (deleteVertexEdges_le H v)) (hdeg w)
        obtain ⟨W', hW'c, hW'⟩ := ih (deleteVertexEdges H v) hdeg'
        refine ⟨insert v W', le_trans (Finset.card_insert_le v W') (by omega), ?_⟩
        rw [deleteVertsEdges_insert_left]
        rcases hW' with h0 | hle
        · exact Or.inl h0
        · right; have := tauK_deleteVertex_le H v 1; omega
      · have hdeg1 : ∀ v, H.degree v ≤ 1 := fun v => by
          have hv2 := hdeg v; have hne : H.degree v ≠ 2 := fun h => hex2 ⟨v, h⟩; omega
        have hex1 : ∃ v : Fin N, H.degree v = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∀ v, H.degree v = 0 := fun v => by have := hdeg1 v; have := hall v; omega
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hz : ∑ v : Fin N, H.degree v = 0 := Finset.sum_eq_zero (fun v _ => h0 v)
          have heq : H.edgeFinset.card = H.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
          omega
        obtain ⟨v, hv⟩ := hex1
        have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
        have hdeg' : ∀ w, (deleteVertexEdges H v).degree w ≤ 2 := fun w =>
          le_trans (degree_le_of_le (deleteVertexEdges_le H v)) (hdeg w)
        obtain ⟨W', hW'c, hW'⟩ := ih (deleteVertexEdges H v) hdeg'
        refine ⟨insert v W', le_trans (Finset.card_insert_le v W') (by omega), ?_⟩
        rw [deleteVertsEdges_insert_left]
        rcases hW' with h0 | hle
        · exact Or.inl h0
        · right; have htau0 : tauK H 1 = 0 := tauK_eq_zero_of_deg_le hdeg1; omega
end Erdos561
end Mod62
section Mod63
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma deleteVertsEdges_union {N : ℕ} (G : SimpleGraph (Fin N)) (X₁ X₂ : Finset (Fin N)) :
    deleteVertsEdges (deleteVertsEdges G X₁) X₂ = deleteVertsEdges G (X₁ ∪ X₂) := by
  ext u v
  simp only [deleteVertsEdges, Finset.mem_union, not_or]
  tauto
end Erdos561
end Mod63
