import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M10
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod56
namespace Erdos561
private lemma fitBdry_yD_zero_D34_core18 {D w b Bonus B_hi Ustar : ℕ}
    (hD34 : 34 ≤ D) (h3b : 3 * b < D) (hD2w : D ≤ 2 * w) (_hBonus1 : 1 ≤ Bonus)
    (hBhi : 2 * B_hi ≤ (b + 1) * b)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b) :
    (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤
      18 * (D / 2 - 1) * (w + 1 - Ustar) + (D / 2 + 1) * Bonus + D / 2 := by
  set m := D / 2
  have hm17 : 17 ≤ m := by omega
  have hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b := by omega
  have hBb_mw : 9 * (2 * B_hi) ≤ 6 * ((m - 1) * w) := by
    have h1' : 3 * (2 * B_hi) ≤ 3 * (m - 1) * b :=
      calc 3 * (2 * B_hi) ≤ 3 * ((b + 1) * b) := Nat.mul_le_mul_left 3 hBhi
        _ = (3 * b + 3) * b := by ring
        _ ≤ 3 * (m - 1) * b := Nat.mul_le_mul_right b (by omega)
    calc 9 * (2 * B_hi) = 3 * (3 * (2 * B_hi)) := by ring
      _ ≤ 3 * (3 * (m - 1) * b) := Nat.mul_le_mul_left 3 h1'
      _ = 3 * (m - 1) * (3 * b) := by ring
      _ ≤ 3 * (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * ((m - 1) * w) := by ring
  have hmb_mw : 3 * ((m - 1) * b) ≤ 2 * ((m - 1) * w) :=
    calc 3 * ((m - 1) * b) = (m - 1) * (3 * b) := by ring
      _ ≤ (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((m - 1) * w) := by ring
  have h1 := Nat.mul_le_mul_left (18 * (m - 1)) hcU
  have h1'' : 18 * 393264 * ((m - 1) * w) + 18 * 1747053 * (m - 1) ≤
      3000000 * (18 * (m - 1) * (w + 1 - Ustar)) := by
    have h3 := Nat.mul_le_mul_left 3 h1
    have hA : 3 * (18 * (m - 1) * (164702 * w + 582351)) =
        18 * 494106 * ((m - 1) * w) + 18 * 1747053 * (m - 1) := by ring
    have hB : 3 * (18 * (m - 1) * (1000000 * (w + 1 - Ustar) + 50421 * b)) =
        3000000 * (18 * (m - 1) * (w + 1 - Ustar)) + 18 * 50421 * (3 * ((m - 1) * b)) := by ring
    have hC : 18 * 50421 * (3 * ((m - 1) * b)) ≤ 18 * 100842 * ((m - 1) * w) := by
      have := Nat.mul_le_mul_left (18 * 50421) hmb_mw; linarith
    rw [hA, hB] at h3
    linarith
  have hLHS_bound : 9 * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
      21 * ((m - 1) * w) + 9 * (m - 1) := by
    have hA : 9 * ((m - 1) * (w + 1 + b)) = 9 * ((m - 1) * w) + 9 * (m - 1) + 3 * (3 * ((m - 1) * b)) := by ring
    linarith
  have h0_mw : 0 ≤ (m - 1) * w := Nat.zero_le _
  have hfinal : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
      3000000 * (9 * (18 * (m - 1) * (w + 1 - Ustar))) := by
    have hstep1 : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
        63000000 * ((m - 1) * w) + 27000000 * (m - 1) := by linarith
    have hstep2 : 9 * (18 * 393264 * ((m - 1) * w) + 18 * 1747053 * (m - 1)) ≤
        3000000 * (9 * (18 * (m - 1) * (w + 1 - Ustar))) := by linarith
    linarith
  have hfin' := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hfinal (by omega)) (by omega)
  omega
set_option maxHeartbeats 1200000 in
private lemma fitBdry_yD_zero_D18_35_core {D w b Bonus B_hi Ustar : ℕ}
    (hD18 : 18 ≤ D) (hD35 : D ≤ 35) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (hBonus1 : 1 ≤ Bonus)
    (hBhi : 2 * B_hi ≤ (b + 1) * b)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b) :
    (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤
      (D / 2) * (D / 2 - 1) * (w + 1 - Ustar) + (D / 2 + 1) * Bonus + D / 2 := by
  have hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b := by omega
  set dU := w + 1 - Ustar
  change 164702 * w + 582351 ≤ 1000000 * dU + 50421 * b at hcU
  change (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤ (D / 2) * (D / 2 - 1) * dU + (D / 2 + 1) * Bonus + D / 2
  clear_value dU
  clear hUstar
  have hb_hi : b ≤ 11 := by omega
  interval_cases D <;> interval_cases b <;>
    (try { exfalso; clear hcU; omega }) <;>
    (norm_num at hBhi ⊢; linarith)
set_option maxHeartbeats 800000 in
private lemma fitBdry_yD_zero_M_8_13
    {D M w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus B_hi : ℕ}
    (hD8 : 8 ≤ D) (hD13 : D ≤ 13) (_hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hM_lo : D / 2 + 1 ≤ M) (hM_hi : M ≤ D - 2)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2 : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (_hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (_hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    (2 * (D / 2 - 1) * (w + 1 - s) +
        min (2 * (M - D / 2) * (w + 1 - s)) ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D - 1) * (w + 1 - s) + dD + Bonus) ∨
      ((D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
        2 * (M - D / 2 + 1) * (W2 + X) +
        2 * ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D / 2 + 1) * (M * (W2 + X) + (D - 1) * (w + 1 - s) + Bonus) + 2 * dD + D / 2) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hnot_u, hnot_b⟩
  set c := w + 1 - s
  have hc1 : 1 ≤ c := by omega
  set U_hi := min (2 * (M - D / 2) * c) ((M - D / 2) * c + B_hi)
  have hmin1 : U_hi ≤ 2 * (M - D / 2) * c := Nat.min_le_left ..
  have hmin2 : U_hi ≤ (M - D / 2) * c + B_hi := Nat.min_le_right ..
  change (D - 1) * c + dD + Bonus < 2 * (D / 2 - 1) * c + U_hi at hnot_u
  clear_value U_hi
  have hc_def : c + s = w + 1 := by omega
  clear_value c
  have hb_hi : b ≤ 4 := by omega
  rcases hdD_cap with hs_le_U | hcap
  · interval_cases D <;> interval_cases b <;>
      (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
      interval_cases M <;>
      (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
  · by_cases hX_ge : s - 1 - Ustar ≤ X
    · have hminX : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
      rw [hminX] at hcap
      have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
    · have hminX : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by clear hUstar hUK2 hnot_u hnot_b; omega)
      rw [hminX] at hcap
      have hcap' : W2 + X ≤ dD + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      have hX_lt : X + Ustar + 2 ≤ s := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
set_option maxHeartbeats 1600000 in
private lemma fitBdry_yD_zero_M_14_17
    {D M w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus B_hi : ℕ}
    (hD14 : 14 ≤ D) (hD17 : D ≤ 17) (_hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hM_lo : D / 2 + 1 ≤ M) (hM_hi : M ≤ D - 2)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2 : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (_hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (_hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    (2 * (D / 2 - 1) * (w + 1 - s) +
        min (2 * (M - D / 2) * (w + 1 - s)) ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D - 1) * (w + 1 - s) + dD + Bonus) ∨
      ((D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
        2 * (M - D / 2 + 1) * (W2 + X) +
        2 * ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D / 2 + 1) * (M * (W2 + X) + (D - 1) * (w + 1 - s) + Bonus) + 2 * dD + D / 2) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hnot_u, hnot_b⟩
  set c := w + 1 - s
  have hc1 : 1 ≤ c := by omega
  set U_hi := min (2 * (M - D / 2) * c) ((M - D / 2) * c + B_hi)
  have hmin1 : U_hi ≤ 2 * (M - D / 2) * c := Nat.min_le_left ..
  have hmin2 : U_hi ≤ (M - D / 2) * c + B_hi := Nat.min_le_right ..
  change (D - 1) * c + dD + Bonus < 2 * (D / 2 - 1) * c + U_hi at hnot_u
  clear_value U_hi
  have hc_def : c + s = w + 1 := by omega
  clear_value c
  have hb_hi : b ≤ 5 := by omega
  rcases hdD_cap with hs_le_U | hcap
  · interval_cases D <;> interval_cases b <;>
      (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
      interval_cases M <;>
      (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
  · by_cases hX_ge : s - 1 - Ustar ≤ X
    · have hminX : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
      rw [hminX] at hcap
      have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
    · have hminX : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by clear hUstar hUK2 hnot_u hnot_b; omega)
      rw [hminX] at hcap
      have hcap' : W2 + X ≤ dD + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      have hX_lt : X + Ustar + 2 ≤ s := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
theorem fitBdry_k0_bothFit_yD_zero_M_or_U_arith
    {D M w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus B_hi : ℕ}
    (hD5 : 5 ≤ D) (hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hM_lo : D / 2 + 1 ≤ M) (hM_hi : M ≤ D - 2)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (_hB2_6 : D = 6 → B2 = 0) (_hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2 : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    (2 * (D / 2 - 1) * (w + 1 - s) +
        min (2 * (M - D / 2) * (w + 1 - s)) ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D - 1) * (w + 1 - s) + dD + Bonus) ∨
      ((D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
        2 * (M - D / 2 + 1) * (W2 + X) +
        2 * ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D / 2 + 1) * (M * (W2 + X) + (D - 1) * (w + 1 - s) + Bonus) + 2 * dD + D / 2) := by
  by_cases hD7 : D ≤ 7
  · left
    set c := w + 1 - s
    have hmin : min (2 * (M - D / 2) * c) ((M - D / 2) * c + B_hi) ≤ (M - D / 2) * c + B_hi :=
      Nat.min_le_right ..
    clear hUstar hUK2
    have hb_hi : b ≤ 2 := by omega
    interval_cases D <;> interval_cases M <;> interval_cases b <;> omega
  · by_cases hD13 : D ≤ 13
    · exact fitBdry_yD_zero_M_8_13 (Nat.gt_of_not_le hD7) hD13 hw3 h3b hDb_par hD2w _hs1 hs_le
        hM_lo hM_hi hDnK2 hB2 _hnB hBonus hUstar hUK2 hcapK2_le hcapK2_D hdom_fail hdD_le hdD_cap hBhi
    · by_cases hD17 : D ≤ 17
      · exact fitBdry_yD_zero_M_14_17 (Nat.gt_of_not_le hD13) hD17 hw3 h3b hDb_par hD2w _hs1 hs_le
          hM_lo hM_hi hDnK2 hB2 _hnB hBonus hUstar hUK2 hcapK2_le hcapK2_D hdom_fail hdD_le hdD_cap hBhi
      · right
        set c := w + 1 - s
        set m := D / 2
        set k := min m 18
        have hD18 : 18 ≤ D := Nat.gt_of_not_le hD17
        have hm9 : 9 ≤ m := by dsimp only [m]; clear hUstar hUK2; omega
        have hk9 : 9 ≤ k := by dsimp only [k]; clear hUstar hUK2; omega
        have hk_le_m : k ≤ m := Nat.min_le_left ..
        have hk_p1_M : k + 1 ≤ M := by clear hUstar hUK2; omega
        have h3B2 : 3 * B2 ≤ 2 * W2 := by
          have h1 : 3 * B2 ≤ D * nK2 :=
            calc 3 * B2 ≤ 3 * (((D - 1) / 3) * nK2) := Nat.mul_le_mul_left 3 hB2
              _ = (3 * ((D - 1) / 3)) * nK2 := by ring
              _ ≤ D * nK2 := Nat.mul_le_mul_right nK2 (by clear hUstar hUK2; omega)
          clear hUstar hUK2; omega
        have hknK2 : k * nK2 ≤ W2 := by
          have : 2 * k ≤ D := by dsimp only [k, m]; clear hUstar hUK2; omega
          have hle := le_trans (Nat.mul_le_mul_right nK2 this) hDnK2
          have : 2 * (k * nK2) = (2 * k) * nK2 := by ring
          clear hUstar hUK2; omega
        have hW2_k : nK2 + B2 + k * UK2 ≤ (k + 1) * W2 := by
          have hmul := Nat.mul_le_mul_left k hUK2
          have hA : k * (1000000 * UK2) = 1000000 * (k * UK2) := by ring
          have hB : k * (417649 * (2 * W2 + nK2) + 50421 * B2) =
              835298 * (k * W2) + 417649 * (k * nK2) + 50421 * B2 * k := by ring
          have h3kB2 : 3 * (B2 * k) ≤ 2 * (k * W2) := by
            calc 3 * (B2 * k) = k * (3 * B2) := by ring
              _ ≤ k * (2 * W2) := Nat.mul_le_mul_left k h3B2
              _ = 2 * (k * W2) := by ring
          have h9W : 9 * W2 ≤ k * W2 := Nat.mul_le_mul_right W2 hk9
          have hk1W : (k + 1) * W2 = k * W2 + W2 := by ring
          have hnK_W : 9 * nK2 ≤ W2 := le_trans (Nat.mul_le_mul_right nK2 hk9) hknK2
          rw [hA, hB] at hmul
          linarith
        have hW2_M : (m - 1) * (nK2 + B2 + k * UK2) ≤ (m - 1) * M * W2 := by
          calc (m - 1) * (nK2 + B2 + k * UK2)
              ≤ (m - 1) * ((k + 1) * W2) := Nat.mul_le_mul_left _ hW2_k
            _ ≤ (m - 1) * (M * W2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W2 hk_p1_M)
            _ = (m - 1) * M * W2 := by ring
        have hW2_coeff : 2 * (m - 1) + 2 * (M - m + 1) + (m - 1) * M = (m + 1) * M := by
          zify [show 1 ≤ m by clear hUstar hUK2; omega, show m ≤ M by clear hUstar hUK2; omega]; ring
        have hX_coeff : (m - 1) + 2 * (M - m + 1) + k * (m - 1) ≤ (m + 1) * M := by
          have h1 : (m - 1) + 2 * (M - m + 1) + k * (m - 1) ≤ (m - 1) + 2 * (M - m + 1) + m * (m - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right (m - 1) hk_le_m) _
          have h2 : (m - 1) + 2 * (M - m + 1) + m * (m - 1) ≤ (m + 1) * M := by
            have : (m - 1) * (m + 1) ≤ (m - 1) * M :=
              Nat.mul_le_mul_left (m - 1) (by clear hUstar hUK2; omega)
            have h3 : (m - 1) * M + 2 * M = (m + 1) * M := by
              zify [show 1 ≤ m by clear hUstar hUK2; omega]; ring
            have h4 : (m - 1) * (m + 1) = m * (m - 1) + (m - 1) := by ring
            clear hUstar hUK2; omega
          exact le_trans h1 h2
        have hc_coeff : (m - 1) + 2 * (M - m) + k * (m - 1) ≤ (m + 1) * (D - 1) := by
          have h1 : (k + 1) * (m - 1) ≤ (m + 1) * (m - 1) :=
            Nat.mul_le_mul_right (m - 1) (by clear hUstar hUK2; omega)
          have h2 : (m + 1) * (m - 1) + 2 * (M - m) ≤ (m + 1) * (D - 1) := by
            have hle : m - 1 + (M - m) ≤ D - 1 := by clear hUstar hUK2; omega
            have h3 : (m + 1) * (m - 1) + (m + 1) * (M - m) ≤ (m + 1) * (D - 1) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hle
            have h4 : 2 * (M - m) ≤ (m + 1) * (M - m) :=
              Nat.mul_le_mul_right _ (by clear hUstar hUK2; omega)
            clear hUstar hUK2; omega
          have h3 : (m - 1) + 2 * (M - m) + k * (m - 1) = (k + 1) * (m - 1) + 2 * (M - m) := by ring
          clear hUstar hUK2; omega
        have hdomk : k * (m - 1) * (w + 1 - Ustar) ≤
            k * (m - 1) * c + k * (m - 1) * UK2 + k * (m - 1) * X := by
          have hmul := Nat.mul_le_mul_left (k * (m - 1)) hdom_fail
          have hcs : k * (m - 1) * (w + 1) = k * (m - 1) * c + k * (m - 1) * s := by
            rw [← Nat.mul_add]; congr 1; clear hUstar hUK2; omega
          by_cases hUw : Ustar ≤ w + 1
          · have : k * (m - 1) * (w + 1 - Ustar) + k * (m - 1) * Ustar = k * (m - 1) * (w + 1) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hUw]
            linarith
          · have : w + 1 - Ustar = 0 := by clear hUstar hUK2; omega
            rw [this, mul_zero]; exact Nat.zero_le _
        have hBonus1 : 1 ≤ Bonus := by clear hUstar hUK2; omega
        have hcore : (m - 1) * (w + 1 + b) + 2 * B_hi ≤
            k * (m - 1) * (w + 1 - Ustar) + (m + 1) * Bonus + m := by
          by_cases hD35 : D ≤ 35
          · have hk_eq : k = m := Nat.min_eq_left (by dsimp only [m]; clear hUstar hUK2; omega)
            rw [hk_eq]
            exact fitBdry_yD_zero_D18_35_core hD18 hD35 h3b hDb_par hD2w hBonus1 hBhi hUstar
          · have hD36 : 36 ≤ D := Nat.gt_of_not_le hD35
            have hk_eq : k = 18 := Nat.min_eq_right (by dsimp only [m]; clear hUstar hUK2; omega)
            rw [hk_eq]
            exact fitBdry_yD_zero_D34_core18 (by clear hUstar hUK2; omega) h3b hD2w hBonus1 hBhi hUstar
        have hW2_mul := congrArg (· * W2) hW2_coeff
        have hX_mul := Nat.mul_le_mul_right X hX_coeff
        have hc_mul := Nat.mul_le_mul_right c hc_coeff
        have h0_MW2 : 0 ≤ (m - 1) * M * W2 := Nat.zero_le _
        have hkUK : (m - 1) * (nK2 + B2 + k * UK2) = (m - 1) * nK2 + (m - 1) * B2 + k * (m - 1) * UK2 := by ring
        rw [hkUK] at hW2_M
        linarith
end Erdos561
end Mod56
section Mod57
open Finset
namespace Erdos561
private lemma k0m_Icc_1_D_split {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      f 1 + f 2 + f 3 + f 4 + (if 6 ≤ D then f 5 else 0) +
      (∑ h ∈ Finset.Icc 6 (D - 1), f h) + f D := by
  by_cases hD5 : D = 5
  · subst hD5
    have h1 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    have h6 : Finset.Icc 6 (5 - 1) = ∅ := by decide
    rw [h1, h6]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
      Finset.sum_singleton, Finset.sum_empty, show ¬(6 ≤ 5) by decide, ↓reduceIte]
    ring
  · have hD6 : 6 ≤ D := by omega
    have h1 : Finset.Icc 1 D =
        insert 1 (insert 2 (insert 3 (insert 4 (insert 5 (insert D (Finset.Icc 6 (D - 1))))))) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), if_pos hD6]
    ring
private lemma k0m_sum_Icc_le_neg_card {a b : ℕ} {f : ℕ → ℤ}
    (hf : ∀ h ∈ Finset.Icc a b, f h ≤ -1) :
    ∑ h ∈ Finset.Icc a b, f h ≤ -((Finset.Icc a b).card : ℤ) := by
  calc ∑ h ∈ Finset.Icc a b, f h ≤ ∑ _h ∈ Finset.Icc a b, (-1 : ℤ) := Finset.sum_le_sum hf
    _ = -((Finset.Icc a b).card : ℤ) := by simp
private lemma k0m_tail_bound {D w bstar : ℕ} (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {f : ℕ → ℤ}
    (hf : ∀ h ∈ Finset.Icc 6 (D - 1),
      f h ≤ max (-1 : ℤ) (((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)) :
    let T := ∑ h ∈ Finset.Icc 6 (D - 1), f h
    (bstar ≤ 1 ∧ T ≤ 0) ∨ (8 ≤ D ∧ T ≤ 0 ∧ 5 * T ≤ -9 * (bstar : ℤ) + 55) := by
  intro T
  have hq2 := gap2Q_mul_le w bstar 2
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  have hq10 := gap2Q_mul_le w bstar 10
  have hq2_pos : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  by_cases hD7 : D ≤ 7
  · left; refine ⟨hb7 hD7, ?_⟩
    have hb1 := hb7 hD7
    by_cases hD6 : D ≤ 6
    · have hemp : Finset.Icc 6 (D - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]; omega
      simp [T, hemp]
    · have hD7eq : D = 7 := by omega
      subst hD7eq
      have h6 := hf 6 (by decide)
      simp only [T, show Finset.Icc 6 (7 - 1) = {6} by decide, Finset.sum_singleton]
      have hle : (((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 : ℕ) : ℤ) - w) ≤ 0 := by omega
      exact le_trans h6 (max_le (by omega) hle)
  · right; refine ⟨by omega, ?_⟩
    have hD8 : 8 ≤ D := by omega
    have h11 : ∀ h ∈ Finset.Icc 11 (D - 1), f h ≤ -1 := fun h hh => by
      have hh11 := (Finset.mem_Icc.mp hh).1
      have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (by omega)
      have hle : (((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w) ≤ -1 := by omega
      exact le_trans (hf h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩)) (max_le le_rfl hle)
    set e6 : ℤ := max (-1 : ℤ) (((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 : ℕ) : ℤ) - w)
    set e7 : ℤ := max (-1 : ℤ) (((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w)
    set e8 : ℤ := max (-1 : ℤ) (((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 : ℕ) : ℤ) - w)
    set e9 : ℤ := max (-1 : ℤ) (((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 : ℕ) : ℤ) - w)
    set e10 : ℤ := max (-1 : ℤ) (((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 : ℕ) : ℤ) - w)
    by_cases hD10 : D ≤ 10
    · rcases (by omega : D = 8 ∨ D = 9 ∨ D = 10) with rfl | rfl | rfl
      · have h6 : f 6 ≤ e6 := hf 6 (by decide)
        have h7 : f 7 ≤ e7 := hf 7 (by decide)
        have h6v : e6 ≤ 0 := max_le (by omega) (by omega)
        have h7v : e7 ≤ 0 := max_le (by omega) (by omega)
        dsimp only [T]
        rw [show Finset.Icc 6 (8 - 1) = {6, 7} by decide, Finset.sum_insert (by decide), Finset.sum_singleton]
        clear hf h11 hq2 hq5 hq6 hq7 hq8 hq9 hq10 hq2_pos
        omega
      · have h6 : f 6 ≤ e6 := hf 6 (by decide)
        have h7 : f 7 ≤ e7 := hf 7 (by decide)
        have h8 : f 8 ≤ e8 := hf 8 (by decide)
        have h6v : e6 ≤ 0 := max_le (by omega) (by omega)
        have h7v : e7 ≤ 0 := max_le (by omega) (by omega)
        have h8v : e8 ≤ -1 := max_le le_rfl (by omega)
        dsimp only [T]
        rw [show Finset.Icc 6 (9 - 1) = {6, 7, 8} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        clear hf h11 hq2 hq5 hq6 hq7 hq8 hq9 hq10 hq2_pos
        omega
      · have h6 : f 6 ≤ e6 := hf 6 (by decide)
        have h7 : f 7 ≤ e7 := hf 7 (by decide)
        have h8 : f 8 ≤ e8 := hf 8 (by decide)
        have h9 : f 9 ≤ e9 := hf 9 (by decide)
        have h6v : e6 ≤ 1 := max_le (by omega) (by omega)
        have h7v : e7 ≤ 0 := max_le (by omega) (by omega)
        have h8v : e8 ≤ -1 := max_le le_rfl (by omega)
        have h9v : e9 ≤ -1 := max_le le_rfl (by omega)
        dsimp only [T]
        rw [show Finset.Icc 6 (10 - 1) = {6, 7, 8, 9} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        clear hf h11 hq2 hq5 hq6 hq7 hq8 hq9 hq10 hq2_pos
        omega
    · have hD11 : 11 ≤ D := by omega
      have hU : Finset.Icc 6 (D - 1) = Finset.Icc 6 10 ∪ Finset.Icc 11 (D - 1) := by
        ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdj : Disjoint (Finset.Icc 6 10) (Finset.Icc 11 (D - 1)) :=
        Finset.disjoint_left.mpr (fun h h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega)
      have hT_split : T = (∑ h ∈ Finset.Icc 6 10, f h) + ∑ h ∈ Finset.Icc 11 (D - 1), f h := by
        dsimp only [T]; rw [hU, Finset.sum_union hdj]
      have hrest := k0m_sum_Icc_le_neg_card h11
      rw [Nat.card_Icc, show D - 1 + 1 - 11 = D - 11 by omega] at hrest
      have h610 : ∑ h ∈ Finset.Icc 6 10, f h ≤ e6 + e7 + e8 + e9 + e10 := by
        rw [show Finset.Icc 6 10 = {6, 7, 8, 9, 10} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h6 : f 6 ≤ e6 := hf 6 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
        have h7 : f 7 ≤ e7 := hf 7 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
        have h8 : f 8 ≤ e8 := hf 8 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
        have h9 : f 9 ≤ e9 := hf 9 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
        have h10 : f 10 ≤ e10 := hf 10 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
        linarith
      have h6_bd : 2 * e6 ≤ (bstar : ℤ) - 1 := by
        dsimp only [e6]; by_cases h : (((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 : ℕ) : ℤ) - w) ≤ -1
        · rw [max_eq_left h]; omega
        · rw [max_eq_right (le_of_not_ge h)]; omega
      have h7_bd : 21 * e7 ≤ 7 * (bstar : ℤ) - 13 := by
        dsimp only [e7]; by_cases h : (((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w) ≤ -1
        · rw [max_eq_left h]; omega
        · rw [max_eq_right (le_of_not_ge h)]; omega
      have h8_bd : 24 * e8 ≤ 5 * (bstar : ℤ) - 17 := by
        dsimp only [e8]; by_cases h : (((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 : ℕ) : ℤ) - w) ≤ -1
        · rw [max_eq_left h]; omega
        · rw [max_eq_right (le_of_not_ge h)]; omega
      have h9_bd : 9 * e9 ≤ (bstar : ℤ) - 7 := by
        dsimp only [e9]; by_cases h : (((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 : ℕ) : ℤ) - w) ≤ -1
        · rw [max_eq_left h]; omega
        · rw [max_eq_right (le_of_not_ge h)]; omega
      have h10_bd : 30 * e10 ≤ (bstar : ℤ) - 25 := by
        dsimp only [e10]; by_cases h : (((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 : ℕ) : ℤ) - w) ≤ -1
        · rw [max_eq_left h]; omega
        · rw [max_eq_right (le_of_not_ge h)]; omega
      have hD11_cast : ((D - 11 : ℕ) : ℤ) = (D : ℤ) - 11 := by omega
      rw [hD11_cast] at hrest
      have hbZ : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by omega
      have hb0Z : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
      have hD11Z : (11 : ℤ) ≤ D := by exact_mod_cast hD11
      exact ⟨by linarith, by linarith⟩
private lemma k0m_nf_D1D_h3m {D w bstar q2 q3 q4 s t x2 y2 x3p y3p ma mb : ℤ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hsw : s ≤ w) (htw : t ≤ w)
    (hx2q : x2 ≤ q2) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3) (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hma : 3 * ma ≤ 2 * w + 1 + s - x2) (hmb : 3 * mb ≤ 2 * w + 1 + t - y2)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1) (hd2 : d2 ≤ ma - w ∨ d2 ≤ mb - w) (hd3 : d3 ≤ ma - w ∨ d3 ≤ mb - w)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (htail : (bstar ≤ 1 ∧ tail ≤ 0) ∨ (8 ≤ D ∧ tail ≤ 0 ∧ 5 * tail ≤ -9 * bstar + 55))
    (hdD : 3 * dD ≤ w - 2 - 3 * x2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  have h2m : 3 * d2 ≤ 1 - x2 ∨ 3 * d2 ≤ 1 - y2 := by
    rcases hd2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h3m : 3 * d3 ≤ 1 - x2 ∨ 3 * d3 ≤ 1 - y2 := by
    rcases hd3 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  clear hd2 hd3 hma hmb
  rcases htail with ⟨hb1, ht0⟩ | ⟨hD8, ht0, ht5⟩ <;> rcases h2m with h2 | h2 <;> rcases h3m with h3 | h3 <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_nf_D1D_h3_22_b1 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hxs : x2 ≤ s) (hsw : s ≤ w) (hyt : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ q2) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3) (_hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1) (h2 : 3 * d2 ≤ 1 - x2 ∨ 3 * d2 ≤ 1 - y2)
    (h30 : d3 ≤ x2 + y2 - 1 - w)
    (h3a : x3p = 0 ∨ 3 * d3 ≤ 3 * x2 + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨ 3 * x3p + 2 * t + y2 ≤ 2 * w + 1)
    (h3b : y3p = 0 ∨ 3 * d3 ≤ 2 * x2 + 3 * y2 - 3 * y3p - 2 * s - w + 1 ∨ 3 * y3p + 2 * s + x2 ≤ 2 * w + 1)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (hdD : 3 * dD ≤ w - 2 - 3 * x2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases h2 with h2 | h2 <;> rcases h3a with h3a | h3a | h3a <;> rcases h3b with h3b | h3b | h3b <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_nf_D1D_h3_22_ge8_x2 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD8 : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hxs : x2 ≤ s) (hsw : s ≤ w) (hyt : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ q2) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3) (_hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1) (h2 : 3 * d2 ≤ 1 - x2)
    (h30 : d3 ≤ x2 + y2 - 1 - w)
    (h3a : x3p = 0 ∨ 3 * d3 ≤ 3 * x2 + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨ 3 * x3p + 2 * t + y2 ≤ 2 * w + 1)
    (h3b : y3p = 0 ∨ 3 * d3 ≤ 2 * x2 + 3 * y2 - 3 * y3p - 2 * s - w + 1 ∨ 3 * y3p + 2 * s + x2 ≤ 2 * w + 1)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (_ht5 : 5 * tail ≤ -9 * bstar + 55) (hdD : 3 * dD ≤ w - 2 - 3 * x2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases h3a with h3a | h3a | h3a <;> rcases h3b with h3b | h3b | h3b <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_nf_D1D_h3_22_ge8_y2 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD8 : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hxs : x2 ≤ s) (hsw : s ≤ w) (hyt : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ q2) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3) (_hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1) (h2 : 3 * d2 ≤ 1 - y2)
    (h30 : d3 ≤ x2 + y2 - 1 - w)
    (h3a : x3p = 0 ∨ 3 * d3 ≤ 3 * x2 + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨ 3 * x3p + 2 * t + y2 ≤ 2 * w + 1)
    (h3b : y3p = 0 ∨ 3 * d3 ≤ 2 * x2 + 3 * y2 - 3 * y3p - 2 * s - w + 1 ∨ 3 * y3p + 2 * s + x2 ≤ 2 * w + 1)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (_ht5 : 5 * tail ≤ -9 * bstar + 55) (hdD : 3 * dD ≤ w - 2 - 3 * x2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases h3a with h3a | h3a | h3a <;> rcases h3b with h3b | h3b | h3b <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_extract_45_tail {D w bstar x2 y2 x3p y3p : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hx3_q3 : x3p ≤ gap2Q w bstar 3) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (δ : ℕ → ℤ)
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
             (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
           else -1)))) :
    (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ 0) ∧
    ((bstar : ℤ) ≤ 1 ∨ ((8 : ℤ) ≤ D ∧ 5 * ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ -9 * (bstar : ℤ) + 55)) ∧
    (δ 4 - w ≤ -1 ∨ δ 4 - w ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - w ≤ (y2 : ℤ) + x3p - 1 - w) ∧
    ((if 6 ≤ D then δ 5 - w else 0) ≤ 0 ∨
      ((6 : ℤ) ≤ D ∧ (if 6 ≤ D then δ 5 - w else 0) ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧
        (if 6 ≤ D then δ 5 - w else 0) ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      ((6 : ℤ) ≤ D ∧ (if 6 ≤ D then δ 5 - w else 0) ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧
        (if 6 ≤ D then δ 5 - w else 0) ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      ((6 : ℤ) ≤ D ∧ (if 6 ≤ D then δ 5 - w else 0) ≤ (x3p : ℤ) + y3p - 1 - w)) := by
  have hq34 : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by
    unfold gap2Q; omega
  have htail := k0m_tail_bound hD hw hb hb7 (f := fun h => δ h - (w : ℤ)) (fun h hh => by
    have hh6 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hm := hmid h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
    refine le_trans hm (max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_)))
    · exact le_trans (by omega : (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w) ≤
        (((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)) (le_max_right _ _)
    · exact le_trans (by omega : (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w) ≤
        (((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)) (le_max_right _ _)
    · split_ifs with h5 h6
      · omega
      · subst h6
        have h5eq : (6 - 1 : ℕ) = 5 := rfl
        rw [h5eq]
        have h1' : min x3p (gap2Q w bstar 4) + y3p ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by omega
        have h2' : x3p + min y3p (gap2Q w bstar 4) ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by omega
        exact le_trans (max_le (by omega) (by omega)) (le_max_right _ _)
      · exact le_max_left _ _)
  refine ⟨by rcases htail with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h,
    by rcases htail with ⟨h, _⟩ | ⟨h1, _, h2⟩
       · exact Or.inl (by exact_mod_cast h)
       · exact Or.inr ⟨by exact_mod_cast h1, h2⟩, ?_, ?_⟩
  · have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp only [show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 6 by decide, ↓reduceIte] at hm
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · by_cases hz : x2 + min (gap2Q w bstar (4 - 1)) y3p = 0
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
      · rcases le_max_iff.mp h with h | h
        · by_cases hz : y2 + min (gap2Q w bstar (4 - 1)) x3p = 0
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (by omega))
        · exact Or.inl h
  · by_cases hD6 : 6 ≤ D
    · rw [if_pos hD6]
      have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
      simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm
      rcases le_max_iff.mp hm with h | h
      · exact Or.inl (by omega)
      · rcases le_max_iff.mp h with h | h
        · by_cases hz : x2 + min (gap2Q w bstar 4) y3p = 0
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl ⟨by exact_mod_cast hD6, by omega, by omega⟩)
        · rcases le_max_iff.mp h with h | h
          · by_cases hz : y2 + min (gap2Q w bstar 4) x3p = 0
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast hD6, by omega, by omega⟩))
          · by_cases hz : x3p + y3p = 0
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr (Or.inr ⟨by exact_mod_cast hD6, by omega⟩))
    · rw [if_neg hD6]; exact Or.inl le_rfl
theorem gap2_k0_nf_case2_D1D {D w bstar s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hxs : x2 ≤ s) (hsw : s ≤ w) (hyt : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ gap2Q w bstar 3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - w ≤ -1)
    (h2 : δ 2 - w ≤ (ma : ℤ) - w ∨ δ 2 - w ≤ (mb : ℤ) - w)
    (h3 : (δ 3 - w ≤ (ma : ℤ) - w ∨ δ 3 - w ≤ (mb : ℤ) - w) ∨
      (δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - w ∧
       (1 ≤ x3p → δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w) ∧
       (1 ≤ y3p → δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
             (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
           else -1))))
    (hD_1D : δ D - w ≤ ((w - 2) / 3 : ℤ) - x2) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  rw [k0m_Icc_1_D_split hD (fun h => δ h - (w : ℤ))]
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq2Z : 3 * (gap2Q w bstar 2 : ℤ) ≤ 2 * w + 1 + bstar := by omega
  have hq3Z : 4 * (gap2Q w bstar 3 : ℤ) ≤ 2 * w + 1 + bstar := by omega
  have hq4Z : 5 * (gap2Q w bstar 4 : ℤ) ≤ 2 * w + 1 + bstar := by omega
  have hmaZ : 3 * (ma : ℤ) ≤ 2 * w + 1 + s - x2 := by omega
  have hmbZ : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by omega
  have hdDZ : 3 * (δ D - w) ≤ (w : ℤ) - 2 - 3 * x2 := by omega
  have hbZ : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by omega
  have hbigZ : (w : ℤ) + 2 ≤ x2 + y2 := by omega
  have hq34 : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by
    unfold gap2Q; omega
  have htail := k0m_tail_bound hD hw hb hb7 (f := fun h => δ h - (w : ℤ)) (fun h hh => by
    have hh6 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hm := hmid h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
    refine le_trans hm (max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_)))
    · exact le_trans (by omega : (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w) ≤
        (((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)) (le_max_right _ _)
    · exact le_trans (by omega : (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w) ≤
        (((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)) (le_max_right _ _)
    · split_ifs with h5 h6
      · omega
      · subst h6
        have h5eq : (6 - 1 : ℕ) = 5 := rfl
        rw [h5eq]
        have h1' : min x3p (gap2Q w bstar 4) + y3p ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by omega
        have h2' : x3p + min y3p (gap2Q w bstar 4) ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by omega
        exact le_trans (max_le (by omega) (by omega)) (le_max_right _ _)
      · exact le_max_left _ _)
  have hb4 : δ 4 - w ≤ -1 ∨ δ 4 - w ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - w ≤ (y2 : ℤ) + x3p - 1 - w := by
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp only [show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 6 by decide, ↓reduceIte] at hm
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl (by omega))
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl h
  have hb5 : (if 6 ≤ D then δ 5 - w else 0) ≤ 0 ∨
      ((6 : ℤ) ≤ D ∧ (if 6 ≤ D then δ 5 - w else 0) ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧
        (if 6 ≤ D then δ 5 - w else 0) ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      ((6 : ℤ) ≤ D ∧ (if 6 ≤ D then δ 5 - w else 0) ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧
        (if 6 ≤ D then δ 5 - w else 0) ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      ((6 : ℤ) ≤ D ∧ (if 6 ≤ D then δ 5 - w else 0) ≤ (x3p : ℤ) + y3p - 1 - w) := by
    by_cases hD6 : 6 ≤ D
    · rw [if_pos hD6]
      have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
      simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm
      rcases le_max_iff.mp hm with h | h
      · exact Or.inl (by omega)
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inl ⟨by exact_mod_cast hD6, by omega, by omega⟩)
        · rcases le_max_iff.mp h with h | h
          · exact Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast hD6, by omega, by omega⟩))
          · by_cases hz : x3p + y3p = 0
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr (Or.inr ⟨by exact_mod_cast hD6, by omega⟩))
    · rw [if_neg hD6]; exact Or.inl le_rfl
  clear hmid hq34 hq2 hq3 hq4
  have htail' : ((bstar : ℤ) ≤ 1 ∧ ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ 0) ∨
      ((8 : ℤ) ≤ D ∧ ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ 0 ∧
        5 * ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ -9 * (bstar : ℤ) + 55) := by
    rcases htail with ⟨ha, hb'⟩ | ⟨ha, hb', hc⟩
    · exact Or.inl ⟨by exact_mod_cast ha, hb'⟩
    · exact Or.inr ⟨by exact_mod_cast ha, hb', hc⟩
  clear htail
  rcases h3 with h3m | ⟨h30, h3a, h3b⟩
  · exact k0m_nf_D1D_h3m (by exact_mod_cast hD) (by exact_mod_cast hw) hbZ hq2Z hq3Z hq4Z
      (by exact_mod_cast hsw) (by exact_mod_cast htw)
      (by exact_mod_cast hx2q) (by exact_mod_cast hy2q) hbigZ
      (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
      hmaZ hmbZ
      (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
      (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
      h1 h2 h3m hb4 hb5 htail' hdDZ
  · have h2m : 3 * (δ 2 - w) ≤ 1 - (x2 : ℤ) ∨ 3 * (δ 2 - w) ≤ 1 - (y2 : ℤ) := by
      rcases h2 with h | h
      · exact Or.inl (by linarith [hmaZ, show (s : ℤ) ≤ w by exact_mod_cast hsw])
      · exact Or.inr (by linarith [hmbZ, show (t : ℤ) ≤ w by exact_mod_cast htw])
    have h3a' : (x3p : ℤ) = 0 ∨ 3 * (δ 3 - w) ≤ 3 * (x2 : ℤ) + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨
        3 * (x3p : ℤ) + 2 * t + y2 ≤ 2 * w + 1 := by
      by_cases hx0 : x3p = 0
      · exact Or.inl (by exact_mod_cast hx0)
      · have hv := h3a (by omega)
        by_cases hsub : mb + 1 ≤ x3p + t
        · have hv' : δ 3 - w ≤ (x2 : ℤ) + y2 - x3p - t + mb - w := by clear hb4 hb5 htail' h1 h2 hD_1D; omega
          exact Or.inr (Or.inl (by linarith [hv', hmbZ]))
        · have hv' : (x3p : ℤ) + t ≤ mb := by omega
          exact Or.inr (Or.inr (by linarith [hv', hmbZ]))
    have h3b' : (y3p : ℤ) = 0 ∨ 3 * (δ 3 - w) ≤ 2 * (x2 : ℤ) + 3 * y2 - 3 * y3p - 2 * s - w + 1 ∨
        3 * (y3p : ℤ) + 2 * s + x2 ≤ 2 * w + 1 := by
      by_cases hy0 : y3p = 0
      · exact Or.inl (by exact_mod_cast hy0)
      · have hv := h3b (by omega)
        by_cases hsub : ma + 1 ≤ y3p + s
        · have hv' : δ 3 - w ≤ (x2 : ℤ) + y2 - y3p - s + ma - w := by clear hb4 hb5 htail' h1 h2 hD_1D; omega
          exact Or.inr (Or.inl (by linarith [hv', hmaZ]))
        · have hv' : (y3p : ℤ) + s ≤ ma := by omega
          exact Or.inr (Or.inr (by linarith [hv', hmaZ]))
    rcases htail' with ⟨hb1, ht0⟩ | ⟨hD8, ht0, ht5⟩
    · exact k0m_nf_D1D_h3_22_b1 (by exact_mod_cast hD) (by exact_mod_cast hw) hb1 hq2Z hq3Z hq4Z
        (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hyt) (by exact_mod_cast htw)
        (by exact_mod_cast hx2q) (by exact_mod_cast hy2q) hbigZ
        (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
        (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
        (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
        h1 h2m h30 h3a' h3b' hb4 hb5 ht0 hdDZ
    · rcases h2m with h2x | h2y
      · exact k0m_nf_D1D_h3_22_ge8_x2 hD8 (by exact_mod_cast hw) hbZ hq2Z hq3Z hq4Z
          (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hyt) (by exact_mod_cast htw)
          (by exact_mod_cast hx2q) (by exact_mod_cast hy2q) hbigZ
          (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
          (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
          (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
          h1 h2x h30 h3a' h3b' hb4 hb5 ht0 ht5 hdDZ
      · exact k0m_nf_D1D_h3_22_ge8_y2 hD8 (by exact_mod_cast hw) hbZ hq2Z hq3Z hq4Z
          (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hyt) (by exact_mod_cast htw)
          (by exact_mod_cast hx2q) (by exact_mod_cast hy2q) hbigZ
          (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
          (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
          (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
          h1 h2y h30 h3a' h3b' hb4 hb5 ht0 ht5 hdDZ
private lemma k0m_sub1_D1D_h3non22 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (_hb0 : 0 ≤ bstar)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hxs : x2 ≤ s) (_hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (_hyt : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (hx3_x2 : x3p ≤ x2) (_hx3_q3 : x3p ≤ q3) (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hx3_0 : 0 ≤ x3p) (_hy3_0 : 0 ≤ y3p)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1)
    (hd2 : 3 * d2 ≤ t - y2 - w + 1 ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ w - s + 1 - x2))
    (hd3 : 3 * d3 ≤ t - y2 - w + 1 ∨ (w - s + D ≤ x2 + 1 ∧ d3 ≤ w - s + 1 - x2 - x3p))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (htb : bstar ≤ 1 ∨ (8 ≤ D ∧ 5 * tail ≤ -9 * bstar + 55))
    (hdD : 3 * dD ≤ 3 * s - 3 * x2 - 2 * w - 2 ∨ 3 * dD ≤ 3 * t - 3 * y2 - 2 * w - 2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases htb with hb1 | ⟨hD8, ht5⟩ <;> rcases hdD with hD1 | hD1 <;>
    rcases hd2 with h2 | ⟨_, _, h2⟩ <;> rcases hd3 with h3 | ⟨_, h3⟩ <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_sub1_D1D_h3_22_Cb_b1 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hxs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (hyt : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (_hx3_x2 : x3p ≤ x2) (_hx3_q3 : x3p ≤ q3) (_hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hx3_0 : 0 ≤ x3p) (_hy3_0 : 0 ≤ y3p)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1)
    (hd2 : 3 * d2 ≤ t - y2 - w + 1 ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ w - s + 1 - x2))
    (h30 : d3 ≤ x2 + y2 - 1 - w)
    (h3a : d3 ≤ x2 + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ y3p ≤ 2 * w + 2 - (2 * s + x2))
    (h3b : x3p = 0 ∨ 3 * d3 ≤ 3 * x2 + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨ 3 * x3p + 2 * t + y2 ≤ 2 * w + 1)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (hD1 : 3 * dD ≤ 3 * s - 3 * x2 - 2 * w - 2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases hd2 with h2 | ⟨_, _, h2⟩ <;> rcases h3a with h3a | h3a <;> rcases h3b with h3b | h3b | h3b <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_sub1_D1D_h3_22_Cb_ge8 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD8 : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (_hb0 : 0 ≤ bstar)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hxs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (hyt : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (hx3_x2 : x3p ≤ x2) (_hx3_q3 : x3p ≤ q3) (_hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hx3_0 : 0 ≤ x3p) (_hy3_0 : 0 ≤ y3p)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1)
    (hd2 : 3 * d2 ≤ t - y2 - w + 1 ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ w - s + 1 - x2))
    (h30 : d3 ≤ x2 + y2 - 1 - w)
    (h3a : d3 ≤ x2 + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ y3p ≤ 2 * w + 2 - (2 * s + x2))
    (h3b : x3p = 0 ∨ 3 * d3 ≤ 3 * x2 + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨ 3 * x3p + 2 * t + y2 ≤ 2 * w + 1)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (_ht5 : 5 * tail ≤ -9 * bstar + 55) (hD1 : 3 * dD ≤ 3 * s - 3 * x2 - 2 * w - 2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases hd2 with h2 | ⟨_, _, h2⟩ <;> rcases h3a with h3a | h3a <;> rcases h3b with h3b | h3b | h3b <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_sub1_D1D_h3_22_Ca_b1 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hxs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (_hyt : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (_hx3_x2 : x3p ≤ x2) (_hx3_q3 : x3p ≤ q3) (_hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hx3_0 : 0 ≤ x3p) (_hy3_0 : 0 ≤ y3p)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1)
    (hd2 : 3 * d2 ≤ t - y2 - w + 1 ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ w - s + 1 - x2))
    (h30 : d3 ≤ x2 + y2 - 1 - w)
    (h3a : d3 ≤ x2 + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ y3p ≤ 2 * w + 2 - (2 * s + x2))
    (h3b : x3p = 0 ∨ 3 * d3 ≤ 3 * x2 + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨ 3 * x3p + 2 * t + y2 ≤ 2 * w + 1)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (hD1 : 3 * dD ≤ 3 * t - 3 * y2 - 2 * w - 2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases hd2 with h2 | ⟨_, _, h2⟩ <;> rcases h3a with h3a | h3a <;> rcases h3b with h3b | h3b | h3b <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
private lemma k0m_sub1_D1D_h3_22_Ca_ge8 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p : ℤ}
    (hD8 : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (_hb0 : 0 ≤ bstar)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hxs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (_hyt : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 2 ≤ x2 + y2)
    (hx3_x2 : x3p ≤ x2) (_hx3_q3 : x3p ≤ q3) (_hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hx3_0 : 0 ≤ x3p) (_hy3_0 : 0 ≤ y3p)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1)
    (hd2 : 3 * d2 ≤ t - y2 - w + 1 ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ w - s + 1 - x2))
    (h30 : d3 ≤ x2 + y2 - 1 - w)
    (h3a : d3 ≤ x2 + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ y3p ≤ 2 * w + 2 - (2 * s + x2))
    (h3b : x3p = 0 ∨ 3 * d3 ≤ 3 * x2 + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨ 3 * x3p + 2 * t + y2 ≤ 2 * w + 1)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ x2 + y3p - 1 - w ∨ b4 ≤ y2 + x3p - 1 - w)
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x2 + q4 - 1 - w ∧ b5 ≤ x2 + y3p - 1 - w) ∨
      (6 ≤ D ∧ b5 ≤ y2 + q4 - 1 - w ∧ b5 ≤ y2 + x3p - 1 - w) ∨ (6 ≤ D ∧ b5 ≤ x3p + y3p - 1 - w))
    (ht0 : tail ≤ 0) (ht5 : 5 * tail ≤ -9 * bstar + 55) (hD1 : 3 * dD ≤ 3 * t - 3 * y2 - 2 * w - 2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases hd2 with h2 | ⟨_, _, h2⟩ <;> rcases h3a with h3a | h3a <;> rcases h3b with h3b | h3b | h3b <;>
    rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ | ⟨_, h5a, h5b⟩ | ⟨_, h5⟩ <;> linarith
theorem gap2_k0_sub1_yle_D1D {D w bstar s t x2 y2 x3p y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hx2D : D - 1 ≤ x2) (hxs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (hyt : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ gap2Q w bstar 3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - w ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - w ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ δ 2 - w ≤ (w : ℤ) - s + 1 - x2))
    (h3 : (δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - w ∧
        δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - w ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ δ 3 - w ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
             (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
           else -1))))
    (hD_1D : δ D - w ≤ (s : ℤ) - x2 + ((w - 2) / 3 : ℤ) - w ∨ δ D - w ≤ (t : ℤ) - y2 + ((w - 2) / 3 : ℤ) - w) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  rw [k0m_Icc_1_D_split hD (fun h => δ h - (w : ℤ))]
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq2Z : 3 * (gap2Q w bstar 2 : ℤ) ≤ 2 * w + 1 + bstar := by omega
  have hq3Z : 4 * (gap2Q w bstar 3 : ℤ) ≤ 2 * w + 1 + bstar := by omega
  have hq4Z : 5 * (gap2Q w bstar 4 : ℤ) ≤ 2 * w + 1 + bstar := by omega
  have hmbZ : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by omega
  have hbZ : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by omega
  have hx2DZ : (D : ℤ) - 1 ≤ x2 := by omega
  have hbigZ : (w : ℤ) + 2 ≤ x2 + y2 := by omega
  have hd1' : δ 1 - w ≤ -1 := by omega
  have hd2' : 3 * (δ 2 - w) ≤ (t : ℤ) - y2 - w + 1 ∨
      ((w : ℤ) - s + D ≤ x2 + 1 ∧ (t : ℤ) + x2 ≤ s + y2 ∧ δ 2 - w ≤ (w : ℤ) - s + 1 - x2) := by
    rcases h2 with h | ⟨ha, hb', hc⟩
    · exact Or.inl (by linarith [hmbZ])
    · exact Or.inr ⟨by omega, by exact_mod_cast hb', hc⟩
  have hdD' : 3 * (δ D - w) ≤ 3 * (s : ℤ) - 3 * x2 - 2 * w - 2 ∨
      3 * (δ D - w) ≤ 3 * (t : ℤ) - 3 * y2 - 2 * w - 2 := by
    rcases hD_1D with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hx2q : x2 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  obtain ⟨ht0, htb, hb4, hb5⟩ := k0m_extract_45_tail hD hw hb hb7 hx2q hy2q hx3_q3 hy3_q3 δ hmid
  clear hmid hq2 hq3 hq4
  rcases h3 with ⟨h30, h3a, h3b⟩ | h3rest
  · have h3a' : δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨
        (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2) := by
      clear hb4 hb5 ht0 htb hd1' hd2' hdD' h1 h2 hD_1D
      by_cases hpa : 2 * w + 2 - (2 * s + x2) ≤ y3p
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have h3b' : (x3p : ℤ) = 0 ∨ 3 * (δ 3 - w) ≤ 3 * (x2 : ℤ) + 2 * y2 - 3 * x3p - 2 * t - w + 1 ∨
        3 * (x3p : ℤ) + 2 * t + y2 ≤ 2 * w + 1 := by
      clear hb4 hb5 ht0 htb hd1' hd2' hdD' h1 h2 hD_1D
      by_cases hx0 : x3p = 0
      · exact Or.inl (by exact_mod_cast hx0)
      · have hv := h3b (by omega)
        by_cases hsub : mb + 1 ≤ x3p + t
        · have hv' : δ 3 - w ≤ (x2 : ℤ) + y2 - x3p - t + mb - w := by omega
          exact Or.inr (Or.inl (by linarith [hv', hmbZ]))
        · have hv' : (x3p : ℤ) + t ≤ mb := by omega
          exact Or.inr (Or.inr (by linarith [hv', hmbZ]))
    rcases hdD' with hDCb | hDCa
    · rcases htb with hb1 | ⟨hD8, ht5⟩
      · exact k0m_sub1_D1D_h3_22_Cb_b1 (by exact_mod_cast hD) (by exact_mod_cast hw) hb1 hq2Z hq3Z hq4Z
          hx2DZ (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hfit)
          (by exact_mod_cast hyt) (by exact_mod_cast htw) (by exact_mod_cast hy2q) hbigZ
          (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
          (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
          hd1' hd2' h30 h3a' h3b' hb4 hb5 ht0 hDCb
      · exact k0m_sub1_D1D_h3_22_Cb_ge8 hD8 (by exact_mod_cast hw) hbZ (Nat.cast_nonneg _) hq2Z hq3Z hq4Z
          hx2DZ (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hfit)
          (by exact_mod_cast hyt) (by exact_mod_cast htw) (by exact_mod_cast hy2q) hbigZ
          (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
          (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
          hd1' hd2' h30 h3a' h3b' hb4 hb5 ht0 ht5 hDCb
    · rcases htb with hb1 | ⟨hD8, ht5⟩
      · exact k0m_sub1_D1D_h3_22_Ca_b1 (by exact_mod_cast hD) (by exact_mod_cast hw) hb1 hq2Z hq3Z hq4Z
          hx2DZ (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hfit)
          (by exact_mod_cast hyt) (by exact_mod_cast htw) (by exact_mod_cast hy2q) hbigZ
          (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
          (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
          hd1' hd2' h30 h3a' h3b' hb4 hb5 ht0 hDCa
      · exact k0m_sub1_D1D_h3_22_Ca_ge8 hD8 (by exact_mod_cast hw) hbZ (Nat.cast_nonneg _) hq2Z hq3Z hq4Z
          hx2DZ (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hfit)
          (by exact_mod_cast hyt) (by exact_mod_cast htw) (by exact_mod_cast hy2q) hbigZ
          (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
          (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
          hd1' hd2' h30 h3a' h3b' hb4 hb5 ht0 ht5 hDCa
  · have h3r' : 3 * (δ 3 - w) ≤ (t : ℤ) - y2 - w + 1 ∨
        ((w : ℤ) - s + D ≤ x2 + 1 ∧ δ 3 - w ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
      clear hb4 hb5 ht0 htb hd1' hd2' hdD' h1 h2 hD_1D
      rcases h3rest with h | ⟨ha, hb'⟩
      · exact Or.inl (by linarith [hmbZ])
      · exact Or.inr ⟨by omega, hb'⟩
    exact k0m_sub1_D1D_h3non22 (by exact_mod_cast hD) (by exact_mod_cast hw) hbZ (Nat.cast_nonneg _)
      hq2Z hq3Z hq4Z hx2DZ (by exact_mod_cast hxs) (by exact_mod_cast hsw) (by exact_mod_cast hfit)
      (by exact_mod_cast hyt) (by exact_mod_cast htw) (by exact_mod_cast hy2q) hbigZ
      (by exact_mod_cast hx3_x2) (by exact_mod_cast hx3_q3) (by exact_mod_cast hy3_y2) (by exact_mod_cast hy3_q3)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
      (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
      hd1' hd2' h3r' hb4 hb5 ht0 htb hdD'
private lemma k0m_sub2_l02_core {D w bstar q2 q3 q4 s x2 x3 x4 y2 : ℤ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar)
    (hx40 : 0 ≤ x4) (hx43 : x4 ≤ x3) (hx32 : x3 ≤ x2) (hxs : x2 ≤ s)
    (hy2q : y2 ≤ q2) (hbig : w + 1 ≤ x2 + y2)
    (d1 d2 d3 b4 b5 tail dD : ℤ)
    (hd1 : d1 ≤ -1) (hd2a : d2 ≤ s + y2 - 1 - w) (hd2b : d2 ≤ w - s + 1 - x2 - x3 - x4)
    (hd3 : d3 ≤ x2 + y2 - 1 - w)
    (hb4 : b4 ≤ -1 ∨ (b4 ≤ x3 + y2 - 1 - w ∧ b4 ≤ q3 + y2 - 1 - w))
    (hb5 : b5 ≤ 0 ∨ (6 ≤ D ∧ b5 ≤ x4 + y2 - 1 - w ∧ b5 ≤ q4 + y2 - 1 - w))
    (htail : (bstar ≤ 1 ∧ tail ≤ 0) ∨ (8 ≤ D ∧ tail ≤ 0 ∧ 5 * tail ≤ -9 * bstar + 55))
    (hdD : dD ≤ y2 - 1 - w ∨ 3 * dD ≤ w - 2 - 3 * y2) :
    d1 + d2 + d3 + b4 + b5 + tail + dD ≤ 0 := by
  rcases htail with ⟨hb1, ht0⟩ | ⟨hD8, ht0, ht5⟩ <;> rcases hdD with hD1 | hD1 <;>
    rcases hb4 with h4 | ⟨h4a, h4b⟩ <;> rcases hb5 with h5 | ⟨_, h5a, h5b⟩ <;> linarith
theorem gap2_k0_sub2_l02_gt_arith {D w bstar s x2 x3 x4 y2 : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hx43 : x4 ≤ x3) (hx32 : x3 ≤ x2) (hxs : x2 ≤ s) (_hsw : s ≤ w)
    (_hfit : 2 * s + x2 + x3 + x4 ≤ 2 * w + 1)
    (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w < x2 + y2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - w ≤ -1)
    (h2a : δ 2 - w ≤ (s : ℤ) + y2 - 1 - w) (h2b : δ 2 - w ≤ (w : ℤ) - s + 1 - x2 - x3 - x4)
    (h3 : δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - w)
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (((min (if h = 4 then x3 else x4) (gap2Q w bstar (h - 1)) + y2 - 1 : ℕ) : ℤ) - w))
    (hD_bd : δ D - w ≤ (y2 : ℤ) - 1 - w ∨ δ D - w ≤ ((w - 2) / 3 : ℤ) - y2) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  rw [k0m_Icc_1_D_split hD (fun h => δ h - (w : ℤ))]
  have hq2 := gap2Q_mul_le w bstar 2
  have htail := k0m_tail_bound hD hw hb hb7 (f := fun h => δ h - (w : ℤ)) (fun h hh => by
    have hh6 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hm := hmid h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
    refine le_trans hm (max_le (le_max_left _ _) ?_)
    exact le_trans (by omega : (((min (if h = 4 then x3 else x4) (gap2Q w bstar (h - 1)) + y2 - 1 : ℕ) : ℤ) - w) ≤
      (((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)) (le_max_right _ _))
  have hb4 : δ 4 - w ≤ -1 ∨ (δ 4 - w ≤ (x3 : ℤ) + y2 - 1 - w ∧ δ 4 - w ≤ (gap2Q w bstar 3 : ℤ) + y2 - 1 - w) := by
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, ↓reduceIte] at hm
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have hb5 : (if 6 ≤ D then δ 5 - w else 0) ≤ 0 ∨
      ((6 : ℤ) ≤ D ∧ (if 6 ≤ D then δ 5 - w else 0) ≤ (x4 : ℤ) + y2 - 1 - w ∧
        (if 6 ≤ D then δ 5 - w else 0) ≤ (gap2Q w bstar 4 : ℤ) + y2 - 1 - w) := by
    by_cases hD6 : 6 ≤ D
    · rw [if_pos hD6]
      have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
      simp only [show (5 : ℕ) ≠ 4 by decide, show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm
      rcases le_max_iff.mp hm with h | h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by exact_mod_cast hD6, by omega, by omega⟩
    · rw [if_neg hD6]; exact Or.inl le_rfl
  clear hmid
  have htail' : ((bstar : ℤ) ≤ 1 ∧ ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ 0) ∨
      ((8 : ℤ) ≤ D ∧ ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ 0 ∧
        5 * ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w) ≤ -9 * (bstar : ℤ) + 55) := by
    rcases htail with ⟨ha, hb'⟩ | ⟨ha, hb', hc⟩
    · exact Or.inl ⟨by exact_mod_cast ha, hb'⟩
    · exact Or.inr ⟨by exact_mod_cast ha, hb', hc⟩
  clear htail
  have hdD' : δ D - w ≤ (y2 : ℤ) - 1 - w ∨ 3 * (δ D - w) ≤ (w : ℤ) - 2 - 3 * y2 := by
    rcases hD_bd with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hq2Z : 3 * (gap2Q w bstar 2 : ℤ) ≤ 2 * w + 1 + bstar := by omega
  exact k0m_sub2_l02_core (q3 := (gap2Q w bstar 3 : ℤ)) (q4 := (gap2Q w bstar 4 : ℤ))
    (by exact_mod_cast hD) (by exact_mod_cast hw) (by omega) hq2Z
    (Nat.cast_nonneg _) (by exact_mod_cast hx43) (by exact_mod_cast hx32) (by exact_mod_cast hxs)
    (by exact_mod_cast hy2q) (by omega)
    (δ 1 - w) (δ 2 - w) (δ 3 - w) (δ 4 - w) (if 6 ≤ D then δ 5 - w else 0)
    (∑ h ∈ Finset.Icc 6 (D - 1), (δ h - w)) (δ D - w)
    h1 h2a h2b h3 hb4 hb5 htail' hdD'
end Erdos561
end Mod57
