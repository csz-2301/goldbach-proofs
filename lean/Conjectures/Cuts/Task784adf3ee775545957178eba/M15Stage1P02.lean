import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M14Stage1P01

noncomputable section

namespace T784G4.Stage1
namespace MicroBins
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
theorem t0_log_approx {n : ℕ} (h41 : 41 ≤ n) (hnB : n ≤ B) :
    |t0 n - ((M : ℝ) * Real.log (n : ℝ) - ((off + bin n : ℕ) : ℝ))| ≤ 1 / (10 : ℝ) ^ 7 := by
  have hs := bin_spec h41 hnB
  exact t0_log_approx_at n (bin n) rfl hs.1 hs.2.1 hs.2.2 h41 hnB

noncomputable def exactS (i : ℕ) : ℝ :=
  ∑ m ∈ binAtoms i, t0 (2 * m + 1)

theorem corr25_le_val25 {i : ℕ} : corr25 i ≤ val25 i := by
  unfold corr25; rw [Nat.shiftRight_eq_div_pow]
  have hDlt := MicroAnchor.polyD23_lt (i % R) (Nat.mod_lt i (by decide))
  have hmul : val25 i * MicroAnchor.polyD23 (i % R) ≤ 2 ^ 23 * val25 i := by
    rw [mul_comm]; exact Nat.mul_le_mul_right (val25 i) (by omega)
  exact Nat.div_le_of_le_mul hmul

theorem chordA_approx_and_val25_lt {i : ℕ} (hi : i < lenB) :
    val25 i < 2 ^ 31 ∧ |((chordA i : ℝ) / 16) - exactS i| ≤ 1 / 32 + 15 / (10 : ℝ) ^ 6 := by
  by_cases hc0 : cnt i = 0
  · have hEmpty : binAtoms i = ∅ := Finset.card_eq_zero.mp hc0
    have hA0 : chordA i = 0 := by have hle := chordA_le i; rw [hc0, Nat.mul_zero] at hle; exact Nat.eq_zero_of_le_zero hle
    have hS0 : exactS i = 0 := by unfold exactS; rw [hEmpty, Finset.sum_empty]
    have hm0 : momOdd i = 0 := by unfold momOdd; rw [hEmpty, Finset.sum_empty]
    have hv0 : val25 i = 0 := by unfold val25 mom25; rw [hm0, hc0, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]; rfl
    rw [hv0, hA0, hS0]; exact ⟨by decide, by norm_num⟩
  · have hcnt_pos : 0 < cnt i := Nat.pos_of_ne_zero hc0
    have hcnt_le : cnt i ≤ 55 := cnt_le_55 hi
    have hw_pos : 0 < wOdd i := by
      by_contra hw0; push Not at hw0
      have hml : mHi i ≤ mLo i := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hw0)
      have hemp : binAtoms i = ∅ := by
        unfold binAtoms; rw [Finset.filter_eq_empty_iff]
        intro m hm; simp only [Finset.mem_Ico] at hm
        exact absurd (hm.1.trans_lt hm.2) (Nat.not_lt.mpr hml)
      unfold cnt at hc0; rw [hemp, Finset.card_empty] at hc0; exact hc0 rfl
    have hE0_ltB : rawEdge i < B := by
      by_contra hge; push Not at hge
      have h0 : edgeClamped i = B := min_eq_right hge
      have h1 : edgeClamped (i + 1) = B := min_eq_right (hge.trans (rawEdge_step_mono hi))
      unfold wOdd mLo mHi at hw_pos; rw [h0, h1, Nat.sub_self] at hw_pos; exact lt_irrefl 0 hw_pos
    have hE0_eq : edgeClamped i = rawEdge i := min_eq_left hE0_ltB.le
    have hraw0 : rawEdge i = X0_48 i >>> 48 := by unfold rawEdge; rw [ite_eq_left hi]
    let r := r0 + i / R
    let t := i % R
    have ht : t < R := Nat.mod_lt i (by decide)
    have hr3000 : r < 3000 := by
      have : i / R < nRows := (Nat.div_lt_iff_lt_mul (by decide : 0 < R)).mpr (by dsimp [lenB, nRows, R] at *; omega)
      dsimp [r, r0, nRows] at *; omega
    set x0 := Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ))
    set x1 := Real.exp (((off + i + 1 : ℕ) : ℝ) / (M : ℝ))
    set dX := x1 - x0
    have hx0_pos : 0 < x0 := Real.exp_pos _
    have he1_pos : (0 : ℝ) < Real.exp (1 / (M : ℝ)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num [M]))
    have hdX_eq : dX = x0 * (Real.exp (1 / (M : ℝ)) - 1) := by
      dsimp [dX, x1, x0]
      have hadd : (((off + i + 1 : ℕ) : ℝ) / (M : ℝ)) = ((off + i : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
        push_cast; ring
      rw [hadd, Real.exp_add]; ring
    have hdX_pos : 0 < dX := by rw [hdX_eq]; exact mul_pos hx0_pos he1_pos
    have hinv_dX_eq : 1 / dX = (1 / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1))) *
        Real.exp (-((t : ℝ) / (M : ℝ))) := by
      have hexp_eq : x0 = Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M : ℝ)) := by
        dsimp only [x0]; rw [← Real.exp_add]; apply congrArg Real.exp
        have hMR : (M : ℝ) = 140 * (R : ℝ) := by norm_num [M, R]
        have hdm : (r : ℝ) * (R : ℝ) + (t : ℝ) = ((off + i : ℕ) : ℝ) := by
          have := Nat.div_add_mod i R
          exact_mod_cast (show r * R + t = off + i by dsimp [r, t, off]; rw [Nat.add_mul, mul_comm (i / R) R]; omega)
        rw [hMR]; field_simp [show (R : ℝ) ≠ 0 by norm_num [R], show (M : ℝ) ≠ 0 by norm_num [M]]; linarith only [hdm]
      rw [hdX_eq, hexp_eq, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne', he1_pos.ne']
    have hX0 := X0_48_bounds hi
    have hI := MicroAnchor.invRowScale_bounds hr3000
    rw [show ((2 ^ 34 : ℕ) : ℝ) = (2 : ℝ) ^ 34 by rw [Nat.cast_pow, Nat.cast_ofNat]] at hI
    have hD := MicroAnchor.polyD23_bounds ht
    have hfrac_eq : (frac48 i : ℝ) / (2 : ℝ) ^ 48 = ((2 * mLo i + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48 := by
      have hdm := Nat.div_add_mod (X0_48 i) (2 ^ 48)
      have hX_split : X0_48 i = (X0_48 i >>> 48) * 2 ^ 48 + X0_48 i % 2 ^ 48 := by
        rw [Nat.shiftRight_eq_div_pow, mul_comm]; exact hdm.symm
      have hmLo_eq : 2 * mLo i + 1 = edgeClamped i + 1 + edgeClamped i % 2 := by
        unfold mLo; simp only [Nat.shiftRight_eq_div_pow, pow_one]
        generalize edgeClamped i = e; omega
      have hsub : X0_48 i % 2 ^ 48 ≤ (1 + edgeClamped i % 2) * 2 ^ 48 := by
        have hmod := Nat.mod_lt (X0_48 i) (by decide : 0 < 2 ^ 48)
        have h1 : 1 ≤ 1 + edgeClamped i % 2 := Nat.le_add_right 1 _
        calc X0_48 i % 2 ^ 48 ≤ 1 * 2 ^ 48 := by rw [one_mul]; exact hmod.le
          _ ≤ (1 + edgeClamped i % 2) * 2 ^ 48 := Nat.mul_le_mul_right _ h1
      unfold frac48; rw [Nat.cast_sub hsub, hmLo_eq, hE0_eq, hraw0]
      have hX_cast : (X0_48 i : ℝ) = ((X0_48 i >>> 48 : ℕ) : ℝ) * (2 : ℝ) ^ 48 + ((X0_48 i % 2 ^ 48 : ℕ) : ℝ) := by
        exact_mod_cast hX_split
      rw [hX_cast]; push_cast; field_simp [show (2 : ℝ) ^ 48 ≠ 0 by positivity]; ring
    have hI_star_pos : (0 : ℝ) < (2 : ℝ) ^ 34 / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) := by
      positivity

    let S_x0 : ℝ := ∑ m ∈ binAtoms i, (((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX
    have hS_x0_id : S_x0 = (2 * (momOdd i : ℝ) + ((2 * mLo i + 1 : ℕ) : ℝ) * (cnt i : ℝ) -
        ((X0_48 i : ℝ) / (2 : ℝ) ^ 48) * (cnt i : ℝ)) / dX := by
      dsimp only [S_x0]
      rw [← Finset.sum_div]; apply congrArg (· / dX)
      have hconst : (((2 * mLo i + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) * ((binAtoms i).card : ℝ) =
          ∑ _m ∈ binAtoms i, (((2 * mLo i + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsum : ∑ m ∈ binAtoms i, (((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) =
          2 * (∑ m ∈ binAtoms i, ((m - mLo i : ℕ) : ℝ)) +
          (((2 * mLo i + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) * ((binAtoms i).card : ℝ) := by
        rw [Finset.mul_sum, hconst, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlo : mLo i ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
        rw [Nat.cast_sub hmlo]; push_cast; ring
      rw [hsum]; unfold momOdd cnt; push_cast; ring
    have hS_x0_exactS : |S_x0 - exactS i| ≤ (cnt i : ℝ) * (54 / (10 : ℝ) ^ 9) := by
      have hterm : ∀ m ∈ binAtoms i,
          |(((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX - t0 (2 * m + 1)| ≤ 54 / (10 : ℝ) ^ 9 := by
        intro m hm
        have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
        have hcop := (Finset.mem_filter.mp hm).2
        unfold mLo mHi at hIco; simp only [Nat.shiftRight_eq_div_pow, pow_one] at hIco
        have hE0_ge40 : 40 ≤ edgeClamped i := edgeClamped_zero ▸ edgeClamped_mono (Nat.zero_le i) hi.le
        have hE1_leB : edgeClamped (i + 1) ≤ B := min_le_right _ _
        have hgt_e : edgeClamped i < 2 * m + 1 := by generalize edgeClamped i = e0 at hIco ⊢; omega
        have hle_e : 2 * m + 1 ≤ edgeClamped (i + 1) := by generalize edgeClamped (i + 1) = e1 at hIco ⊢; omega
        have h41 : 41 ≤ 2 * m + 1 := lt_of_le_of_lt hE0_ge40 hgt_e
        have hnB : 2 * m + 1 ≤ B := hle_e.trans hE1_leB
        have hbin : bin (2 * m + 1) = i := (bin_eq_iff h41 hnB hi).mpr ⟨hgt_e, hle_e⟩
        have hn_le_x1 : ((2 * m + 1 : ℕ) : ℝ) ≤ x1 := by
          have hi1 : i + 1 < lenB := by
            have := (bin_spec h41 hnB).1; rw [hbin] at this; dsimp [lenB, nRows, R] at *; omega
          have hraw1 : rawEdge (i + 1) = X0_48 (i + 1) >>> 48 := by unfold rawEdge; rw [ite_eq_left hi1]
          have hs1 := (MicroAnchor.shr_bounds 48 (X0_48 (i + 1))).2
          rw [show ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 by norm_num] at hs1
          have hX1 := (X0_48_bounds hi1).2
          rw [show off + (i + 1) = off + i + 1 by omega] at hX1
          exact (show ((2 * m + 1 : ℕ) : ℝ) ≤ (rawEdge (i + 1) : ℝ) by exact_mod_cast (hle_e.trans (min_le_left _ _))).trans (by rw [hraw1]; exact hs1.trans hX1)
        have hn_ge_X0 : (X0_48 i : ℝ) / (2 : ℝ) ^ 48 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
          have hs0 := (MicroAnchor.shr_bounds 48 (X0_48 i)).1
          rw [show ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 by norm_num] at hs0
          have hge : (X0_48 i >>> 48 : ℝ) + 1 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (by rw [← hraw0, ← hE0_eq]; exact hgt_e)
          linarith only [hs0, hge]
        have hgap : (x0 - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX ≤ 54 / (10 : ℝ) ^ 9 := by
          rw [hdX_eq, div_le_iff₀ (mul_pos hx0_pos he1_pos)]
          have h1 : x0 - (X0_48 i : ℝ) / (2 : ℝ) ^ 48 ≤ x0 * (13 / (2 : ℝ) ^ 50) := by linarith only [hX0.1]
          have h2 : (1 / (M : ℝ)) ≤ Real.exp (1 / (M : ℝ)) - 1 := by linarith only [Real.add_one_le_exp (1 / (M : ℝ))]
          have h3 : (13 / (2 : ℝ) ^ 50) ≤ (54 / (10 : ℝ) ^ 9) * (1 / (M : ℝ)) := by
            have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
            have hnat : (13 : ℝ) * (10 : ℝ) ^ 9 * (M : ℝ) ≤ 54 * (2 : ℝ) ^ 50 := by exact_mod_cast nat_13_10p9_M_le
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (mul_pos (by positivity) hMpos)]
            linarith only [hnat]
          have h4 : (13 / (2 : ℝ) ^ 50) ≤ (54 / (10 : ℝ) ^ 9) * (Real.exp (1 / (M : ℝ)) - 1) := by
            have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 54 / (10 : ℝ) ^ 9 by positivity)
            linarith only [h3, this]
          have h5 := mul_le_mul_of_nonneg_left h4 hx0_pos.le
          linarith only [h1, h5, show x0 * ((54 / (10 : ℝ) ^ 9) * (Real.exp (1 / (M : ℝ)) - 1)) = (54 / (10 : ℝ) ^ 9) * (x0 * (Real.exp (1 / (M : ℝ)) - 1)) by ring]
        have hgap_nn : 0 ≤ (x0 - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX :=
          div_nonneg (by linarith only [hX0.2]) hdX_pos.le
        have ht0_eq : t0 (2 * m + 1) = max 0 ((((2 * m + 1 : ℕ) : ℝ) - x0) / dX) := by
          unfold t0; rw [hbin]
          have hle1 : max 0 ((((2 * m + 1 : ℕ) : ℝ) - x0) / dX) ≤ 1 :=
            max_le (by norm_num) ((div_le_one hdX_pos).mpr (by dsimp [dX]; linarith only [hn_le_x1]))
          exact min_eq_right hle1
        rw [ht0_eq, abs_le]
        by_cases hnx : x0 ≤ ((2 * m + 1 : ℕ) : ℝ)
        · rw [max_eq_right (div_nonneg (sub_nonneg.mpr hnx) hdX_pos.le)]
          have hdiff : (((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX -
              (((2 * m + 1 : ℕ) : ℝ) - x0) / dX = (x0 - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX := by ring
          rw [hdiff]; constructor <;> linarith only [hgap, hgap_nn]
        · push Not at hnx
          rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hnx]) hdX_pos.le), sub_zero]
          have hnn : 0 ≤ (((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX :=
            div_nonneg (by linarith only [hn_ge_X0]) hdX_pos.le
          have hle : (((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX ≤
              (x0 - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX :=
            div_le_div_of_nonneg_right (by linarith only [hnx]) hdX_pos.le
          constructor <;> linarith only [hnn, hle, hgap]
      dsimp [S_x0, exactS]
      rw [← Finset.sum_sub_distrib]
      calc |∑ m ∈ binAtoms i, ((((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX - t0 (2 * m + 1))|
          ≤ ∑ m ∈ binAtoms i, |(((2 * m + 1 : ℕ) : ℝ) - (X0_48 i : ℝ) / (2 : ℝ) ^ 48) / dX - t0 (2 * m + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ binAtoms i, (54 / (10 : ℝ) ^ 9) := Finset.sum_le_sum hterm
        _ = (cnt i : ℝ) * (54 / (10 : ℝ) ^ 9) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

    have hfrac_le_dX : (frac48 i : ℝ) / (2 : ℝ) ^ 48 ≤ dX + x0 * (13 / (2 : ℝ) ^ 50) := by
      rw [hfrac_eq]
      have hmlo_le : 2 * mLo i + 1 ≤ edgeClamped (i + 1) := by
        unfold wOdd at hw_pos; unfold mLo at hw_pos ⊢; unfold mHi at hw_pos
        simp only [Nat.shiftRight_eq_div_pow, pow_one] at hw_pos ⊢
        generalize edgeClamped i = e0 at hw_pos ⊢; generalize edgeClamped (i + 1) = e1 at hw_pos ⊢; omega
      have h1 : ((2 * mLo i + 1 : ℕ) : ℝ) ≤ x1 := by
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hcnt_pos
        have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
        have hcop := (Finset.mem_filter.mp hm).2
        unfold mLo mHi at hIco; simp only [Nat.shiftRight_eq_div_pow, pow_one] at hIco
        have hE0_ge40 : 40 ≤ edgeClamped i := edgeClamped_zero ▸ edgeClamped_mono (Nat.zero_le i) hi.le
        have hE1_leB : edgeClamped (i + 1) ≤ B := min_le_right _ _
        have hgt_e : edgeClamped i < 2 * m + 1 := by generalize edgeClamped i = e0 at hIco ⊢; omega
        have hle_e : 2 * m + 1 ≤ edgeClamped (i + 1) := by generalize edgeClamped (i + 1) = e1 at hIco ⊢; omega
        have h41 : 41 ≤ 2 * m + 1 := lt_of_le_of_lt hE0_ge40 hgt_e
        have hnB : 2 * m + 1 ≤ B := hle_e.trans hE1_leB
        have hbin : bin (2 * m + 1) = i := (bin_eq_iff h41 hnB hi).mpr ⟨hgt_e, hle_e⟩
        have hi1 : i + 1 < lenB := by
          have := (bin_spec h41 hnB).1; rw [hbin] at this; dsimp [lenB, nRows, R] at *; omega
        have hraw1 : rawEdge (i + 1) = X0_48 (i + 1) >>> 48 := by unfold rawEdge; rw [ite_eq_left hi1]
        have hs1 := (MicroAnchor.shr_bounds 48 (X0_48 (i + 1))).2
        rw [show ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 by norm_num] at hs1
        have hX1 := (X0_48_bounds hi1).2
        rw [show off + (i + 1) = off + i + 1 by omega] at hX1
        exact (show ((2 * mLo i + 1 : ℕ) : ℝ) ≤ (rawEdge (i + 1) : ℝ) by exact_mod_cast hmlo_le.trans (min_le_left _ _)).trans (by rw [hraw1]; exact hs1.trans hX1)
      dsimp [dX]; linarith only [h1, hX0.1]
    have hoff_no_wrap : (frac48 i * MicroAnchor.invRowScale r) >>> 57 < 2 ^ 26 := by
      have h1 : (((frac48 i * MicroAnchor.invRowScale r) >>> 57 : ℕ) : ℝ) < (2 : ℝ) ^ 26 := by
        have hs := (MicroAnchor.shr_bounds 57 (frac48 i * MicroAnchor.invRowScale r)).2
        have h57 : ((2 ^ 57 : ℕ) : ℝ) = (2 : ℝ) ^ 57 := by norm_num
        rw [h57] at hs
        have hprod : ((frac48 i * MicroAnchor.invRowScale r : ℕ) : ℝ) ≤
            ((dX + x0 * (13 / (2 : ℝ) ^ 50)) * (2 : ℝ) ^ 48) *
            ((2 : ℝ) ^ 34 / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1))) := by
          push_cast; apply mul_le_mul _ hI.2 (by positivity) (by positivity)
          rwa [div_le_iff₀ (by positivity)] at hfrac_le_dX
        have hratio_le : (dX + x0 * (13 / (2 : ℝ) ^ 50)) / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) ≤ 3 / 2 := by
          have hexp_t : Real.exp ((t : ℝ) / (M : ℝ)) ≤ 11 / 10 := by
            have ht_nn : (0 : ℝ) ≤ (t : ℝ) / (M : ℝ) := by positivity
            have ht1 : (t : ℝ) / (M : ℝ) ≤ 1 / 140 := by
              rw [div_le_div_iff₀ (by norm_num [M]) (by norm_num)]
              have htR : (t : ℝ) ≤ (R : ℝ) := by exact_mod_cast ht.le
              have hRM : (R : ℝ) * 140 = (M : ℝ) := by norm_num [R, M]
              linarith only [htR, hRM]
            have hbd := Real.exp_bound (x := (t : ℝ) / (M : ℝ)) (n := 2) (by rw [abs_of_nonneg ht_nn]; linarith only [ht1]) (by decide)
            have hsum : ∑ k ∈ range 2, ((t : ℝ) / (M : ℝ)) ^ k / (k.factorial : ℝ) = 1 + (t : ℝ) / (M : ℝ) := by
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
            rw [hsum, abs_of_nonneg ht_nn] at hbd
            have hup := (abs_sub_le_iff.mp hbd).1
            have hsq : ((t : ℝ) / (M : ℝ)) ^ 2 ≤ (1 / 140 : ℝ) ^ 2 := pow_le_pow_left₀ ht_nn ht1 2
            have h34 : ((Nat.succ 2 : ℕ) : ℝ) / ((2).factorial * (2 : ℕ) : ℝ) = 3 / 4 := by norm_num [Nat.factorial]
            rw [h34] at hup; linarith only [hup, ht1, hsq]
          have hx0_eq : x0 = Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M : ℝ)) := by
            dsimp only [x0]; rw [← Real.exp_add]; apply congrArg Real.exp
            have hMR : (M : ℝ) = 140 * (R : ℝ) := by norm_num [M, R]
            have hdm : (r : ℝ) * (R : ℝ) + (t : ℝ) = ((off + i : ℕ) : ℝ) := by
              have := Nat.div_add_mod i R
              exact_mod_cast (show r * R + t = off + i by dsimp [r, t, off]; rw [Nat.add_mul, mul_comm (i / R) R]; omega)
            rw [hMR]; field_simp [show (R : ℝ) ≠ 0 by norm_num [R], show (M : ℝ) ≠ 0 by norm_num [M]]; linarith only [hdm]
          rw [hdX_eq, hx0_eq, div_le_iff₀ (mul_pos (Real.exp_pos _) he1_pos)]
          have hsmall : (13 / (2 : ℝ) ^ 50) ≤ (1 / 10 : ℝ) * (Real.exp (1 / (M : ℝ)) - 1) := by
            have h1 : 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) - 1 := by linarith only [Real.add_one_le_exp (1 / (M : ℝ))]
            have h2 : (13 / (2 : ℝ) ^ 50) ≤ (1 / 10 : ℝ) * (1 / (M : ℝ)) := by
              have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
              have hnat : (13 : ℝ) * 10 * (M : ℝ) ≤ (2 : ℝ) ^ 50 := by exact_mod_cast nat_13_10_M_le
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (mul_pos (by norm_num) hMpos)]
              linarith only [hnat]
            linarith only [h2, mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 10 by positivity)]
          have hsum_bd : Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M : ℝ)) * (Real.exp (1 / (M : ℝ)) - 1) +
              Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M : ℝ)) * (13 / (2 : ℝ) ^ 50) ≤
              (3 / 2 : ℝ) * (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) := by
            have hpos := mul_pos (Real.exp_pos ((r : ℝ) / 140)) he1_pos
            have hmul1 := mul_le_mul_of_nonneg_left hsmall (mul_pos (Real.exp_pos ((r : ℝ) / 140)) (Real.exp_pos ((t : ℝ) / (M : ℝ)))).le
            have hmul2 := mul_le_mul_of_nonneg_left hexp_t hpos.le
            linarith only [hmul1, hmul2, hpos,
              show Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M : ℝ)) * ((1 / 10 : ℝ) * (Real.exp (1 / (M : ℝ)) - 1)) =
                (1 / 10 : ℝ) * (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1) * Real.exp ((t : ℝ) / (M : ℝ))) by ring,
              show Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M : ℝ)) * (Real.exp (1 / (M : ℝ)) - 1) =
                Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1) * Real.exp ((t : ℝ) / (M : ℝ)) by ring]
          exact hsum_bd
        have hbound : ((frac48 i * MicroAnchor.invRowScale r : ℕ) : ℝ) / (2 : ℝ) ^ 57 ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 25 := by
          refine (div_le_div_of_nonneg_right hprod (by positivity)).trans ?_
          have hpow : (2 : ℝ) ^ 48 * (2 : ℝ) ^ 34 / (2 : ℝ) ^ 57 = (2 : ℝ) ^ 25 := by
            rw [← pow_add, show 48 + 34 = 25 + 57 by decide, pow_add, mul_div_cancel_right₀ _ (by positivity)]
          have : ((dX + x0 * (13 / (2 : ℝ) ^ 50)) * (2 : ℝ) ^ 48) *
              ((2 : ℝ) ^ 34 / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1))) / (2 : ℝ) ^ 57 =
              ((dX + x0 * (13 / (2 : ℝ) ^ 50)) / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1))) * (2 : ℝ) ^ 25 := by
            rw [← hpow]; ring
          rw [this]; exact mul_le_mul_of_nonneg_right hratio_le (by positivity)
        have h26 : (3 / 2 : ℝ) * (2 : ℝ) ^ 25 < (2 : ℝ) ^ 26 := by
          have hp : (2 : ℝ) ^ 26 = 2 * (2 : ℝ) ^ 25 := by rw [pow_succ]; ring
          have hpos25 : (0 : ℝ) < (2 : ℝ) ^ 25 := by positivity
          linarith only [hp, hpos25]
        linarith only [hs, hbound, h26]
      exact_mod_cast h1

    let I_star : ℝ := (2 : ℝ) ^ 34 / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1))
    let V_exact : ℝ := (2 * (momOdd i : ℝ) + (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48)) * (I_star / (2 : ℝ) ^ 34)
    have hV_eq : V_exact * Real.exp (-((t : ℝ) / (M : ℝ))) = S_x0 := by
      have hdX_inv : (2 * (momOdd i : ℝ) + ((2 * mLo i + 1 : ℕ) : ℝ) * (cnt i : ℝ) -
          ((X0_48 i : ℝ) / (2 : ℝ) ^ 48) * (cnt i : ℝ)) / dX =
          (2 * (momOdd i : ℝ) + ((2 * mLo i + 1 : ℕ) : ℝ) * (cnt i : ℝ) -
          ((X0_48 i : ℝ) / (2 : ℝ) ^ 48) * (cnt i : ℝ)) * (1 / dX) := by ring
      dsimp [V_exact, I_star]
      rw [hS_x0_id, hdX_inv, hinv_dX_eq, hfrac_eq]
      field_simp [show (2 : ℝ) ^ 34 ≠ 0 by positivity]; ring
    have hS_x0_le : S_x0 ≤ (cnt i : ℝ) * (1 + 54 / (10 : ℝ) ^ 9) := by
      have hex_le : exactS i ≤ (cnt i : ℝ) := by
        dsimp [exactS]; calc ∑ m ∈ binAtoms i, t0 (2 * m + 1) ≤ ∑ _m ∈ binAtoms i, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => (t0_bounds _).2
          _ = (cnt i : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      have h1 := (abs_le.mp hS_x0_exactS).2; linarith only [h1, hex_le]
    have hV_le : V_exact ≤ (cnt i : ℝ) * (101 / 100 : ℝ) := by
      have ht1 : Real.exp ((t : ℝ) / (M : ℝ)) ≤ 1008 / 1000 := by
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) / (M : ℝ) := by positivity
        have htu : (t : ℝ) / (M : ℝ) ≤ 1 / 140 := by
          rw [div_le_div_iff₀ (by norm_num [M]) (by norm_num)]
          have htR : (t : ℝ) ≤ (R : ℝ) := by exact_mod_cast ht.le
          have hRM : (R : ℝ) * 140 = (M : ℝ) := by norm_num [R, M]
          linarith only [htR, hRM]
        have hbd := Real.exp_bound (x := (t : ℝ) / (M : ℝ)) (n := 2) (by rw [abs_of_nonneg ht_nn]; linarith only [htu]) (by decide)
        have hsum : ∑ k ∈ range 2, ((t : ℝ) / (M : ℝ)) ^ k / (k.factorial : ℝ) = 1 + (t : ℝ) / (M : ℝ) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
        rw [hsum, abs_of_nonneg ht_nn] at hbd
        have hup := (abs_sub_le_iff.mp hbd).1
        have hsq : ((t : ℝ) / (M : ℝ)) ^ 2 ≤ (1 / 140 : ℝ) ^ 2 := pow_le_pow_left₀ ht_nn htu 2
        have h34 : ((Nat.succ 2 : ℕ) : ℝ) / ((2).factorial * (2 : ℕ) : ℝ) = 3 / 4 := by norm_num [Nat.factorial]
        rw [h34] at hup; linarith only [hup, htu, hsq]
      have hV_eq2 : V_exact = S_x0 * Real.exp ((t : ℝ) / (M : ℝ)) := by
        rw [← hV_eq, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hV_eq2]
      have hS_nn : 0 ≤ S_x0 := by
        dsimp only [S_x0]; refine Finset.sum_nonneg fun m hm => div_nonneg ?_ hdX_pos.le
        have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
        unfold mLo at hIco; simp only [Nat.shiftRight_eq_div_pow, pow_one] at hIco
        have hgt_e : edgeClamped i < 2 * m + 1 := by generalize edgeClamped i = e0 at hIco ⊢; omega
        have hs0 := (MicroAnchor.shr_bounds 48 (X0_48 i)).1
        rw [show ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 by norm_num] at hs0
        have hge : (X0_48 i >>> 48 : ℝ) + 1 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (by rw [← hraw0, ← hE0_eq]; exact hgt_e)
        linarith only [hs0, hge]
      have hmul := mul_le_mul hS_x0_le ht1 (Real.exp_pos _).le (by positivity)
      have hcoef : (1 + 54 / (10 : ℝ) ^ 9) * (1008 / 1000 : ℝ) ≤ 101 / 100 := by norm_num
      have hmul2 := mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (α := ℝ) (cnt i))
      linarith only [hmul, hmul2, show (cnt i : ℝ) * (1 + 54 / (10 : ℝ) ^ 9) * (1008 / 1000 : ℝ) = (cnt i : ℝ) * ((1 + 54 / (10 : ℝ) ^ 9) * (1008 / 1000 : ℝ)) by ring]
    have hV_nn : 0 ≤ V_exact := by
      dsimp only [V_exact, I_star]; positivity

    have hI_star_ge : (6 * (10 : ℝ) ^ 7) ≤ I_star := by
      dsimp [I_star]
      rw [le_div_iff₀ (mul_pos (Real.exp_pos _) he1_pos)]
      have hr2919 : (r : ℝ) / 140 ≤ 20 + 86 / 100 := by
        have : r ≤ 2919 := by
          have : i / R < nRows := (Nat.div_lt_iff_lt_mul (by decide : 0 < R)).mpr (by dsimp [lenB, nRows, R] at *; omega)
          dsimp [r, r0, nRows] at *; omega
        have hrR : (r : ℝ) ≤ 2919 := by exact_mod_cast this
        linarith only [hrR]
      have hexp_le : Real.exp ((r : ℝ) / 140) ≤ (12 : ℝ) * (10 : ℝ) ^ 8 := by
        have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith only [Real.exp_one_lt_d9]
        have he20 : Real.exp 20 ≤ (27183 / 10000 : ℝ) ^ 20 := by
          rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 20
        have he086 : Real.exp (86 / 100 : ℝ) ≤ 24 / 10 := by
          have hbd := Real.exp_bound (x := (86 / 100 : ℝ)) (n := 4) (by norm_num) (by decide)
          have hsum : ∑ k ∈ range 4, (86 / 100 : ℝ) ^ k / (k.factorial : ℝ) =
              1 + 86 / 100 + (86 / 100) ^ 2 / 2 + (86 / 100) ^ 3 / 6 := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
          rw [hsum, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 86 / 100)] at hbd
          have hup := (abs_sub_le_iff.mp hbd).1
          have h596 : ((Nat.succ 4 : ℕ) : ℝ) / ((4).factorial * (4 : ℕ) : ℝ) = 5 / 96 := by norm_num [Nat.factorial]
          rw [h596] at hup; norm_num at hup; linarith only [hup]
        have hprod20 : Real.exp (20 + 86 / 100 : ℝ) ≤ (12 : ℝ) * (10 : ℝ) ^ 8 := by
          rw [Real.exp_add]
          have hmul := mul_le_mul he20 he086 (Real.exp_pos _).le (by positivity)
          have hnum : (27183 / 10000 : ℝ) ^ 20 * (24 / 10 : ℝ) ≤ (12 : ℝ) * (10 : ℝ) ^ 8 := by norm_num
          linarith only [hmul, hnum]
        exact (Real.exp_le_exp.mpr hr2919).trans hprod20
      have he1_le : Real.exp (1 / (M : ℝ)) - 1 ≤ 218 / (10 : ℝ) ^ 9 := by
        have hbd := Real.exp_bound (x := (1 / (M : ℝ))) (n := 2) (by norm_num [M]) (by decide)
        have hsum : ∑ k ∈ range 2, (1 / (M : ℝ)) ^ k / (k.factorial : ℝ) = 1 + 1 / (M : ℝ) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
        rw [hsum, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))] at hbd
        have hnum : (1 / (M : ℝ)) + (1 / (M : ℝ)) ^ 2 * ((2 + 1 : ℕ) / ((2).factorial * 2 : ℝ)) ≤ 218 / (10 : ℝ) ^ 9 := by
          norm_num [M, Nat.factorial]
        linarith only [(abs_sub_le_iff.mp hbd).1, hnum]
      have hprod := mul_le_mul hexp_le he1_le he1_pos.le (by positivity)
      have hnum : (6 * (10 : ℝ) ^ 7) * ((12 : ℝ) * (10 : ℝ) ^ 8 * (218 / (10 : ℝ) ^ 9)) ≤ (2 : ℝ) ^ 34 := by
        norm_num
      have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 6 * (10 : ℝ) ^ 7 by positivity)
      linarith only [hmul, hnum]

    have hval_diff : (val25 i : ℝ) / (2 : ℝ) ^ 25 ≤ V_exact ∧
        V_exact - (19 : ℝ) / (10 : ℝ) ^ 7 - ((cnt i : ℝ) + 1) / (2 : ℝ) ^ 25 ≤ (val25 i : ℝ) / (2 : ℝ) ^ 25 := by
      have h25 : (0 : ℝ) < (2 : ℝ) ^ 25 := by positivity
      have hm_s := MicroAnchor.shr_bounds 8 (momOdd i * MicroAnchor.invRowScale r)
      have ho_s := MicroAnchor.shr_bounds 57 (frac48 i * MicroAnchor.invRowScale r)
      rw [show ((2 ^ 8 : ℕ) : ℝ) = (2 : ℝ) ^ 8 by norm_num] at hm_s
      rw [show ((2 ^ 57 : ℕ) : ℝ) = (2 : ℝ) ^ 57 by norm_num] at ho_s
      have hoff_eq : off25 i = (frac48 i * MicroAnchor.invRowScale r) >>> 57 := by
        unfold off25; exact Nat.mod_eq_of_lt hoff_no_wrap
      have hV_I : (2 * (momOdd i : ℝ) + (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48)) *
          ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) ≤ V_exact ∧
          V_exact - (19 : ℝ) / (10 : ℝ) ^ 7 ≤ (2 * (momOdd i : ℝ) + (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48)) *
          ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) := by
        have hI_lo : I_star * (1 - 2 / (6 * (10 : ℝ) ^ 7)) ≤ (MicroAnchor.invRowScale r : ℝ) := by
          have hge2 : I_star * (2 / (6 * (10 : ℝ) ^ 7)) ≥ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hI_star_ge (show (0 : ℝ) ≤ 2 / (6 * (10 : ℝ) ^ 7) by positivity)
            linarith only [hmul, show (6 * (10 : ℝ) ^ 7) * (2 / (6 * (10 : ℝ) ^ 7)) = 2 by ring]
          have hI1 : I_star - 2 < (MicroAnchor.invRowScale r : ℝ) := hI.1
          linarith only [hI1, hge2]
        have hnn : 0 ≤ 2 * (momOdd i : ℝ) + (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48) := by positivity
        constructor
        · dsimp [V_exact]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hI.2 (by positivity)) hnn
        · have h1 : V_exact * (1 - 2 / (6 * (10 : ℝ) ^ 7)) ≤
              (2 * (momOdd i : ℝ) + (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48)) *
                ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) := by
            have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hI_lo (show (0 : ℝ) ≤ (2 : ℝ) ^ 34 by positivity)) hnn
            refine le_trans (le_of_eq ?_) this
            dsimp [V_exact]; ring
          have hcntR : (cnt i : ℝ) ≤ 55 := by exact_mod_cast hcnt_le
          have h2 : V_exact * (2 / (6 * (10 : ℝ) ^ 7)) ≤ 19 / (10 : ℝ) ^ 7 := by
            have hV56 : V_exact ≤ 56 := by linarith only [hV_le, hcntR]
            have hmul := mul_le_mul_of_nonneg_right hV56 (show (0 : ℝ) ≤ 2 / (6 * (10 : ℝ) ^ 7) by positivity)
            have hnum : (56 : ℝ) * (2 / (6 * (10 : ℝ) ^ 7)) ≤ 19 / (10 : ℝ) ^ 7 := by norm_num
            linarith only [hmul, hnum]
          linarith only [h1, h2]
      have hval_cast : (val25 i : ℝ) = (mom25 i : ℝ) + (cnt i : ℝ) * (off25 i : ℝ) := by
        unfold val25; push_cast; rfl
      have hval_hi : (val25 i : ℝ) / (2 : ℝ) ^ 25 ≤
          (2 * (momOdd i : ℝ) + (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48)) *
            ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) := by
        rw [hval_cast, hoff_eq, add_div]
        have h1 : (mom25 i : ℝ) / (2 : ℝ) ^ 25 ≤ 2 * (momOdd i : ℝ) * ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) := by
          unfold mom25
          have := div_le_div_of_nonneg_right hm_s.2 h25.le
          refine this.trans (le_of_eq ?_); push_cast; norm_num; ring
        have h2 : (cnt i : ℝ) * (((frac48 i * MicroAnchor.invRowScale r) >>> 57 : ℕ) : ℝ) / (2 : ℝ) ^ 25 ≤
            (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48) * ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ho_s.2 (Nat.cast_nonneg (α := ℝ) (cnt i))) h25.le
          refine this.trans (le_of_eq ?_); push_cast; norm_num; ring
        linarith only [h1, h2]
      have hval_lo : (2 * (momOdd i : ℝ) + (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48)) *
          ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) - ((cnt i : ℝ) + 1) / (2 : ℝ) ^ 25 ≤
          (val25 i : ℝ) / (2 : ℝ) ^ 25 := by
        rw [hval_cast, hoff_eq, add_div]
        have h1 : 2 * (momOdd i : ℝ) * ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) - 1 / (2 : ℝ) ^ 25 ≤
            (mom25 i : ℝ) / (2 : ℝ) ^ 25 := by
          unfold mom25
          have := div_le_div_of_nonneg_right hm_s.1.le h25.le
          refine le_trans (le_of_eq ?_) this; push_cast; norm_num; ring
        have h2 : (cnt i : ℝ) * ((frac48 i : ℝ) / (2 : ℝ) ^ 48) * ((MicroAnchor.invRowScale r : ℝ) / (2 : ℝ) ^ 34) -
            (cnt i : ℝ) / (2 : ℝ) ^ 25 ≤
            (cnt i : ℝ) * (((frac48 i * MicroAnchor.invRowScale r) >>> 57 : ℕ) : ℝ) / (2 : ℝ) ^ 25 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ho_s.1.le (Nat.cast_nonneg (α := ℝ) (cnt i))) h25.le
          refine le_trans (le_of_eq ?_) this; push_cast; norm_num; ring
        linarith only [h1, h2, show ((cnt i : ℝ) + 1) / (2 : ℝ) ^ 25 = (cnt i : ℝ) / (2 : ℝ) ^ 25 + 1 / (2 : ℝ) ^ 25 by ring]
      exact ⟨hval_hi.trans hV_I.1, by linarith only [hval_lo, hV_I.2]⟩

    have hcorr_le : corr25 i ≤ val25 i := corr25_le_val25
    have hS25_diff : |(S25 i : ℝ) / (2 : ℝ) ^ 25 - S_x0| ≤ 12 / (10 : ℝ) ^ 6 := by
      have h25 : (0 : ℝ) < (2 : ℝ) ^ 25 := by positivity
      have h23 : (0 : ℝ) < (2 : ℝ) ^ 23 := by positivity
      have hS_cast : (S25 i : ℝ) = (val25 i : ℝ) - (corr25 i : ℝ) := by
        unfold S25; exact Nat.cast_sub hcorr_le
      have hcs := MicroAnchor.shr_bounds 23 (val25 i * MicroAnchor.polyD23 t)
      rw [show ((2 ^ 23 : ℕ) : ℝ) = (2 : ℝ) ^ 23 by norm_num] at hcs
      have hcorr_lo : (val25 i : ℝ) / (2 : ℝ) ^ 25 * ((MicroAnchor.polyD23 t : ℝ) / (2 : ℝ) ^ 23) - 1 / (2 : ℝ) ^ 25 ≤
          (corr25 i : ℝ) / (2 : ℝ) ^ 25 := by
        unfold corr25
        have := div_le_div_of_nonneg_right hcs.1.le h25.le
        refine le_trans (le_of_eq ?_) this; push_cast; ring
      have hcorr_hi : (corr25 i : ℝ) / (2 : ℝ) ^ 25 ≤
          (val25 i : ℝ) / (2 : ℝ) ^ 25 * ((MicroAnchor.polyD23 t : ℝ) / (2 : ℝ) ^ 23) := by
        unfold corr25
        have := div_le_div_of_nonneg_right hcs.2 h25.le
        refine this.trans (le_of_eq ?_); push_cast; ring
      have hcntR : (cnt i : ℝ) ≤ 55 := by exact_mod_cast hcnt_le
      have hV56 : V_exact ≤ 56 := by linarith only [hV_le, hcntR]
      have hval56 : (val25 i : ℝ) / (2 : ℝ) ^ 25 ≤ 56 := hval_diff.1.trans hV56
      have hval_nn : 0 ≤ (val25 i : ℝ) / (2 : ℝ) ^ 25 := by positivity
      have hD_pair := abs_le.mp hD
      have hexp_le1 : Real.exp (-((t : ℝ) / (M : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hexp_pos : 0 < Real.exp (-((t : ℝ) / (M : ℝ))) := Real.exp_pos _
      have hS_decomp : (S25 i : ℝ) / (2 : ℝ) ^ 25 - S_x0 =
          ((val25 i : ℝ) / (2 : ℝ) ^ 25 - V_exact) * Real.exp (-((t : ℝ) / (M : ℝ))) +
          ((val25 i : ℝ) / (2 : ℝ) ^ 25 * (1 - Real.exp (-((t : ℝ) / (M : ℝ)))) - (corr25 i : ℝ) / (2 : ℝ) ^ 25) := by
        rw [hS_cast, sub_div, ← hV_eq]; ring
      rw [hS_decomp, abs_le]
      have he1 : -(36 / (10 : ℝ) ^ 7) ≤ ((val25 i : ℝ) / (2 : ℝ) ^ 25 - V_exact) * Real.exp (-((t : ℝ) / (M : ℝ))) ∧
          ((val25 i : ℝ) / (2 : ℝ) ^ 25 - V_exact) * Real.exp (-((t : ℝ) / (M : ℝ))) ≤ 0 := by
        have hlo_v : -(36 / (10 : ℝ) ^ 7) ≤ (val25 i : ℝ) / (2 : ℝ) ^ 25 - V_exact := by
          have hc56 : ((cnt i : ℝ) + 1) / (2 : ℝ) ^ 25 ≤ 56 / (2 : ℝ) ^ 25 :=
            div_le_div_of_nonneg_right (by linarith only [hcntR]) h25.le
          have hnum56 : (56 : ℝ) / (2 : ℝ) ^ 25 ≤ 17 / (10 : ℝ) ^ 7 := by norm_num
          linarith only [hval_diff.2, hc56, hnum56]
        have hlo_mul : -(36 / (10 : ℝ) ^ 7) ≤ ((val25 i : ℝ) / (2 : ℝ) ^ 25 - V_exact) * Real.exp (-((t : ℝ) / (M : ℝ))) := by
          have hm1 := mul_le_mul_of_nonneg_right hlo_v hexp_pos.le
          have hm2 : -(36 / (10 : ℝ) ^ 7) ≤ -(36 / (10 : ℝ) ^ 7) * Real.exp (-((t : ℝ) / (M : ℝ))) := by
            have := mul_le_mul_of_nonneg_left hexp_le1 (show (0 : ℝ) ≤ 36 / (10 : ℝ) ^ 7 by positivity)
            linarith only [this]
          linarith only [hm1, hm2]
        exact ⟨hlo_mul, mul_nonpos_of_nonpos_of_nonneg (by linarith only [hval_diff.1]) hexp_pos.le⟩
      have he2 : |((val25 i : ℝ) / (2 : ℝ) ^ 25 * (1 - Real.exp (-((t : ℝ) / (M : ℝ)))) -
          (corr25 i : ℝ) / (2 : ℝ) ^ 25)| ≤ 84 / (10 : ℝ) ^ 7 := by
        rw [abs_le]
        have h56D : (56 : ℝ) * ((125 / 100 : ℝ) / (2 : ℝ) ^ 23) + 1 / (2 : ℝ) ^ 25 ≤ 84 / (10 : ℝ) ^ 7 := by norm_num
        have hD_err_hi := mul_le_mul_of_nonneg_left hD_pair.2 hval_nn
        have hD_err_lo := mul_le_mul_of_nonneg_left hD_pair.1 hval_nn
        have hval_D := mul_le_mul_of_nonneg_right hval56 (show (0 : ℝ) ≤ (125 / 100 : ℝ) / (2 : ℝ) ^ 23 by positivity)
        constructor <;> linarith only [hD_err_hi, hD_err_lo, hcorr_lo, hcorr_hi, hval_D, h56D]
      have he2p := abs_le.mp he2
      constructor <;> linarith only [he1.1, he1.2, he2p.1, he2p.2]

    have hS25_ex : |(S25 i : ℝ) / (2 : ℝ) ^ 25 - exactS i| ≤ 15 / (10 : ℝ) ^ 6 := by
      have hcntR : (cnt i : ℝ) ≤ 55 := by exact_mod_cast hcnt_le
      have h1 : |S_x0 - exactS i| ≤ 3 / (10 : ℝ) ^ 6 := by
        calc |S_x0 - exactS i| ≤ (cnt i : ℝ) * (54 / (10 : ℝ) ^ 9) := hS_x0_exactS
          _ ≤ 55 * (54 / (10 : ℝ) ^ 9) := mul_le_mul_of_nonneg_right hcntR (by positivity)
          _ ≤ 3 / (10 : ℝ) ^ 6 := by norm_num
      have htri := abs_add_le ((S25 i : ℝ) / (2 : ℝ) ^ 25 - S_x0) (S_x0 - exactS i)
      rw [sub_add_sub_cancel] at htri
      linarith only [htri, hS25_diff, h1]
    have hS25_lt : (S25 i + 2 ^ 20) >>> 21 < 2 ^ 12 := by
      have hR : (((S25 i + 2 ^ 20) >>> 21 : ℕ) : ℝ) < (2 : ℝ) ^ 12 := by
        have hs := (MicroAnchor.shr_bounds 21 (S25 i + 2 ^ 20)).2
        rw [show ((2 ^ 21 : ℕ) : ℝ) = (2 : ℝ) ^ 21 by norm_num] at hs
        have hS57 : (S25 i : ℝ) / (2 : ℝ) ^ 25 ≤ 57 := by
          have hex_le : exactS i ≤ 55 := by
            dsimp [exactS]
            calc ∑ m ∈ binAtoms i, t0 (2 * m + 1) ≤ ∑ _m ∈ binAtoms i, (1 : ℝ) :=
                Finset.sum_le_sum fun m _ => (t0_bounds _).2
              _ = (cnt i : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
              _ ≤ 55 := by exact_mod_cast hcnt_le
          linarith only [(abs_le.mp hS25_ex).2, hex_le]
        have hS_bd : (S25 i : ℝ) ≤ 57 * (2 : ℝ) ^ 25 := by rwa [div_le_iff₀ (by positivity)] at hS57
        have hcast : ((S25 i + 2 ^ 20 : ℕ) : ℝ) = (S25 i : ℝ) + (2 : ℝ) ^ 20 := by push_cast; norm_num
        rw [hcast] at hs
        have hnum : (57 * (2 : ℝ) ^ 25 + (2 : ℝ) ^ 20) / (2 : ℝ) ^ 21 < (2 : ℝ) ^ 12 := by norm_num
        have hdiv := div_le_div_of_nonneg_right (show (S25 i : ℝ) + (2 : ℝ) ^ 20 ≤ 57 * (2 : ℝ) ^ 25 + (2 : ℝ) ^ 20 by linarith only [hS_bd]) (show (0 : ℝ) ≤ (2 : ℝ) ^ 21 by positivity)
        exact lt_of_le_of_lt (hs.trans hdiv) hnum
      exact_mod_cast hR
    let rawA : ℕ := (S25 i + 2 ^ 20) >>> 21
    have hA_eq : chordA i = min rawA (16 * cnt i) := by
      unfold chordA; rw [Nat.mod_eq_of_lt hS25_lt]
    have hraw_round : |(rawA : ℝ) / 16 - (S25 i : ℝ) / (2 : ℝ) ^ 25| ≤ 1 / 32 := by
      have hs := MicroAnchor.shr_bounds 21 (S25 i + 2 ^ 20)
      rw [show ((2 ^ 21 : ℕ) : ℝ) = (2 : ℝ) ^ 21 by norm_num] at hs
      have hcast : ((S25 i + 2 ^ 20 : ℕ) : ℝ) = (S25 i : ℝ) + (2 : ℝ) ^ 20 := by push_cast; norm_num
      rw [hcast] at hs
      have h1 : ((S25 i : ℝ) + (2 : ℝ) ^ 20) / (2 : ℝ) ^ 21 / 16 = (S25 i : ℝ) / (2 : ℝ) ^ 25 + 1 / 32 := by
        norm_num; ring
      dsimp [rawA]; rw [abs_le]; constructor <;> linarith only [hs.1, hs.2, h1]
    have hex_bounds : 0 ≤ exactS i ∧ exactS i ≤ (cnt i : ℝ) := by
      dsimp [exactS]; constructor
      · exact Finset.sum_nonneg fun m _ => (t0_bounds _).1
      · calc ∑ m ∈ binAtoms i, t0 (2 * m + 1) ≤ ∑ _m ∈ binAtoms i, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => (t0_bounds _).2
          _ = (cnt i : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hraw_ex : |(rawA : ℝ) / 16 - exactS i| ≤ 1 / 32 + 15 / (10 : ℝ) ^ 6 := by
      have htri := abs_add_le ((rawA : ℝ) / 16 - (S25 i : ℝ) / (2 : ℝ) ^ 25) ((S25 i : ℝ) / (2 : ℝ) ^ 25 - exactS i)
      rw [sub_add_sub_cancel] at htri; linarith only [htri, hraw_round, hS25_ex]
    have hval31 : val25 i < 2 ^ 31 := by
      have hV56 : V_exact ≤ 56 := by
        have hcntR : (cnt i : ℝ) ≤ 55 := by exact_mod_cast hcnt_le
        linarith only [hV_le, hcntR]
      have hval56 : (val25 i : ℝ) / (2 : ℝ) ^ 25 ≤ 56 := hval_diff.1.trans hV56
      have h25p : (0 : ℝ) < (2 : ℝ) ^ 25 := by positivity
      have hle : (val25 i : ℝ) ≤ 56 * (2 : ℝ) ^ 25 := (div_le_iff₀ h25p).mp hval56
      have h31 : (56 : ℝ) * (2 : ℝ) ^ 25 < (2 : ℝ) ^ 31 := by
        rw [show (2 : ℝ) ^ 31 = 64 * (2 : ℝ) ^ 25 by rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]]
        linarith only [h25p]
      have hltR : (val25 i : ℝ) < ((2 ^ 31 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; linarith only [hle, h31]
      exact_mod_cast hltR
    refine ⟨hval31, ?_⟩
    rw [hA_eq]
    by_cases hle : rawA ≤ 16 * cnt i
    · rw [min_eq_left hle]; exact hraw_ex
    · push Not at hle
      rw [min_eq_right hle.le]
      have hcl : ((16 * cnt i : ℕ) : ℝ) / 16 = (cnt i : ℝ) := by push_cast; ring
      rw [hcl, abs_of_nonneg (sub_nonneg.mpr hex_bounds.2)]
      have hgt : (cnt i : ℝ) ≤ (rawA : ℝ) / 16 := by
        have h16 : ((16 * cnt i : ℕ) : ℝ) ≤ (rawA : ℝ) := by exact_mod_cast hle.le
        push_cast at h16; linarith only [h16]
      linarith only [(abs_le.mp hraw_ex).2, hgt]

theorem val25_lt {i : ℕ} (hi : i < lenB) : val25 i < 2 ^ 31 :=
  (chordA_approx_and_val25_lt hi).1

theorem chordA_approx {i : ℕ} (hi : i < lenB) :
    |((chordA i : ℝ) / 16) - exactS i| ≤ 1 / 32 + 15 / (10 : ℝ) ^ 6 :=
  (chordA_approx_and_val25_lt hi).2

noncomputable def theta (n : ℕ) : ℝ :=
  if ¬ n.Coprime wheel then t0 n
  else
    let i := bin n
    let target : ℝ := (chordA i : ℝ) / 16
    let S : ℝ := exactS i
    let c : ℝ := (cnt i : ℝ)
    if target ≥ S then
      if c - S = 0 then t0 n
      else t0 n + (target - S) * ((1 - t0 n) / (c - S))
    else
      if S = 0 then t0 n
      else t0 n * (target / S)

theorem div2_mem_binAtoms {n : ℕ} (h41 : 41 ≤ n) (hnB : n ≤ B) (hcop : n.Coprime wheel) :
    n / 2 ∈ binAtoms (bin n) := by
  have hodd := coprime_wheel_odd hcop
  have hs := bin_spec h41 hnB
  have hn_eq : 2 * (n / 2) + 1 = n := by omega
  unfold binAtoms
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨?_, by rw [hn_eq]; exact hcop⟩
  unfold mLo mHi; simp only [Nat.shiftRight_eq_div_pow, pow_one]
  generalize edgeClamped (bin n) = e0 at hs ⊢
  generalize edgeClamped (bin n + 1) = e1 at hs ⊢
  omega

theorem theta_bounds_and_close {n : ℕ} (h41 : 41 ≤ n) (hnB : n ≤ B) :
    (0 ≤ theta n ∧ theta n ≤ 1) ∧ |theta n - t0 n| ≤ 1 / 32 + 15 / (10 : ℝ) ^ 6 := by
  have hs := bin_spec h41 hnB
  have hi : bin n < lenB := by
    have h1 := hs.1
    generalize bin n = b at h1 ⊢; dsimp [lenB, nRows, R] at h1 ⊢; omega
  have ht := t0_bounds n
  by_cases hcop : n.Coprime wheel
  · have hmem : n / 2 ∈ binAtoms (bin n) := div2_mem_binAtoms h41 hnB hcop
    have hodd := coprime_wheel_odd hcop
    have hn_eq : 2 * (n / 2) + 1 = n := by omega
    have hA_le : (chordA (bin n) : ℝ) / 16 ≤ (cnt (bin n) : ℝ) := by
      have : chordA (bin n) ≤ 16 * cnt (bin n) := min_le_right _ _
      have hR : (chordA (bin n) : ℝ) ≤ 16 * (cnt (bin n) : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hA_nn : (0 : ℝ) ≤ (chordA (bin n) : ℝ) / 16 := by positivity
    have happrox := chordA_approx hi
    unfold theta; rw [ite_eq_right (not_not.mpr hcop)]; dsimp only
    set i := bin n; set target := (chordA i : ℝ) / 16; set S := exactS i; set c := (cnt i : ℝ)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ => (t0_bounds _).1
    have hS_le : S ≤ c := by
      dsimp [S, exactS, c, cnt]
      calc ∑ m ∈ binAtoms i, t0 (2 * m + 1) ≤ ∑ _m ∈ binAtoms i, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => (t0_bounds _).2
        _ = ((binAtoms i).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have ht0_le_S : t0 n ≤ S := by
      have h1 := Finset.single_le_sum (f := fun m => t0 (2 * m + 1))
        (fun m _ => (t0_bounds _).1) hmem
      rwa [hn_eq] at h1
    have h1mt0_le_cS : 1 - t0 n ≤ c - S := by
      have hcs_eq : c - S = ∑ m ∈ binAtoms i, (1 - t0 (2 * m + 1)) := by
        dsimp [S, exactS, c, cnt]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcs_eq]
      have h1 := Finset.single_le_sum (f := fun m => 1 - t0 (2 * m + 1))
        (fun m _ => sub_nonneg.mpr (t0_bounds _).2) hmem
      rwa [hn_eq] at h1
    have happrox_t : |target - S| ≤ 1 / 32 + 15 / (10 : ℝ) ^ 6 := happrox
    have hA_le_t : target ≤ c := hA_le
    have hA_nn_t : 0 ≤ target := hA_nn
    by_cases hge : target ≥ S
    · rw [ite_eq_left hge]
      by_cases hcs : c - S = 0
      · rw [ite_eq_left hcs]; exact ⟨ht, by simp; positivity⟩
      · rw [ite_eq_right hcs]
        have hcs_pos : 0 < c - S := lt_of_le_of_ne (sub_nonneg.mpr hS_le) (Ne.symm hcs)
        have hfrac_le1 : (target - S) / (c - S) ≤ 1 := (div_le_one hcs_pos).mpr (by linarith only [hA_le_t])
        have hfrac_nn : 0 ≤ (target - S) / (c - S) := div_nonneg (by linarith only [hge]) hcs_pos.le
        have hterm_eq : (target - S) * ((1 - t0 n) / (c - S)) = ((target - S) / (c - S)) * (1 - t0 n) := by ring
        have h1mt_nn : 0 ≤ 1 - t0 n := sub_nonneg.mpr ht.2
        refine ⟨⟨by rw [hterm_eq]; linarith only [ht.1, mul_nonneg hfrac_nn h1mt_nn],
          by rw [hterm_eq]; linarith only [mul_le_of_le_one_left h1mt_nn hfrac_le1]⟩, ?_⟩
        rw [add_sub_cancel_left]
        have hratio_le1 : (1 - t0 n) / (c - S) ≤ 1 := (div_le_one hcs_pos).mpr h1mt0_le_cS
        have hratio_nn : 0 ≤ (1 - t0 n) / (c - S) := div_nonneg h1mt_nn hcs_pos.le
        rw [abs_of_nonneg (mul_nonneg (by linarith only [hge]) hratio_nn)]
        have h1 : (target - S) * ((1 - t0 n) / (c - S)) ≤ target - S :=
          mul_le_of_le_one_right (by linarith only [hge]) hratio_le1
        linarith only [h1, (abs_le.mp happrox_t).2]
    · rw [ite_eq_right hge]
      have hS_pos : 0 < S := by linarith only [hge, hA_nn_t]
      rw [ite_eq_right hS_pos.ne']
      have hfrac_le1 : target / S ≤ 1 := (div_le_one hS_pos).mpr (by linarith only [hge])
      have hfrac_nn : 0 ≤ target / S := div_nonneg hA_nn_t hS_pos.le
      refine ⟨⟨mul_nonneg ht.1 hfrac_nn, (mul_le_of_le_one_right ht.1 hfrac_le1).trans ht.2⟩, ?_⟩
      have hdiff : t0 n * (target / S) - t0 n = -((S - target) * (t0 n / S)) := by
        field_simp [hS_pos.ne']; ring
      rw [hdiff, abs_neg]
      have hratio_le1 : t0 n / S ≤ 1 := (div_le_one hS_pos).mpr ht0_le_S
      have hratio_nn : 0 ≤ t0 n / S := div_nonneg ht.1 hS_pos.le
      rw [abs_of_nonneg (mul_nonneg (by linarith only [hge]) hratio_nn)]
      have h1 : (S - target) * (t0 n / S) ≤ S - target :=
        mul_le_of_le_one_right (by linarith only [hge]) hratio_le1
      linarith only [h1, (abs_le.mp happrox_t).1]
  · unfold theta; rw [ite_eq_left hcop]
    exact ⟨ht, by simp; positivity⟩

theorem bin_log_spec {n : ℕ} (h41 : 41 ≤ n) (hnB : n ≤ B) :
    |(((off + bin n : ℕ) : ℝ) + theta n) - (M : ℝ) * Real.log (n : ℝ)| ≤ eps1 := by
  have h1 := (theta_bounds_and_close h41 hnB).2
  have h2 := t0_log_approx h41 hnB
  have htri := abs_add_le (theta n - t0 n) (t0 n - ((M : ℝ) * Real.log (n : ℝ) - ((off + bin n : ℕ) : ℝ)))
  have heq : (theta n - t0 n) + (t0 n - ((M : ℝ) * Real.log (n : ℝ) - ((off + bin n : ℕ) : ℝ))) =
      (((off + bin n : ℕ) : ℝ) + theta n) - (M : ℝ) * Real.log (n : ℝ) := by ring
  rw [heq] at htri
  have hnum : (1 : ℝ) / 32 + 15 / (10 : ℝ) ^ 6 + 1 / (10 : ℝ) ^ 7 ≤ eps1 := by norm_num [eps1]
  linarith only [htri, h1, h2, hnum]

theorem sum_theta_binAtoms {i : ℕ} (hi : i < lenB) :
    ∑ m ∈ binAtoms i, theta (2 * m + 1) = (chordA i : ℝ) / 16 := by
  by_cases hcnt0 : cnt i = 0
  · have hemp : binAtoms i = ∅ := Finset.card_eq_zero.mp hcnt0
    have hA0 : chordA i = 0 := by
      have hle : chordA i ≤ 16 * cnt i := min_le_right _ _
      rw [hcnt0, Nat.mul_zero] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [hemp, hA0, Finset.sum_empty, Nat.cast_zero, zero_div]
  · have hE0_ge40 : 40 ≤ edgeClamped i := edgeClamped_zero ▸ edgeClamped_mono (Nat.zero_le i) hi.le
    have hE1_leB : edgeClamped (i + 1) ≤ B := min_le_right _ _
    have hmem_prop : ∀ m ∈ binAtoms i, (2 * m + 1).Coprime wheel ∧ bin (2 * m + 1) = i := by
      intro m hm
      have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hcop := (Finset.mem_filter.mp hm).2
      unfold mLo mHi at hIco; simp only [Nat.shiftRight_eq_div_pow, pow_one] at hIco
      have hgt : edgeClamped i < 2 * m + 1 := by
        generalize edgeClamped i = e0 at hIco ⊢; omega
      have hle : 2 * m + 1 ≤ edgeClamped (i + 1) := by
        generalize edgeClamped (i + 1) = e1 at hIco ⊢; omega
      have h41 : 41 ≤ 2 * m + 1 := lt_of_le_of_lt hE0_ge40 hgt
      have hnB : 2 * m + 1 ≤ B := hle.trans hE1_leB
      exact ⟨hcop, (bin_eq_iff h41 hnB hi).mpr ⟨hgt, hle⟩⟩
    set target : ℝ := (chordA i : ℝ) / 16
    set S : ℝ := exactS i
    set c : ℝ := (cnt i : ℝ)
    have hA_le : target ≤ c := by
      have : chordA i ≤ 16 * cnt i := min_le_right _ _
      have hR : (chordA i : ℝ) ≤ 16 * (cnt i : ℝ) := by exact_mod_cast this
      dsimp [target, c]; linarith only [hR]
    have hA_nn : 0 ≤ target := by dsimp [target]; positivity
    have hS_le : S ≤ c := by
      dsimp [S, exactS, c, cnt]
      calc ∑ m ∈ binAtoms i, t0 (2 * m + 1) ≤ ∑ _m ∈ binAtoms i, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => (t0_bounds _).2
        _ = ((binAtoms i).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have htheta_eq : ∀ m ∈ binAtoms i, theta (2 * m + 1) =
        if target ≥ S then
          if c - S = 0 then t0 (2 * m + 1)
          else t0 (2 * m + 1) + (target - S) * ((1 - t0 (2 * m + 1)) / (c - S))
        else
          if S = 0 then t0 (2 * m + 1)
          else t0 (2 * m + 1) * (target / S) := by
      intro m hm
      obtain ⟨hcop, hbin⟩ := hmem_prop m hm
      unfold theta; rw [ite_eq_right (not_not.mpr hcop)]; dsimp only; rw [hbin]
    rw [Finset.sum_congr rfl htheta_eq]
    by_cases hge : target ≥ S
    · simp only [hge, ↓reduceIte]
      by_cases hcs : c - S = 0
      · simp only [hcs, ↓reduceIte]
        have : target = S := by linarith only [hge, hA_le, hcs]
        exact this.symm
      · simp only [hcs, ↓reduceIte]
        rw [Finset.sum_add_distrib]
        have hS_def : ∑ m ∈ binAtoms i, t0 (2 * m + 1) = S := rfl
        have hsum2 : ∑ m ∈ binAtoms i, (target - S) * ((1 - t0 (2 * m + 1)) / (c - S)) = target - S := by
          have hfac : ∀ m ∈ binAtoms i, (target - S) * ((1 - t0 (2 * m + 1)) / (c - S)) =
              ((target - S) / (c - S)) * (1 - t0 (2 * m + 1)) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          change ((target - S) / (c - S)) * (c - S) = target - S
          exact div_mul_cancel₀ _ hcs
        rw [hS_def, hsum2]; ring
    · simp only [hge, ↓reduceIte]
      have hS_pos : 0 < S := by linarith only [hge, hA_nn]
      simp only [hS_pos.ne', ↓reduceIte]
      rw [← Finset.sum_mul]
      change S * (target / S) = target
      exact mul_div_cancel₀ _ hS_pos.ne'

theorem h1Fn_spec {i : ℕ} (hi : i < lenB) :
    ((h1Fn i : ℝ) / (qSplit : ℝ)) =
      (∑ a : Atom B with bin (atomVal a) = i, (1 - theta (atomVal a))) +
      (∑ a : Atom B with bin (atomVal a) + 1 = i, theta (atomVal a)) := by
  have h1 : ∑ a : Atom B with bin (atomVal a) = i, (1 - theta (atomVal a)) = (loBin i : ℝ) / 16 := by
    rw [sum_atom_bin_eq_binAtoms hi (fun n => 1 - theta n), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, sum_theta_binAtoms hi]
    have hle : chordA i ≤ 16 * cnt i := min_le_right _ _
    have hcast : ((loBin i : ℕ) : ℝ) = 16 * (cnt i : ℝ) - (chordA i : ℝ) := by
      unfold loBin; rw [Nat.cast_sub hle]; push_cast; ring
    rw [hcast]; unfold cnt; ring
  have h2 : ∑ a : Atom B with bin (atomVal a) + 1 = i, theta (atomVal a) =
      ((if i = 0 then 0 else chordA (i - 1) : ℕ) : ℝ) / 16 := by
    by_cases h0 : i = 0
    · subst h0; simp only [ite_true, Nat.cast_zero, zero_div]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha; exact absurd ha.2 (Nat.succ_ne_zero _)
    · rw [ite_eq_right h0]
      have hfilt : (Finset.univ.filter fun a : Atom B => bin (atomVal a) + 1 = i) =
          (Finset.univ.filter fun a : Atom B => bin (atomVal a) = i - 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize bin (atomVal a) = b; omega
      rw [hfilt, sum_atom_bin_eq_binAtoms (by omega) theta, sum_theta_binAtoms (by omega)]
  rw [h1, h2]
  unfold h1Fn; rw [ite_eq_left hi]; dsimp [qSplit]; push_cast; ring

theorem sum_shift_general (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ) (hf : f (N - 1) = 0) :
    ∑ i ∈ range N, (if i = 0 then 0 else f (i - 1)) = ∑ i ∈ range N, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Nat.succ_eq_add_one] at hf ⊢
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, add_zero]
  rw [Nat.add_sub_cancel] at hf
  rw [hf, add_zero]

theorem sum_h1Fn_eq_16_sum_cnt_aux (N : ℕ) (hN : 0 < N)
    (h1 lo ch cn : ℕ → ℕ)
    (hstep : ∀ i < N, h1 i = lo i + (if i = 0 then 0 else ch (i - 1)))
    (hadd : ∀ i, lo i + ch i = 16 * cn i)
    (hlast : ch (N - 1) = 0) :
    ∑ i ∈ range N, h1 i = 16 * ∑ i ∈ range N, cn i := by
  have hsplit : ∑ i ∈ range N, h1 i =
      (∑ i ∈ range N, lo i) + ∑ i ∈ range N, (if i = 0 then 0 else ch (i - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.mp hi)
  have hshift : ∑ i ∈ range N, (if i = 0 then 0 else ch (i - 1)) = ∑ i ∈ range N, ch i :=
    sum_shift_general N hN ch hlast
  rw [hsplit, hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hadd i

theorem sum_h1Fn_eq_16_sum_cnt :
    ∑ i ∈ range lenB, h1Fn i = 16 * ∑ i ∈ range lenB, cnt i :=
  sum_h1Fn_eq_16_sum_cnt_aux lenB (by dsimp [lenB, nRows, R]; omega) h1Fn loBin chordA cnt
    (fun i hi => by unfold h1Fn; exact ite_eq_left hi)
    (fun i => by unfold loBin; exact Nat.sub_add_cancel (chordA_le i))
    chordA_last_zero

theorem sum_cnt_eq_atom_card_aux (N B' w : ℕ) (cn bfn : ℕ → ℕ)
    (hcard : ∀ i < N, cn i = ((Finset.Icc 2 B').filter (fun n => n.Coprime w ∧ bfn n = i)).card)
    (hcov : ∀ n ∈ Finset.Icc 2 B', n.Coprime w → bfn n < N) :
    ∑ i ∈ range N, cn i = ((Finset.Icc 2 B').filter (fun n => n.Coprime w)).card := by
  rw [Finset.sum_congr rfl fun i hi => hcard i (Finset.mem_range.mp hi)]
  have hpart := Finset.card_biUnion (s := range N)
    (t := fun i => (Finset.Icc 2 B').filter (fun n => n.Coprime w ∧ bfn n = i)) (by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_filter] at hn1 hn2
      exact hij (hn1.2.2.symm.trans hn2.2.2))
  rw [← hpart]; apply congrArg Finset.card; ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨i, _, h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨hmem, hcop⟩; exact ⟨bfn n, hcov n hmem hcop, hmem, hcop, rfl⟩

theorem cnt_eq_card_filter_bin_aux (B' w i : ℕ) (hB' : B' = B) (hw : w = wheel) (hi' : i < lenB) :
    cnt i = ((Finset.Icc 2 B').filter (fun n => n.Coprime w ∧ bin n = i)).card := by
  unfold cnt
  refine Finset.card_bij (fun m _ => 2 * m + 1) ?_ ?_ ?_
  · intro m hm
    have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hcop := (Finset.mem_filter.mp hm).2
    unfold mLo mHi at hIco; simp only [Nat.shiftRight_eq_div_pow, pow_one] at hIco
    have hE0_ge40 : 40 ≤ edgeClamped i := edgeClamped_zero ▸ edgeClamped_mono (Nat.zero_le i) hi'.le
    have hE1_leB : edgeClamped (i + 1) ≤ B := min_le_right _ _
    have hgt : edgeClamped i < 2 * m + 1 := by generalize edgeClamped i = e0 at hIco ⊢; omega
    have hle : 2 * m + 1 ≤ edgeClamped (i + 1) := by generalize edgeClamped (i + 1) = e1 at hIco ⊢; omega
    have h41 : 41 ≤ 2 * m + 1 := lt_of_le_of_lt hE0_ge40 hgt
    have hnB : 2 * m + 1 ≤ B := hle.trans hE1_leB
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hB'.symm ▸ hnB⟩, hw.symm ▸ hcop, (bin_eq_iff h41 hnB hi').mpr ⟨hgt, hle⟩⟩
  · intro m1 _ m2 _ heq; omega
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hcop : n.Coprime wheel := hw ▸ hn.2.1
    have hnB : n ≤ B := hB' ▸ hn.1.2
    have h41 := coprime_wheel_ge41 (by omega) hcop
    have hodd := coprime_wheel_odd hcop
    have hmem := div2_mem_binAtoms h41 hnB hcop
    rw [hn.2.2] at hmem
    exact ⟨n / 2, hmem, by omega⟩

theorem bin_lt_lenB_of_mem_Icc_aux (B' w n : ℕ) (hB' : B' = B) (hw : w = wheel)
    (hn : n ∈ Finset.Icc 2 B') (hcop : n.Coprime w) : bin n < lenB := by
  rw [Finset.mem_Icc] at hn
  have hcop' : n.Coprime wheel := hw ▸ hcop
  have hnB : n ≤ B := hB' ▸ hn.2
  have h41 := coprime_wheel_ge41 (by omega) hcop'
  have hlt := (bin_spec h41 hnB).1
  generalize bin n = b at hlt ⊢; dsimp [lenB, nRows, R] at hlt ⊢; omega

theorem sum_cnt_eq_atom_card :
    ∑ i ∈ range lenB, cnt i = ((Finset.Icc 2 B).filter (fun n => n.Coprime wheel)).card :=
  sum_cnt_eq_atom_card_aux lenB B wheel cnt bin
    (fun i hi => cnt_eq_card_filter_bin_aux B wheel i rfl rfl hi)
    (fun n hn hc => bin_lt_lenB_of_mem_Icc_aux B wheel n rfl rfl hn hc)

theorem card_filter_Icc_one_add (w B' : ℕ) (hB : 1 ≤ B') :
    ((Finset.Icc 1 B').filter (fun n => n.Coprime w)).card =
      1 + ((Finset.Icc 2 B').filter (fun n => n.Coprime w)).card := by
  have hsplit : (Finset.Icc 1 B').filter (fun n => n.Coprime w) =
      insert 1 ((Finset.Icc 2 B').filter (fun n => n.Coprime w)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, hBn⟩, hcop⟩
      by_cases hn1 : n = 1
      · left; exact hn1
      · right; exact ⟨⟨by omega, hBn⟩, hcop⟩
    · rintro (rfl | ⟨⟨h2, hBn⟩, hcop⟩)
      · exact ⟨⟨le_rfl, hB⟩, Nat.coprime_one_left w⟩
      · exact ⟨⟨by omega, hBn⟩, hcop⟩
  have hnotmem : (1 : ℕ) ∉ (Finset.Icc 2 B').filter (fun n => n.Coprime w) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hsplit, Finset.card_insert_of_notMem hnotmem]; ring

theorem wheelCount_B_val :
    wheelCount wheel (B : ℝ) = 1 + (∑ i ∈ range lenB, h1Fn i) / 16 := by
  rw [sum_h1Fn_eq_16_sum_cnt, Nat.mul_div_right _ (by decide), sum_cnt_eq_atom_card]
  unfold wheelCount
  rw [Nat.floor_natCast]
  exact card_filter_Icc_one_add wheel B (by dsimp [B]; omega)

end MicroBins

def splitMap : T784G4.Spec.SplitMap where
  bin := MicroBins.bin
  theta := MicroBins.theta
  h1 := MicroBins.h1Fn
  bin_lt := fun _ h41 hnB => MicroBins.bin_lt_pred h41 hnB
  theta_bounds := fun _ h41 hnB => (MicroBins.theta_bounds_and_close h41 hnB).1
  bin_log := fun _ h41 hnB => MicroBins.bin_log_spec h41 hnB
  h1_lt := fun _ hi => MicroBins.h1Fn_lt hi
  h1_zero := fun _ hi => MicroBins.h1Fn_zero hi
  h1_spec := fun _ hi => MicroBins.h1Fn_spec hi

namespace BaseSieve128

open Finset T784G4.Stage1.SwarSound
open T784G4.Const (M R B r0 off nRows lenB L1 W1 qSplit wheel nAnchors Q Q56 eps1)

theorem word_const_mul (b n c : ℕ) :
    word b n (fun _ => 1) * c = word b n (fun _ => c) := by
  rw [word_mul_right]; refine word_congr fun _ _ => one_mul c

theorem word_shl_const (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f <<< s = word b n (fun i => f i <<< s) := by
  simp only [Nat.shiftLeft_eq, word_mul_right]

theorem word_or {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f ||| word (2 ^ w) n g = word (2 ^ w) n (fun i => f i ||| g i) := by
  have hfg : ∀ i < n, f i ||| g i < 2 ^ w := fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi)
  refine word_eq_of_testBit hw _ hfg ?_ ?_
  · intro i hi j hj
    rw [Nat.testBit_or, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_or]
  · intro t ht
    rw [Nat.testBit_or, high_bit f hf ht, high_bit g hg ht]; rfl

theorem word_xor {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f ^^^ word (2 ^ w) n g = word (2 ^ w) n (fun i => f i ^^^ g i) := by
  have hfg : ∀ i < n, f i ^^^ g i < 2 ^ w := fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi)
  refine word_eq_of_testBit hw _ hfg ?_ ?_
  · intro i hi j hj
    rw [Nat.testBit_xor, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_xor]
  · intro t ht
    rw [Nat.testBit_xor, high_bit f hf ht, high_bit g hg ht]; rfl

theorem word_shr_mask {w n s m : ℕ} (hw : 0 < w) (hsm : s + m ≤ w) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) :
    (word (2 ^ w) n f >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ m - 1) =
      word (2 ^ w) n (fun i => (f i >>> s) % 2 ^ m) := by
  have hmlt : 2 ^ m - 1 < 2 ^ w :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hres : ∀ i < n, (f i >>> s) % 2 ^ m < 2 ^ w := fun i _ =>
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  refine word_eq_of_testBit hw _ hres ?_ ?_
  · intro i hi j hj
    rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit (fun _ => 2 ^ m - 1) (fun _ _ => hmlt) hi hj,
      Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    by_cases hjm : j < m
    · simp only [hjm, decide_true, Bool.and_true, Bool.true_and]
      rw [show s + (w * i + j) = w * i + (j + s) by omega,
        word_testBit f hf hi (by omega), Nat.testBit_shiftRight, Nat.add_comm]
    · simp only [hjm, decide_false, Bool.and_false, Bool.false_and]
  · intro t ht
    rw [Nat.testBit_and, high_bit (fun _ => 2 ^ m - 1) (fun _ _ => hmlt) ht, Bool.and_false]

theorem word_shr_exact {w n s : ℕ} (hw : 0 < w) (hsw : s ≤ w) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) :
    (word (2 ^ w) n f >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ (w - s) - 1) =
      word (2 ^ w) n (fun i => f i >>> s) := by
  rw [word_shr_mask hw (by omega) f hf]
  refine word_congr fun i hi => Nat.mod_eq_of_lt ?_
  rw [Nat.shiftRight_eq_div_pow]
  have : f i < 2 ^ (w - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsw]; exact hf i hi
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)

theorem word_shl_concat (w n1 n2 : ℕ) (f1 f2 : ℕ → ℕ) :
    word (2 ^ w) n1 f1 + (word (2 ^ w) n2 f2 <<< (w * n1)) =
      word (2 ^ w) (n1 + n2) (fun i => if i < n1 then f1 i else f2 (i - n1)) := by
  rw [Nat.shiftLeft_eq, word_split (2 ^ w) n1 n2, ← pow_mul, mul_comm (word (2 ^ w) n2 f2)]
  have h1 : word (2 ^ w) n1 f1 = word (2 ^ w) n1 (fun i => if i < n1 then f1 i else f2 (i - n1)) :=
    word_congr fun i hi => (ite_eq_left hi).symm
  have h2 : word (2 ^ w) n2 f2 = word (2 ^ w) n2 (fun i => if n1 + i < n1 then f1 (n1 + i) else f2 (n1 + i - n1)) :=
    word_congr fun i _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [h1, h2]

theorem pow_mod_b_sub_one (b : ℕ) (hb : 2 ≤ b) : ∀ k : ℕ, b ^ k % (b - 1) = 1 % (b - 1)
  | 0 => by rw [pow_zero]
  | k + 1 => by
      have h1 : b % (b - 1) = 1 % (b - 1) := by
        have hb' : b = (b - 1) + 1 := by omega
        calc b % (b - 1) = ((b - 1) + 1) % (b - 1) := congrArg (· % (b - 1)) hb'
          _ = 1 % (b - 1) := Nat.add_mod_left _ _
      rw [pow_succ, Nat.mul_mod, pow_mod_b_sub_one b hb k, h1, ← Nat.mul_mod, mul_one]

theorem word_mod_b_sub_one (b n : ℕ) (hb : 2 ≤ b) (f : ℕ → ℕ) :
    word b n f % (b - 1) = (∑ i ∈ range n, f i) % (b - 1) := by
  induction n with
  | zero => simp [word]
  | succ k ih =>
    have hw : word b (k + 1) f = word b k f + f k * b ^ k := by unfold word; exact Finset.sum_range_succ _ k
    rw [hw, Finset.sum_range_succ, Nat.add_mod, ih, Nat.mul_mod (f k), pow_mod_b_sub_one b hb k,
      ← Nat.mul_mod (f k), mul_one, ← Nat.add_mod]

theorem pow_mod_sq_aux (b : ℕ) (hb : 2 ≤ b) : ∀ k : ℕ,
    b ^ k % ((b - 1) * (b - 1)) = (1 + k * (b - 1)) % ((b - 1) * (b - 1))
  | 0 => by simp
  | k + 1 => by
    have ih := pow_mod_sq_aux b hb k
    have hd : b = 1 + (b - 1) := by omega
    rw [pow_succ, Nat.mul_mod, ih]
    conv_lhs => arg 1; arg 2; arg 1; rw [hd]
    have hexp : (1 + k * (b - 1)) * (1 + (b - 1)) =
        (1 + (k + 1) * (b - 1)) + k * ((b - 1) * (b - 1)) := by ring
    rw [← Nat.mul_mod, hexp, Nat.add_mul_mod_self_right]

theorem word_mod_sq (b n : ℕ) (hb : 2 ≤ b) (f : ℕ → ℕ) :
    word b n f % ((b - 1) * (b - 1)) =
      ((∑ i ∈ range n, f i) + (b - 1) * (∑ i ∈ range n, i * f i)) % ((b - 1) * (b - 1)) := by
  induction n with
  | zero => simp [word]
  | succ k ih =>
    have hw : word b (k + 1) f = word b k f + f k * b ^ k := by unfold word; exact Finset.sum_range_succ _ k
    rw [hw, Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih, Nat.mul_mod (f k),
      pow_mod_sq_aux b hb k, ← Nat.mul_mod (f k), ← Nat.add_mod]
    exact congrArg (· % ((b - 1) * (b - 1))) (by ring)

theorem word_sum_and_moment {b n : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ)
    (hS : ∑ i ∈ range n, f i < b - 1) (hQ : ∑ i ∈ range n, i * f i < b - 1) :
    word b n f % (b - 1) = ∑ i ∈ range n, f i ∧
    (word b n f % ((b - 1) * (b - 1))) / (b - 1) = ∑ i ∈ range n, i * f i := by
  have hd : 0 < b - 1 := by omega
  have h1 : word b n f % (b - 1) = ∑ i ∈ range n, f i := by
    rw [word_mod_b_sub_one b n hb f, Nat.mod_eq_of_lt hS]
  have hlt : (∑ i ∈ range n, f i) + (b - 1) * (∑ i ∈ range n, i * f i) < (b - 1) * (b - 1) := by
    have : (∑ i ∈ range n, i * f i) + 1 ≤ b - 1 := hQ
    have : (b - 1) * ((∑ i ∈ range n, i * f i) + 1) ≤ (b - 1) * (b - 1) :=
      Nat.mul_le_mul_left (b - 1) this
    linarith
  have h2 : (word b n f % ((b - 1) * (b - 1))) / (b - 1) = ∑ i ∈ range n, i * f i := by
    rw [word_mod_sq b n hb f, Nat.mod_eq_of_lt hlt, add_comm, Nat.mul_add_div hd,
      Nat.div_eq_of_lt hS, add_zero]
  exact ⟨h1, h2⟩

theorem word_split_mod_div (w n1 n2 : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n1, f i < 2 ^ w) :
    word (2 ^ w) (n1 + n2) f &&& (((1 : ℕ) <<< (w * n1)) - 1) = word (2 ^ w) n1 f ∧
    word (2 ^ w) (n1 + n2) f >>> (w * n1) = word (2 ^ w) n2 (fun i => f (n1 + i)) := by
  have hlt : word (2 ^ w) n1 f < 2 ^ (w * n1) := word_lt w n1 f hf
  have hsplit : word (2 ^ w) (n1 + n2) f =
      word (2 ^ w) n1 f + 2 ^ (w * n1) * word (2 ^ w) n2 (fun i => f (n1 + i)) := by
    rw [word_split (2 ^ w) n1 n2 f, pow_mul, mul_comm]
  constructor
  · rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, hsplit,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [Nat.shiftRight_eq_div_pow, hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlt, zero_add]

def mkIdx (w : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
      let p := mkIdx w k
      let idx := p.1
      let ones := p.2
      let half := (1 : ℕ) <<< k
      let sh := w * half
      (idx ||| ((idx + ones * half) <<< sh), ones ||| (ones <<< sh))

theorem mkIdx_spec (w : ℕ) : ∀ k : ℕ, k ≤ w →
    (mkIdx w k).1 = word (2 ^ w) (2 ^ k) (fun i => i) ∧
    (mkIdx w k).2 = word (2 ^ w) (2 ^ k) (fun _ => 1)
  | 0, _ => by simp [mkIdx, word]
  | k + 1, hk => by
    have ih := mkIdx_spec w k (by omega)
    dsimp only [mkIdx]; rw [ih.1, ih.2]
    have hhalf : (1 : ℕ) <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hhalf]
    have hlt_idx : word (2 ^ w) (2 ^ k) (fun i => i) < 2 ^ (w * 2 ^ k) :=
      word_lt w (2 ^ k) (fun i => i) fun i hi =>
        lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hlt_ones : word (2 ^ w) (2 ^ k) (fun _ => 1) < 2 ^ (w * 2 ^ k) :=
      word_lt w (2 ^ k) (fun _ => 1) fun _ _ =>
        lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hadd : word (2 ^ w) (2 ^ k) (fun i => i) + word (2 ^ w) (2 ^ k) (fun _ => 1) * 2 ^ k =
        word (2 ^ w) (2 ^ k) (fun i => i + 2 ^ k) := by rw [word_const_mul, word_add]
    rw [or_shiftLeft_eq_add hlt_idx, or_shiftLeft_eq_add hlt_ones, hadd,
      mul_comm (2 ^ (w * 2 ^ k)) (word (2 ^ w) (2 ^ k) (fun i => i + 2 ^ k)),
      mul_comm (2 ^ (w * 2 ^ k)) (word (2 ^ w) (2 ^ k) (fun _ => 1)),
      ← Nat.shiftLeft_eq (word (2 ^ w) (2 ^ k) (fun i => i + 2 ^ k)),
      ← Nat.shiftLeft_eq (word (2 ^ w) (2 ^ k) (fun _ => 1)),
      word_shl_concat, word_shl_concat, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; omega]
    constructor
    · refine word_congr fun i hi => by split_ifs with h <;> omega
    · refine word_congr fun i _ => by split_ifs <;> rfl

def laneMulGen (ones maskW : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | b + 1, k, a, s, acc =>
      let bit := (s >>> k) &&& ones
      let msk := (bit <<< maskW) - bit
      let term := (a &&& msk) <<< k
      laneMulGen ones maskW b (k + 1) a s (acc + term)

def partialMulGen (a s j rem : ℕ) : ℕ :=
  ∑ t ∈ range rem, if s.testBit (j + t) then a * 2 ^ (j + t) else 0

theorem testBit_eq_mod_two (x k : ℕ) : (x >>> k) % 2 = if x.testBit k then 1 else 0 := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]

theorem sum_range_testBit_gen : ∀ (k x : ℕ), x < 2 ^ k →
    ∑ t ∈ range k, (if x.testBit t then 2 ^ t else 0) = x
  | 0, x, hx => by simp at hx ⊢; omega
  | k + 1, x, hx => by
    rw [Finset.sum_range_succ']
    have hdiv : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
    have hih := sum_range_testBit_gen k (x / 2) hdiv
    have hshift : ∀ t ∈ range k,
        (if x.testBit (t + 1) then 2 ^ (t + 1) else 0) =
        2 * (if (x / 2).testBit t then 2 ^ t else 0) := by
      intro t _; rw [Nat.testBit_succ, pow_succ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum, hih, pow_zero]
    have hb0 : (if x.testBit 0 then 1 else 0) = x % 2 := by
      rw [← testBit_eq_mod_two x 0, Nat.shiftRight_zero]
    rw [hb0]; omega

theorem laneMulGen_word (W L maskW : ℕ) (hW : 0 < W) (hmW : maskW ≤ W)
    (af sf : ℕ → ℕ) (haf : ∀ i < L, af i < 2 ^ maskW) (hsf : ∀ i < L, sf i < 2 ^ W) :
    ∀ (rem j : ℕ), j + rem ≤ W → ∀ (accf : ℕ → ℕ),
      (∀ i < L, accf i + partialMulGen (af i) (sf i) j rem < 2 ^ W) →
      laneMulGen (word (2 ^ W) L (fun _ => 1)) maskW rem j
        (word (2 ^ W) L af) (word (2 ^ W) L sf) (word (2 ^ W) L accf) =
      word (2 ^ W) L (fun i => accf i + partialMulGen (af i) (sf i) j rem)
  | 0, j, _, accf, _ => by simp [laneMulGen, partialMulGen]
  | rem + 1, j, hj, accf, hbd => by
    dsimp only [laneMulGen]
    have h1lt : (1 : ℕ) < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hW)
    have hbit_eq : (word (2 ^ W) L sf >>> j) &&& word (2 ^ W) L (fun _ => 1) =
        word (2 ^ W) L (fun i => if (sf i).testBit j then 1 else 0) := by
      rw [show word (2 ^ W) L (fun _ => 1) = word (2 ^ W) L (fun _ => 2 ^ 1 - 1) from word_congr fun _ _ => rfl,
        word_shr_mask hW (by omega) sf hsf]
      refine word_congr fun i _ => ?_
      rw [pow_one]; exact testBit_eq_mod_two (sf i) j
    have hmsk_eq : ((word (2 ^ W) L (fun i => if (sf i).testBit j then 1 else 0) <<< maskW) -
        word (2 ^ W) L (fun i => if (sf i).testBit j then 1 else 0)) =
        word (2 ^ W) L (fun i => if (sf i).testBit j then 2 ^ maskW - 1 else 0) := by
      rw [word_shl_const, word_sub (2 ^ W) L _ _ (fun i _ => by
        split_ifs
        · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow
        · simp)]
      refine word_congr fun i _ => by
        split_ifs
        · rw [Nat.shiftLeft_eq, one_mul]
        · simp
    have hafW : ∀ i < L, af i < 2 ^ W := fun i hi =>
      lt_of_lt_of_le (haf i hi) (Nat.pow_le_pow_right (by decide : 0 < 2) hmW)
    have hmskl : ∀ i < L, (if (sf i).testBit j then 2 ^ maskW - 1 else 0) < 2 ^ W := fun i _ => by
      split_ifs
      · exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hmW)
      · exact Nat.two_pow_pos W
    have hterm_eq : (word (2 ^ W) L af &&& word (2 ^ W) L (fun i => if (sf i).testBit j then 2 ^ maskW - 1 else 0)) <<< j =
        word (2 ^ W) L (fun i => if (sf i).testBit j then af i * 2 ^ j else 0) := by
      rw [word_and hW af _ hafW hmskl, word_shl_const]
      refine word_congr fun i hi => ?_
      split_ifs
      · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (haf i hi), Nat.shiftLeft_eq]
      · simp
    have hpm_step : ∀ i, partialMulGen (af i) (sf i) j (rem + 1) =
        (if (sf i).testBit j then af i * 2 ^ j else 0) + partialMulGen (af i) (sf i) (j + 1) rem := by
      intro i; unfold partialMulGen; rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
      exact congrArg ((if (sf i).testBit j then af i * 2 ^ j else 0) + ·)
        (Finset.sum_congr rfl fun t _ => by rw [show j + (t + 1) = j + 1 + t by omega])
    rw [hbit_eq, hmsk_eq, hterm_eq, word_add]
    have hbd' : ∀ i < L, (accf i + if (sf i).testBit j then af i * 2 ^ j else 0) +
        partialMulGen (af i) (sf i) (j + 1) rem < 2 ^ W := fun i hi => by
      have := hbd i hi; rw [hpm_step i] at this; omega
    rw [laneMulGen_word W L maskW hW hmW af sf haf hsf rem (j + 1) (by omega) _ hbd']
    refine word_congr fun i _ => by rw [hpm_step i]; omega

theorem laneMulGen_sound (W L maskW k : ℕ) (hW : 0 < W) (hmW : maskW ≤ W) (hkW : k ≤ W)
    (af sf : ℕ → ℕ) (haf : ∀ i < L, af i < 2 ^ maskW) (hsf : ∀ i < L, sf i < 2 ^ k)
    (hmul : ∀ i < L, af i * sf i < 2 ^ W) :
    laneMulGen (word (2 ^ W) L (fun _ => 1)) maskW k 0 (word (2 ^ W) L af) (word (2 ^ W) L sf) 0 =
      word (2 ^ W) L (fun i => af i * sf i) := by
  have hsfW : ∀ i < L, sf i < 2 ^ W := fun i hi =>
    lt_of_lt_of_le (hsf i hi) (Nat.pow_le_pow_right (by decide : 0 < 2) hkW)
  have hpm : ∀ i < L, partialMulGen (af i) (sf i) 0 k = af i * sf i := fun i hi => by
    unfold partialMulGen
    have h1 : (∑ t ∈ range k, if (sf i).testBit (0 + t) then af i * 2 ^ (0 + t) else 0) =
        af i * ∑ t ∈ range k, if (sf i).testBit t then 2 ^ t else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by simp only [zero_add]; split_ifs <;> ring
    rw [h1, sum_range_testBit_gen k (sf i) (hsf i hi)]
  have h0 : (0 : ℕ) = word (2 ^ W) L (fun _ => 0) := (word_zero (2 ^ W) L fun _ _ => rfl).symm
  conv_lhs => arg 7; rw [h0]
  rw [laneMulGen_word W L maskW hW hmW af sf haf hsfW k 0 (by omega) (fun _ => 0) (fun i hi => by
    rw [zero_add, hpm i hi]; exact hmul i hi)]
  refine word_congr fun i hi => by rw [zero_add, hpm i hi]

end BaseSieve128
end T784G4.Stage1

end
