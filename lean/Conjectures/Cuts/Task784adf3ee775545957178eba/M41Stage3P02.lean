import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M38Stage2B07C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M40Stage3P01

noncomputable section

namespace T784G4.Stage3
open Finset MeasureTheory intervalIntegral ArithmeticFunction
open T784G4.Const T784G4.Spec
open scoped Interval ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
lemma mob_step_diff_at_d
    {mu : ℕ → ℤ} {d0 d : ℕ} (hd_gt : d0 < d) (hz : ∀ d', d0 < d' → d' < d → mu d' = 0) :
    WheelLarge30.H_real mu d - WheelLarge30.H_real mu d0 = (mu d : ℝ) / (d : ℝ) ∧
    WheelLarge30.M_real mu d - WheelLarge30.M_real mu d0 = (mu d : ℝ) ∧
    WheelLarge30.L_real mu d - WheelLarge30.L_real mu d0 = (mu d : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)) ∧
    WheelLarge30.A_real mu d - WheelLarge30.A_real mu d0 = |(mu d : ℝ)| ∧
    WheelLarge30.AL_real mu d - WheelLarge30.AL_real mu d0 = |(mu d : ℝ)| * Real.log (d : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hle : d0 ≤ d - 1 := by omega
  have hc := WheelLarge30.mobius_const_of_zero hle
    (fun d' h1 h2 => hz d' h1 (by omega))
  have hIcc : Icc 1 d = insert d (Icc 1 (d - 1)) := by ext k; simp only [mem_Icc, mem_insert]; omega
  have hnot : d ∉ Icc 1 (d - 1) := by simp; omega
  have hsub : ∀ f : ℕ → ℝ, ∑ k ∈ Icc 1 d, f k - ∑ k ∈ Icc 1 (d - 1), f k = f d := by
    intro f; rw [hIcc, Finset.sum_insert hnot]; ring
  have hB_w : (WheelLarge30.B : ℝ) = (B : ℝ) := by rw [wl_B_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change WheelLarge30.H_real mu d - WheelLarge30.H_real mu d0 = _
    rw [← hc.1]; exact hsub _
  · change WheelLarge30.M_real mu d - WheelLarge30.M_real mu d0 = _
    rw [← hc.2.1]; exact hsub _
  · change WheelLarge30.L_real mu d - WheelLarge30.L_real mu d0 = _
    rw [← hc.2.2.1, ← hB_w]; exact hsub _
  · change WheelLarge30.A_real mu d - WheelLarge30.A_real mu d0 = _
    rw [← hc.2.2.2.1]; exact hsub _
  · change WheelLarge30.AL_real mu d - WheelLarge30.AL_real mu d0 = _
    rw [← hc.2.2.2.2]; exact hsub _

theorem crossStep_spec
    {U X0_lo X0_hi d llo lhi wcB logBLo56 logBHi56 M2 M4 : ℕ}
    (hjMin : jMin ≤ U) (hjMax : U ≤ jMax)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp ((U : ℝ) / (M : ℝ)))
    (hX_hi : Real.exp ((U : ℝ) / (M : ℝ)) ≤ (X0_hi : ℝ))
    {st0 : WheelLarge30.MobState} (hst0 : st0.Valid WheelLarge30.roughMu)
    (hD1 : 1 ≤ st0.D) (hd_gt : st0.D < d) (hd_max : d ≤ DMax)
    (hz_mid : ∀ d', st0.D < d' → d' < d → WheelLarge30.roughMu d' = 0)
    (hz_hi : ∀ d', d < d' → d' ≤ node U / B → WheelLarge30.roughMu d' = 0)
    (hD_lo : st0.D ≤ ⌊Real.exp (((U - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B)
    (hD_hi : node U / B ≤ DMax)
    (hmu : WheelLarge30.roughMu d = 1 ∨ WheelLarge30.roughMu d = -1)
    (hlogNat : (llo : ℝ) ≤ (Q56 : ℝ) * Real.log (d : ℝ) ∧ (Q56 : ℝ) * Real.log (d : ℝ) ≤ (lhi : ℝ))
    (hlogB : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧ (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hQ56_logB : Q56 ≤ logBLo56)
    (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hM2 : M2 = M ^ 2) (hM4 : M4 = M2 ^ 2) :
    let ab := tileAffineUpper wcB logBLo56 M2 M4 U 1 X0_lo X0_hi st0.H_lo st0.H_hi
      st0.M_int st0.L_hi st0.A_int st0.AL_lo
    let pen := crossPenUpper wcB logBLo56 logBHi56 U X0_hi d llo lhi
    ((commonScale : ℝ) * (M : ℝ)) *
      ((1 - 2964e-9 : ℝ) * (node (U + 1) : ℝ) - 0.83 * Real.sqrt (node U : ℝ) - largeRampSum U) ≤
      ((ab.1 + Int.ofNat pen : ℤ) : ℝ) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hUL : L ≤ U := by
    have h1 : jMin ≤ U := hjMin; dsimp only [L, jMin] at h1 ⊢; omega
  have hUM : M ≤ U - L := by
    have h1 : jMin ≤ U := hjMin; dsimp only [M, L, jMin] at h1 ⊢; omega
  have hMU : M ≤ U := by omega
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  let pen := crossPenUpper wcB logBLo56 logBHi56 U X0_hi d llo lhi
  let penR : ℝ := (pen : ℝ) / ((commonScale : ℝ) * (M : ℝ))
  have hlarge : phiSt wcB logBLo56 st0 U ((U : ℝ) - (L : ℝ) / 2) - penR ≤ largeRampSum U := by
    apply largeRampSum_ge_of_affine_ptwise (phiSt wcB logBLo56 st0 U ((U : ℝ) - (L : ℝ) / 2) - penR)
      (WheelLarge30.alpha37 * ((st0.H_lo : ℝ) / (Q56 : ℝ)) *
        (Real.exp (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) * (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) / (M : ℝ)))
    intro t ht
    have htM : 1 ≤ t / (M : ℝ) := by
      have h1 : (M : ℝ) ≤ (U : ℝ) - (L : ℝ) := by rw [← Nat.cast_sub hUL]; exact_mod_cast hUM
      exact (le_div_iff₀ hM).mpr (by linarith [ht.1])
    have hx_ge_lo : ⌊Real.exp (((U - L : ℕ) : ℝ) / (M : ℝ))⌋₊ ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := by
      apply Nat.floor_mono; apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub hUL]; exact div_le_div_of_nonneg_right ht.1 hM.le
    have hx_le_hi : ⌊Real.exp (t / (M : ℝ))⌋₊ ≤ node U :=
      Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 hM.le))
    have hDt_ge : st0.D ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ / B := hD_lo.trans (Nat.div_le_div_right hx_ge_lo)
    have hDt_le : ⌊Real.exp (t / (M : ℝ))⌋₊ / B ≤ node U / B := Nat.div_le_div_right hx_le_hi
    have hxB : B ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := by
      have hmul := Nat.mul_le_mul_right B (hD1.trans hDt_ge)
      have hdm := Nat.div_mul_le_self ⌊Real.exp (t / (M : ℝ))⌋₊ B
      omega
    have hB_w : WheelLarge30.B ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := by rwa [wl_B_eq]
    have hD_w : ⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B ≤ WheelLarge30.DMax := by
      rw [wl_B_eq, wl_DMax_eq]; exact hDt_le.trans hD_hi
    have hll := WheelLarge30.large_lower_bound (x := ⌊Real.exp (t / (M : ℝ))⌋₊) hB_w hD_w
    change _ ≤ ∑ n ∈ range (⌊Real.exp (t / (M : ℝ))⌋₊ + 1), largeFn n at hll
    have hpt_tan := @phiSt_mid_le_realLargeLB_tangent wcB logBLo56 U st0 t hUL htM hst0 hD1 ht.2 hlogB.1 hxB
    have hpen_nn : 0 ≤ penR := by dsimp [penR, pen]; positivity
    by_cases hlt_d : ⌊Real.exp (t / (M : ℝ))⌋₊ / B < d
    · have hconst := WheelLarge30.mobius_const_of_zero hDt_ge
        (fun d' hd1 hd2 => hz_mid d' hd1 (hd2.trans_lt hlt_d))
      have hrew : realLargeLB wcB WheelLarge30.roughMu st0.D ⌊Real.exp (t / (M : ℝ))⌋₊ =
          WheelLarge30.alpha37 * (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) *
            (Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) - 1) *
            WheelLarge30.H_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
          + WheelLarge30.alpha37 * (WheelLarge30.B : ℝ) *
            WheelLarge30.M_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
          - (WheelLarge30.wheelCount WheelLarge30.wheel (WheelLarge30.B : ℝ) : ℝ) *
            WheelLarge30.L_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
          - WheelLarge30.err37 * ((2 * Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) - Real.log (WheelLarge30.B : ℝ)) *
              WheelLarge30.A_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B) -
              WheelLarge30.AL_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)) := by
        dsimp [realLargeLB]; rw [wl_B_eq, hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2.1, hconst.2.2.2.2, hwcB, wl_wheel_eq]; rfl
      rw [hrew] at hpt_tan; linarith
    · have hge_d : d ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ / B := Nat.le_of_not_lt hlt_d
      have hconst := WheelLarge30.mobius_const_of_zero hge_d
        (fun d' hd1 hd2 => hz_hi d' hd1 (hd2.trans hDt_le))
      have hrew : realLargeLB wcB WheelLarge30.roughMu d ⌊Real.exp (t / (M : ℝ))⌋₊ =
          WheelLarge30.alpha37 * (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) *
            (Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) - 1) *
            WheelLarge30.H_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
          + WheelLarge30.alpha37 * (WheelLarge30.B : ℝ) *
            WheelLarge30.M_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
          - (WheelLarge30.wheelCount WheelLarge30.wheel (WheelLarge30.B : ℝ) : ℝ) *
            WheelLarge30.L_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
          - WheelLarge30.err37 * ((2 * Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) - Real.log (WheelLarge30.B : ℝ)) *
              WheelLarge30.A_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B) -
              WheelLarge30.AL_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)) := by
        dsimp [realLargeLB]; rw [wl_B_eq, hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2.1, hconst.2.2.2.2, hwcB, wl_wheel_eq]; rfl
      have hmd := mob_step_diff_at_d hd_gt hz_mid
      have hA_abs : |(WheelLarge30.roughMu d : ℝ)| = 1 := by
        rcases hmu with h1 | h1 <;> rw [h1] <;> norm_num
      have hx_bd : B * d ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := by
        calc B * d = d * B := mul_comm _ _
          _ ≤ (⌊Real.exp (t / (M : ℝ))⌋₊ / B) * B := Nat.mul_le_mul_right B hge_d
          _ ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := Nat.div_mul_le_self _ B
      have hx_U : (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) ≤ (X0_hi : ℝ) :=
        (Nat.floor_le (Real.exp_pos _).le).trans
          ((Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 hM.le)).trans hX_hi)
      have hlogx : Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) ≤ (U : ℝ) / (M : ℝ) := by
        have hx_pos : (0 : ℝ) < (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) := by
          have hB_pos : 0 < B := by unfold B; decide
          exact_mod_cast Nat.lt_of_lt_of_le (Nat.mul_pos hB_pos (by omega : 0 < d)) hx_bd
        exact ((Real.log_le_iff_le_exp hx_pos).mpr (Nat.floor_le (Real.exp_pos _).le)).trans
          (div_le_div_of_nonneg_right ht.2 hM.le)
      have hdiff := @realLargeLB_diff_cross wcB logBLo56 logBHi56 U X0_hi d llo lhi st0 (by omega) hMU hmu hlogNat hlogB hQ56_logB
        ⌊Real.exp (t / (M : ℝ))⌋₊ hx_bd hx_U hlogx hmd.2.1 hmd.1 hmd.2.2.1 (hmd.2.2.2.1.trans hA_abs)
        (by rw [hmd.2.2.2.2, hA_abs, one_mul])
      dsimp only [penR, pen] at hpen_nn ⊢
      rw [hrew] at hdiff; linarith
  have haff := @tileAffine_c1_c2_c3_c4_c5 wcB logBLo56 M2 M4 U 1 X0_lo X0_hi 0 st0
    (by decide) (by dsimp [tileMaxK]; decide) (by decide : 0 < 1) hjMin hX_lo hX_hi hM2 hM4
  have hscale_pos : (0 : ℝ) < (commonScale : ℝ) * (M : ℝ) := by unfold commonScale M; norm_num
  have hpen_mul : ((commonScale : ℝ) * (M : ℝ)) * penR = (pen : ℝ) := mul_div_cancel₀ _ hscale_pos.ne'
  have hmul_c := mul_le_mul_of_nonneg_left hlarge hscale_pos.le
  rw [mul_sub, hpen_mul] at hmul_c
  simp only [Nat.cast_zero, mul_zero, add_zero] at haff
  have hpen_eq : ((tileAffineUpper wcB logBLo56 M2 M4 U 1 X0_lo X0_hi st0.H_lo st0.H_hi
      st0.M_int st0.L_hi st0.A_int st0.AL_lo).1 + Int.ofNat pen : ℤ) =
      (tileAffineUpper wcB logBLo56 M2 M4 U 1 X0_lo X0_hi st0.H_lo st0.H_hi
        st0.M_int st0.L_hi st0.A_int st0.AL_lo).1 + (pen : ℤ) := rfl
  dsimp only
  rw [hpen_eq, Int.cast_add, Int.cast_natCast]
  rw [mul_sub] at haff ⊢
  linarith

def spreadMask (Win Wout D k : ℕ) : ℕ :=
  let nBlocks := 1 <<< (D - 1 - k)
  let stride := Wout * (1 <<< (k + 1))
  let width := Win * (1 <<< k)
  let cap := 1 <<< (stride * nBlocks)
  let ones := (cap - 1) / ((1 <<< stride) - 1)
  ones * ((1 <<< width) - 1)

def spreadMasks (Win Wout D : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => spreadMask Win Wout D k :: spreadMasks Win Wout D k

def spreadStep (Win Wout k m x : ℕ) : ℕ :=
  let lo := x &&& m
  let hi := (x >>> (Win * (1 <<< k))) &&& m
  lo ||| (hi <<< (Wout * (1 <<< k)))

def spreadLoop (Win Wout : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | k, m :: ms, x => spreadLoop Win Wout (k - 1) ms (spreadStep Win Wout k m x)

def koggeStep (mask96_1024 : ℕ) (k : ℕ) (x : ℕ) : ℕ :=
  (x + (x <<< (96 * (1 <<< k)))) &&& mask96_1024

def koggeStone1024 (mask96_1024 : ℕ) (w : ℕ) : ℕ :=
  let x0 := (w <<< 96) &&& mask96_1024
  let x1 := koggeStep mask96_1024 0 x0
  let x2 := koggeStep mask96_1024 1 x1
  let x3 := koggeStep mask96_1024 2 x2
  let x4 := koggeStep mask96_1024 3 x3
  let x5 := koggeStep mask96_1024 4 x4
  let x6 := koggeStep mask96_1024 5 x5
  let x7 := koggeStep mask96_1024 6 x6
  let x8 := koggeStep mask96_1024 7 x7
  let x9 := koggeStep mask96_1024 8 x8
  koggeStep mask96_1024 9 x9

lemma testBit_word {w n : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (t : ℕ) :
    (WheelLarge30.word (2 ^ w) n f).testBit t =
      if t / w < n then (f (t / w)).testBit (t % w) else false := by
  by_cases hi : t / w < n
  · rw [ite_eq_left hi]
    have hdiv : t = w * (t / w) + t % w := by have := Nat.div_add_mod t w; omega
    have hr : t % w < w := Nat.mod_lt t hw
    have hlw := congrArg (fun z : ℕ => z.testBit (t % w)) (WheelLarge30.lane_word w n f hf hi)
    rw [WheelLarge30.lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hlw
    simp only [hr, decide_true, Bool.true_and] at hlw
    conv_lhs => rw [hdiv]
    exact hlw
  · rw [ite_eq_right hi]
    have hwn : w * n ≤ t := by
      have := Nat.div_add_mod t w
      have hge : n ≤ t / w := Nat.le_of_not_lt hi
      have := Nat.mul_le_mul_left w hge
      omega
    exact WheelLarge30.high_bit f hf hwn

lemma testBit_add_mul_pow {s a b t : ℕ} (ha : a < 2 ^ s) :
    (a + b * 2 ^ s).testBit t = if t < s then a.testBit t else b.testBit (t - s) := by
  by_cases hts : t < s
  · rw [ite_eq_left hts]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ s = 2 ^ t * 2 ^ (s - t) := by rw [← pow_add, Nat.add_sub_cancel' hts.le]
    have hdiv : (a + b * 2 ^ s) / 2 ^ t = a / 2 ^ t + b * 2 ^ (s - t) := by
      rw [hpow, show b * (2 ^ t * 2 ^ (s - t)) = (b * 2 ^ (s - t)) * 2 ^ t by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
    have h2 : 2 ∣ 2 ^ (s - t) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    rw [hdiv, hq, show b * (2 * q) = (b * q) * 2 by ring, Nat.and_comm 1, Nat.and_comm 1,
      show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      pow_one, Nat.add_mul_mod_self_right]
  · rw [ite_eq_right hts]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hst : s ≤ t := Nat.le_of_not_lt hts
    have hpow : 2 ^ t = 2 ^ s * 2 ^ (t - s) := by rw [← pow_add, Nat.add_sub_cancel' hst]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt ha, zero_add]

lemma word_and_eq {w n : ℕ} (hw : 0 < w) (a m : ℕ → ℕ)
    (ha : ∀ i < n, a i < 2 ^ w) (hm : ∀ i < n, m i < 2 ^ w) :
    WheelLarge30.word (2 ^ w) n a &&& WheelLarge30.word (2 ^ w) n m =
      WheelLarge30.word (2 ^ w) n (fun i => a i &&& m i) := by
  have ham : ∀ i < n, a i &&& m i < 2 ^ w := fun i hi => Nat.and_lt_two_pow (a i) (hm i hi)
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_word hw a ha, testBit_word hw m hm, testBit_word hw _ ham]
  split_ifs
  · exact (Nat.testBit_and (a (t / w)) (m (t / w)) (t % w)).symm
  · rfl

lemma word_or_shift_eq {w n s : ℕ} (hw : 0 < w) (hs : s ≤ w) (lo hi : ℕ → ℕ)
    (hlo : ∀ i < n, lo i < 2 ^ s) (hhi : ∀ i < n, hi i * 2 ^ s < 2 ^ w) :
    WheelLarge30.word (2 ^ w) n lo ||| ((WheelLarge30.word (2 ^ w) n hi) <<< s) =
      WheelLarge30.word (2 ^ w) n (fun i => lo i + hi i * 2 ^ s) := by
  have hs_lo : ∀ i < n, lo i < 2 ^ w := fun i hi0 =>
    (hlo i hi0).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  have hmul_eq : (WheelLarge30.word (2 ^ w) n hi) <<< s =
      WheelLarge30.word (2 ^ w) n (fun i => hi i * 2 ^ s) := by
    rw [Nat.shiftLeft_eq, mul_comm, WheelLarge30.word_mul_left]
    apply WheelLarge30.word_congr; intro i _; ring
  have hcomb_b : ∀ i < n, lo i + hi i * 2 ^ s < 2 ^ w := fun i hi0 => by
    have h1 := hlo i hi0
    have h2 := hhi i hi0
    have hd : 2 ^ s ∣ 2 ^ w := Nat.pow_dvd_pow 2 hs
    rcases hd with ⟨q, hq⟩
    have hq_pos : hi i < q := by
      rw [hq] at h2
      exact Nat.lt_of_mul_lt_mul_right (h2.trans_eq (mul_comm _ _))
    rw [hq]
    calc lo i + hi i * 2 ^ s < 2 ^ s + hi i * 2 ^ s := Nat.add_lt_add_right h1 _
      _ = (1 + hi i) * 2 ^ s := by ring
      _ ≤ q * 2 ^ s := Nat.mul_le_mul_right _ (by omega : 1 + hi i ≤ q)
      _ = 2 ^ s * q := mul_comm _ _
  rw [hmul_eq]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_word hw lo hs_lo, testBit_word hw _ hhi, testBit_word hw _ hcomb_b]
  by_cases hdiv : t / w < n
  · rw [ite_eq_left hdiv, ite_eq_left hdiv, ite_eq_left hdiv, testBit_add_mul_pow (hlo _ hdiv)]
    have hmod_lt : t % w < w := Nat.mod_lt t hw
    by_cases hlt : t % w < s
    · rw [ite_eq_left hlt]
      have hhi0 : (hi (t / w) * 2 ^ s).testBit (t % w) = false := by
        have h1 : (0 + hi (t / w) * 2 ^ s).testBit (t % w) =
            if t % w < s then (0 : ℕ).testBit (t % w) else (hi (t / w)).testBit (t % w - s) :=
          testBit_add_mul_pow (Nat.two_pow_pos s)
        simpa [hlt] using h1
      rw [hhi0, Bool.or_false]
    · rw [ite_eq_right hlt]
      have hlo0 : (lo (t / w)).testBit (t % w) = false :=
        Nat.testBit_lt_two_pow ((hlo _ hdiv).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hlt)))
      have hhi1 : (hi (t / w) * 2 ^ s).testBit (t % w) = (hi (t / w)).testBit (t % w - s) := by
        have h1 : (0 + hi (t / w) * 2 ^ s).testBit (t % w) =
            if t % w < s then (0 : ℕ).testBit (t % w) else (hi (t / w)).testBit (t % w - s) :=
          testBit_add_mul_pow (Nat.two_pow_pos s)
        simpa [hlt] using h1
      rw [hlo0, hhi1, Bool.false_or]
  · simp [hdiv]

lemma spreadMask_eq {Win Wout D k : ℕ} (hW : 0 < Wout) :
    spreadMask Win Wout D k =
      WheelLarge30.word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - 1 - k)) (fun _ => 2 ^ (Win * 2 ^ k) - 1) := by
  dsimp [spreadMask]
  simp only [Nat.shiftLeft_eq, one_mul]
  have hpos : 0 < Wout * 2 ^ (k + 1) := Nat.mul_pos hW (Nat.two_pow_pos _)
  have h1 : 1 < 2 ^ (Wout * 2 ^ (k + 1)) := Nat.one_lt_pow hpos.ne' (by decide)
  rw [pow_mul, WheelLarge30.ones _ _ h1, mul_comm, WheelLarge30.word_mul_left]
  apply WheelLarge30.word_congr; intro _ _; simp

def outerSpreadState (Win Wout D k : ℕ) (f : ℕ → ℕ) : ℕ :=
  WheelLarge30.word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - 1 - k))
    (fun b => WheelLarge30.word (2 ^ Win) (2 ^ (k + 1)) (fun j => f (b * 2 ^ (k + 1) + j)))

lemma outerSpreadState_step
    {Win Wout D k : ℕ} (hWin : 0 < Win) (hLe : Win ≤ Wout) (hkD : k < D)
    (f : ℕ → ℕ) (hf : ∀ i < 2 ^ D, f i < 2 ^ Win) :
    spreadStep Win Wout k (spreadMask Win Wout D k) (outerSpreadState Win Wout D k f) =
      if k = 0 then WheelLarge30.word (2 ^ Wout) (2 ^ D) f
      else outerSpreadState Win Wout D (k - 1) f := by
  let nBlocks := 2 ^ (D - 1 - k)
  let width := Win * 2 ^ k
  let hstride := Wout * 2 ^ k
  let stride := Wout * 2 ^ (k + 1)
  have hWout : 0 < Wout := lt_of_lt_of_le hWin hLe
  have hstride_pos : 0 < stride := Nat.mul_pos hWout (Nat.two_pow_pos _)
  have hhstride_pos : 0 < hstride := Nat.mul_pos hWout (Nat.two_pow_pos _)
  have hwidth_le_h : width ≤ hstride := Nat.mul_le_mul_right _ hLe
  have h2width_le : 2 * width ≤ stride := by
    dsimp [width, stride]; rw [pow_succ]
    calc 2 * (Win * 2 ^ k) ≤ 2 * (Wout * 2 ^ k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hLe)
      _ = Wout * (2 ^ k * 2) := by ring
  have hstride_eq : stride = 2 * hstride := by
    dsimp [stride, hstride]; rw [pow_succ]; ring
  let lo : ℕ → ℕ := fun b =>
    WheelLarge30.word (2 ^ Win) (2 ^ k) (fun j => f (b * 2 ^ (k + 1) + j))
  let hi : ℕ → ℕ := fun b =>
    WheelLarge30.word (2 ^ Win) (2 ^ k) (fun j => f (b * 2 ^ (k + 1) + 2 ^ k + j))
  have hbd : ∀ b < nBlocks, ∀ j < 2 ^ k, b * 2 ^ (k + 1) + j < 2 ^ D ∧ b * 2 ^ (k + 1) + 2 ^ k + j < 2 ^ D := by
    intro b hb j hj
    have hexp : nBlocks * 2 ^ (k + 1) = 2 ^ D := by
      dsimp [nBlocks]; rw [← pow_add]; congr 1; omega
    have hle1 : b * 2 ^ (k + 1) + 2 ^ (k + 1) ≤ nBlocks * 2 ^ (k + 1) := by
      have : b + 1 ≤ nBlocks := hb
      exact (Nat.mul_le_mul_right _ this).trans_eq' (by ring)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [hpow] at hle1 hexp ⊢; omega
  have hlo_lt : ∀ b < nBlocks, lo b < 2 ^ width := fun b hb => by
    have hb1 := WheelLarge30.word_bound (2 ^ Win) (2 ^ k) (fun j => f (b * 2 ^ (k + 1) + j))
      (Nat.two_pow_pos Win) (fun j hj => hf _ (hbd b hb j hj).1)
    rwa [← pow_mul] at hb1
  have hhi_lt : ∀ b < nBlocks, hi b < 2 ^ width := fun b hb => by
    have hb1 := WheelLarge30.word_bound (2 ^ Win) (2 ^ k) (fun j => f (b * 2 ^ (k + 1) + 2 ^ k + j))
      (Nat.two_pow_pos Win) (fun j hj => hf _ (hbd b hb j hj).2)
    rwa [← pow_mul] at hb1
  have hx_eq : outerSpreadState Win Wout D k f =
      WheelLarge30.word (2 ^ stride) nBlocks (fun b => lo b + hi b * 2 ^ width) := by
    dsimp [outerSpreadState, lo, hi, stride, width, nBlocks]
    apply WheelLarge30.word_congr
    intro b _
    have hs : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [hs, WheelLarge30.word_split, pow_mul, mul_comm ((2 ^ Win) ^ 2 ^ k)]
    rw [show WheelLarge30.word (2 ^ Win) (2 ^ k) (fun j => f (b * (2 ^ k + 2 ^ k) + (2 ^ k + j))) * (2 ^ Win) ^ 2 ^ k =
        WheelLarge30.word (2 ^ Win) (2 ^ k) (fun j => f (b * (2 ^ k + 2 ^ k) + 2 ^ k + j)) * 2 ^ (Win * 2 ^ k) from by
      rw [← pow_mul]; congr 1; apply WheelLarge30.word_congr; intro j _; rw [add_assoc] ]
    rw [show b * (2 ^ k + 2 ^ k) = b * 2 ^ (k + 1) from by rw [← hs] ]
    ring
  have hx_lt : ∀ b < nBlocks, lo b + hi b * 2 ^ width < 2 ^ stride := fun b hb => by
    have h1 := hlo_lt b hb
    have h2 := hhi_lt b hb
    have hle : 2 ^ width * 2 ^ width ≤ 2 ^ stride := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    calc lo b + hi b * 2 ^ width < 2 ^ width + hi b * 2 ^ width := Nat.add_lt_add_right h1 _
      _ = (hi b + 1) * 2 ^ width := by ring
      _ ≤ 2 ^ width * 2 ^ width := Nat.mul_le_mul_right _ h2
      _ ≤ 2 ^ stride := hle
  have hm_eq : spreadMask Win Wout D k =
      WheelLarge30.word (2 ^ stride) nBlocks (fun _ => 2 ^ width - 1) :=
    spreadMask_eq hWout
  have hm_lt : ∀ b < nBlocks, 2 ^ width - 1 < 2 ^ stride := fun _ _ =>
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  have hstep_lo : outerSpreadState Win Wout D k f &&& spreadMask Win Wout D k =
      WheelLarge30.word (2 ^ stride) nBlocks lo := by
    rw [hx_eq, hm_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and, testBit_word hstride_pos _ hx_lt, testBit_word hstride_pos _ hm_lt,
      testBit_word hstride_pos lo (fun b hb => (hlo_lt b hb).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)))]
    by_cases hdiv : t / stride < nBlocks
    · simp only [ite_eq_left hdiv]
      rw [testBit_add_mul_pow (hlo_lt _ hdiv), Nat.testBit_two_pow_sub_one]
      by_cases hr : t % stride < width
      · simp [hr]
      · simp only [hr, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow ((hlo_lt _ hdiv).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hr)))).symm
    · simp [hdiv]
  have hstep_hi : ((outerSpreadState Win Wout D k f) >>> width) &&& spreadMask Win Wout D k =
      WheelLarge30.word (2 ^ stride) nBlocks hi := by
    rw [hx_eq, hm_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_word hstride_pos _ hx_lt,
      testBit_word hstride_pos _ hm_lt,
      testBit_word hstride_pos hi (fun b hb => (hhi_lt b hb).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)))]
    by_cases hdiv : t / stride < nBlocks
    · simp only [ite_eq_left hdiv]
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hr : t % stride < width
      · simp only [hr, decide_true, Bool.and_true]
        have hsum_div : (width + t) / stride = t / stride := by
          have := Nat.div_add_mod t stride
          have hmod_lt : width + t % stride < stride := by omega
          have heq : width + t = stride * (t / stride) + (width + t % stride) := by omega
          rw [heq, Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hmod_lt, add_zero]
        have hsum_mod : (width + t) % stride = width + t % stride := by
          have := Nat.div_add_mod t stride
          have hmod_lt : width + t % stride < stride := by omega
          have heq : width + t = stride * (t / stride) + (width + t % stride) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
        rw [hsum_div, hsum_mod, ite_eq_left hdiv, testBit_add_mul_pow (hlo_lt _ hdiv)]
        simp [show ¬ (width + t % stride < width) by omega, Nat.add_sub_cancel_left]
      · rw [decide_eq_false hr, Bool.and_false]
        exact (Nat.testBit_lt_two_pow ((hhi_lt _ hdiv).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hr)))).symm
    · simp [hdiv]
  have hcomb : spreadStep Win Wout k (spreadMask Win Wout D k) (outerSpreadState Win Wout D k f) =
      WheelLarge30.word (2 ^ stride) nBlocks (fun b => lo b + hi b * 2 ^ hstride) := by
    dsimp [spreadStep]
    simp only [Nat.shiftLeft_eq, one_mul]
    rw [show Win * 2 ^ k = width from rfl, hstep_lo, hstep_hi,
      show Wout * 2 ^ k = hstride from rfl, ← Nat.shiftLeft_eq]
    refine word_or_shift_eq hstride_pos (by rw [hstride_eq]; omega : hstride ≤ stride) lo hi
      (fun b hb => (hlo_lt b hb).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hwidth_le_h))
      (fun b hb => by
        have h1 : hi b < 2 ^ hstride := (hhi_lt b hb).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hwidth_le_h)
        rw [hstride_eq, two_mul, pow_add]
        exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos hstride))
  rw [hcomb]
  have hsplit_half : ∀ b : ℕ, lo b + hi b * 2 ^ hstride =
      WheelLarge30.word (2 ^ hstride) 2 (fun j => if j = 0 then lo b else hi b) := by
    intro b; simp [WheelLarge30.word, Finset.sum_range_succ]
  have hpack : WheelLarge30.word (2 ^ stride) nBlocks (fun b => lo b + hi b * 2 ^ hstride) =
      WheelLarge30.word (2 ^ hstride) (2 * nBlocks) (fun b' => if b' % 2 = 0 then lo (b' / 2) else hi (b' / 2)) := by
    have h1 : WheelLarge30.word (2 ^ stride) nBlocks (fun b => lo b + hi b * 2 ^ hstride) =
        WheelLarge30.word ((2 ^ hstride) ^ 2) nBlocks (fun b =>
          WheelLarge30.word (2 ^ hstride) 2 (fun j => if j = 0 then lo b else hi b)) := by
      rw [← pow_mul, mul_comm hstride 2, ← hstride_eq]
      exact WheelLarge30.word_congr (fun b _ => hsplit_half b)
    rw [h1]
    clear h1 hsplit_half hcomb hstep_hi hstep_lo
    induction nBlocks with
    | zero => simp [WheelLarge30.word]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      rw [WheelLarge30.word_split (2 ^ hstride) (2 * m) 2]
      simp only [WheelLarge30.word, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at ih ⊢
      rw [← ih]
      have hm20 : (2 * m) % 2 = 0 := by omega
      have hm21 : (2 * m + 1) % 2 = 1 := by omega
      have hd20 : (2 * m) / 2 = m := by omega
      have hd21 : (2 * m + 1) / 2 = m := by omega
      simp [hm20, hm21, hd20, hd21, pow_succ, ← pow_mul]; ring
  rw [hpack]
  split_ifs with hk0
  · subst hk0
    have hn10 : 2 * nBlocks = 2 ^ D := by dsimp [nBlocks]; rw [← pow_succ']; congr 1; omega
    have hhw : hstride = Wout := by dsimp [hstride]; simp
    rw [hn10, hhw]
    apply WheelLarge30.word_congr
    intro i hi0
    have hdiv : i = (i / 2) * 2 + i % 2 := by have := Nat.div_add_mod i 2; omega
    by_cases he : i % 2 = 0
    · simp [he, lo, WheelLarge30.word]; congr 1; omega
    · have h1 : i % 2 = 1 := by omega
      simp [he, h1, hi, WheelLarge30.word]; congr 1; omega
  · dsimp [outerSpreadState]
    have hn_eq : 2 * nBlocks = 2 ^ (D - 1 - (k - 1)) := by
      dsimp [nBlocks]; rw [← pow_succ']; congr 1; omega
    have hpow_eq : hstride = Wout * 2 ^ (k - 1 + 1) := by
      dsimp [hstride]; congr 2; omega
    rw [hn_eq, hpow_eq]
    apply WheelLarge30.word_congr
    intro b' hb'
    have h1 : k - 1 + 1 = k := by omega
    rw [h1]
    by_cases he : b' % 2 = 0
    · simp only [he, ↓reduceIte, lo]
      apply WheelLarge30.word_congr; intro j _; congr 1
      have hd : b' / 2 * 2 = b' := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)
      have hrew : b' / 2 * (2 ^ k * 2) = (b' / 2 * 2) * 2 ^ k := by ring
      rw [pow_succ, hrew, hd]
    · have ho : b' % 2 = 1 := by omega
      simp only [if_neg he, hi]
      apply WheelLarge30.word_congr; intro j _; congr 1
      have hrew : b' = b' / 2 * 2 + 1 := by omega
      rw [pow_succ]; conv_rhs => rw [hrew, add_mul, one_mul]
      ring

theorem spreadLoop_spec_general {Win Wout D : ℕ}
    (hWin : 0 < Win) (hLe : Win ≤ Wout) (hD : 1 ≤ D)
    (f : ℕ → ℕ) (hf : ∀ i < 2 ^ D, f i < 2 ^ Win) :
    ∀ k < D,
      spreadLoop Win Wout k (spreadMasks Win Wout D (k + 1)) (outerSpreadState Win Wout D k f) =
        WheelLarge30.word (2 ^ Wout) (2 ^ D) f := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [spreadMasks, spreadLoop]
    simpa using outerSpreadState_step hWin hLe hD f hf
  | succ k ih =>
    intro hk
    simp only [spreadMasks, spreadLoop, Nat.add_sub_cancel]
    rw [outerSpreadState_step hWin hLe hk f hf, if_neg (Nat.succ_ne_zero k)]
    exact ih (by omega)

theorem spreadLoop60_96_spec (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 60) :
    spreadLoop 60 96 9 (spreadMasks 60 96 10 10) (WheelLarge30.word (2 ^ 60) 1024 f) =
      WheelLarge30.word (2 ^ 96) 1024 f := by
  have hinit : outerSpreadState 60 96 10 9 f = WheelLarge30.word (2 ^ 60) 1024 f := by
    dsimp [outerSpreadState]
    simp [WheelLarge30.word]
  have hmain := spreadLoop_spec_general (Win := 60) (Wout := 96) (D := 10)
    (by decide) (by decide) (by decide) f (by simpa using hf) 9 (by decide)
  simpa [hinit] using hmain

lemma koggeStep_pow2_mask (mask : ℕ) (hmask : mask = 2 ^ (96 * 1024) - 1)
    {s : ℕ} (hs : 2 ^ s ≤ 1024) (h : ℕ → ℕ)
    (hh : ∀ i < 1024, h i + (if i < 2 ^ s then 0 else h (i - 2 ^ s)) < 2 ^ 96) :
    koggeStep mask s (WheelLarge30.word (2 ^ 96) 1024 h) =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => h i + (if i < 2 ^ s then 0 else h (i - 2 ^ s))) := by
  unfold koggeStep
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  let d := 2 ^ s
  have h1024 : 1024 = (1024 - d) + d := by omega
  have hshift : WheelLarge30.word (2 ^ 96) 1024 h * 2 ^ (96 * d) =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => if i < d then 0 else h (i - d)) +
      WheelLarge30.word (2 ^ 96) d (fun j => h (1024 - d + j)) * (2 ^ 96) ^ 1024 := by
    conv_lhs => rw [h1024, WheelLarge30.word_split (2 ^ 96) (1024 - d) d h]
    rw [add_mul, mul_comm ((2 ^ 96) ^ (1024 - d)), mul_assoc (WheelLarge30.word (2 ^ 96) d _),
      ← pow_mul 2 96 (1024 - d), ← pow_add, ← Nat.mul_add,
      show 1024 - d + d = 1024 from by omega, ← pow_mul 2 96 1024]
    have hlow : WheelLarge30.word (2 ^ 96) (1024 - d) h * 2 ^ (96 * d) =
        WheelLarge30.word (2 ^ 96) 1024 (fun i => if i < d then 0 else h (i - d)) := by
      have hs2 : 1024 = d + (1024 - d) := by omega
      conv_rhs => rw [hs2, WheelLarge30.word_split (2 ^ 96) d (1024 - d)]
      have hz : WheelLarge30.word (2 ^ 96) d (fun i => if i < d then 0 else h (i - d)) = 0 := by
        dsimp [WheelLarge30.word]; apply Finset.sum_eq_zero; intro i hi
        simp [Finset.mem_range.mp hi]
      rw [hz, zero_add, mul_comm]
      rw [← pow_mul]
      refine congrArg (2 ^ (96 * d) * ·) (WheelLarge30.word_congr fun j _ => ?_)
      simp [show ¬ (d + j < d) by omega]
    rw [hlow]
  rw [hshift, ← add_assoc, WheelLarge30.word_add, hmask]
  have hbound : WheelLarge30.word (2 ^ 96) 1024 (fun i => h i + (if i < d then 0 else h (i - d))) <
      (2 ^ 96) ^ 1024 := WheelLarge30.word_bound _ _ _ (Nat.two_pow_pos _) hh
  rw [Nat.and_two_pow_sub_one_eq_mod, pow_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbound]

theorem koggeStone1024_spec (f : ℕ → ℕ) (hf : ∀ i < 1024, f i < 2 ^ 60) :
    koggeStone1024 ((1 <<< (96 * 1024)) - 1) (WheelLarge30.word (2 ^ 96) 1024 f) =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.range i, f v) := by
  have hmask_full : (1 <<< (96 * 1024)) - 1 = 2 ^ (96 * 1024) - 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
  generalize hm_gen : ((1 <<< (96 * 1024)) - 1) = mask at hmask_full ⊢
  have h1024 : ∀ i < 1024, f i < 2 ^ 96 := fun i hi =>
    (hf i hi).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hf_sum_lt : ∀ (w : ℕ) (i : ℕ), i < 1024 → w ≤ 1024 →
      (∑ v ∈ Finset.Ico (i - min i w) i, f v) < 2 ^ 71 := fun w i hi hw => by
    have hle : ∑ v ∈ Finset.Ico (i - min i w) i, f v ≤ ∑ _ ∈ Finset.Ico (i - min i w) i, 2 ^ 60 :=
      Finset.sum_le_sum fun v hv => (hf v (lt_trans (Finset.mem_Ico.mp hv).2 hi)).le
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hle
    have hdiff : i - (i - min i w) ≤ 1024 := by omega
    calc ∑ v ∈ Finset.Ico (i - min i w) i, f v ≤ (i - (i - min i w)) * 2 ^ 60 := hle
      _ ≤ 1024 * 2 ^ 60 := Nat.mul_le_mul_right _ hdiff
      _ < 2 ^ 71 := by norm_num
  have hstep_ico : ∀ (s : ℕ) (w : ℕ) (hs : w = 2 ^ s) (hw : w ≤ 512),
      (fun i => (∑ v ∈ Finset.Ico (i - min i w) i, f v) +
        if i < w then 0 else ∑ v ∈ Finset.Ico ((i - w) - min (i - w) w) (i - w), f v) =
      (fun i => ∑ v ∈ Finset.Ico (i - min i (2 * w)) i, f v) := by
    intro s w _ _
    funext i
    by_cases hiw : i < w
    · have hm1 : min i w = i := Nat.min_eq_left hiw.le
      have hm2 : min i (2 * w) = i := Nat.min_eq_left (by omega)
      simp [hiw, hm1, hm2]
    · simp only [if_neg hiw]
      have hsub : Finset.Ico (i - min i (2 * w)) i =
          Finset.Ico ((i - w) - min (i - w) w) (i - w) ∪ Finset.Ico (i - w) i := by
        ext v; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico ((i - w) - min (i - w) w) (i - w)) (Finset.Ico (i - w) i) :=
        Finset.Ico_disjoint_Ico_consecutive _ _ _
      rw [hsub, Finset.sum_union hdisj, add_comm, show min i w = w from Nat.min_eq_right (by omega)]
  have hx0 : ((WheelLarge30.word (2 ^ 96) 1024 f <<< 96) &&& mask) =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.Ico (i - min i 1) i, f v) := by
    rw [Nat.shiftLeft_eq, hmask_full]
    rw [show (1024 : ℕ) = 1023 + 1 by decide, WheelLarge30.word_split (2 ^ 96) 1023 1 f]
    rw [add_mul, mul_comm ((2 ^ 96) ^ 1023), mul_assoc (WheelLarge30.word (2 ^ 96) 1 _),
      ← pow_succ, show (1023 + 1 : ℕ) = 1024 by decide]
    have hlow : WheelLarge30.word (2 ^ 96) 1023 f * 2 ^ 96 =
        WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.Ico (i - min i 1) i, f v) := by
      have hs : (1024 : ℕ) = 1 + 1023 := by decide
      conv_rhs => rw [hs, WheelLarge30.word_split (2 ^ 96) 1 1023]
      have h0 : WheelLarge30.word (2 ^ 96) 1 (fun i => ∑ v ∈ Finset.Ico (i - min i 1) i, f v) = 0 := by
        simp [WheelLarge30.word]
      rw [h0, zero_add, pow_one, mul_comm]
      refine congrArg (2 ^ 96 * ·) (WheelLarge30.word_congr fun j _ => ?_)
      have hico : Finset.Ico (1 + j - min (1 + j) 1) (1 + j) = {j} := by
        ext v; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico, Finset.sum_singleton]
    have hbd : WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.Ico (i - min i 1) i, f v) < (2 ^ 96) ^ 1024 :=
      WheelLarge30.word_bound _ _ _ (Nat.two_pow_pos _) fun i hi =>
        (hf_sum_lt 1 i hi (by decide)).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 71 < 96))
    rw [Nat.and_two_pow_sub_one_eq_mod, pow_mul, hlow,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbd]
  have hrun : ∀ (s : ℕ) (hs : 2 ^ s ≤ 512),
      koggeStep mask s
        (WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.Ico (i - min i (2 ^ s)) i, f v)) =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.Ico (i - min i (2 ^ (s + 1))) i, f v) := by
    intro s hs
    have hk := koggeStep_pow2_mask mask hmask_full (s := s) (by omega)
      (fun i => ∑ v ∈ Finset.Ico (i - min i (2 ^ s)) i, f v) fun i hi => by
        rw [show (fun i => ∑ v ∈ Finset.Ico (i - min i (2 ^ s)) i, f v) i +
            (if i < 2 ^ s then 0 else ∑ v ∈ Finset.Ico ((i - 2 ^ s) - min (i - 2 ^ s) (2 ^ s)) (i - 2 ^ s), f v) =
            ∑ v ∈ Finset.Ico (i - min i (2 * 2 ^ s)) i, f v from
          congrFun (hstep_ico s (2 ^ s) rfl hs) i]
        exact (hf_sum_lt (2 * 2 ^ s) i hi (by omega)).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 71 < 96))
    rw [hk]
    simp only [hstep_ico s (2 ^ s) rfl hs, pow_succ']
  have hx0' : ((WheelLarge30.word (2 ^ 96) 1024 f <<< 96) &&& mask) =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.Ico (i - min i (2 ^ 0)) i, f v) := hx0
  dsimp only [koggeStone1024]
  rw [hx0', hrun 0 (by decide),
      hrun 1 (by decide), hrun 2 (by decide), hrun 3 (by decide), hrun 4 (by decide),
      hrun 5 (by decide), hrun 6 (by decide), hrun 7 (by decide), hrun 8 (by decide),
      hrun 9 (by decide)]
  apply WheelLarge30.word_congr
  intro i hi
  have h1024' : min i (2 ^ 10) = i := Nat.min_eq_left (by omega)
  simp only [h1024', Nat.sub_self, ← Finset.range_eq_Ico]

structure Ctx where
  sm60_96 : List ℕ
  mask60_1024 : ℕ
  mask96_1 : ℕ
  mask96_1024 : ℕ
  ones96 : ℕ
  guard96 : ℕ
  idx96 : ℕ
  cap94 : ℕ
  logBLo56 : ℕ
  logBHi56 : ℕ
  M2 : ℕ
  M4 : ℕ

def mkCtx : Ctx :=
  let b96 := (1 <<< 96) - 1
  let cap96 := 1 <<< (96 * 1024)
  let ones96 := (cap96 - 1) / b96
  let m2 := Nat.pow M 2
  { sm60_96 := spreadMasks 60 96 10 10
    mask60_1024 := (1 <<< (60 * 1024)) - 1
    mask96_1 := b96
    mask96_1024 := cap96 - 1
    ones96 := ones96
    guard96 := ones96 * (1 <<< 95)
    idx96 := ((1024 * cap96 - ones96) / b96) - ones96
    cap94 := 1 <<< 93
    logBLo56 := 30 * WheelLarge30.log2Lo56
    logBHi56 := 30 * WheelLarge30.log2Hi56
    M2 := m2
    M4 := Nat.pow m2 2 }

def cachedCtx : { c : Ctx // c = mkCtx } := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; reduce; rfl

def tileCheck (ctx : Ctx) (K : ℕ) (A_tile B_tile net0 : ℤ) (raw : ℕ) : Bool × ℕ :=
  if 1 ≤ K && K ≤ 1024 then
    let w := spreadLoop 60 96 9 ctx.sm60_96 raw
    let pref := koggeStone1024 ctx.mask96_1024 w
    let km := K - 1
    let sumK := ((pref >>> (96 * km)) &&& ctx.mask96_1) + ((w >>> (96 * km)) &&& ctx.mask96_1)
    let C0 : ℤ := A_tile - net0
    let C_pos := C0.toNat
    let C_neg := (-C0).toNat
    let S0 : ℤ := B_tile + Int.ofNat deltaBias
    let S_pos := S0.toNat
    let S_neg := (-S0).toNat
    let bndOk := C_pos < ctx.cap94 && C_neg < ctx.cap94 &&
      S_pos * 1024 < ctx.cap94 && S_neg * 1024 < ctx.cap94
    let maskK := if K == 1024 then ctx.mask96_1024 else (1 <<< (96 * K)) - 1
    let lhs := (C_pos * ctx.ones96 + S_pos * ctx.idx96) &&& maskK
    let rhs := pref + C_neg * ctx.ones96 + S_neg * ctx.idx96
    let ok := bndOk && (((ctx.guard96 + rhs - lhs) &&& ctx.guard96) == ctx.guard96)
    (ok, sumK)
  else (false, 0)

theorem tileCheck_sound
    (ctx : Ctx) (hctx : ctx = mkCtx)
    (K : ℕ) (A_tile B_tile net0 : ℤ) (f : ℕ → ℕ)
    (hf : ∀ i < 1024, f i < 2 ^ 60)
    (raw : ℕ) (hraw : raw = WheelLarge30.word (2 ^ 60) 1024 f)
    (hok : (tileCheck ctx K A_tile B_tile net0 raw).1 = true) :
    1 ≤ K ∧ K ≤ 1024 ∧
    (tileCheck ctx K A_tile B_tile net0 raw).2 = ∑ v ∈ Finset.range K, f v ∧
    ∀ i < K,
      ((A_tile + B_tile * (i : ℤ) : ℤ) : ℝ) ≤
        ((net0 + ((∑ v ∈ Finset.range i, f v : ℕ) : ℤ) - ((i * deltaBias : ℕ) : ℤ) : ℤ) : ℝ) := by
  subst hctx
  dsimp only [tileCheck] at hok ⊢
  have hK_and : (decide (1 ≤ K) && decide (K ≤ 1024)) = true := by
    by_contra h
    have hf0 : (decide (1 ≤ K) && decide (K ≤ 1024)) = false := Bool.eq_false_iff.mpr h
    simp [hf0] at hok
  have hK1 : 1 ≤ K := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hK_and).1
  have hKmax : K ≤ 1024 := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hK_and).2
  simp only [hK_and, ↓reduceIte] at hok ⊢
  have hw_eq : spreadLoop 60 96 9 mkCtx.sm60_96 raw = WheelLarge30.word (2 ^ 96) 1024 f := by
    rw [hraw]
    exact spreadLoop60_96_spec f hf
  have hpref_eq : koggeStone1024 mkCtx.mask96_1024 (spreadLoop 60 96 9 mkCtx.sm60_96 raw) =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => ∑ v ∈ Finset.range i, f v) := by
    rw [hw_eq]
    exact koggeStone1024_spec f hf
  have hkm : K - 1 < 1024 := by omega
  have hpref_lt : ∀ i < 1024, (∑ v ∈ Finset.range i, f v) < 2 ^ 71 := fun i hi => by
    have hle : ∑ v ∈ Finset.range i, f v ≤ ∑ _ ∈ Finset.range i, 2 ^ 60 :=
      Finset.sum_le_sum fun v hv => (hf v (lt_trans (Finset.mem_range.mp hv) hi)).le
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    calc ∑ v ∈ Finset.range i, f v ≤ i * 2 ^ 60 := hle
      _ ≤ 1024 * 2 ^ 60 := Nat.mul_le_mul_right _ hi.le
      _ < 2 ^ 71 := by norm_num
  have hf96 : ∀ i < 1024, f i < 2 ^ 96 := fun i hi => (hf i hi).trans (by decide)
  have hpref96 : ∀ i < 1024, (∑ v ∈ Finset.range i, f v) < 2 ^ 96 := fun i hi => (hpref_lt i hi).trans (by decide)
  have hsumK : ((koggeStone1024 mkCtx.mask96_1024 (spreadLoop 60 96 9 mkCtx.sm60_96 raw) >>> (96 * (K - 1))) &&&
      mkCtx.mask96_1) +
      ((spreadLoop 60 96 9 mkCtx.sm60_96 raw >>> (96 * (K - 1))) &&& mkCtx.mask96_1) =
      ∑ v ∈ Finset.range K, f v := by
    have hmask : mkCtx.mask96_1 = 2 ^ 96 - 1 := by
      change (1 <<< 96) - 1 = 2 ^ 96 - 1; rw [Nat.shiftLeft_eq, one_mul]
    rw [hpref_eq, hw_eq, hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have hl1 := WheelLarge30.lane_word 96 1024 (fun i => ∑ v ∈ Finset.range i, f v) hpref96 hkm
    have hl2 := WheelLarge30.lane_word 96 1024 f hf96 hkm
    unfold WheelLarge30.lane at hl1 hl2
    rw [hl1, hl2, show K = (K - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]
  refine ⟨hK1, hKmax, hsumK, ?_⟩
  let C0 : ℤ := A_tile - net0
  let C_pos := C0.toNat
  let C_neg := (-C0).toNat
  let S0 : ℤ := B_tile + Int.ofNat deltaBias
  let S_pos := S0.toNat
  let S_neg := (-S0).toNat
  have hsplit_ok := Bool.and_eq_true_iff.mp hok
  have hbnd1 := Bool.and_eq_true_iff.mp hsplit_ok.1
  have hbnd2 := Bool.and_eq_true_iff.mp hbnd1.1
  have hbnd3 := Bool.and_eq_true_iff.mp hbnd2.1
  have hcap94 : mkCtx.cap94 = 2 ^ 93 := by change (1 <<< 93) = 2 ^ 93; rw [Nat.shiftLeft_eq, one_mul]
  have hCpos_lt : C_pos < 2 ^ 93 := hcap94 ▸ decide_eq_true_eq.mp hbnd3.1
  have hCneg_lt : C_neg < 2 ^ 93 := hcap94 ▸ decide_eq_true_eq.mp hbnd3.2
  have hSpos_lt : S_pos * 1024 < 2 ^ 93 := hcap94 ▸ decide_eq_true_eq.mp hbnd2.2
  have hSneg_lt : S_neg * 1024 < 2 ^ 93 := hcap94 ▸ decide_eq_true_eq.mp hbnd1.2
  have hguard_check := beq_iff_eq.mp hsplit_ok.2
  have hones : mkCtx.ones96 = WheelLarge30.word (2 ^ 96) 1024 (fun _ => 1) := by
    change ((1 <<< (96 * 1024)) - 1) / ((1 <<< 96) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, pow_mul,
      WheelLarge30.ones 1024 (2 ^ 96) (by decide)]
  have hidx : mkCtx.idx96 = WheelLarge30.word (2 ^ 96) 1024 id := by
    change ((1024 * (1 <<< (96 * 1024)) - ((1 <<< (96 * 1024)) - 1) / ((1 <<< 96) - 1)) / ((1 <<< 96) - 1)) -
        ((1 <<< (96 * 1024)) - 1) / ((1 <<< 96) - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, pow_mul,
      WheelLarge30.indices 1024 (2 ^ 96) (by decide)]
  have hguard_eq : mkCtx.guard96 = WheelLarge30.word (2 ^ 96) 1024 (fun _ => 2 ^ 95) := by
    change mkCtx.ones96 * (1 <<< 95) = _
    rw [hones, mul_comm, WheelLarge30.word_mul_left, Nat.shiftLeft_eq, one_mul]
    apply WheelLarge30.word_congr; intro _ _; simp
  let f_lhs : ℕ → ℕ := fun i => if i < K then C_pos + S_pos * i else 0
  let f_rhs : ℕ → ℕ := fun i => (∑ v ∈ Finset.range i, f v) + C_neg + S_neg * i
  have hf_lhs_lt : ∀ i < 1024, f_lhs i < 2 ^ 95 := fun i hi => by
    dsimp [f_lhs]
    split_ifs
    · have : S_pos * i ≤ S_pos * 1024 := Nat.mul_le_mul_left _ hi.le
      omega
    · positivity
  have hf_rhs_lt : ∀ i < 1024, f_rhs i < 2 ^ 95 := fun i hi => by
    dsimp [f_rhs]
    have h1 := hpref_lt i hi
    have h2 : S_neg * i ≤ S_neg * 1024 := Nat.mul_le_mul_left _ hi.le
    have h70 : (2 : ℕ) ^ 71 < 2 ^ 93 := by decide
    omega
  have hlhs_full : C_pos * mkCtx.ones96 + S_pos * mkCtx.idx96 =
      WheelLarge30.word (2 ^ 96) 1024 (fun i => C_pos + S_pos * i) := by
    rw [hones, hidx, WheelLarge30.word_mul_left, WheelLarge30.word_mul_left, WheelLarge30.word_add]
    apply WheelLarge30.word_congr; intro i _; simp
  have hlhs_word : ((C_pos * mkCtx.ones96 + S_pos * mkCtx.idx96) &&&
      (if K == 1024 then mkCtx.mask96_1024 else (1 <<< (96 * K)) - 1)) =
      WheelLarge30.word (2 ^ 96) 1024 f_lhs := by
    rw [hlhs_full]
    have hsplit_mask : (if K == 1024 then mkCtx.mask96_1024 else (1 <<< (96 * K)) - 1) =
        WheelLarge30.word (2 ^ 96) 1024 (fun i => if i < K then 2 ^ 96 - 1 else 0) := by
      have hsub : 1024 = K + (1024 - K) := by omega
      have hmaskK_eq : (if K == 1024 then mkCtx.mask96_1024 else (1 <<< (96 * K)) - 1) = (2 ^ 96) ^ K - 1 := by
        split_ifs with hk
        · have hk1024 : K = 1024 := beq_iff_eq.mp hk
          subst hk1024; change (1 <<< (96 * 1024)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul, pow_mul]
        · rw [Nat.shiftLeft_eq, one_mul, pow_mul]
      rw [hmaskK_eq]
      conv_rhs => rw [hsub, WheelLarge30.word_split (2 ^ 96) K (1024 - K)]
      have hz : WheelLarge30.word (2 ^ 96) (1024 - K) (fun j => if K + j < K then 2 ^ 96 - 1 else 0) = 0 := by
        dsimp [WheelLarge30.word]; apply Finset.sum_eq_zero; intro j _; simp
      rw [hz, mul_zero, add_zero]
      have hones_K := WheelLarge30.ones K (2 ^ 96) (by decide)
      have h1 : WheelLarge30.word (2 ^ 96) K (fun _ => 2 ^ 96 - 1) =
          WheelLarge30.word (2 ^ 96) K (fun _ => 1) * (2 ^ 96 - 1) := by
        rw [mul_comm, WheelLarge30.word_mul_left]; apply WheelLarge30.word_congr; intro _ _; simp
      rw [WheelLarge30.word_congr (fun i hi => by simp [hi] : ∀ i < K, (if i < K then 2 ^ 96 - 1 else 0) = 2 ^ 96 - 1),
        h1, ← hones_K]
      have hdvd : 2 ^ 96 - 1 ∣ (2 ^ 96) ^ K - 1 := by
        have h1K : 1 ≤ (2 ^ 96) ^ K := Nat.one_le_pow K _ (by decide)
        have hm : 1 ≡ (2 ^ 96) ^ K [MOD 2 ^ 96 - 1] := by
          simpa using ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 2 ^ 96)).2 dvd_rfl).pow K
        exact (Nat.modEq_iff_dvd' h1K).1 hm
      exact (Nat.div_mul_cancel hdvd).symm
    rw [hsplit_mask, word_and_eq (by decide) _ _ (fun i hi => by
      have : S_pos * i ≤ S_pos * 1024 := Nat.mul_le_mul_left _ hi.le; omega)
      (fun _ _ => by split_ifs <;> decide)]
    apply WheelLarge30.word_congr
    intro i hi
    dsimp [f_lhs]
    split_ifs
    · have : C_pos + S_pos * i < 2 ^ 96 := by
        have : S_pos * i ≤ S_pos * 1024 := Nat.mul_le_mul_left _ hi.le; omega
      change (C_pos + S_pos * i) &&& (2 ^ 96 - 1) = C_pos + S_pos * i; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
    · simp
  have hrhs_word : (koggeStone1024 mkCtx.mask96_1024 (spreadLoop 60 96 9 mkCtx.sm60_96 raw) +
      C_neg * mkCtx.ones96 + S_neg * mkCtx.idx96) = WheelLarge30.word (2 ^ 96) 1024 f_rhs := by
    rw [hpref_eq, hones, hidx, WheelLarge30.word_mul_left, WheelLarge30.word_mul_left,
      WheelLarge30.word_add, WheelLarge30.word_add]
    apply WheelLarge30.word_congr
    intro i _; dsimp [f_rhs]; ring
  rw [hlhs_word, hrhs_word, hguard_eq] at hguard_check
  have hle_all := WheelLarge30.all_le 95 1024 (2 ^ 96) rfl f_lhs f_rhs hf_lhs_lt hf_rhs_lt hguard_check
  intro i hi
  have hfi := hle_all i (lt_of_lt_of_le hi hKmax)
  dsimp [f_lhs, f_rhs] at hfi
  rw [ite_eq_left hi] at hfi
  have hfiZ : (C_pos : ℤ) + (S_pos : ℤ) * (i : ℤ) ≤
      ((∑ v ∈ Finset.range i, f v : ℕ) : ℤ) + (C_neg : ℤ) + (S_neg : ℤ) * (i : ℤ) := by
    exact_mod_cast hfi
  have hC_id : (C_pos : ℤ) - (C_neg : ℤ) = C0 := Int.toNat_sub_toNat_neg C0
  have hS_id : (S_pos : ℤ) - (S_neg : ℤ) = S0 := Int.toNat_sub_toNat_neg S0
  have hZ : A_tile + B_tile * (i : ℤ) ≤
      net0 + ((∑ v ∈ Finset.range i, f v : ℕ) : ℤ) - ((i * deltaBias : ℕ) : ℤ) := by
    have hC' : (C_pos : ℤ) - (C_neg : ℤ) = A_tile - net0 := hC_id
    have hSi : (S_pos : ℤ) * (i : ℤ) - (S_neg : ℤ) * (i : ℤ) =
        B_tile * (i : ℤ) + ((i * deltaBias : ℕ) : ℤ) := by
      rw [← sub_mul, hS_id]; dsimp only [S0]; rw [Int.ofNat_eq_natCast]; push_cast; ring
    linarith only [hfiZ, hC', hSi]
  exact_mod_cast hZ

structure GridCheckpoint where
  r : ℕ
  net : ℤ
  mobD : ℕ
  H_lo : ℕ
  H_hi : ℕ
  M_int : ℤ
  L_lo : ℤ
  L_hi : ℤ
  A_int : ℕ
  AL_lo : ℕ

def cpToMob (cp : GridCheckpoint) : WheelLarge30.MobState :=
  ⟨cp.mobD, cp.H_lo, cp.H_hi, cp.M_int, cp.L_lo, cp.L_hi, cp.A_int, cp.AL_lo⟩

def cpEq (a b : GridCheckpoint) : Bool :=
  a.r == b.r && a.net == b.net && a.mobD == b.mobD && a.H_lo == b.H_lo && a.H_hi == b.H_hi &&
  a.M_int == b.M_int && a.L_lo == b.L_lo && a.L_hi == b.L_hi && a.A_int == b.A_int && a.AL_lo == b.AL_lo

structure WalkState where
  r : ℕ
  net : ℤ
  mob : WheelLarge30.MobState

def cpToWalk (cp : GridCheckpoint) : WalkState := ⟨cp.r, cp.net, cpToMob cp⟩

def walkToCp (st : WalkState) : GridCheckpoint :=
  ⟨st.r, st.net, st.mob.D, st.mob.H_lo, st.mob.H_hi, st.mob.M_int,
    st.mob.L_lo, st.mob.L_hi, st.mob.A_int, st.mob.AL_lo⟩

lemma cpEq_eq {a b : GridCheckpoint} (h : cpEq a b = true) : a = b := by
  cases a; cases b
  simp only [cpEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl

def WalkState.Ok (st : WalkState) : Prop :=
  st.r ≤ nGrid ∧
  st.net = T784G4.Stage2.powerData.shortAt st.r ∧
  st.mob.Valid WheelLarge30.roughMu ∧
  1 ≤ st.mob.D ∧
  st.mob.D ≤ ⌊Real.exp (((gridU st.r - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B

lemma cp_walkToCp_ok {cp : GridCheckpoint} : walkToCp (cpToWalk cp) = cp := by
  cases cp; rfl

def bracketInts (j : ℕ) : ℕ × ℕ :=
  let b := T784G4.Stage1.expBracket56 j
  (b.1 >>> 56, cdiv b.2 Q56)

lemma bracketInts_spec {j : ℕ} (hj : j / R < nAnchors) :
    ((bracketInts j).1 : ℝ) ≤ Real.exp ((j : ℝ) / (M : ℝ)) ∧
    Real.exp ((j : ℝ) / (M : ℝ)) ≤ ((bracketInts j).2 : ℝ) := by
  have hsp := T784G4.Stage1.expBracket56_spec hj
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  dsimp [bracketInts]
  constructor
  · have hdiv : (((T784G4.Stage1.expBracket56 j).1 >>> 56 : ℕ) : ℝ) ≤
        ((T784G4.Stage1.expBracket56 j).1 : ℝ) / (Q56 : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hQ : (Q56 : ℝ) = ((2 ^ 56 : ℕ) : ℝ) := by unfold Q56; push_cast; rfl
      rw [hQ]; exact Nat.cast_div_le
    exact hdiv.trans hsp.1
  · exact hsp.2.trans (nat_le_cdiv_real _ (by unfold Q56; positivity))

def findSafeKLoop (dNext j0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if hi ≤ lo then lo
      else
        let mid := (lo + hi + 1) / 2
        if (T784G4.Stage1.expBracket56 (j0 + mid - 1)).2 < dNext * B * Q56 then
          findSafeKLoop dNext j0 fuel mid hi
        else
          findSafeKLoop dNext j0 fuel lo (mid - 1)

lemma findSafeKLoop_spec (dNext j0 fuel lo hi : ℕ)
    (hlo1 : 1 ≤ lo) (hlo_hi : lo ≤ hi)
    (hsafe : (T784G4.Stage1.expBracket56 (j0 + lo - 1)).2 < dNext * B * Q56) :
    let K := findSafeKLoop dNext j0 fuel lo hi
    lo ≤ K ∧ K ≤ hi ∧ (T784G4.Stage1.expBracket56 (j0 + K - 1)).2 < dNext * B * Q56 := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨le_rfl, hlo_hi, hsafe⟩
  | succ fuel ih =>
    unfold findSafeKLoop
    by_cases hle : hi ≤ lo
    · rw [ite_eq_left hle]; exact ⟨le_rfl, hlo_hi, hsafe⟩
    · rw [ite_eq_right hle]
      dsimp only
      by_cases hbr : (T784G4.Stage1.expBracket56 (j0 + (lo + hi + 1) / 2 - 1)).2 < dNext * B * Q56
      · rw [ite_eq_left hbr]
        have hr := ih ((lo + hi + 1) / 2) hi (by omega) (by omega) hbr
        exact ⟨by omega, hr.2.1, hr.2.2⟩
      · rw [ite_eq_right hbr]
        have hr := ih lo ((lo + hi + 1) / 2 - 1) hlo1 (by omega) hsafe
        exact ⟨hr.1, by omega, hr.2.2⟩

def syncMob (ctx : Ctx) (bLoL : ℕ) (mob : WheelLarge30.MobState) : Bool × WheelLarge30.MobState :=
  let dNext := WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob.D + 1)
  if dNext * B * Q56 ≤ bLoL then
    let targetD := bLoL / (B * Q56)
    if targetD ≤ DMax then
      WheelLarge30.advanceMob WheelLarge30.roughMu WheelLarge30.logNatBounds56
        ctx.logBLo56 ctx.logBHi56 targetD mob
    else (false, mob)
  else (true, mob)

lemma syncMob_sound
    {ctx : Ctx} (hctx : ctx = mkCtx) {j0 : ℕ}
    (hjMin : jMin ≤ j0) (hjMax : j0 ≤ jMax)
    {mob mob1 : WheelLarge30.MobState}
    (hmob : mob.Valid WheelLarge30.roughMu) (hD1 : 1 ≤ mob.D)
    (hD_lo : mob.D ≤ ⌊Real.exp (((j0 - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B)
    (hok : syncMob ctx (T784G4.Stage1.expBracket56 (j0 - L)).1 mob = (true, mob1)) :
    mob1.Valid WheelLarge30.roughMu ∧ 1 ≤ mob1.D ∧
    mob1.D ≤ ⌊Real.exp (((j0 - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B := by
  subst hctx
  have hjL_anc : (j0 - L) / R < nAnchors := by
    have h1 : jMin ≤ j0 := hjMin
    have h2 : j0 ≤ jMax := hjMax
    dsimp only [R, nAnchors, L, jMin, jMax] at h1 h2 ⊢; omega
  have hbrL := T784G4.Stage1.expBracket56_spec hjL_anc
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hB : 0 < B := by unfold B; positivity
  let bLoL := (T784G4.Stage1.expBracket56 (j0 - L)).1
  have hq_le : bLoL / (B * Q56) ≤ ⌊Real.exp (((j0 - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B := by
    have hmul1 : ((bLoL / (B * Q56) * B : ℕ) : ℝ) * (Q56 : ℝ) ≤ (bLoL : ℝ) := by
      have hnat : bLoL / (B * Q56) * (B * Q56) ≤ bLoL := Nat.div_mul_le_self bLoL (B * Q56)
      have hcast : ((bLoL / (B * Q56) * (B * Q56) : ℕ) : ℝ) ≤ (bLoL : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; nlinarith only [hcast]
    have hmul2 : ((bLoL / (B * Q56) * B : ℕ) : ℝ) ≤ Real.exp (((j0 - L : ℕ) : ℝ) / (M : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right hmul1 hQ56.le
      rw [mul_div_cancel_right₀ _ hQ56.ne'] at hdiv
      exact hdiv.trans hbrL.1
    have hfl : bLoL / (B * Q56) * B ≤ ⌊Real.exp (((j0 - L : ℕ) : ℝ) / (M : ℝ))⌋₊ :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr hmul2
    have hdm := Nat.div_le_div_right (c := B) hfl
    rwa [Nat.mul_div_cancel _ hB] at hdm
  dsimp only [syncMob] at hok
  split_ifs at hok with hcross hmax
  · have hlogB_lo : (mkCtx.logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) := by
      change ((30 * WheelLarge30.log2Lo56 : ℕ) : ℝ) ≤ _
      have hb := WheelLarge30.logB_bounds56.1; rw [wl_Q56_eq, wl_B_eq] at hb; push_cast at hb ⊢; exact hb
    have hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (mkCtx.logBHi56 : ℝ) := by
      change _ ≤ ((30 * WheelLarge30.log2Hi56 : ℕ) : ℝ)
      have hb := WheelLarge30.logB_bounds56.2; rw [wl_Q56_eq, wl_B_eq] at hb; push_cast at hb ⊢; exact hb
    have hadv := WheelLarge30.advanceMob_sound hlogB_lo hlogB_hi
      (fun n hn => WheelLarge30.logNatBounds56_spec hn) hmob hok
    have hD1' : 1 ≤ mob1.D := by
      have hdn : mob.D < WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob.D + 1) :=
        (WheelLarge30.nextNonZeroMuLoop_spec WheelLarge30.roughMu (DMax + 1) (mob.D + 1)).1
      have hge_mob : mob.D ≤ bLoL / (B * Q56) := by
        rcases Nat.lt_or_ge (bLoL / (B * Q56)) mob.D with hlt | hle
        · have : bLoL / (B * Q56) + 1 ≤ mob.D := hlt
          have h1 : (bLoL / (B * Q56) + 1) * (B * Q56) ≤ mob.D * (B * Q56) := Nat.mul_le_mul_right _ this
          have h2 : mob.D * (B * Q56) <
              WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob.D + 1) * (B * Q56) :=
            Nat.mul_lt_mul_of_pos_right hdn (by unfold B Q56; norm_num)
          have h3 : bLoL < (bLoL / (B * Q56) + 1) * (B * Q56) := by
            have := Nat.lt_div_mul_add (a := bLoL) (by unfold B Q56; norm_num : 0 < B * Q56)
            linarith [Nat.add_mul (bLoL / (B * Q56)) 1 (B * Q56)]
          have h4 : WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob.D + 1) * (B * Q56) ≤ bLoL := by
            simpa [mul_assoc] using hcross
          omega
        · exact hle
      rw [hadv.2]; exact hD1.trans hge_mob
    exact ⟨hadv.1, hD1', hadv.2 ▸ hq_le⟩
  · simp at hok
  · simp only [Prod.mk.injEq, true_and] at hok
    subst hok
    exact ⟨hmob, hD1, hD_lo⟩

def blkRemValid (b off remSteps rem : ℕ) : Prop :=
  off + remSteps ≤ streamBlk ∧ streamBlk * b + off + remSteps ≤ nGrid ∧
  rem = WheelLarge30.word (2 ^ 60) (streamBlk - off)
    (fun u => if streamBlk * b + off + u < nGrid then
      T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias)

lemma blkRemValid_shift {b off remSteps rem used : ℕ}
    (hrem : blkRemValid b off remSteps rem) (hused : used ≤ remSteps) :
    blkRemValid b (off + used) (remSteps - used) (rem >>> (60 * used)) := by
  rcases hrem with ⟨hoff, hgrid, hword⟩
  refine ⟨by omega, by omega, ?_⟩
  have hsub : streamBlk - off = used + (streamBlk - (off + used)) := by omega
  rw [hword, hsub, WheelLarge30.word_split (2 ^ 60) used (streamBlk - (off + used)),
    Nat.shiftRight_eq_div_pow, ← pow_mul, mul_comm 60 used]
  have hbound : WheelLarge30.word (2 ^ 60) used
      (fun u => if streamBlk * b + off + u < nGrid then
        T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias) < (2 ^ 60) ^ used :=
    WheelLarge30.word_bound _ _ _ (Nat.two_pow_pos 60) fun u _ => by
      split_ifs with hg
      · exact T784G4.Stage2.powerData_valid.2.2.1 _ hg
      · dsimp [deltaBias]; decide
  have hpow : (2 ^ 60) ^ used = 2 ^ (used * 60) := by rw [← pow_mul, mul_comm]
  rw [← hpow, mul_comm ((2 ^ 60) ^ used), Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos 60) used),
    Nat.div_eq_of_lt hbound, zero_add]
  apply WheelLarge30.word_congr; intro j _
  simp only [Nat.add_assoc]

lemma blkRemValid_mask1024 {b off remSteps rem K : ℕ}
    (hrem : blkRemValid b off remSteps rem) (hK : K ≤ remSteps) :
    let f : ℕ → ℕ := fun u =>
      if u < streamBlk - off then
        (if streamBlk * b + off + u < nGrid then
          T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias)
      else 0
    (∀ u < 1024, f u < 2 ^ 60) ∧
    (rem &&& mkCtx.mask60_1024 = WheelLarge30.word (2 ^ 60) 1024 f) ∧
    (∀ u < K, f u = T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u)) := by
  intro f
  rcases hrem with ⟨hoff, hgrid, hword⟩
  have hf_val : ∀ u, (if streamBlk * b + off + u < nGrid then
      T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias) < 2 ^ 60 := fun u => by
    split_ifs with hg
    · exact T784G4.Stage2.powerData_valid.2.2.1 _ hg
    · dsimp [deltaBias]; decide
  have hf_lt : ∀ u < 1024, f u < 2 ^ 60 := fun u _ => by
    dsimp [f]
    by_cases h : u < streamBlk - off
    · rw [ite_eq_left h]; exact hf_val u
    · rw [ite_eq_right h]; exact Nat.two_pow_pos 60
  have hf_K : ∀ u < K, f u = T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) := fun u hu => by
    dsimp [f]
    have h1 : u < streamBlk - off := by omega
    have h2 : streamBlk * b + off + u < nGrid := by omega
    rw [ite_eq_left h1, ite_eq_left h2]
  have hmask_eq : rem &&& mkCtx.mask60_1024 = WheelLarge30.word (2 ^ 60) 1024 f := by
    have hmask : mkCtx.mask60_1024 = 2 ^ (60 * 1024) - 1 := by change (1 <<< (60 * 1024)) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, pow_mul, hword]
    rcases le_or_gt 1024 (streamBlk - off) with hge | hlt
    · have hsub : streamBlk - off = 1024 + (streamBlk - off - 1024) := by omega
      rw [hsub, WheelLarge30.word_split (2 ^ 60) 1024 (streamBlk - off - 1024),
        mul_comm ((2 ^ 60) ^ 1024), Nat.add_mul_mod_self_right]
      have hw_eq : WheelLarge30.word (2 ^ 60) 1024
          (fun u => if streamBlk * b + off + u < nGrid then
            T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias) =
          WheelLarge30.word (2 ^ 60) 1024 f :=
        WheelLarge30.word_congr fun u hu => by dsimp [f]; rw [ite_eq_left (lt_of_lt_of_le hu hge)]
      rw [hw_eq, Nat.mod_eq_of_lt (WheelLarge30.word_bound _ _ _ (Nat.two_pow_pos 60) hf_lt)]
    · have hw_le : WheelLarge30.word (2 ^ 60) (streamBlk - off)
          (fun u => if streamBlk * b + off + u < nGrid then
            T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias) < (2 ^ 60) ^ 1024 := by
        have hb := WheelLarge30.word_bound (2 ^ 60) (streamBlk - off) _ (Nat.two_pow_pos 60) (fun u _ => hf_val u)
        exact hb.trans_le (Nat.pow_le_pow_right (Nat.two_pow_pos 60) hlt.le)
      rw [Nat.mod_eq_of_lt hw_le]
      have hsub : 1024 = (streamBlk - off) + (1024 - (streamBlk - off)) := by omega
      conv_rhs => rw [hsub, WheelLarge30.word_split (2 ^ 60) (streamBlk - off)]
      have hz : WheelLarge30.word (2 ^ 60) (1024 - (streamBlk - off))
          (fun j => f (streamBlk - off + j)) = 0 := by
        dsimp [WheelLarge30.word]; apply Finset.sum_eq_zero; intro j _
        dsimp [f]; rw [ite_eq_right (by omega), zero_mul]
      rw [hz, mul_zero, add_zero]
      exact WheelLarge30.word_congr fun u hu => by dsimp [f]; rw [ite_eq_left hu]
  exact ⟨hf_lt, hmask_eq, hf_K⟩

lemma blkRemValid_delta0 {b off remSteps rem : ℕ}
    (hrem : blkRemValid b off remSteps rem) (hpos : 1 ≤ remSteps) :
    rem &&& ((1 <<< 60) - 1) = T784G4.Stage2.powerData.deltaAt (streamBlk * b + off) := by
  rcases hrem with ⟨hoff, hgrid, hword⟩
  have hmask : (1 <<< 60) - 1 = 2 ^ 60 - 1 := by simp [Nat.shiftLeft_eq]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, hword]
  have hsub : streamBlk - off = 1 + (streamBlk - off - 1) := by omega
  rw [hsub, WheelLarge30.word_split (2 ^ 60) 1 (streamBlk - off - 1)]
  simp only [WheelLarge30.word, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one, Nat.add_zero]
  have hg : streamBlk * b + off < nGrid := by omega
  have hlt60 : T784G4.Stage2.powerData.deltaAt (streamBlk * b + off) < 2 ^ 60 :=
    T784G4.Stage2.powerData_valid.2.2.1 _ hg
  rw [ite_eq_left hg, mul_comm (2 ^ 60), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt60]

def walkStepNormal (ctx : Ctx) (wcB K rem : ℕ) (st : WalkState) (mob1 : WheelLarge30.MobState) :
    Bool × WalkState × ℕ × ℕ :=
  let j0 := gridU st.r
  let (x0_lo, x0_hi) := bracketInts j0
  let ab := tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 j0 K x0_lo x0_hi
    mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo
  let (okT, sumK) := tileCheck ctx K ab.1 ab.2 st.net (rem &&& ctx.mask60_1024)
  let net' := st.net + Int.ofNat sumK - Int.ofNat (K * deltaBias)
  (okT, ⟨st.r + K, net', mob1⟩, K, rem >>> (60 * K))

def walkStepCross (ctx : Ctx) (wcB dNext rem : ℕ) (st : WalkState) (mob1 : WheelLarge30.MobState) :
    Bool × WalkState × ℕ × ℕ :=
  let j0 := gridU st.r
  let bHi0 := (T784G4.Stage1.expBracket56 j0).2
  let dNext2 := WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (dNext + 1)
  let (x0_lo, x0_hi) := bracketInts j0
  let ab := tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 j0 1 x0_lo x0_hi
    mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo
  let (llo, lhi) := WheelLarge30.logNatBounds56 dNext
  let pen := crossPenUpper wcB ctx.logBLo56 ctx.logBHi56 j0 x0_hi dNext llo lhi
  let mu := WheelLarge30.roughMu dNext
  let okC := decide (dNext ≤ DMax) && decide (bHi0 < dNext2 * B * Q56) &&
    (mu == 1 || mu == -1) && decide (Q56 ≤ ctx.logBLo56) &&
    decide (ab.1 + Int.ofNat pen ≤ st.net)
  let delta0 := rem &&& ((1 <<< 60) - 1)
  let net' := st.net + Int.ofNat delta0 - Int.ofNat deltaBias
  (okC, ⟨st.r + 1, net', mob1⟩, 1, rem >>> 60)

def walkStepAux (ctx : Ctx) (wcB remSteps rem : ℕ) (st : WalkState)
    (sm : Bool × WheelLarge30.MobState) : Bool × WalkState × ℕ × ℕ :=
  if remSteps == 0 then (false, st, 0, rem)
  else
    if !sm.1 then (false, st, 0, rem)
    else
      let j0 := gridU st.r
      let mob1 := sm.2
      let dNext := WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)
      let maxK := min tileMaxK remSteps
      let bHiMax := (T784G4.Stage1.expBracket56 (j0 + maxK - 1)).2
      if bHiMax < dNext * B * Q56 then
        walkStepNormal ctx wcB maxK rem st mob1
      else
        let bHi0 := (T784G4.Stage1.expBracket56 j0).2
        if bHi0 < dNext * B * Q56 then
          let K := findSafeKLoop dNext j0 11 1 maxK
          walkStepNormal ctx wcB K rem st mob1
        else
          walkStepCross ctx wcB dNext rem st mob1

def walkStep (ctx : Ctx) (wcB : ℕ) (remSteps rem : ℕ) (st : WalkState) :
    Bool × WalkState × ℕ × ℕ :=
  walkStepAux ctx wcB remSteps rem st
    (syncMob ctx (T784G4.Stage1.expBracket56 (gridU st.r - L)).1 st.mob)

lemma jmax_bounds_of_bracket
    (hjMaxB : (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56)
    {U : ℕ} (hU : U ≤ jMax) :
    node U / B ≤ DMax ∧ node U < 41 ^ 9 := by
  have hj_ancM : jMax / R < nAnchors := by dsimp [R, nAnchors, jMax]; decide
  have hbrM := T784G4.Stage1.expBracket56_spec hj_ancM
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hB : 0 < B := by unfold B; positivity
  have hnode_le : node U ≤ node jMax :=
    Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hU) hM.le))
  have hnode_lt : node jMax < (DMax + 1) * B := by
    have h1 := (Nat.floor_le (Real.exp_pos _).le).trans hbrM.2
    have h2 : ((T784G4.Stage1.expBracket56 jMax).2 : ℝ) < (((DMax + 1) * B * Q56 : ℕ) : ℝ) := by
      exact_mod_cast hjMaxB
    have h3 : ((T784G4.Stage1.expBracket56 jMax).2 : ℝ) / (Q56 : ℝ) < (((DMax + 1) * B : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hQ56]; push_cast at h2 ⊢; linarith
    exact_mod_cast h1.trans_lt h3
  have h41 : (DMax + 1) * B < 41 ^ 9 := by norm_num [DMax, B]
  have hU_lt : node U < (DMax + 1) * B := lt_of_le_of_lt hnode_le hnode_lt
  exact ⟨Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), lt_trans hU_lt h41⟩

end T784G4.Stage3

end
