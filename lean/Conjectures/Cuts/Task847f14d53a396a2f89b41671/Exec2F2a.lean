import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F2W2b

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def mkOne (w : ℕ) : List ℕ := [w]
def mkDup (w : ℕ) : List ℕ := [w, w]
def sumEvenOdd48Fast (m24 : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | w :: ws =>
    match sumEvenOdd48Fast m24 ws with
    | (e, o) => (e + (w &&& m24), o + ((w >>> 24) &&& m24))
def add24SafeListFast (m24 : ℕ) (ws : List ℕ) : Bool × ℕ :=
  let hiMask := m24 <<< 24
  match sumEvenOdd48Fast m24 ws with
  | (e, o) =>
    if (e &&& hiMask) == 0 && (o &&& hiMask) == 0 then (true, e + (o <<< 24)) else (false, 0)
def mul24SafeLowFast (M0 m24 wA wB : ℕ) : Bool × ℕ :=
  match mul24SafeSplit M0 m24 wA wB with
  | (ok, lo, _) => (ok, lo)
def computeF2C12 (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ) : List ℕ :=
  let p11_1_10 := mulHighN L w1 w10
  let p11_2_9 := mulHighN L w2 w9
  let p11_3_8 := mulHighN L w3 w8
  let p11_4_7 := mulHighN L w4 w7
  let p11_5_6 := mulHighN L w5 w6
  let l12_2_10 := mulLowN L w2 w10
  let l12_3_9 := mulLowN L w3 w9
  let l12_4_8 := mulLowN L w4 w8
  let l12_5_7 := mulLowN L w5 w7
  let l12_6_6 := mulLowN L w6 w6
  let c12 := 2 * p11_1_10 + 2 * p11_2_9 + 2 * p11_3_8 + 2 * p11_4_7 + 2 * p11_5_6 + 2 * l12_2_10 + 2 * l12_3_9 + 2 * l12_4_8 + 2 * l12_5_7 + l12_6_6
  M847f.StreamProfile.splitRange24 65536 0 316 c12

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_c12_blks : {v : List ℕ // v = seqVal2 f2_w2b.val (computeF2C12 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem mkOne_eq (w : ℕ) : mkOne w = [w] := rfl
theorem mkDup_eq (w : ℕ) : mkDup w = [w, w] := rfl
theorem sumEvenOdd48Fast_eq (m24 : ℕ) (ws : List ℕ) : sumEvenOdd48Fast m24 ws = sumEvenOdd48 m24 ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [sumEvenOdd48Fast, sumEvenOdd48, ih]
theorem add24SafeListFast_eq (m24 : ℕ) (ws : List ℕ) : add24SafeListFast m24 ws = add24SafeList m24 ws := by
  unfold add24SafeListFast add24SafeList; rw [sumEvenOdd48Fast_eq]
theorem mul24SafeLowFast_eq (M0 m24 wA wB : ℕ) : mul24SafeLowFast M0 m24 wA wB = mul24SafeLow M0 m24 wA wB := by
  unfold mul24SafeLowFast mul24SafeLow; rcases mul24SafeSplit M0 m24 wA wB with ⟨ok, lo, hi⟩; rfl

theorem computeF2C12_sound {w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ}
    (hw1 : Chunk24 L (fk 1) 1 w1)
    (hw2 : Chunk24 L (fk 1) 2 w2)
    (hw3 : Chunk24 L (fk 1) 3 w3)
    (hw4 : Chunk24 L (fk 1) 4 w4)
    (hw5 : Chunk24 L (fk 1) 5 w5)
    (hw6 : Chunk24 L (fk 1) 6 w6)
    (hw7 : Chunk24 L (fk 1) 7 w7)
    (hw8 : Chunk24 L (fk 1) 8 w8)
    (hw9 : Chunk24 L (fk 1) 9 w9)
    (hw10 : Chunk24 L (fk 1) 10 w10)
    (hbd13 : ∀ k < 13 * L, fk 2 k < 2 ^ 24)
    (hp_2_10 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 2 10 k < 2 ^ 24)
    (hp_3_9 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 3 9 k < 2 ^ 24)
    (hp_4_8 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 4 8 k < 2 ^ 24)
    (hp_5_7 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 5 7 k < 2 ^ 24)
    (hp_6_6 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 6 6 k < 2 ^ 24)
    : ∃ c12, Chunk24 L (fk 2) 12 c12 ∧ computeF2C12 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 = M847f.StreamProfile.splitRange24 65536 0 316 c12 := by
  unfold computeF2C12; dsimp only
  have hconv_eq : ∀ k, fk 2 k = M847f.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
  have hp11_1_10 := mulHighN_spec_sub hw1.1 hw10.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 1 10 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_2_9 := mulHighN_spec_sub hw2.1 hw9.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 2 9 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_3_8 := mulHighN_spec_sub hw3.1 hw8.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 3 8 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_4_7 := mulHighN_spec_sub hw4.1 hw7.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 4 7 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_5_6 := mulHighN_spec_sub hw5.1 hw6.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 5 6 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hl12_2_10 := mulLowN_spec_sub hw2.1 hw10.1 (fun k hk => hp_2_10 k (by omega))
  have hl12_3_9 := mulLowN_spec_sub hw3.1 hw9.1 (fun k hk => hp_3_9 k (by omega))
  have hl12_4_8 := mulLowN_spec_sub hw4.1 hw8.1 (fun k hk => hp_4_8 k (by omega))
  have hl12_5_7 := mulLowN_spec_sub hw5.1 hw7.1 (fun k hk => hp_5_7 k (by omega))
  have hl12_6_6 := mulLowN_spec_sub hw6.1 hw6.1 (fun k hk => hp_6_6 k (by omega))
  set c12 := 2 * mulHighN L w1 w10 + 2 * mulHighN L w2 w9 + 2 * mulHighN L w3 w8 + 2 * mulHighN L w4 w7 + 2 * mulHighN L w5 w6 + 2 * mulLowN L w2 w10 + 2 * mulLowN L w3 w9 + 2 * mulLowN L w4 w8 + 2 * mulLowN L w5 w7 + mulLowN L w6 w6
  have hc12 : Chunk24 L (fk 2) 12 c12 := by
    refine ⟨?_, fun r hr => hbd13 _ (by omega)⟩
    dsimp only [c12]; rw [hp11_1_10, hp11_2_9, hp11_3_8, hp11_4_7, hp11_5_6, hl12_2_10, hl12_3_9, hl12_4_8, hl12_5_7, hl12_6_6]
    simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 12 hr]
    rw [if_neg (by decide : (12 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_fk1_zero_right (fk 1) 0 (b := 12) (by decide) r, hsub_fk1_zero_right (fk 1) 1 (b := 11) (by decide) r, hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 1 r, hsub_fk1_zero_left (fk 1) (a := 12) (by decide) 0 r, hsub_fk1_zero_right (fk 1) 0 (b := 11) (by decide) (L + r), hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 0 (L + r), hsub_sym (fk 1) L 7 5 r, hsub_sym (fk 1) L 8 4 r, hsub_sym (fk 1) L 9 3 r, hsub_sym (fk 1) L 10 2 r, hsub_sym (fk 1) L 6 5 (L + r), hsub_sym (fk 1) L 7 4 (L + r), hsub_sym (fk 1) L 8 3 (L + r), hsub_sym (fk 1) L 9 2 (L + r), hsub_sym (fk 1) L 10 1 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  exact ⟨c12, hc12, rfl⟩


end M847f.Exec2
end
