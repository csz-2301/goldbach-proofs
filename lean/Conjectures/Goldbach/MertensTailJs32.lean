import Mathlib
import Main
import Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3d
import Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4a
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
import Conjectures.Cuts.Task7e2611df8d15610ba31960b9
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Goldbach.RhSchoenfeldPsi

/-
The estimate for (10^12, 10^14] reuses the public proof by @hansontang in
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/9c24ce3d2
(Apache-2.0). The terminal certificate steps are adapted as private
declarations. The underlying certified sieve modules are imported
from their original paths.

The final theorem combines that lower estimate with the accepted
lower estimate for [10^14, 10^15], upper estimate through exp 100,
and two-sided bound beyond 10^15.
-/

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4b.
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


private def computeF4B8 (m24 w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ) : Bool × List ℕ :=
  let p7_0_7 := mulHighN L w0 w7
  let p7_1_6 := mulHighN L w1 w6
  let p7_2_5 := mulHighN L w2 w5
  let p7_3_4 := mulHighN L w3 w4
  let l8_0_8 := mulLowN L w0 w8
  let l8_1_7 := mulLowN L w1 w7
  let l8_2_6 := mulLowN L w2 w6
  let l8_3_5 := mulLowN L w3 w5
  let ls8_4_4 := mul24SafeLow (L / 2) m24 w4 w4
  if !ls8_4_4.1 then (false, []) else
  let r8 := add24SafeList m24 [p7_0_7, p7_0_7, p7_1_6, p7_1_6, p7_2_5, p7_2_5, p7_3_4, p7_3_4, l8_0_8, l8_0_8, l8_1_7, l8_1_7, l8_2_6, l8_2_6, l8_3_5, l8_3_5, ls8_4_4.2]
  if r8.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 316 r8.2) else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f4_b8 : {v : Bool × List ℕ // v = seqVal2 f2_st2_tail.val (computeF4B8 cachedM24L.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


private theorem computeF4B8_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ} {blks : List ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hw6 : Chunk24 L (fk 2) 6 w6)
    (hw7 : Chunk24 L (fk 2) 7 w7)
    (hw8 : Chunk24 L (fk 2) 8 w8)
    (hp48_44 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 4 4 k < 2 ^ 48)
    (hp_0_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 7 k < 2 ^ 24)
    (hp_1_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 6 k < 2 ^ 24)
    (hp_2_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 5 k < 2 ^ 24)
    (hp_3_4 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 4 k < 2 ^ 24)
    (hp_0_8 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 8 k < 2 ^ 24)
    (hp_1_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 7 k < 2 ^ 24)
    (hp_2_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 6 k < 2 ^ 24)
    (hp_3_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 5 k < 2 ^ 24)
    (hok : computeF4B8 (mkMask24_48 (L / 2)) w0 w1 w2 w3 w4 w5 w6 w7 w8 = (true, blks)) :
    ∃ c8, Chunk24 L (fk 4) 8 c8 ∧ blks = Mac47.StreamProfile.splitRange24 65536 0 316 c8 := by
  unfold computeF4B8 at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 4 k = Mac47.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have h4L : 4 * (L / 2) = 2 * L := by decide
  have hp7_0_7 := mulHighN_spec_sub hw0.1 hw7.1 hp_0_7
  have hp7_1_6 := mulHighN_spec_sub hw1.1 hw6.1 hp_1_6
  have hp7_2_5 := mulHighN_spec_sub hw2.1 hw5.1 hp_2_5
  have hp7_3_4 := mulHighN_spec_sub hw3.1 hw4.1 hp_3_4
  have hl8_0_8 := mulLowN_spec_sub hw0.1 hw8.1 (fun k hk => hp_0_8 k (by omega))
  have hl8_1_7 := mulLowN_spec_sub hw1.1 hw7.1 (fun k hk => hp_1_7 k (by omega))
  have hl8_2_6 := mulLowN_spec_sub hw2.1 hw6.1 (fun k hk => hp_2_6 k (by omega))
  have hl8_3_5 := mulLowN_spec_sub hw3.1 hw5.1 (fun k hk => hp_3_5 k (by omega))
  rcases hls44 : mul24SafeLow (L / 2) (mkMask24_48 (L / 2)) w4 w4 with ⟨ok44, lo44⟩
  rw [hls44] at hok; cases ok44
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hs44 := mul24SafeLow_spec (M0 := L / 2) (by decide) (by rw [h2L]; exact hw4) (by rw [h2L]; exact hw4) (fun k hk => by rw [h2L]; exact hp48_44 k (by rw [h4L] at hk; exact hk)) hls44
    rw [h2L] at hs44
    rcases hr8 : add24SafeList (mkMask24_48 (L / 2)) [mulHighN L w0 w7, mulHighN L w0 w7, mulHighN L w1 w6, mulHighN L w1 w6, mulHighN L w2 w5, mulHighN L w2 w5, mulHighN L w3 w4, mulHighN L w3 w4, mulLowN L w0 w8, mulLowN L w0 w8, mulLowN L w1 w7, mulLowN L w1 w7, mulLowN L w2 w6, mulLowN L w2 w6, mulLowN L w3 w5, mulLowN L w3 w5, lo44] with ⟨ok8, c8⟩
    rw [hr8] at hok; cases ok8
    · simp at hok
    · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok
      have hfs_8 := add24SafeList_spec (M0 := L / 2) _ [fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 r] c8 (by decide) (by rw [h2L]; exact (List.Forall₂.cons ⟨hp7_0_7, fun r hr => hp_0_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_0_7, fun r hr => hp_0_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_1_6, fun r hr => hp_1_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_1_6, fun r hr => hp_1_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_2_5, fun r hr => hp_2_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_2_5, fun r hr => hp_2_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_3_4, fun r hr => hp_3_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_3_4, fun r hr => hp_3_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl8_0_8, fun r hr => hp_0_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_0_8, fun r hr => hp_0_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_1_7, fun r hr => hp_1_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_1_7, fun r hr => hp_1_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_2_6, fun r hr => hp_2_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_2_6, fun r hr => hp_2_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_3_5, fun r hr => hp_3_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_3_5, fun r hr => hp_3_5 r (by omega)⟩ (List.Forall₂.cons ⟨hs44.1, fun r hr => hs44.2 r (by omega)⟩ List.Forall₂.nil)))))))))))))))))) hr8
      rw [h2L] at hfs_8
      have heq_8 : ∀ r < L, listFunSum [fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 r] r = fk 4 (L * 8 + r) := by
        intro r hr
        rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 8 hr]
        dsimp only [listFunSum]
        rw [if_neg (by decide : (8 : ℕ) ≠ 0)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
        try simp only [hsub_sym (fk 2) L 5 3 r, hsub_sym (fk 2) L 6 2 r, hsub_sym (fk 2) L 7 1 r, hsub_sym (fk 2) L 8 0 r, hsub_sym (fk 2) L 4 3 (L + r), hsub_sym (fk 2) L 5 2 (L + r), hsub_sym (fk 2) L 6 1 (L + r), hsub_sym (fk 2) L 7 0 (L + r)]
        generalize hsub (fk 2) (fk 2) L = H_sub; try ring
      exact ⟨c8, ⟨hfs_8.1.trans (word_congr heq_8), fun r hr => by rw [← heq_8 r hr]; exact hfs_8.2 r hr⟩, hok.symm⟩




end Mac47.Exec2
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4c.
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


namespace F4Pref

private theorem truncLow24S_word_eq {N n : ℕ} (hn : n ≤ N) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ 24) :
    truncLow24S n (word (2 ^ 24) N f) = word (2 ^ 24) n f := by
  rw [truncLow24S_eq_mod, show N = n + (N - n) by omega]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 24) (l := n) (h := N - n) f (fun i hi => hf i (by omega))).1

private theorem mkMask24_48_mul_lt (M0 : ℕ) : mkMask24_48 M0 * 2 ^ 24 < 2 ^ (48 * M0) := by
  rw [mkMask24_48_eq]
  induction M0 with
  | zero => simp [word]
  | succ n ih =>
    unfold word at ih ⊢
    rw [Finset.sum_range_succ, Nat.add_mul]
    have hpow : (2 ^ 48 : ℕ) ^ n = 2 ^ (48 * n) := by rw [← Nat.pow_mul]
    rw [hpow, show 48 * (n + 1) = 48 * n + 48 by omega, Nat.pow_add]
    have h1 : (2 ^ 24 - 1) * 2 ^ (48 * n) * 2 ^ 24 = (2 ^ 24 - 1) * 2 ^ 24 * 2 ^ (48 * n) := by ring
    have h2 : (2 ^ 24 - 1) * 2 ^ 24 + 1 ≤ 2 ^ 48 := by decide
    have h3 : ((2 ^ 24 - 1) * 2 ^ 24 + 1) * 2 ^ (48 * n) ≤ 2 ^ 48 * 2 ^ (48 * n) := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [h1]; linarith [Nat.mul_comm (2 ^ (48 * n)) (2 ^ 48)]

private theorem land_truncLow24S_eq {M0 : ℕ} (w : ℕ) :
    (w &&& mkMask24_48 M0) = (truncLow24S (2 * M0) w &&& mkMask24_48 M0) ∧
    ((w >>> 24) &&& mkMask24_48 M0) = (((truncLow24S (2 * M0) w) >>> 24) &&& mkMask24_48 M0) := by
  have hm := mkMask24_48_mul_lt M0
  have htr : truncLow24S (2 * M0) w = w % 2 ^ (48 * M0) := by
    rw [truncLow24S_eq_mod, Nat.one_shiftLeft, show 24 * (2 * M0) = 48 * M0 by omega]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [htr, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < 48 * M0
    · simp [hi]
    · have hle : 2 ^ (48 * M0) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hmlt : mkMask24_48 M0 < 2 ^ i := by
        have h1 : mkMask24_48 M0 ≤ mkMask24_48 M0 * 2 ^ 24 := Nat.le_mul_of_pos_right _ (by decide)
        omega
      simp [Nat.testBit_lt_two_pow hmlt]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [htr, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hi : 24 + i < 48 * M0
    · simp [hi]
    · have hle : 2 ^ (48 * M0) ≤ 2 ^ (24 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmlt : mkMask24_48 M0 < 2 ^ i := by
        have hpow : 2 ^ (24 + i) = 2 ^ i * 2 ^ 24 := by rw [Nat.add_comm, Nat.pow_add]
        have hlt2 : mkMask24_48 M0 * 2 ^ 24 < 2 ^ i * 2 ^ 24 := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt2
      simp [Nat.testBit_lt_two_pow hmlt]

private theorem sumEvenOdd48_trunc {M0 : ℕ} (ws : List ℕ) :
    sumEvenOdd48 (mkMask24_48 M0) ws = sumEvenOdd48 (mkMask24_48 M0) (ws.map (truncLow24S (2 * M0))) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, sumEvenOdd48, ih]
    have h := land_truncLow24S_eq (M0 := M0) w
    rw [h.1, h.2]

private theorem add24SafeList_trunc {M0 : ℕ} (ws : List ℕ) :
    add24SafeList (mkMask24_48 M0) ws = add24SafeList (mkMask24_48 M0) (ws.map (truncLow24S (2 * M0))) := by
  unfold add24SafeList; rw [sumEvenOdd48_trunc]

private theorem sumEvenOdd48_append (m : ℕ) (xs ys : List ℕ) :
    sumEvenOdd48 m (xs ++ ys) =
      ((sumEvenOdd48 m xs).1 + (sumEvenOdd48 m ys).1,
       (sumEvenOdd48 m xs).2 + (sumEvenOdd48 m ys).2) := by
  induction xs with
  | nil => simp [sumEvenOdd48]
  | cons x xs ih =>
    simp only [List.cons_append, sumEvenOdd48, ih]
    exact Prod.ext (by omega) (by omega)

private def mulLowPref (n wA wB : ℕ) : ℕ :=
  truncLow24S n wA * truncLow24S n wB

private theorem truncLow24S_mulLowPref (n L0 wA wB : ℕ) (hn : n ≤ L0) :
    truncLow24S n (mulLowPref n wA wB) = truncLow24S n (mulLowN L0 wA wB) := by
  unfold mulLowPref mulLowN
  simp only [truncLow24S_eq_mod, Nat.one_shiftLeft]
  have hdvd : 2 ^ (24 * n) ∣ 2 ^ (24 * L0) := Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left 24 hn)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact (Nat.mul_mod wA wB (2 ^ (24 * n))).symm

private def sumEvenOdd48Bind (m24 acc1 acc2 : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc1, acc2)
  | w :: ws =>
    bindNat w fun wv =>
    bindNat (acc1 + (wv &&& m24)) fun a1 =>
    bindNat (acc2 + ((wv >>> 24) &&& m24)) fun a2 =>
    sumEvenOdd48Bind m24 a1 a2 ws

private theorem sumEvenOdd48Bind_eq (m24 : ℕ) (ws : List ℕ) (a1 a2 : ℕ) :
    sumEvenOdd48Bind m24 a1 a2 ws =
      (a1 + (sumEvenOdd48 m24 ws).1, a2 + (sumEvenOdd48 m24 ws).2) := by
  induction ws generalizing a1 a2 with
  | nil => simp [sumEvenOdd48Bind, sumEvenOdd48]
  | cons w ws ih =>
    simp only [sumEvenOdd48Bind, sumEvenOdd48, bindNat_eq]
    rw [ih]; exact Prod.ext (by omega) (by omega)

private def mul24SafePref (M0 m24 wA wB : ℕ) : Bool × ℕ :=
  bindNat (wA &&& m24) fun ae =>
  bindNat ((wA >>> 24) &&& m24) fun ao =>
  bindNat (wB &&& m24) fun be =>
  bindNat ((wB >>> 24) &&& m24) fun bo =>
  bindNat (ae * be + ((ao * bo) <<< 48)) fun ev =>
  bindNat (ae * bo + ao * be) fun od =>
  let sh := 48 * M0
  let hiMask := m24 <<< 24
  bindNat (ev - ((ev >>> sh) <<< sh)) fun evLo =>
  bindNat (od - ((od >>> sh) <<< sh)) fun odLo =>
  if (evLo &&& hiMask) == 0 && (odLo &&& hiMask) == 0 then
    (true, evLo + (odLo <<< 24))
  else (false, 0)

private theorem mul24SafePref_spec_sub {L0 M0 : ℕ} (hM0 : 0 < M0) (hMle : 2 * M0 ≤ L0)
    {f g : ℕ → ℕ} {a b wA wB lo : ℕ}
    (hA : Chunk24 L0 f a wA) (hB : Chunk24 L0 g b wB)
    (hbd48 : ∀ k < 2 * L0, hsub f g L0 a b k < 2 ^ 48)
    (hok : mul24SafePref M0 (mkMask24_48 M0) wA wB = (true, lo)) :
    lo = word (2 ^ 24) (2 * M0) (fun r => hsub f g L0 a b r) ∧
    ∀ r < 2 * M0, hsub f g L0 a b r < 2 ^ 24 := by
  let f' : ℕ → ℕ := fun i => f (L0 * a + i)
  let g' : ℕ → ℕ := fun j => g (L0 * b + j)
  let h' : ℕ → ℕ := fun k => Mac47.Const.conv
    (fun i => if i < 2 * M0 then f' i else 0)
    (fun j => if j < 2 * M0 then g' j else 0) k
  have heq_sub : ∀ r < 2 * M0, h' r = hsub f g L0 a b r := by
    intro r hr
    unfold h' hsub Mac47.Const.conv
    apply Finset.sum_congr rfl; intro v hv
    have hvr := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    simp only [f', g', show v.1 < 2 * M0 by omega, show v.2 < 2 * M0 by omega,
      show v.1 < L0 by omega, show v.2 < L0 by omega, ↓reduceIte]
  have hle_sub : ∀ k, h' k ≤ hsub f g L0 a b k := by
    intro k; unfold h' hsub Mac47.Const.conv
    apply Finset.sum_le_sum; intro v _
    by_cases h1 : v.1 < 2 * M0
    · by_cases h2 : v.2 < 2 * M0
      · simp [f', g', h1, h2, show v.1 < L0 by omega, show v.2 < L0 by omega]
      · simp [h2]
    · simp [h1]
  have hbd_h' : ∀ k < 4 * M0, h' k < 2 ^ 48 := fun k hk =>
    lt_of_le_of_lt (hle_sub k) (hbd48 k (by omega))
  have hm24 := mkMask24_48_eq M0
  have hhiMask : mkMask24_48 M0 <<< 24 = word (2 ^ 48) M0 (fun _ => (2 ^ 24 - 1) <<< 24) := by
    rw [hm24, Nat.shiftLeft_eq, Mac47.BaseSieve.word_mul_right]
    apply Mac47.BaseSieve.word_congr; intro _ _; rw [Nat.shiftLeft_eq]
  have htrA : truncLow24S (2 * M0) wA = word (2 ^ 24) (2 * M0) f' := by
    rw [hA.1]; exact truncLow24S_word_eq hMle f' hA.2
  have htrB : truncLow24S (2 * M0) wB = word (2 ^ 24) (2 * M0) g' := by
    rw [hB.1]; exact truncLow24S_word_eq hMle g' hB.2
  have hlA := land_truncLow24S_eq (M0 := M0) wA
  have hlB := land_truncLow24S_eq (M0 := M0) wB
  rw [htrA] at hlA; rw [htrB] at hlB
  have hsafe := Mac47.Stage2.mul24Safe_spec
    (fun b0 n0 m0 f0 g0 => Mac47.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    hM0 f' g' (fun r hr => hA.2 r (by omega)) (fun r hr => hB.2 r (by omega))
  dsimp only [Mac47.Stage2.mul24Safe] at hsafe
  unfold mul24SafePref at hok
  simp only [bindNat_eq] at hok
  rw [hlA.1, hlA.2, hlB.1, hlB.2, hm24] at hok
  rw [hsafe.1, hsafe.2] at hok
  have h2M : 2 * M0 = M0 + M0 := by omega
  have hev_lo := Mac47.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => h' (2 * r)) (fun r hr => hbd_h' (2 * r) (by omega))
  have hod_lo := Mac47.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => h' (2 * r + 1)) (fun r hr => hbd_h' (2 * r + 1) (by omega))
  rw [← h2M] at hev_lo hod_lo
  rw [hev_lo, hod_lo, ← hm24, hhiMask] at hok
  split_ifs at hok with hchk
  · simp only [Prod.mk.injEq, true_and] at hok
    subst hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨he1, ho1⟩ := hchk
    have hrec := Mac47.Stage2.mul24Safe_recombine (N := M0) h' rfl rfl
      (fun k hk => hbd_h' k (by omega)) he1 ho1
    exact ⟨hrec.1.trans (word_congr (fun r hr => heq_sub r hr)),
           fun r hr => by rw [← heq_sub r hr]; exact hrec.2 r hr⟩
  · exact Bool.noConfusion (congrArg Prod.fst hok)

private theorem truncLow24S_m24L_96 :
    truncLow24S (96 * 65536) (mkMask24_48 (L / 2)) = mkMask24_48 (96 * 32768) := by
  rw [truncLow24S_eq_mod, mkMask24_48_eq, mkMask24_48_eq]
  have h1 : L / 2 = 96 * 32768 + 220 * 32768 := by decide
  have h2 : 24 * (96 * 65536) = 48 * (96 * 32768) := by decide
  rw [h1, h2]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 48) (l := 96 * 32768) (h := 220 * 32768)
    (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide)).1

end F4Pref

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def cachedM24_96 : {v : ℕ // v = truncLow24S (96 * 65536) cachedM24L.val} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

private theorem cachedM24_96_eq : cachedM24_96.val = mkMask24_48 (96 * 32768) := by
  rw [cachedM24_96.property, cachedM24L.property, F4Pref.truncLow24S_m24L_96]

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f4_b9_44 : {v : Bool × ℕ × ℕ // v = seqVal2 f4_b8.val (mul24SafeSplit (L / 2) cachedM24L.val f2_4 f2_4)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f4_b9_36 : {v : Bool × ℕ // v = seqVal2 f4_b9_44.val (F4Pref.mul24SafePref (96 * 32768) cachedM24_96.val f2_3 f2_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f4_b9_45 : {v : Bool × ℕ // v = seqVal2 f4_b9_36.val (F4Pref.mul24SafePref (96 * 32768) cachedM24_96.val f2_4 f2_5)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl





end Mac47.Exec2
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4.
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f4_b9_hi : {v : ℕ × ℕ // v = seqVal2 f4_b9_45.val (sumEvenOdd48 cachedM24_96.val [mulHighN L f2_0 f2_8, mulHighN L f2_1 f2_7, mulHighN L f2_2 f2_6, mulHighN L f2_3 f2_5])} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f4_b9_lo : {v : ℕ × ℕ // v = seqVal2 f4_b9_hi.val (sumEvenOdd48 cachedM24_96.val [F4Pref.mulLowPref (96 * 65536) f2_0 f2_9, F4Pref.mulLowPref (96 * 65536) f2_1 f2_8, F4Pref.mulLowPref (96 * 65536) f2_2 f2_7, f4_b9_36.val.2, f4_b9_45.val.2])} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

private def computeF4B9Finish (m24_96 : ℕ) (pHi pLo : ℕ × ℕ) (hi44 : ℕ) (ok44 ok36 ok45 : Bool) : Bool × List ℕ :=
  if !(ok44 && ok36 && ok45) then (false, []) else
  let p1 := 2 * pHi.1 + 2 * pLo.1 + (hi44 &&& m24_96)
  let p2 := 2 * pHi.2 + 2 * pLo.2 + ((hi44 >>> 24) &&& m24_96)
  let hiMask := m24_96 <<< 24
  if (p1 &&& hiMask) == 0 && (p2 &&& hiMask) == 0 then
    (true, Mac47.StreamProfile.splitRange24 65536 0 96 (p1 + (p2 <<< 24)))
  else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f4_b9 : {v : Bool × List ℕ // v = seqVal2 f4_b9_lo.val (computeF4B9Finish cachedM24_96.val f4_b9_hi.val f4_b9_lo.val f4_b9_44.val.2.2 f4_b9_44.val.1 f4_b9_36.val.1 f4_b9_45.val.1)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

private noncomputable def f4_st4_tail : {v : Bool × List ℕ // v = (f4_b8.val.1 && f4_b9.val.1, f4_b8.val.2 ++ f4_b9.val.2)} := ⟨(f4_b8.val.1 && f4_b9.val.1, f4_b8.val.2 ++ f4_b9.val.2), rfl⟩


private theorem computeF4B9Finish_eq_add24 (m hi44 : ℕ) (wsHi wsLo : List ℕ) :
    computeF4B9Finish m (sumEvenOdd48 m wsHi) (sumEvenOdd48 m wsLo) hi44 true true true =
      (let r9 := add24SafeList m (((wsHi ++ wsHi) ++ (wsLo ++ wsLo)) ++ [hi44])
       if r9.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 96 r9.2) else (false, [])) := by
  unfold computeF4B9Finish add24SafeList
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [F4Pref.sumEvenOdd48_append, F4Pref.sumEvenOdd48_append, F4Pref.sumEvenOdd48_append, F4Pref.sumEvenOdd48_append]
  simp only [sumEvenOdd48, Nat.zero_add]
  have h1 : 2 * (sumEvenOdd48 m wsHi).1 + 2 * (sumEvenOdd48 m wsLo).1 + (hi44 &&& m) =
      ((sumEvenOdd48 m wsHi).1 + (sumEvenOdd48 m wsHi).1 + ((sumEvenOdd48 m wsLo).1 + (sumEvenOdd48 m wsLo).1)) + (hi44 &&& m) := by omega
  have h2 : 2 * (sumEvenOdd48 m wsHi).2 + 2 * (sumEvenOdd48 m wsLo).2 + ((hi44 >>> 24) &&& m) =
      ((sumEvenOdd48 m wsHi).2 + (sumEvenOdd48 m wsHi).2 + ((sumEvenOdd48 m wsLo).2 + (sumEvenOdd48 m wsLo).2)) + ((hi44 >>> 24) &&& m) := by omega
  rw [h1, h2]
  split_ifs <;> simp_all

private theorem computeF4B9_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 lo44 hi44 lo36 lo45 : ℕ} {blks : List ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hw6 : Chunk24 L (fk 2) 6 w6)
    (hw7 : Chunk24 L (fk 2) 7 w7)
    (hw8 : Chunk24 L (fk 2) 8 w8)
    (hw9 : Chunk24 L (fk 2) 9 w9)
    (hp48_44 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 4 4 k < 2 ^ 48)
    (hp48_36 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 6 k < 2 ^ 48)
    (hp48_45 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 4 5 k < 2 ^ 48)
    (hp_0_8 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 8 k < 2 ^ 24)
    (hp_1_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 7 k < 2 ^ 24)
    (hp_2_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 6 k < 2 ^ 24)
    (hp_3_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 5 k < 2 ^ 24)
    (hp_0_9 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 9 k < 2 ^ 24)
    (hp_1_8 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 8 k < 2 ^ 24)
    (hp_2_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 7 k < 2 ^ 24)
    (hms44 : mul24SafeSplit (L / 2) (mkMask24_48 (L / 2)) w4 w4 = (true, lo44, hi44))
    (hls36 : F4Pref.mul24SafePref (96 * 32768) (mkMask24_48 (96 * 32768)) w3 w6 = (true, lo36))
    (hls45 : F4Pref.mul24SafePref (96 * 32768) (mkMask24_48 (96 * 32768)) w4 w5 = (true, lo45))
    (hok : computeF4B9Finish (mkMask24_48 (96 * 32768))
      (sumEvenOdd48 (mkMask24_48 (96 * 32768)) [mulHighN L w0 w8, mulHighN L w1 w7, mulHighN L w2 w6, mulHighN L w3 w5])
      (sumEvenOdd48 (mkMask24_48 (96 * 32768)) [F4Pref.mulLowPref (96 * 65536) w0 w9, F4Pref.mulLowPref (96 * 65536) w1 w8, F4Pref.mulLowPref (96 * 65536) w2 w7, lo36, lo45])
      hi44 true true true = (true, blks)) :
    ∃ c9, (c9 = word (2 ^ 24) (96 * 65536) (fun r => fk 4 (L * 9 + r)) ∧ ∀ r < 96 * 65536, fk 4 (L * 9 + r) < 2 ^ 24) ∧
      blks = Mac47.StreamProfile.splitRange24 65536 0 96 c9 := by
  have hconv_eq : ∀ k, fk 4 k = Mac47.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have h4L : 4 * (L / 2) = 2 * L := by decide
  have hn9_eq : 2 * (96 * 32768) = 96 * 65536 := by decide
  have hn9_le : 96 * 65536 ≤ L := by decide
  have hp8_0_8 : truncLow24S (96 * 65536) (mulHighN L w0 w8) = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 0 8 (L + r)) := by
    rw [mulHighN_spec_sub hw0.1 hw8.1 hp_0_8]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hp_0_8 (L + r) (by omega))
  have hp8_1_7 : truncLow24S (96 * 65536) (mulHighN L w1 w7) = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 1 7 (L + r)) := by
    rw [mulHighN_spec_sub hw1.1 hw7.1 hp_1_7]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hp_1_7 (L + r) (by omega))
  have hp8_2_6 : truncLow24S (96 * 65536) (mulHighN L w2 w6) = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 2 6 (L + r)) := by
    rw [mulHighN_spec_sub hw2.1 hw6.1 hp_2_6]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hp_2_6 (L + r) (by omega))
  have hp8_3_5 : truncLow24S (96 * 65536) (mulHighN L w3 w5) = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 3 5 (L + r)) := by
    rw [mulHighN_spec_sub hw3.1 hw5.1 hp_3_5]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hp_3_5 (L + r) (by omega))
  have hl9_0_9 : truncLow24S (96 * 65536) (mulLowN L w0 w9) = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 0 9 r) := by
    rw [mulLowN_spec_sub hw0.1 hw9.1 (fun k hk => hp_0_9 k (by omega))]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hp_0_9 r (by omega))
  have hl9_1_8 : truncLow24S (96 * 65536) (mulLowN L w1 w8) = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 1 8 r) := by
    rw [mulLowN_spec_sub hw1.1 hw8.1 (fun k hk => hp_1_8 k (by omega))]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hp_1_8 r (by omega))
  have hl9_2_7 : truncLow24S (96 * 65536) (mulLowN L w2 w7) = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 2 7 r) := by
    rw [mulLowN_spec_sub hw2.1 hw7.1 (fun k hk => hp_2_7 k (by omega))]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hp_2_7 r (by omega))
  have hw4' : Chunk24 (2 * (L / 2)) (fk 2) 4 w4 := by rw [h2L]; exact hw4
  have hs44 := mul24SafeSplit_spec_sub (M0 := L / 2) (by decide) hw4' hw4' (fun k hk => by rw [h2L]; exact hp48_44 k (by rw [h4L] at hk; exact hk)) hms44
  rw [h2L] at hs44
  have ht44 : truncLow24S (96 * 65536) hi44 = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 4 4 (L + r)) := by
    rw [hs44.2.1]; exact F4Pref.truncLow24S_word_eq hn9_le _ (fun r hr => hs44.2.2 (L + r) (by omega))
  have hs36 := F4Pref.mul24SafePref_spec_sub (M0 := 96 * 32768) (by decide) (by decide) hw3 hw6 hp48_36 hls36
  have hs45 := F4Pref.mul24SafePref_spec_sub (M0 := 96 * 32768) (by decide) (by decide) hw4 hw5 hp48_45 hls45
  rw [hn9_eq] at hs36 hs45
  have ht36 : truncLow24S (96 * 65536) lo36 = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 3 6 r) := by
    rw [hs36.1]; exact F4Pref.truncLow24S_word_eq le_rfl _ hs36.2
  have ht45 : truncLow24S (96 * 65536) lo45 = word (2 ^ 24) (96 * 65536) (fun r => hsub (fk 2) (fk 2) L 4 5 r) := by
    rw [hs45.1]; exact F4Pref.truncLow24S_word_eq le_rfl _ hs45.2
  let wsHi : List ℕ := [mulHighN L w0 w8, mulHighN L w1 w7, mulHighN L w2 w6, mulHighN L w3 w5]
  let wsLo : List ℕ := [F4Pref.mulLowPref (96 * 65536) w0 w9, F4Pref.mulLowPref (96 * 65536) w1 w8, F4Pref.mulLowPref (96 * 65536) w2 w7, lo36, lo45]
  have hok2 := (computeF4B9Finish_eq_add24 (mkMask24_48 (96 * 32768)) hi44 wsHi wsLo).symm.trans hok
  dsimp only at hok2
  rw [F4Pref.add24SafeList_trunc (M0 := 96 * 32768)] at hok2
  dsimp only [wsHi, wsLo] at hok2
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, hn9_eq] at hok2
  simp only [F4Pref.truncLow24S_mulLowPref (96 * 65536) L _ _ hn9_le] at hok2
  rcases hr9 : add24SafeList (mkMask24_48 (96 * 32768)) [truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), truncLow24S (96 * 65536) (mulLowN L w0 w9), truncLow24S (96 * 65536) (mulLowN L w1 w8), truncLow24S (96 * 65536) (mulLowN L w2 w7), truncLow24S (96 * 65536) lo36, truncLow24S (96 * 65536) lo45, truncLow24S (96 * 65536) (mulLowN L w0 w9), truncLow24S (96 * 65536) (mulLowN L w1 w8), truncLow24S (96 * 65536) (mulLowN L w2 w7), truncLow24S (96 * 65536) lo36, truncLow24S (96 * 65536) lo45, truncLow24S (96 * 65536) hi44] with ⟨ok9, c9⟩
  rw [hr9] at hok2; cases ok9
  · simp at hok2
  · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok2
    have hfs_9 := add24SafeList_spec (M0 := 96 * 32768) _ [fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 (L + r)] c9 (by decide) (by rw [hn9_eq]; exact (List.Forall₂.cons ⟨hp8_0_8, fun r hr => hp_0_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_1_7, fun r hr => hp_1_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_2_6, fun r hr => hp_2_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_3_5, fun r hr => hp_3_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_0_8, fun r hr => hp_0_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_1_7, fun r hr => hp_1_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_2_6, fun r hr => hp_2_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_3_5, fun r hr => hp_3_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl9_0_9, fun r hr => hp_0_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_1_8, fun r hr => hp_1_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_2_7, fun r hr => hp_2_7 r (by omega)⟩ (List.Forall₂.cons ⟨ht36, fun r hr => hs36.2 r hr⟩ (List.Forall₂.cons ⟨ht45, fun r hr => hs45.2 r hr⟩ (List.Forall₂.cons ⟨hl9_0_9, fun r hr => hp_0_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_1_8, fun r hr => hp_1_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_2_7, fun r hr => hp_2_7 r (by omega)⟩ (List.Forall₂.cons ⟨ht36, fun r hr => hs36.2 r hr⟩ (List.Forall₂.cons ⟨ht45, fun r hr => hs45.2 r hr⟩ (List.Forall₂.cons ⟨ht44, fun r hr => hs44.2.2 (L + r) (by omega)⟩ List.Forall₂.nil)))))))))))))))))))) hr9
    rw [hn9_eq] at hfs_9
    have heq_9 : ∀ r < 96 * 65536, listFunSum [fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 (L + r)] r = (fk 4) (L * 9 + r) := by
      intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 9 (by omega : r < L)]
      dsimp only [listFunSum]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      simp only [hsub_sym (fk 2) L 5 4 r, hsub_sym (fk 2) L 6 3 r, hsub_sym (fk 2) L 7 2 r, hsub_sym (fk 2) L 8 1 r, hsub_sym (fk 2) L 9 0 r, hsub_sym (fk 2) L 5 3 (L + r), hsub_sym (fk 2) L 6 2 (L + r), hsub_sym (fk 2) L 7 1 (L + r), hsub_sym (fk 2) L 8 0 (L + r)]
      generalize hsub (fk 2) (fk 2) L = H_sub; ring
    exact ⟨c9, ⟨hfs_9.1.trans (word_congr heq_9), fun r hr => by rw [← heq_9 r hr]; exact hfs_9.2 r hr⟩, hok2.symm⟩




end Mac47.Exec2
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F5a.
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def ok_cb_f5_24 : PLift (Mac47.StreamProfile.checkBands (2 ^ 24) 119 (coarsen8 psF4) (coarsen8 psF1) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def ok_cb_f5_48 : PLift ((Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f4_2_ps p1_5_ps && Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f4_3_ps p1_4_ps) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def ok_cb_f5_pairs : PLift ((Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_0_ps) (coarsen8 p1_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_1_ps) (coarsen8 p1_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_2_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_3_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_4_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_5_ps) (coarsen8 p1_0_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_0_ps) (coarsen8 p1_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_1_ps) (coarsen8 p1_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_2_ps) (coarsen8 p1_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_3_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_4_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_5_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_6_ps) (coarsen8 p1_0_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_0_ps) (coarsen8 p1_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_1_ps) (coarsen8 p1_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_4_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_5_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_6_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_7_ps) (coarsen8 p1_0_ps)) = true) := ⟨by decide +kernel⟩



private def computeF5A (pctx : Mac47.ProfileCtxMod.ProfileCtx) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ :=
  let m3_0_3 := mulSplitN L a0 b3
  let m3_1_2 := mulSplitN L a1 b2
  let m3_2_1 := mulSplitN L a2 b1
  let m3_3_0 := mulSplitN L a3 b0
  let s3_lo := m3_0_3.1 + m3_1_2.1 + m3_2_1.1 + m3_3_0.1
  let car_3 := m3_0_3.2 + m3_1_2.2 + m3_2_1.2 + m3_3_0.2
  let pq3 := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 L s3_lo
  let m4_0_4 := mulSplitN L a0 b4
  let m4_1_3 := mulSplitN L a1 b3
  let m4_2_2 := mulSplitN L a2 b2
  let m4_3_1 := mulSplitN L a3 b1
  let m4_4_0 := mulSplitN L a4 b0
  let c4 := car_3 + m4_0_4.1 + m4_1_3.1 + m4_2_2.1 + m4_3_1.1 + m4_4_0.1
  let car_4 := m4_0_4.2 + m4_1_3.2 + m4_2_2.2 + m4_3_1.2 + m4_4_0.2
  let prefUp := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos5Up - 4 * L) (truncLow24S (initPos5Up - 4 * L) c4)
  let prefLo := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos5Lo - 4 * L) (truncLow24S (initPos5Lo - 4 * L) c4)
  let blk4 := Mac47.StreamProfile.splitRange24 65536 114 202 c4
  let l5_0_5 := mulLowN L a0 b5
  let l5_1_4 := mulLowN L a1 b4
  let l5_2_3 := mulLowN L a2 b3
  let l5_3_2 := mulLowN L a3 b2
  let l5_4_1 := mulLowN L a4 b1
  let l5_5_0 := mulLowN L a5 b0
  let c5 := car_4 + l5_0_5 + l5_1_4 + l5_2_3 + l5_3_2 + l5_4_1 + l5_5_0
  let blk5 := Mac47.StreamProfile.splitRange24 65536 0 316 c5
  (pq3, prefUp, prefLo, blk4 ++ blk5)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f5_partA : {v : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = seqVal2 f4_w1.val (computeF5A cachedProfileCtx.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

private theorem fk5_lt24_6 : ∀ k < 6 * L, fk 5 k < 2 ^ 24 := by
  have h := conv_of_checkBands_coarsen8 (2 ^ 24) psF4_valid psF1_valid (Or.inl (by decide)) (Or.inr (fun i hi => fk_one_zero_ge (by dsimp [lenB, nRows, R, LP] at *; omega))) ok_cb_f5_24.down
  intro k hk; rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]; exact h k (by dsimp [L, Lc, R, LP] at *; omega)

private theorem computeF5A_sound {pctx : Mac47.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0) (ha1 : Chunk24 L (fk 4) 1 a1) (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3) (ha4 : Chunk24 L (fk 4) 4 a4) (ha5 : Chunk24 L (fk 4) 5 a5)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3) (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5)
    (hbd6 : ∀ k < 6 * L, fk 5 k < 2 ^ 24)
    (hp_0_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 5 k < 2 ^ 24)
    (hp_1_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 4 k < 2 ^ 24)
    (hp_2_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 3 k < 2 ^ 24)
    (hp_3_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 2 k < 2 ^ 24)
    (hp_4_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 1 k < 2 ^ 24)
    (hp_5_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 0 k < 2 ^ 24) :
    let res := computeF5A pctx a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
    (res.1.1 = ∑ r ∈ range L, ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r ∧
     res.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) ∧
    (res.2.1.1 = ∑ r ∈ range (initPos5Up - 4 * L), fk 5 (L * 4 + r) ∧ res.2.1.2 = ∑ r ∈ range (initPos5Up - 4 * L), r * fk 5 (L * 4 + r)) ∧
    (res.2.2.1.1 = ∑ r ∈ range (initPos5Lo - 4 * L), fk 5 (L * 4 + r) ∧ res.2.2.1.2 = ∑ r ∈ range (initPos5Lo - 4 * L), r * fk 5 (L * 4 + r)) ∧
    ∃ c4 c5, Chunk24 L (fk 5) 4 c4 ∧ Chunk24 L (fk 5) 5 c5 ∧
      res.2.2.2 = Mac47.StreamProfile.splitRange24 65536 114 202 c4 ++ Mac47.StreamProfile.splitRange24 65536 0 316 c5 := by
  dsimp only [computeF5A]
  have hconv_eq : ∀ k, fk 5 k = Mac47.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 4 → ∀ k < 2 * L, hsub (fk 4) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 6 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hm3_0_3 := mulSplitN_spec_sub ha0.1 hb3.1 (hbd_sub 0 3 (by omega))
  have hm3_1_2 := mulSplitN_spec_sub ha1.1 hb2.1 (hbd_sub 1 2 (by omega))
  have hm3_2_1 := mulSplitN_spec_sub ha2.1 hb1.1 (hbd_sub 2 1 (by omega))
  have hm3_3_0 := mulSplitN_spec_sub ha3.1 hb0.1 (hbd_sub 3 0 (by omega))
  have hm4_0_4 := mulSplitN_spec_sub ha0.1 hb4.1 (hbd_sub 0 4 (by omega))
  have hm4_1_3 := mulSplitN_spec_sub ha1.1 hb3.1 (hbd_sub 1 3 (by omega))
  have hm4_2_2 := mulSplitN_spec_sub ha2.1 hb2.1 (hbd_sub 2 2 (by omega))
  have hm4_3_1 := mulSplitN_spec_sub ha3.1 hb1.1 (hbd_sub 3 1 (by omega))
  have hm4_4_0 := mulSplitN_spec_sub ha4.1 hb0.1 (hbd_sub 4 0 (by omega))
  have hl5_0_5 := mulLowN_spec_sub ha0.1 hb5.1 (fun k hk => hp_0_5 k (by omega))
  have hl5_1_4 := mulLowN_spec_sub ha1.1 hb4.1 (fun k hk => hp_1_4 k (by omega))
  have hl5_2_3 := mulLowN_spec_sub ha2.1 hb3.1 (fun k hk => hp_2_3 k (by omega))
  have hl5_3_2 := mulLowN_spec_sub ha3.1 hb2.1 (fun k hk => hp_3_2 k (by omega))
  have hl5_4_1 := mulLowN_spec_sub ha4.1 hb1.1 (fun k hk => hp_4_1 k (by omega))
  have hl5_5_0 := mulLowN_spec_sub ha5.1 hb0.1 (fun k hk => hp_5_0 k (by omega))
  have hs3_lo : (mulSplitN L a0 b3).1 + (mulSplitN L a1 b2).1 + (mulSplitN L a2 b1).1 + (mulSplitN L a3 b0).1 = word (2 ^ 24) L (fun r => ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) := by
    rw [hm3_0_3.1, hm3_1_2.1, hm3_2_1.1, hm3_3_0.1]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; try ring
  have hs3_lt : ∀ r < L, (∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) < 2 ^ 24 := fun r hr => by
    have h1 := conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 3 hr
    have h2 : fk 5 (L * 3 + r) < 2 ^ 24 := hbd6 _ (by omega)
    rw [hconv_eq, h1] at h2; exact lt_of_le_of_lt (Nat.le_add_right _ _) h2
  have hc4 : Chunk24 L (fk 5) 4 (((mulSplitN L a0 b3).2 + (mulSplitN L a1 b2).2 + (mulSplitN L a2 b1).2 + (mulSplitN L a3 b0).2) + (mulSplitN L a0 b4).1 + (mulSplitN L a1 b3).1 + (mulSplitN L a2 b2).1 + (mulSplitN L a3 b1).1 + (mulSplitN L a4 b0).1) := by
    refine ⟨?_, fun r hr => hbd6 _ (by omega)⟩
    rw [hm3_0_3.2, hm3_1_2.2, hm3_2_1.2, hm3_3_0.2, hm4_0_4.1, hm4_1_3.1, hm4_2_2.1, hm4_3_1.1, hm4_4_0.1]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 4 hr]
    rw [if_neg (by decide : (4 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  have hc5 : Chunk24 L (fk 5) 5 (((mulSplitN L a0 b4).2 + (mulSplitN L a1 b3).2 + (mulSplitN L a2 b2).2 + (mulSplitN L a3 b1).2 + (mulSplitN L a4 b0).2) + mulLowN L a0 b5 + mulLowN L a1 b4 + mulLowN L a2 b3 + mulLowN L a3 b2 + mulLowN L a4 b1 + mulLowN L a5 b0) := by
    refine ⟨?_, fun r hr => hbd6 _ (by omega)⟩
    rw [hm4_0_4.2, hm4_1_3.2, hm4_2_2.2, hm4_3_1.2, hm4_4_0.2, hl5_0_5, hl5_1_4, hl5_2_3, hl5_3_2, hl5_4_1, hl5_5_0]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 5 hr]
    rw [if_neg (by decide : (5 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  exact ⟨pq_of_full24 hpctx (by decide) hs3_lo hs3_lt rfl,
    pq_of_pref24 hpctx (by decide) (by decide) hc4 rfl,
    pq_of_pref24 hpctx (by decide) (by decide) hc4 rfl,
    _, _, hc4, hc5, rfl⟩

private def computeF5B6 (m24 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ) : Bool × List ℕ :=
  let p5_0_5 := mulHighN L a0 b5
  let p5_1_4 := mulHighN L a1 b4
  let p5_2_3 := mulHighN L a2 b3
  let p5_3_2 := mulHighN L a3 b2
  let p5_4_1 := mulHighN L a4 b1
  let p5_5_0 := mulHighN L a5 b0
  let l6_0_6 := mulLowN L a0 b6
  let l6_1_5 := mulLowN L a1 b5
  let l6_2_4 := mulLowN L a2 b4
  let l6_3_3 := mulLowN L a3 b3
  let l6_4_2 := mulLowN L a4 b2
  let l6_5_1 := mulLowN L a5 b1
  let l6_6_0 := mulLowN L a6 b0
  let r6 := add24SafeList m24 [p5_0_5, p5_1_4, p5_2_3, p5_3_2, p5_4_1, p5_5_0, l6_0_6, l6_1_5, l6_2_4, l6_3_3, l6_4_2, l6_5_1, l6_6_0]
  if r6.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 316 r6.2) else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f5_b6 : {v : Bool × List ℕ // v = seqVal2 f5_partA.val (computeF5B6 cachedM24L.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

private theorem computeF5B6_sound {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ} {blks : List ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0) (ha1 : Chunk24 L (fk 4) 1 a1) (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3) (ha4 : Chunk24 L (fk 4) 4 a4) (ha5 : Chunk24 L (fk 4) 5 a5) (ha6 : Chunk24 L (fk 4) 6 a6)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3) (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5) (hb6 : Chunk24 L (fk 1) 6 b6)
    (hp_0_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 5 k < 2 ^ 24)
    (hp_1_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 4 k < 2 ^ 24)
    (hp_2_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 3 k < 2 ^ 24)
    (hp_3_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 2 k < 2 ^ 24)
    (hp_4_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 1 k < 2 ^ 24)
    (hp_5_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 0 k < 2 ^ 24)
    (hp_0_6 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 6 k < 2 ^ 24)
    (hp_1_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 5 k < 2 ^ 24)
    (hp_2_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 4 k < 2 ^ 24)
    (hp_3_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 3 k < 2 ^ 24)
    (hp_4_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 2 k < 2 ^ 24)
    (hp_5_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 1 k < 2 ^ 24)
    (hp_6_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 6 0 k < 2 ^ 24)
    (hok : computeF5B6 (mkMask24_48 (L / 2)) a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 = (true, blks)) :
    ∃ c6, Chunk24 L (fk 5) 6 c6 ∧ blks = Mac47.StreamProfile.splitRange24 65536 0 316 c6 := by
  unfold computeF5B6 at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 5 k = Mac47.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have hp5_0_5 := mulHighN_spec_sub ha0.1 hb5.1 hp_0_5
  have hp5_1_4 := mulHighN_spec_sub ha1.1 hb4.1 hp_1_4
  have hp5_2_3 := mulHighN_spec_sub ha2.1 hb3.1 hp_2_3
  have hp5_3_2 := mulHighN_spec_sub ha3.1 hb2.1 hp_3_2
  have hp5_4_1 := mulHighN_spec_sub ha4.1 hb1.1 hp_4_1
  have hp5_5_0 := mulHighN_spec_sub ha5.1 hb0.1 hp_5_0
  have hl6_0_6 := mulLowN_spec_sub ha0.1 hb6.1 (fun k hk => hp_0_6 k (by omega))
  have hl6_1_5 := mulLowN_spec_sub ha1.1 hb5.1 (fun k hk => hp_1_5 k (by omega))
  have hl6_2_4 := mulLowN_spec_sub ha2.1 hb4.1 (fun k hk => hp_2_4 k (by omega))
  have hl6_3_3 := mulLowN_spec_sub ha3.1 hb3.1 (fun k hk => hp_3_3 k (by omega))
  have hl6_4_2 := mulLowN_spec_sub ha4.1 hb2.1 (fun k hk => hp_4_2 k (by omega))
  have hl6_5_1 := mulLowN_spec_sub ha5.1 hb1.1 (fun k hk => hp_5_1 k (by omega))
  have hl6_6_0 := mulLowN_spec_sub ha6.1 hb0.1 (fun k hk => hp_6_0 k (by omega))
  rcases hr6 : add24SafeList (mkMask24_48 (L / 2)) [mulHighN L a0 b5, mulHighN L a1 b4, mulHighN L a2 b3, mulHighN L a3 b2, mulHighN L a4 b1, mulHighN L a5 b0, mulLowN L a0 b6, mulLowN L a1 b5, mulLowN L a2 b4, mulLowN L a3 b3, mulLowN L a4 b2, mulLowN L a5 b1, mulLowN L a6 b0] with ⟨ok6, c6⟩
  rw [hr6] at hok; cases ok6
  · simp at hok
  · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok
    have hfs_6 := add24SafeList_spec (M0 := L / 2) _ [fun r => hsub (fk 4) (fk 1) L 0 5 (L + r), fun r => hsub (fk 4) (fk 1) L 1 4 (L + r), fun r => hsub (fk 4) (fk 1) L 2 3 (L + r), fun r => hsub (fk 4) (fk 1) L 3 2 (L + r), fun r => hsub (fk 4) (fk 1) L 4 1 (L + r), fun r => hsub (fk 4) (fk 1) L 5 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 6 r, fun r => hsub (fk 4) (fk 1) L 1 5 r, fun r => hsub (fk 4) (fk 1) L 2 4 r, fun r => hsub (fk 4) (fk 1) L 3 3 r, fun r => hsub (fk 4) (fk 1) L 4 2 r, fun r => hsub (fk 4) (fk 1) L 5 1 r, fun r => hsub (fk 4) (fk 1) L 6 0 r] c6 (by decide) (by rw [h2L]; exact (List.Forall₂.cons ⟨hp5_0_5, fun r hr => hp_0_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_1_4, fun r hr => hp_1_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_2_3, fun r hr => hp_2_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_3_2, fun r hr => hp_3_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_4_1, fun r hr => hp_4_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_5_0, fun r hr => hp_5_0 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl6_0_6, fun r hr => hp_0_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_1_5, fun r hr => hp_1_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_2_4, fun r hr => hp_2_4 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_3_3, fun r hr => hp_3_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_4_2, fun r hr => hp_4_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_5_1, fun r hr => hp_5_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_6_0, fun r hr => hp_6_0 r (by omega)⟩ List.Forall₂.nil)))))))))))))) hr6
    rw [h2L] at hfs_6
    have heq_6 : ∀ r < L, listFunSum [fun r => hsub (fk 4) (fk 1) L 0 5 (L + r), fun r => hsub (fk 4) (fk 1) L 1 4 (L + r), fun r => hsub (fk 4) (fk 1) L 2 3 (L + r), fun r => hsub (fk 4) (fk 1) L 3 2 (L + r), fun r => hsub (fk 4) (fk 1) L 4 1 (L + r), fun r => hsub (fk 4) (fk 1) L 5 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 6 r, fun r => hsub (fk 4) (fk 1) L 1 5 r, fun r => hsub (fk 4) (fk 1) L 2 4 r, fun r => hsub (fk 4) (fk 1) L 3 3 r, fun r => hsub (fk 4) (fk 1) L 4 2 r, fun r => hsub (fk 4) (fk 1) L 5 1 r, fun r => hsub (fk 4) (fk 1) L 6 0 r] r = fk 5 (L * 6 + r) := by
      intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 6 hr]
      dsimp only [listFunSum]
      rw [if_neg (by decide : (6 : ℕ) ≠ 0)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      generalize hsub (fk 4) (fk 1) L = H_sub; try ring
    exact ⟨c6, ⟨hfs_6.1.trans (word_congr heq_6), fun r hr => by rw [← heq_6 r hr]; exact hfs_6.2 r hr⟩, hok.symm⟩


end Mac47.Exec2
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F5.
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


private def computeF5B7 (m24 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : Bool × List ℕ :=
  let p6_0_6 := mulHighN L a0 b6
  let p6_1_5 := mulHighN L a1 b5
  let p6_2_4 := mulHighN L a2 b4
  let p6_3_3 := mulHighN L a3 b3
  let p6_4_2 := mulHighN L a4 b2
  let p6_5_1 := mulHighN L a5 b1
  let p6_6_0 := mulHighN L a6 b0
  let l7_0_7 := mulLowN L a0 b7
  let l7_1_6 := mulLowN L a1 b6
  let ls7_2_5 := mul24SafeLow (L / 2) m24 a2 b5
  let ls7_3_4 := mul24SafeLow (L / 2) m24 a3 b4
  let l7_4_3 := mulLowN L a4 b3
  let l7_5_2 := mulLowN L a5 b2
  let l7_6_1 := mulLowN L a6 b1
  let l7_7_0 := mulLowN L a7 b0
  if !(ls7_2_5.1 && ls7_3_4.1) then (false, []) else
  let r7 := add24SafeList m24 [p6_0_6, p6_1_5, p6_2_4, p6_3_3, p6_4_2, p6_5_1, p6_6_0, l7_0_7, l7_1_6, ls7_2_5.2, ls7_3_4.2, l7_4_3, l7_5_2, l7_6_1, l7_7_0]
  if r7.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 26 r7.2) else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
private noncomputable def f5_b7 : {v : Bool × List ℕ // v = seqVal2 f5_b6.val (computeF5B7 cachedM24L.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

private noncomputable def f5_out : {v : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = (f5_b6.val.1 && f5_b7.val.1, f5_partA.val.1, f5_partA.val.2.1, f5_partA.val.2.2.1, f5_partA.val.2.2.2 ++ (f5_b6.val.2 ++ f5_b7.val.2))} := ⟨(f5_b6.val.1 && f5_b7.val.1, f5_partA.val.1, f5_partA.val.2.1, f5_partA.val.2.2.1, f5_partA.val.2.2.2 ++ (f5_b6.val.2 ++ f5_b7.val.2)), rfl⟩

private theorem computeF5B7_sound {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ} {blks : List ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0) (ha1 : Chunk24 L (fk 4) 1 a1) (ha2 : Chunk24 L (fk 4) 2 a2) (ha3 : Chunk24 L (fk 4) 3 a3)
    (ha4 : Chunk24 L (fk 4) 4 a4) (ha5 : Chunk24 L (fk 4) 5 a5) (ha6 : Chunk24 L (fk 4) 6 a6) (ha7 : Chunk24 L (fk 4) 7 a7)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2) (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5) (hb6 : Chunk24 L (fk 1) 6 b6) (hb7 : Chunk24 L (fk 1) 7 b7)
    (hp48_25 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 5 k < 2 ^ 48)
    (hp48_34 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 4 k < 2 ^ 48)
    (hp_0_6 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 6 k < 2 ^ 24)
    (hp_1_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 5 k < 2 ^ 24)
    (hp_2_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 4 k < 2 ^ 24)
    (hp_3_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 3 k < 2 ^ 24)
    (hp_4_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 2 k < 2 ^ 24)
    (hp_5_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 1 k < 2 ^ 24)
    (hp_6_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 6 0 k < 2 ^ 24)
    (hp_0_7 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 7 k < 2 ^ 24)
    (hp_1_6 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 6 k < 2 ^ 24)
    (hp_4_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 3 k < 2 ^ 24)
    (hp_5_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 2 k < 2 ^ 24)
    (hp_6_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 6 1 k < 2 ^ 24)
    (hp_7_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 7 0 k < 2 ^ 24)
    (hok : computeF5B7 (mkMask24_48 (L / 2)) a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 = (true, blks)) :
    ∃ c7, Chunk24 L (fk 5) 7 c7 ∧ blks = Mac47.StreamProfile.splitRange24 65536 0 26 c7 := by
  unfold computeF5B7 at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 5 k = Mac47.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have h4L : 4 * (L / 2) = 2 * L := by decide
  have hp6_0_6 := mulHighN_spec_sub ha0.1 hb6.1 hp_0_6
  have hp6_1_5 := mulHighN_spec_sub ha1.1 hb5.1 hp_1_5
  have hp6_2_4 := mulHighN_spec_sub ha2.1 hb4.1 hp_2_4
  have hp6_3_3 := mulHighN_spec_sub ha3.1 hb3.1 hp_3_3
  have hp6_4_2 := mulHighN_spec_sub ha4.1 hb2.1 hp_4_2
  have hp6_5_1 := mulHighN_spec_sub ha5.1 hb1.1 hp_5_1
  have hp6_6_0 := mulHighN_spec_sub ha6.1 hb0.1 hp_6_0
  have hl7_0_7 := mulLowN_spec_sub ha0.1 hb7.1 (fun k hk => hp_0_7 k (by omega))
  have hl7_1_6 := mulLowN_spec_sub ha1.1 hb6.1 (fun k hk => hp_1_6 k (by omega))
  have hl7_4_3 := mulLowN_spec_sub ha4.1 hb3.1 (fun k hk => hp_4_3 k (by omega))
  have hl7_5_2 := mulLowN_spec_sub ha5.1 hb2.1 (fun k hk => hp_5_2 k (by omega))
  have hl7_6_1 := mulLowN_spec_sub ha6.1 hb1.1 (fun k hk => hp_6_1 k (by omega))
  have hl7_7_0 := mulLowN_spec_sub ha7.1 hb0.1 (fun k hk => hp_7_0 k (by omega))
  rcases hls25 : mul24SafeLow (L / 2) (mkMask24_48 (L / 2)) a2 b5 with ⟨ok25, lo25⟩
  rcases hls34 : mul24SafeLow (L / 2) (mkMask24_48 (L / 2)) a3 b4 with ⟨ok34, lo34⟩
  rw [hls25, hls34] at hok; cases ok25 <;> cases ok34
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hs25 := mul24SafeLow_spec (M0 := L / 2) (by decide) (by rw [h2L]; exact ha2) (by rw [h2L]; exact hb5) (fun k hk => by rw [h2L]; exact hp48_25 k (by rw [h4L] at hk; exact hk)) hls25
    have hs34 := mul24SafeLow_spec (M0 := L / 2) (by decide) (by rw [h2L]; exact ha3) (by rw [h2L]; exact hb4) (fun k hk => by rw [h2L]; exact hp48_34 k (by rw [h4L] at hk; exact hk)) hls34
    rw [h2L] at hs25 hs34
    rcases hr7 : add24SafeList (mkMask24_48 (L / 2)) [mulHighN L a0 b6, mulHighN L a1 b5, mulHighN L a2 b4, mulHighN L a3 b3, mulHighN L a4 b2, mulHighN L a5 b1, mulHighN L a6 b0, mulLowN L a0 b7, mulLowN L a1 b6, lo25, lo34, mulLowN L a4 b3, mulLowN L a5 b2, mulLowN L a6 b1, mulLowN L a7 b0] with ⟨ok7, c7⟩
    rw [hr7] at hok; cases ok7
    · simp at hok
    · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok
      have hfs_7 := add24SafeList_spec (M0 := L / 2) _ [fun r => hsub (fk 4) (fk 1) L 0 6 (L + r), fun r => hsub (fk 4) (fk 1) L 1 5 (L + r), fun r => hsub (fk 4) (fk 1) L 2 4 (L + r), fun r => hsub (fk 4) (fk 1) L 3 3 (L + r), fun r => hsub (fk 4) (fk 1) L 4 2 (L + r), fun r => hsub (fk 4) (fk 1) L 5 1 (L + r), fun r => hsub (fk 4) (fk 1) L 6 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 7 r, fun r => hsub (fk 4) (fk 1) L 1 6 r, fun r => hsub (fk 4) (fk 1) L 2 5 r, fun r => hsub (fk 4) (fk 1) L 3 4 r, fun r => hsub (fk 4) (fk 1) L 4 3 r, fun r => hsub (fk 4) (fk 1) L 5 2 r, fun r => hsub (fk 4) (fk 1) L 6 1 r, fun r => hsub (fk 4) (fk 1) L 7 0 r] c7 (by decide) (by rw [h2L]; exact (List.Forall₂.cons ⟨hp6_0_6, fun r hr => hp_0_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_1_5, fun r hr => hp_1_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_2_4, fun r hr => hp_2_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_3_3, fun r hr => hp_3_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_4_2, fun r hr => hp_4_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_5_1, fun r hr => hp_5_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_6_0, fun r hr => hp_6_0 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl7_0_7, fun r hr => hp_0_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_1_6, fun r hr => hp_1_6 r (by omega)⟩ (List.Forall₂.cons ⟨hs25.1, fun r hr => hs25.2 r (by omega)⟩ (List.Forall₂.cons ⟨hs34.1, fun r hr => hs34.2 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_4_3, fun r hr => hp_4_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_5_2, fun r hr => hp_5_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_6_1, fun r hr => hp_6_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_7_0, fun r hr => hp_7_0 r (by omega)⟩ List.Forall₂.nil)))))))))))))))) hr7
      rw [h2L] at hfs_7
      have heq_7 : ∀ r < L, listFunSum [fun r => hsub (fk 4) (fk 1) L 0 6 (L + r), fun r => hsub (fk 4) (fk 1) L 1 5 (L + r), fun r => hsub (fk 4) (fk 1) L 2 4 (L + r), fun r => hsub (fk 4) (fk 1) L 3 3 (L + r), fun r => hsub (fk 4) (fk 1) L 4 2 (L + r), fun r => hsub (fk 4) (fk 1) L 5 1 (L + r), fun r => hsub (fk 4) (fk 1) L 6 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 7 r, fun r => hsub (fk 4) (fk 1) L 1 6 r, fun r => hsub (fk 4) (fk 1) L 2 5 r, fun r => hsub (fk 4) (fk 1) L 3 4 r, fun r => hsub (fk 4) (fk 1) L 4 3 r, fun r => hsub (fk 4) (fk 1) L 5 2 r, fun r => hsub (fk 4) (fk 1) L 6 1 r, fun r => hsub (fk 4) (fk 1) L 7 0 r] r = (fk 5) (L * 7 + r) := by
        intro r hr
        rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 7 hr]
        dsimp only [listFunSum]
        rw [if_neg (by decide : (7 : ℕ) ≠ 0)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
        generalize hsub (fk 4) (fk 1) L = H_sub; try ring
      exact ⟨c7, ⟨hfs_7.1.trans (word_congr heq_7), fun r hr => by rw [← heq_7 r hr]; exact hfs_7.2 r hr⟩, hok.symm⟩

private theorem f5_out_v :
    (f5_out.val.2.1.1 = ∑ r ∈ range L, ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r ∧
     f5_out.val.2.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) ∧
    (f5_out.val.2.2.1.1 = ∑ r ∈ range (initPos5Up - 4 * L), fk 5 (L * 4 + r) ∧ f5_out.val.2.2.1.2 = ∑ r ∈ range (initPos5Up - 4 * L), r * fk 5 (L * 4 + r)) ∧
    (f5_out.val.2.2.2.1.1 = ∑ r ∈ range (initPos5Lo - 4 * L), fk 5 (L * 4 + r) ∧ f5_out.val.2.2.2.1.2 = ∑ r ∈ range (initPos5Lo - 4 * L), r * fk 5 (L * 4 + r)) ∧
    Mac47.StreamProfile.Stream24.Valid (fk 5) ⟨65536, st5Base, f5_out.val.2.2.2.2⟩ ∧ f5_out.val.2.2.2.2.length = 860 := by
  have hp := ok_cb_f5_pairs.down; simp only [Bool.and_eq_true] at hp
  have hp48 := ok_cb_f5_48.down; simp only [Bool.and_eq_true] at hp48
  have hA := computeF5A_sound cachedProfileCtx_valid f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 fk5_lt24_6 (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
  rw [← dropSeq2 f5_partA.property] at hA
  obtain ⟨hpq3, hpu, hpl, c4, c5, hc4, hc5, hblksA⟩ := hA
  have hok6 : computeF5B6 (mkMask24_48 (L / 2)) f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 = (true, f5_b6.val.2) :=
    (congrArg (fun m => computeF5B6 m f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6) cachedM24L.property.symm).trans ((dropSeq2 f5_b6.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c6, hc6, hblks6⟩ := computeF5B6_sound f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v f4_6_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_0_v hp.1.1.1.1.1.1.2) hok6
  have hok7 : computeF5B7 (mkMask24_48 (L / 2)) f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 = (true, f5_b7.val.2) :=
    (congrArg (fun m => computeF5B7 m f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7) cachedM24L.property.symm).trans ((dropSeq2 f5_b7.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c7, hc7, hblks7⟩ := computeF5B7_sound f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v f4_6_v f4_7_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 (pair_sub_bound_lim (2 ^ 48) (by decide) f4_2_ppq.1 p1_5_v hp48.1) (pair_sub_bound_lim (2 ^ 48) (by decide) f4_3_ppq.1 p1_4_v hp48.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_0_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_6_v hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_3_v hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_2_v hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_1_v hp.1.2) (pair_sub_bound_coarsen8 (by decide) f4_7_prof p1_0_v hp.2) hok7
  have hst := stream24_valid_of_4 (f := fk 5) (chunkLen := L) (nBlks := 316) (c := 4) (blockBins := 65536) (startBlk := 114) (n1 := 202) (n4 := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc4 hc5 hc6 hc7
  have hbase : L * 4 + 114 * 65536 = st5Base := by dsimp [st5Base]; ring
  have hblks : f5_out.val.2.2.2.2 = (Mac47.StreamProfile.splitRange24 65536 114 202 c4 ++ Mac47.StreamProfile.splitRange24 65536 0 316 c5) ++ (Mac47.StreamProfile.splitRange24 65536 0 316 c6 ++ Mac47.StreamProfile.splitRange24 65536 0 26 c7) := by
    change f5_partA.val.2.2.2 ++ (f5_b6.val.2 ++ f5_b7.val.2) = _
    rw [hblksA, hblks6, hblks7]
  dsimp only at hst; rw [hbase, ← hblks] at hst
  exact ⟨hpq3, hpu, hpl, hst.1, hst.2⟩




end Mac47.Exec2
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2.
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


private theorem f4_st4_valid : Mac47.StreamProfile.Stream24.Valid (fk 4) ⟨65536, st4Base, st4_67_blks.val ++ f4_st4_tail.val.2⟩ ∧ (st4_67_blks.val ++ f4_st4_tail.val.2).length = 860 := by
  have hp := ok_cb_f4_pairs.down; simp only [Bool.and_eq_true] at hp
  have hp48 := ok_cb_f4_48.down; simp only [Bool.and_eq_true] at hp48
  have hok8 : computeF4B8 (mkMask24_48 (L / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 = (true, f4_b8.val.2) :=
    (congrArg (fun m => computeF4B8 m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8) cachedM24L.property.symm).trans ((dropSeq2 f4_b8.property).symm.trans (prod_true_eq rfl))
  have hms44 : mul24SafeSplit (L / 2) (mkMask24_48 (L / 2)) f2_4 f2_4 = (true, f4_b9_44.val.2.1, f4_b9_44.val.2.2) :=
    (congrArg (fun m => mul24SafeSplit (L / 2) m f2_4 f2_4) cachedM24L.property.symm).trans ((dropSeq2 f4_b9_44.property).symm.trans (prod_true_eq rfl))
  have hls36 : F4Pref.mul24SafePref (96 * 32768) (mkMask24_48 (96 * 32768)) f2_3 f2_6 = (true, f4_b9_36.val.2) :=
    (congrArg (fun m => F4Pref.mul24SafePref (96 * 32768) m f2_3 f2_6) cachedM24_96_eq.symm).trans ((dropSeq2 f4_b9_36.property).symm.trans (prod_true_eq rfl))
  have hls45 : F4Pref.mul24SafePref (96 * 32768) (mkMask24_48 (96 * 32768)) f2_4 f2_5 = (true, f4_b9_45.val.2) :=
    (congrArg (fun m => F4Pref.mul24SafePref (96 * 32768) m f2_4 f2_5) cachedM24_96_eq.symm).trans ((dropSeq2 f4_b9_45.property).symm.trans (prod_true_eq rfl))
  have hok9 : computeF4B9Finish (mkMask24_48 (96 * 32768))
      (sumEvenOdd48 (mkMask24_48 (96 * 32768)) [mulHighN L f2_0 f2_8, mulHighN L f2_1 f2_7, mulHighN L f2_2 f2_6, mulHighN L f2_3 f2_5])
      (sumEvenOdd48 (mkMask24_48 (96 * 32768)) [F4Pref.mulLowPref (96 * 65536) f2_0 f2_9, F4Pref.mulLowPref (96 * 65536) f2_1 f2_8, F4Pref.mulLowPref (96 * 65536) f2_2 f2_7, f4_b9_36.val.2, f4_b9_45.val.2])
      f4_b9_44.val.2.2 true true true = (true, f4_b9.val.2) := by
    have hm := cachedM24_96_eq.symm
    have hhi : sumEvenOdd48 (mkMask24_48 (96 * 32768)) [mulHighN L f2_0 f2_8, mulHighN L f2_1 f2_7, mulHighN L f2_2 f2_6, mulHighN L f2_3 f2_5] = f4_b9_hi.val :=
      (congrArg (fun m => sumEvenOdd48 m [mulHighN L f2_0 f2_8, mulHighN L f2_1 f2_7, mulHighN L f2_2 f2_6, mulHighN L f2_3 f2_5]) hm).trans (dropSeq2 f4_b9_hi.property).symm
    have hlo : sumEvenOdd48 (mkMask24_48 (96 * 32768)) [F4Pref.mulLowPref (96 * 65536) f2_0 f2_9, F4Pref.mulLowPref (96 * 65536) f2_1 f2_8, F4Pref.mulLowPref (96 * 65536) f2_2 f2_7, f4_b9_36.val.2, f4_b9_45.val.2] = f4_b9_lo.val :=
      (congrArg (fun m => sumEvenOdd48 m [F4Pref.mulLowPref (96 * 65536) f2_0 f2_9, F4Pref.mulLowPref (96 * 65536) f2_1 f2_8, F4Pref.mulLowPref (96 * 65536) f2_2 f2_7, f4_b9_36.val.2, f4_b9_45.val.2]) hm).trans (dropSeq2 f4_b9_lo.property).symm
    have h1 : computeF4B9Finish (mkMask24_48 (96 * 32768))
        (sumEvenOdd48 (mkMask24_48 (96 * 32768)) [mulHighN L f2_0 f2_8, mulHighN L f2_1 f2_7, mulHighN L f2_2 f2_6, mulHighN L f2_3 f2_5])
        (sumEvenOdd48 (mkMask24_48 (96 * 32768)) [F4Pref.mulLowPref (96 * 65536) f2_0 f2_9, F4Pref.mulLowPref (96 * 65536) f2_1 f2_8, F4Pref.mulLowPref (96 * 65536) f2_2 f2_7, f4_b9_36.val.2, f4_b9_45.val.2])
        f4_b9_44.val.2.2 true true true =
      computeF4B9Finish cachedM24_96.val f4_b9_hi.val f4_b9_lo.val f4_b9_44.val.2.2 f4_b9_44.val.1 f4_b9_36.val.1 f4_b9_45.val.1 :=
      congr (congr (congr (congr (congr (congr (congrArg computeF4B9Finish hm) hhi) hlo) rfl) (rfl : true = f4_b9_44.val.1)) (rfl : true = f4_b9_36.val.1)) (rfl : true = f4_b9_45.val.1)
    exact h1.trans ((dropSeq2 f4_b9.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c8, hc8, hblks8⟩ := computeF4B8_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v (pair_sub_bound_lim (2 ^ 48) (by decide) f2_4_ppq.1 f2_4_ppq.1 hp48.1.1) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_6_ppq.1 hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_5_ppq.1 hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_4_ppq.1 hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_8_ppq.1 hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_6_ppq.1 hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_5_ppq.1 hp.1.1.1.2) hok8
  obtain ⟨c9, hc9, hblks9⟩ := computeF4B9_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v (pair_sub_bound_lim (2 ^ 48) (by decide) f2_4_ppq.1 f2_4_ppq.1 hp48.1.1) (pair_sub_bound_lim (2 ^ 48) (by decide) f2_3_ppq.1 f2_6_ppq.1 hp48.1.2) (pair_sub_bound_lim (2 ^ 48) (by decide) f2_4_ppq.1 f2_5_ppq.1 hp48.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_8_ppq.1 hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_6_ppq.1 hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_5_ppq.1 hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_9_ppq.1 hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_8_ppq.1 hp.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_7_ppq.1 hp.2) hms44 hls36 hls45 hok9
  have hblks : f4_st4_tail.val.2 = Mac47.StreamProfile.splitRange24 65536 0 316 c8 ++ Mac47.StreamProfile.splitRange24 65536 0 96 c9 := by
    change f4_b8.val.2 ++ f4_b9.val.2 = _; rw [hblks8, hblks9]
  have hs67 := stream24_valid_of_2 (f := fk 4) (chunkLen := L) (nBlks := 316) (c := 6) (blockBins := 65536) (startBlk := 184) (n1 := 132) (n2 := 316) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f4_6_v f4_7_v
  dsimp only at hs67
  have hbase1 : L * 6 + 184 * 65536 = st4Base := by decide
  have hL_eq : L = 316 * 65536 := by decide
  have hbase2 : st4Base + 448 * 65536 = L * 8 := by decide
  have hbase3 : L * 8 + 412 * 65536 = st4Base + (448 + 412) * 65536 := by decide
  rw [hbase1] at hs67
  have hs8 := stream24_valid_of_splitRange (f := fk 4) (chunkLen := L) (nBlks := 316) (baseIdx := L * 8) (blockBins := 65536) (startBlk := 0) (count := 316) (by decide) (by decide) (by decide) (by decide) hc8.2
  rw [← hc8.1] at hs8; dsimp only at hs8
  have hs9 := stream24_valid_of_splitRange (f := fk 4) (chunkLen := 96 * 65536) (nBlks := 96) (baseIdx := L * 9) (blockBins := 65536) (startBlk := 0) (count := 96) rfl (by decide) (by decide) (by decide) hc9.2
  rw [← hc9.1] at hs9; dsimp only at hs9
  have hs89 : Mac47.StreamProfile.Stream24.Valid (fk 4) ⟨65536, L * 8, Mac47.StreamProfile.splitRange24 65536 0 316 c8 ++ Mac47.StreamProfile.splitRange24 65536 0 96 c9⟩ := by
    apply stream24_valid_append (n1 := 316) (n2 := 96) (by decide)
    · refine ⟨hs8.1, fun k hk => ?_⟩
      simpa only [Nat.zero_add] using hs8.2 k hk
    · refine ⟨hs9.1, fun k hk => ?_⟩
      rw [hs9.2 k hk]; apply word_congr; intro r _
      apply congrArg (fk 4); omega
    · intro i hlo hhi
      by_cases hi8 : i < L * 8 + L
      · have h1 := hc8.2 (i - L * 8) (by omega)
        rwa [show L * 8 + (i - L * 8) = i by omega] at h1
      · have h2 := hc9.2 (i - L * 9) (by omega)
        rwa [show L * 9 + (i - L * 9) = i by omega] at h2
  have hst : Mac47.StreamProfile.Stream24.Valid (fk 4) ⟨65536, st4Base, st4_67_blks.val ++ f4_st4_tail.val.2⟩ := by
    rw [st4_67_blks.property, hblks]
    apply stream24_valid_append (n1 := 448) (n2 := 412) (by decide)
    · refine ⟨hs67.2, fun k hk => ?_⟩
      exact hs67.1.2.2 k (by rw [hs67.2]; exact hk)
    · refine ⟨by rw [List.length_append, hs8.1, hs9.1], fun k hk => ?_⟩
      have h := hs89.2.2 k (by dsimp only; rw [List.length_append, hs8.1, hs9.1]; exact hk)
      dsimp only at h
      rw [h]; apply word_congr; intro r _
      apply congrArg (fk 4); omega
    · intro i hlo hhi
      by_cases hi67 : i < st4Base + 448 * 65536
      · exact hs67.1.2.1 i hlo (by rw [hs67.2]; exact hi67)
      · exact hs89.2.1 i (by dsimp only; rw [← hbase2]; exact Nat.le_of_not_lt hi67) (by dsimp only; rw [List.length_append, hs8.1, hs9.1, show (316 : ℕ) + 96 = 412 from rfl, hbase3]; exact hhi)
  have hlen : (st4_67_blks.val ++ f4_st4_tail.val.2).length = 860 := by
    rw [st4_67_blks.property, hblks, List.length_append, hs67.2, List.length_append, hs8.1, hs9.1]
  exact ⟨hst, hlen⟩


private def P2_11 : ℕ := 370014540466
private def Q2_11 : ℕ := 80207474293136904558
private def P4_6 : ℕ := 44165919643
private def Q4_6 : ℕ := 5082570767985111208
private def P3_7_main : ℕ := 31357269516
private def Q3_7_main : ℕ := 4638550623430153596
private def P5_3_main : ℕ := 2266166030
private def Q5_3_main : ℕ := 153849509550922383
private noncomputable def cachedPowerData : PowerData :=
  let P2u := P2_11 + f2_11_pref_up.val.1
  let Q2u := Q2_11 + (f2_11_pref_up.val.2 + (11 * L) * f2_11_pref_up.val.1)
  let P3_8 := P3_7_main + f3_partA.val.1.1
  let Q3_8 := Q3_7_main + (f3_partA.val.1.2 + (7 * L) * f3_partA.val.1.1)
  let P3u := P3_8 + f3_partA.val.2.1.1
  let Q3u := Q3_8 + (f3_partA.val.2.1.2 + (8 * L) * f3_partA.val.2.1.1)
  let P3l := P3_8 + f3_partA.val.2.2.1.1
  let Q3l := Q3_8 + (f3_partA.val.2.2.1.2 + (8 * L) * f3_partA.val.2.2.1.1)
  let P4u := P4_6 + f4_6_pref_up.val.1
  let Q4u := Q4_6 + (f4_6_pref_up.val.2 + (6 * L) * f4_6_pref_up.val.1)
  let P4l := P4_6 + f4_6_pref_lo.val.1
  let Q4l := Q4_6 + (f4_6_pref_lo.val.2 + (6 * L) * f4_6_pref_lo.val.1)
  let P5_4 := P5_3_main + f5_out.val.2.1.1
  let Q5_4 := Q5_3_main + (f5_out.val.2.1.2 + (3 * L) * f5_out.val.2.1.1)
  let P5u := P5_4 + f5_out.val.2.2.1.1
  let Q5u := Q5_4 + (f5_out.val.2.2.1.2 + (4 * L) * f5_out.val.2.2.1.1)
  let P5l := P5_4 + f5_out.val.2.2.2.1.1
  let Q5l := Q5_4 + (f5_out.val.2.2.2.1.2 + (4 * L) * f5_out.val.2.2.2.1.1)
  let P6u := s2_coarse.val.2.1.1 + s2_coarse.val.2.2.1.1
  let Q6u := 4 * (s2_coarse.val.2.1.2 + (s2_coarse.val.2.2.1.2 + (1 * Lc) * s2_coarse.val.2.2.1.1))
  let P6l := s2_coarse.val.2.1.1 + s2_coarse.val.2.2.2.1.1
  let Q6l := 4 * (s2_coarse.val.2.1.2 + (s2_coarse.val.2.2.2.1.2 + (1 * Lc) * s2_coarse.val.2.2.2.1.1))
  ⟨P2u, Q2u, P3u, Q3u, P4u, Q4u, P5u, Q5u, P6u, Q6u,
   P2u, Q2u, P3l, Q3l, P4l, Q4l, P5l, Q5l, P6l, Q6l,
   ⟨65536, st2Base, st2_11_blks.val ++ f2_st2_tail.val.2⟩,
   ⟨65536, st3Base, f3_partA.val.2.2.2 ++ f3_partB.val.2⟩,
   ⟨65536, st4Base, st4_67_blks.val ++ f4_st4_tail.val.2⟩,
   ⟨65536, st5Base, f5_out.val.2.2.2.2⟩,
   ⟨16384, st6Base, s2_coarse.val.2.2.2.2.1⟩,
   ⟨16384, st7Base, s2_coarse.val.2.2.2.2.2.1⟩,
   ⟨16384, st8Base, s2_coarse.val.2.2.2.2.2.2⟩⟩



-- ---------- Assemble cachedPowerData + cachedPowerData_valid ----------
private theorem pq2_11_v : P2_11 = ∑ i ∈ range (11 * L), fk 2 i ∧ Q2_11 = ∑ i ∈ range (11 * L), i * fk 2 i := by
  have h0 := pq_zero L (fk 2)
  have h1 := pq_add_chunk h0 f2_0_ppq.2
  have h2 := pq_add_chunk h1 f2_1_ppq.2
  have h3 := pq_add_chunk h2 f2_2_ppq.2
  have h4 := pq_add_chunk h3 f2_3_ppq.2
  have h5 := pq_add_chunk h4 f2_4_ppq.2
  have h6 := pq_add_chunk h5 f2_5_ppq.2
  have h7 := pq_add_chunk h6 f2_6_ppq.2
  have h8 := pq_add_chunk h7 f2_7_ppq.2
  have h9 := pq_add_chunk h8 f2_8_ppq.2
  have h10 := pq_add_chunk h9 f2_9_ppq.2
  have h11 := pq_add_chunk h10 f2_10_ppq.2
  exact ⟨(by decide : P2_11 = _).trans h11.1, (by decide : Q2_11 = _).trans h11.2⟩

private theorem pq4_6_v : P4_6 = ∑ i ∈ range (6 * L), fk 4 i ∧ Q4_6 = ∑ i ∈ range (6 * L), i * fk 4 i := by
  have h0 := pq_zero L (fk 4)
  have h1 := pq_add_chunk h0 f4_0_ppq.2
  have h2 := pq_add_chunk h1 f4_1_ppq.2
  have h3 := pq_add_chunk h2 f4_2_ppq.2
  have h4 := pq_add_chunk h3 f4_3_ppq.2
  have h5 := pq_add_chunk h4 f4_4_ppq.2
  have h6 := pq_add_chunk h5 f4_5_ppq.2
  exact ⟨(by decide : P4_6 = _).trans h6.1, (by decide : Q4_6 = _).trans h6.2⟩

private theorem pq_conv_chunks_combine {L0 : ℕ} (hL0 : 0 < L0) {f g h : ℕ → ℕ} {cut cutm1 : ℕ}
    (hcut : cut = cutm1 + 1)
    (hconv : ∀ i, h i = Mac47.Const.conv f g i)
    {Pm Qm Pbd Qbd : ℕ}
    (hPm : (∑ d ∈ range cutm1, ∑ a ∈ range (d + 1),
      (∑ i ∈ range L0, f (L0 * a + i)) * (∑ j ∈ range L0, g (L0 * (d - a) + j))) = Pm)
    (hQm : (∑ d ∈ range cutm1, ∑ a ∈ range (d + 1),
      ((∑ i ∈ range L0, i * f (L0 * a + i)) * (∑ j ∈ range L0, g (L0 * (d - a) + j)) +
       (∑ i ∈ range L0, f (L0 * a + i)) * (∑ j ∈ range L0, j * g (L0 * (d - a) + j)) +
       (d * L0) * ((∑ i ∈ range L0, f (L0 * a + i)) * (∑ j ∈ range L0, g (L0 * (d - a) + j))))) = Qm)
    (hPbd : Pbd = ∑ r ∈ range L0, ∑ a ∈ range cut, hsub f g L0 a (cutm1 - a) r)
    (hQbd : Qbd = ∑ r ∈ range L0, r * ∑ a ∈ range cut, hsub f g L0 a (cutm1 - a) r) :
    Pm + Pbd = ∑ i ∈ range (cut * L0), h i ∧
    Qm + (Qbd + (cutm1 * L0) * Pbd) = ∑ i ∈ range (cut * L0), i * h i := by
  subst hcut
  have hpc := Mac47.Stage2.pq_conv_prefix_chunks hL0 f g (cutm1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  dsimp only at hpc
  simp only [Nat.add_sub_cancel] at hpc
  dsimp only [hsub] at hPbd hQbd
  constructor
  · rw [Finset.sum_congr rfl (fun i _ => hconv i), hpc.1, hPm, hPbd]
  · rw [Finset.sum_congr rfl (fun i _ => congrArg (i * ·) (hconv i)), hpc.2, hQm, hPbd, hQbd]

private theorem pq3_8_v : P3_7_main + f3_partA.val.1.1 = ∑ i ∈ range (8 * L), fk 3 i ∧
    Q3_7_main + (f3_partA.val.1.2 + (7 * L) * f3_partA.val.1.1) = ∑ i ∈ range (8 * L), i * fk 3 i := by
  have hconv : ∀ i, fk 3 i = Mac47.Const.conv (fk 2) (fk 1) i := fun i => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hP1 (a : ℕ) (ha : a < 7) : ∑ r ∈ range L, fk 1 (L * a + r) = [50, 224, 1248, 7746, 46084, 274116, 1634823].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · rw [h1_0_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_1_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_2_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_3_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_4_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_5_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_6_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
  have hQ1 (a : ℕ) (ha : a < 7) : ∑ r ∈ range L, r * fk 1 (L * a + r) = [636036141, 2906875721, 16750856612, 103091627338, 611716229326, 3641229453971, 21717022743017].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · rw [h1_0_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_1_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_2_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_3_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_4_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_5_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_6_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
  have hP2 (a : ℕ) (ha : a < 7) : ∑ r ∈ range L, fk 2 (L * a + r) = [f2_0_pq.1, f2_1_pq.1, f2_2_pq.1, f2_3_pq.1, f2_4_pq.1, f2_5_pq.1, f2_6_pq.1].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact f2_0_ppq.2.1.symm
    · exact f2_1_ppq.2.1.symm
    · exact f2_2_ppq.2.1.symm
    · exact f2_3_ppq.2.1.symm
    · exact f2_4_ppq.2.1.symm
    · exact f2_5_ppq.2.1.symm
    · exact f2_6_ppq.2.1.symm
  have hQ2 (a : ℕ) (ha : a < 7) : ∑ r ∈ range L, r * fk 2 (L * a + r) = [f2_0_pq.2, f2_1_pq.2, f2_2_pq.2, f2_3_pq.2, f2_4_pq.2, f2_5_pq.2, f2_6_pq.2].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact f2_0_ppq.2.2.symm
    · exact f2_1_ppq.2.2.symm
    · exact f2_2_ppq.2.2.symm
    · exact f2_3_ppq.2.2.symm
    · exact f2_4_ppq.2.2.symm
    · exact f2_5_ppq.2.2.symm
    · exact f2_6_ppq.2.2.symm
  have hPm : (∑ d ∈ range 7, ∑ a ∈ range (d + 1), (∑ i ∈ range L, fk 2 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j))) = P3_7_main := by
    trans (∑ d ∈ range 7, ∑ a ∈ range (d + 1), [f2_0_pq.1, f2_1_pq.1, f2_2_pq.1, f2_3_pq.1, f2_4_pq.1, f2_5_pq.1, f2_6_pq.1].getD a 0 * [50, 224, 1248, 7746, 46084, 274116, 1634823].getD (d - a) 0)
    · apply Finset.sum_congr rfl; intro d hd; apply Finset.sum_congr rfl; intro a ha
      have hd' := Finset.mem_range.mp hd; have ha' := Finset.mem_range.mp ha
      rw [hP2 a (by omega), hP1 (d - a) (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; norm_num [f2_0_pq, f2_1_pq, f2_2_pq, f2_3_pq, f2_4_pq, f2_5_pq, f2_6_pq, L, Lc, R, P3_7_main, Q3_7_main]
  have hQm : (∑ d ∈ range 7, ∑ a ∈ range (d + 1), ((∑ i ∈ range L, i * fk 2 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j)) + (∑ i ∈ range L, fk 2 (L * a + i)) * (∑ j ∈ range L, j * fk 1 (L * (d - a) + j)) + (d * L) * ((∑ i ∈ range L, fk 2 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j))))) = Q3_7_main := by
    trans (∑ d ∈ range 7, ∑ a ∈ range (d + 1), ([f2_0_pq.2, f2_1_pq.2, f2_2_pq.2, f2_3_pq.2, f2_4_pq.2, f2_5_pq.2, f2_6_pq.2].getD a 0 * [50, 224, 1248, 7746, 46084, 274116, 1634823].getD (d - a) 0 + [f2_0_pq.1, f2_1_pq.1, f2_2_pq.1, f2_3_pq.1, f2_4_pq.1, f2_5_pq.1, f2_6_pq.1].getD a 0 * [636036141, 2906875721, 16750856612, 103091627338, 611716229326, 3641229453971, 21717022743017].getD (d - a) 0 + (d * L) * ([f2_0_pq.1, f2_1_pq.1, f2_2_pq.1, f2_3_pq.1, f2_4_pq.1, f2_5_pq.1, f2_6_pq.1].getD a 0 * [50, 224, 1248, 7746, 46084, 274116, 1634823].getD (d - a) 0)))
    · apply Finset.sum_congr rfl; intro d hd; apply Finset.sum_congr rfl; intro a ha
      have hd' := Finset.mem_range.mp hd; have ha' := Finset.mem_range.mp ha
      rw [hP2 a (by omega), hQ2 a (by omega), hP1 (d - a) (by omega), hQ1 (d - a) (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; norm_num [f2_0_pq, f2_1_pq, f2_2_pq, f2_3_pq, f2_4_pq, f2_5_pq, f2_6_pq, L, Lc, R, P3_7_main, Q3_7_main]
  have hPbd : f3_partA.val.1.1 = ∑ r ∈ range L, ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r := f3_valid.1.1
  have hQbd : f3_partA.val.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r := f3_valid.1.2
  exact pq_conv_chunks_combine (by decide : 0 < L) (rfl : (8 : ℕ) = 7 + 1) hconv hPm hQm hPbd hQbd

private theorem pq5_4_v : P5_3_main + f5_out.val.2.1.1 = ∑ i ∈ range (4 * L), fk 5 i ∧
    Q5_3_main + (f5_out.val.2.1.2 + (3 * L) * f5_out.val.2.1.1) = ∑ i ∈ range (4 * L), i * fk 5 i := by
  have hconv : ∀ i, fk 5 i = Mac47.Const.conv (fk 4) (fk 1) i := fun i => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have hP1 (a : ℕ) (ha : a < 3) : ∑ r ∈ range L, fk 1 (L * a + r) = [50, 224, 1248].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · rw [h1_0_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_1_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
    · rw [h1_2_v.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
  have hQ1 (a : ℕ) (ha : a < 3) : ∑ r ∈ range L, r * fk 1 (L * a + r) = [636036141, 2906875721, 16750856612].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · rw [h1_0_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_1_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
    · rw [h1_2_v.2.2.1]; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm L _]
  have hP4 (a : ℕ) (ha : a < 3) : ∑ r ∈ range L, fk 4 (L * a + r) = [f4_0_pq.1, f4_1_pq.1, f4_2_pq.1].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact f4_0_ppq.2.1.symm
    · exact f4_1_ppq.2.1.symm
    · exact f4_2_ppq.2.1.symm
  have hQ4 (a : ℕ) (ha : a < 3) : ∑ r ∈ range L, r * fk 4 (L * a + r) = [f4_0_pq.2, f4_1_pq.2, f4_2_pq.2].getD a 0 := by
    interval_cases a <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact f4_0_ppq.2.2.symm
    · exact f4_1_ppq.2.2.symm
    · exact f4_2_ppq.2.2.symm
  have hPm : (∑ d ∈ range 3, ∑ a ∈ range (d + 1), (∑ i ∈ range L, fk 4 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j))) = P5_3_main := by
    trans (∑ d ∈ range 3, ∑ a ∈ range (d + 1), [f4_0_pq.1, f4_1_pq.1, f4_2_pq.1].getD a 0 * [50, 224, 1248].getD (d - a) 0)
    · apply Finset.sum_congr rfl; intro d hd; apply Finset.sum_congr rfl; intro a ha
      have hd' := Finset.mem_range.mp hd; have ha' := Finset.mem_range.mp ha
      rw [hP4 a (by omega), hP1 (d - a) (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; norm_num [f4_0_pq, f4_1_pq, f4_2_pq, L, Lc, R, P5_3_main, Q5_3_main]
  have hQm : (∑ d ∈ range 3, ∑ a ∈ range (d + 1), ((∑ i ∈ range L, i * fk 4 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j)) + (∑ i ∈ range L, fk 4 (L * a + i)) * (∑ j ∈ range L, j * fk 1 (L * (d - a) + j)) + (d * L) * ((∑ i ∈ range L, fk 4 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j))))) = Q5_3_main := by
    trans (∑ d ∈ range 3, ∑ a ∈ range (d + 1), ([f4_0_pq.2, f4_1_pq.2, f4_2_pq.2].getD a 0 * [50, 224, 1248].getD (d - a) 0 + [f4_0_pq.1, f4_1_pq.1, f4_2_pq.1].getD a 0 * [636036141, 2906875721, 16750856612].getD (d - a) 0 + (d * L) * ([f4_0_pq.1, f4_1_pq.1, f4_2_pq.1].getD a 0 * [50, 224, 1248].getD (d - a) 0)))
    · apply Finset.sum_congr rfl; intro d hd; apply Finset.sum_congr rfl; intro a ha
      have hd' := Finset.mem_range.mp hd; have ha' := Finset.mem_range.mp ha
      rw [hP4 a (by omega), hQ4 a (by omega), hP1 (d - a) (by omega), hQ1 (d - a) (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; norm_num [f4_0_pq, f4_1_pq, f4_2_pq, L, Lc, R, P5_3_main, Q5_3_main]
  have hPbd : f5_out.val.2.1.1 = ∑ r ∈ range L, ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r := f5_out_v.1.1
  have hQbd : f5_out.val.2.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r := f5_out_v.1.2
  exact pq_conv_chunks_combine (by decide : 0 < L) (rfl : (4 : ℕ) = 3 + 1) hconv hPm hQm hPbd hQbd

private theorem cachedPowerData_valid : cachedPowerData.Valid := by
  have hp2u := pq_add_pref pq2_11_v (pq_of_pref24 cachedProfileCtx_valid (by decide) (by decide) f2_11_v f2_11_pref_up.property)
  rw [show 11 * L + (initPos2Up - 11 * L) = initPos2Up by decide] at hp2u
  have hp2l : cachedPowerData.P2Lo = ∑ i ∈ range initPos2Lo, fk 2 i ∧ cachedPowerData.Q2Lo = ∑ i ∈ range initPos2Lo, i * fk 2 i := by
    have heq : initPos2Lo = initPos2Up := rfl; rw [heq]; exact hp2u
  have hp3u := pq_add_pref pq3_8_v f3_valid.2.1
  rw [show 8 * L + (initPos3Up - 8 * L) = initPos3Up by decide] at hp3u
  have hp3l := pq_add_pref pq3_8_v f3_valid.2.2.1
  rw [show 8 * L + (initPos3Lo - 8 * L) = initPos3Lo by decide] at hp3l
  have hp4u := pq_add_pref pq4_6_v (pq_of_pref24 cachedProfileCtx_valid (by decide) (by decide) f4_6_v f4_6_pref_up.property)
  rw [show 6 * L + (initPos4Up - 6 * L) = initPos4Up by decide] at hp4u
  have hp4l := pq_add_pref pq4_6_v (pq_of_pref24 cachedProfileCtx_valid (by decide) (by decide) f4_6_v f4_6_pref_lo.property)
  rw [show 6 * L + (initPos4Lo - 6 * L) = initPos4Lo by decide] at hp4l
  have hp5u := pq_add_pref pq5_4_v f5_out_v.2.1
  rw [show 4 * L + (initPos5Up - 4 * L) = initPos5Up by decide] at hp5u
  have hp5l := pq_add_pref pq5_4_v f5_out_v.2.2.1
  rw [show 4 * L + (initPos5Lo - 4 * L) = initPos5Lo by decide] at hp5l
  have hg6_0 : s2_coarse.val.2.1.1 = ∑ i ∈ range (1 * Lc), gk 6 i ∧ s2_coarse.val.2.1.2 = ∑ i ∈ range (1 * Lc), i * gk 6 i := by
    have h := s2_coarse_v.1; simpa only [Nat.one_mul, Nat.mul_zero, Nat.zero_add] using h
  have hp6u := pq_add_pref hg6_0 s2_coarse_v.2.1
  rw [show 1 * Lc + (initPos6Up - 1 * Lc) = initPos6Up by decide] at hp6u
  have hp6l := pq_add_pref hg6_0 s2_coarse_v.2.2.1
  rw [show 1 * Lc + (initPos6Lo - 1 * Lc) = initPos6Lo by decide] at hp6l
  exact ⟨hp2u.1, hp2u.2, hp3u.1, hp3u.2, hp4u.1, hp4u.2, hp5u.1, hp5u.2, hp6u.1, pq_coarse_scale4 hp6u.2,
    hp2l.1, hp2l.2, hp3l.1, hp3l.2, hp4l.1, hp4l.2, hp5l.1, hp5l.2, hp6l.1, pq_coarse_scale4 hp6l.2,
    f2_st2_valid.1, rfl, rfl, f2_st2_valid.2,
    f3_valid.2.2.2.1, rfl, rfl, f3_valid.2.2.2.2,
    f4_st4_valid.1, rfl, rfl, f4_st4_valid.2,
    f5_out_v.2.2.2.1, rfl, rfl, f5_out_v.2.2.2.2,
    s2_coarse_v.2.2.2.1, rfl, rfl, s2_coarse_v.2.2.2.2.1,
    s2_coarse_v.2.2.2.2.2.1, rfl, rfl, s2_coarse_v.2.2.2.2.2.2.1,
    s2_coarse_v.2.2.2.2.2.2.2.1, rfl, rfl, s2_coarse_v.2.2.2.2.2.2.2.2⟩


end Mac47.Exec2
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec3Head.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private noncomputable def cachedGridCtx : {v : GridCtx // v = mkGridCtx baseData} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

private theorem cachedGridCtx_valid : cachedGridCtx.val.Valid baseData := by
  rw [cachedGridCtx.property]; exact mkGridCtx_valid baseData

private theorem hmin_br : (Mac47.GridHelpers.expHalfBracketWith Mac47.MicroAnchor.rowAnchor jMin).1 ≥ B := by
  decide +kernel

private theorem hmax_br : (Mac47.GridHelpers.expHalfBracketWith Mac47.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B := by
  decide +kernel

private theorem hnode_min : Mac47.MonotonicityBridge.node jMin ≤ 10 ^ 12 := by
  have hsp := Mac47.GridHelpers.expHalfBracketWith_spec Mac47.MicroAnchor.rowAnchor
    (fun _ hr => Mac47.MicroAnchor.rowAnchor_bounds hr) (j := jMin) (by decide)
  have hhi : (Mac47.GridHelpers.expHalfBracketWith Mac47.MicroAnchor.rowAnchor jMin).2 ≤ 10 ^ 12 := by decide +kernel
  have hle : Real.exp (((jMin : ℝ) + 1 / 2) / (M : ℝ)) ≤ ((10 ^ 12 : ℕ) : ℝ) :=
    hsp.2.trans (by exact_mod_cast hhi)
  exact Nat.floor_le_of_le hle

private theorem hnode_max : 10 ^ 14 ≤ Mac47.MonotonicityBridge.node jMax := by
  have hsp := Mac47.GridHelpers.expHalfBracketWith_spec Mac47.MicroAnchor.rowAnchor
    (fun _ hr => Mac47.MicroAnchor.rowAnchor_bounds hr) (j := jMax) (by decide)
  have hlo : 10 ^ 14 ≤ (Mac47.GridHelpers.expHalfBracketWith Mac47.MicroAnchor.rowAnchor jMax).1 := by
    decide +kernel
  have hle : ((10 ^ 14 : ℕ) : ℝ) ≤ Real.exp (((jMax : ℝ) + 1 / 2) / (M : ℝ)) :=
    (by exact_mod_cast hlo : ((10 ^ 14 : ℕ) : ℝ) ≤ _).trans hsp.1
  exact Nat.le_floor hle

private def mobEq (a b : Mac47.MobProfile.MobState) : Bool :=
  a.D == b.D && a.H_lo == b.H_lo && a.H_hi == b.H_hi && a.M_int == b.M_int &&
  a.L_lo == b.L_lo && a.L_hi == b.L_hi && a.A_int == b.A_int && a.AL_lo == b.AL_lo

private theorem mobEq_eq {a b : Mac47.MobProfile.MobState} (h : mobEq a b = true) : a = b := by
  cases a; cases b; unfold mobEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; rfl

private def cpLoEq (a b : GridCheckpointLo) : Bool :=
  a.r == b.r && a.P2 == b.P2 && a.Q2 == b.Q2 && a.P3 == b.P3 && a.Q3 == b.Q3 &&
  a.P4 == b.P4 && a.Q4 == b.Q4 && a.P5 == b.P5 && a.Q5 == b.Q5 &&
  a.P6 == b.P6 && a.Q6 == b.Q6 && a.P7 == b.P7 && a.Q7 == b.Q7 &&
  a.P8 == b.P8 && a.Q8 == b.Q8 && mobEq a.mob b.mob

private theorem cpLoEq_eq {a b : GridCheckpointLo} (h : cpLoEq a b = true) : a = b := by
  cases a; cases b; unfold cpLoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  have hm := mobEq_eq h16
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
  subst h9; subst h10; subst h11; subst h12; subst h13; subst h14; subst h15; subst hm; rfl

private noncomputable def walkStepCheckLo (hasK7 hasK8 : Bool) (lim fuel : ℕ) (cp0 cp1 : GridCheckpointLo) : Bool :=
  let res := walkStepLo cachedProfileCtx.val cachedGridCtx.val cachedPowerData hasK7 hasK8 lim fuel cp0
  res.1 && cpLoEq res.2 cp1

private theorem walkStepCheckLo_sound {hasK7 hasK8 : Bool} {lim fuel : ℕ}
    (hlim_le : lim ≤ nGrid - 1) {cp0 cp1 : GridCheckpointLo}
    (hcp0 : cp0.Valid) (hstart : cp0.r ≤ lim)
    (hk7_lim : hasK7 = false → lim ≤ rK7Lo) (hk7_ge : hasK7 = true → rK7Lo ≤ cp0.r)
    (hk8_lim : hasK8 = false → lim ≤ rK8Lo) (hk8_ge : hasK8 = true → rK8Lo ≤ cp0.r)
    (hok : walkStepCheckLo hasK7 hasK8 lim fuel cp0 cp1 = true) :
    cp1.Valid ∧ ∀ r, cp0.r ≤ r → r < lim → psiGridIneqLo r := by
  unfold walkStepCheckLo at hok
  simp only [Bool.and_eq_true] at hok
  have hs := walkStepLo_sound baseData_valid cachedProfileCtx_valid cachedGridCtx_valid cachedPowerData_valid
    hmin_br hmax_br hlim_le hcp0 hstart hk7_lim hk7_ge hk8_lim hk8_ge rfl hok.1
  rw [cpLoEq_eq hok.2] at hs
  exact ⟨hs.1, hs.2.2⟩

-- ---------- Lower Walk Checkpoints (30 segments) ----------
private noncomputable def cpLo_0 : GridCheckpointLo := ⟨0, 391622652774, 85136797143624396356, 391983022220, 67453593880104470514, 160092846901, 20333516844377295032, 21816030164, 1799589174261074020, 310143596, 12224662274981016, 0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private noncomputable def cpLo_1 : GridCheckpointLo := ⟨878501, 456997760916, 100129691458290693124, 464238673852, 80698221323215625160, 192674230149, 24805814606026655752, 27093607120, 2281064966423832390, 431835989, 17725824637533000, 0, 0, 0, 0, ⟨67, 67219943127157391, 67219943127157395, (-3), (-6273651785417223389), (-6273651785417223194), 5, 1179106934594290182⟩⟩
private noncomputable def cpLo_2 : GridCheckpointLo := ⟨1798105, 535401952799, 118251721657053573778, 554089279350, 97329814771954251057, 233805893795, 30525832543995079464, 33946401051, 2918589748550679390, 605843286, 25905368705202408, 15, 21786156, 0, 0, ⟨79, 64305835663677588, 64305835663677595, (-6), (-12299367176503074826), (-12299367176503074508), 8, 2110277474857208450⟩⟩
private noncomputable def cpLo_3 : GridCheckpointLo := ⟨2718767, 625857647897, 139325868150992778568, 661352385861, 117381906726742059597, 283660955581, 37550726178593478572, 42488895578, 3729029357120635365, 843803395, 37528832411389440, 113, 316904952, 0, 0, ⟨92, 62628035992021487, 62628035992021496, (-8), (-16337581770333985389), (-16337581770333984989), 10, 2752128834806163567⟩⟩
private noncomputable def cpLo_4 : GridCheckpointLo := ⟨3638480, 730411955988, 163876876227019337058, 789104559176, 141499389197087385150, 343936075449, 46154793647690018680, 53104052706, 4755639028908059625, 1166663770, 53893185491029968, 946, 4370670864, 0, 0, ⟨108, 59798708922759283, 59798708922759296, (-12), (-24463185608338452301), (-24463185608338451737), 14, 4085006205046719587⟩⟩
private noncomputable def cpLo_5 : GridCheckpointLo := ⟨4558730, 850580272462, 192315883791845778608, 941477601338, 170545243687083035283, 416898269244, 56704143919536394912, 66302480077, 6056364347539838745, 1602917892, 76807393625091984, 4607, 28804543068, 0, 0, ⟨127, 57932569624810221, 57932569624810237, (-15), (-30585482359170171639), (-30585482359170170951), 17, 5112758105055505755⟩⟩
private noncomputable def cpLo_6 : GridCheckpointLo := ⟨5478155, 989926973984, 225549705464061524092, 1122915479906, 205465307614687528641, 505053043632, 69612303506511742060, 82671903017, 7699707399532351150, 2188173514, 108624116509359048, 17362, 136806735072, 0, 0, ⟨149, 55854535844577375, 55854535844577395, (-19), (-38800164455697451889), (-38800164455697451032), 21, 6534713733818875108⟩⟩
private noncomputable def cpLo_7 : GridCheckpointLo := ⟨6397596, 1150798680796, 264212979712912719292, 1339112823011, 247472833039884981258, 611616611285, 85411941552987742728, 102972437605, 9775025769183757150, 2970241355, 152577817570765992, 54833, 521489171924, 0, 0, ⟨175, 53628296055225259, 53628296055225284, (-24), (-49124114059855484528), (-49124114059855483461), 26, 8367755253272019127⟩⟩
private noncomputable def cpLo_8 : GridCheckpointLo := ⟨7316160, 1336210628726, 309114812652904737992, 1596420532054, 297941089336812935550, 740253133670, 104720645293435202652, 128098945646, 12389879912539428615, 4009336271, 212885970279155496, 154234, 1724465432844, 0, 0, ⟨205, 51349138058297683, 51349138058297714, (-30), (-61581386230021006636), (-61581386230021005317), 32, 10635937721791674891⟩⟩
private noncomputable def cpLo_9 : GridCheckpointLo := ⟨8234085, 1550821575340, 361482164574098055394, 1902648733753, 358566963251299810389, 895500267319, 128308772274516873200, 159174251822, 15680874908863000140, 5384046793, 295196596521017736, 376813, 4821452512100, 0, 0, ⟨240, 49441652061618922, 49441652061618959, (-36), (-74115605024442245184), (-74115605024442243611), 38, 12981066814567047093⟩⟩
private noncomputable def cpLo_10 : GridCheckpointLo := ⟨9151539, 1798392706667, 422346534681569481050, 2267077193596, 431383945819933249458, 1082816191392, 157113187244615136956, 197577452648, 19818400549111136625, 7195637434, 406989138784802208, 869445, 12576080786220, 0, 0, ⟨281, 47250877141604126, 47250877141604171, (-44), (-90914155247751728918), (-90914155247751727002), 46, 16194164102348709028⟩⟩
private noncomputable def cpLo_11 : GridCheckpointLo := ⟨10069841, 2084877592391, 493303829574562351000, 2701350302602, 518953921765814988522, 1309089354266, 192323616334842603236, 245068701831, 25022243681463790340, 9577540706, 558346907879397336, 1843838, 29695694143668, 0, 0, ⟨330, 45826387601421527, 45826387601421578, (-50), (-103574630562566549585), (-103574630562566547410), 52, 18665549715517663344⟩⟩
private noncomputable def cpLo_12 : GridCheckpointLo := ⟨10987601, 2416882502037, 576144971778356080528, 3218016166598, 624086773830516512565, 1581932511679, 235281749932982125076, 303666078752, 31550617628087127940, 12693730859, 762084584718488832, 3716920, 66024753209352, 0, 0, ⟨386, 43808104345424305, 43808104345424366, (-60), (-124792633416006633619), (-124792633416006631014), 62, 22901736399547970128⟩⟩
private noncomputable def cpLo_13 : GridCheckpointLo := ⟨11904601, 2800621399254, 672598766551387343942, 3832405239294, 750231879972131963478, 1910710432822, 287649800886208717444, 375884121294, 39728969982650782145, 16755580867, 1035100160250937992, 7122840, 138305142540824, 0, 0, ⟨453, 41921468099353788, 41921468099353860, (-71), (-148261408403058398916), (-148261408403058395834), 73, 27690513600248980446⟩⟩
private noncomputable def cpLo_14 : GridCheckpointLo := ⟨12820151, 3243433082412, 784712200626846086510, 4562203458123, 901409872290718641102, 2306385878741, 351398393683998820324, 464734551652, 49953665909776838665, 22027929089, 1399137692304566952, 13151647, 277273171927500, 0, 0, ⟨530, 40147092036162757, 40147092036162841, (-83), (-173991991475494572107), (-173991991475494568506), 85, 33042917269393420934⟩⟩
private noncomputable def cpLo_15 : GridCheckpointLo := ⟨13734090, 3756326370716, 915507430598879759434, 5428575396405, 1082464086269717959119, 2782200708580, 428928940320589221884, 573912496349, 62717319898883830530, 28847848007, 1882502789278372920, 23393417, 532058503862424, 0, 0, ⟨621, 38293173975690886, 38293173975690985, (-98), (-206348865419583036189), (-206348865419583031926), 100, 39927066959367219124⟩⟩
private noncomputable def cpLo_16 : GridCheckpointLo := ⟨14648411, 4349278790475, 1067803164216949316386, 6459083052804, 1299703385504239107744, 3355407569220, 523376766603102228636, 708251999790, 78668130578170657290, 37663388608, 2523422494005894888, 40414086, 986519749944652, 0, 0, ⟨727, 36687373374695194, 36687373374695308, (-113), (-238861046158364389698), (-238861046158364384772), 115, 46966523444033906740⟩⟩
private noncomputable def cpLo_17 : GridCheckpointLo := ⟨15562394, 5036349159598, 1245528712173427408742, 7683712754189, 1560104121880068711285, 4045210761918, 638297405740621921592, 873311678997, 98568262695639459305, 49020670926, 3369895370914565496, 68080984, 1775736304371064, 0, 0, ⟨851, 35126681625894068, 35126681625894199, (-130), (-275896476746810394233), (-275896476746810388557), 132, 55132866544483289931⟩⟩
private noncomputable def cpLo_18 : GridCheckpointLo := ⟨16474858, 5831115614643, 1452563805945316120226, 9136719867753, 1871719875421711066764, 4873873471785, 777865322944464770696, 1075680640761, 123336098694572500840, 63594845132, 4482739366728795312, 111988351, 3108298293880948, 0, 0, ⟨996, 33475753146059349, 33475753146059501, (-151), (-321881122681395748799), (-321881122681395742194), 153, 65455698523308112246⟩⟩
private noncomputable def cpLo_19 : GridCheckpointLo := ⟨17385692, 6749632089472, 1693509873583017210042, 10859765535339, 2244390246977143877697, 5868646832984, 947224136738384428944, 1323517843228, 154120600655900364530, 82244578120, 5940777263468200032, 180383133, 5308541651560280, 0, 0, ⟨1166, 31796468914848647, 31796468914848824, (-176), (-376907819643203175808), (-376907819643203168079), 178, 78027855061591096081⟩⟩
private noncomputable def cpLo_20 : GridCheckpointLo := ⟨18295492, 7812895155972, 1974361884516299574764, 12903625616732, 2690169197343632132016, 7062983572290, 1152732673333949842540, 1626961968026, 192364594517465121450, 106065453358, 7846455188069449152, 285297712, 8874385909623864, 0, 0, ⟨1364, 30306490790865274, 30306490790865477, (-202), (-434432856892857131399), (-434432856892857122496), 204, 91400170270779630766⟩⟩
private noncomputable def cpLo_21 : GridCheckpointLo := ⟨19204642, 9045054667564, 2302067575973320668868, 15328399617725, 3223438320681711624252, 8496921136409, 1402077275963207581944, 1998358300018, 239848315624504746770, 136436504652, 10331381761904814912, 443738310, 14547277138259936, 0, 0, ⟨1595, 28745787757953063, 28745787757953298, (-234), (-505604909163154079153), (-505604909163154068807), 236, 108230410798965291253⟩⟩
private noncomputable def cpLo_22 : GridCheckpointLo := ⟨20109235, 10464175112668, 2682071804971881339136, 18190956188490, 3858178054357577669010, 10209784717547, 1703029935685998849300, 2450440880615, 298467710613390751095, 174892327437, 13547519799687623904, 678989907, 23396429792395324, 0, 0, ⟨1864, 27313325862482106, 27313325862482375, (-268), (-581584181962437942637), (-581584181962437930757), 270, 126471508622255912015⟩⟩
private noncomputable def cpLo_23 : GridCheckpointLo := ⟨21006796, 12095811884943, 3121922012206793260770, 21556894946800, 4610601676499417547819, 12247273117271, 2064690586555589300752, 2998199055987, 370479749007082723270, 223288257921, 17682147104363904096, 1022132749, 36921612009244340, 0, 0, ⟨2177, 25808454186069429, 25808454186069740, (-310), (-675931142990304033178), (-675931142990304019384), 312, 149494841738600937998⟩⟩
private noncomputable def cpLo_24 : GridCheckpointLo := ⟨21905902, 13988133279646, 3635446512134688763970, 25550219277427, 5510446341085732267029, 14692250320204, 2503074745902495192092, 3667487613354, 459671507579975010505, 284629974640, 23032979491426110696, 1521583099, 57504465576131728, 0, 0, ⟨2542, 24428113296794509, 24428113296794865, (-355), (-777520358712512757851), (-777520358712512741980), 357, 174665884698465664904⟩⟩
private noncomputable def cpLo_25 : GridCheckpointLo := ⟨22799549, 16164922796229, 4230069469633069342422, 30248312431036, 6577522449971724761502, 17601526036370, 3029922144441802706960, 4478119650006, 569152107578516628770, 361613175797, 29886177895355581992, 2235362271, 88198153501812032, 0, 0, ⟨2965, 22957837014660926, 22957837014661338, (-411), (-904570613047876866219), (-904570613047876847764), 413, 206617968485135020496⟩⟩
private noncomputable def cpLo_26 : GridCheckpointLo := ⟨23687623, 18667408610125, 4918120280807280924478, 35765546491637, 7840477445462516153604, 21058108948762, 3662040065124534255912, 5458100552918, 703249887629533594065, 457926178726, 38631694999063971816, 3244156246, 133373328153947476, 0, 0, ⟨3456, 21766452749300459, 21766452749300928, (-464), (-1025407643142846148398), (-1025407643142846127314), 470, 239775806049613984950⟩⟩
private noncomputable def cpLo_27 : GridCheckpointLo := ⟨23898007, 19315259224991, 5096943260530237037254, 37212346071060, 8173221351200677908240, 21971086937019, 3829979856947562814756, 5719624999920, 739316291841582297905, 484152187550, 41041067420889823272, 3538572571, 146866801282175408, 0, 0, ⟨3584, 21377284642704474, 21377284642704964, (-483), (-1068852728423575767871), (-1068852728423575745818), 491, 252133580041947333412⟩⟩
private noncomputable def cpLo_28 : GridCheckpointLo := ⟨24875978, 22632742141340, 6016675823316694505706, 44731652622802, 9911705786220848666550, 26758366179236, 4716421241482767995996, 7106956535762, 932335693926049223620, 626458296352, 54289306298153242944, 5266109767, 228194633646990668, 17, 25151840, ⟨4242, 20047334407385620, 20047334407386196, (-555), (-1234028512791606772139), (-1234028512791606746098), 577, 303393188162770344619⟩⟩
private noncomputable def cpLo_29 : GridCheckpointLo := ⟨25851124, 26508762663960, 7098826271241639738960, 53714879023432, 12006195077814277549356, 32561229314942, 5802246610645095305996, 8819714220651, 1173976345820898173785, 808450427802, 71587548563985621072, 7750353138, 349994065709326584, 209, 659044704, ⟨5018, 18786471723257083, 18786471723257760, (-636), (-1420850728589981765255), (-1420850728589981734450), 678, 364822722458521927554⟩⟩
private noncomputable def cpLo_30 : GridCheckpointLo := ⟨26709696, 30466988026177, 8211162426044031841238, 63079619774280, 14206746167662597669728, 38695002550219, 6961195321852563792088, 10660956132919, 1437105799372597386250, 1010471340889, 91158101455450662816, 10809503302, 505546694451716008, 1499, 7084281120, ⟨5820, 17761452641068646, 17761452641069428, (-713), (-1599313091997253145931), (-1599313091997253110179), 783, 429880993153038978101⟩⟩

private theorem ok_cpLo_0 : cpLoEq (initCpLo cachedPowerData) cpLo_0 = true := by decide +kernel

end Mac47.Exec3
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec3Lo0.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
private noncomputable def ok_lo00_box : PLift (walkStepCheckLo false false 878501 880 cpLo_0 cpLo_1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo01_box : PLift (walkStepCheckLo true false 1798105 920 cpLo_1 cpLo_2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo02_box : PLift (walkStepCheckLo true false 2718767 920 cpLo_2 cpLo_3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo03_box : PLift (walkStepCheckLo true false 3638480 920 cpLo_3 cpLo_4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo04_box : PLift (walkStepCheckLo true false 4558730 920 cpLo_4 cpLo_5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo05_box : PLift (walkStepCheckLo true false 5478155 920 cpLo_5 cpLo_6 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec3Lo1.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
private noncomputable def ok_lo06_box : PLift (walkStepCheckLo true false 6397596 920 cpLo_6 cpLo_7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo07_box : PLift (walkStepCheckLo true false 7316160 920 cpLo_7 cpLo_8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo08_box : PLift (walkStepCheckLo true false 8234085 920 cpLo_8 cpLo_9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo09_box : PLift (walkStepCheckLo true false 9151539 920 cpLo_9 cpLo_10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo10_box : PLift (walkStepCheckLo true false 10069841 920 cpLo_10 cpLo_11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo11_box : PLift (walkStepCheckLo true false 10987601 920 cpLo_11 cpLo_12 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec3Lo2.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
private noncomputable def ok_lo12_box : PLift (walkStepCheckLo true false 11904601 920 cpLo_12 cpLo_13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo13_box : PLift (walkStepCheckLo true false 12820151 920 cpLo_13 cpLo_14 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo14_box : PLift (walkStepCheckLo true false 13734090 920 cpLo_14 cpLo_15 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo15_box : PLift (walkStepCheckLo true false 14648411 920 cpLo_15 cpLo_16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo16_box : PLift (walkStepCheckLo true false 15562394 920 cpLo_16 cpLo_17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo17_box : PLift (walkStepCheckLo true false 16474858 920 cpLo_17 cpLo_18 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec3Patch.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec2
open Mac47.TileBound Mac47.MobProfile Mac47.RoughMobius Mac47.StreamProfile Finset

-- ---------- Single-point Patch at j = 360819808 (rUp = 20151750, rLo = 20151751) ----------

private noncomputable def cpLo_22a : GridCheckpointLo :=
  ⟨20151751, 10536212787833, 2701428274318138050438, 18337880801354, 3890892321603503433450,
   10298222367569, 1718649898762605592112, 2474003888596, 301544618905679910960,
   176936107602, 13720307372306478912, 692521929, 23917471075806644, 0, 0,
   ⟨1878, 27159356073278183, 27159356073278456, (-272), (-590548655370436477007), (-590548655370436464947), 274, 128643255562490535477⟩⟩

private noncomputable def cpLo_22b : GridCheckpointLo :=
  ⟨20151752, 10536214486179, 2701428730734575983638, 18337884270761, 3890893094249755954359,
   10298224455837, 1718650267683647425496, 2474004440706, 301544691024829197120,
   176936202762, 13720315421469129792, 692521929, 23917471075806644, 0, 0,
   ⟨1878, 27159356073278183, 27159356073278456, (-272), (-590548655370436477007), (-590548655370436464947), 274, 128643255562490535477⟩⟩

-- Exact 1-2 bin slice checks from cachedPowerData (evaluated sequentially as def boxes)
set_option maxHeartbeats 0 in
private noncomputable def ok_sl_l2 : PLift ((cachedPowerData.st2.slice (pos2Lo 20151751) 2).2 = 14254896640816) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_sl_l3 : PLift ((cachedPowerData.st3.slice (pos3Lo 20151751) 2).2 = 29066880778422) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_sl_l4 : PLift ((cachedPowerData.st4.slice (pos4Lo 20151751) 2).2 = 17448104361688) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_sl_l5 : PLift ((cachedPowerData.st5.slice (pos5Lo 20151751) 2).2 = 4629505259210) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_sl_l6 : PLift ((cachedPowerData.st6.slice (pos6Lo 20151751) 1).2 = 95160) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_sl_l7 : PLift ((cachedPowerData.st7.slice (pos7Lo 20151751) 1).2 = 0) := ⟨by decide +kernel⟩

private theorem stream24_two_vals {f : ℕ → ℕ} {st : Stream24} {p raw : ℕ}
    (hv : st.Valid f) (hge : st.baseIdx ≤ p) (hlen : 2 ≤ st.blockBins)
    (hbd : p + 2 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : (st.slice p 2).2 = raw) :
    f p = raw % 2 ^ 24 ∧ f (p + 1) = raw / 2 ^ 24 := by
  have hsp := (Stream24.slice_spec hv hge hlen hbd).2.2.2.2
  rw [hsl] at hsp
  have hlt0 : f p < 2 ^ 24 := hv.2.1 p hge (by omega)
  have hlt1 : f (p + 1) < 2 ^ 24 := hv.2.1 (p + 1) (by omega) (by omega)
  have hw : word (2 ^ 24) 2 (fun i => f (p + i)) = f p + 2 ^ 24 * f (p + 1) := by
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    ring
  rw [hw] at hsp
  rw [hsp]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt0]
  · rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 24), Nat.div_eq_of_lt hlt0, Nat.zero_add]

private theorem stream24_one_val {f : ℕ → ℕ} {st : Stream24} {p raw : ℕ}
    (hv : st.Valid f) (hge : st.baseIdx ≤ p) (hlen : 1 ≤ st.blockBins)
    (hbd : p + 1 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : (st.slice p 1).2 = raw) :
    f p = raw := by
  have hsp := (Stream24.slice_spec hv hge hlen hbd).2.2.2.2
  rw [hsl] at hsp
  have hw : word (2 ^ 24) 1 (fun i => f (p + i)) = f p := by
    simp [word]
  rw [hw] at hsp
  exact hsp.symm

private theorem pq_step2 {f : ℕ → ℕ} {p P Q P' Q' a b : ℕ}
    (hP : P = ∑ i ∈ range p, f i) (hQ : Q = ∑ i ∈ range p, i * f i)
    (ha : f p = a) (hb : f (p + 1) = b)
    (hP' : P' = P + a + b) (hQ' : Q' = Q + p * a + (p + 1) * b) :
    P' = ∑ i ∈ range (p + 2), f i ∧ Q' = ∑ i ∈ range (p + 2), i * f i := by
  constructor
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hP, ha, hb, hP']
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hQ, ha, hb, hQ']

private theorem pq_step1_coarse {g : ℕ → ℕ} {p P Q P' Q' a : ℕ}
    (hP : P = ∑ i ∈ range p, g i) (hQ : Q = ∑ i ∈ range p, (4 * i) * g i)
    (ha : g p = a)
    (hP' : P' = P + a) (hQ' : Q' = Q + (4 * p) * a) :
    P' = ∑ i ∈ range (p + 1), g i ∧ Q' = ∑ i ∈ range (p + 1), (4 * i) * g i := by
  constructor
  · rw [Finset.sum_range_succ, ← hP, ha, hP']
  · rw [Finset.sum_range_succ, ← hQ, ha, hQ']

-- Tight upper bound on exp((360819808 + 1/2) / M) < 1879 * B
private theorem rowAnchor_11011_val :
    Mac47.MicroAnchor.rowAnchor 11011 = 2555058710385513697239534100970025115795977 := by
  decide +kernel

private theorem node_360819808_div_B :
    Mac47.MonotonicityBridge.node 360819808 / B = 1878 := by
  have hbr := Mac47.GridHelpers.expHalfBracketWith_spec Mac47.MicroAnchor.rowAnchor
    (fun r hr => Mac47.MicroAnchor.rowAnchor_bounds hr) (j := 360819808) (by decide)
  have hlo_n : 1878 * B ≤ (Mac47.GridHelpers.expHalfBracketWith Mac47.MicroAnchor.rowAnchor 360819808).1 := by
    decide +kernel
  have hge_1878 : 1878 * B ≤ Mac47.MonotonicityBridge.node 360819808 :=
    le_trans hlo_n (Nat.le_floor hbr.1)
  have hra := Mac47.MicroAnchor.rowAnchor_bounds (r := 11011) (by decide)
  rw [rowAnchor_11011_val] at hra
  have her : Real.exp ((11011 : ℝ) / 354) ≤ (32249374834681 : ℝ) := by
    have hq_pos : (0 : ℝ) < (Q : ℝ) * (1 - ((2 * 11011 : ℕ) : ℝ) / (Q : ℝ)) := by
      norm_num [Q]
    have hmul : Real.exp ((11011 : ℝ) / 354) *
        ((Q : ℝ) * (1 - ((2 * 11011 : ℕ) : ℝ) / (Q : ℝ))) ≤
        ((2555058710385513697239534100970025115795977 : ℕ) : ℝ) := by
      linarith [hra.1]
    have hnum : ((2555058710385513697239534100970025115795977 : ℕ) : ℝ) ≤
        (32249374834681 : ℝ) * ((Q : ℝ) * (1 - ((2 * 11011 : ℕ) : ℝ) / (Q : ℝ))) := by
      norm_num [Q]
    nlinarith
  let u : ℝ := (22721 : ℝ) / (23199744 : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; norm_num [u]
  have hsum4 : ∑ k ∈ range 4, u ^ k / (k.factorial : ℝ) = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hbd := Real.exp_bound (x := u) (n := 4) hu1 (by decide : 0 < 4)
  have heu : Real.exp u ≤ (1000979844 : ℝ) / (1000000000 : ℝ) := by
    rw [hsum4, abs_of_nonneg hu0] at hbd
    have h596 : ((Nat.succ 4 : ℕ) : ℝ) / ((4).factorial * (4 : ℕ) : ℝ) = 5 / 96 := by norm_num [Nat.factorial]
    rw [h596] at hbd
    have h1 := (abs_sub_le_iff.mp hbd).1
    have h2 : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) + u ^ 4 * (5 / 96 : ℝ) ≤ (1000979844 : ℝ) / (1000000000 : ℝ) := by
      norm_num [u]
    linarith
  have hexp_split : Real.exp (((360819808 : ℝ) + 1 / 2) / (M : ℝ)) = Real.exp ((11011 : ℝ) / 354) * Real.exp u := by
    rw [← Real.exp_add]; congr 1; norm_num [M, u]
  have hexp_lt : Real.exp (((360819808 : ℝ) + 1 / 2) / (M : ℝ)) < ((1879 * B : ℕ) : ℝ) := by
    rw [hexp_split]
    have hprod : Real.exp ((11011 : ℝ) / 354) * Real.exp u ≤
        (32249374834681 : ℝ) * ((1000979844 : ℝ) / (1000000000 : ℝ)) :=
      mul_le_mul her heu (Real.exp_pos _).le (by norm_num)
    have hcmp : (32249374834681 : ℝ) * ((1000979844 : ℝ) / (1000000000 : ℝ)) < ((1879 * B : ℕ) : ℝ) := by
      norm_num [B]
    linarith
  have hlt_1879 : Mac47.MonotonicityBridge.node 360819808 < 1879 * B := by
    unfold Mac47.MonotonicityBridge.node
    exact (Nat.floor_lt (Real.exp_pos _).le).mpr hexp_lt
  have hdiv_ge : 1878 ≤ Mac47.MonotonicityBridge.node 360819808 / B := by
    exact (Nat.le_div_iff_mul_le (by decide : 0 < B)).mpr hge_1878
  have hdiv_lt : Mac47.MonotonicityBridge.node 360819808 / B < 1879 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr hlt_1879
  omega

-- Local copies of Part2 private helpers needed for single-point soundness
private theorem logB_bounds56_p :
    ((34 * Mac47.RoundedLog.log2Lo56 : ℕ) : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧
    (Q56 : ℝ) * Real.log (B : ℝ) ≤ ((34 * Mac47.RoundedLog.log2Hi56 : ℕ) : ℝ) := by
  have hB : (B : ℝ) = (2 : ℝ) ^ (34 : ℕ) := by norm_num [B]
  rw [hB, Real.log_pow]
  have h2 := Mac47.RoundedLog.log2_bounds56
  push_cast
  constructor <;> linarith [h2.1, h2.2]

private theorem lg_D_large_eq_p (w B0 n : ℕ) :
    Mac47.LargeGrouped.D (Mac47.LargeGrouped.rough w (ArithmeticFunction.moebius : Mac47.LargeGrouped.AF) *
      Mac47.LargeGrouped.largeFactors (Mac47.LargeGrouped.rough w (ArithmeticFunction.zeta : Mac47.LargeGrouped.AF)) B0) n =
    Mac47.LogSplit.D (Mac47.LogSplit.rough w (ArithmeticFunction.moebius : Mac47.LogSplit.AF) *
      Mac47.LogSplit.largeFactors (Mac47.LogSplit.rough w (ArithmeticFunction.zeta : Mac47.LogSplit.AF)) B0) n := by
  simp only [Mac47.LargeGrouped.D, Mac47.LogSplit.D, ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply]
  congr 1; apply Finset.sum_congr rfl; intro p _
  have hlf : Mac47.LargeGrouped.largeFactors (Mac47.LargeGrouped.rough w (ArithmeticFunction.zeta : Mac47.LargeGrouped.AF)) B0 p.2 =
      Mac47.LogSplit.largeFactors (Mac47.LogSplit.rough w (ArithmeticFunction.zeta : Mac47.LogSplit.AF)) B0 p.2 := by
    change (if B0 < p.2 then (if p.2.Coprime w then (ArithmeticFunction.zeta : Mac47.LargeGrouped.AF) p.2 else 0) else 0) =
      (if p.2.Coprime w then (ArithmeticFunction.zeta : Mac47.LogSplit.AF) p.2 else 0) -
        (if p.2 ≤ B0 then (if p.2.Coprime w then (ArithmeticFunction.zeta : Mac47.LogSplit.AF) p.2 else 0) else 0)
    by_cases h : B0 < p.2
    · have hle : ¬ p.2 ≤ B0 := by omega
      simp [h, hle]
    · have hle : p.2 ≤ B0 := by omega
      simp [h, hle]
  rw [hlf]; rfl

private theorem short_840M_lower_p
    {j : ℕ} (hj_lo : jMin ≤ j) (_hj_hi : j ≤ jMax)
    (hnode_pos : 0 < Mac47.MonotonicityBridge.node j)
    (P1 Q1 P2 Q2 P3 Q3 P4 Q4 P5 Q5 P6 Q6 P7 Q7 P8 Q8 : ℕ)
    (hP1 : P1 = ∑ i ∈ range lenB, fk 1 i) (hQ1 : Q1 = ∑ i ∈ range lenB, i * fk 1 i)
    (hP2 : P2 = ∑ i ∈ range (j - 2 * off + 1), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (j - 2 * off + 1), i * fk 2 i)
    (hP3 : P3 = ∑ i ∈ range (j - 3 * off - 2), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (j - 3 * off - 2), i * fk 3 i)
    (hP4 : P4 = ∑ i ∈ range (j - 4 * off + 1), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (j - 4 * off + 1), i * fk 4 i)
    (hP5 : P5 = ∑ i ∈ range (j - 5 * off - 4), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (j - 5 * off - 4), i * fk 5 i)
    (hP6 : P6 = ∑ i ∈ range ((j - 6 * off) / 4 + 1), gk 6 i)
    (hQ6 : Q6 = ∑ i ∈ range ((j - 6 * off) / 4 + 1), (4 * i) * gk 6 i)
    (hP7 : P7 = ∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), gk 7 i)
    (hQ7 : Q7 = ∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i)
    (hP8 : P8 = ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), gk 8 i)
    (hQ8 : Q8 = ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) :
    let x := Mac47.MonotonicityBridge.node j
    let oddS := (840 * off - 3) * P1 + 840 * Q1 + (840 * off - 3) * P3 + 280 * Q3 +
      (840 * off - 3) * P5 + 168 * Q5 + (840 * off - 3) * P7 + 120 * Q7
    let evenS := 420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
      140 * ((6 * off + 24) * P6 + Q6) + 105 * ((8 * off + 32) * P8 + Q8)
    (oddS : ℝ) - (evenS : ℝ) ≤
      (840 * M : ℝ) * (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ (k + 1)) n) := by
  intro x oddS evenS
  have hlog := Mac47.MonotonicityBridge.node_log_bounds (j := j) (by dsimp [jMin] at *; omega)
  have hwF (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    Mac47.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 1) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_fine hlog.1 hlog.2
  have hwC (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :=
    Mac47.BinTransfer.weighted_power_bounds (B := B) (M := M) (off := off) (s := 4) (k := k) (x := x) (j := j)
      (eps := (1 / 280 : ℝ)) (by decide) (by decide) (by decide) hnode_pos
      (by have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith) binGood_coarse hlog.1 hlog.2
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hsum8 : (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
      ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ (k + 1)) n) =
      (1 / (1 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 1) n) -
      (1 / (2 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 2) n) +
      (1 / (3 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 3) n) -
      (1 / (4 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 4) n) +
      (1 / (5 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 5) n) -
      (1 / (6 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 6) n) +
      (1 / (7 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 7) n) -
      (1 / (8 : ℝ)) * (∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 8) n) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  rw [hsum8]
  have ht1 : (((840 * off - 3) * P1 + 840 * Q1 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (1 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 1) n) := by
    have hle := (hwF 1 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 1 * off + 1 * i + 1 * 1 ≤ j) = range (j - off) := by
      have h1 : (range (j + 1)).filter (fun i => 1 * off + 1 * i + 1 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (off + 1) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, Mac47.Stage3.filter_fine j (off + 1) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hpad : ∑ i ∈ range (j - off), Mac47.BinTransfer.lowWeight M off 1 1 (1 / 280) i * (fk 1 i : ℝ) =
        ∑ i ∈ range lenB, Mac47.BinTransfer.lowWeight M off 1 1 (1 / 280) i * (fk 1 i : ℝ) := by
      have hsub : j - off = lenB + (j - off - lenB) := by dsimp [jMin, off, r0, R, lenB, nRows] at *; omega
      rw [hsub, Finset.sum_range_add]
      have hz : ∑ i ∈ range (j - off - lenB),
          Mac47.BinTransfer.lowWeight M off 1 1 (1 / 280) (lenB + i) * (fk 1 (lenB + i) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [fk_one_zero_ge (by omega)]; simp)
      rw [hz, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 1)) hMpos.le
    rw [hsf, hpad] at hmul; unfold Mac47.BinTransfer.lowWeight at hmul
    have heq := Mac47.Stage3.lowWeight_840M_eq (k := 1) (s := 1) (c := 840) (N := lenB) (by decide) (by decide) (fk 1)
    simp only [Nat.cast_one] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP1, hQ1]; exact hmul
  have ht2 : (840 * M : ℝ) * ((1 / (2 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 2) n) ≤
      ((420 * ((2 * off + 2) * P2 + Q2) : ℕ) : ℝ) := by
    have hle := (hwF 2 (by omega) (by omega)).2
    have hsf := Mac47.Stage3.filter_fine j (2 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 2)) hMpos.le
    rw [hsf] at hmul; unfold Mac47.BinTransfer.highWeight at hmul
    have heq := Mac47.Stage3.highWeight_840M_eq (k := 2) (s := 1) (c := 420) (N := j - 2 * off + 1) (by decide) (by decide) (fk 2)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP2, hQ2]; exact hmul
  have ht3 : (((840 * off - 3) * P3 + 280 * Q3 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (3 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 3) n) := by
    have hle := (hwF 3 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 3 * off + 1 * i + 3 * 1 ≤ j) = range (j - 3 * off - 2) := by
      have h1 : (range (j + 1)).filter (fun i => 3 * off + 1 * i + 3 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (3 * off + 3) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, Mac47.Stage3.filter_fine j (3 * off + 3) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 3)) hMpos.le
    rw [hsf] at hmul; unfold Mac47.BinTransfer.lowWeight at hmul
    have heq := Mac47.Stage3.lowWeight_840M_eq (k := 3) (s := 1) (c := 280) (N := j - 3 * off - 2) (by decide) (by decide) (fk 3)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP3, hQ3]; exact hmul
  have ht4 : (840 * M : ℝ) * ((1 / (4 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 4) n) ≤
      ((210 * ((4 * off + 4) * P4 + Q4) : ℕ) : ℝ) := by
    have hle := (hwF 4 (by omega) (by omega)).2
    have hsf := Mac47.Stage3.filter_fine j (4 * off) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 4)) hMpos.le
    rw [hsf] at hmul; unfold Mac47.BinTransfer.highWeight at hmul
    have heq := Mac47.Stage3.highWeight_840M_eq (k := 4) (s := 1) (c := 210) (N := j - 4 * off + 1) (by decide) (by decide) (fk 4)
    simp only [Nat.cast_ofNat] at heq; rw [heq] at hmul; simp only [Nat.one_mul, Nat.mul_one] at hmul
    rw [hP4, hQ4]; exact hmul
  have ht5 : (((840 * off - 3) * P5 + 168 * Q5 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (5 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 5) n) := by
    have hle := (hwF 5 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 5 * off + 1 * i + 5 * 1 ≤ j) = range (j - 5 * off - 4) := by
      have h1 : (range (j + 1)).filter (fun i => 5 * off + 1 * i + 5 * 1 ≤ j) =
          (range (j + 1)).filter (fun i => (5 * off + 5) + 1 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, Mac47.Stage3.filter_fine j (5 * off + 5) (by dsimp [jMin, off, r0, R] at *; omega)]
      apply congrArg Finset.range; dsimp [jMin, off, r0, R] at *; omega
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 5)) hMpos.le
    rw [hsf] at hmul; unfold Mac47.BinTransfer.lowWeight at hmul
    have heq := Mac47.Stage3.lowWeight_840M_eq (k := 5) (s := 1) (c := 168) (N := j - 5 * off - 4) (by decide) (by decide) (fk 5)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul; simp only [Nat.one_mul] at hmul
    rw [hP5, hQ5]; exact hmul
  have ht6 : (840 * M : ℝ) * ((1 / (6 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 6) n) ≤
      ((140 * ((6 * off + 24) * P6 + Q6) : ℕ) : ℝ) := by
    have hle := (hwC 6 (by omega) (by omega)).2
    have hsf := Mac47.Stage3.filter_coarse_hi j (6 * off) (by decide) (by dsimp [jMin, off, r0, R] at *; omega)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 6)) hMpos.le
    rw [hsf] at hmul; unfold Mac47.BinTransfer.highWeight at hmul
    have heq := Mac47.Stage3.highWeight_840M_eq (k := 6) (s := 4) (c := 140) (N := (j - 6 * off) / 4 + 1) (by decide) (by decide) (gk 6)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 6 * 4 = 24 by decide] at hmul
    rw [hP6, hQ6]; exact hmul
  have ht7 : (((840 * off - 3) * P7 + 120 * Q7 : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((1 / (7 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 7) n) := by
    have hle := (hwC 7 (by omega) (by omega)).1
    have hsf : (range (j + 1)).filter (fun i => 7 * off + 4 * i + 7 * 4 ≤ j) =
        range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) := by
      have h1 : (range (j + 1)).filter (fun i => 7 * off + 4 * i + 7 * 4 ≤ j) =
          (range (j + 1)).filter (fun i => (7 * off + 28) + 4 * i ≤ j) := by congr 1; ext i; omega
      rw [h1, Mac47.Stage3.filter_coarse_lo j (7 * off + 28) (by decide)]
      by_cases hge : 7 * off + 28 ≤ j
      · simp only [hge, ↓reduceIte]; apply congrArg Finset.range; omega
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 7)) hMpos.le
    rw [hsf] at hmul; unfold Mac47.BinTransfer.lowWeight at hmul
    have heq := Mac47.Stage3.lowWeight_840M_eq (k := 7) (s := 4) (c := 120)
      (N := if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) (by decide) (by decide) (gk 7)
    simp only [Nat.cast_ofNat] at heq hmul; rw [heq] at hmul
    rw [hP7, hQ7]; exact hmul
  have ht8 : (840 * M : ℝ) * ((1 / (8 : ℝ)) * ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ 8) n) ≤
      ((105 * ((8 * off + 32) * P8 + Q8) : ℕ) : ℝ) := by
    have hle := (hwC 8 (by omega) (by omega)).2
    have hsf : (range (j + 1)).filter (fun i => 8 * off + 4 * i ≤ j) =
        range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) := by
      rw [Mac47.Stage3.filter_coarse_lo j (8 * off) (by decide)]
      by_cases hge : 8 * off ≤ j
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte, Finset.range_zero]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / 8)) hMpos.le
    rw [hsf] at hmul; unfold Mac47.BinTransfer.highWeight at hmul
    have heq := Mac47.Stage3.highWeight_840M_eq (k := 8) (s := 4) (c := 105)
      (N := if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) (by decide) (by decide) (gk 8)
    simp only [Nat.cast_ofNat] at heq; rw [heq, show 8 * 4 = 32 by decide] at hmul
    rw [hP8, hQ8]; exact hmul
  have hodd_cast : (oddS : ℝ) =
      (((840 * off - 3) * P1 + 840 * Q1 : ℕ) : ℝ) + (((840 * off - 3) * P3 + 280 * Q3 : ℕ) : ℝ) +
      (((840 * off - 3) * P5 + 168 * Q5 : ℕ) : ℝ) + (((840 * off - 3) * P7 + 120 * Q7 : ℕ) : ℝ) := by
    dsimp only [oddS]; push_cast; ring
  have heven_cast : (evenS : ℝ) =
      ((420 * ((2 * off + 2) * P2 + Q2) : ℕ) : ℝ) + ((210 * ((4 * off + 4) * P4 + Q4) : ℕ) : ℝ) +
      ((140 * ((6 * off + 24) * P6 + Q6) : ℕ) : ℝ) + ((105 * ((8 * off + 32) * P8 + Q8) : ℕ) : ℝ) := by
    dsimp only [evenS]; push_cast; ring
  rw [hodd_cast, heven_cast]
  linarith [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

private theorem ok_lo_pt_ineq :
    let x0 := Mac47.GridHelpers.expHalfBracketWith Mac47.MicroAnchor.rowAnchor 360819808
    let mob := cpLo_22b.mob
    let oddS := (840 * off - 3) * Mac47.Exec1.baseData.P1 + 840 * Mac47.Exec1.baseData.Q1 +
      (840 * off - 3) * cpLo_22b.P3 + 280 * cpLo_22b.Q3 +
      (840 * off - 3) * cpLo_22b.P5 + 168 * cpLo_22b.Q5 +
      (840 * off - 3) * cpLo_22b.P7 + 120 * cpLo_22b.Q7
    let evenS := 420 * ((2 * off + 2) * cpLo_22b.P2 + cpLo_22b.Q2) +
      210 * ((4 * off + 4) * cpLo_22b.P4 + cpLo_22b.Q4) +
      140 * ((6 * off + 24) * cpLo_22b.P6 + cpLo_22b.Q6) +
      105 * ((8 * off + 32) * cpLo_22b.P8 + cpLo_22b.Q8)
    let aLo := (tileAffineBoundsLo 360819808 1 x0.1 x0.2 mob.H_lo mob.M_int mob.L_hi mob.A_int mob.AL_lo
      Mac47.Exec1.baseData.wcB (34 * Mac47.RoundedLog.log2Lo56)).1
    aLo ≤ (oddS : ℤ) - (evenS : ℤ) := by
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem cpLo_22a_to_22b (hcpA : cpLo_22a.Valid) :
    cpLo_22b.Valid ∧ psiGridIneqLo 20151751 := by
  have hpd := cachedPowerData_valid
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hst2, hb2, hbb2, hl2, hst3, hb3, hbb3, hl3, hst4, hb4, hbb4, hl4,
    hst5, hb5, hbb5, hl5, hst6, hb6, hbb6, hl6, hst7, hb7, hbb7, hl7, _⟩ := hpd
  obtain ⟨-, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8, hmob⟩ := hcpA
  have hv2 := stream24_two_vals hst2 (by rw [hb2]; decide) (by rw [hbb2]; decide) (by rw [hb2, hbb2, hl2]; decide) ok_sl_l2.down
  have hv3 := stream24_two_vals hst3 (by rw [hb3]; decide) (by rw [hbb3]; decide) (by rw [hb3, hbb3, hl3]; decide) ok_sl_l3.down
  have hv4 := stream24_two_vals hst4 (by rw [hb4]; decide) (by rw [hbb4]; decide) (by rw [hb4, hbb4, hl4]; decide) ok_sl_l4.down
  have hv5 := stream24_two_vals hst5 (by rw [hb5]; decide) (by rw [hbb5]; decide) (by rw [hb5, hbb5, hl5]; decide) ok_sl_l5.down
  have hv6 := stream24_one_val hst6 (by rw [hb6]; decide) (by rw [hbb6]; decide) (by rw [hb6, hbb6, hl6]; decide) ok_sl_l6.down
  have hv7 := stream24_one_val hst7 (by rw [hb7]; decide) (by rw [hbb7]; decide) (by rw [hb7, hbb7, hl7]; decide) ok_sl_l7.down
  have h2' := pq_step2 hP2 hQ2 hv2.1 hv2.2 (P' := cpLo_22b.P2) (Q' := cpLo_22b.Q2) (by decide) (by decide)
  have h3' := pq_step2 hP3 hQ3 hv3.1 hv3.2 (P' := cpLo_22b.P3) (Q' := cpLo_22b.Q3) (by decide) (by decide)
  have h4' := pq_step2 hP4 hQ4 hv4.1 hv4.2 (P' := cpLo_22b.P4) (Q' := cpLo_22b.Q4) (by decide) (by decide)
  have h5' := pq_step2 hP5 hQ5 hv5.1 hv5.2 (P' := cpLo_22b.P5) (Q' := cpLo_22b.Q5) (by decide) (by decide)
  have h6' := pq_step1_coarse hP6 hQ6 hv6 (P' := cpLo_22b.P6) (Q' := cpLo_22b.Q6) (by decide) (by decide)
  have h7' := pq_step1_coarse hP7 hQ7 hv7 (P' := cpLo_22b.P7) (Q' := cpLo_22b.Q7) (by decide) (by decide)
  have hvalidB : cpLo_22b.Valid := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmob⟩
    · simpa only [show pos2Lo cpLo_22b.r = pos2Lo cpLo_22a.r + 2 by decide] using h2'.1
    · simpa only [show pos2Lo cpLo_22b.r = pos2Lo cpLo_22a.r + 2 by decide] using h2'.2
    · simpa only [show pos3Lo cpLo_22b.r = pos3Lo cpLo_22a.r + 2 by decide] using h3'.1
    · simpa only [show pos3Lo cpLo_22b.r = pos3Lo cpLo_22a.r + 2 by decide] using h3'.2
    · simpa only [show pos4Lo cpLo_22b.r = pos4Lo cpLo_22a.r + 2 by decide] using h4'.1
    · simpa only [show pos4Lo cpLo_22b.r = pos4Lo cpLo_22a.r + 2 by decide] using h4'.2
    · simpa only [show pos5Lo cpLo_22b.r = pos5Lo cpLo_22a.r + 2 by decide] using h5'.1
    · simpa only [show pos5Lo cpLo_22b.r = pos5Lo cpLo_22a.r + 2 by decide] using h5'.2
    · simpa only [show pos6Lo cpLo_22b.r = pos6Lo cpLo_22a.r + 1 by decide] using h6'.1
    · simpa only [show pos6Lo cpLo_22b.r = pos6Lo cpLo_22a.r + 1 by decide] using h6'.2
    · simpa only [show pos7Lo cpLo_22b.r = pos7Lo cpLo_22a.r + 1 by decide] using h7'.1
    · simpa only [show pos7Lo cpLo_22b.r = pos7Lo cpLo_22a.r + 1 by decide] using h7'.2
    · rw [show pos8Lo cpLo_22b.r = 0 by decide]; simp [cpLo_22b]
    · rw [show pos8Lo cpLo_22b.r = 0 by decide]; simp [cpLo_22b]
  refine ⟨hvalidB, ?_⟩
  unfold psiGridIneqLo
  have hj_eq : jMin + 2 * 20151751 = 360819808 := by decide
  rw [hj_eq]
  let j0 : ℕ := 360819808
  let x := Mac47.MonotonicityBridge.node j0
  let xNext := Mac47.MonotonicityBridge.node (j0 + 2)
  let x0 := Mac47.GridHelpers.expHalfBracketWith Mac47.MicroAnchor.rowAnchor j0
  have hx0_br := Mac47.GridHelpers.expHalfBracketWith_spec Mac47.MicroAnchor.rowAnchor
    (fun r' hr' => Mac47.MicroAnchor.rowAnchor_bounds hr') (j := j0) (by decide)
  have hnode_ge_B : B ≤ x := by
    have h1 : B ≤ x0.1 := by decide +kernel
    exact le_trans h1 (Nat.le_floor hx0_br.1)
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide) hnode_ge_B
  have hnext_ge : x ≤ xNext := Mac47.MonotonicityBridge.node_mono (by decide)
  have hnext_gt1 : 1 < xNext := lt_of_lt_of_le (by decide) (le_trans hnode_ge_B hnext_ge)
  have hx_div : x / B ≤ Dmax := by rw [node_360819808_div_B]; decide
  have hx_lt_max : x < (Dmax + 1) * B := by
    have h1 : x / B < Dmax + 1 := by rw [node_360819808_div_B]; decide
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mp h1
  have hx_lt_53 : x < 53 ^ 9 := lt_trans hx_lt_max (by decide)
  have hx_lt_B2 : x < (B + 1) * (B + 1) := lt_trans hx_lt_max (by decide)
  have hbd_c := Mac47.Exec1.baseData_valid
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  obtain ⟨-, hB_P2, hB_Q2, hB_P3, hB_Q3, hB_P4, hB_Q4, hB_P5, hB_Q5, hB_P6, hB_Q6, hB_P7, hB_Q7, hB_P8, hB_Q8, hB_mob⟩ := hvalidB
  have hshort := short_840M_lower_p (j := j0) (by decide) (by decide) hx_pos
    Mac47.Exec1.baseData.P1 Mac47.Exec1.baseData.Q1 cpLo_22b.P2 cpLo_22b.Q2 cpLo_22b.P3 cpLo_22b.Q3
    cpLo_22b.P4 cpLo_22b.Q4 cpLo_22b.P5 cpLo_22b.Q5 cpLo_22b.P6 cpLo_22b.Q6
    cpLo_22b.P7 cpLo_22b.Q7 cpLo_22b.P8 cpLo_22b.Q8
    hbdP1 hbdQ1
    (by simpa only [show j0 - 2 * off + 1 = pos2Lo cpLo_22b.r by decide] using hB_P2)
    (by simpa only [show j0 - 2 * off + 1 = pos2Lo cpLo_22b.r by decide] using hB_Q2)
    (by simpa only [show j0 - 3 * off - 2 = pos3Lo cpLo_22b.r by decide] using hB_P3)
    (by simpa only [show j0 - 3 * off - 2 = pos3Lo cpLo_22b.r by decide] using hB_Q3)
    (by simpa only [show j0 - 4 * off + 1 = pos4Lo cpLo_22b.r by decide] using hB_P4)
    (by simpa only [show j0 - 4 * off + 1 = pos4Lo cpLo_22b.r by decide] using hB_Q4)
    (by simpa only [show j0 - 5 * off - 4 = pos5Lo cpLo_22b.r by decide] using hB_P5)
    (by simpa only [show j0 - 5 * off - 4 = pos5Lo cpLo_22b.r by decide] using hB_Q5)
    (by simpa only [show (j0 - 6 * off) / 4 + 1 = pos6Lo cpLo_22b.r by decide] using hB_P6)
    (by simpa only [show (j0 - 6 * off) / 4 + 1 = pos6Lo cpLo_22b.r by decide] using hB_Q6)
    (by simpa only [show (if 7 * off + 28 ≤ j0 then (j0 - 7 * off - 28) / 4 + 1 else 0) = pos7Lo cpLo_22b.r by decide] using hB_P7)
    (by simpa only [show (if 7 * off + 28 ≤ j0 then (j0 - 7 * off - 28) / 4 + 1 else 0) = pos7Lo cpLo_22b.r by decide] using hB_Q7)
    (by simpa only [show (if 8 * off ≤ j0 then (j0 - 8 * off) / 4 + 1 else 0) = pos8Lo cpLo_22b.r by decide] using hB_P8)
    (by simpa only [show (if 8 * off ≤ j0 then (j0 - 8 * off) / 4 + 1 else 0) = pos8Lo cpLo_22b.r by decide] using hB_Q8)
  dsimp only at hshort
  have hpsi_split := Mac47.LogSplit.psi_nat_eq_rough_add_smooth x
  have hsmooth_nn : 0 ≤ ∑ n ∈ (range (x + 1)).filter (fun n => ¬ n.Coprime wheel), (ArithmeticFunction.vonMangoldt n : ℝ) :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  obtain ⟨V, hV, hsplit⟩ := Mac47.LogSplit.rough_vonMangoldt_split wheel B (by decide)
  have hrough_eq : (∑ n ∈ range (x + 1), Mac47.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
      (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ (k + 1)) n) +
      (∑ n ∈ range (x + 1), Mac47.LogSplit.D (Mac47.LogSplit.rough wheel (ArithmeticFunction.moebius : Mac47.LogSplit.AF) *
        Mac47.LogSplit.largeFactors (Mac47.LogSplit.rough wheel (ArithmeticFunction.zeta : Mac47.LogSplit.AF)) B) n) := by
    have h1 : (∑ n ∈ range (x + 1), Mac47.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ range (x + 1), ((Mac47.LogSplit.D (Mac47.LogSplit.shortFactors (Mac47.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n +
          Mac47.LogSplit.D (Mac47.LogSplit.rough wheel ArithmeticFunction.moebius *
            Mac47.LogSplit.largeFactors (Mac47.LogSplit.rough wheel ArithmeticFunction.zeta) B) n) :=
      Finset.sum_congr rfl (fun n hn => hsplit n (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_B2))
    rw [h1, Finset.sum_add_distrib]; congr 1
    have h2 : (∑ n ∈ range (x + 1), (Mac47.LogSplit.D (Mac47.LogSplit.shortFactors (Mac47.LogSplit.rough wheel ArithmeticFunction.zeta) B) * V) n) =
        ∑ n ∈ range (x + 1), ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (Mac47.LogSplit.atoms B ^ (k + 1)) n :=
      Finset.sum_congr rfl (fun n hn => Mac47.LogSplit.short_expansion B (by decide) V hV n
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_lt_53))
    rw [h2, Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  have hlarge := Mac47.LargeGrouped.large_bound_lower roughMu
    (fun d hd => roughMu_eq hd)
    Mac47.WheelLift.wheel47_error
    (fun c b u0 ρ E L0 hb hu0 hl h => Mac47.LogAbel.weighted c hb hu0 hl h)
    hnode_ge_B hx_div
  have hD_eq : x / B = cpLo_22b.mob.D := node_360819808_div_B
  rw [hD_eq] at hlarge
  have hcur_ge : Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) - 1 ≤ (x : ℝ) := by
    have h1 : Real.exp ((((j0 + 2 * 0 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) - 1 < (x : ℝ) := Nat.sub_one_lt_floor _
    rw [add_div] at h1; exact h1.le
  have hcur_le : (x : ℝ) ≤ Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) := by
    have h1 : (x : ℝ) ≤ Real.exp ((((j0 + 2 * 0 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    rwa [add_div] at h1
  have hnext_le : (xNext : ℝ) ≤ Real.exp (((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ)) := by
    have h1 : (xNext : ℝ) ≤ Real.exp ((((j0 + 2 * 0 + 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have heq : (((j0 + 2 * 0 + 2 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
        ((j0 + 2 * 0 : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ) := by push_cast; ring
    rwa [heq] at h1
  have hlog_cur_ge := (Mac47.MonotonicityBridge.node_log_bounds (j := j0 + 2 * 0) (by decide)).1
  have hlogB_div : ((34 * Mac47.RoundedLog.log2Lo56 : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [div_le_iff₀ (by norm_num [Q56])]; linarith [logB_bounds56_p.1]
  have hH_ubR : (cpLo_22b.mob.H_lo : ℝ) / (Q56 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by norm_num [Q56])]; norm_num [cpLo_22b, Q56]
  obtain ⟨-, hHlo, _, hM_v, _, hLhi, hA_v, hAL_v⟩ := hB_mob
  have haff := tileAffineBoundsLo_spec
    (j0 := j0) (K := 1) (X0_lo := x0.1) (X0_hi := x0.2)
    (H_lo := cpLo_22b.mob.H_lo) (M_int := cpLo_22b.mob.M_int) (L_hi := cpLo_22b.mob.L_hi)
    (A_int := cpLo_22b.mob.A_int) (AL_lo := cpLo_22b.mob.AL_lo)
    (wcB := Mac47.Wheel17.wheelCount wheel (B : ℝ)) (logBLo56 := 34 * Mac47.RoundedLog.log2Lo56)
    (H_r := H_real roughMu cpLo_22b.mob.D) (M_r := M_real roughMu cpLo_22b.mob.D)
    (L_r := L_real roughMu cpLo_22b.mob.D) (A_r := A_real roughMu cpLo_22b.mob.D)
    (AL_r := AL_real roughMu cpLo_22b.mob.D)
    (by decide) (by decide) (by decide) (by decide) hx0_br.1 hx0_br.2
    hHlo hH_ubR hM_v hLhi hA_v hAL_v hlogB_div
    0 (by decide) hcur_ge hcur_le hx_pos hlog_cur_ge hnext_gt1 hnext_le
  simp only [Nat.cast_zero, mul_zero, add_zero] at haff
  have hswar : ((tileAffineBoundsLo j0 1 x0.1 x0.2 cpLo_22b.mob.H_lo cpLo_22b.mob.M_int cpLo_22b.mob.L_hi
        cpLo_22b.mob.A_int cpLo_22b.mob.AL_lo (Mac47.Wheel17.wheelCount wheel (B : ℝ))
        (34 * Mac47.RoundedLog.log2Lo56)).1 : ℝ) ≤
      (((840 * off - 3) * Mac47.Exec1.baseData.P1 + 840 * Mac47.Exec1.baseData.Q1 +
      (840 * off - 3) * cpLo_22b.P3 + 280 * cpLo_22b.Q3 +
      (840 * off - 3) * cpLo_22b.P5 + 168 * cpLo_22b.Q5 +
      (840 * off - 3) * cpLo_22b.P7 + 120 * cpLo_22b.Q7 : ℕ) : ℝ) -
      ((420 * ((2 * off + 2) * cpLo_22b.P2 + cpLo_22b.Q2) +
      210 * ((4 * off + 4) * cpLo_22b.P4 + cpLo_22b.Q4) +
      140 * ((6 * off + 24) * cpLo_22b.P6 + cpLo_22b.Q6) +
      105 * ((8 * off + 32) * cpLo_22b.P8 + cpLo_22b.Q8) : ℕ) : ℝ) := by
    rw [← hbdWcB]
    have h := ok_lo_pt_ineq
    exact_mod_cast h
  have hMpos : (0 : ℝ) < (840 * M : ℝ) := by norm_num [M]
  have hcomb : (840 * M : ℝ) * ((xNext : ℝ) - (2964e-9 : ℝ) * (xNext : ℝ)) ≤
      (840 * M : ℝ) * Chebyshev.psi (x : ℝ) := by
    have hlarge' : alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu cpLo_22b.mob.D
        + alpha47 * (B : ℝ) * M_real roughMu cpLo_22b.mob.D
        - (Mac47.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu cpLo_22b.mob.D
        - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu cpLo_22b.mob.D - AL_real roughMu cpLo_22b.mob.D) ≤
        ∑ n ∈ range (x + 1), Mac47.LogSplit.D (Mac47.LogSplit.rough wheel (ArithmeticFunction.moebius : Mac47.LogSplit.AF) *
          Mac47.LogSplit.largeFactors (Mac47.LogSplit.rough wheel (ArithmeticFunction.zeta : Mac47.LogSplit.AF)) B) n := by
      have hwc : Mac47.LargeGrouped.wheelCount wheel (B : ℝ) = Mac47.Wheel17.wheelCount wheel (B : ℝ) := rfl
      rw [hwc] at hlarge
      have hsum_d : (∑ n ∈ range (x + 1), Mac47.LargeGrouped.D (Mac47.LargeGrouped.rough wheel (ArithmeticFunction.moebius : Mac47.LargeGrouped.AF) *
          Mac47.LargeGrouped.largeFactors (Mac47.LargeGrouped.rough wheel (ArithmeticFunction.zeta : Mac47.LargeGrouped.AF)) B) n) =
        ∑ n ∈ range (x + 1), Mac47.LogSplit.D (Mac47.LogSplit.rough wheel (ArithmeticFunction.moebius : Mac47.LogSplit.AF) *
          Mac47.LogSplit.largeFactors (Mac47.LogSplit.rough wheel (ArithmeticFunction.zeta : Mac47.LogSplit.AF)) B) n :=
        Finset.sum_congr rfl (fun n _ => lg_D_large_eq_p wheel B n)
      rwa [hsum_d] at hlarge
    have hpsi_ge :
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
          ∑ n ∈ range (x + 1), Real.log n * (Mac47.LogSplit.atoms B ^ (k + 1)) n) +
        (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu cpLo_22b.mob.D
          + alpha47 * (B : ℝ) * M_real roughMu cpLo_22b.mob.D
          - (Mac47.Wheel17.wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu cpLo_22b.mob.D
          - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu cpLo_22b.mob.D - AL_real roughMu cpLo_22b.mob.D)) ≤
        Chebyshev.psi (x : ℝ) := by
      linarith [hpsi_split, hsmooth_nn, hrough_eq, hlarge']
    have hmul := mul_le_mul_of_nonneg_left hpsi_ge hMpos.le
    linarith [hmul, hshort, hswar, haff]
  exact le_of_mul_le_mul_left hcomb hMpos

end Mac47.Exec3
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec3Lo3.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
private noncomputable def ok_lo18_box : PLift (walkStepCheckLo true false 17385692 920 cpLo_18 cpLo_19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo19_box : PLift (walkStepCheckLo true false 18295492 920 cpLo_19 cpLo_20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo20_box : PLift (walkStepCheckLo true false 19204642 920 cpLo_20 cpLo_21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo21_box : PLift (walkStepCheckLo true false 20109235 920 cpLo_21 cpLo_22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo22a_box : PLift (walkStepCheckLo true false 20151751 100 cpLo_22 cpLo_22a = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo22b_box : PLift (walkStepCheckLo true false 21006796 920 cpLo_22b cpLo_23 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo23_box : PLift (walkStepCheckLo true false 21905902 920 cpLo_23 cpLo_24 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec3Lo4.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
private noncomputable def ok_lo24_box : PLift (walkStepCheckLo true false 22799549 920 cpLo_24 cpLo_25 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo25_box : PLift (walkStepCheckLo true false 23687623 920 cpLo_25 cpLo_26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo26_box : PLift (walkStepCheckLo true false 23898007 238 cpLo_26 cpLo_27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo27_box : PLift (walkStepCheckLo true true 24875978 1020 cpLo_27 cpLo_28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo28_box : PLift (walkStepCheckLo true true 25851124 1020 cpLo_28 cpLo_29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def ok_lo29_box : PLift (walkStepCheckLo true true 26709696 917 cpLo_29 cpLo_30 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end

end

section

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
private theorem all_grid_lo : ∀ r, r < nGrid - 1 →
    (Mac47.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) -
      (2964e-9 : ℝ) * (Mac47.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) ≤
    Chebyshev.psi (Mac47.MonotonicityBridge.node (jMin + 2 * r) : ℝ) := by
  have h0 : cpLo_0.Valid := by have hi := initCpLo_valid cachedPowerData_valid; rwa [cpLoEq_eq ok_cpLo_0] at hi
  have hl00 := walkStepCheckLo_sound (by decide) h0 (by decide) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) ok_lo00_box.down
  have hl01 := walkStepCheckLo_sound (by decide) hl00.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo01_box.down
  have hl02 := walkStepCheckLo_sound (by decide) hl01.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo02_box.down
  have hl03 := walkStepCheckLo_sound (by decide) hl02.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo03_box.down
  have hl04 := walkStepCheckLo_sound (by decide) hl03.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo04_box.down
  have hl05 := walkStepCheckLo_sound (by decide) hl04.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo05_box.down
  have hl06 := walkStepCheckLo_sound (by decide) hl05.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo06_box.down
  have hl07 := walkStepCheckLo_sound (by decide) hl06.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo07_box.down
  have hl08 := walkStepCheckLo_sound (by decide) hl07.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo08_box.down
  have hl09 := walkStepCheckLo_sound (by decide) hl08.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo09_box.down
  have hl10 := walkStepCheckLo_sound (by decide) hl09.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo10_box.down
  have hl11 := walkStepCheckLo_sound (by decide) hl10.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo11_box.down
  have hl12 := walkStepCheckLo_sound (by decide) hl11.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo12_box.down
  have hl13 := walkStepCheckLo_sound (by decide) hl12.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo13_box.down
  have hl14 := walkStepCheckLo_sound (by decide) hl13.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo14_box.down
  have hl15 := walkStepCheckLo_sound (by decide) hl14.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo15_box.down
  have hl16 := walkStepCheckLo_sound (by decide) hl15.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo16_box.down
  have hl17 := walkStepCheckLo_sound (by decide) hl16.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo17_box.down
  have hl18 := walkStepCheckLo_sound (by decide) hl17.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo18_box.down
  have hl19 := walkStepCheckLo_sound (by decide) hl18.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo19_box.down
  have hl20 := walkStepCheckLo_sound (by decide) hl19.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo20_box.down
  have hl21 := walkStepCheckLo_sound (by decide) hl20.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo21_box.down
  have hl22a := walkStepCheckLo_sound (by decide) hl21.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo22a_box.down
  have hp22 := cpLo_22a_to_22b hl22a.1
  have hl22b := walkStepCheckLo_sound (by decide) hp22.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo22b_box.down
  have hl23 := walkStepCheckLo_sound (by decide) hl22b.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo23_box.down
  have hl24 := walkStepCheckLo_sound (by decide) hl23.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo24_box.down
  have hl25 := walkStepCheckLo_sound (by decide) hl24.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo25_box.down
  have hl26 := walkStepCheckLo_sound (by decide) hl25.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo26_box.down
  have hl27 := walkStepCheckLo_sound (by decide) hl26.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo27_box.down
  have hl28 := walkStepCheckLo_sound (by decide) hl27.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo28_box.down
  have hl29 := walkStepCheckLo_sound (by decide) hl28.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo29_box.down
  intro r hrN
  by_cases h_00 : r < 878501
  · exact hl00.2 r (by dsimp [cpLo_0]; omega) h_00
  by_cases h_01 : r < 1798105
  · exact hl01.2 r (by dsimp [cpLo_1]; omega) h_01
  by_cases h_02 : r < 2718767
  · exact hl02.2 r (by dsimp [cpLo_2]; omega) h_02
  by_cases h_03 : r < 3638480
  · exact hl03.2 r (by dsimp [cpLo_3]; omega) h_03
  by_cases h_04 : r < 4558730
  · exact hl04.2 r (by dsimp [cpLo_4]; omega) h_04
  by_cases h_05 : r < 5478155
  · exact hl05.2 r (by dsimp [cpLo_5]; omega) h_05
  by_cases h_06 : r < 6397596
  · exact hl06.2 r (by dsimp [cpLo_6]; omega) h_06
  by_cases h_07 : r < 7316160
  · exact hl07.2 r (by dsimp [cpLo_7]; omega) h_07
  by_cases h_08 : r < 8234085
  · exact hl08.2 r (by dsimp [cpLo_8]; omega) h_08
  by_cases h_09 : r < 9151539
  · exact hl09.2 r (by dsimp [cpLo_9]; omega) h_09
  by_cases h_10 : r < 10069841
  · exact hl10.2 r (by dsimp [cpLo_10]; omega) h_10
  by_cases h_11 : r < 10987601
  · exact hl11.2 r (by dsimp [cpLo_11]; omega) h_11
  by_cases h_12 : r < 11904601
  · exact hl12.2 r (by dsimp [cpLo_12]; omega) h_12
  by_cases h_13 : r < 12820151
  · exact hl13.2 r (by dsimp [cpLo_13]; omega) h_13
  by_cases h_14 : r < 13734090
  · exact hl14.2 r (by dsimp [cpLo_14]; omega) h_14
  by_cases h_15 : r < 14648411
  · exact hl15.2 r (by dsimp [cpLo_15]; omega) h_15
  by_cases h_16 : r < 15562394
  · exact hl16.2 r (by dsimp [cpLo_16]; omega) h_16
  by_cases h_17 : r < 16474858
  · exact hl17.2 r (by dsimp [cpLo_17]; omega) h_17
  by_cases h_18 : r < 17385692
  · exact hl18.2 r (by dsimp [cpLo_18]; omega) h_18
  by_cases h_19 : r < 18295492
  · exact hl19.2 r (by dsimp [cpLo_19]; omega) h_19
  by_cases h_20 : r < 19204642
  · exact hl20.2 r (by dsimp [cpLo_20]; omega) h_20
  by_cases h_21 : r < 20109235
  · exact hl21.2 r (by dsimp [cpLo_21]; omega) h_21
  by_cases h_22 : r < 21006796
  · by_cases h_22a : r < 20151751
    · exact hl22a.2 r (by dsimp [cpLo_22]; omega) h_22a
    · by_cases h_22eq : r = 20151751
      · subst h_22eq; exact hp22.2
      · exact hl22b.2 r (by dsimp [cpLo_22b]; omega) h_22
  by_cases h_23 : r < 21905902
  · exact hl23.2 r (by dsimp [cpLo_23]; omega) h_23
  by_cases h_24 : r < 22799549
  · exact hl24.2 r (by dsimp [cpLo_24]; omega) h_24
  by_cases h_25 : r < 23687623
  · exact hl25.2 r (by dsimp [cpLo_25]; omega) h_25
  by_cases h_26 : r < 23898007
  · exact hl26.2 r (by dsimp [cpLo_26]; omega) h_26
  by_cases h_27 : r < 24875978
  · exact hl27.2 r (by dsimp [cpLo_27]; omega) h_27
  by_cases h_28 : r < 25851124
  · exact hl28.2 r (by dsimp [cpLo_28]; omega) h_28
  exact hl29.2 r (by dsimp [cpLo_29]; omega) (by dsimp [nGrid, jMax, jMin] at hrN; omega)

private theorem psi_lower_12_14 : ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 10 ^ 14 →
    (n : ℝ) - Chebyshev.psi (n : ℝ) ≤ (2964e-9 : ℝ) * (n : ℝ) :=
  Mac47.MonotonicityBridge.psi_lower_of_grid hnode_min hnode_max all_grid_lo

end Mac47.Exec3
end

section

namespace Mac47.TailTransfer

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)

private noncomputable def primeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

private lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := hx₀.trans hx
  rw [← Real.rpow_le_rpow_iff hq (Real.rpow_nonneg hx0 _) hb',
    ← Real.rpow_mul hx0, div_mul_cancel₀ _ hb'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ hx₀ hx a)

private lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma schoenfeld_psi_large {t : ℝ} (ht : 30000 ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
  (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis t ht).le

-- ============================================================
-- 2. Laplace transform bound on zero integral x1 and signed tail
-- ============================================================

section LaplaceTail

open Complex
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux (K m x1 gker)
private noncomputable abbrev tker := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker

private noncomputable def lapDensity (L t : ℝ) : ℝ :=
  (1 + t) * Real.exp (-(L * t))

private lemma lap_shifted_norm (z : ℂ) (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  have h : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith only [mul_nonneg hz ht, sq_nonneg t]
  nlinarith only [h, norm_nonneg z, norm_nonneg (z + (t : ℂ))]

private lemma lap_moments {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(L * t))) = 1 / L ∧
      (∫ t : ℝ in Ioi 0, t * Real.exp (-(L * t))) = (1 / L) ^ 2 := by
  constructor
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hL
    simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] using h
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
    norm_num [Real.Gamma_add_one] at h ⊢
    exact h

private lemma lap_total {L : ℝ} (hL : 0 < L) :
    IntegrableOn (lapDensity L) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, lapDensity L t) = 1 / L + 1 / L ^ 2 := by
  obtain ⟨h₀, h₁⟩ := lap_moments hL
  have i₀ : IntegrableOn (fun t : ℝ => Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₀] at h
    exact (by positivity : (0 : ℝ) < 1 / L).ne' h
  have i₁ : IntegrableOn (fun t : ℝ => t * Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₁] at h
    exact (by positivity : (0 : ℝ) < (1 / L) ^ 2).ne' h
  have heq : lapDensity L =
      (fun t : ℝ => Real.exp (-(L * t))) + (fun t : ℝ => t * Real.exp (-(L * t))) := by
    funext t
    simp [lapDensity, add_mul]
  rw [heq]
  refine ⟨i₀.add i₁, ?_⟩
  change (∫ t : ℝ in Ioi 0, Real.exp (-(L * t)) + t * Real.exp (-(L * t))) = _
  rw [integral_add i₀ i₁, h₀, h₁]
  ring

private lemma lap_original_bound {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : 0 < z.re) :
    ‖∫ u : ℝ in Ioi 0, Complex.exp (-z * u) * ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)‖ ≤
      (1 / L + 1 / L ^ 2) / ‖z‖ := by
  let F : ℝ → ℝ → ℂ := fun u t => (lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)
  have hsplit : ∀ u t : ℝ,
      F u t = Complex.exp (-z * u) * (lapDensity (L + u) t : ℂ) := by
    intro u t
    dsimp only [F, lapDensity]
    rw [show -(z + (t : ℂ)) * (u : ℂ) = (-z) * (u : ℂ) + (((-(u * t) : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show -((L + u) * t) = -(L * t) + -(u * t) by ring, Real.exp_add]
    push_cast
    ring
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact ⟨hu, ht⟩
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    have i₀ := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    have i₁ := (lap_total hL).1
    apply (i₀.mul_prod i₁).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp only [Function.uncurry, F, lapDensity]
      fun_prop
    · filter_upwards [hmem] with p hp
      obtain ⟨u, t⟩ := p
      obtain ⟨hu, ht⟩ := hp
      change 0 < u at hu
      change 0 < t at ht
      have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
      change ‖(lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)‖ ≤
        Real.exp (-z.re * u) * lapDensity L t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
        Complex.norm_exp, mul_comm (lapDensity L t)]
      apply mul_le_mul_of_nonneg_right _ hpos
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg ht.le hu.le]
  have heq : (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
        ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)) =
      ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
    calc (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
            ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ))
        = ∫ u : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, F u t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          have hp : 0 < L + u := add_pos hL hu
          simp_rw [hsplit]
          rw [integral_const_mul, integral_complex_ofReal, (lap_total hp).2]
      _ = ∫ t : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, F u t := integral_integral_swap hFint
      _ = ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have hr : (-(z + (t : ℂ))).re < 0 := by
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
            exact neg_neg_of_pos (add_pos hz ht)
          dsimp only [F]
          rw [integral_const_mul, integral_exp_mul_complex_Ioi hr]
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            div_eq_mul_inv, inv_neg, neg_one_mul, neg_neg]
  rw [heq]
  obtain ⟨hI, hval⟩ := lap_total hL
  have hzne : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  calc ‖∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ))‖
      ≤ ∫ t : ℝ in Ioi 0, lapDensity L t / ‖z‖ := by
        apply norm_integral_le_of_norm_le (hI.div_const _)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact div_le_div_of_nonneg_left hpos hzn (lap_shifted_norm z hz.le (le_of_lt ht))
    _ = (1 / L + 1 / L ^ 2) / ‖z‖ := by rw [integral_div, hval]

private lemma x1_eq_laplace {y : ℝ} (hy : 1 < y) (ρ : ℂ) :
    x1 y ρ = (Complex.exp ((ρ - 1) * (Real.log y : ℂ)) / ρ) *
      ∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
        ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ) := by
  let L := Real.log y
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < L := Real.log_pos hy
  have himg : (fun u : ℝ => Real.exp (L + u)) '' Ioi 0 = Ioi y := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      change y < Real.exp (L + u)
      calc y = Real.exp L := (Real.exp_log hy0).symm
        _ < Real.exp (L + u) := Real.exp_lt_exp.mpr (lt_add_of_pos_right L hu)
    · intro ht
      have ht0 : 0 < t := hy0.trans ht
      refine ⟨Real.log t - L, sub_pos.mpr (Real.log_lt_log hy0 ht), ?_⟩
      change Real.exp (L + (Real.log t - L)) = t
      rw [show L + (Real.log t - L) = Real.log t by ring, Real.exp_log ht0]
  have hD (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (L + u)) (Real.exp (L + u)) u := by
    have hid : HasDerivAt (fun v : ℝ => L + v) 1 u := by
      simpa only [id_eq] using (hasDerivAt_id u).const_add L
    simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_exp (L + u)).comp u hid)
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (L + u)) (Ioi 0) :=
    fun _ _ _ _ he => add_left_cancel (Real.exp_injective he)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hD u).hasDerivWithinAt) hinj (fun t : ℝ => ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ)
  rw [himg] at hcv
  change ∫ t : ℝ in Ioi y, ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ = _
  rw [hcv, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change |Real.exp (L + u)| • (((tker (Real.exp (L + u)) : ℂ) *
      ((Real.exp (L + u) : ℝ) : ℂ) ^ ρ) / ρ) = _
  let v := L + u
  have hv : 0 < v := add_pos hL hu
  have he : 0 < Real.exp v := Real.exp_pos v
  have hjac : Real.exp v * tker (Real.exp v) = Real.exp (-v) * (1 / v + 1 / v ^ 2) := by
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    rw [Real.log_exp, Real.exp_neg]
    field_simp [he.ne', hv.ne']
  have hp : ((Real.exp v : ℝ) : ℂ) ^ ρ = Complex.exp (ρ * (v : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast he.ne'),
      ← Complex.ofReal_log he.le, Real.log_exp, mul_comm]
  have hpair : (Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ)) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (u : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [v]
    push_cast
    ring
  rw [abs_of_pos he, Complex.real_smul, hp]
  calc (Real.exp v : ℂ) * ((tker (Real.exp v) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ)
      = ((Real.exp v * tker (Real.exp v) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ := by
        push_cast; ring
    _ = ((Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ))) *
          ((1 / v + 1 / v ^ 2 : ℝ) : ℂ) / ρ := by
        rw [hjac, Complex.ofReal_mul]; ring
    _ = _ := by rw [hpair]; dsimp [v]; ring

private lemma norm_x1_le_of_re_half {y : ℝ} (hy : 1 < y) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖x1 y ρ‖ ≤ (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < Real.log y := Real.log_pos hy
  have hre : 0 < (1 - ρ).re := by simp [hρ]; norm_num
  have hnorm_sym : ‖1 - ρ‖ = ‖ρ‖ := by
    have hsq : ‖1 - ρ‖ ^ 2 = ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]
      norm_num
    nlinarith only [hsq, norm_nonneg (1 - ρ), norm_nonneg ρ]
  have hexp : Real.exp ((ρ.re - 1) * Real.log y) = 1 / Real.sqrt y := by
    rw [hρ, show (1 / 2 - 1 : ℝ) * Real.log y = -(Real.log y / 2) by ring, Real.exp_neg,
      one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0]
    congr 1
    ring
  rw [x1_eq_laplace hy ρ, norm_mul, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [hexp]
  have hlap := lap_original_bound hL (1 - ρ) hre
  rw [hnorm_sym] at hlap
  calc (1 / Real.sqrt y / ‖ρ‖) *
        ‖∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
          ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ)‖
      ≤ (1 / Real.sqrt y / ‖ρ‖) * ((1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
    _ = (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by ring

private lemma psi_tail_integral_bound {x b : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    ∫ t in x..b, (Chebyshev.psi t - t) * g t ≤
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have hx3 : (3 : ℝ) ≤ x := (by norm_num : (3 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le hx1 hxb
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hmain := congrArg Complex.re
    (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.main_identity hx3 hxb)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hmain
  have hker_eq : (∫ t in x..b, (Chebyshev.psi t - t) * tker t) =
      ∫ t in x..b, (Chebyshev.psi t - t) * g t := rfl
  rw [hker_eq] at hmain
  let Ax : ℝ := (1 / Real.sqrt x) * (1 / Real.log x + 1 / (Real.log x) ^ 2)
  let Ab : ℝ := (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2)
  have hAxnn : 0 ≤ Ax := by dsimp [Ax]; positivity
  have hAbnn : 0 ≤ Ab := by dsimp [Ab]; positivity
  let e : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
    XiZetaOrder.zeroEquiv riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      SchoenfeldRH.riemannXi_zero_re_mem
  have htsum_re : |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re| ≤
      (1 / 20 : ℝ) * (Ax + Ab) := by
    have heq : (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))) =
        ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ)) := by
      rw [← e.tsum_eq]
      refine tsum_congr fun ρ => ?_
      have hord : m (e ρ) = ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) := by
        unfold m
        change ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℕ) : ℂ) = _
        rw [XiZetaOrder.order_eq riemannXi
          (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
          differentiable_riemannXi (ρ : ℂ) (SchoenfeldRH.riemannXi_zero_re_mem ρ.2)]
      rw [hord]
      rfl
    rw [heq]
    let f := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ))
    let u := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
    have hpt : ∀ ρ, ‖f ρ‖ ≤ u ρ := by
      intro ρ
      have hre := SchoenfeldRH.riemannXi_zero_re_of_RH riemannHypothesis ρ.2
      have hxbd := norm_x1_le_of_re_half hx1 hre
      have hbbd := norm_x1_le_of_re_half hb1 hre
      have hdiff : ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖ ≤ (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := by
        calc ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
            ≤ ‖x1 x (ρ : ℂ)‖ + ‖x1 b (ρ : ℂ)‖ := norm_sub_le _ _
          _ ≤ Ax / ‖(ρ : ℂ)‖ ^ 2 + Ab / ‖(ρ : ℂ)‖ ^ 2 := add_le_add hxbd hbbd
          _ = (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := (add_div _ _ _).symm
      dsimp only [f, u]
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
          ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ((Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ = (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    have hu : Summable u := (SchoenfeldRH.summable_zero_inv_norm_sq riemannHypothesis).mul_left _
    have hfn : Summable (fun ρ => ‖f ρ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hu
    calc |(∑' ρ, f ρ).re|
        ≤ ‖∑' ρ, f ρ‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' ρ, ‖f ρ‖ := norm_tsum_le_tsum_norm hfn
      _ ≤ ∑' ρ, u ρ := Summable.tsum_le_tsum hpt hfn hu
      _ = (Ax + Ab) * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := tsum_mul_left
      _ ≤ (Ax + Ab) * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le riemannHypothesis)
            (add_nonneg hAxnn hAbnn)
      _ = (1 / 20 : ℝ) * (Ax + Ab) := mul_comm _ _
  have hlog_nn : 0 ≤ Real.log (2 * Real.pi) * (gker x - gker b) := by
    apply mul_nonneg log_two_pi_nonneg
    apply sub_nonneg.mpr
    unfold gker
    apply one_div_le_one_div_of_le (mul_pos hx0 hLx)
    exact mul_le_mul hxb (Real.log_le_log hx0 hxb) hLx.le (hx0.trans_le hxb).le
  have hrem := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.norm_E_le hx3 hxb
  have hrem_lower := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem)).1
  have hker_bd : 2 * tker x ≤ (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr
      (Real.exp_one_lt_d9.le.trans (by linarith [show (2.72 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]))
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    have h1 : 2 * (Real.log x + 1) ≤ 4 * Real.log x := by linarith
    have h2 : (4 : ℝ) ≤ 0.01 * x := by linarith [show (400 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have htarget : (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) = 0.01 / (x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rw [htarget]
    rw [show 2 * ((Real.log x + 1) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))) =
        (2 * (Real.log x + 1)) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * (Real.log x + 1) * (x * Real.log x) ≤ 4 * x * Real.log x ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hLx.le)
      linarith
    have h4 : 4 * x * Real.log x ^ 2 ≤ 0.01 * (x ^ 2 * Real.log x ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
      linarith
    linarith
  have hAx_eq : (1 / 20 : ℝ) * Ax =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) := by
    dsimp [Ax]
    field_simp [hsx.ne', hLx.ne']
  have hAb_eq : (1 / 20 : ℝ) * Ab =
      (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
    dsimp [Ab]
    ring
  have hsum_eq :
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
        (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x) /
        (Real.sqrt x * Real.log x) := by ring
  have hzero_lower := (abs_le.mp htsum_re).1
  linarith only [hmain, hzero_lower, hlog_nn, hrem_lower, hker_bd,
    hAx_eq, hAb_eq, hsum_eq]

end LaplaceTail

private noncomputable def oddTail (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc K ⌊Real.log t / Real.log 2⌋₊).filter Odd,
    Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))

private lemma card_Icc_odd_mul_two_le (K N : ℕ) (hK : 3 ≤ K) :
    ((Finset.Icc K N).filter Odd).card * 2 ≤ N := by
  let A := (Finset.Icc K N).filter Odd
  let B := (Finset.Icc 2 N).filter Even
  have hsubA : A ⊆ Finset.Icc 2 N := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).1
    simp only [Finset.mem_Icc] at h ⊢
    omega
  have hsubB : B ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hkA).2) (Finset.mem_filter.mp hkB).2
  have hle : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun k => k - 1) ?_ ?_
    · intro k hk
      obtain ⟨hI, hodd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkK, hkN⟩ := Finset.mem_Icc.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      obtain ⟨m, rfl⟩ := hodd
      exact ⟨m, by dsimp only; omega⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      dsimp only at hab
      omega
  have hunion : A.card + B.card ≤ (Finset.Icc 2 N).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsubA hsubB)
  have hcard : (Finset.Icc 2 N).card ≤ N := by
    rw [Nat.card_Icc]
    omega
  dsimp only [A, B] at hle hunion
  omega

private lemma psi_sub_theta_split {t : ℝ} (ht : 8 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t =
      Chebyshev.psi (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hst2 : 2 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht0.le]
    linarith
  have hN3 : 3 ≤ ⌊Real.log t / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)]
    rw [le_div_iff₀ hlog2]
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ t := by linarith
    have hlog := Real.log_le_log (by positivity) h8
    rw [Real.log_pow] at hlog
    simpa [mul_comm] using hlog
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  set M : ℕ := ⌊Real.log (Real.sqrt t) / Real.log 2⌋₊
  have hM1 : 1 ≤ M := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le),
      le_div_iff₀ hlog2]
    norm_num
    exact Real.log_le_log (by norm_num) hst2
  have hM_iff : ∀ m : ℕ, m ≤ M ↔ 2 * m ≤ N := by
    intro m
    have hdiv_nn : 0 ≤ Real.log t / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have hdiv_s : Real.log (Real.sqrt t) / Real.log 2 = (Real.log t / Real.log 2) / 2 := by
      rw [Real.log_sqrt ht0.le]
      ring
    rw [Nat.le_floor_iff (by rw [hdiv_s]; positivity),
      Nat.le_floor_iff hdiv_nn, hdiv_s, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    constructor <;> intro h <;> linarith
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]
    ring
  have hsplit_par : (∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) +
        (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) := by
    have hnot : (Finset.Icc 2 N).filter (fun k => ¬ Even k) = (Finset.Icc 2 N).filter Odd := by
      ext k
      simp [Nat.not_even_iff_odd]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have heven : (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.psi (Real.sqrt t) := by
    have hpsi_s : Chebyshev.psi (Real.sqrt t) =
        ∑ m ∈ Finset.Icc 1 M, Chebyshev.theta ((Real.sqrt t) ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta hst2]
      have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [M]
    rw [hpsi_s]
    symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mp hmM⟩, even_two_mul m⟩
    · intro a _ b _ hab
      omega
    · intro k hk
      obtain ⟨hkI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hkI
      refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mpr (by omega)⟩, by omega⟩
    · intro m _
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
  have hodd : (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
    have hset : (Finset.Icc 2 N).filter Odd = insert 3 ((Finset.Icc 5 N).filter Odd) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk2, hkN⟩, hodd_k⟩
        by_cases h3 : k = 3
        · exact Or.inl h3
        · refine Or.inr ⟨⟨?_, hkN⟩, hodd_k⟩
          by_contra hklt
          have : k = 2 ∨ k = 4 := by omega
          rcases this with rfl | rfl <;> exact absurd hodd_k (by decide)
      · rintro (rfl | ⟨⟨hk5, hkN⟩, hodd_k⟩)
        · exact ⟨⟨by omega, hN3⟩, by decide⟩
        · exact ⟨⟨by omega, hkN⟩, hodd_k⟩
    have hnotmem : (3 : ℕ) ∉ (Finset.Icc 5 N).filter Odd := by simp
    rw [hset, Finset.sum_insert hnotmem]
    unfold oddTail
    simp [N]
  rw [hdiff, hsplit_par, heven, hodd]
  ring

private lemma oddTail_nonneg (K : ℕ) (t : ℝ) : 0 ≤ oddTail K t :=
  Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _

private lemma g_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g t := by
  have hl := Real.log_pos ht
  unfold g
  positivity


private lemma integrable_mono_mul_g {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  have hGc := GoldbachMertensSum.g_continuousOn (b := b) ha
  rw [← Set.uIcc_of_le hab] at hGc
  have hmono : MonotoneOn f (Set.uIcc a b) := hf.mono (by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (by linarith : (0 : ℝ) ≤ a).trans ht.1)
  exact hmono.intervalIntegrable.mul_continuousOn hGc

private lemma abel_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p b - Mertens.E₂p a =
      (Chebyshev.theta b - b) * w b - (Chebyshev.theta a - a) * w a +
        ∫ t in a..b, (Chebyshev.theta t - t) * g t := by
  have hθeq : GoldbachMertensSum.theta = Chebyshev.theta :=
    funext Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev
  have hdiff : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeSum b - primeSum a := by
    unfold primeSum
    have heq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
      (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [heq, Finset.sum_union hd]
    ring
  have hs := GoldbachMertensSum.abel_reciprocal_sum ha hab
  rw [hθeq, hdiff] at hs
  have hB := GoldbachMertensSmooth.baseline ha hab
  change b * w b - a * w a + (∫ t in a..b, t * g t) =
    Real.log (Real.log b) - Real.log (Real.log a) at hB
  have hθ := GoldbachMertensSum.theta_mul_g_integrable ha hab
  rw [hθeq] at hθ
  have ht := GoldbachMertensSmooth.baseline_integrable ha hab
  change IntervalIntegrable (fun t => t * g t) volume a b at ht
  have hI := intervalIntegral.integral_sub hθ ht
  change primeSum b - Real.log (Real.log b) - Mertens.M -
    (primeSum a - Real.log (Real.log a) - Mertens.M) = _
  simp only [sub_mul, hI]
  linarith only [hs, hB]

private lemma tendsto_theta_boundary :
    Tendsto (fun b : ℝ => (Chebyshev.theta b - b) * w b) atTop (𝓝 0) := by
  have hzero : Tendsto (fun b : ℝ => (10 : ℝ) / b ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun b : ℝ => b ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop hp
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (8 : ℕ))] with b hb
  have hb0 : 0 < b := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hb1 : 1 < b := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hb2 : 2 ≤ b := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hbLarge : (30000 : ℝ) ≤ b := (by norm_num : (30000 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hLb1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr
    (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsch := schoenfeld_psi_large hbLarge
  have hsub := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hb2
  have hlog6 : Real.log b ≤ 6 * b ^ (1 / 6 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 6)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hlog4 : Real.log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 4)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hpp : Chebyshev.psi b - Chebyshev.theta b ≤ 14 * Real.sqrt b := by
    have h1 : Real.log 4 * Real.sqrt b ≤ 2 * Real.sqrt b :=
      mul_le_mul_of_nonneg_right (log_four_le.trans (by norm_num)) hsb.le
    have h2 : 2 * b ^ (1 / 3 : ℝ) * Real.log b ≤ 2 * b ^ (1 / 3 : ℝ) * (6 * b ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    have h3 : b ^ (1 / 3 : ℝ) * b ^ (1 / 6 : ℝ) = Real.sqrt b := by
      rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
      norm_num
    linarith only [hsub.2, h1, h2, h3]
  have hθ_abs : |Chebyshev.theta b - b| ≤
      Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b := by
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    have hpsi24 : |Chebyshev.psi b - b| ≤ Real.sqrt b * (Real.log b) ^ 2 / 24 :=
      hsch.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi)
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hpsi24
    constructor <;> linarith only [hl, hu, hpp, hsub.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w b by unfold w; positivity)]
  have hq : b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) = Real.sqrt b := by
    rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
    norm_num
  have h1 : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b ≤
      10 / b ^ (1 / 4 : ℝ) := by
    have hw_rew : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b =
        Real.log b / (24 * Real.sqrt b) + 14 / (Real.sqrt b * Real.log b) := by
      unfold w
      field_simp [hb0.ne', hLb.ne', hsb.ne']
      nlinarith only [Real.sq_sqrt hb0.le]
    rw [hw_rew]
    have ht1 : Real.log b / (24 * Real.sqrt b) ≤ 1 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      nlinarith only [hlog4, hq, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
    have hb4_le : (100 : ℝ) ≤ b ^ (1 / 4 : ℝ) :=
      rpow_lb (by positivity) hb (by norm_num) (by norm_num) (by norm_num)
    have ht2 : 14 / (Real.sqrt b * Real.log b) ≤ 9 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      have hs1 : Real.sqrt b ≤ Real.sqrt b * Real.log b :=
        le_mul_of_one_le_right hsb.le hLb1
      have h9 : 14 * b ^ (1 / 4 : ℝ) ≤ 9 * Real.sqrt b := by
        nlinarith only [hq, hb4_le, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
      nlinarith only [h9, hs1]
    have h10 : (1 : ℝ) / b ^ (1 / 4 : ℝ) + 9 / b ^ (1 / 4 : ℝ) = 10 / b ^ (1 / 4 : ℝ) := by ring
    linarith only [ht1, ht2, h10]
  exact (mul_le_mul_of_nonneg_right hθ_abs (by unfold w; positivity)).trans h1

private lemma tendsto_zero_tail_b :
    Tendsto (fun b : ℝ => (1 / 20 : ℝ) * (1 / Real.sqrt b) *
      (1 / Real.log b + 1 / (Real.log b) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun b : ℝ => 1 / (Real.log b) ^ 2) atTop (𝓝 0) := by
    have := h2.mul h2
    simp only [mul_zero] at this
    refine this.congr fun b => by ring
  have h := ((tendsto_const_nhds (x := (1 / 20 : ℝ))).mul h1).mul (h2.add h3)
  simpa using h


private lemma log_bounds {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) : 27 ≤ Real.log x ∧ Real.log x ≤ 33 := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hlow := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)) hx
  have hhigh := Real.log_le_log hx0 hhi
  rw [Real.log_pow] at hlow hhigh
  norm_num only [Nat.cast_ofNat] at hlow hhigh
  constructor <;> linarith only [hlow, hhigh, log_ten_bounds.1, log_ten_bounds.2]

private lemma sqrt_lower {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    (1000000 : ℝ) ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num) (by linarith [show (0 : ℝ) < 10 ^ (12 : ℕ) by positivity])]
  exact (by norm_num : (1000000 : ℝ) ^ 2 ≤ 10 ^ (12 : ℕ)).trans hx

private lemma psi_sqrt_relative {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    |Chebyshev.psi (Real.sqrt t) - Real.sqrt t| ≤ 0.009 * Real.sqrt t := by
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have ht1 : 1 < t := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have hL : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have hAlog : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 28 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.2]
  have hAexp : Real.exp ((1 / 8 : ℝ)⁻¹) ≤ (10 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.1]
  have hAroot : (31 : ℝ) ≤ ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
    rpow_lb (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hratio : Real.log t / t ^ (1 / 8 : ℝ) ≤ 28 / 31 := by
    calc Real.log t / t ^ (1 / 8 : ℝ)
        ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 8)
            hAexp (hAexp.trans ht) ht
      _ ≤ 28 / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_right hAlog (by positivity)
      _ ≤ 28 / 31 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAroot
  have hroot8 : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hroot4 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hlog : Real.log t ≤ (28 / 31 : ℝ) * t ^ (1 / 8 : ℝ) :=
    (div_le_iff₀ hroot8).mp hratio
  have hsq8 : (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hsq4 : (t ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlogsq : (Real.log t) ^ 2 ≤ (784 / 961 : ℝ) * t ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hL hlog 2
    rw [mul_pow, hsq8] at h
    norm_num at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hlogsq hroot4.le
  have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    norm_num
  have hschoenfeld := schoenfeld_psi_large (t := Real.sqrt t)
    ((by norm_num : (30000 : ℝ) ≤ 1000000).trans (sqrt_lower ht))
  rw [hss, Real.log_sqrt ht0.le] at hschoenfeld
  apply hschoenfeld.trans
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg t)
  nlinarith only [hmul, hsq4, hpi, Real.sqrt_nonneg t]

private lemma oddTail_five_le {t : ℝ} (ht : 2 ≤ t) :
    oddTail 5 t ≤ t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ht1) hlog2.le)
  have hterm : ∀ k ∈ (Finset.Icc 5 N).filter Odd,
      Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by
    intro k hk
    have hk5 : (5 : ℕ) ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) hk5r
    calc Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))
        ≤ Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
      _ ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by gcongr
  have hcard : (((Finset.Icc 5 N).filter Odd).card : ℝ) ≤ Real.log t / (2 * Real.log 2) := by
    have hc := card_Icc_odd_mul_two_le 5 N (by decide)
    have hcr : (((Finset.Icc 5 N).filter Odd).card : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hc
    rw [le_div_iff₀ (by positivity)]
    calc (((Finset.Icc 5 N).filter Odd).card : ℝ) * (2 * Real.log 2)
        = ((((Finset.Icc 5 N).filter Odd).card : ℝ) * 2) * Real.log 2 := by ring
      _ ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hcr hlog2.le
      _ ≤ (Real.log t / Real.log 2) * Real.log 2 := mul_le_mul_of_nonneg_right hNle hlog2.le
      _ = Real.log t := div_mul_cancel₀ _ hlog2.ne'
  unfold oddTail
  calc (∑ k ∈ (Finset.Icc 5 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
      ≤ ∑ _k ∈ (Finset.Icc 5 N).filter Odd, Real.log 4 * t ^ (1 / 5 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 5 N).filter Odd).card : ℝ) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log t / (2 * Real.log 2)) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by gcongr
    _ = t ^ (1 / 5 : ℝ) * Real.log t := by
        rw [hlog4]
        field_simp [hlog2.ne']


private lemma prime_power_bounds {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    0.991 * Real.sqrt t ≤ Chebyshev.psi t - Chebyshev.theta t ∧
      Chebyshev.psi t - Chebyshev.theta t ≤
        1.009 * Real.sqrt t + 1.39 * t ^ (1 / 3 : ℝ) + t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht8 : 8 ≤ t := (by norm_num : (8 : ℝ) ≤ 10 ^ (12 : ℕ)).trans ht
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp (psi_sqrt_relative ht)
  have hsplit := psi_sub_theta_split ht8
  have hodd := oddTail_five_le ht2
  have htheta : Chebyshev.theta (t ^ (1 / 3 : ℝ)) ≤ 1.39 * t ^ (1 / 3 : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0 _)).trans
      (mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg ht0 _))
  constructor
  · linarith only [hsplit, hl, Chebyshev.theta_nonneg (t ^ (1 / 3 : ℝ)), oddTail_nonneg 5 t]
  · linarith only [hsplit, hu, hodd, htheta]

private lemma integral_sqrt_mul_g_lower {x b : ℝ} (hx : 2 ≤ x)
    (hlog : 18 ≤ Real.log x) (hxb : x ≤ b) :
    1.9 / (Real.sqrt x * Real.log x) - 1.9 / (Real.sqrt b * Real.log b) ≤
      ∫ t in x..b, Real.sqrt t * g t := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let H : ℝ → ℝ := fun t => 1.9 * (t ^ (-1 / 2 : ℝ) / Real.log t)
  let D : ℝ → ℝ := fun t =>
    t ^ (-3 / 2 : ℝ) * (0.95 / Real.log t + 1.9 / (Real.log t) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt H (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have h1 : HasDerivAt (fun y : ℝ => y ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * t ^ ((-1 / 2 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hq := (h1.div h2 hL.ne').const_mul (1.9 : ℝ)
    convert hq using 1
    dsimp only [D]
    have hexp : t ^ (-1 / 2 : ℝ) * t⁻¹ = t ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
      norm_num
    rw [hexp]
    norm_num only [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    field_simp [hL.ne']
    ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hl := Real.continuousAt_log ht0.ne'
    have hp := Real.continuousAt_rpow_const t (-3 / 2 : ℝ) (Or.inl ht0.ne')
    dsimp only [D]
    exact (hp.mul ((continuousAt_const.div hl hL.ne').add
      (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = H x - H b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx hxb
  have hmono : (∫ t in x..b, D t) ≤ ∫ t in x..b, Real.sqrt t * g t := by
    apply intervalIntegral.integral_mono_on hxb hDint hIs
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hL18 : 18 ≤ Real.log t := hlog.trans (Real.log_le_log hx0 ht.1)
    have hrw : Real.sqrt t * g t =
        t ^ (-3 / 2 : ℝ) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      have hp : Real.sqrt t / t ^ (2 : ℕ) = t ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
        norm_num
      calc Real.sqrt t * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = (Real.sqrt t / t ^ (2 : ℕ)) * ((Real.log t + 1) / Real.log t ^ (2 : ℕ)) := by ring
        _ = _ := by rw [hp]; congr 1; field_simp [hL.ne']
    rw [hrw]
    dsimp only [D]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
    apply sub_nonneg.mp
    have heq : (1 / Real.log t + 1 / Real.log t ^ 2) -
        (0.95 / Real.log t + 1.9 / Real.log t ^ 2) =
        (0.05 * Real.log t - 0.9) / Real.log t ^ 2 := by
      field_simp [hL.ne']
      ring
    rw [heq]
    exact div_nonneg (by linarith only [hL18]) (sq_nonneg _)
  have hH : ∀ t, 0 < t → H t = 1.9 / (Real.sqrt t * Real.log t) := by
    intro t ht
    dsimp only [H]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring
  rw [hftc, hH x hx0, hH b (hx0.trans_le hxb)] at hmono
  exact hmono


private lemma prime_power_endpoint_upper {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.04 * Real.sqrt x := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hc : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have ho : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hx0.le _
  have hroot6 : (100 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
    rpow_lb (by positivity) hx (by norm_num) (by norm_num) (by norm_num)
  have hroot10 : (3900 : ℝ) ≤ x ^ (3 / 10 : ℝ) :=
    rpow_lb (by positivity) hx (by norm_num) (by norm_num) (by norm_num)
  have hpc : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hpo : x ^ (1 / 5 : ℝ) * x ^ (3 / 10 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hcbd := mul_le_mul_of_nonneg_left hroot6 hc
  have hobd := mul_le_mul_of_nonneg_left hroot10 ho
  rw [hpc] at hcbd
  rw [hpo] at hobd
  have hlogbd := mul_le_mul_of_nonneg_left (log_bounds hx hhi).2 ho
  have hP := (prime_power_bounds hx).2
  nlinarith only [hP, hcbd, hobd, hlogbd, Real.sqrt_nonneg x]

private lemma prime_power_tail_lower {x b : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) (hxb : x ≤ b) :
    (Chebyshev.psi x - Chebyshev.theta x) * w x -
      (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) ≤
        -0.84 / (Real.sqrt x * Real.log x) + 1.9 / (Real.sqrt b * Real.log b) := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ (12 : ℕ)).trans hx
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hD : 0 < Real.sqrt x * Real.log x := mul_pos hs hL
  have hDb : 0 < Real.sqrt b * Real.log b :=
    mul_pos (Real.sqrt_pos.mpr (hx0.trans_le hxb)) (Real.log_pos (hx1.trans_le hxb))
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIP : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b := by
    simpa only [sub_mul] using hIψ.sub hIθ
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx2 hxb
  have hIbound : 0.991 * (∫ t in x..b, Real.sqrt t * g t) ≤
      ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
    have hmono := intervalIntegral.integral_mono_on hxb (hIs.const_mul (0.991 : ℝ)) hIP
      (fun t ht => by
        have h := mul_le_mul_of_nonneg_right (prime_power_bounds (hx.trans ht.1)).1
          (g_nonneg (hx1.trans_le ht.1))
        simpa only [mul_assoc] using h)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hS := integral_sqrt_mul_g_lower hx2
    ((by norm_num : (18 : ℝ) ≤ 27).trans (log_bounds hx hhi).1) hxb
  have hE : (Chebyshev.psi x - Chebyshev.theta x) * w x ≤
      1.04 / (Real.sqrt x * Real.log x) := by
    have h := mul_le_mul_of_nonneg_right (prime_power_endpoint_upper hx hhi)
      (show 0 ≤ w x by unfold w; positivity)
    have heq : (1.04 * Real.sqrt x) * w x = 1.04 / (Real.sqrt x * Real.log x) := by
      unfold w
      field_simp [hx0.ne', hL.ne', hs.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rwa [heq] at h
  have hSlower := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 0.991)
  calc (Chebyshev.psi x - Chebyshev.theta x) * w x -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t)
      ≤ 1.04 / (Real.sqrt x * Real.log x) -
        0.991 * (1.9 / (Real.sqrt x * Real.log x) - 1.9 / (Real.sqrt b * Real.log b)) :=
        sub_le_sub hE (hSlower.trans hIbound)
    _ = -0.8429 / (Real.sqrt x * Real.log x) + 1.8829 / (Real.sqrt b * Real.log b) := by ring
    _ ≤ -0.84 / (Real.sqrt x * Real.log x) + 1.9 / (Real.sqrt b * Real.log b) := by
      exact add_le_add (div_le_div_of_nonneg_right (by norm_num) hD.le)
        (div_le_div_of_nonneg_right (by norm_num) hDb.le)

private lemma psi_tail_small {x b : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) (hxb : x ≤ b) :
    (∫ t in x..b, (Chebyshev.psi t - t) * g t) ≤
      0.06 / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have h := psi_tail_integral_bound
    ((by norm_num : (10 : ℝ) ^ (8 : ℕ) ≤ 10 ^ (12 : ℕ)).trans hx) hxb
  have hL : 0 < Real.log x := lt_of_lt_of_le (by norm_num) (log_bounds hx hhi).1
  have hs : 0 < Real.sqrt x := lt_of_lt_of_le (by norm_num) (sqrt_lower hx)
  have hInvL : 1 / Real.log x ≤ (1 / 27 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (log_bounds hx hhi).1
  have hInvS : 0.01 / Real.sqrt x ≤ (0.01 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sqrt_lower hx)
  have hC : (1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x ≤ 0.06 := by
    linarith only [hInvL, hInvS]
  exact h.trans (add_le_add (div_le_div_of_nonneg_right hC (mul_pos hs hL).le) le_rfl)

private theorem mertens_neg_E2p_le_psi_endpoint {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    -(Mertens.E₂p x) ≤ (x - Chebyshev.psi x) * GoldbachMertensSum.w x -
      0.78 / (Real.sqrt x * Real.log x) := by
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ (12 : ℕ)).trans hx
  have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hPtail : Tendsto (fun b : ℝ => 1.9 / (Real.sqrt b * Real.log b)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ => 1.9 / Real.sqrt b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h := h1.mul h2
    simp only [mul_zero] at h
    exact h.congr (fun b => by ring)
  have htend : Tendsto (fun b : ℝ => -Mertens.E₂p b + (Chebyshev.theta b - b) * w b +
      (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) +
      1.9 / (Real.sqrt b * Real.log b) +
      ((x - Chebyshev.psi x) * w x - 0.78 / (Real.sqrt x * Real.log x))) atTop
      (𝓝 ((x - Chebyshev.psi x) * w x - 0.78 / (Real.sqrt x * Real.log x))) := by
    simpa using (((hE.neg.add tendsto_theta_boundary).add tendsto_zero_tail_b).add hPtail).add
      (tendsto_const_nhds (x := (x - Chebyshev.psi x) * w x - 0.78 / (Real.sqrt x * Real.log x)))
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop x] with b hxb
  have hA := abel_error hx2 hxb
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => h) hx2 hxb
  have hdecomp : (∫ t in x..b, (Chebyshev.theta t - t) * g t) =
      (∫ t in x..b, (Chebyshev.psi t - t) * g t) -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) := by
    have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
      simpa only [sub_mul] using hIψ.sub hIt
    have hL2 : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b := by
      simpa only [sub_mul] using hIψ.sub hIθ
    rw [← intervalIntegral.integral_sub hL1 hL2]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  have hEnd : (x - Chebyshev.theta x) * w x =
      (x - Chebyshev.psi x) * w x + (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
  have hEq : -Mertens.E₂p x = -Mertens.E₂p b + (Chebyshev.theta b - b) * w b +
      (x - Chebyshev.psi x) * w x + (∫ t in x..b, (Chebyshev.psi t - t) * g t) +
      ((Chebyshev.psi x - Chebyshev.theta x) * w x -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t)) := by
    have hneg : (x - Chebyshev.theta x) * w x = -(Chebyshev.theta x - x) * w x := by ring
    linarith only [hA, hdecomp, hEnd, hneg]
  have hP := prime_power_tail_lower hx hhi hxb
  have hΨ := psi_tail_small hx hhi hxb
  have hC : 0.06 / (Real.sqrt x * Real.log x) + -0.84 / (Real.sqrt x * Real.log x) =
      -(0.78 / (Real.sqrt x * Real.log x)) := by ring
  linarith only [hEq, hP, hΨ, hC]

private theorem lower_of_nat_psi
    (hpsi : ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 10 ^ 14 →
      (n : ℝ) - Chebyshev.psi (n : ℝ) ≤ (2964e-9 : ℝ) * (n : ℝ))
    {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) < x) (hu : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    Real.log (Real.log x) + MertensLowerTransfer.mertensConstant - 2964e-9 / Real.log x ≤
      MertensLowerTransfer.strictSum x := by
  have hx12 : (10 : ℝ) ^ (12 : ℕ) ≤ x := hx.le
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hs : (1000000 : ℝ) ≤ Real.sqrt x := sqrt_lower hx12
  have hsp : 0 < Real.sqrt x := by linarith only [hs]
  have hlog_hi : Real.log x ≤ 33 := (log_bounds hx12 hu).2
  let n := ⌊x⌋₊
  have hn12 : 10 ^ 12 ≤ n := Nat.le_floor (by exact_mod_cast hx12)
  have hn14 : n ≤ 10 ^ 14 := by
    have h1 : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := (Nat.floor_le hx0.le).trans hu
    exact_mod_cast h1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpsi_n := hpsi n hn12 hn14
  have hpsi_x : x - Chebyshev.psi x ≤ 2964e-9 * x + 1 := by
    rw [Chebyshev.psi_eq_psi_coe_floor x]
    change x - Chebyshev.psi (n : ℝ) ≤ 2964e-9 * x + 1
    linarith only [hpsi_n, hnx, hxn]
  have hscale : 0.78 / (Real.sqrt x * Real.log x) = 0.78 * Real.sqrt x / (x * Real.log x) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    linear_combination -(0.78 * Real.log x) * Real.sq_sqrt hx0.le
  have hE := mertens_neg_E2p_le_psi_endpoint hx12 hu
  have hsuff : -Mertens.E₂p x ≤ 2964e-9 / Real.log x - 1 / x := calc
    _ ≤ (x - Chebyshev.psi x) * GoldbachMertensSum.w x - 0.78 / (Real.sqrt x * Real.log x) := hE
    _ = ((x - Chebyshev.psi x) - 0.78 * Real.sqrt x) / (x * Real.log x) := by
      rw [hscale]; unfold GoldbachMertensSum.w; ring
    _ ≤ (2964e-9 * x - Real.log x) / (x * Real.log x) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hpsi_x, hlog_hi, hs]
    _ = _ := by field_simp
  change -(MertensLowerTransfer.primeSum x - Real.log (Real.log x) - Mertens.M) ≤ _ at hsuff
  rw [← MertensLowerTransfer.constant_eq] at hsuff
  linarith only [hsuff, (MertensLowerTransfer.strict_endpoints x hx0).2]

end Mac47.TailTransfer

end


private theorem MertensTailLower12To14 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → x2 ≤ (10 : ℝ) ^ (14 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
  intro x1 x2 hx12 _hx15 hx14
  exact Mac47.TailTransfer.lower_of_nat_psi Mac47.Exec3.psi_lower_12_14 hx12 hx14

end

theorem Conjectures.Goldbach.MertensTailJs32 : (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, (10 : ℝ) ^ 12 < x → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + (6.836e-6 : ℝ) / Real.log x) := by
  dsimp only
  intro x hx12
  by_cases hx15 : x ≤ (10 : ℝ) ^ 15
  · constructor
    · by_cases hx14 : x ≤ (10 : ℝ) ^ 14
      · exact MertensTailLower12To14 x hx12 hx15 hx14
      · exact Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b x hx12 hx15 (le_of_not_ge hx14)
    · have hlog : Real.log (10 : ℝ) < 3 := by
        rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
      have he : (10 : ℝ) ^ 15 < Real.exp 100 := by
        apply (Real.log_lt_iff_lt_exp (by positivity)).mp
        rw [Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith
      exact Conjectures.Cuts.Task7e2611df8d15610ba31960b9 x hx12 (hx15.trans he.le)
  · exact Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b x (lt_of_not_ge hx15)
