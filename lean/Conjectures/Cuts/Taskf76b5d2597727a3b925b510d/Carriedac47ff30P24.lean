import Conjectures.Cuts.Taskf76b5d2597727a3b925b510d.Carriedac47ff30P23

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_b9_hi : {v : ℕ × ℕ // v = seqVal2 f4_b9_45.val (sumEvenOdd48 cachedM24_96.val [mulHighN L f2_0 f2_8, mulHighN L f2_1 f2_7, mulHighN L f2_2 f2_6, mulHighN L f2_3 f2_5])} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_b9_lo : {v : ℕ × ℕ // v = seqVal2 f4_b9_hi.val (sumEvenOdd48 cachedM24_96.val [F4Pref.mulLowPref (96 * 65536) f2_0 f2_9, F4Pref.mulLowPref (96 * 65536) f2_1 f2_8, F4Pref.mulLowPref (96 * 65536) f2_2 f2_7, f4_b9_36.val.2, f4_b9_45.val.2])} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

def computeF4B9Finish (m24_96 : ℕ) (pHi pLo : ℕ × ℕ) (hi44 : ℕ) (ok44 ok36 ok45 : Bool) : Bool × List ℕ :=
  if !(ok44 && ok36 && ok45) then (false, []) else
  let p1 := 2 * pHi.1 + 2 * pLo.1 + (hi44 &&& m24_96)
  let p2 := 2 * pHi.2 + 2 * pLo.2 + ((hi44 >>> 24) &&& m24_96)
  let hiMask := m24_96 <<< 24
  if (p1 &&& hiMask) == 0 && (p2 &&& hiMask) == 0 then
    (true, Mac47.StreamProfile.splitRange24 65536 0 96 (p1 + (p2 <<< 24)))
  else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_b9 : {v : Bool × List ℕ // v = seqVal2 f4_b9_lo.val (computeF4B9Finish cachedM24_96.val f4_b9_hi.val f4_b9_lo.val f4_b9_44.val.2.2 f4_b9_44.val.1 f4_b9_36.val.1 f4_b9_45.val.1)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

noncomputable def f4_st4_tail : {v : Bool × List ℕ // v = (f4_b8.val.1 && f4_b9.val.1, f4_b8.val.2 ++ f4_b9.val.2)} := ⟨(f4_b8.val.1 && f4_b9.val.1, f4_b8.val.2 ++ f4_b9.val.2), rfl⟩


theorem computeF4B9Finish_eq_add24 (m hi44 : ℕ) (wsHi wsLo : List ℕ) :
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

theorem computeF4B9_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 lo44 hi44 lo36 lo45 : ℕ} {blks : List ℕ}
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
