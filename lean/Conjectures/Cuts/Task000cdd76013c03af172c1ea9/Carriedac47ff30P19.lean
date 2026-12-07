import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P18

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3d, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3d, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_b11_loB : {v : ℕ × ℕ // v = seqVal2 f3_b11_loA.val (sumEvenOdd48Bind cachedM24_167.val 0 0 [f3_b11_65.val.2, mulLowPref (167 * 65536) f2_7 baseData.h1_4, mulLowPref (167 * 65536) f2_8 baseData.h1_3, mulLowPref (167 * 65536) f2_9 baseData.h1_2, mulLowPref (167 * 65536) f2_10 baseData.h1_1, mulLowPref (167 * 65536) f2_11 baseData.h1_0])} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

def computeF3B11Finish (m24_167 : ℕ) (pHi pLoA pLoB : ℕ × ℕ) (ok56 ok65 : Bool) : Bool × List ℕ :=
  if !(ok56 && ok65) then (false, []) else
  bindNat (pHi.1 + pLoA.1 + pLoB.1) fun p1 =>
  bindNat (pHi.2 + pLoA.2 + pLoB.2) fun p2 =>
  let hiMask := m24_167 <<< 24
  if (p1 &&& hiMask) == 0 && (p2 &&& hiMask) == 0 then
    (true, Mac47.StreamProfile.splitRange24 65536 0 167 (p1 + (p2 <<< 24)))
  else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_b11 : {v : Bool × List ℕ // v = seqVal2 f3_b11_loB.val (computeF3B11Finish cachedM24_167.val f3_b11_hi.val f3_b11_loA.val f3_b11_loB.val f3_b11_56.val.1 f3_b11_65.val.1)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

noncomputable def f3_partB : {v : Bool × List ℕ // v = (f3_b10.val.1 && f3_b11.val.1, f3_b10.val.2 ++ f3_b11.val.2)} := ⟨(f3_b10.val.1 && f3_b11.val.1, f3_b10.val.2 ++ f3_b11.val.2), rfl⟩

theorem computeF3B11Finish_eq_add24 (m : ℕ) (wsHi wsLoA wsLoB : List ℕ) :
    computeF3B11Finish m (sumEvenOdd48 m wsHi) (sumEvenOdd48Bind m 0 0 wsLoA) (sumEvenOdd48Bind m 0 0 wsLoB) true true =
      (let r11 := add24SafeList m ((wsHi ++ wsLoA) ++ wsLoB)
       if r11.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 167 r11.2) else (false, [])) := by
  unfold computeF3B11Finish add24SafeList
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bindNat_eq, sumEvenOdd48Bind_eq, Nat.zero_add]
  rw [sumEvenOdd48_append, sumEvenOdd48_append]
  dsimp only
  split_ifs <;> simp_all

theorem computeF3B11_sound {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 lo56 lo65 : ℕ} {blks : List ℕ}
    (ha0 : Chunk24 L (fk 2) 0 a0) (ha1 : Chunk24 L (fk 2) 1 a1) (ha2 : Chunk24 L (fk 2) 2 a2) (ha3 : Chunk24 L (fk 2) 3 a3)
    (ha4 : Chunk24 L (fk 2) 4 a4) (ha5 : Chunk24 L (fk 2) 5 a5) (ha6 : Chunk24 L (fk 2) 6 a6) (ha7 : Chunk24 L (fk 2) 7 a7)
    (ha8 : Chunk24 L (fk 2) 8 a8) (ha9 : Chunk24 L (fk 2) 9 a9) (ha10 : Chunk24 L (fk 2) 10 a10) (ha11 : Chunk24 L (fk 2) 11 a11)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2) (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5) (hb6 : Chunk24 L (fk 1) 6 b6) (hb7 : Chunk24 L (fk 1) 7 b7)
    (hb8 : Chunk24 L (fk 1) 8 b8) (hb9 : Chunk24 L (fk 1) 9 b9) (hb10 : Chunk24 L (fk 1) 10 b10)
    (hp48_56 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 5 6 k < 2 ^ 48)
    (hp48_65 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 6 5 k < 2 ^ 48)
    (hp_0_10 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 0 10 k < 2 ^ 24)
    (hp_1_9 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 1 9 k < 2 ^ 24)
    (hp_2_8 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 2 8 k < 2 ^ 24)
    (hp_3_7 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 3 7 k < 2 ^ 24)
    (hp_4_6 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 4 6 k < 2 ^ 24)
    (hp_5_5 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 5 5 k < 2 ^ 24)
    (hp_6_4 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 6 4 k < 2 ^ 24)
    (hp_7_3 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 7 3 k < 2 ^ 24)
    (hp_8_2 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 8 2 k < 2 ^ 24)
    (hp_9_1 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 9 1 k < 2 ^ 24)
    (hp_10_0 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 10 0 k < 2 ^ 24)
    (hp_1_10 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 1 10 k < 2 ^ 24)
    (hp_2_9 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 2 9 k < 2 ^ 24)
    (hp_3_8 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 3 8 k < 2 ^ 24)
    (hp_4_7 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 4 7 k < 2 ^ 24)
    (hp_7_4 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 7 4 k < 2 ^ 24)
    (hp_8_3 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 8 3 k < 2 ^ 24)
    (hp_9_2 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 9 2 k < 2 ^ 24)
    (hp_10_1 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 10 1 k < 2 ^ 24)
    (hp_11_0 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 11 0 k < 2 ^ 24)
    (hls56 : mul24SafePref (167 * 32768) (mkMask24_48 (167 * 32768)) a5 b6 = (true, lo56))
    (hls65 : mul24SafePref (167 * 32768) (mkMask24_48 (167 * 32768)) a6 b5 = (true, lo65))
    (hok : computeF3B11Finish (mkMask24_48 (167 * 32768))
      (computeF3B11Hi (mkMask24_48 (167 * 32768)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
      (sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [mulLowPref (167 * 65536) a1 b10, mulLowPref (167 * 65536) a2 b9, mulLowPref (167 * 65536) a3 b8, mulLowPref (167 * 65536) a4 b7, lo56])
      (sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [lo65, mulLowPref (167 * 65536) a7 b4, mulLowPref (167 * 65536) a8 b3, mulLowPref (167 * 65536) a9 b2, mulLowPref (167 * 65536) a10 b1, mulLowPref (167 * 65536) a11 b0])
      true true = (true, blks)) :
    ∃ c11, (c11 = word (2 ^ 24) (167 * 65536) (fun r => fk 3 (L * 11 + r)) ∧ ∀ r < 167 * 65536, fk 3 (L * 11 + r) < 2 ^ 24) ∧
      blks = Mac47.StreamProfile.splitRange24 65536 0 167 c11 := by
  have hconv_eq : ∀ k, fk 3 k = Mac47.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hn11_eq : 2 * (167 * 32768) = 167 * 65536 := by decide
  have hn11_le : 167 * 65536 ≤ L := by decide
  have hp10_0_10 : truncLow24S (167 * 65536) (mulHighN L a0 b10) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 0 10 (L + r)) := by
    rw [mulHighN_spec_sub ha0.1 hb10.1 hp_0_10]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_0_10 (L + r) (by omega))
  have hp10_1_9 : truncLow24S (167 * 65536) (mulHighN L a1 b9) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 1 9 (L + r)) := by
    rw [mulHighN_spec_sub ha1.1 hb9.1 hp_1_9]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_1_9 (L + r) (by omega))
  have hp10_2_8 : truncLow24S (167 * 65536) (mulHighN L a2 b8) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 2 8 (L + r)) := by
    rw [mulHighN_spec_sub ha2.1 hb8.1 hp_2_8]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_2_8 (L + r) (by omega))
  have hp10_3_7 : truncLow24S (167 * 65536) (mulHighN L a3 b7) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 3 7 (L + r)) := by
    rw [mulHighN_spec_sub ha3.1 hb7.1 hp_3_7]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_3_7 (L + r) (by omega))
  have hp10_4_6 : truncLow24S (167 * 65536) (mulHighN L a4 b6) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 4 6 (L + r)) := by
    rw [mulHighN_spec_sub ha4.1 hb6.1 hp_4_6]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_4_6 (L + r) (by omega))
  have hp10_5_5 : truncLow24S (167 * 65536) (mulHighN L a5 b5) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 5 5 (L + r)) := by
    rw [mulHighN_spec_sub ha5.1 hb5.1 hp_5_5]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_5_5 (L + r) (by omega))
  have hp10_6_4 : truncLow24S (167 * 65536) (mulHighN L a6 b4) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 6 4 (L + r)) := by
    rw [mulHighN_spec_sub ha6.1 hb4.1 hp_6_4]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_6_4 (L + r) (by omega))
  have hp10_7_3 : truncLow24S (167 * 65536) (mulHighN L a7 b3) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 7 3 (L + r)) := by
    rw [mulHighN_spec_sub ha7.1 hb3.1 hp_7_3]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_7_3 (L + r) (by omega))
  have hp10_8_2 : truncLow24S (167 * 65536) (mulHighN L a8 b2) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 8 2 (L + r)) := by
    rw [mulHighN_spec_sub ha8.1 hb2.1 hp_8_2]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_8_2 (L + r) (by omega))
  have hp10_9_1 : truncLow24S (167 * 65536) (mulHighN L a9 b1) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 9 1 (L + r)) := by
    rw [mulHighN_spec_sub ha9.1 hb1.1 hp_9_1]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_9_1 (L + r) (by omega))
  have hp10_10_0 : truncLow24S (167 * 65536) (mulHighN L a10 b0) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)) := by
    rw [mulHighN_spec_sub ha10.1 hb0.1 hp_10_0]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_10_0 (L + r) (by omega))
  have hl11_1_10 : truncLow24S (167 * 65536) (mulLowN L a1 b10) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 1 10 r) := by
    rw [mulLowN_spec_sub ha1.1 hb10.1 (fun k hk => hp_1_10 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_1_10 r (by omega))
  have hl11_2_9 : truncLow24S (167 * 65536) (mulLowN L a2 b9) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 2 9 r) := by
    rw [mulLowN_spec_sub ha2.1 hb9.1 (fun k hk => hp_2_9 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_2_9 r (by omega))
  have hl11_3_8 : truncLow24S (167 * 65536) (mulLowN L a3 b8) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 3 8 r) := by
    rw [mulLowN_spec_sub ha3.1 hb8.1 (fun k hk => hp_3_8 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_3_8 r (by omega))
  have hl11_4_7 : truncLow24S (167 * 65536) (mulLowN L a4 b7) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 4 7 r) := by
    rw [mulLowN_spec_sub ha4.1 hb7.1 (fun k hk => hp_4_7 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_4_7 r (by omega))
  have hl11_7_4 : truncLow24S (167 * 65536) (mulLowN L a7 b4) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 7 4 r) := by
    rw [mulLowN_spec_sub ha7.1 hb4.1 (fun k hk => hp_7_4 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_7_4 r (by omega))
  have hl11_8_3 : truncLow24S (167 * 65536) (mulLowN L a8 b3) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 8 3 r) := by
    rw [mulLowN_spec_sub ha8.1 hb3.1 (fun k hk => hp_8_3 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_8_3 r (by omega))
  have hl11_9_2 : truncLow24S (167 * 65536) (mulLowN L a9 b2) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 9 2 r) := by
    rw [mulLowN_spec_sub ha9.1 hb2.1 (fun k hk => hp_9_2 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_9_2 r (by omega))
  have hl11_10_1 : truncLow24S (167 * 65536) (mulLowN L a10 b1) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 10 1 r) := by
    rw [mulLowN_spec_sub ha10.1 hb1.1 (fun k hk => hp_10_1 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_10_1 r (by omega))
  have hl11_11_0 : truncLow24S (167 * 65536) (mulLowN L a11 b0) = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 11 0 r) := by
    rw [mulLowN_spec_sub ha11.1 hb0.1 (fun k hk => hp_11_0 k (by omega))]; exact truncLow24S_word_eq hn11_le _ (fun r hr => hp_11_0 r (by omega))
  have hs56 := mul24SafePref_spec_sub (M0 := 167 * 32768) (by decide) (by decide) ha5 hb6 hp48_56 hls56
  have hs65 := mul24SafePref_spec_sub (M0 := 167 * 32768) (by decide) (by decide) ha6 hb5 hp48_65 hls65
  rw [hn11_eq] at hs56 hs65
  have ht56 : truncLow24S (167 * 65536) lo56 = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 5 6 r) := by
    rw [hs56.1]; exact truncLow24S_word_eq le_rfl _ hs56.2
  have ht65 : truncLow24S (167 * 65536) lo65 = word (2 ^ 24) (167 * 65536) (fun r => hsub (fk 2) (fk 1) L 6 5 r) := by
    rw [hs65.1]; exact truncLow24S_word_eq le_rfl _ hs65.2
  let wsHi : List ℕ := [mulHighN L a0 b10, mulHighN L a1 b9, mulHighN L a2 b8, mulHighN L a3 b7, mulHighN L a4 b6, mulHighN L a5 b5, mulHighN L a6 b4, mulHighN L a7 b3, mulHighN L a8 b2, mulHighN L a9 b1, mulHighN L a10 b0]
  let wsLoA : List ℕ := [mulLowPref (167 * 65536) a1 b10, mulLowPref (167 * 65536) a2 b9, mulLowPref (167 * 65536) a3 b8, mulLowPref (167 * 65536) a4 b7, lo56]
  let wsLoB : List ℕ := [lo65, mulLowPref (167 * 65536) a7 b4, mulLowPref (167 * 65536) a8 b3, mulLowPref (167 * 65536) a9 b2, mulLowPref (167 * 65536) a10 b1, mulLowPref (167 * 65536) a11 b0]
  have hok2 : (let r11 := add24SafeList (mkMask24_48 (167 * 32768)) ((wsHi ++ wsLoA) ++ wsLoB)
      if r11.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 167 r11.2) else (false, [])) = (true, blks) :=
    (computeF3B11Finish_eq_add24 (mkMask24_48 (167 * 32768)) wsHi wsLoA wsLoB).symm.trans hok
  rw [add24SafeList_trunc (M0 := 167 * 32768)] at hok2
  dsimp only [wsHi, wsLoA, wsLoB] at hok2
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, hn11_eq] at hok2
  simp only [truncLow24S_mulLowPref (167 * 65536) L _ _ hn11_le] at hok2
  rcases hr11 : add24SafeList (mkMask24_48 (167 * 32768)) [truncLow24S (167 * 65536) (mulHighN L a0 b10), truncLow24S (167 * 65536) (mulHighN L a1 b9), truncLow24S (167 * 65536) (mulHighN L a2 b8), truncLow24S (167 * 65536) (mulHighN L a3 b7), truncLow24S (167 * 65536) (mulHighN L a4 b6), truncLow24S (167 * 65536) (mulHighN L a5 b5), truncLow24S (167 * 65536) (mulHighN L a6 b4), truncLow24S (167 * 65536) (mulHighN L a7 b3), truncLow24S (167 * 65536) (mulHighN L a8 b2), truncLow24S (167 * 65536) (mulHighN L a9 b1), truncLow24S (167 * 65536) (mulHighN L a10 b0), truncLow24S (167 * 65536) (mulLowN L a1 b10), truncLow24S (167 * 65536) (mulLowN L a2 b9), truncLow24S (167 * 65536) (mulLowN L a3 b8), truncLow24S (167 * 65536) (mulLowN L a4 b7), truncLow24S (167 * 65536) lo56, truncLow24S (167 * 65536) lo65, truncLow24S (167 * 65536) (mulLowN L a7 b4), truncLow24S (167 * 65536) (mulLowN L a8 b3), truncLow24S (167 * 65536) (mulLowN L a9 b2), truncLow24S (167 * 65536) (mulLowN L a10 b1), truncLow24S (167 * 65536) (mulLowN L a11 b0)] with ⟨ok11, c11⟩
  rw [hr11] at hok2; cases ok11
  · simp at hok2
  · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok2
    have hfs_11 := add24SafeList_spec (M0 := 167 * 32768) _ [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r), fun r => hsub (fk 2) (fk 1) L 1 10 r, fun r => hsub (fk 2) (fk 1) L 2 9 r, fun r => hsub (fk 2) (fk 1) L 3 8 r, fun r => hsub (fk 2) (fk 1) L 4 7 r, fun r => hsub (fk 2) (fk 1) L 5 6 r, fun r => hsub (fk 2) (fk 1) L 6 5 r, fun r => hsub (fk 2) (fk 1) L 7 4 r, fun r => hsub (fk 2) (fk 1) L 8 3 r, fun r => hsub (fk 2) (fk 1) L 9 2 r, fun r => hsub (fk 2) (fk 1) L 10 1 r, fun r => hsub (fk 2) (fk 1) L 11 0 r] c11 (by decide) (by rw [hn11_eq]; exact (List.Forall₂.cons ⟨hp10_0_10, fun r hr => hp_0_10 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_1_9, fun r hr => hp_1_9 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_2_8, fun r hr => hp_2_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_3_7, fun r hr => hp_3_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_4_6, fun r hr => hp_4_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_5_5, fun r hr => hp_5_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_6_4, fun r hr => hp_6_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_7_3, fun r hr => hp_7_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_8_2, fun r hr => hp_8_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_9_1, fun r hr => hp_9_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_10_0, fun r hr => hp_10_0 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl11_1_10, fun r hr => hp_1_10 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_2_9, fun r hr => hp_2_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_3_8, fun r hr => hp_3_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_4_7, fun r hr => hp_4_7 r (by omega)⟩ (List.Forall₂.cons ⟨ht56, fun r hr => hs56.2 r (by omega)⟩ (List.Forall₂.cons ⟨ht65, fun r hr => hs65.2 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_7_4, fun r hr => hp_7_4 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_8_3, fun r hr => hp_8_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_9_2, fun r hr => hp_9_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_10_1, fun r hr => hp_10_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_11_0, fun r hr => hp_11_0 r (by omega)⟩ List.Forall₂.nil))))))))))))))))))))))) hr11
    rw [hn11_eq] at hfs_11
    have heq_11 : ∀ r < 167 * 65536, listFunSum [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r), fun r => hsub (fk 2) (fk 1) L 1 10 r, fun r => hsub (fk 2) (fk 1) L 2 9 r, fun r => hsub (fk 2) (fk 1) L 3 8 r, fun r => hsub (fk 2) (fk 1) L 4 7 r, fun r => hsub (fk 2) (fk 1) L 5 6 r, fun r => hsub (fk 2) (fk 1) L 6 5 r, fun r => hsub (fk 2) (fk 1) L 7 4 r, fun r => hsub (fk 2) (fk 1) L 8 3 r, fun r => hsub (fk 2) (fk 1) L 9 2 r, fun r => hsub (fk 2) (fk 1) L 10 1 r, fun r => hsub (fk 2) (fk 1) L 11 0 r] r = (fk 3) (L * 11 + r) := by
      intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 11 (by omega : r < L)]
      dsimp only [listFunSum]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      simp only [hsub_fk1_zero_right (fk 2) 0 (b := 11) (by decide) r]
      generalize hsub (fk 2) (fk 1) L = H_sub; ring
    exact ⟨c11, ⟨hfs_11.1.trans (word_congr heq_11), fun r hr => by rw [← heq_11 r hr]; exact hfs_11.2 r hr⟩, hok2.symm⟩

theorem f3_valid :
    (f3_partA.val.1.1 = ∑ r ∈ range L, ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r ∧
     f3_partA.val.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r) ∧
    (f3_partA.val.2.1.1 = ∑ r ∈ range (initPos3Up - 8 * L), fk 3 (L * 8 + r) ∧ f3_partA.val.2.1.2 = ∑ r ∈ range (initPos3Up - 8 * L), r * fk 3 (L * 8 + r)) ∧
    (f3_partA.val.2.2.1.1 = ∑ r ∈ range (initPos3Lo - 8 * L), fk 3 (L * 8 + r) ∧ f3_partA.val.2.2.1.2 = ∑ r ∈ range (initPos3Lo - 8 * L), r * fk 3 (L * 8 + r)) ∧
    Mac47.StreamProfile.Stream24.Valid (fk 3) ⟨65536, st3Base, f3_partA.val.2.2.2 ++ f3_partB.val.2⟩ ∧ (f3_partA.val.2.2.2 ++ f3_partB.val.2).length = 860 := by
  obtain ⟨hpq7, hpu, hpl, c8, c9, hc8, hc9, hblksA⟩ := f3_partA_v
  have hp := ok_cb_f3_pairs.down; simp only [Bool.and_eq_true] at hp
  have hp48 := ok_cb_f3_48.down; simp only [Bool.and_eq_true] at hp48
  have hok10 : computeF3B10 (mkMask24_48 (L / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10 = (true, f3_b10.val.2) :=
    (congrArg (fun m => computeF3B10 m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10) cachedM24L.property.symm).trans ((dropSeq2 f3_b10.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c10, hc10, hblks10⟩ := computeF3B10_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v f2_10_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_8_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_7_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_5_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_6_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 p1_10_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_8_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_7_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_5_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_6_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_10_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.2) hok10
  have hls56 : mul24SafePref (167 * 32768) (mkMask24_48 (167 * 32768)) f2_5 baseData.h1_6 = (true, f3_b11_56.val.2) :=
    (congrArg (fun m => mul24SafePref (167 * 32768) m f2_5 baseData.h1_6) cachedM24_167_eq.symm).trans ((dropSeq2 f3_b11_56.property).symm.trans (prod_true_eq rfl))
  have hls65 : mul24SafePref (167 * 32768) (mkMask24_48 (167 * 32768)) f2_6 baseData.h1_5 = (true, f3_b11_65.val.2) :=
    (congrArg (fun m => mul24SafePref (167 * 32768) m f2_6 baseData.h1_5) cachedM24_167_eq.symm).trans ((dropSeq2 f3_b11_65.property).symm.trans (prod_true_eq rfl))
  have hok11 : computeF3B11Finish (mkMask24_48 (167 * 32768))
      (computeF3B11Hi (mkMask24_48 (167 * 32768)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)
      (sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [mulLowPref (167 * 65536) f2_1 baseData.h1_10, mulLowPref (167 * 65536) f2_2 baseData.h1_9, mulLowPref (167 * 65536) f2_3 baseData.h1_8, mulLowPref (167 * 65536) f2_4 baseData.h1_7, f3_b11_56.val.2])
      (sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [f3_b11_65.val.2, mulLowPref (167 * 65536) f2_7 baseData.h1_4, mulLowPref (167 * 65536) f2_8 baseData.h1_3, mulLowPref (167 * 65536) f2_9 baseData.h1_2, mulLowPref (167 * 65536) f2_10 baseData.h1_1, mulLowPref (167 * 65536) f2_11 baseData.h1_0])
      true true = (true, f3_b11.val.2) := by
    have hm := cachedM24_167_eq.symm
    have hhi : computeF3B11Hi (mkMask24_48 (167 * 32768)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10 = f3_b11_hi.val :=
      (congrArg (fun m => computeF3B11Hi m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10) hm).trans (dropSeq2 f3_b11_hi.property).symm
    have hloA : sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [mulLowPref (167 * 65536) f2_1 baseData.h1_10, mulLowPref (167 * 65536) f2_2 baseData.h1_9, mulLowPref (167 * 65536) f2_3 baseData.h1_8, mulLowPref (167 * 65536) f2_4 baseData.h1_7, f3_b11_56.val.2] = f3_b11_loA.val :=
      (congrArg (fun m => sumEvenOdd48Bind m 0 0 [mulLowPref (167 * 65536) f2_1 baseData.h1_10, mulLowPref (167 * 65536) f2_2 baseData.h1_9, mulLowPref (167 * 65536) f2_3 baseData.h1_8, mulLowPref (167 * 65536) f2_4 baseData.h1_7, f3_b11_56.val.2]) hm).trans (dropSeq2 f3_b11_loA.property).symm
    have hloB : sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [f3_b11_65.val.2, mulLowPref (167 * 65536) f2_7 baseData.h1_4, mulLowPref (167 * 65536) f2_8 baseData.h1_3, mulLowPref (167 * 65536) f2_9 baseData.h1_2, mulLowPref (167 * 65536) f2_10 baseData.h1_1, mulLowPref (167 * 65536) f2_11 baseData.h1_0] = f3_b11_loB.val :=
      (congrArg (fun m => sumEvenOdd48Bind m 0 0 [f3_b11_65.val.2, mulLowPref (167 * 65536) f2_7 baseData.h1_4, mulLowPref (167 * 65536) f2_8 baseData.h1_3, mulLowPref (167 * 65536) f2_9 baseData.h1_2, mulLowPref (167 * 65536) f2_10 baseData.h1_1, mulLowPref (167 * 65536) f2_11 baseData.h1_0]) hm).trans (dropSeq2 f3_b11_loB.property).symm
    have h1 : computeF3B11Finish (mkMask24_48 (167 * 32768))
        (computeF3B11Hi (mkMask24_48 (167 * 32768)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)
        (sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [mulLowPref (167 * 65536) f2_1 baseData.h1_10, mulLowPref (167 * 65536) f2_2 baseData.h1_9, mulLowPref (167 * 65536) f2_3 baseData.h1_8, mulLowPref (167 * 65536) f2_4 baseData.h1_7, f3_b11_56.val.2])
        (sumEvenOdd48Bind (mkMask24_48 (167 * 32768)) 0 0 [f3_b11_65.val.2, mulLowPref (167 * 65536) f2_7 baseData.h1_4, mulLowPref (167 * 65536) f2_8 baseData.h1_3, mulLowPref (167 * 65536) f2_9 baseData.h1_2, mulLowPref (167 * 65536) f2_10 baseData.h1_1, mulLowPref (167 * 65536) f2_11 baseData.h1_0])
        true true =
      computeF3B11Finish cachedM24_167.val f3_b11_hi.val f3_b11_loA.val f3_b11_loB.val f3_b11_56.val.1 f3_b11_65.val.1 :=
      congr (congr (congr (congr (congr (congrArg computeF3B11Finish hm) hhi) hloA) hloB) (rfl : true = f3_b11_56.val.1)) (rfl : true = f3_b11_65.val.1)
    exact h1.trans ((dropSeq2 f3_b11.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c11, hc11, hblks11⟩ := computeF3B11_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v f2_10_v f2_11_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (pair_sub_bound_lim (2 ^ 48) (by decide) f2_5_ppq.1 p1_6_v hp48.1) (pair_sub_bound_lim (2 ^ 48) (by decide) f2_6_ppq.1 p1_5_v hp48.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 p1_10_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_8_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_7_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_5_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_6_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_10_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_10_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_8_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_4_v hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_3_v hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_2_v hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_10_ppq.1 p1_1_v hp.1.2) (pair_sub_bound_coarsen8 (by decide) f2_11_prof p1_0_v hp.2) hls56 hls65 hok11
  have hblksB : f3_partB.val.2 = Mac47.StreamProfile.splitRange24 65536 0 316 c10 ++ Mac47.StreamProfile.splitRange24 65536 0 167 c11 := by
    change f3_b10.val.2 ++ f3_b11.val.2 = _; rw [hblks10, hblks11]
  have hs12 := stream24_valid_of_2 (f := fk 3) (chunkLen := L) (nBlks := 316) (c := 8) (blockBins := 65536) (startBlk := 255) (n1 := 61) (n2 := 316) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc8 hc9
  dsimp only at hs12
  have hs3 := stream24_valid_of_splitRange (f := fk 3) (chunkLen := L) (nBlks := 316) (baseIdx := L * 10) (blockBins := 65536) (startBlk := 0) (count := 316) (by decide) (by decide) (by decide) (by decide) hc10.2
  rw [← hc10.1] at hs3; dsimp only at hs3
  have hs4 := stream24_valid_of_splitRange (f := fk 3) (chunkLen := 167 * 65536) (nBlks := 167) (baseIdx := L * 11) (blockBins := 65536) (startBlk := 0) (count := 167) rfl (by decide) (by decide) (by decide) hc11.2
  rw [← hc11.1] at hs4; dsimp only at hs4
  have hbase1 : L * 8 + 255 * 65536 = st3Base := by decide
  have hL_eq : L = 316 * 65536 := by decide
  have hbase2 : st3Base + 377 * 65536 = L * 10 := by decide
  have hbase3 : L * 10 + 483 * 65536 = st3Base + (377 + 483) * 65536 := by decide
  rw [hbase1] at hs12
  have hs34 : Mac47.StreamProfile.Stream24.Valid (fk 3) ⟨65536, L * 10, Mac47.StreamProfile.splitRange24 65536 0 316 c10 ++ Mac47.StreamProfile.splitRange24 65536 0 167 c11⟩ := by
    apply stream24_valid_append (n1 := 316) (n2 := 167) (by decide)
    · refine ⟨hs3.1, fun k hk => ?_⟩
      simpa only [Nat.zero_add] using hs3.2 k hk
    · refine ⟨hs4.1, fun k hk => ?_⟩
      rw [hs4.2 k hk]; apply word_congr; intro r _
      apply congrArg (fk 3); omega
    · intro i hlo hhi
      by_cases hi10 : i < L * 10 + L
      · have h1 := hc10.2 (i - L * 10) (by omega)
        rwa [show L * 10 + (i - L * 10) = i by omega] at h1
      · have h2 := hc11.2 (i - L * 11) (by omega)
        rwa [show L * 11 + (i - L * 11) = i by omega] at h2
  have hst : Mac47.StreamProfile.Stream24.Valid (fk 3) ⟨65536, st3Base, f3_partA.val.2.2.2 ++ f3_partB.val.2⟩ := by
    rw [hblksA, hblksB]
    apply stream24_valid_append (n1 := 377) (n2 := 483) (by decide)
    · refine ⟨hs12.2, fun k hk => ?_⟩
      exact hs12.1.2.2 k (by rw [hs12.2]; exact hk)
    · refine ⟨by rw [List.length_append, hs3.1, hs4.1], fun k hk => ?_⟩
      have h := hs34.2.2 k (by dsimp only; rw [List.length_append, hs3.1, hs4.1]; exact hk)
      dsimp only at h
      rw [h]; apply word_congr; intro r _
      apply congrArg (fk 3); omega
    · intro i hlo hhi
      by_cases hi12 : i < st3Base + 377 * 65536
      · exact hs12.1.2.1 i hlo (by rw [hs12.2]; exact hi12)
      · exact hs34.2.1 i (by dsimp only; rw [← hbase2]; exact Nat.le_of_not_lt hi12) (by dsimp only; rw [List.length_append, hs3.1, hs4.1, show (316 : ℕ) + 167 = 483 from rfl, hbase3]; exact hhi)
  have hlen : (f3_partA.val.2.2.2 ++ f3_partB.val.2).length = 860 := by
    rw [hblksA, hblksB, List.length_append, hs12.2, List.length_append, hs3.1, hs4.1]
  exact ⟨hpq7, hpu, hpl, hst, hlen⟩


end Mac47.Exec2
end
