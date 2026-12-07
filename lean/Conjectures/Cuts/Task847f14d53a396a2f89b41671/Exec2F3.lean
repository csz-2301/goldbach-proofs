import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3h
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3A2
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3B
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3C

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f3_c11_pref : PLift ((M847f.StreamProfile.checkBands (2 ^ 24) 84 f2_5_ps p1_6_ps && M847f.StreamProfile.checkBands (2 ^ 24) 84 f2_6_ps p1_5_ps) = true) := ⟨by decide +kernel⟩
def computeF3PartD (m24N hi a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ) : Bool × List ℕ :=
  mapOk (M847f.StreamProfile.splitRange24 65536 0 167) [] (add24SafeListFast m24N [hi, mulLowN (167 * 65536) (truncLow24S (167 * 65536) a1) (truncLow24S (167 * 65536) b10), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a2) (truncLow24S (167 * 65536) b9), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a3) (truncLow24S (167 * 65536) b8), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a4) (truncLow24S (167 * 65536) b7), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a5) (truncLow24S (167 * 65536) b6), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a6) (truncLow24S (167 * 65536) b5), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a7) (truncLow24S (167 * 65536) b4), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a8) (truncLow24S (167 * 65536) b3), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a9) (truncLow24S (167 * 65536) b2), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a10) (truncLow24S (167 * 65536) b1), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a11) (truncLow24S (167 * 65536) b0)])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_partD : {v : Bool × List ℕ // v = seqVal2 ok_cb_f3_c11_pref (computeF3PartD m24F3C11.val f3_d_hi.val.2 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 f2_11 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f3_st_blks : List ℕ := (f3_partA2.val.2.2 ++ f3_partB_blk.val) ++ (f3_partC.val.2 ++ f3_partD.val.2)


-- ==================== Theorems ====================
theorem computeF3PartD_sound {hi a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ} {blks : List ℕ}
    (hhi : hi = word (2 ^ 24) (167 * 65536) (listFunSum [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)]) ∧ ∀ r < (167 * 65536), listFunSum [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)] r < 2 ^ 24)
    (ha1 : Chunk24 L (fk 2) 1 a1)
    (ha2 : Chunk24 L (fk 2) 2 a2)
    (ha3 : Chunk24 L (fk 2) 3 a3)
    (ha4 : Chunk24 L (fk 2) 4 a4)
    (ha5 : Chunk24 L (fk 2) 5 a5)
    (ha6 : Chunk24 L (fk 2) 6 a6)
    (ha7 : Chunk24 L (fk 2) 7 a7)
    (ha8 : Chunk24 L (fk 2) 8 a8)
    (ha9 : Chunk24 L (fk 2) 9 a9)
    (ha10 : Chunk24 L (fk 2) 10 a10)
    (ha11 : Chunk24 L (fk 2) 11 a11)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6)
    (hb7 : Chunk24 L (fk 1) 7 b7)
    (hb8 : Chunk24 L (fk 1) 8 b8)
    (hb9 : Chunk24 L (fk 1) 9 b9)
    (hb10 : Chunk24 L (fk 1) 10 b10)
    (hp_5_6 : ∀ k < (167 * 65536), hsub (fk 2) (fk 1) L 5 6 k < 2 ^ 24)
    (hp_6_5 : ∀ k < (167 * 65536), hsub (fk 2) (fk 1) L 6 5 k < 2 ^ 24)
    (hp_1_10 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 1 10 k < 2 ^ 24)
    (hp_2_9 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 2 9 k < 2 ^ 24)
    (hp_3_8 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 3 8 k < 2 ^ 24)
    (hp_4_7 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 4 7 k < 2 ^ 24)
    (hp_7_4 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 7 4 k < 2 ^ 24)
    (hp_8_3 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 8 3 k < 2 ^ 24)
    (hp_9_2 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 9 2 k < 2 ^ 24)
    (hp_10_1 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 10 1 k < 2 ^ 24)
    (hp_11_0 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 11 0 k < 2 ^ 24)
    (hok : computeF3PartD (mkMask24_48 ((167 * 65536) / 2)) hi a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 = (true, blks)) :
    ∃ c11, Prefix24 (167 * 65536) L (fk 3) 11 c11 ∧ blks = M847f.StreamProfile.splitRange24 65536 0 167 c11 := by
  unfold computeF3PartD at hok
  have hconv_eq : ∀ k, fk 3 k = M847f.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hNL : (167 * 65536) ≤ L := by decide
  have hl11_1_10 := mulLowN_trunc_spec_sub hNL ha1 hb10 (fun k hk => hp_1_10 k (by omega))
  have hl11_2_9 := mulLowN_trunc_spec_sub hNL ha2 hb9 (fun k hk => hp_2_9 k (by omega))
  have hl11_3_8 := mulLowN_trunc_spec_sub hNL ha3 hb8 (fun k hk => hp_3_8 k (by omega))
  have hl11_4_7 := mulLowN_trunc_spec_sub hNL ha4 hb7 (fun k hk => hp_4_7 k (by omega))
  have hl11_5_6 := mulLowN_trunc_spec_sub hNL ha5 hb6 hp_5_6
  have hl11_6_5 := mulLowN_trunc_spec_sub hNL ha6 hb5 hp_6_5
  have hl11_7_4 := mulLowN_trunc_spec_sub hNL ha7 hb4 (fun k hk => hp_7_4 k (by omega))
  have hl11_8_3 := mulLowN_trunc_spec_sub hNL ha8 hb3 (fun k hk => hp_8_3 k (by omega))
  have hl11_9_2 := mulLowN_trunc_spec_sub hNL ha9 hb2 (fun k hk => hp_9_2 k (by omega))
  have hl11_10_1 := mulLowN_trunc_spec_sub hNL ha10 hb1 (fun k hk => hp_10_1 k (by omega))
  have hl11_11_0 := mulLowN_trunc_spec_sub hNL ha11 hb0 (fun k hk => hp_11_0 k (by omega))
  obtain ⟨hr11, hblks⟩ := mapOk_eq_true hok
  set c11 := (add24SafeListFast (mkMask24_48 ((167 * 65536) / 2)) [hi, mulLowN (167 * 65536) (truncLow24S (167 * 65536) a1) (truncLow24S (167 * 65536) b10), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a2) (truncLow24S (167 * 65536) b9), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a3) (truncLow24S (167 * 65536) b8), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a4) (truncLow24S (167 * 65536) b7), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a5) (truncLow24S (167 * 65536) b6), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a6) (truncLow24S (167 * 65536) b5), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a7) (truncLow24S (167 * 65536) b4), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a8) (truncLow24S (167 * 65536) b3), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a9) (truncLow24S (167 * 65536) b2), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a10) (truncLow24S (167 * 65536) b1), mulLowN (167 * 65536) (truncLow24S (167 * 65536) a11) (truncLow24S (167 * 65536) b0)]).2
  rw [add24SafeListFast_eq] at hr11
  have h2L_11 : 2 * ((167 * 65536) / 2) = (167 * 65536) := by decide
  have hfs_11 := add24SafeList_spec (M0 := ((167 * 65536) / 2)) _ [listFunSum [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)], fun r => hsub (fk 2) (fk 1) L 1 10 r, fun r => hsub (fk 2) (fk 1) L 2 9 r, fun r => hsub (fk 2) (fk 1) L 3 8 r, fun r => hsub (fk 2) (fk 1) L 4 7 r, fun r => hsub (fk 2) (fk 1) L 5 6 r, fun r => hsub (fk 2) (fk 1) L 6 5 r, fun r => hsub (fk 2) (fk 1) L 7 4 r, fun r => hsub (fk 2) (fk 1) L 8 3 r, fun r => hsub (fk 2) (fk 1) L 9 2 r, fun r => hsub (fk 2) (fk 1) L 10 1 r, fun r => hsub (fk 2) (fk 1) L 11 0 r] c11 (by decide) (by rw [h2L_11]; exact (List.Forall₂.cons hhi (List.Forall₂.cons ⟨hl11_1_10, fun r hr => hp_1_10 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_2_9, fun r hr => hp_2_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_3_8, fun r hr => hp_3_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_4_7, fun r hr => hp_4_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_5_6, fun r hr => hp_5_6 r hr⟩ (List.Forall₂.cons ⟨hl11_6_5, fun r hr => hp_6_5 r hr⟩ (List.Forall₂.cons ⟨hl11_7_4, fun r hr => hp_7_4 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_8_3, fun r hr => hp_8_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_9_2, fun r hr => hp_9_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_10_1, fun r hr => hp_10_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl11_11_0, fun r hr => hp_11_0 r (by omega)⟩ List.Forall₂.nil))))))))))))) hr11
  rw [h2L_11] at hfs_11
  have heq_11 : ∀ r < (167 * 65536), listFunSum [listFunSum [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)], fun r => hsub (fk 2) (fk 1) L 1 10 r, fun r => hsub (fk 2) (fk 1) L 2 9 r, fun r => hsub (fk 2) (fk 1) L 3 8 r, fun r => hsub (fk 2) (fk 1) L 4 7 r, fun r => hsub (fk 2) (fk 1) L 5 6 r, fun r => hsub (fk 2) (fk 1) L 6 5 r, fun r => hsub (fk 2) (fk 1) L 7 4 r, fun r => hsub (fk 2) (fk 1) L 8 3 r, fun r => hsub (fk 2) (fk 1) L 9 2 r, fun r => hsub (fk 2) (fk 1) L 10 1 r, fun r => hsub (fk 2) (fk 1) L 11 0 r] r = (fk 3) (L * 11 + r) := by
    intro r hr; have hrL : r < L := lt_of_lt_of_le hr (by decide : (167 * 65536) ≤ L)
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 11 hrL]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (11 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_fk1_zero_right (fk 2) 0 (b := 11) (by decide) r]
    generalize hsub (fk 2) (fk 1) L = H_sub; try ring
  have hc11 : Prefix24 (167 * 65536) L (fk 3) 11 c11 := ⟨hfs_11.1.trans (word_congr heq_11), fun r hr => by rw [← heq_11 r hr]; exact hfs_11.2 r hr⟩
  exact ⟨c11, hc11, hblks⟩

theorem f3_valid :
    (f3_partA.val.1 = ∑ r ∈ range L, ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r ∧
     f3_partA.val.2 = ∑ r ∈ range L, r * ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r) ∧
    (f3_partA2.val.1.1 = ∑ r ∈ range (initPos3Up - 8 * L), fk 3 (L * 8 + r) ∧ f3_partA2.val.1.2 = ∑ r ∈ range (initPos3Up - 8 * L), r * fk 3 (L * 8 + r)) ∧
    (f3_partA2.val.2.1.1 = ∑ r ∈ range (initPos3Lo - 8 * L), fk 3 (L * 8 + r) ∧ f3_partA2.val.2.1.2 = ∑ r ∈ range (initPos3Lo - 8 * L), r * fk 3 (L * 8 + r)) ∧
    M847f.StreamProfile.Stream24.Valid (fk 3) ⟨65536, st3Base, f3_st_blks⟩ ∧ f3_st_blks.length = 860 := by
  have hpq7 := computeF3PartA_sound cachedProfileCtx_valid f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 fk3_lt24_10
  rw [← dropSeq2 f3_partA.property] at hpq7
  have hA2hi := computeF3A2Hi_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 fk3_lt24_10
  rw [← dropSeq2 f3_a2_hi.property] at hA2hi
  have hA2 := computeF3PartA2_sound cachedProfileCtx_valid hA2hi f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 fk3_lt24_10
  rw [← dropSeq2 f3_partA2.property] at hA2
  obtain ⟨hpu, hpl, c8, hc8, hblksA⟩ := hA2
  have hBhi := computeF3BHi_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 fk3_lt24_10
  rw [← dropSeq2 f3_b_hi.property] at hBhi
  have hB := computeF3PartB_sound hBhi f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 fk3_lt24_10
  rw [← dropSeq2 f3_partB_blk.property] at hB
  obtain ⟨c9, hc9, hblksB⟩ := hB
  have hp := ok_cb_f3_pairs.down; simp only [Bool.and_eq_true] at hp
  have hpp := ok_cb_f3_c11_pref.down; simp only [Bool.and_eq_true] at hpp
  have hokChi : computeF3CHi (mkMask24_48 (L / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 = (true, f3_c_hi.val.2) :=
    (congrArg (fun m => computeF3CHi m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9) cachedM24L.property.symm).trans ((dropSeq2 f3_c_hi.property).symm.trans (prod_true_eq rfl))
  have hChi := computeF3CHi_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_8_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_7_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_5_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_6_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) hokChi
  have hokC : computeF3PartC (mkMask24_48 (L / 2)) f3_c_hi.val.2 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10 = (true, f3_partC.val.2) :=
    (congrArg (fun m => computeF3PartC m f3_c_hi.val.2 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10) cachedM24L.property.symm).trans ((dropSeq2 f3_partC.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c10, hc10, hblksC⟩ := computeF3PartC_sound hChi f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v f2_10_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 p1_10_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_8_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_7_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_5_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_6_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_10_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.2) hokC
  have hokDhi : computeF3DHi (mkMask24_48 ((167 * 65536) / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10 = (true, f3_d_hi.val.2) :=
    (congrArg (fun m => computeF3DHi m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10) m24F3C11.property.symm).trans ((dropSeq2 f3_d_hi.property).symm.trans (prod_true_eq rfl))
  have hDhi := computeF3DHi_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v f2_10_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 p1_10_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_8_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_7_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_5_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_6_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_10_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.2) hokDhi
  have hokD : computeF3PartD (mkMask24_48 ((167 * 65536) / 2)) f3_d_hi.val.2 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 f2_11 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10 = (true, f3_partD.val.2) :=
    (congrArg (fun m => computeF3PartD m f3_d_hi.val.2 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 f2_11 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10) m24F3C11.property.symm).trans ((dropSeq2 f3_partD.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c11, hc11, hblksD⟩ := computeF3PartD_sound hDhi f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v f2_10_v f2_11_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 84 (by decide) (by decide) f2_5_ppq.1 p1_6_v hpp.1 k (lt_of_lt_of_le hk (by decide : (167 * 65536) ≤ 84 * LP))) (fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 84 (by decide) (by decide) f2_6_ppq.1 p1_5_v hpp.2 k (lt_of_lt_of_le hk (by decide : (167 * 65536) ≤ 84 * LP))) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 p1_10_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 p1_9_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 p1_8_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_4_ppq.1 p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_7_ppq.1 p1_4_v hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_8_ppq.1 p1_3_v hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_9_ppq.1 p1_2_v hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_10_ppq.1 p1_1_v hp.1.2) (pair_sub_bound_coarsen8 (by decide) f2_11_prof p1_0_v hp.2) hokD
  have hst := stream24_valid_of_4_pref (f := fk 3) (chunkLen := L) (nBlks := 316) (c := 8) (blockBins := 65536) (startBlk := 255) (n1 := 61) (n4 := 167) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc8 hc9 hc10 hc11
  have hbase : L * 8 + 255 * 65536 = st3Base := by dsimp [st3Base]; ring
  have hlist : f3_st_blks = (M847f.StreamProfile.splitRange24 65536 255 61 c8 ++ M847f.StreamProfile.splitRange24 65536 0 316 c9) ++ (M847f.StreamProfile.splitRange24 65536 0 316 c10 ++ M847f.StreamProfile.splitRange24 65536 0 167 c11) :=
    congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hblksA hblksB) (congrArg₂ (· ++ ·) hblksC hblksD)
  dsimp only at hst; rw [hbase, ← hlist] at hst
  exact ⟨hpq7, hpu, hpl, hst.1, hst.2⟩


end M847f.Exec2
end
