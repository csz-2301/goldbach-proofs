import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F2a

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def mapOk {α β : Type} (f : α → β) (d : β) : Bool × α → Bool × β
  | (true, v) => (true, f v)
  | (false, _) => (false, d)
def bindOk {α β : Type} (d : β) (p : Bool × α) (k : α → Bool × β) : Bool × β :=
  match p with | (true, v) => k v | (false, _) => (false, d)
def add24Safe2 (m24 : ℕ) (ws2 ws1 : List ℕ) : Bool × ℕ :=
  let hiMask := m24 <<< 24
  match sumEvenOdd48Fast m24 ws2, sumEvenOdd48Fast m24 ws1 with
  | (e2, o2), (e1, o1) =>
    let e := 2 * e2 + e1
    let o := 2 * o2 + o1
    if (e &&& hiMask) == 0 && (o &&& hiMask) == 0 then (true, e + (o <<< 24)) else (false, 0)
def computeF2C13 (m24 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ) : Bool × List ℕ :=
  mapOk (M847f.StreamProfile.splitRange24 65536 0 237) [] (add24Safe2 m24 [mulHighN L w2 w10, mulHighN L w3 w9, mulHighN L w4 w8, mulHighN L w5 w7, mulLowN L w3 w10, mulLowN L w4 w9, mulLowN L w5 w8, mulLowN L w6 w7] [mulHighN L w6 w6])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_c13_blks : {v : Bool × List ℕ // v = seqVal2 f2_c12_blks.val (computeF2C13 cachedM24L.val baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f2_st2_tail : {v : Bool × List ℕ // v = (true, f2_c12_blks.val ++ f2_c13_blks.val.2)} := ⟨_, rfl⟩


-- ==================== Theorems ====================
theorem mapOk_eq_true {α β : Type} {f : α → β} {d : β} {p : Bool × α} {y : β}
    (h : mapOk f d p = (true, y)) : p = (true, p.2) ∧ y = f p.2 := by
  rcases p with ⟨b, a⟩; cases b
  · simp [mapOk] at h
  · simp [mapOk] at h; exact ⟨rfl, h.symm⟩
theorem bindOk_eq_true {α β : Type} {d : β} {p : Bool × α} {k : α → Bool × β} {y : β}
    (h : bindOk d p k = (true, y)) : p = (true, p.2) ∧ k p.2 = (true, y) := by
  rcases p with ⟨b, a⟩; cases b
  · simp [bindOk] at h
  · simp [bindOk] at h; exact ⟨rfl, h⟩
theorem sumEvenOdd48_append (m24 : ℕ) (as bs : List ℕ) :
    sumEvenOdd48 m24 (as ++ bs) =
      ((sumEvenOdd48 m24 as).1 + (sumEvenOdd48 m24 bs).1,
       (sumEvenOdd48 m24 as).2 + (sumEvenOdd48 m24 bs).2) := by
  induction as with
  | nil => simp [sumEvenOdd48]
  | cons w ws ih =>
    simp only [List.cons_append, sumEvenOdd48, ih]
    exact Prod.ext (by omega) (by omega)
theorem add24Safe2_eq (m24 : ℕ) (ws2 ws1 : List ℕ) :
    add24Safe2 m24 ws2 ws1 = add24SafeList m24 (ws2 ++ ws2 ++ ws1) := by
  unfold add24Safe2 add24SafeList
  rw [sumEvenOdd48Fast_eq, sumEvenOdd48Fast_eq, sumEvenOdd48_append, sumEvenOdd48_append]
  rcases sumEvenOdd48 m24 ws2 with ⟨e2, o2⟩
  rcases sumEvenOdd48 m24 ws1 with ⟨e1, o1⟩
  dsimp only
  rw [show e2 + e2 + e1 = 2 * e2 + e1 by omega, show o2 + o2 + o1 = 2 * o2 + o1 by omega]

theorem computeF2C13_sound {w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ} {blks : List ℕ}
    (hw2 : Chunk24 L (fk 1) 2 w2)
    (hw3 : Chunk24 L (fk 1) 3 w3)
    (hw4 : Chunk24 L (fk 1) 4 w4)
    (hw5 : Chunk24 L (fk 1) 5 w5)
    (hw6 : Chunk24 L (fk 1) 6 w6)
    (hw7 : Chunk24 L (fk 1) 7 w7)
    (hw8 : Chunk24 L (fk 1) 8 w8)
    (hw9 : Chunk24 L (fk 1) 9 w9)
    (hw10 : Chunk24 L (fk 1) 10 w10)
    (hp_2_10 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 2 10 k < 2 ^ 24)
    (hp_3_9 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 3 9 k < 2 ^ 24)
    (hp_4_8 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 4 8 k < 2 ^ 24)
    (hp_5_7 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 5 7 k < 2 ^ 24)
    (hp_6_6 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 6 6 k < 2 ^ 24)
    (hp_3_10 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 3 10 k < 2 ^ 24)
    (hp_4_9 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 4 9 k < 2 ^ 24)
    (hp_5_8 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 5 8 k < 2 ^ 24)
    (hp_6_7 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 6 7 k < 2 ^ 24)
    (hok : computeF2C13 (mkMask24_48 (L / 2)) w2 w3 w4 w5 w6 w7 w8 w9 w10 = (true, blks)) :
    ∃ c13, Chunk24 L (fk 2) 13 c13 ∧ blks = M847f.StreamProfile.splitRange24 65536 0 237 c13 := by
  unfold computeF2C13 at hok
  have hconv_eq : ∀ k, fk 2 k = M847f.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
  have hp12_2_10 := mulHighN_spec_sub hw2.1 hw10.1 hp_2_10
  have hp12_3_9 := mulHighN_spec_sub hw3.1 hw9.1 hp_3_9
  have hp12_4_8 := mulHighN_spec_sub hw4.1 hw8.1 hp_4_8
  have hp12_5_7 := mulHighN_spec_sub hw5.1 hw7.1 hp_5_7
  have hp12_6_6 := mulHighN_spec_sub hw6.1 hw6.1 hp_6_6
  have hl13_3_10 := mulLowN_spec_sub hw3.1 hw10.1 (fun k hk => hp_3_10 k (by omega))
  have hl13_4_9 := mulLowN_spec_sub hw4.1 hw9.1 (fun k hk => hp_4_9 k (by omega))
  have hl13_5_8 := mulLowN_spec_sub hw5.1 hw8.1 (fun k hk => hp_5_8 k (by omega))
  have hl13_6_7 := mulLowN_spec_sub hw6.1 hw7.1 (fun k hk => hp_6_7 k (by omega))
  obtain ⟨hr13, hblks⟩ := mapOk_eq_true hok
  set c13 := (add24Safe2 (mkMask24_48 (L / 2)) [mulHighN L w2 w10, mulHighN L w3 w9, mulHighN L w4 w8, mulHighN L w5 w7, mulLowN L w3 w10, mulLowN L w4 w9, mulLowN L w5 w8, mulLowN L w6 w7] [mulHighN L w6 w6]).2
  rw [add24Safe2_eq] at hr13
  rw [show ([mulHighN L w2 w10, mulHighN L w3 w9, mulHighN L w4 w8, mulHighN L w5 w7, mulLowN L w3 w10, mulLowN L w4 w9, mulLowN L w5 w8, mulLowN L w6 w7] ++ [mulHighN L w2 w10, mulHighN L w3 w9, mulHighN L w4 w8, mulHighN L w5 w7, mulLowN L w3 w10, mulLowN L w4 w9, mulLowN L w5 w8, mulLowN L w6 w7] ++ [mulHighN L w6 w6]) = [mulHighN L w2 w10, mulHighN L w3 w9, mulHighN L w4 w8, mulHighN L w5 w7, mulLowN L w3 w10, mulLowN L w4 w9, mulLowN L w5 w8, mulLowN L w6 w7, mulHighN L w2 w10, mulHighN L w3 w9, mulHighN L w4 w8, mulHighN L w5 w7, mulLowN L w3 w10, mulLowN L w4 w9, mulLowN L w5 w8, mulLowN L w6 w7, mulHighN L w6 w6] from rfl] at hr13
  have h2L_13 : 2 * (L / 2) = L := by decide
  have hfs_13 := add24SafeList_spec (M0 := (L / 2)) _ [fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 6 7 r, fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 6 7 r, fun r => hsub (fk 1) (fk 1) L 6 6 (L + r)] c13 (by decide) (by rw [h2L_13]; exact (List.Forall₂.cons ⟨hp12_2_10, fun r hr => hp_2_10 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp12_3_9, fun r hr => hp_3_9 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp12_4_8, fun r hr => hp_4_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp12_5_7, fun r hr => hp_5_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl13_3_10, fun r hr => hp_3_10 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_4_9, fun r hr => hp_4_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_5_8, fun r hr => hp_5_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_6_7, fun r hr => hp_6_7 r (by omega)⟩ (List.Forall₂.cons ⟨hp12_2_10, fun r hr => hp_2_10 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp12_3_9, fun r hr => hp_3_9 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp12_4_8, fun r hr => hp_4_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp12_5_7, fun r hr => hp_5_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl13_3_10, fun r hr => hp_3_10 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_4_9, fun r hr => hp_4_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_5_8, fun r hr => hp_5_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_6_7, fun r hr => hp_6_7 r (by omega)⟩ (List.Forall₂.cons ⟨hp12_6_6, fun r hr => hp_6_6 (L + r) (by omega)⟩ List.Forall₂.nil)))))))))))))))))) hr13
  rw [h2L_13] at hfs_13
  have heq_13 : ∀ r < L, listFunSum [fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 6 7 r, fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 6 7 r, fun r => hsub (fk 1) (fk 1) L 6 6 (L + r)] r = (fk 2) (L * 13 + r) := by
    intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 13 hr]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (13 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_fk1_zero_right (fk 1) 0 (b := 13) (by decide) r, hsub_fk1_zero_right (fk 1) 1 (b := 12) (by decide) r, hsub_fk1_zero_right (fk 1) 2 (b := 11) (by decide) r, hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 2 r, hsub_fk1_zero_left (fk 1) (a := 12) (by decide) 1 r, hsub_fk1_zero_left (fk 1) (a := 13) (by decide) 0 r, hsub_fk1_zero_right (fk 1) 0 (b := 12) (by decide) (L + r), hsub_fk1_zero_right (fk 1) 1 (b := 11) (by decide) (L + r), hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 1 (L + r), hsub_fk1_zero_left (fk 1) (a := 12) (by decide) 0 (L + r), hsub_sym (fk 1) L 7 6 r, hsub_sym (fk 1) L 8 5 r, hsub_sym (fk 1) L 9 4 r, hsub_sym (fk 1) L 10 3 r, hsub_sym (fk 1) L 7 5 (L + r), hsub_sym (fk 1) L 8 4 (L + r), hsub_sym (fk 1) L 9 3 (L + r), hsub_sym (fk 1) L 10 2 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  have hc13 : Chunk24 L (fk 2) 13 c13 := ⟨hfs_13.1.trans (word_congr heq_13), fun r hr => by rw [← heq_13 r hr]; exact hfs_13.2 r hr⟩
  exact ⟨c13, hc13, hblks⟩

theorem f2_st2_valid : M847f.StreamProfile.Stream24.Valid (fk 2) ⟨65536, st2Base, st2_11_blks.val ++ f2_st2_tail.val.2⟩ ∧ (st2_11_blks.val ++ f2_st2_tail.val.2).length = 860 := by
  have hp := ok_cb_f2_p13.down; simp only [Bool.and_eq_true] at hp
  obtain ⟨c12, hc12, hblks12⟩ := computeF2C12_sound h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 fk2_lt24_13 (pair_sub_bound_coarsen8 (by decide) p1_2_v p1_10_v hp.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) p1_3_v p1_9_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_4_v p1_8_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_5_v p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_6_v p1_6_v hp.1.1.1.1.2)
  rw [← dropSeq2 f2_c12_blks.property] at hblks12
  have hok13 : computeF2C13 (mkMask24_48 (L / 2)) baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10 = (true, f2_c13_blks.val.2) :=
    (congrArg (fun m => computeF2C13 m baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10) cachedM24L.property.symm).trans ((dropSeq2 f2_c13_blks.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c13, hc13, hblks13⟩ := computeF2C13_sound h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (pair_sub_bound_coarsen8 (by decide) p1_2_v p1_10_v hp.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) p1_3_v p1_9_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_4_v p1_8_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_5_v p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_6_v p1_6_v hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_3_v p1_10_v hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_4_v p1_9_v hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_5_v p1_8_v hp.1.2) (pair_sub_bound_coarsen8 (by decide) p1_6_v p1_7_v hp.2) hok13
  have hlist : st2_11_blks.val ++ f2_st2_tail.val.2 = M847f.StreamProfile.splitRange24 65536 9 307 f2_11 ++ (M847f.StreamProfile.splitRange24 65536 0 316 c12 ++ M847f.StreamProfile.splitRange24 65536 0 237 c13) :=
    congrArg₂ (· ++ ·) (dropSeq2 st2_11_blks.property) (congrArg₂ (· ++ ·) hblks12 hblks13)
  have hs := stream24_valid_of_3 (f := fk 2) (chunkLen := L) (nBlks := 316) (c := 11) (blockBins := 65536) (startBlk := 9) (n1 := 307) (n3 := 237) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f2_11_v hc12 hc13
  have hbase : L * 11 + 9 * 65536 = st2Base := by dsimp [st2Base]; ring
  dsimp only at hs; rw [hbase, ← hlist] at hs; exact hs


end M847f.Exec2
end
