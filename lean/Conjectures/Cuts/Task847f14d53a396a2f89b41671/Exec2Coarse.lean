import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2CoarseP

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def m24G6C2 : {v : ℕ // v = seqVal2 ok_coarse_profs (mkMask24_48 ((271 * 16384) / 2))} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def m24G7C1 : {v : ℕ // v = seqVal2 m24G6C2.val (mkMask24_48 ((201 * 16384) / 2))} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def computeCoarseStreamsBody (pctx : M847f.ProfileCtxMod.ProfileCtx) (m24N6 m24N7 : ℕ) (r3 r4 : ℕ × ℕ × ℕ) : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ × List ℕ :=
  -- g6 = g3 * g3
  let m6_00 := mulSplitN Lc r3.1 r3.1
  let m6_01 := mulSplitN Lc r3.1 r3.2.1
  let g6_0 := m6_00.1
  let g6_1 := m6_00.2 + 2 * m6_01.1
  let pq6_0 := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 Lc g6_0
  let pref6Up := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos6Up - 1 * Lc) (truncLow24S (initPos6Up - 1 * Lc) g6_1)
  let pref6Lo := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos6Lo - 1 * Lc) (truncLow24S (initPos6Lo - 1 * Lc) g6_1)
  let d0 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ × List ℕ := ((0, 0), (0, 0), (0, 0), [], [], [])
  let lo602 := mulLowN (271 * 16384) (truncLow24S (271 * 16384) r3.1) (truncLow24S (271 * 16384) r3.2.2)
  bindOk d0 (mul24SafeLowFast ((271 * 16384) / 2) m24N6 (truncLow24S (271 * 16384) r3.2.1) (truncLow24S (271 * 16384) r3.2.1)) fun lo611 =>
  bindOk d0 (add24Safe2 m24N6 [truncLow24S (271 * 16384) m6_01.2, lo602] [lo611]) fun g6_2 =>
  let m7_00 := mulSplitN Lc r4.1 r3.1
  let lo701 := mulLowN (201 * 16384) (truncLow24S (201 * 16384) r4.1) (truncLow24S (201 * 16384) r3.2.1)
  let lo710 := mulLowN (201 * 16384) (truncLow24S (201 * 16384) r4.2.1) (truncLow24S (201 * 16384) r3.1)
  mapOk (fun g7_1 =>
    let st6 := M847f.StreamProfile.splitRange24 16384 43 589 g6_1 ++ M847f.StreamProfile.splitRange24 16384 0 271 g6_2
    let st7 := M847f.StreamProfile.splitRange24 16384 0 632 m7_00.1 ++ M847f.StreamProfile.splitRange24 16384 0 201 g7_1
    let g8_0 := mulLowN Lc r4.1 r4.1
    let st8 := M847f.StreamProfile.splitRange24 16384 0 130 g8_0
    (pq6_0, pref6Up, pref6Lo, st6, st7, st8)) d0
    (add24SafeListFast m24N7 [truncLow24S (201 * 16384) m7_00.2, lo701, lo710])

def computeCoarseStreams (pctx : M847f.ProfileCtxMod.ProfileCtx) (m24N6 m24N7 g0 g1 g2 : ℕ) : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ × List ℕ :=
  let r2 := computeG2 g0 g1 g2
  let r3 := computeG3 r2.1 r2.2.1 r2.2.2 g0 g1 g2
  let r4 := computeG4 r2.1 r2.2.1 r2.2.2
  computeCoarseStreamsBody pctx m24N6 m24N7 r3 r4

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def s2_coarse : {v : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ × List ℕ // v = seqVal2 m24G7C1.val (computeCoarseStreams cachedProfileCtx.val m24G6C2.val m24G7C1.val baseData.g1_0 baseData.g1_1 baseData.g1_2)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeCoarseStreamsBody_sound {pctx : M847f.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {r3 r4 : ℕ × ℕ × ℕ}
    (hr3 : Chunk24 Lc (gk 3) 0 r3.1 ∧ Chunk24 Lc (gk 3) 1 r3.2.1 ∧ Chunk24 Lc (gk 3) 2 r3.2.2)
    (hr4 : Chunk24 Lc (gk 4) 0 r4.1 ∧ Chunk24 Lc (gk 4) 1 r4.2.1 ∧ Chunk24 Lc (gk 4) 2 r4.2.2)
    (hbd6_24 : ∀ k < 2 * Lc, gk 6 k < 2 ^ 24)
    (hp6_02 : ∀ k < (271 * 16384), hsub (gk 3) (gk 3) Lc 0 2 k < 2 ^ 24)
    (hp6_11_48 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 1 1 k < 2 ^ 48)
    (hbd7_24 : ∀ k < 1 * Lc, gk 7 k < 2 ^ 24)
    (hp7_01 : ∀ k < (201 * 16384), hsub (gk 4) (gk 3) Lc 0 1 k < 2 ^ 24)
    (hp7_10 : ∀ k < (201 * 16384), hsub (gk 4) (gk 3) Lc 1 0 k < 2 ^ 24)
    (hbd8_24 : ∀ k < 1 * Lc, gk 8 k < 2 ^ 24)
    (hp6_01 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 0 1 k < 2 ^ 24)
    (hp7_00 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 0 0 k < 2 ^ 24)
    {pq6_0 pref6Up pref6Lo : ℕ × ℕ} {st6 st7 st8 : List ℕ}
    (hok : computeCoarseStreamsBody pctx (mkMask24_48 ((271 * 16384) / 2)) (mkMask24_48 ((201 * 16384) / 2)) r3 r4 = (true, pq6_0, pref6Up, pref6Lo, st6, st7, st8)) :
    (pq6_0.1 = ∑ r ∈ range Lc, gk 6 (Lc * 0 + r) ∧ pq6_0.2 = ∑ r ∈ range Lc, r * gk 6 (Lc * 0 + r)) ∧
    (pref6Up.1 = ∑ r ∈ range (initPos6Up - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Up.2 = ∑ r ∈ range (initPos6Up - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    (pref6Lo.1 = ∑ r ∈ range (initPos6Lo - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Lo.2 = ∑ r ∈ range (initPos6Lo - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    M847f.StreamProfile.Stream24.Valid (gk 6) ⟨16384, st6Base, st6⟩ ∧ st6.length = 860 ∧
    M847f.StreamProfile.Stream24.Valid (gk 7) ⟨16384, st7Base, st7⟩ ∧ st7.length = 833 ∧
    M847f.StreamProfile.Stream24.Valid (gk 8) ⟨16384, st8Base, st8⟩ ∧ st8.length = 130 := by
  unfold computeCoarseStreamsBody at hok
  have hN6Lc : (271 * 16384) ≤ Lc := by decide
  have hN7Lc : (201 * 16384) ≤ Lc := by decide
  have h2N6 : 2 * ((271 * 16384) / 2) = (271 * 16384) := by decide
  have h2N7 : 2 * ((201 * 16384) / 2) = (201 * 16384) := by decide
  have hconv6 : ∀ k, gk 6 k = M847f.Const.conv (gk 3) (gk 3) k := fun k => by rw [show (6 : ℕ) = 3 + 3 from rfl, gk_add]
  have hconv7 : ∀ k, gk 7 k = M847f.Const.conv (gk 4) (gk 3) k := fun k => by rw [show (7 : ℕ) = 4 + 3 from rfl, gk_add]
  have hconv8 : ∀ k, gk 8 k = M847f.Const.conv (gk 4) (gk 4) k := fun k => by rw [show (8 : ℕ) = 4 + 4 from rfl, gk_add]
  have hm6_00 := mulSplitN_spec_sub hr3.1.1 hr3.1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 3) (gk 3)) (by rw [← hconv6]; exact hbd6_24 _ (by omega)))
  have hm6_01 := mulSplitN_spec_sub hr3.1.1 hr3.2.1.1 hp6_01
  have hc6_0 : Chunk24 Lc (gk 6) 0 (mulSplitN Lc r3.1 r3.1).1 := by
    refine ⟨?_, fun r hr => hbd6_24 _ (by omega)⟩
    rw [hm6_00.1]; apply word_congr; intro r hr; have hconv_eq := hconv6
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 3) (gk 3) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 3) (gk 3) Lc = H_sub; try ring
  have hc6_1 : Chunk24 Lc (gk 6) 1 ((mulSplitN Lc r3.1 r3.1).2 + 2 * (mulSplitN Lc r3.1 r3.2.1).1) := by
    refine ⟨?_, fun r hr => hbd6_24 _ (by omega)⟩
    rw [hm6_00.2, hm6_01.1]; simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]; apply word_congr; intro r hr; have hconv_eq := hconv6
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 3) (gk 3) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 3) Lc 1 0 r]
    generalize hsub (gk 3) (gk 3) Lc = H_sub; try ring
  have hm6_01_hi := truncLow24S_word hN6Lc hm6_01.2 (fun r hr => hp6_01 (Lc + r) (by omega))
  have hl602 := mulLowN_trunc_spec_sub hN6Lc hr3.1 hr3.2.2 hp6_02
  obtain ⟨hls6_11, hok⟩ := bindOk_eq_true hok
  set lo611 := (mul24SafeLowFast ((271 * 16384) / 2) (mkMask24_48 ((271 * 16384) / 2)) (truncLow24S (271 * 16384) r3.2.1) (truncLow24S (271 * 16384) r3.2.1)).2
  rw [mul24SafeLowFast_eq] at hls6_11
  have hs611 := mul24SafeLow_trunc_spec_sub (M0 := (271 * 16384) / 2) (by decide) (by rw [h2N6]; exact hN6Lc) hr3.2.1 hr3.2.1 hp6_11_48 (by rw [h2N6]; exact hls6_11)
  rw [h2N6] at hs611
  obtain ⟨hr62, hok⟩ := bindOk_eq_true hok
  set g6_2 := (add24Safe2 (mkMask24_48 ((271 * 16384) / 2)) [truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2, mulLowN (271 * 16384) (truncLow24S (271 * 16384) r3.1) (truncLow24S (271 * 16384) r3.2.2)] [lo611]).2
  rw [add24Safe2_eq] at hr62
  rw [show ([truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2, mulLowN (271 * 16384) (truncLow24S (271 * 16384) r3.1) (truncLow24S (271 * 16384) r3.2.2)] ++ [truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2, mulLowN (271 * 16384) (truncLow24S (271 * 16384) r3.1) (truncLow24S (271 * 16384) r3.2.2)] ++ [lo611]) = [truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2, mulLowN (271 * 16384) (truncLow24S (271 * 16384) r3.1) (truncLow24S (271 * 16384) r3.2.2), truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2, mulLowN (271 * 16384) (truncLow24S (271 * 16384) r3.1) (truncLow24S (271 * 16384) r3.2.2), lo611] from rfl] at hr62
  have hfs62 := add24SafeList_spec (M0 := (271 * 16384) / 2) _ [fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 1 1 r] g6_2 (by decide) (by rw [h2N6]; exact (List.Forall₂.cons ⟨hm6_01_hi, fun r hr => hp6_01 (Lc + r) (by omega)⟩ (List.Forall₂.cons ⟨hl602, fun r hr => hp6_02 r hr⟩ (List.Forall₂.cons ⟨hm6_01_hi, fun r hr => hp6_01 (Lc + r) (by omega)⟩ (List.Forall₂.cons ⟨hl602, fun r hr => hp6_02 r hr⟩ (List.Forall₂.cons ⟨hs611.1, fun r hr => hs611.2 r hr⟩ List.Forall₂.nil)))))) hr62
  rw [h2N6] at hfs62
  have heq62 : ∀ r < (271 * 16384), listFunSum [fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 1 1 r] r = gk 6 (Lc * 2 + r) := by
    intro r hr; have hrL : r < Lc := lt_of_lt_of_le hr hN6Lc; have hconv_eq := hconv6
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 3) (gk 3) 2 hrL]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 3) Lc 2 0 r, hsub_sym (gk 3) Lc 1 0 (Lc + r)]
    generalize hsub (gk 3) (gk 3) Lc = H_sub; try ring
  have hc6_2 : Prefix24 (271 * 16384) Lc (gk 6) 2 g6_2 := ⟨hfs62.1.trans (word_congr heq62), fun r hr => by rw [← heq62 r hr]; exact hfs62.2 r hr⟩
  have hm7_00 := mulSplitN_spec_sub hr4.1.1 hr3.1.1 hp7_00
  have hc7_0 : Chunk24 Lc (gk 7) 0 (mulSplitN Lc r4.1 r3.1).1 := by
    refine ⟨?_, fun r hr => hbd7_24 _ (by omega)⟩
    rw [hm7_00.1]; apply word_congr; intro r hr; have hconv_eq := hconv7
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 4) (gk 3) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 4) (gk 3) Lc = H_sub; try ring
  have hm7_00_hi := truncLow24S_word hN7Lc hm7_00.2 (fun r hr => hp7_00 (Lc + r) (by omega))
  have hl701 := mulLowN_trunc_spec_sub hN7Lc hr4.1 hr3.2.1 hp7_01
  have hl710 := mulLowN_trunc_spec_sub hN7Lc hr4.2.1 hr3.1 hp7_10
  obtain ⟨hr71, hres⟩ := mapOk_eq_true hok
  set g7_1 := (add24SafeListFast (mkMask24_48 ((201 * 16384) / 2)) [truncLow24S (201 * 16384) (mulSplitN Lc r4.1 r3.1).2, mulLowN (201 * 16384) (truncLow24S (201 * 16384) r4.1) (truncLow24S (201 * 16384) r3.2.1), mulLowN (201 * 16384) (truncLow24S (201 * 16384) r4.2.1) (truncLow24S (201 * 16384) r3.1)]).2
  rw [add24SafeListFast_eq] at hr71
  have hok' := hres.symm; simp only [Prod.mk.injEq] at hok'
  have hfs71 := add24SafeList_spec (M0 := (201 * 16384) / 2) _ [fun r => hsub (gk 4) (gk 3) Lc 0 0 (Lc + r), fun r => hsub (gk 4) (gk 3) Lc 0 1 r, fun r => hsub (gk 4) (gk 3) Lc 1 0 r] g7_1 (by decide) (by rw [h2N7]; exact (List.Forall₂.cons ⟨hm7_00_hi, fun r hr => hp7_00 (Lc + r) (by omega)⟩ (List.Forall₂.cons ⟨hl701, fun r hr => hp7_01 r hr⟩ (List.Forall₂.cons ⟨hl710, fun r hr => hp7_10 r hr⟩ List.Forall₂.nil)))) hr71
  rw [h2N7] at hfs71
  have heq71 : ∀ r < (201 * 16384), listFunSum [fun r => hsub (gk 4) (gk 3) Lc 0 0 (Lc + r), fun r => hsub (gk 4) (gk 3) Lc 0 1 r, fun r => hsub (gk 4) (gk 3) Lc 1 0 r] r = gk 7 (Lc * 1 + r) := by
    intro r hr; have hrL : r < Lc := lt_of_lt_of_le hr hN7Lc; have hconv_eq := hconv7
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 4) (gk 3) 1 hrL]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 4) (gk 3) Lc = H_sub; try ring
  have hc7_1 : Prefix24 (201 * 16384) Lc (gk 7) 1 g7_1 := ⟨hfs71.1.trans (word_congr heq71), fun r hr => by rw [← heq71 r hr]; exact hfs71.2 r hr⟩
  have hc8_0 : Chunk24 Lc (gk 8) 0 (mulLowN Lc r4.1 r4.1) := by
    refine ⟨?_, fun r hr => hbd8_24 _ (by omega)⟩
    rw [mulLowN_spec_sub hr4.1.1 hr4.1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 4) (gk 4)) (by rw [← hconv8]; exact hbd8_24 _ (by omega)))]
    apply word_congr; intro r hr; have hconv_eq := hconv8
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 4) (gk 4) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 4) (gk 4) Lc = H_sub; try ring
  obtain ⟨hpq60, hpu6, hpl6, hst6_eq, hst7_eq, hst8_eq⟩ := hok'
  have hpq60' := pq_of_full24 hpctx (by decide) hc6_0.1 hc6_0.2 hpq60.symm
  have hpu6' := pq_of_pref24 hpctx (by decide) (by decide) hc6_1 hpu6.symm
  have hpl6' := pq_of_pref24 hpctx (by decide) (by decide) hc6_1 hpl6.symm
  have hst6 := stream24_valid_of_2_pref (f := gk 6) (chunkLen := Lc) (nBlks := 632) (c := 1) (blockBins := 16384) (startBlk := 43) (n1 := 589) (n2 := 271) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc6_1 hc6_2
  have hst7 := stream24_valid_of_2_pref (f := gk 7) (chunkLen := Lc) (nBlks := 632) (c := 0) (blockBins := 16384) (startBlk := 0) (n1 := 632) (n2 := 201) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc7_0 hc7_1
  have hst8 := stream24_valid_of_1 (f := gk 8) (chunkLen := Lc) (nBlks := 632) (c := 0) (blockBins := 16384) (startBlk := 0) (count := 130) (by decide) (by decide) (by decide) (by decide) hc8_0
  have hb6 : Lc * 1 + 43 * 16384 = st6Base := by dsimp [st6Base]; ring
  have hb7 : Lc * 0 + 0 * 16384 = st7Base := by decide
  have hb8 : Lc * 0 + 0 * 16384 = st8Base := by decide
  dsimp only at hst6 hst7 hst8
  rw [hb6, hst6_eq] at hst6; rw [hb7, hst7_eq] at hst7; rw [hb8, hst8_eq] at hst8
  exact ⟨hpq60', hpu6', hpl6', hst6.1, hst6.2, hst7.1, hst7.2, hst8.1, hst8.2⟩

theorem computeCoarseStreams_sound {pctx : M847f.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {g0 g1 g2 : ℕ}
    (h0 : Chunk24 Lc (gk 1) 0 g0) (h1 : Chunk24 Lc (gk 1) 1 g1) (h2 : Chunk24 Lc (gk 1) 2 g2)
    (hbd2 : ∀ k < 3 * Lc, gk 2 k < 2 ^ 24) (hbd3 : ∀ k < 3 * Lc, gk 3 k < 2 ^ 24) (hbd4 : ∀ k < 3 * Lc, gk 4 k < 2 ^ 24)
    (hbd6_24 : ∀ k < 2 * Lc, gk 6 k < 2 ^ 24)
    (hp6_02 : ∀ k < (271 * 16384), hsub (gk 3) (gk 3) Lc 0 2 k < 2 ^ 24)
    (hp6_11_48 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 1 1 k < 2 ^ 48)
    (hbd7_24 : ∀ k < 1 * Lc, gk 7 k < 2 ^ 24)
    (hp7_01 : ∀ k < (201 * 16384), hsub (gk 4) (gk 3) Lc 0 1 k < 2 ^ 24)
    (hp7_10 : ∀ k < (201 * 16384), hsub (gk 4) (gk 3) Lc 1 0 k < 2 ^ 24)
    (hbd8_24 : ∀ k < 1 * Lc, gk 8 k < 2 ^ 24)
    (hp6_01 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 0 1 k < 2 ^ 24)
    (hp7_00 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 0 0 k < 2 ^ 24)
    {pq6_0 pref6Up pref6Lo : ℕ × ℕ} {st6 st7 st8 : List ℕ}
    (hok : computeCoarseStreams pctx (mkMask24_48 ((271 * 16384) / 2)) (mkMask24_48 ((201 * 16384) / 2)) g0 g1 g2 = (true, pq6_0, pref6Up, pref6Lo, st6, st7, st8)) :
    (pq6_0.1 = ∑ r ∈ range Lc, gk 6 (Lc * 0 + r) ∧ pq6_0.2 = ∑ r ∈ range Lc, r * gk 6 (Lc * 0 + r)) ∧
    (pref6Up.1 = ∑ r ∈ range (initPos6Up - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Up.2 = ∑ r ∈ range (initPos6Up - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    (pref6Lo.1 = ∑ r ∈ range (initPos6Lo - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Lo.2 = ∑ r ∈ range (initPos6Lo - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    M847f.StreamProfile.Stream24.Valid (gk 6) ⟨16384, st6Base, st6⟩ ∧ st6.length = 860 ∧
    M847f.StreamProfile.Stream24.Valid (gk 7) ⟨16384, st7Base, st7⟩ ∧ st7.length = 833 ∧
    M847f.StreamProfile.Stream24.Valid (gk 8) ⟨16384, st8Base, st8⟩ ∧ st8.length = 130 := by
  have hr2 := computeG2_sound h0 h1 h2 hbd2
  have hr3 := computeG3_sound hr2.1 hr2.2.1 hr2.2.2 h0 h1 h2 hbd3
  have hr4 := computeG4_sound hr2.1 hr2.2.1 hr2.2.2 hbd4
  exact computeCoarseStreamsBody_sound hpctx hr3 hr4 hbd6_24 hp6_02 hp6_11_48 hbd7_24 hp7_01 hp7_10 hbd8_24 hp6_01 hp7_00 hok

theorem s2_coarse_v :
    (s2_coarse.val.2.1.1 = ∑ r ∈ range Lc, gk 6 (Lc * 0 + r) ∧ s2_coarse.val.2.1.2 = ∑ r ∈ range Lc, r * gk 6 (Lc * 0 + r)) ∧
    (s2_coarse.val.2.2.1.1 = ∑ r ∈ range (initPos6Up - 1 * Lc), gk 6 (Lc * 1 + r) ∧ s2_coarse.val.2.2.1.2 = ∑ r ∈ range (initPos6Up - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    (s2_coarse.val.2.2.2.1.1 = ∑ r ∈ range (initPos6Lo - 1 * Lc), gk 6 (Lc * 1 + r) ∧ s2_coarse.val.2.2.2.1.2 = ∑ r ∈ range (initPos6Lo - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    M847f.StreamProfile.Stream24.Valid (gk 6) ⟨16384, st6Base, s2_coarse.val.2.2.2.2.1⟩ ∧ s2_coarse.val.2.2.2.2.1.length = 860 ∧
    M847f.StreamProfile.Stream24.Valid (gk 7) ⟨16384, st7Base, s2_coarse.val.2.2.2.2.2.1⟩ ∧ s2_coarse.val.2.2.2.2.2.1.length = 833 ∧
    M847f.StreamProfile.Stream24.Valid (gk 8) ⟨16384, st8Base, s2_coarse.val.2.2.2.2.2.2⟩ ∧ s2_coarse.val.2.2.2.2.2.2.length = 130 := by
  have hcb := ok_cb_coarse_all.down; simp only [Bool.and_eq_true] at hcb
  have hgp := ok_g_pref.down; simp only [seqVal2, Bool.and_eq_true] at hgp
  have hcp := checkCoarseProfsBody_spec (dropSeq2 (dropSeq2 ok_coarse_profs.down.symm)).symm
  have hbd2 : ∀ k < 3 * Lc, gk 2 k < 2 ^ 24 := fun k hk => by rw [show (2 : ℕ) = 1 + 1 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) psG1_valid psG1_valid (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.1.1.1 k (by dsimp [Lc, LP] at *; omega)
  have hr2 := computeG2_sound g1_0_c24 g1_1_c24 g1_2_c24 hbd2
  have hp2_0 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr2.1 hcp.1
  have hp2_1 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr2.2.1 hcp.2.1
  have hp2_2 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr2.2.2 hcp.2.2.1
  have hpsG2 : profileListValid (gk 2) (3 * 79) psG2 := profileListValid_append_chunk (by decide) (profileListValid_append_chunk (by decide) (profileListValid_of_chunk0 hp2_0) hp2_1) hp2_2
  have hbd3 : ∀ k < 3 * Lc, gk 3 k < 2 ^ 24 := fun k hk => by rw [show (3 : ℕ) = 2 + 1 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG2 psG1_valid (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hbd4 : ∀ k < 3 * Lc, gk 4 k < 2 ^ 24 := fun k hk => by rw [show (4 : ℕ) = 2 + 2 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG2 hpsG2 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hr3 := computeG3_sound hr2.1 hr2.2.1 hr2.2.2 g1_0_c24 g1_1_c24 g1_2_c24 hbd3
  have hr4 := computeG4_sound hr2.1 hr2.2.1 hr2.2.2 hbd4
  have hp3_0 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr3.1 hcp.2.2.2.1
  have hp3_1 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr3.2.1 hcp.2.2.2.2.1
  have hp3_2 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr3.2.2 hcp.2.2.2.2.2.1
  have hpsG3 : profileListValid (gk 3) (3 * 79) psG3 := profileListValid_append_chunk (by decide) (profileListValid_append_chunk (by decide) (profileListValid_of_chunk0 hp3_0) hp3_1) hp3_2
  have hp4_0 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr4.1 hcp.2.2.2.2.2.2.1
  have hp4_1 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr4.2.1 hcp.2.2.2.2.2.2.2.1
  have hp4_2 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr4.2.2 hcp.2.2.2.2.2.2.2.2
  have hpsG4 : profileListValid (gk 4) (3 * 79) psG4 := profileListValid_append_chunk (by decide) (profileListValid_append_chunk (by decide) (profileListValid_of_chunk0 hp4_0) hp4_1) hp4_2
  have hbd6_24 : ∀ k < 2 * Lc, gk 6 k < 2 ^ 24 := fun k hk => by rw [show (6 : ℕ) = 3 + 3 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG3 hpsG3 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hp6_02 : ∀ k < (271 * 16384), hsub (gk 3) (gk 3) Lc 0 2 k < 2 ^ 24 := fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 34 (by decide) (by decide) hp3_0 hp3_2 hgp.1.1 k (lt_of_lt_of_le hk (by decide : (271 * 16384) ≤ 34 * LP))
  have hp6_11_48 := pair_sub_bound_lim (2 ^ 48) (by decide) hp3_1 hp3_1 hcb.1.1.1.1.1.1.2
  have hbd7_24 : ∀ k < 1 * Lc, gk 7 k < 2 ^ 24 := fun k hk => by rw [show (7 : ℕ) = 4 + 3 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG4 hpsG3 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hp7_01 : ∀ k < (201 * 16384), hsub (gk 4) (gk 3) Lc 0 1 k < 2 ^ 24 := fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 26 (by decide) (by decide) hp4_0 hp3_1 hgp.1.2 k (lt_of_lt_of_le hk (by decide : (201 * 16384) ≤ 26 * LP))
  have hp7_10 : ∀ k < (201 * 16384), hsub (gk 4) (gk 3) Lc 1 0 k < 2 ^ 24 := fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 26 (by decide) (by decide) hp4_1 hp3_0 hgp.2 k (lt_of_lt_of_le hk (by decide : (201 * 16384) ≤ 26 * LP))
  have hbd8_24 : ∀ k < 1 * Lc, gk 8 k < 2 ^ 24 := fun k hk => by rw [show (8 : ℕ) = 4 + 4 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG4 hpsG4 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hp6_01 := pair_sub_bound (by decide) hp3_0 hp3_1 hcb.1.2
  have hp7_00 := pair_sub_bound (by decide) hp4_0 hp3_0 hcb.2
  have hok : computeCoarseStreams cachedProfileCtx.val (mkMask24_48 ((271 * 16384) / 2)) (mkMask24_48 ((201 * 16384) / 2)) baseData.g1_0 baseData.g1_1 baseData.g1_2 = (true, s2_coarse.val.2.1, s2_coarse.val.2.2.1, s2_coarse.val.2.2.2.1, s2_coarse.val.2.2.2.2.1, s2_coarse.val.2.2.2.2.2.1, s2_coarse.val.2.2.2.2.2.2) :=
    (congrArg₂ (fun m6 m7 => computeCoarseStreams cachedProfileCtx.val m6 m7 baseData.g1_0 baseData.g1_1 baseData.g1_2) (dropSeq2 m24G6C2.property).symm (dropSeq2 m24G7C1.property).symm).trans ((dropSeq2 s2_coarse.property).symm.trans (prod_true_eq rfl))
  exact computeCoarseStreams_sound cachedProfileCtx_valid g1_0_c24 g1_1_c24 g1_2_c24 hbd2 hbd3 hbd4 hbd6_24 hp6_02 hp6_11_48 hbd7_24 hp7_01 hp7_10 hbd8_24 hp6_01 hp7_00 hok


end M847f.Exec2
end
