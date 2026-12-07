import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P24
import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P26
import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P19

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


theorem f4_st4_valid : Mac47.StreamProfile.Stream24.Valid (fk 4) ⟨65536, st4Base, st4_67_blks.val ++ f4_st4_tail.val.2⟩ ∧ (st4_67_blks.val ++ f4_st4_tail.val.2).length = 860 := by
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


def P2_11 : ℕ := 370014540466
def Q2_11 : ℕ := 80207474293136904558
def P4_6 : ℕ := 44165919643
def Q4_6 : ℕ := 5082570767985111208
def P3_7_main : ℕ := 31357269516
def Q3_7_main : ℕ := 4638550623430153596
def P5_3_main : ℕ := 2266166030
def Q5_3_main : ℕ := 153849509550922383
noncomputable def cachedPowerData : PowerData :=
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
theorem pq2_11_v : P2_11 = ∑ i ∈ range (11 * L), fk 2 i ∧ Q2_11 = ∑ i ∈ range (11 * L), i * fk 2 i := by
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

theorem pq4_6_v : P4_6 = ∑ i ∈ range (6 * L), fk 4 i ∧ Q4_6 = ∑ i ∈ range (6 * L), i * fk 4 i := by
  have h0 := pq_zero L (fk 4)
  have h1 := pq_add_chunk h0 f4_0_ppq.2
  have h2 := pq_add_chunk h1 f4_1_ppq.2
  have h3 := pq_add_chunk h2 f4_2_ppq.2
  have h4 := pq_add_chunk h3 f4_3_ppq.2
  have h5 := pq_add_chunk h4 f4_4_ppq.2
  have h6 := pq_add_chunk h5 f4_5_ppq.2
  exact ⟨(by decide : P4_6 = _).trans h6.1, (by decide : Q4_6 = _).trans h6.2⟩

theorem pq_conv_chunks_combine {L0 : ℕ} (hL0 : 0 < L0) {f g h : ℕ → ℕ} {cut cutm1 : ℕ}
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

theorem pq3_8_v : P3_7_main + f3_partA.val.1.1 = ∑ i ∈ range (8 * L), fk 3 i ∧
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

theorem pq5_4_v : P5_3_main + f5_out.val.2.1.1 = ∑ i ∈ range (4 * L), fk 5 i ∧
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

theorem cachedPowerData_valid : cachedPowerData.Valid := by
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
