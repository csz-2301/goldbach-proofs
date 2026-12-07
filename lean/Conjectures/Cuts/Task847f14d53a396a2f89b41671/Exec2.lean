import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2Coarse
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F5
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

-- ---------- Assemble cachedPowerData + cachedPowerData_valid ----------
def P2_11 : ℕ := 370014540466
def Q2_11 : ℕ := 80207474293136904558
def P4_6 : ℕ := 44165919643
def Q4_6 : ℕ := 5082570767985111208
def P3_7_main : ℕ := 31357269516
def Q3_7_main : ℕ := 4638550623430153596
def P5_3_main : ℕ := 2266166030
def Q5_3_main : ℕ := 153849509550922383
def cachedPowerData : PowerData :=
  let P2u := P2_11 + f2_11_pref_up.val.1
  let Q2u := Q2_11 + (f2_11_pref_up.val.2 + (11 * L) * f2_11_pref_up.val.1)
  let P3_8 := P3_7_main + f3_partA.val.1
  let Q3_8 := Q3_7_main + (f3_partA.val.2 + (7 * L) * f3_partA.val.1)
  let P3u := P3_8 + f3_partA2.val.1.1
  let Q3u := Q3_8 + (f3_partA2.val.1.2 + (8 * L) * f3_partA2.val.1.1)
  let P3l := P3_8 + f3_partA2.val.2.1.1
  let Q3l := Q3_8 + (f3_partA2.val.2.1.2 + (8 * L) * f3_partA2.val.2.1.1)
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
   ⟨65536, st3Base, f3_st_blks⟩,
   ⟨65536, st4Base, st4_67_blks.val ++ f4_st4_tail.val.2⟩,
   ⟨65536, st5Base, f5_out.val.2.2.2.2⟩,
   ⟨16384, st6Base, s2_coarse.val.2.2.2.2.1⟩,
   ⟨16384, st7Base, s2_coarse.val.2.2.2.2.2.1⟩,
   ⟨16384, st8Base, s2_coarse.val.2.2.2.2.2.2⟩⟩


-- ==================== Theorems ====================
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

theorem pq3_8_v : P3_7_main + f3_partA.val.1 = ∑ i ∈ range (8 * L), fk 3 i ∧
    Q3_7_main + (f3_partA.val.2 + (7 * L) * f3_partA.val.1) = ∑ i ∈ range (8 * L), i * fk 3 i := by
  have hconv : ∀ i, fk 3 i = M847f.Const.conv (fk 2) (fk 1) i := fun i => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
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
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; decide
  have hQm : (∑ d ∈ range 7, ∑ a ∈ range (d + 1), ((∑ i ∈ range L, i * fk 2 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j)) + (∑ i ∈ range L, fk 2 (L * a + i)) * (∑ j ∈ range L, j * fk 1 (L * (d - a) + j)) + (d * L) * ((∑ i ∈ range L, fk 2 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j))))) = Q3_7_main := by
    trans (∑ d ∈ range 7, ∑ a ∈ range (d + 1), ([f2_0_pq.2, f2_1_pq.2, f2_2_pq.2, f2_3_pq.2, f2_4_pq.2, f2_5_pq.2, f2_6_pq.2].getD a 0 * [50, 224, 1248, 7746, 46084, 274116, 1634823].getD (d - a) 0 + [f2_0_pq.1, f2_1_pq.1, f2_2_pq.1, f2_3_pq.1, f2_4_pq.1, f2_5_pq.1, f2_6_pq.1].getD a 0 * [636036141, 2906875721, 16750856612, 103091627338, 611716229326, 3641229453971, 21717022743017].getD (d - a) 0 + (d * L) * ([f2_0_pq.1, f2_1_pq.1, f2_2_pq.1, f2_3_pq.1, f2_4_pq.1, f2_5_pq.1, f2_6_pq.1].getD a 0 * [50, 224, 1248, 7746, 46084, 274116, 1634823].getD (d - a) 0)))
    · apply Finset.sum_congr rfl; intro d hd; apply Finset.sum_congr rfl; intro a ha
      have hd' := Finset.mem_range.mp hd; have ha' := Finset.mem_range.mp ha
      rw [hP2 a (by omega), hQ2 a (by omega), hP1 (d - a) (by omega), hQ1 (d - a) (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; decide
  exact pq_conv_prefix_apply (by decide : 0 < L) hconv 7 hPm hQm f3_valid.1.1 f3_valid.1.2

theorem pq5_4_v : P5_3_main + f5_out.val.2.1.1 = ∑ i ∈ range (4 * L), fk 5 i ∧
    Q5_3_main + (f5_out.val.2.1.2 + (3 * L) * f5_out.val.2.1.1) = ∑ i ∈ range (4 * L), i * fk 5 i := by
  have hconv : ∀ i, fk 5 i = M847f.Const.conv (fk 4) (fk 1) i := fun i => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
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
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; decide
  have hQm : (∑ d ∈ range 3, ∑ a ∈ range (d + 1), ((∑ i ∈ range L, i * fk 4 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j)) + (∑ i ∈ range L, fk 4 (L * a + i)) * (∑ j ∈ range L, j * fk 1 (L * (d - a) + j)) + (d * L) * ((∑ i ∈ range L, fk 4 (L * a + i)) * (∑ j ∈ range L, fk 1 (L * (d - a) + j))))) = Q5_3_main := by
    trans (∑ d ∈ range 3, ∑ a ∈ range (d + 1), ([f4_0_pq.2, f4_1_pq.2, f4_2_pq.2].getD a 0 * [50, 224, 1248].getD (d - a) 0 + [f4_0_pq.1, f4_1_pq.1, f4_2_pq.1].getD a 0 * [636036141, 2906875721, 16750856612].getD (d - a) 0 + (d * L) * ([f4_0_pq.1, f4_1_pq.1, f4_2_pq.1].getD a 0 * [50, 224, 1248].getD (d - a) 0)))
    · apply Finset.sum_congr rfl; intro d hd; apply Finset.sum_congr rfl; intro a ha
      have hd' := Finset.mem_range.mp hd; have ha' := Finset.mem_range.mp ha
      rw [hP4 a (by omega), hQ4 a (by omega), hP1 (d - a) (by omega), hQ1 (d - a) (by omega)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; decide
  exact pq_conv_prefix_apply (by decide : 0 < L) hconv 3 hPm hQm f5_out_v.1.1 f5_out_v.1.2

theorem cachedPowerData_valid : cachedPowerData.Valid := by
  have hp2u := pq_add_pref pq2_11_v (pq_of_pref24 cachedProfileCtx_valid (by decide) (by decide) f2_11_v (dropSeq2 f2_11_pref_up.property))
  rw [show 11 * L + (initPos2Up - 11 * L) = initPos2Up by decide] at hp2u
  have hp2l : cachedPowerData.P2Lo = ∑ i ∈ range initPos2Lo, fk 2 i ∧ cachedPowerData.Q2Lo = ∑ i ∈ range initPos2Lo, i * fk 2 i := by
    have heq : initPos2Lo = initPos2Up := rfl; rw [heq]; exact hp2u
  have hp3u := pq_add_pref pq3_8_v f3_valid.2.1
  rw [show 8 * L + (initPos3Up - 8 * L) = initPos3Up by decide] at hp3u
  have hp3l := pq_add_pref pq3_8_v f3_valid.2.2.1
  rw [show 8 * L + (initPos3Lo - 8 * L) = initPos3Lo by decide] at hp3l
  have hp4u := pq_add_pref pq4_6_v (pq_of_pref24 cachedProfileCtx_valid (by decide) (by decide) f4_6_v (dropSeq2 f4_6_pref_up.property))
  rw [show 6 * L + (initPos4Up - 6 * L) = initPos4Up by decide] at hp4u
  have hp4l := pq_add_pref pq4_6_v (pq_of_pref24 cachedProfileCtx_valid (by decide) (by decide) f4_6_v (dropSeq2 f4_6_pref_lo.property))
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


end M847f.Exec2
end
