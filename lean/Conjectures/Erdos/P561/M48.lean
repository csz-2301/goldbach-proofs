import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M42
import Conjectures.Erdos.P561.M47
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod298
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma nat_mul_split_D {D k Δ : ℕ} (hD : 4 ≤ D) (hk : k ≤ D - 2) :
    2 * Δ + (D - 2 - k) * Δ + k * Δ = D * Δ := by
  rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
private lemma nat_mul_split_D1 {D k x : ℕ} (hD : 4 ≤ D) (hk : k ≤ D - 2) :
    x + (D - 2 - k) * x = (D - 1 - k) * x := by
  have h1 : D - 1 - k = 1 + (D - 2 - k) := by omega
  rw [h1, Nat.add_mul, one_mul]
private lemma brB_large_WD1_combine
    {LF S1D W1 W2 SM SL Wv Δv ws wms spv tpv cb2v extv
     D_v k_v ec_v ecsub_v p_v kdrop eH eG : ℕ}
    (hLF : LF = S1D + Wv)
    (hS1D : S1D = W1 + W2 + SM + SL)
    (hW1 : W1 + ws + 1 = Δv + spv + tpv)
    (hW2 : W2 + wms + 1 = Δv + cb2v)
    (hSM : SM + (D_v - 2 - k_v) * wms ≤ (D_v - 2 - k_v) * Δv + (D_v - 2 - k_v) * (cb2v - 2))
    (hSL : SL + kdrop ≤ k_v * Δv)
    (hsave : ws + (k_v - 1) * cb2v + (p_v - 2) * (ecsub_v - Wv + 1) ≤ kdrop)
    (hpeel : tpv + cb2v + spv + extv ≤ 2 * ws + 1 + eH)
    (harith : (D_v - 2 - k_v) * (cb2v - 2) + Wv ≤
      (D_v - 1 - k_v) * wms + 1 + extv + (k_v - 1) * cb2v + (p_v - 2) * (ecsub_v - Wv + 1) + ec_v)
    (hD_Δ : 2 * Δv + (D_v - 2 - k_v) * Δv + k_v * Δv = D_v * Δv)
    (hws_D : wms + (D_v - 2 - k_v) * wms = (D_v - 1 - k_v) * wms)
    (hG : D_v * Δv + ec_v + eH ≤ eG) :
    LF ≤ eG := by
  linarith only [hLF, hS1D, hW1, hW2, hSM, hSL, hsave, hpeel, harith, hD_Δ, hws_D, hG]
theorem gap3_leaf3_d4_multi_K_2inT_noChit_brB {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2_ge2 : 2 ≤ countGe b_top 2)
    (hbrB : countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have hb_le2 : ∀ i : Fin b_top.length, b_top[i] ≤ 2 := fun i => by
    have h1 : b_top[i] ≤ b_top[0]'(isValidSeq_length_pos hb_v) :=
      isValidSeq_antitone hb_v (show (⟨0, isValidSeq_length_pos hb_v⟩ : Fin b_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hW2_val : layerW F 2 = a_top.length + countGe b_top 2 - 1 := by
    rw [hW2_eq]; exact max_eq_right (le_of_lt hbrB)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hWD1_ge2 : 2 ≤ layerW F (D + 1) := by omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have htrapB : ∀ z ∈ achievableSet Ks X, z < countGe b_top 2 →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length → False := by
    intro z hz hzb hza
    have hz_le : z ≤ (Ks.map (fun K => K.card / 2)).sum + X.card := achievableSet_le_delta hnd hz
    have hyA : ((Ks.map (fun K => K.card / 2)).sum + X.card) - z ∈ achievableSet Ks X :=
      (achievableSet_symm hnd hz_le).mp hz
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 2) (u := 1) (v := 2) (by omega) (by omega)
      (by rw [ns_countGe_one_eq_length ha_v]; exact hza) (by omega)
    rw [ns_countGe_one_eq_length ha_v] at hdrop
    change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  have h1_hit_sym : ∃ z ∈ achievableSet Ks X, z < b_top.length ∧
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length := by
    obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
    have hy_le := achievableSet_le_delta hnd hyA
    exact ⟨((Ks.map (fun K => K.card / 2)).sum + X.card) - y,
      (achievableSet_symm hnd hy_le).mp hyA, by omega, by omega⟩
  obtain ⟨K_star, hK_mem, Ks₂, hKs₂_sub, _, hW2r_lt, hcb2_le, ht_gt, hW1r_lt, hs_le⟩ :=
    exists_gap_partition_tight_upper hnd (by omega : 1 ≤ countGe b_top 2)
      (isValidSeq_length_pos ha_v) (by omega) htrapB h1_hit_sym
  set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  set s := a_top.length
  set t := b_top.length
  set Δ' := W₁ + W₂ + X.card
  have hΔ_split : Δ = W₁ + W₂ + X.card + w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₂_sub
    omega
  have hG_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
    dsimp only [Δ, w_tot, e_const, H] at he_del he_X hmul ⊢; omega
  by_cases hΔ'_lt_t : Δ' < t
  · exact brB_step1_t_gt_delta_prime hD hn hm hS hG hell hIH a_top b_top hmem haD hb2 hcb2_ge2
      hW2_val hno_Chit Ks hnd hdisj hK2 hcomp hWtop_2e X he_X K_star hK_mem Ks₂ hKs₂_sub
      hW2r_lt hW1r_lt hΔ'_lt_t
  push Not at hΔ'_lt_t
  set sp := s - (W₁ + X.card)
  set tp := t - W₂
  set cb2p := countGe b_top 2 - W₂
  set extra := min (sp - 1) (cb2p - 1)
  have hW1r_lt' : W₁ + X.card < s := hW1r_lt
  have hs_le' : s ≤ W₁ + w_star := hs_le
  have hW2r_lt' : W₂ + X.card < countGe b_top 2 := hW2r_lt
  have hcb2_le' : countGe b_top 2 ≤ W₂ + w_star := hcb2_le
  have ht_gt' : W₂ + w_star < t := ht_gt
  have hpeel := symm_peeled_forest_bound ha_v hb_v hb_le2 hArr_ab hcomp hK_mem hKs₂_sub (X := X)
    (by dsimp only [Ks₁, W₁, s] at hW1r_lt'; omega)
    (by dsimp only [Ks₁, W₁, w_star, s] at hs_le'; omega)
    (by dsimp only [W₂] at hW2r_lt'; omega)
    (by dsimp only [W₂, w_star] at hcb2_le'; omega)
    (by dsimp only [W₂, w_star, t] at ht_gt'; omega)
  change tp + cb2p + sp + extra ≤ 2 * w_star + 1 + H.edgeSet.ncard at hpeel
  have hca2_le_s : countGe a_top 2 ≤ s := List.length_filter_le ..
  have hcb2_le_t : countGe b_top 2 ≤ t := List.length_filter_le ..
  have hmid_ub : ∀ h ∈ Finset.Icc 3 D, layerW F h + (w_star - sp) ≤ Δ + (cb2p - 2) := fun h hh =>
    brB_mid_ub_nat (hno_Chit h hh) (ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega))
      (ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega))
      hca2_le_s hcb2_le_t hbrB hΔ_split rfl rfl hW1r_lt' hs_le' hW2r_lt'
  have hW1_bd : layerW F 1 + w_star + 1 = Δ + sp + tp := by
    have : s = W₁ + X.card + sp := by dsimp only [sp]; omega
    have : t = W₂ + tp := by dsimp only [tp]; omega
    have : 1 ≤ s + t := by omega
    omega
  have hW2_bd : layerW F 2 + (w_star - sp) + 1 = Δ + cb2p := by
    have : s = W₁ + X.card + sp := by dsimp only [sp]; omega
    have : countGe b_top 2 = W₂ + cb2p := by dsimp only [cb2p]; omega
    have : sp ≤ w_star := by dsimp only [sp]; omega
    have : 1 ≤ s + countGe b_top 2 := by omega
    omega
  by_cases hW4 : layerW F (D + 1) ≤ 4
  · have hWD_ub : layerW F D + w_star ≤ Δ + max (layerW F (D + 1) - cb2p) (2 * cb2p - 3 - (w_star - sp)) :=
      brB_WD_ub_nat (hno_Chit D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (ns_countGe_antitone a_top (by omega)) hbrB hWtop_ge hcaD_pos hcb2_ge2
        hΔ'_lt_t rfl hΔ_split rfl rfl rfl hW1r_lt' hs_le' hW2r_lt' ht_gt'
    have hsum_3Dm1 : (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + (D - 3) * (w_star - sp) ≤
        (D - 3) * Δ + (D - 3) * (cb2p - 2) := by
      have hcard : (Finset.Icc 3 (D - 1)).card = D - 3 := by rw [Nat.card_Icc]; omega
      have h1 : ∑ h ∈ Finset.Icc 3 (D - 1), (layerW F h + (w_star - sp)) ≤
          ∑ _h ∈ Finset.Icc 3 (D - 1), (Δ + (cb2p - 2)) :=
        Finset.sum_le_sum (fun h hh =>
          hmid_ub h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hcard, smul_eq_mul, smul_eq_mul, Nat.mul_add] at h1
      exact h1
    have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
        layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
      have hset : Finset.Icc 1 D = insert 1 (insert 2 (insert D (Finset.Icc 3 (D - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega)]; ring
    have hcb2p_le_ws : cb2p ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hcb2_le'])
    have hcb2p_ge1 : 1 ≤ cb2p := Nat.le_sub_of_add_le' (by linarith only [hW2r_lt'])
    have hcb2_le_W : countGe b_top 2 ≤ layerW F (D + 1) :=
      le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
    have hcb2p_le_W : cb2p ≤ layerW F (D + 1) := le_trans (Nat.sub_le _ _) hcb2_le_W
    have hsp_ge1 : 1 ≤ sp := Nat.le_sub_of_add_le' (by linarith only [hW1r_lt'])
    have hsp_le_ws : sp ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hs_le'])
    have harith := brB_small_WD1_arith (extra := extra) hD hWD1_ge2 hW4 hcb2p_ge1 hcb2p_le_W hsp_ge1 hsp_le_ws hcb2p_le_ws rfl hWtop_2e
    have hD_Δ : 3 * Δ + (D - 3) * Δ = D * Δ := by rw [← Nat.add_mul]; congr 1; omega
    have hws_D : (w_star - sp) + (D - 3) * (w_star - sp) = (D - 2) * (w_star - sp) := by
      have hD2 : D - 2 = 1 + (D - 3) := by omega
      rw [hD2, Nat.add_mul, one_mul]
    linarith only [hLF_sum, hsum_1D, hW1_bd, hW2_bd, hsum_3Dm1, hWD_ub, hpeel, harith, hD_Δ, hws_D, hG_lb]
  · push Not at hW4
    set W := layerW F (D + 1)
    set p := if W = 5 then (if 6 ≤ D then 3 else 2) else W / 2
    have hW_le_len : W ≤ Ks.length := by
      have : D * W ≤ D * Ks.length := le_trans hWtop_2e (two_mul_econst_le_D_mul_len G D Ks)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hp_ge2 : 2 ≤ p := by dsimp only [p]; split_ifs <;> omega
    have hp_lt : p < Ks.length := by
      have : p < W := by dsimp only [p]; split_ifs <;> omega
      omega
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub_m, hdrop_m, hge_w, hsum_f, hcov⟩ :=
      exists_top_p_erase p Ks hnd hdisj hp_lt
    have hne_s : Ks_sub ≠ [] := by intro h; subst h; simp at hlen_s; omega
    obtain ⟨K_rem, hKrem_mem, hKrem_max⟩ := exists_max_mem Ks_sub hne_s (fun K => K.card / 2)
    set w_rem := K_rem.card / 2
    set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
    set w_drop := (Ks_drop.map (fun K => (K.card - 1) / 2)).sum
    set ec_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
    set ec_drop := (Ks_drop.map (fun K => (D - bdryDef G D K) / 2)).sum
    set Δ_sub := w_sub + X.card
    have hw_sub_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub_m K hK)); omega)
    have hw_drop_eq : (Ks_drop.map (fun K => K.card / 2)).sum = w_drop := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hdrop_m K hK)); omega)
    have hΔ_eq_sum : Δ = Δ_sub + w_drop := by
      have := hsum_f (fun K => (K.card - 1) / 2); dsimp only [Δ, w_tot, Δ_sub, w_sub, w_drop] at *; omega
    have hec_eq_sum : e_const = ec_sub + ec_drop := hsum_f (fun K => (D - bdryDef G D K) / 2)
    have hec_drop_ub : 2 * ec_drop ≤ D * p := by
      have := two_mul_econst_le_D_mul_len G D Ks_drop; rw [hlen_d] at this; exact this
    have hec_sub_lb : D * (W - p) ≤ 2 * ec_sub := by
      have hmul : D * (W - p) + D * p = D * W := by rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [p]; split_ifs <;> omega)]
      linarith only [hWtop_2e, hec_eq_sum, hec_drop_ub, hmul]
    have hec_sub_geW : W ≤ ec_sub := by
      have h1 : 2 * W ≤ D * (W - p) := by
        dsimp only [p]
        split_ifs with h1 h2
        · rw [h1]; omega
        · rw [h1]; omega
        · have : 4 * (W - W / 2) ≤ D * (W - W / 2) := Nat.mul_le_mul_right _ hD; omega
      omega
    have hw_drop_lb : w_star + (p - 2) * w_rem + w_rem ≤ w_drop := by
      have hall_ge : ∀ K ∈ Ks_drop, w_rem ≤ K.card / 2 := fun K hK => hge_w K hK K_rem hKrem_mem
      rcases hcov K_star hK_mem with hKs_in | hKd_in
      · have hws_le : w_star ≤ w_rem := hKrem_max K_star hKs_in
        have hp_wrem : p * w_rem ≤ w_drop := by
          rw [← hw_drop_eq]
          have h1 : (Ks_drop.map (fun _ => w_rem)).sum ≤ (Ks_drop.map (fun K => K.card / 2)).sum :=
            List.sum_le_sum hall_ge
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen_d] at h1; exact h1
        have hpmul : w_rem + (p - 2) * w_rem + w_rem = p * w_rem := by
          have : 1 + (p - 2) + 1 = p := by omega
          calc w_rem + (p - 2) * w_rem + w_rem = (1 + (p - 2) + 1) * w_rem := by ring
            _ = p * w_rem := by rw [this]
        linarith only [hws_le, hp_wrem, hpmul]
      · have hperm := List.perm_cons_erase hKd_in
        have hsplit : w_drop = w_star + ((Ks_drop.erase K_star).map (fun K => K.card / 2)).sum := by
          rw [← hw_drop_eq]
          have := (hperm.map (fun K => K.card / 2)).sum_eq
          simp only [List.map_cons, List.sum_cons] at this; exact this
        have hlen_er : (Ks_drop.erase K_star).length = p - 1 := by
          rw [List.length_erase_of_mem hKd_in, hlen_d]
        have hrest : (p - 1) * w_rem ≤ ((Ks_drop.erase K_star).map (fun K => K.card / 2)).sum := by
          have h1 : ((Ks_drop.erase K_star).map (fun _ => w_rem)).sum ≤
              ((Ks_drop.erase K_star).map (fun K => K.card / 2)).sum :=
            List.sum_le_sum (fun K hK => hall_ge K (List.mem_of_mem_erase hK))
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen_er] at h1; exact h1
        have hpmul : (p - 2) * w_rem + w_rem = (p - 1) * w_rem := by
          have : (p - 2) + 1 = p - 1 := by omega
          calc (p - 2) * w_rem + w_rem = ((p - 2) + 1) * w_rem := by ring
            _ = (p - 1) * w_rem := by rw [this]
        linarith only [hsplit, hrest, hpmul]
    set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
    set L_low := (Finset.Icc 1 D).filter (fun h => layerW F h ≤ Δ_sub + w_rem)
    have hhi_drop : ∀ h ∈ (Finset.Icc 1 D) \ L_low, layerW F h ≤ Δ_sub + layerW F_sub h := by
      intro h hh
      rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotL⟩
      have hgt : Δ_sub + w_rem < layerW F h := by
        by_contra hle; push Not at hle; exact hnotL (Finset.mem_filter.mpr ⟨hI, hle⟩)
      exact max_gap_layerW_drop_noChit hD hn hm hS hmem haD hb2 hno_Chit hnd_s
        (fun K hK => hcomp K (hsub_m K hK)) hKrem_max hI hgt
    by_cases hIH_ok : (∑ h ∈ L_low, (layerW F h - Δ_sub)) + W ≤ ec_sub
    · have hsum_Fsub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub :=
        sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) D
      have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
      have hL_sub : L_low ⊆ Finset.Icc 1 D := Finset.filter_subset ..
      have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub
      have hsplitR := Finset.sum_sdiff (f := fun h => Δ_sub + layerW F_sub h) hL_sub
      have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ_sub + layerW F_sub h) = D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
      have hhi_sum := Finset.sum_le_sum hhi_drop
      have hlo_sum : ∑ h ∈ L_low, layerW F h ≤ (∑ h ∈ L_low, Δ_sub) + ∑ h ∈ L_low, (layerW F h - Δ_sub) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun _ _ => by omega)
      have hlo_R : ∑ h ∈ L_low, Δ_sub ≤ ∑ h ∈ L_low, (Δ_sub + layerW F_sub h) :=
        Finset.sum_le_sum (fun _ _ => Nat.le_add_right ..)
      have hΔsub_pos : 1 ≤ w_sub + X.card := by
        have hge3 := (hcomp K_rem (hsub_m K_rem hKrem_mem)).hge
        have hle : (K_rem.card - 1) / 2 ≤ w_sub :=
          List.le_sum_of_mem (xs := Ks_sub.map (fun K => (K.card - 1) / 2))
            (List.mem_map.mpr ⟨K_rem, hKrem_mem, rfl⟩)
        omega
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd_s hdisj_s hsub_m hcomp he_X
        hΔsub_pos ?_
      change targetLFam F ≤ D * Δ_sub + ec_sub + targetLFam F_sub
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hhi_sum, hlo_sum, hlo_R, hIH_ok, hsum_Fsub_le]
    · push Not at hIH_ok
      set k_low := L_low.card
      have hL_sub3 : L_low ⊆ Finset.Icc 3 D := by
        intro h hh
        have hI := (Finset.mem_filter.mp hh).1
        have hle := (Finset.mem_filter.mp hh).2
        have hhI := Finset.mem_Icc.mp hI
        have hΔsub_le : Δ_sub + w_rem ≤ Δ := by
          rw [hΔ_eq_sum]; exact Nat.add_le_add_left (le_trans (Nat.le_add_left w_rem _) hw_drop_lb) Δ_sub
        have hW2_le_W1 : layerW F 2 ≤ layerW F 1 := by
          rw [hW2_val, hW1_eq]
          exact Nat.sub_le_sub_right (Nat.add_le_add_left hcb2_le_t s) 1
        have h1ne : h ≠ 1 := by intro h1; subst h1; linarith only [hle, hΔsub_le, hW2_le_W1, h2_trap]
        have h2ne : h ≠ 2 := by intro h2; subst h2; linarith only [hle, hΔsub_le, h2_trap]
        exact Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩
      have hk_le : k_low ≤ D - 2 := by
        have := Finset.card_le_card hL_sub3; rw [Nat.card_Icc] at this; omega
      have hlo_wrem : ∑ h ∈ L_low, (layerW F h - Δ_sub) ≤ k_low * w_rem := by
        calc ∑ h ∈ L_low, (layerW F h - Δ_sub)
            ≤ ∑ _h ∈ L_low, w_rem := Finset.sum_le_sum (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
          _ = k_low * w_rem := by rw [Finset.sum_const, smul_eq_mul]
      have hk_wrem : ec_sub - W + 1 ≤ k_low * w_rem := by omega
      have hk1 : 1 ≤ k_low := by
        by_contra h0; push Not at h0; have : k_low = 0 := by omega
        rw [this, zero_mul] at hk_wrem; omega
      set M_mid := (Finset.Icc 3 D) \ L_low
      have hM_card : M_mid.card = D - 2 - k_low := by
        have h1 := Finset.card_sdiff_add_card_eq_card hL_sub3
        rw [Nat.card_Icc] at h1
        change M_mid.card + k_low = D + 1 - 3 at h1
        have hD2 : D + 1 - 3 = D - 2 := by
          have := Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 4) hD)
          exact Nat.sub_eq_of_eq_add (by linarith only [this])
        exact Nat.eq_sub_of_add_eq (by linarith only [h1, hD2])
      have hsum_lo : (∑ h ∈ L_low, layerW F h) + k_low * (w_drop - w_rem) ≤ k_low * Δ := by
        have hwr_le : w_rem ≤ w_drop := le_trans (Nat.le_add_left w_rem _) hw_drop_lb
        have hsub_eq : w_rem + (w_drop - w_rem) = w_drop := Nat.add_sub_of_le hwr_le
        have h1 : ∑ h ∈ L_low, (layerW F h + (w_drop - w_rem)) ≤ ∑ _h ∈ L_low, Δ :=
          Finset.sum_le_sum (fun h hh => by
            have hle := (Finset.mem_filter.mp hh).2
            calc layerW F h + (w_drop - w_rem)
                ≤ (Δ_sub + w_rem) + (w_drop - w_rem) := Nat.add_le_add_right hle _
              _ = Δ_sub + (w_rem + (w_drop - w_rem)) := Nat.add_assoc ..
              _ = Δ := by rw [hsub_eq, ← hΔ_eq_sum])
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
        exact h1
      have hsum_mid : (∑ h ∈ M_mid, layerW F h) + (D - 2 - k_low) * (w_star - sp) ≤
          (D - 2 - k_low) * Δ + (D - 2 - k_low) * (cb2p - 2) := by
        have h1 : ∑ h ∈ M_mid, (layerW F h + (w_star - sp)) ≤ ∑ _h ∈ M_mid, (Δ + (cb2p - 2)) :=
          Finset.sum_le_sum (fun h hh => hmid_ub h (Finset.sdiff_subset hh))
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hM_card, smul_eq_mul, smul_eq_mul, Nat.mul_add] at h1
        exact h1
      have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
          layerW F 1 + layerW F 2 + (∑ h ∈ M_mid, layerW F h) + (∑ h ∈ L_low, layerW F h) := by
        have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
          have hIcc : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
        have h2 := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub3
        change (∑ h ∈ M_mid, layerW F h) + ∑ h ∈ L_low, layerW F h = ∑ h ∈ Finset.Icc 3 D, layerW F h at h2
        linarith only [h1, h2]
      have hcb2p_le_ws : cb2p ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hcb2_le'])
      have hcb2p_ge1 : 1 ≤ cb2p := Nat.le_sub_of_add_le' (by linarith only [hW2r_lt'])
      have hcb2_le_W : countGe b_top 2 ≤ W :=
        le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
      have hcb2p_le_W : cb2p ≤ W := le_trans (Nat.sub_le _ _) hcb2_le_W
      have hsp_ge1 : 1 ≤ sp := Nat.le_sub_of_add_le' (by linarith only [hW1r_lt'])
      have hsp_le_ws : sp ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hs_le'])
      have hsave_lb : w_star + (k_low - 1) * cb2p + (p - 2) * (ec_sub - W + 1) ≤ k_low * (w_drop - w_rem) := by
        have h1 : k_low * (w_star + (p - 2) * w_rem) ≤ k_low * (w_drop - w_rem) :=
          Nat.mul_le_mul_left k_low (Nat.le_sub_of_add_le hw_drop_lb)
        have h2 : k_low * (w_star + (p - 2) * w_rem) = w_star + (k_low - 1) * w_star + (p - 2) * (k_low * w_rem) := by
          have hk_eq : k_low = 1 + (k_low - 1) := (Nat.add_sub_of_le hk1).symm
          calc k_low * (w_star + (p - 2) * w_rem)
              = k_low * w_star + (p - 2) * (k_low * w_rem) := by ring
            _ = (1 + (k_low - 1)) * w_star + (p - 2) * (k_low * w_rem) := by rw [← hk_eq]
            _ = w_star + (k_low - 1) * w_star + (p - 2) * (k_low * w_rem) := by ring
        have h3 : (k_low - 1) * cb2p ≤ (k_low - 1) * w_star := Nat.mul_le_mul_left _ hcb2p_le_ws
        have h4 : (p - 2) * (ec_sub - W + 1) ≤ (p - 2) * (k_low * w_rem) := Nat.mul_le_mul_left _ hk_wrem
        calc w_star + (k_low - 1) * cb2p + (p - 2) * (ec_sub - W + 1)
            ≤ w_star + (k_low - 1) * w_star + (p - 2) * (k_low * w_rem) :=
              Nat.add_le_add (Nat.add_le_add_left h3 w_star) h4
          _ = k_low * (w_star + (p - 2) * w_rem) := h2.symm
          _ ≤ k_low * (w_drop - w_rem) := h1
      have harith := brB_large_WD1_arith (extra := extra) hD hW4 hcb2p_ge1 hcb2p_le_W hsp_ge1 hsp_le_ws hcb2p_le_ws
        rfl hWtop_2e rfl hec_sub_lb hk1 hk_le
      exact brB_large_WD1_combine hLF_sum hsum_1D hW1_bd hW2_bd hsum_mid hsum_lo
        hsave_lb hpeel harith (nat_mul_split_D hD hk_le) (nat_mul_split_D1 hD hk_le) hG_lb
end Erdos561
end Mod298
section Mod299
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem chit_achiever_props {D : ℕ} (_hD : 3 ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {h : ℕ} (hh : h ∈ Finset.Icc 3 D)
    (hChit : max (countGe a_top h + b_top.length - 1)
      (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h) :
    ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) ∧
    ∃ x ∈ S, ∃ u v : ℕ,
      x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ u ∧ 3 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe (n.drop x) u ∧ 1 ≤ countGe (m.drop (d - x)) v ∧
      layerW (shiftFam n m d S 0) h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ∧
      countGe (m.drop (d - x)) v ≤ x - x₀ ∧
      (n.drop x).length + (x - x₀) = a_top.length ∧
      countGe (n.drop x) u + (x - x₀) = countGe a_top u ∧
      layerW (shiftFam n m d S 0) h ≤ countGe a_top u - 1 ∧
      (m.drop (d - x)).length = b_top.length + (x - x₀) ∧
      countGe (m.drop (d - x)) 2 = (x - x₀) + countGe b_top 2 := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c0, hc0, ha_eq0, hb_eq0⟩
  have hc0z : c0 = 0 := by omega
  subst hc0z
  have ha_eq : a_top = n.drop x₀ := by
    rwa [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at ha_eq0
  have hb_eq : b_top = m.drop (d - x₀) := by
    rwa [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hb_eq0
  have hx₀_le := hS x₀ hx₀S
  have hhI := Finset.mem_Icc.mp hh
  have hWh_pos : 1 ≤ layerW (shiftFam n m d S 0) h := by omega
  obtain ⟨x, hxS, u, v, hpx_mem, hu1, hv1, huv, hcu, hcv, hWh_le⟩ :=
    layerW_achieved_pair_k0 (d := d) (S := S) hn hm (by omega : 1 ≤ h) hWh_pos
  have hx_le := hS x hxS
  have hax_v : IsValidSeq (n.drop x) := (hF_val _ hpx_mem).1
  have hbx_v : IsValidSeq (m.drop (d - x)) := (hF_val _ hpx_mem).2
  have hca_h_pos : 1 ≤ countGe a_top h :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) h).mp (by omega))
  have hca_hm1_pos : 1 ≤ countGe a_top (h - 1) :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) (h - 1)).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hv3 : 3 ≤ v := by
    by_contra hv_lt; push Not at hv_lt
    have hv12 : v = 1 ∨ v = 2 := by omega
    rcases hv12 with rfl | rfl
    · have hu_eq : u = h := by omega
      subst u
      have h1 : countGe (n.drop x) h = countGe n h - x := ns_countGe_drop_antitone hn.2.2 x h
      have h2 : countGe a_top h = countGe n h - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ h
      have h3 : countGe (m.drop (d - x)) 1 = m.length - (d - x) := by
        rw [ns_countGe_one_eq_length hbx_v, List.length_drop]
      have h4 : b_top.length = m.length - (d - x₀) := by rw [hb_eq, List.length_drop]
      have h5 : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
      have h6 : 1 ≤ (m.drop (d - x)).length := isValidSeq_length_pos hbx_v
      rw [List.length_drop] at h6
      have : countGe (n.drop x) h + countGe (m.drop (d - x)) 1 = countGe a_top h + b_top.length := by omega
      omega
    · have hu_eq : u = h - 1 := by omega
      subst u
      have h1 : countGe (n.drop x) (h - 1) = countGe n (h - 1) - x := ns_countGe_drop_antitone hn.2.2 x (h - 1)
      have h2 : countGe a_top (h - 1) = countGe n (h - 1) - x₀ := by
        rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ (h - 1)
      have h3 : countGe (m.drop (d - x)) 2 = countGe m 2 - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) 2
      have h4 : countGe b_top 2 = countGe m 2 - (d - x₀) := by
        rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
      have : countGe (n.drop x) (h - 1) + countGe (m.drop (d - x)) 2 =
          countGe a_top (h - 1) + countGe b_top 2 := by omega
      omega
  have hcb_top_v0 : countGe b_top v = 0 := by
    by_contra hpos
    have h0 := isValidSeq_length_pos hb_v
    have : v ≤ b_top[0]'h0 := (getElem_ge_iff_lt_countGe hb_v.2.2 h0 v).mpr (by omega)
    omega
  have hcm_v_le : countGe m v ≤ d - x₀ := by
    have h1 : countGe b_top v = countGe m v - (d - x₀) := by
      rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) v
    omega
  have hcv_eq : countGe (m.drop (d - x)) v = countGe m v - (d - x) :=
    ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hx₀_lt_x : x₀ < x := by omega
  have hcv_le_dx : countGe (m.drop (d - x)) v ≤ x - x₀ := by omega
  have hax_len_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos hax_v
  have ha_len_eq : (n.drop x).length + (x - x₀) = a_top.length := by
    rw [ha_eq, List.length_drop, List.length_drop]
    rw [List.length_drop] at hax_len_pos; omega
  have hcu_eq : countGe (n.drop x) u + (x - x₀) = countGe a_top u := by
    have h1 : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
    have h2 : countGe a_top u = countGe n u - x₀ := by
      rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
    omega
  have hWh_le_ca : layerW (shiftFam n m d S 0) h ≤ countGe a_top u - 1 := by omega
  have hb_len_eq : (m.drop (d - x)).length = b_top.length + (x - x₀) := by
    have hbt_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
    rw [hb_eq, List.length_drop, List.length_drop]
    rw [hb_eq, List.length_drop] at hbt_pos; omega
  have hcb2_eq : countGe (m.drop (d - x)) 2 = (x - x₀) + countGe b_top 2 := by
    have h1 : countGe (m.drop (d - x)) 2 = countGe m 2 - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) 2
    have h2 : countGe b_top 2 = countGe m 2 - (d - x₀) := by
      rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
    omega
  exact ⟨x₀, hx₀S, ha_eq, hb_eq, x, hxS, u, v, hx₀_lt_x, hpx_mem, hu1, hv3, huv, hcu, hcv,
    hWh_le, hcv_le_dx, ha_len_eq, hcu_eq, hWh_le_ca, hb_len_eq, hcb2_eq⟩
theorem hEr_WD_ub {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks) :
    let Ks_er := Ks.erase K_star
    let w_er := (Ks_er.map (fun K' => (K'.card - 1) / 2)).sum
    b_top.length ≤ layerW (shiftFam n m d S 0) D ∧
    (∃ K'' ∈ Ks_er, layerW (shiftFam n m d S 0) D ≤ w_er + K''.card / 2 - 1) ∧
    layerW (shiftFam n m d S 0) D ≤ 2 * w_er - 1 := by
  intro Ks_er w_er
  set F := shiftFam n m d S 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hW_pos : 1 ≤ W := by omega
  have ht_le_WD : b_top.length ≤ layerW F D := by
    have hcb1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_v
    have hle := layerW_ge_countGe_add_of_mem hF_val hmem (h := D) (u := D) (v := 1)
      (by omega) hcaD_pos (by rw [hcb1]; exact isValidSeq_length_pos hb_v)
    rw [hcb1] at hle
    change countGe a_top D + b_top.length - 1 ≤ layerW F D at hle
    omega
  have hnd_er : Ks_er.Nodup := hnd.erase K_star
  have hmem_er : ∀ K ∈ Ks_er, K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
  have hW_le_ecer : W ≤ (Ks_er.map (fun K' => (D - bdryDef G D K') / 2)).sum := by
    by_cases hW1 : W = 1
    · have hlen_er : 1 ≤ Ks_er.length := by rw [List.length_erase_of_mem hK_mem]; omega
      cases hL : Ks_er with
      | nil => simp [hL] at hlen_er
      | cons K' rest =>
        have hK' : K' ∈ Ks := hmem_er K' (by simp [hL])
        have hb' := (hcomp K' hK').hb_le
        simp only [List.map_cons, List.sum_cons]; omega
    · have hperm : Ks.Perm (K_star :: Ks_er) := List.perm_cons_erase hK_mem
      have hsum := (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      rw [List.map_cons, List.sum_cons] at hsum
      have h4 : 4 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right _ hD
      have hsplit : D * W = D * (W - 1) + D := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hW_pos]
      change D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum at hWtop_2e
      omega
  obtain ⟨h', hh'I, hh'_lt⟩ := hEr K_star hK_mem hW_le_ecer
  have hh'I' := Finset.mem_Icc.mp hh'I
  have hWD_le_Wh' : layerW F D ≤ layerW F h' := layerW_antitone_h F hh'I'.2
  have hKs_er_ne : Ks_er ≠ [] := by
    intro hemp
    have hlen : Ks_er.length = Ks.length - 1 := List.length_erase_of_mem hK_mem
    rw [hemp] at hlen; simp at hlen; omega
  have htoF_ne : Ks_er.toFinset.Nonempty := by
    cases hL : Ks_er with
    | nil => exact absurd hL hKs_er_ne
    | cons K' _ => exact ⟨K', List.mem_toFinset.mpr (by simp)⟩
  obtain ⟨K'', hK''_memF, hK''_max⟩ := Finset.exists_max_image Ks_er.toFinset (fun K => K.card / 2) htoF_ne
  have hK''_mem : K'' ∈ Ks_er := List.mem_toFinset.mp hK''_memF
  have hw_max : ∀ C ∈ Ks_er, C.card / 2 ≤ K''.card / 2 :=
    fun C hC => hK''_max C (List.mem_toFinset.mpr hC)
  have hw_er_eq : (Ks_er.map (fun K => K.card / 2)).sum = w_er := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hmem_er K hK)); omega)
  have hK''_le_wer : K''.card / 2 ≤ w_er := by
    rw [← hw_er_eq]
    exact List.le_sum_of_mem (xs := Ks_er.map (fun K => K.card / 2)) (List.mem_map.mpr ⟨K'', hK''_mem, rfl⟩)
  have hWh'_pos : 1 ≤ layerW F h' := by
    change w_er + X.card + _ < layerW F h' at hh'_lt; omega
  have hWh'_sharp : layerW F h' ≤ w_er + K''.card / 2 - 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨x, _, u, v, hpx, _, _, huv, hcu, hcv, hWh_le⟩ :=
      layerW_achieved_pair_k0 (d := d) (S := S) hn hm hh'I'.1 hWh'_pos
    change layerW F h' ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 at hWh_le
    have htrap : ∀ y ∈ achievableSet Ks_er X, y < countGe (n.drop x) u →
        ((Ks_er.map (fun K => K.card / 2)).sum + X.card) - y < countGe (m.drop (d - x)) v → False := by
      intro y hyA hya hyb
      have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_er
        (fun K hK => (hcomp K (hmem_er K hK)).hodd) hyA (h := h') (u := u) (v := v) hh'I'.1
        (by omega) hya (by change w_er + X.card - y < countGe (m.drop (d - x)) v; rw [← hw_er_eq]; exact hyb)
      have hh'_lt' : w_er + X.card + layerW (shiftFam n m (d + (w_er + X.card))
          (finsetAdd S (achievableSet Ks_er X)) 0) h' < layerW F h' := hh'_lt
      change countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ≤
        w_er + X.card + layerW (shiftFam n m (d + (w_er + X.card))
          (finsetAdd S (achievableSet Ks_er X)) 0) h' at hd
      omega
    have hsum_gt : (Ks_er.map (fun K => K.card / 2)).sum + X.card <
        countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 := by
      have hh'_lt' : w_er + X.card + layerW (shiftFam n m (d + (w_er + X.card))
          (finsetAdd S (achievableSet Ks_er X)) 0) h' < layerW F h' := hh'_lt
      omega
    have hΔ'_mem : (Ks_er.map (fun K => K.card / 2)).sum + X.card ∈ achievableSet Ks_er X :=
      mem_achievableSet_iff.mpr ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl,
        by rw [List.sum_toFinset _ hnd_er]⟩
    have hnot_trap : ∃ y₀ ∈ achievableSet Ks_er X,
        y₀ < ((Ks_er.map (fun K => K.card / 2)).sum + X.card) + 1 ∧
        ((Ks_er.map (fun K => K.card / 2)).sum + X.card) - y₀ < countGe (m.drop (d - x)) v :=
      ⟨(Ks_er.map (fun K => K.card / 2)).sum + X.card, hΔ'_mem, by omega, by omega⟩
    obtain ⟨K_g, hKg_mem, Ks₁_g, hKs₁_g, _, _, hca_le, _, _, hcb_le⟩ :=
      exists_gap_partition_tight_upper hnd_er hcu hcv hsum_gt htrap hnot_trap
    have hKg_le : K_g.card / 2 ≤ K''.card / 2 := hw_max K_g hKg_mem
    have hsplit_er : (∑ K ∈ Ks₁_g, K.card / 2) +
        (∑ K ∈ (Ks_er.toFinset.erase K_g) \ Ks₁_g, K.card / 2) + K_g.card / 2 = w_er := by
      have h1 : (∑ K ∈ (Ks_er.toFinset.erase K_g) \ Ks₁_g, K.card / 2) +
          (∑ K ∈ Ks₁_g, K.card / 2) = ∑ K ∈ Ks_er.toFinset.erase K_g, K.card / 2 :=
        Finset.sum_sdiff hKs₁_g
      have h2 : K_g.card / 2 + ∑ K ∈ Ks_er.toFinset.erase K_g, K.card / 2 =
          ∑ K ∈ Ks_er.toFinset, K.card / 2 :=
        Finset.add_sum_erase Ks_er.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hKg_mem)
      rw [List.sum_toFinset _ hnd_er, hw_er_eq] at h2; omega
    omega
  exact ⟨ht_le_WD, ⟨K'', hK''_mem, le_trans hWD_le_Wh' hWh'_sharp⟩, by omega⟩
theorem uncond_Vin_vertex_edge_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {K_in : Finset (Finset (Fin N))}
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd : ∀ K ∈ K_in, Odd K.card)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let V_in := K_in.biUnion id
    (a.length + excessSum a ≤ 2 * (∑ K ∈ K_in, K.card / 2) + H_R.edgeSet.ncard) ∧
    (2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard) := by
  have credit : ∑ K ∈ K_in, (K.card - 1) = 2 * ∑ K ∈ K_in, K.card / 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun K hK => by obtain ⟨m, hm⟩ := hodd K hK; omega
  simpa only [credit] using starForest_component_bounds hdisj hR_cov ha c
lemma star_pack_selected_sum_le {N D v : ℕ} (hv : 2 ≤ v) {G R H_R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_in : Finset (Finset (Fin N))} (hKin_sub : K_in ⊆ Ks.toFinset)
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hHR_le : H_R ≤ delIntEdgesList G Ks)
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    ∑ i ∈ (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])), (b[i] + 1) ≤
      ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
  let I_v : Finset (Fin b.length) := Finset.univ.filter (fun i => v ≤ b[i])
  have hcenter_in : ∀ i ∈ I_v, ∃ K ∈ K_in, c ⟨i, 0⟩ ∈ K := fun i hi => by
    have hvi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
    by_contra hnot; push Not at hnot
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (show (starForestL b).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
      rcases hR_cov _ _ hRadj with ⟨K, hK, h0K, _⟩ | hH
      · exact absurd h0K (hnot K hK)
      · exact (H_R.mem_neighborFinset ..).mpr hH
    have hinj : Set.InjOn (fun l : Fin b[i] => c ⟨i, l.succ⟩) (Finset.univ : Finset (Fin b[i])) :=
      fun l₁ _ l₂ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin, H_R.card_neighborFinset_eq_degree] at hc
    have := hHR_deg (c ⟨i, 0⟩); omega
  let I_K (K : Finset (Fin N)) : Finset (Fin b.length) := I_v.filter (fun i => c ⟨i, 0⟩ ∈ K)
  have hsum_Iv : ∑ i ∈ I_v, (b[i] + 1) = ∑ K ∈ K_in, ∑ i ∈ I_K K, (b[i] + 1) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp only [Finset.mem_biUnion, I_K, Finset.mem_filter]
      exact ⟨fun hi => by obtain ⟨K, hK, h0K⟩ := hcenter_in i hi; exact ⟨K, hK, hi, h0K⟩,
        fun ⟨_, _, hi, _⟩ => hi⟩
    · intro K₁ hK₁ K₂ hK₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
      exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ hne) (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  rw [show (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])) = I_v from rfl, hsum_Iv]
  refine Finset.sum_le_sum (fun K hK => ?_)
  have hK_Ks : K ∈ Ks := List.mem_toFinset.mp (hKin_sub hK)
  let In_v (i : Fin b.length) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ K)
  let Out_e (i : Fin b.length) : Finset (Sym2 (Fin N)) :=
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).image
      (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
  have hper_i : ∀ i ∈ I_K K, b[i] + 1 ≤ (In_v i).card + (Out_e i).card := fun i hi => by
    have h0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
    let Lin := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)
    let Lout := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)
    have hLsum : Lin.card + Lout.card = b[i] := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
        (p := fun l => c ⟨i, l.succ⟩ ∈ K)
      simp only [Finset.card_univ, Fintype.card_fin] at h1; exact h1
    have hIn_ge : Lin.card + 1 ≤ (In_v i).card := by
      have hsub : insert (c ⟨i, 0⟩) (Lin.image (fun l => c ⟨i, l.succ⟩)) ⊆ In_v i := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h0K⟩
        · rcases Finset.mem_image.mp hw' with ⟨l, hl, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
      have hnot0 : c ⟨i, 0⟩ ∉ Lin.image (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
      have hinj : Set.InjOn (fun l : Fin b[i] => c ⟨i, l.succ⟩) Lin := fun l₁ _ l₂ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injOn hinj] at hc; exact hc
    have hOut_ge : Lout.card ≤ (Out_e i).card := by
      have hinj : Set.InjOn (fun l : Fin b[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) Lout := fun l₁ _ l₂ _ heq => by
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective h2)).2)
        · exact absurd (eq_of_heq (Sigma.mk.inj (c.injective h1)).2).symm (Fin.succ_ne_zero _)
      rw [Finset.card_image_of_injOn hinj]
    omega
  have hsum_In : ∑ i ∈ I_K K, (In_v i).card ≤ K.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ w hw => (Finset.mem_filter.mp hw).2))
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hw₁).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hw₂).1 with ⟨j₂, _, heq⟩
      exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hsum_Out : ∑ i ∈ I_K K, (Out_e i).card ≤ bdryDef G D K := by
    have hbdry_eq := bdryEdgeCount_le_sum_bdryDef hHR_le hcomp (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hK_Ks))
    simp only [Finset.sum_singleton] at hbdry_eq
    refine le_trans ?_ hbdry_eq
    unfold bdryEdgeCount
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card (Finset.biUnion_subset.mpr (fun i hi e he => ?_))
      have h0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      have hl_notK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hl).2
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (show (starForestL b).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
      have hHadj : H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        rcases hR_cov _ _ hRadj with ⟨K', hK', h0K', hlK'⟩ | hH
        · have hEq : K' = K := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj hK' hK hne) h0K' h0K
          exact absurd (hEq ▸ hlK') hl_notK
        · exact hH
      exact Finset.mem_filter.mpr ⟨H_R.mem_edgeFinset.mpr hHadj, c ⟨i, 0⟩,
        Finset.mem_biUnion.mpr ⟨K, Finset.mem_singleton_self K, h0K⟩, Sym2.mem_mk_left ..⟩
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨l₂, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (congrArg Sigma.fst (c.injective h1)).symm
      · exact hne (congrArg Sigma.fst (c.injective h1)).symm
  have hsum := Finset.sum_le_sum hper_i
  have hsumR : ∑ i ∈ I_K K, ((In_v i).card + (Out_e i).card) =
      (∑ i ∈ I_K K, (In_v i).card) + ∑ i ∈ I_K K, (Out_e i).card := Finset.sum_add_distrib
  omega
theorem deg_v_star_pack_sum_bound {N D v : ℕ} (hv : 2 ≤ v) {G R H_R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_in : Finset (Finset (Fin N))} (hKin_sub : K_in ⊆ Ks.toFinset)
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hHR_le : H_R ≤ delIntEdgesList G Ks)
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {b : List ℕ} (hb_leD : ∀ i : Fin b.length, b[i] ≤ D) (c : (starForestL b).Copy R) :
    v * countGe b v + ∑ h ∈ Finset.Icc v D, countGe b h ≤
      ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
  let I_v : Finset (Fin b.length) := Finset.univ.filter (fun i => v ≤ b[i])
  have hlhs_eq : v * countGe b v + ∑ h ∈ Finset.Icc v D, countGe b h = ∑ i ∈ I_v, (b[i] + 1) := by
    have hsum_cnt : ∑ h ∈ Finset.Icc v D, countGe b h = ∑ i ∈ I_v, (b[i] + 1 - v) := by
      have h1 : ∀ h ∈ Finset.Icc v D, countGe b h =
          ∑ i ∈ I_v, if h ≤ b[i] then 1 else 0 := fun h hh => by
        rw [countGe_eq_card_fin, Finset.card_filter]
        refine (Finset.sum_subset (Finset.filter_subset ..) (fun i _ hnot => ?_)).symm
        have hlt : b[i] < v := by
          by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        have hv_le : v ≤ h := (Finset.mem_Icc.mp hh).1
        rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hbiD : b[i] ≤ D := hb_leD i
      rw [← Finset.card_filter]
      have hEq : (Finset.Icc v D).filter (fun h => h ≤ b[i]) = Finset.Icc v b[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hEq, Nat.card_Icc]
    have hIv_card : I_v.card = countGe b v := (countGe_eq_card_fin b v).symm
    rw [hsum_cnt, ← hIv_card]
    have hmul : v * I_v.card = ∑ _i ∈ I_v, v := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hvi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
    omega
  rw [hlhs_eq]
  exact star_pack_selected_sum_le hv hcomp hKin_sub hdisj hHR_le hHR_deg hR_cov c
theorem deg_v_star_pack_bound {N D v : ℕ} (hv : 2 ≤ v) {G R H_R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_in : Finset (Finset (Fin N))} (hKin_sub : K_in ⊆ Ks.toFinset)
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hHR_le : H_R ≤ delIntEdgesList G Ks)
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    (v + 1) * countGe b v ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
  let I_v : Finset (Fin b.length) := Finset.univ.filter (fun i => v ≤ b[i])
  have hIv_card : I_v.card = countGe b v := (countGe_eq_card_fin b v).symm
  rw [← hIv_card]
  have hcount : (v + 1) * I_v.card = ∑ _i ∈ I_v, (v + 1) := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcount]
  exact (Finset.sum_le_sum (fun i hi => Nat.add_le_add_right (Finset.mem_filter.mp hi).2 1)).trans
    (star_pack_selected_sum_le hv hcomp hKin_sub hdisj hHR_le hHR_deg hR_cov c)
theorem capped_greedy_peel_downwards {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) (M : ℕ) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (Us h_min).card ≤ M ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (h_min - 1) * (Us h_min).card + (∑ h ∈ Finset.Icc h_min d_hi, (Us h).card) +
        (deleteVertsEdges H (Us h_min)).edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨Us, top, cap, mono, deg, bound⟩ := capped_greedy_peel_all_cutoffs H h1 hle hHdeg M
  exact ⟨Us, top, cap, mono, deg, bound h_min (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)⟩
theorem red_cover_a_x_deg2_bound {N : ℕ} {R : SimpleGraph (Fin N)}
    {Ks : Finset (Finset (Fin N))} (hdisj : (Ks : Set (Finset (Fin N))).PairwiseDisjoint id)
    {S_red : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ Ks, x ∈ K ∧ y ∈ K) ∨ x ∈ S_red ∨ y ∈ S_red)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    2 * a.length + countGe a 2 ≤ (∑ K ∈ Ks, K.card) + 3 * S_red.card := by
  let V_K : Finset (Fin N) := Ks.biUnion id
  have hVK_card : V_K.card = ∑ K ∈ Ks, K.card := Finset.card_biUnion hdisj
  let starV (i : Fin a.length) : Finset (Fin N) :=
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)
  have hstar_disj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint starV := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hstar_card : ∀ i : Fin a.length, (starV i).card = a[i] + 1 := fun i => by
    dsimp only [starV]
    have hinj : Set.InjOn (fun j : Fin (a[i] + 1) => c ⟨i, j⟩) (Finset.univ : Finset (Fin (a[i] + 1))) :=
      fun j₁ _ j₂ _ heq => eq_of_heq (Sigma.mk.inj (c.injective heq)).2
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  let I_hit : Finset (Fin a.length) := Finset.univ.filter (fun i => ¬ Disjoint (starV i) S_red)
  let I_in : Finset (Fin a.length) := Finset.univ.filter (fun i => Disjoint (starV i) S_red)
  have hIhit_le : I_hit.card ≤ S_red.card := by
    have h1 : ∀ i ∈ I_hit, 1 ≤ (starV i ∩ S_red).card := fun i hi =>
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hi).2)
    have h2 : I_hit.card ≤ ∑ i ∈ I_hit, (starV i ∩ S_red).card := by
      have := Finset.sum_le_sum h1; rwa [Finset.sum_const, smul_eq_mul, mul_one] at this
    have h3 : ∑ i ∈ I_hit, (starV i ∩ S_red).card = (I_hit.biUnion (fun i => starV i ∩ S_red)).card := by
      refine (Finset.card_biUnion (fun i₁ _ i₂ _ hne => ?_)).symm
      dsimp only [Function.onFun]
      exact (hstar_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne).mono Finset.inter_subset_left Finset.inter_subset_left
    exact le_trans h2 (h3 ▸ Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right)))
  have hIin_sub : ∀ i ∈ I_in, starV i ⊆ V_K := fun i hi v hv => by
    have hdisj_i : Disjoint (starV i) S_red := (Finset.mem_filter.mp hi).2
    have hpos : 1 ≤ a[i] := isValidSeq_pos ha i
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    by_cases hj : j = 0
    · subst hj
      let l₀ : Fin a[i] := ⟨0, by omega⟩
      have hadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l₀.succ⟩) :=
        c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l₀.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l₀).symm])
      rcases hR_cov _ _ hadj with ⟨K, hK, h0K, _⟩ | h0S | hlS
      · exact Finset.mem_biUnion.mpr ⟨K, hK, h0K⟩
      · exact absurd h0S (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
      · exact absurd hlS (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨l₀.succ, Finset.mem_univ _, rfl⟩))
    · have hadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, j⟩) :=
        c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, j⟩ by simp [starForestL, starForest, Ne.symm hj])
      rcases hR_cov _ _ hadj with ⟨K, hK, _, hjK⟩ | h0S | hjS
      · exact Finset.mem_biUnion.mpr ⟨K, hK, hjK⟩
      · exact absurd h0S (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
      · exact absurd hjS (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hsum_in : ∑ i ∈ I_in, (2 + if 2 ≤ a[i] then 1 else 0) ≤ V_K.card := by
    calc ∑ i ∈ I_in, (2 + if 2 ≤ a[i] then 1 else 0)
        ≤ ∑ i ∈ I_in, (starV i).card := Finset.sum_le_sum (fun i _ => by
          rw [hstar_card i]; have := isValidSeq_pos ha i; split_ifs <;> omega)
      _ = (I_in.biUnion starV).card := (Finset.card_biUnion (fun i₁ _ i₂ _ hne =>
          hstar_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne)).symm
      _ ≤ V_K.card := Finset.card_le_card (Finset.biUnion_subset.mpr hIin_sub)
  have hsum_hit : ∑ i ∈ I_hit, (2 + if 2 ≤ a[i] then 1 else 0) ≤ 3 * S_red.card := by
    calc ∑ i ∈ I_hit, (2 + if 2 ≤ a[i] then 1 else 0)
        ≤ ∑ _i ∈ I_hit, 3 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
      _ = 3 * I_hit.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * S_red.card := Nat.mul_le_mul_left 3 hIhit_le
  have htot : ∑ i : Fin a.length, (2 + if 2 ≤ a[i] then 1 else 0) = 2 * a.length + countGe a 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm, countGe_eq_card_fin, Finset.card_filter]
  have hpart : (∑ i ∈ I_in, (2 + if 2 ≤ a[i] then 1 else 0)) +
      (∑ i ∈ I_hit, (2 + if 2 ≤ a[i] then 1 else 0)) =
      ∑ i : Fin a.length, (2 + if 2 ≤ a[i] then 1 else 0) := by
    have hdisj_ih : Disjoint I_in I_hit :=
      Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    rw [← Finset.sum_union hdisj_ih]
    congr 1; ext i; simp only [I_in, I_hit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  omega
theorem hEr_WD_ub_Kmax {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    ∃ K_max ∈ Ks, (∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2) ∧
      ∃ K₂ ∈ Ks.erase K_max,
        b_top.length ≤ layerW (shiftFam n m d S 0) D ∧
        layerW (shiftFam n m d S 0) D ≤
          ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1 := by
  have hne : Ks ≠ [] := by intro h; rw [h] at hK2; simp at hK2
  obtain ⟨K_max, hKm, hKmax⟩ := exists_max_mem Ks hne (fun K => K.card / 2)
  obtain ⟨ht_le, ⟨K₂, hK₂, hWD_le⟩, _⟩ := hEr_WD_ub hD hn hm hS hmem haD hb2 hnd hK2 hcomp hWtop_2e hEr hKm
  exact ⟨K_max, hKm, hKmax, K₂, hK₂, ht_le, hWD_le⟩
end Erdos561
end Mod299
section Mod300
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma chit_brB_smallW_arith {D W ec : ℕ} (hD : 4 ≤ D) (hW1 : 1 ≤ W) (hW4 : W ≤ 4)
    (hec : D * W ≤ 2 * ec) :
    (W - 1) + (D - 3) * (W - 2) + (W - 1) ≤ ec := by
  interval_cases W
  · simp
  · simp; omega
  · have : 2 * (2 + (D - 3) * 1 + 2) ≤ 3 * D := by omega
    omega
  · have : 2 * (3 + (D - 3) * 2 + 3) = 4 * D := by omega
    omega
private lemma chit_brB_largeW_arith {D W p ec ec_sub : ℕ}
    (hD : 4 ≤ D) (hW5 : 5 ≤ W) (hec : D * W ≤ 2 * ec)
    (hp : p = if D = 4 then 2 else if W ≤ 5 then 2 else W / 2)
    (hec_sub : D * (W - p) ≤ 2 * ec_sub) :
    2 ≤ p ∧ p < W ∧ W ≤ ec_sub ∧
    (W - 1) + (D - 3) * (W - 2) + W ≤ (p - 1) * (ec_sub - W + 1) + ec := by
  by_cases hD4 : D = 4
  · subst hD4
    have hp2 : p = 2 := by simp [hp]
    subst hp2
    refine ⟨by omega, by omega, by omega, ?_⟩
    omega
  · have hD5 : 5 ≤ D := by omega
    by_cases hW5eq : W = 5
    · subst hW5eq
      have hp2 : p = 2 := by simp [hp, hD4]
      subst hp2
      refine ⟨by omega, by omega, by omega, ?_⟩
      omega
    · have hW6 : 6 ≤ W := by omega
      have hp_eq : p = W / 2 := by simp [hp, hD4, show ¬ W ≤ 5 by omega]
      have hp3 : 3 ≤ p := by omega
      have hp_lt : p < W := by omega
      have h2Wp : W ≤ 2 * (W - p) := by omega
      have h5Wp : 5 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD5
      have hW_le_ecs : W ≤ ec_sub := by omega
      refine ⟨by omega, hp_lt, hW_le_ecs, ?_⟩
      have hsub_lb : (D - 4) * (W - p) + 2 ≤ D * (W - p) - 2 * W + 2 := by
        have hD4s : D * (W - p) = (D - 4) * (W - p) + 4 * (W - p) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hsub_2 : D * (W - p) - 2 * W + 2 ≤ 2 * (ec_sub - W + 1) := by omega
      have hstep1 : 2 * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) :=
        le_trans (Nat.mul_le_mul_left 2 (le_trans hsub_lb hsub_2))
          (Nat.mul_le_mul_right _ (by omega : 2 ≤ p - 1))
      have hstep2 : (D - 4) * W + 4 ≤ 2 * ((D - 4) * (W - p) + 2) := by
        have h1 : (D - 4) * W ≤ (D - 4) * (2 * (W - p)) := Nat.mul_le_mul_left _ h2Wp
        linarith only [h1]
      have h2rhs : 2 * ((p - 1) * (ec_sub - W + 1) + ec) =
          (p - 1) * (2 * (ec_sub - W + 1)) + 2 * ec := by ring
      have hclean : 2 * ((W - 1) + (D - 3) * (W - 2) + W) + 4 * D =
          D * W + (D - 4) * W + 2 * W + 10 := by
        zify [show 4 ≤ D by omega, show 3 ≤ D by omega, show 2 ≤ W by omega, show 1 ≤ W by omega]; ring
      by_cases hp3eq : p = 3
      · have hW7 : W ≤ 7 := by omega
        have hstep1' : 2 * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) := hstep1
        linarith only [hclean, h2rhs, hec, hstep1', hstep2, hD5, hW7]
      · have hp4 : 4 ≤ p := by omega
        have hWp4 : 4 ≤ W - p := by omega
        have hD4_1 : 1 ≤ D - 4 := by omega
        have h1 : (p - 1) * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) :=
          Nat.mul_le_mul_left _ (le_trans hsub_lb hsub_2)
        have hsplit_p : (p - 1) * ((D - 4) * (W - p) + 2) =
            2 * ((D - 4) * (W - p)) + (p - 3) * ((D - 4) * (W - p)) + 2 * (p - 1) := by
          zify [show 3 ≤ p by omega, show 1 ≤ p by omega]; ring
        have h2 : (D - 4) * W ≤ 2 * ((D - 4) * (W - p)) := by
          have := Nat.mul_le_mul_left (D - 4) h2Wp; linarith only [this]
        have h3 : (p - 3) * 4 ≤ (p - 3) * ((D - 4) * (W - p)) :=
          Nat.mul_le_mul_left _ (by nlinarith only [hD4_1, hWp4])
        have h4 : 2 * W + 10 ≤ (p - 3) * 4 + 2 * (p - 1) + 4 * D := by omega
        linarith only [hclean, h2rhs, hec, h1, hsplit_p, h2, h3, h4]
theorem gap3_leaf3_d4_multi_K_2inT_brB_Chit {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hbrB : countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ W at hWtop_ge
  have hW2_val : layerW F 2 = a_top.length + countGe b_top 2 - 1 := by
    rw [hW2_eq]; exact max_eq_right (le_of_lt hbrB)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hcb2_le_W : countGe b_top 2 ≤ W := by omega
  have hW_pos : 1 ≤ W := by omega
  have hcb2_le_t : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
  have hca2_lt_s : countGe a_top 2 < a_top.length := by omega
  have h1_drop : layerW F 1 ≤ Δ + layerW F' 1 := by
    obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 1) (u := 1) (v := 1) le_rfl (by omega)
      (by rwa [ns_countGe_one_eq_length ha_v])
      (by rw [ns_countGe_one_eq_length hb_v]; exact hyb)
    rw [ns_countGe_one_eq_length ha_v, ns_countGe_one_eq_length hb_v] at hd
    change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hd
    omega
  have hs_le_Δ : a_top.length ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hΔA : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hΔA (h := 2) (u := 1) (v := 2) (by omega) (by omega)
      (by rwa [ns_countGe_one_eq_length ha_v]) (by change Δ - Δ < countGe b_top 2; omega)
    rw [ns_countGe_one_eq_length ha_v] at hd
    change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hd
    omega
  have hW2_ub : layerW F 2 ≤ Δ + (W - 1) := by omega
  have hmid_ub : ∀ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤ Δ + (W - 2) := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    by_cases hCh : max (countGe a_top h + b_top.length - 1)
        (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW F h
    · obtain ⟨_, _, _, _, _, _, u, _, _, _, _, _, _, _, _, _, _, _, _, hWh_ca, _, _⟩ :=
        chit_achiever_props (by omega) hn hm hS hmem haD hb2
          (Finset.mem_Icc.mpr ⟨hhI.1, by omega⟩) hCh
      have hcu_le : countGe a_top u ≤ a_top.length := List.length_filter_le ..
      change layerW F h ≤ countGe a_top u - 1 at hWh_ca
      omega
    · push Not at hCh
      have hca_h : countGe a_top h ≤ countGe a_top 2 := ns_countGe_antitone a_top (by omega)
      have hca_hm1 : countGe a_top (h - 1) ≤ countGe a_top 2 := ns_countGe_antitone a_top (by omega)
      omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hΔ_pos : 1 ≤ Δ := by
    have hK0 : ∃ K ∈ Ks, True := by cases Ks with | nil => simp at hK2 | cons K _ => exact ⟨K, by simp, trivial⟩
    omega
  have hF'_1_le : layerW F' 1 ≤ targetLFam F' := by
    have h1 := sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) D
    have hmem1 : 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem1) h1
  by_cases hW4 : W ≤ 4
  · refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
      (fun _ h => h) hcomp he_X hΔ_pos ?_
    change targetLFam F ≤ D * Δ + e_const + targetLFam F'
    have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
        layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
      have hset : Finset.Icc 1 D = insert 1 (insert 2 (insert D (Finset.Icc 3 (D - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega)]; ring
    have hsum_mid : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤ (D - 3) * (Δ + (W - 2)) := by
      calc ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h
          ≤ ∑ _h ∈ Finset.Icc 3 (D - 1), (Δ + (W - 2)) := Finset.sum_le_sum hmid_ub
        _ = (D - 3) * (Δ + (W - 2)) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show D - 1 + 1 - 3 = D - 3 by omega]
    have harith := chit_brB_smallW_arith hD hW_pos hW4 hWtop_2e
    have hDmul : 3 * Δ + (D - 3) * Δ = D * Δ := by rw [← Nat.add_mul]; congr 1; omega
    have hmul_mid : (D - 3) * (Δ + (W - 2)) = (D - 3) * Δ + (D - 3) * (W - 2) := Nat.mul_add ..
    have hW_eq : W = (W - 1) + 1 := by omega
    change layerW F D + X.card + 1 ≤ Δ at hWD_bd
    linarith only [hLF_sum, hsum_1D, h1_drop, hW2_ub, hsum_mid, hmul_mid, hWD_bd, harith, hDmul, hF'_1_le, hW_eq]
  ·
    push Not at hW4
    set p := if D = 4 then 2 else if W ≤ 5 then 2 else W / 2
    have hW_le_len : W ≤ Ks.length := by
      have : D * W ≤ D * Ks.length := le_trans hWtop_2e (two_mul_econst_le_D_mul_len G D Ks)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hp_ge2 : 2 ≤ p := by dsimp only [p]; split_ifs <;> omega
    have hp_lt : p < Ks.length := by dsimp only [p]; split_ifs <;> omega
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub_m, hdrop_m, hge_w, hsum_f, _⟩ :=
      exists_top_p_erase p Ks hnd hdisj hp_lt
    have hsub_ne : Ks_sub ≠ [] := by intro hemp; subst hemp; simp at hlen_s; omega
    obtain ⟨K_rem, hKrem_mem, hKrem_max⟩ := exists_max_mem Ks_sub hsub_ne (fun K => K.card / 2)
    set w_rem := K_rem.card / 2
    set w_drop := (Ks_drop.map (fun K => (K.card - 1) / 2)).sum
    set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
    set Δ_sub := w_sub + X.card
    set ec_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
    set ec_drop := (Ks_drop.map (fun K => (D - bdryDef G D K) / 2)).sum
    have hΔ_eq_sum : Δ = Δ_sub + w_drop := by
      have := hsum_f (fun K => (K.card - 1) / 2); dsimp only [Δ, w_tot, Δ_sub, w_sub, w_drop] at *; omega
    have hec_eq_sum : e_const = ec_sub + ec_drop := hsum_f (fun K => (D - bdryDef G D K) / 2)
    have hec_sub_lb : D * (W - p) ≤ 2 * ec_sub := by
      have hd_ub := two_mul_econst_le_D_mul_len G D Ks_drop
      rw [hlen_d] at hd_ub
      have hp_le_W : p ≤ W := by dsimp only [p]; split_ifs <;> omega
      have hDp : D * (W - p) + D * p = D * W := by rw [← Nat.mul_add, Nat.sub_add_cancel hp_le_W]
      change 2 * ec_drop ≤ D * p at hd_ub
      omega
    obtain ⟨_, _, hW_le_ecs, harith⟩ := chit_brB_largeW_arith hD (by omega) hWtop_2e rfl hec_sub_lb
    have hw_drop_eq : (Ks_drop.map (fun K => K.card / 2)).sum = w_drop := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hdrop_m K hK)); omega)
    have hw_drop_lb : p * w_rem ≤ w_drop := by
      rw [← hw_drop_eq]
      have h1 : (Ks_drop.map (fun _ => w_rem)).sum ≤ (Ks_drop.map (fun K => K.card / 2)).sum :=
        List.sum_le_sum (fun K hK => hge_w K hK K_rem hKrem_mem)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen_d] at h1; exact h1
    set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
    set L_low := (Finset.Icc 1 D).filter (fun h => layerW F h ≤ Δ_sub + w_rem)
    have hhi_drop : ∀ h ∈ (Finset.Icc 1 D) \ L_low, layerW F h ≤ Δ_sub + layerW F_sub h := by
      intro h hh
      rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotL⟩
      have hgt : Δ_sub + w_rem < layerW F h := by
        by_contra hle; push Not at hle; exact hnotL (Finset.mem_filter.mpr ⟨hI, hle⟩)
      exact max_gap_layerW_drop hn hm hS hnd_s (fun K hK => hcomp K (hsub_m K hK)) hKrem_max
        (Finset.mem_Icc.mp hI).1 hgt
    by_cases hIH_ok : (∑ h ∈ L_low, (layerW F h - Δ_sub)) + W ≤ ec_sub
    · have hsum_Fsub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub :=
        sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) D
      have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
      have hL_sub : L_low ⊆ Finset.Icc 1 D := Finset.filter_subset ..
      have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub
      have hsplitR := Finset.sum_sdiff (f := fun h => Δ_sub + layerW F_sub h) hL_sub
      have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ_sub + layerW F_sub h) = D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
      have hhi_sum := Finset.sum_le_sum hhi_drop
      have hlo_sum : ∑ h ∈ L_low, layerW F h ≤ (∑ h ∈ L_low, Δ_sub) + ∑ h ∈ L_low, (layerW F h - Δ_sub) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun _ _ => by omega)
      have hlo_R : ∑ h ∈ L_low, Δ_sub ≤ ∑ h ∈ L_low, (Δ_sub + layerW F_sub h) :=
        Finset.sum_le_sum (fun _ _ => Nat.le_add_right ..)
      have hΔsub_pos : 1 ≤ w_sub + X.card := by
        have hge3 := (hcomp K_rem (hsub_m K_rem hKrem_mem)).hge
        have hle : (K_rem.card - 1) / 2 ≤ w_sub :=
          List.le_sum_of_mem (xs := Ks_sub.map (fun K => (K.card - 1) / 2))
            (List.mem_map.mpr ⟨K_rem, hKrem_mem, rfl⟩)
        omega
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd_s hdisj_s hsub_m hcomp he_X
        hΔsub_pos ?_
      change targetLFam F ≤ D * Δ_sub + ec_sub + targetLFam F_sub
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hhi_sum, hlo_sum, hlo_R, hIH_ok, hsum_Fsub_le]
    ·
      push Not at hIH_ok
      set k_low := L_low.card
      have hL_sub3 : L_low ⊆ Finset.Icc 3 D := by
        intro h hh
        have hI := (Finset.mem_filter.mp hh).1
        have hle := (Finset.mem_filter.mp hh).2
        have hhI := Finset.mem_Icc.mp hI
        have hΔsub_le : Δ_sub + w_rem ≤ Δ := by
          rw [hΔ_eq_sum]
          have h1 : w_rem ≤ p * w_rem := Nat.le_mul_of_pos_left w_rem (by omega)
          omega
        have hW2_le_W1 : layerW F 2 ≤ layerW F 1 := by
          rw [hW2_val, hW1_eq]
          exact Nat.sub_le_sub_right (Nat.add_le_add_left hcb2_le_t a_top.length) 1
        have h1ne : h ≠ 1 := by intro h1; subst h1; linarith only [hle, hΔsub_le, hW2_le_W1, h2_trap]
        have h2ne : h ≠ 2 := by intro h2; subst h2; linarith only [hle, hΔsub_le, h2_trap]
        exact Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩
      have hlo_wrem : ∑ h ∈ L_low, (layerW F h - Δ_sub) ≤ k_low * w_rem := by
        calc ∑ h ∈ L_low, (layerW F h - Δ_sub)
            ≤ ∑ _h ∈ L_low, w_rem := Finset.sum_le_sum (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
          _ = k_low * w_rem := by rw [Finset.sum_const, smul_eq_mul]
      have hk_wrem : ec_sub - W + 1 ≤ k_low * w_rem := by omega
      have hsave_lo : (p - 1) * (ec_sub - W + 1) ≤ k_low * (w_drop - w_rem) := by
        have h1 : (p - 1) * w_rem ≤ w_drop - w_rem := by
          have : p * w_rem = (p - 1) * w_rem + w_rem := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        calc (p - 1) * (ec_sub - W + 1)
            ≤ (p - 1) * (k_low * w_rem) := Nat.mul_le_mul_left _ hk_wrem
          _ = k_low * ((p - 1) * w_rem) := by ring
          _ ≤ k_low * (w_drop - w_rem) := Nat.mul_le_mul_left _ h1
      have hsum_lo : (∑ h ∈ L_low, layerW F h) + k_low * (w_drop - w_rem) ≤ k_low * Δ := by
        have hwr_le : w_rem ≤ w_drop := le_trans (Nat.le_mul_of_pos_left w_rem (by omega)) hw_drop_lb
        have hsub_eq : w_rem + (w_drop - w_rem) = w_drop := Nat.add_sub_of_le hwr_le
        have h1 : ∑ h ∈ L_low, (layerW F h + (w_drop - w_rem)) ≤ ∑ _h ∈ L_low, Δ :=
          Finset.sum_le_sum (fun h hh => by
            have hle := (Finset.mem_filter.mp hh).2
            calc layerW F h + (w_drop - w_rem)
                ≤ (Δ_sub + w_rem) + (w_drop - w_rem) := Nat.add_le_add_right hle _
              _ = Δ_sub + (w_rem + (w_drop - w_rem)) := Nat.add_assoc ..
              _ = Δ := by rw [hsub_eq, ← hΔ_eq_sum])
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
        exact h1
      set M_mid := (Finset.Icc 3 D) \ L_low
      have hM_card_le : M_mid.card + k_low = D - 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hL_sub3
        rw [Nat.card_Icc] at h1; change M_mid.card + k_low = D + 1 - 3 at h1; omega
      have hmid_all : ∀ h ∈ M_mid, layerW F h ≤ Δ + (W - 2) := fun h hh => by
        have hI := Finset.mem_Icc.mp (Finset.sdiff_subset hh)
        by_cases hDeq : h = D
        · subst h; change layerW F D + X.card + 1 ≤ Δ at hWD_bd; omega
        · exact hmid_ub h (Finset.mem_Icc.mpr ⟨hI.1, by omega⟩)
      have hk1 : 1 ≤ k_low := by
        by_contra h0; push Not at h0; have : k_low = 0 := by omega
        rw [this, zero_mul] at hk_wrem; omega
      have hM_le_D3 : M_mid.card ≤ D - 3 := by omega
      have hsum_mid : ∑ h ∈ M_mid, layerW F h ≤ M_mid.card * Δ + (D - 3) * (W - 2) := by
        calc ∑ h ∈ M_mid, layerW F h
            ≤ ∑ _h ∈ M_mid, (Δ + (W - 2)) := Finset.sum_le_sum hmid_all
          _ = M_mid.card * Δ + M_mid.card * (W - 2) := by
              rw [Finset.sum_const, smul_eq_mul, Nat.mul_add]
          _ ≤ M_mid.card * Δ + (D - 3) * (W - 2) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hM_le_D3) _
      have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
          layerW F 1 + layerW F 2 + (∑ h ∈ M_mid, layerW F h) + (∑ h ∈ L_low, layerW F h) := by
        have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
          have hIcc : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
        have h2 := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub3
        change (∑ h ∈ M_mid, layerW F h) + ∑ h ∈ L_low, layerW F h = ∑ h ∈ Finset.Icc 3 D, layerW F h at h2
        linarith only [h1, h2]
      have hDmul : Δ + Δ + M_mid.card * Δ + k_low * Δ = D * Δ := by
        have : 1 + 1 + M_mid.card + k_low = D := by omega
        calc Δ + Δ + M_mid.card * Δ + k_low * Δ
            = (1 + 1 + M_mid.card + k_low) * Δ := by ring
          _ = D * Δ := by rw [this]
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
        (fun _ h => h) hcomp he_X hΔ_pos ?_
      change targetLFam F ≤ D * Δ + e_const + targetLFam F'
      change W - 1 + (D - 3) * (W - 2) + W ≤ (p - 1) * (ec_sub - W + 1) + e_const at harith
      linarith only [hLF_sum, hsum_1D, h1_drop, hW2_ub, hsum_mid, hsum_lo, hsave_lo, harith, hDmul, hF'_1_le]
end Erdos561
end Mod300
section Mod301
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma oddDegDComp_two_mul_w_ge_D {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) : D ≤ 2 * (K.card / 2) := by
  have hge := hK.hge
  have hodd := oddDegDComp_card_eq hK
  rcases Nat.even_or_odd D with ⟨k, hk⟩ | hDodd
  · omega
  · have hge2 := hK.hge_odd hDodd; omega
lemma oddDegDComp_budget_le {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hD : 2 ≤ D) (hK : OddDegDComp G D K) :
    K.card + bdryDef G D K ≤ 2 * (K.card / 2) + D - 1 := by
  have hodd := oddDegDComp_card_eq hK
  have hb := hK.hb_le
  omega
lemma oddDegDComp_red_budget_le {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star : Finset (Fin N)} {Ks₁ : Finset (Finset (Fin N))}
    (hD : 2 ≤ D) (hnot : K_star ∉ Ks₁)
    (hKstar : OddDegDComp G D K_star) (hKs₁ : ∀ K ∈ Ks₁, OddDegDComp G D K) :
    ∑ K ∈ insert K_star Ks₁, (K.card + bdryDef G D K) ≤
      2 * (K_star.card / 2) + 4 * (∑ K ∈ Ks₁, K.card / 2) + D - 1 := by
  rw [Finset.sum_insert hnot]
  have h1 := oddDegDComp_budget_le hD hKstar
  have h2 : ∑ K ∈ Ks₁, (K.card + bdryDef G D K) ≤ 4 * ∑ K ∈ Ks₁, K.card / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun K hK => ?_)
    have hb := oddDegDComp_budget_le hD (hKs₁ K hK)
    have hD2 := oddDegDComp_two_mul_w_ge_D (hKs₁ K hK)
    omega
  omega
lemma delIntEdgesList_adj_iff_l3 {N : ℕ} (G : SimpleGraph (Fin N)) (L : List (Finset (Fin N)))
    (u v : Fin N) :
    (delIntEdgesList G L).Adj u v ↔ G.Adj u v ∧ ∀ K ∈ L, ¬ (u ∈ K ∧ v ∈ K) :=
  delIntEdgesList_adj_iff G L u v
lemma exists_copy_a_in_del_Ks2 {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (hb : IsValidSeq b) (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks₂ : List (Finset (Fin N))} (hnd : Ks₂.Nodup) (hdisj : Ks₂.Pairwise Disjoint)
    (hW2_lt : (Ks₂.map (fun K => K.card / 2)).sum < b.length) :
    Nonempty ((starForestL a).Copy (delIntEdgesList G Ks₂)) := by
  rcases hArr (delIntEdgesList G Ks₂) (delIntEdgesList_le G Ks₂) with hRed | hBlue
  · exact hRed
  · exfalso
    rcases hBlue with ⟨cB⟩
    have hB_adj : ∀ i : Fin b.length,
        ∃ K ∈ Ks₂, cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, ⟨1, Nat.succ_lt_succ (isValidSeq_pos hb i)⟩⟩ ∈ K := by
      intro i
      have h0 : 0 < b[i] := isValidSeq_pos hb i
      have hadj := cB.toHom.map_rel
        (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i ⟨0, h0⟩)
      have hGadj : G.Adj (cB ⟨i, 0⟩) (cB ⟨i, ⟨1, Nat.succ_lt_succ h0⟩⟩) := hadj.1
      have hnotR : ¬ (delIntEdgesList G Ks₂).Adj (cB ⟨i, 0⟩) (cB ⟨i, ⟨1, Nat.succ_lt_succ h0⟩⟩) := hadj.2
      rw [delIntEdgesList_adj_iff_l3] at hnotR
      push Not at hnotR
      exact hnotR hGadj
    let pairVerts : Fin b.length → Finset (Fin N) := fun i =>
      {cB ⟨i, 0⟩, cB ⟨i, ⟨1, Nat.succ_lt_succ (isValidSeq_pos hb i)⟩⟩}
    have hpair_card : ∀ i : Fin b.length, (pairVerts i).card = 2 := fun i => by
      refine Finset.card_pair (fun hEq => ?_)
      have hfin := eq_of_heq (Sigma.ext_iff.mp (cB.injective hEq)).2
      exact absurd (congrArg Fin.val hfin) (by simp)
    have hpair_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (pairVerts i) (pairVerts j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun v hv1 hv2 => by
        simp only [pairVerts, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with hEq | hEq <;>
          exact hij (Sigma.ext_iff.mp (cB.injective hEq)).1)
    let fK : Finset (Fin N) → Finset (Fin b.length) := fun K =>
      Finset.univ.filter (fun i => cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, ⟨1, Nat.succ_lt_succ (isValidSeq_pos hb i)⟩⟩ ∈ K)
    have hfK_le : ∀ K ∈ Ks₂.toFinset, (fK K).card ≤ K.card / 2 := fun K _ => by
      have hsub : (fK K).biUnion pairVerts ⊆ K :=
        Finset.biUnion_subset.mpr (fun i hi v hv => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          simp only [pairVerts, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption)
      have hbi := Finset.card_biUnion (s := fK K) (t := pairVerts) (fun i _ j _ hij => hpair_disj i j hij)
      have hle := Finset.card_le_card hsub
      rw [hbi] at hle
      have hsum2 : ∑ i ∈ fK K, (pairVerts i).card = 2 * (fK K).card := by
        rw [Finset.sum_congr rfl (fun i _ => hpair_card i), Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have huniv_sub : (Finset.univ : Finset (Fin b.length)) ⊆ Ks₂.toFinset.biUnion fK := fun i _ => by
      rcases hB_adj i with ⟨K, hK, h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
    have hdisj_all : ∀ K1 ∈ Ks₂, ∀ K2 ∈ Ks₂, K1 ≠ K2 → Disjoint K1 K2 := by
      clear * - hdisj
      induction hdisj with
      | nil => simp
      | cons h _ ih =>
        intro K1 h1 K2 h2 hne
        simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl hne
        · exact h K2 h2
        · exact (h K1 h1).symm
        · exact ih K1 h1 K2 h2 hne
    have hdisj_fK : ∀ K1 ∈ Ks₂.toFinset, ∀ K2 ∈ Ks₂.toFinset, K1 ≠ K2 → Disjoint (fK K1) (fK K2) :=
      fun K1 h1 K2 h2 hne => Finset.disjoint_left.mpr (fun i hi1 hi2 => by
        have hK12 := hdisj_all K1 (List.mem_toFinset.mp h1) K2 (List.mem_toFinset.mp h2) hne
        exact Finset.disjoint_left.mp hK12 (Finset.mem_filter.mp hi1).2.1 (Finset.mem_filter.mp hi2).2.1)
    have hblen : b.length ≤ ∑ K ∈ Ks₂.toFinset, (fK K).card := by
      have h1 := Finset.card_le_card huniv_sub
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj_fK] at h1
      exact h1
    have hsum_le : ∑ K ∈ Ks₂.toFinset, (fK K).card ≤ (Ks₂.map (fun K => K.card / 2)).sum := by
      rw [← List.sum_toFinset _ hnd]
      exact Finset.sum_le_sum hfK_le
    omega
private lemma bdry_pairs_le_bdryDef_l3 {N D : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (K : Finset (Fin N)) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2)).card ≤
      bdryDef G D K := by
  have hfib : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2)).card =
      ∑ v ∈ K, (G.neighborFinset v \ K).card := by
    have hbi : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2) =
        K.biUnion (fun v => (G.neighborFinset v \ K).image (fun w => (v, w))) := by
      ext ⟨v, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_sdiff, mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hv, hw, hadj⟩; exact ⟨v, hv, w, ⟨hadj, hw⟩, rfl, rfl⟩
      · rintro ⟨v', hv', w', ⟨hadj, hw'⟩, rfl, rfl⟩; exact ⟨hv', hw', hadj⟩
    rw [hbi, Finset.card_biUnion (fun u _ v _ huv => Finset.disjoint_left.mpr (fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact huv (congrArg Prod.fst hEq).symm))]
    refine Finset.sum_congr rfl (fun v _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
  rw [hfib]; unfold bdryDef degIn
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) K
  rw [G.card_neighborFinset_eq_degree] at hpart
  have heq : (K.filter (fun w => G.Adj v w)).card = (G.neighborFinset v ∩ K).card := by
    congr 1; ext w; simp [mem_neighborFinset, and_comm]
  have := hdeg v; omega
lemma multi_K_forced_absorb_bound {N D h_min : ℕ} (hD : 4 ≤ D) (hmin : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    {G R H : SimpleGraph (Fin N)} (hRG : R ≤ G) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {K_in K_out : Finset (Finset (Fin N))}
    (hdisj_in : ∀ K1 ∈ K_in, ∀ K2 ∈ K_in, K1 ≠ K2 → Disjoint K1 K2)
    (hdisj_out : ∀ K1 ∈ K_out, ∀ K2 ∈ K_out, K1 ≠ K2 → Disjoint K1 K2)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ h ∈ Finset.Icc h_min D, ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1)
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ (∃ K ∈ K_out, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ H.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (ha_leD : ∀ i : Fin a.length, a[i] ≤ D)
    (c : (starForestL a).Copy R) :
    ∃ k_h : ℕ → ℕ,
      (∀ T ⊆ Finset.Icc h_min (D - 1),
        (T.card + h_min) * (∑ h ∈ T, k_h h) ≤ T.card * (∑ K ∈ K_in, (K.card + bdryDef G D K))) ∧
      (∀ h ∈ Finset.Icc h_min D,
        countGe a h ≤ k_h h + (∑ K ∈ K_out, K.card / 2) + X.card + (Us h).card) := by
  let starVerts : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  let I_K := (Finset.univ : Finset (Fin a.length)).filter
    (fun i => ∃ K ∈ K_in, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  let k_h : ℕ → ℕ := fun h => (I_K.filter (fun i => h ≤ a[i])).card
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starVerts i) (starVerts j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, hEq⟩
      exact hij (Sigma.ext_iff.mp (c.injective hEq)).1.symm)
  have hSV_card : ∀ i : Fin a.length, (starVerts i).card = a[i] + 1 := fun i => by
    dsimp only [starVerts]
    rw [Finset.card_image_of_injective _ (f := fun l : Fin (a[i] + 1) => c ⟨i, l⟩)
          (fun l1 l2 h => eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2),
        Finset.card_univ, Fintype.card_fin]
  have hhit_le : ∀ (T : Finset (Fin N)),
      ((Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)).card ≤ T.card := fun T => by
    have hex : ∀ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T),
        ∃ v ∈ T, v ∈ starVerts i := fun i hi => by
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
    choose f hfT hfSV using hex
    refine Finset.card_le_card_of_injOn
      (fun i => if hi : i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)
        then f i hi else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfT i hi')) ?_
    intro i hi j hj hEq
    have hi' := Finset.mem_coe.mp hi; have hj' := Finset.mem_coe.mp hj
    dsimp only at hEq; rw [dif_pos hi', dif_pos hj'] at hEq
    by_contra hij
    exact Finset.disjoint_left.mp (hSV_disj i j hij) (hfSV i hi') (hEq ▸ hfSV j hj')
  have hbudget : 2 * I_K.card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
    have hsum_kh : ∑ h ∈ Finset.Icc 2 D, k_h h = ∑ i ∈ I_K, (a[i] - 1) := by
      calc ∑ h ∈ Finset.Icc 2 D, (I_K.filter (fun i => h ≤ a[i])).card
          = ∑ h ∈ Finset.Icc 2 D, ∑ i ∈ I_K, (if h ≤ a[i] then 1 else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter ..)
        _ = ∑ i ∈ I_K, ∑ h ∈ Finset.Icc 2 D, (if h ≤ a[i] then 1 else 0) := Finset.sum_comm
        _ = ∑ i ∈ I_K, (a[i] - 1) := Finset.sum_congr rfl (fun i _ => by
            rw [← Finset.card_filter]
            have hfilt : (Finset.Icc 2 D).filter (fun h => h ≤ a[i]) = Finset.Icc 2 a[i] := by
              ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; have := ha_leD i; omega
            rw [hfilt, Nat.card_Icc]; have := isValidSeq_pos ha i; omega)
    have hsum_ai : 2 * I_K.card + ∑ i ∈ I_K, (a[i] - 1) = ∑ i ∈ I_K, (a[i] + 1) := by
      rw [show 2 * I_K.card = ∑ _i ∈ I_K, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm],
          ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
    rw [hsum_kh, hsum_ai]
    let IK_part : Finset (Fin N) → Finset (Fin a.length) := fun K => I_K.filter (fun i => c ⟨i, 0⟩ ∈ K)
    have hIK_eq : I_K = K_in.biUnion IK_part := by
      ext i; simp only [Finset.mem_biUnion, IK_part, Finset.mem_filter]
      constructor
      · intro hi; rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, _, hcK, _⟩
        exact ⟨K, hK, hi, hcK⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    have hIK_disj : ∀ K1 ∈ K_in, ∀ K2 ∈ K_in, K1 ≠ K2 → Disjoint (IK_part K1) (IK_part K2) :=
      fun K1 h1 K2 h2 hne => Finset.disjoint_left.mpr (fun i hi1 hi2 =>
        Finset.disjoint_left.mp (hdisj_in K1 h1 K2 h2 hne) (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2)
    rw [hIK_eq, Finset.sum_biUnion hIK_disj]
    refine Finset.sum_le_sum (fun K _ => ?_)
    have hsplit_i : ∀ i ∈ IK_part K, (a[i] + 1) = (starVerts i ∩ K).card + (starVerts i \ K).card := fun i _ => by
      rw [← hSV_card i, add_comm]; exact (Finset.card_sdiff_add_card_inter ..).symm
    rw [Finset.sum_congr rfl hsplit_i, Finset.sum_add_distrib]
    have hIn : ∑ i ∈ IK_part K, (starVerts i ∩ K).card ≤ K.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hOut : ∑ i ∈ IK_part K, (starVerts i \ K).card ≤ bdryDef G D K := by
      let bdryPairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2)
      let f_i : Fin a.length → Finset (Fin N × Fin N) := fun i =>
        (starVerts i \ K).image (fun w => (c ⟨i, 0⟩, w))
      have hf_card : ∀ i, (f_i i).card = (starVerts i \ K).card := fun i =>
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      have hf_disj : ∀ i ∈ IK_part K, ∀ j ∈ IK_part K, i ≠ j → Disjoint (f_i i) (f_i j) := fun i _ j _ hij =>
        Finset.disjoint_left.mpr (fun p hp1 hp2 => by
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
          exact hij (Sigma.ext_iff.mp (c.injective (congrArg Prod.fst hEq))).1.symm)
      have hf_sub : (IK_part K).biUnion f_i ⊆ bdryPairs := by
        refine Finset.biUnion_subset.mpr (fun i hi p hp => ?_)
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        rcases Finset.mem_sdiff.mp hw with ⟨hwSV, hwNotK⟩
        rcases Finset.mem_image.mp hwSV with ⟨l, _, rfl⟩
        have hcK : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcK, hwNotK, ?_⟩
        cases l using Fin.cases with
        | zero => exact absurd hcK hwNotK
        | succ l' => exact hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l'))
      have hle := Finset.card_le_card hf_sub
      rw [Finset.card_biUnion hf_disj] at hle
      have heq_sum : ∑ i ∈ IK_part K, (f_i i).card = ∑ i ∈ IK_part K, (starVerts i \ K).card :=
        Finset.sum_congr rfl (fun i _ => hf_card i)
      exact le_trans (heq_sum ▸ hle) (bdry_pairs_le_bdryDef_l3 hdeg K)
    omega
  have hT_bound : ∀ T ⊆ Finset.Icc h_min (D - 1),
      (T.card + h_min) * (∑ h ∈ T, k_h h) ≤ T.card * (∑ K ∈ K_in, (K.card + bdryDef G D K)) := by
    intro T hT
    have hkh_anti : ∀ {h1 h2}, h1 ≤ h2 → k_h h2 ≤ k_h h1 := fun hle =>
      Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
    have hkh_le_I : k_h h_min ≤ I_K.card := Finset.card_le_card (Finset.filter_subset ..)
    have hT_le_hm : ∑ h ∈ T, k_h h ≤ T.card * k_h h_min := by
      calc ∑ h ∈ T, k_h h ≤ ∑ _h ∈ T, k_h h_min :=
            Finset.sum_le_sum (fun h hh => hkh_anti (Finset.mem_Icc.mp (hT hh)).1)
        _ = T.card * k_h h_min := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_lo : (Finset.Icc 2 (h_min - 1)).card = h_min - 2 := by rw [Nat.card_Icc]; omega
    have hlo_ge : (h_min - 2) * k_h h_min ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := by
      calc (h_min - 2) * k_h h_min
          = (Finset.Icc 2 (h_min - 1)).card * k_h h_min := by rw [hcard_lo]
        _ = ∑ _h ∈ Finset.Icc 2 (h_min - 1), k_h h_min := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h :=
            Finset.sum_le_sum (fun h hh => hkh_anti (by have := (Finset.mem_Icc.mp hh).2; omega))
    have hdisj_loT : Disjoint (Finset.Icc 2 (h_min - 1)) T := Finset.disjoint_left.mpr (fun h h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp (hT h2)).1; omega)
    have hunion_sub : Finset.Icc 2 (h_min - 1) ∪ T ⊆ Finset.Icc 2 D := fun h hh => by
      rcases Finset.mem_union.mp hh with h1 | h2
      · have := Finset.mem_Icc.mp h1; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · have := Finset.mem_Icc.mp (hT h2); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_sub : (∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h) + (∑ h ∈ T, k_h h) ≤
        ∑ h ∈ Finset.Icc 2 D, k_h h := by
      rw [← Finset.sum_union hdisj_loT]
      exact Finset.sum_le_sum_of_subset hunion_sub
    have hB_ge : h_min * k_h h_min + ∑ h ∈ T, k_h h ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
      have hsplit : h_min * k_h h_min = 2 * k_h h_min + (h_min - 2) * k_h h_min := by
        rw [← Nat.add_mul, show 2 + (h_min - 2) = h_min by omega]
      linarith only [hsplit, hkh_le_I, hlo_ge, hsum_sub, hbudget]
    have h1 := Nat.mul_le_mul_left T.card hB_ge
    have h2 : h_min * (∑ h ∈ T, k_h h) ≤ T.card * (h_min * k_h h_min) := by
      calc h_min * (∑ h ∈ T, k_h h) ≤ h_min * (T.card * k_h h_min) := Nat.mul_le_mul_left h_min hT_le_hm
        _ = T.card * (h_min * k_h h_min) := by ring
    have h3 : (T.card + h_min) * (∑ h ∈ T, k_h h) =
        T.card * (∑ h ∈ T, k_h h) + h_min * (∑ h ∈ T, k_h h) := Nat.add_mul ..
    have h4 : T.card * (h_min * k_h h_min + ∑ h ∈ T, k_h h) =
        T.card * (h_min * k_h h_min) + T.card * (∑ h ∈ T, k_h h) := Nat.mul_add ..
    linarith only [h1, h2, h3, h4]
  have hkh_lb : ∀ h ∈ Finset.Icc h_min D,
      countGe a h ≤ k_h h + (∑ K ∈ K_out, K.card / 2) + X.card + (Us h).card := by
    intro h hh
    let I_out := (Finset.univ : Finset (Fin a.length)).filter
      (fun i => ∃ K ∈ K_out, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    have hIout_le : I_out.card ≤ ∑ K ∈ K_out, K.card / 2 := by
      let Iout_part : Finset (Fin N) → Finset (Fin a.length) := fun K => I_out.filter (fun i => c ⟨i, 0⟩ ∈ K)
      have heq : I_out = K_out.biUnion Iout_part := by
        ext i; simp only [Finset.mem_biUnion, Iout_part, Finset.mem_filter]
        constructor
        · intro hi; rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, _, hcK, _⟩; exact ⟨K, hK, hi, hcK⟩
        · rintro ⟨_, _, hi, _⟩; exact hi
      have hd : ∀ K1 ∈ K_out, ∀ K2 ∈ K_out, K1 ≠ K2 → Disjoint (Iout_part K1) (Iout_part K2) :=
        fun K1 h1 K2 h2 hne => Finset.disjoint_left.mpr (fun i hi1 hi2 =>
          Finset.disjoint_left.mp (hdisj_out K1 h1 K2 h2 hne) (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2)
      rw [heq, Finset.card_biUnion hd]
      refine Finset.sum_le_sum (fun K hK => ?_)
      have hge2 : ∀ i ∈ Iout_part K, 2 ≤ (starVerts i ∩ K).card := fun i hi => by
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 with ⟨K', hK', l, hcK', hlK'⟩
        have hcK : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
        have hKK' : K = K' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj_out K hK K' hK' hne) hcK hcK'
        subst hKK'
        have hne : c ⟨i, 0⟩ ≠ c ⟨i, l.succ⟩ := fun hEq =>
          Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2).symm
        have hsub2 : ({c ⟨i, 0⟩, c ⟨i, l.succ⟩} : Finset (Fin N)) ⊆ starVerts i ∩ K := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK'⟩
        have hc2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hne] at hc2; exact hc2
      have hbi := Finset.card_biUnion (s := Iout_part K) (t := fun i => starVerts i ∩ K)
        (fun i _ j _ hij => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))
      have hle := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right) :
        (Iout_part K).biUnion (fun i => starVerts i ∩ K) ⊆ K)
      rw [hbi] at hle
      have hsum2 : 2 * (Iout_part K).card ≤ ∑ i ∈ Iout_part K, (starVerts i ∩ K).card := by
        calc 2 * (Iout_part K).card = ∑ _i ∈ Iout_part K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ Iout_part K, (starVerts i ∩ K).card := Finset.sum_le_sum hge2
      omega
    let T_h := X ∪ Us h
    have hcount_sub : (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i]) ⊆
        (I_K.filter (fun i => h ≤ a[i])) ∪ I_out ∪
        (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T_h) := by
      intro i hi
      have hai : h ≤ a[i] := (Finset.mem_filter.mp hi).2
      by_cases hhit : ¬ Disjoint (starVerts i) T_h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩)
      · push Not at hhit
        by_cases hout : i ∈ I_out
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hout)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hai⟩))
          by_contra hnotK
          push Not at hnotK
          have hdisj_X : Disjoint (starVerts i) X := Finset.disjoint_of_subset_right Finset.subset_union_left hhit
          have hdisj_U : Disjoint (starVerts i) (Us h) := Finset.disjoint_of_subset_right Finset.subset_union_right hhit
          set H_h := deleteVertsEdges H (Us h)
          have hsub_nbr : (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => c ⟨i, l.succ⟩) ⊆
              H_h.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            have h0_SV : c ⟨i, 0⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
            have hl_SV : c ⟨i, l.succ⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
            rcases hR_cov _ _ hRadj with ⟨K, hK, hcK, hlK⟩ | ⟨K, hK, hcK, hlK⟩ | hx | hy | hH
            · exact absurd hlK (hnotK K hK l hcK)
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, hcK, hlK⟩) hout
            · exact absurd hx (Finset.disjoint_left.mp hdisj_X h0_SV)
            · exact absurd hy (Finset.disjoint_left.mp hdisj_X hl_SV)
            · exact (mem_neighborFinset ..).mpr
                ⟨hH, Finset.disjoint_left.mp hdisj_U h0_SV, Finset.disjoint_left.mp hdisj_U hl_SV⟩
          have hinj_l : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 hEq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
          have hcard_l := Finset.card_le_card hsub_nbr
          rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin,
              H_h.card_neighborFinset_eq_degree] at hcard_l
          have hdeg_h : H_h.degree (c ⟨i, 0⟩) ≤ h - 1 := hUdeg h hh (c ⟨i, 0⟩)
          have hh1 : 1 ≤ h := le_trans (by omega : 1 ≤ h_min) (Finset.mem_Icc.mp hh).1
          omega
    rw [countGe_eq_card_fin]
    have h1 := le_trans (Finset.card_le_card hcount_sub) (Finset.card_union_le ..)
    have h2 := Finset.card_union_le (I_K.filter (fun i => h ≤ a[i])) I_out
    have h3 : ((Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T_h)).card ≤
        (X ∪ Us h).card := hhit_le T_h
    have h4 := Finset.card_union_le X (Us h)
    dsimp only [k_h]; omega
  exact ⟨k_h, hT_bound, hkh_lb⟩
end Erdos561
end Mod301
section Mod302
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem achievable_zero_or_top_drop {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_sub : List (Finset (Fin N))} (hnd_s : Ks_sub.Nodup)
    (hcomp_s : ∀ K ∈ Ks_sub, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {x h u v : ℕ} (hh : 1 ≤ h)
    (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (huv : h + 1 ≤ u + v)
    (hcu : 1 ≤ countGe (n.drop x) u) (hcv : 1 ≤ countGe (m.drop (d - x)) v)
    (hWh_le : layerW (shiftFam n m d S 0) h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1)
    (hex : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) < countGe (n.drop x) u ∨
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) < countGe (m.drop (d - x)) v) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h := by
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set Δ_sub := w_sub + X.card
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp_s K hK); omega)
  rcases hex with hca_gt | hcb_gt
  · have hΔ_mem : Δ_sub ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
      ⟨Ks_sub.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_s, hw_eq]⟩
    have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_s (fun K hK => (hcomp_s K hK).hodd)
      hΔ_mem (h := h) (u := u) (v := v) hh huv hca_gt (by dsimp only [Δ_sub, w_sub]; omega)
    exact le_trans hWh_le hd
  · have h0_mem : 0 ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
      ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
    have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_s (fun K hK => (hcomp_s K hK).hodd)
      h0_mem (h := h) (u := u) (v := v) hh huv hcu (by dsimp only [Δ_sub, w_sub] at hcb_gt; omega)
    exact le_trans hWh_le hd
theorem uncapped_peel_bounds {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    ∃ Us : ℕ → Finset (Fin N),
      Us D = ∅ ∧
      (∀ v ∈ Finset.Icc 2 (D - 1), Us (v + 1) ⊆ Us v) ∧
      (∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N, (deleteVertsEdges H (Us v)).degree w ≤ v - 1) ∧
      (∀ h₀ ∈ Finset.Icc 2 (D - 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) ∧
      (∀ h₀ ∈ Finset.Icc 2 (D - 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
          (∑ h ∈ Finset.Icc 1 D, (layerW F' h - (Us h₀).card)) ≤ H.edgeSet.ncard) := by
  intro H Δ F'
  obtain ⟨Us, hUtop, _, hUmono, hUdeg, hUe⟩ :=
    uncapped_greedy_peel_downwards H (h_min := 2) (d_hi := D - 1) le_rfl (by omega) hHdeg
  have htop' : Us D = ∅ := by rwa [show D - 1 + 1 = D by omega] at hUtop
  have hdeg' : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N, (deleteVertsEdges H (Us v)).degree w ≤ v - 1 := fun v hv =>
    hUdeg v (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, by have := (Finset.mem_Icc.mp hv).2; omega⟩)
  have he' : ∀ h₀ ∈ Finset.Icc 2 (D - 1),
      (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
        (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard := fun h₀ hh₀ =>
    hUe h₀ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh₀).1, by have := (Finset.mem_Icc.mp hh₀).2; omega⟩)
  refine ⟨Us, htop', hUmono, hdeg', he', fun h₀ hh₀ => ?_⟩
  set S' := finsetAdd S (achievableSet Ks X); set U := Us h₀
  set F_low := shiftFam n m ((d + Δ) + U.card) (finsetAdd S' (Finset.range (U.card + 1))) 0
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hS' : ∀ z ∈ S', z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd hy; omega
  have hH_arr : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X; rwa [hw_eq] at h1
  have hFlow_arr : ArrowsFam (deleteVertsEdges H U) F_low := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS' hH_arr [] List.nodup_nil List.Pairwise.nil U
    have hach0 : achievableSet ([] : List (Finset (Fin N))) U = Finset.range (U.card + 1) := by
      ext z; simp only [mem_achievableSet_iff, List.toFinset_nil, Finset.subset_empty,
        exists_eq_left, Finset.sum_empty, zero_add, Finset.mem_range]
      exact ⟨fun ⟨r, hr, h⟩ => by omega, fun hz => ⟨z, by omega, rfl⟩⟩
    simpa only [delIntEdgesList, List.map_nil, List.sum_nil, zero_add, hach0] using h1
  have hS_low : ∀ z ∈ finsetAdd S' (Finset.range (U.card + 1)), z ≤ (d + Δ) + U.card := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := hS' x hx; have := Finset.mem_range.mp hy; omega
  have hFlow_eq : targetLFam F_low = ∑ h ∈ Finset.Icc 1 (ellFam F' 2), (layerW F' h - U.card) :=
    targetLFam_shiftFam_full_shift hn hm (d + Δ) 0 hS' U.card
  have hFlow_le_F' : targetLFam F_low ≤ targetLFam F' := by
    rw [hFlow_eq, targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm (d + Δ) S' 0)]
    exact Finset.sum_le_sum fun _ _ => Nat.sub_le ..
  have hF'_lt_F : targetLFam F' < targetLFam (shiftFam n m d S 0) :=
    targetLFam_shiftFam_extract_lt (by omega) hn hm hS hell hnd hcomp hΔ_pos
  have hFlow_IH : targetLFam F_low ≤ (deleteVertsEdges H U).edgeSet.ncard :=
    hIH le_rfl hn hm hS_low hFlow_arr (lt_of_le_of_lt hFlow_le_F' hF'_lt_F)
  have hsum_sub_le : ∑ h ∈ Finset.Icc 1 D, (layerW F' h - U.card) ≤ targetLFam F_low := by
    rw [hFlow_eq]
    by_cases hle : D ≤ ellFam F' 2
    · exact Finset.sum_le_sum_of_subset fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hle⟩
    · push Not at hle
      have hsplit : Finset.Icc 1 D = Finset.Icc 1 (ellFam F' 2) ∪ Finset.Icc (ellFam F' 2 + 1) D := by
        ext h; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_s : Disjoint (Finset.Icc 1 (ellFam F' 2)) (Finset.Icc (ellFam F' 2 + 1) D) :=
        Finset.disjoint_left.mpr fun h h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj_s]
      have hzero : ∑ h ∈ Finset.Icc (ellFam F' 2 + 1) D, (layerW F' h - U.card) = 0 :=
        Finset.sum_eq_zero fun h hh => by
          have hhgt := (Finset.mem_Icc.mp hh).1
          have hW0 : layerW F' h = 0 := by
            unfold layerW; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro r hr; have hanti : ellFam F' r ≤ ellFam F' 2 :=
              ellFam_antitone (isValidFam_shiftFam hn hm (d + Δ) S' 0) le_rfl (Finset.mem_Icc.mp hr).1
            omega
          omega
      rw [hzero, add_zero]
  have he_h₀ := he' h₀ hh₀; dsimp only [U] at hFlow_IH hsum_sub_le; linarith only [he_h₀, hFlow_IH, hsum_sub_le]
private lemma pairwiseDisjoint_of_subset {N : ℕ} {Ks : List (Finset (Fin N))}
    (hdisj : Ks.Pairwise Disjoint) {S : Finset (Finset (Fin N))} (hsub : S ⊆ Ks.toFinset) :
    (S : Set (Finset (Fin N))).PairwiseDisjoint id :=
  fun _ h₁ _ h₂ hne => hdisj.forall (List.mem_toFinset.mp (hsub h₁)) (List.mem_toFinset.mp (hsub h₂)) hne
theorem red_star_and_deg2_cover_of_deg_v_pack {N D v : ℕ} (hv : 2 ≤ v)
    {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (_hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_v : Finset (Fin N)}
    (hdeg_v : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).degree w ≤ v - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (_hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {K_blue : Finset (Finset (Fin N))} (hKb_sub : K_blue ⊆ Ks.toFinset)
    (hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < (v + 1) * countGe b v) :
    a.length ≤ (∑ K ∈ Ks.toFinset \ K_blue, K.card / 2) + X.card + U_v.card ∧
    2 * a.length + countGe a 2 ≤
      (∑ K ∈ Ks.toFinset \ K_blue, K.card) + 3 * (X.card + U_v.card) := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H_B := deleteVertsEdges H U_v
  set K_red := Ks.toFinset \ K_blue
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U_v ∨ y ∈ U_v)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩)
        (fun h => Or.inr (by tauto))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨
        x ∈ U_v ∨ y ∈ U_v ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
      rcases h.2 with hK | hxX | hyX | hxU | hyU
      · exact Or.inl hK
      · exact Or.inr (Or.inl hxX)
      · exact Or.inr (Or.inr (Or.inl hyX))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
    have h1 := blue_starForest_le_starCover (Ks₂ := K_red) (X := X) (U₂ := U_v) (H₂ := ⊥) ha hR_cov₁ cA
    simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at h1
    have hR_cov₂ : ∀ x y, R.Adj x y →
        (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∪ U_v ∨ y ∈ X ∪ U_v := fun _ _ h => by
      rcases h.2 with hK | hxX | hyX | hxU | hyU
      · exact Or.inl hK
      · exact Or.inr (Or.inl (Finset.mem_union_left _ hxX))
      · exact Or.inr (Or.inr (Finset.mem_union_left _ hyX))
      · exact Or.inr (Or.inl (Finset.mem_union_right _ hxU))
      · exact Or.inr (Or.inr (Finset.mem_union_right _ hyU))
    have h2 := red_cover_a_x_deg2_bound (pairwiseDisjoint_of_subset hdisj Finset.sdiff_subset) hR_cov₂ ha cA
    have hu := Finset.card_union_le X U_v
    exact ⟨h1, by dsimp only [K_red]; omega⟩
  · exfalso
    have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ K_blue, x ∈ K ∧ y ∈ K) ∨ H_B.Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hKb : K ∈ K_blue
        · exact Or.inl ⟨K, hKb, hxK, hyK⟩
        · exact absurd ⟨hGxy, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKb⟩, hxK, hyK⟩⟩ hnotR
      · have hGrem : (delIntEdgesList G Ks).Adj x y :=
          (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
        by_cases hxX : x ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inl hxX)⟩ hnotR
        by_cases hyX : y ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inl hyX))⟩ hnotR
        by_cases hxU : x ∈ U_v; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inl hxU)))⟩ hnotR
        by_cases hyU : y ∈ U_v; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inr hyU)))⟩ hnotR
        exact Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩
    have hHB_le : H_B ≤ delIntEdgesList G Ks :=
      le_trans (deleteVertsEdges_le H U_v) (deleteVertsEdges_le (delIntEdgesList G Ks) X)
    have hpack := deg_v_star_pack_bound hv hcomp hKb_sub (pairwiseDisjoint_of_subset hdisj hKb_sub)
      hHB_le hdeg_v hBR_cov cB
    omega
end Erdos561
end Mod302
section Mod303
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma antitone_ABC_sum_le {D : ℕ} (hD : 3 ≤ D) (f : ℕ → ℕ)
    (hf : ∀ u v, 2 ≤ u → u ≤ v → v ≤ D → f v ≤ f u)
    {B C : Finset ℕ} (hB : B ⊆ Finset.Icc 3 D) (hC : C ⊆ Finset.Icc 3 D) (hdisj : Disjoint B C) :
    let A := Finset.Icc 2 D \ (B ∪ C)
    ∑ h ∈ A, f h + ∑ h ∈ B, f (h - 1) + ∑ h ∈ C, f h ≤
      ∑ h ∈ Finset.Icc 2 D, f h + (if B = ∅ then 0 else f 2 - f D) := by
  intro A
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun h hA hB' =>
    (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_left _ hB')
  have hABC_disj : Disjoint (A ∪ C) B := Finset.disjoint_left.mpr fun h hAC hB' => by
    rcases Finset.mem_union.mp hAC with hA | hC'
    · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_left _ hB')
    · exact Finset.disjoint_left.mp hdisj hB' hC'
  have hAC_disj : Disjoint A C := Finset.disjoint_left.mpr fun h hA hC' =>
    (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_right _ hC')
  have hunion : (A ∪ C) ∪ B = Finset.Icc 2 D := by
    ext h; simp only [A, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ((⟨hI, _⟩ | hC') | hB')
      · exact hI
      · have := Finset.mem_Icc.mp (hC hC'); omega
      · have := Finset.mem_Icc.mp (hB hB'); omega
    · intro hI; by_cases hb : h ∈ B
      · exact Or.inr hb
      · by_cases hc : h ∈ C
        · exact Or.inl (Or.inr hc)
        · exact Or.inl (Or.inl ⟨hI, fun hbc => by rcases hbc with hb' | hc' <;> [exact hb hb'; exact hc hc']⟩)
  have hsum_Icc : ∑ h ∈ A, f h + ∑ h ∈ C, f h + ∑ h ∈ B, f h = ∑ h ∈ Finset.Icc 2 D, f h := by
    rw [← Finset.sum_union hAC_disj, ← Finset.sum_union hABC_disj, hunion]
  by_cases hB0 : B = ∅
  · subst hB0; simp only [Finset.sum_empty, add_zero, ↓reduceIte]; omega
  · rw [if_neg hB0]
    have htele : ∑ h ∈ B, (f (h - 1) - f h) ≤ f 2 - f D := by
      have h1 : ∑ h ∈ B, (f (h - 1) - f h) ≤ ∑ h ∈ Finset.Icc 3 D, (f (h - 1) - f h) :=
        Finset.sum_le_sum_of_subset hB
      have h2 : ∑ h ∈ Finset.Icc 3 D, (f (h - 1) - f h) = f 2 - f D := by
        clear * - hD hf
        suffices ∀ k : ℕ, 2 + k ≤ D →
            ∑ h ∈ Finset.Icc 3 (2 + k), (f (h - 1) - f h) = f 2 - f (2 + k) by
          have := this (D - 2) (by omega)
          rwa [show 2 + (D - 2) = D by omega] at this
        intro k; induction k with
        | zero => intro _; rw [Finset.Icc_eq_empty (by omega : ¬ 3 ≤ 2 + 0)]; simp
        | succ k ih =>
          intro hk
          have hI : Finset.Icc 3 (2 + (k + 1)) = insert (2 + (k + 1)) (Finset.Icc 3 (2 + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ih (by omega)]
          have hle1 : f (2 + (k + 1)) ≤ f (2 + k) := hf _ _ (by omega) (by omega) hk
          have hle2 : f (2 + k) ≤ f 2 := hf _ _ le_rfl (by omega) (by omega)
          rw [show 2 + (k + 1) - 1 = 2 + k by omega]
          omega
      exact le_trans h1 (le_of_eq h2)
    have hB_split : ∑ h ∈ B, f (h - 1) ≤ ∑ h ∈ B, f h + ∑ h ∈ B, (f (h - 1) - f h) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun h hh => by
        have hhI := Finset.mem_Icc.mp (hB hh)
        have hle := hf (h - 1) h (by omega) (by omega) hhI.2
        omega
    omega
lemma peel_bdry_first_from_H2 {N : ℕ} (H₂ : SimpleGraph (Fin N))
    (hH2_deg : ∀ w : Fin N, H₂.degree w ≤ 1) (V_red : Finset (Fin N))
    {k₁ : ℕ} (hk₁ : k₁ ≤ H₂.edgeSet.ncard) :
    ∃ U₁ : Finset (Fin N),
      U₁.card = k₁ ∧
      (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard ∧
      bdryEdgeCount (deleteVertsEdges H₂ U₁) V_red =
        bdryEdgeCount H₂ V_red - min (bdryEdgeCount H₂ V_red) k₁ := by
  let E_bd := H₂.edgeFinset.filter (fun e => ∃ v ∈ V_red, v ∈ e)
  let E_out := H₂.edgeFinset \ E_bd
  have hdisj_E : Disjoint E_bd E_out := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 h1
  have hunion_E : E_bd ∪ E_out = H₂.edgeFinset := Finset.union_sdiff_of_subset (Finset.filter_subset ..)
  have hE_tot : E_bd.card + E_out.card = H₂.edgeSet.ncard := by
    rw [← Finset.card_union_of_disjoint hdisj_E, hunion_E, ← H₂.coe_edgeFinset, Set.ncard_coe_finset]
  let m_bd := min E_bd.card k₁
  let m_out := k₁ - m_bd
  have hm_bd : m_bd ≤ E_bd.card := min_le_left ..
  have hm_out : m_out ≤ E_out.card := by omega
  obtain ⟨S_bd, hSbd_sub, hSbd_card⟩ := Finset.exists_subset_card_eq hm_bd
  obtain ⟨S_out, hSout_sub, hSout_card⟩ := Finset.exists_subset_card_eq hm_out
  have hS_disj : Disjoint S_bd S_out := Finset.disjoint_left.mpr fun e h1 h2 =>
    Finset.disjoint_left.mp hdisj_E (hSbd_sub h1) (hSout_sub h2)
  let S_del := S_bd ∪ S_out
  have hSdel_sub : S_del ⊆ H₂.edgeFinset := Finset.union_subset
    (Finset.Subset.trans hSbd_sub (Finset.filter_subset ..))
    (Finset.Subset.trans hSout_sub Finset.sdiff_subset)
  have hSdel_card : S_del.card = k₁ := by
    rw [Finset.card_union_of_disjoint hS_disj, hSbd_card, hSout_card]; omega
  have hex : ∀ e : {e // e ∈ S_del}, ∃ v : Fin N, v ∈ e.1 := fun e => by
    induction e.1 using Sym2.ind with | _ x y => exact ⟨x, Sym2.mem_mk_left ..⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun e₁ e₂ heq => by
    have hmem₁ := hf e₁; have hmem₂ := heq ▸ hf e₂
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hmem₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hmem₂
    have ha₁ := H₂.mem_edgeFinset.mp (hSdel_sub e₁.2)
    have ha₂ := H₂.mem_edgeFinset.mp (hSdel_sub e₂.2)
    rw [hw₁] at ha₁; rw [hw₂] at ha₂
    have hcard : (H₂.neighborFinset (f e₁)).card ≤ 1 := by
      rw [H₂.card_neighborFinset_eq_degree]; exact hH2_deg _
    have hw_eq := Finset.card_le_one.mp hcard w₁ ((H₂.mem_neighborFinset ..).mpr ha₁)
      w₂ ((H₂.mem_neighborFinset ..).mpr ha₂)
    exact Subtype.ext (by rw [hw₁, hw₂, hw_eq])
  let U₁ : Finset (Fin N) := Finset.univ.image f
  have hU₁_card : U₁.card = k₁ := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hSdel_card]
  have hdel_iff : ∀ e ∈ H₂.edgeFinset,
      e ∈ (deleteVertsEdges H₂ U₁).edgeFinset ↔ e ∉ S_del := fun e he => by
    induction e using Sym2.ind with | _ x y =>
      have hxy := H₂.mem_edgeFinset.mp he
      rw [(deleteVertsEdges H₂ U₁).mem_edgeFinset]
      simp only [deleteVertsEdges]
      constructor
      · rintro ⟨_, hx, hy⟩ hS
        have hm := hf ⟨s(x, y), hS⟩
        have hmem_U : f ⟨s(x, y), hS⟩ ∈ U₁ := Finset.mem_image.mpr ⟨⟨s(x, y), hS⟩, Finset.mem_univ _, rfl⟩
        rcases Sym2.mem_iff.mp hm with hfx | hfy
        · exact hx (hfx ▸ hmem_U)
        · exact hy (hfy ▸ hmem_U)
      · intro hnot
        refine ⟨hxy, ?_, ?_⟩
        · intro hxU; rcases Finset.mem_image.mp hxU with ⟨e', _, hfe⟩
          have hmx : x ∈ e'.1 := by change (x, y).1 ∈ e'.1; rw [← hfe]; exact hf e'
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hmx
          have haz := H₂.mem_edgeFinset.mp (hSdel_sub e'.2)
          rw [hz] at haz
          have hcard : (H₂.neighborFinset x).card ≤ 1 := by
            rw [H₂.card_neighborFinset_eq_degree]; exact hH2_deg x
          have hyz := Finset.card_le_one.mp hcard y ((H₂.mem_neighborFinset ..).mpr hxy)
            z ((H₂.mem_neighborFinset ..).mpr haz)
          have heq : s(x, y) = e'.1 := by rw [hz, hyz]
          exact hnot (heq ▸ e'.2)
        · intro hyU; rcases Finset.mem_image.mp hyU with ⟨e', _, hfe⟩
          have hmy : y ∈ e'.1 := by change (x, y).2 ∈ e'.1; rw [← hfe]; exact hf e'
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hmy
          have haz := H₂.mem_edgeFinset.mp (hSdel_sub e'.2)
          rw [hz] at haz
          have hcard : (H₂.neighborFinset y).card ≤ 1 := by
            rw [H₂.card_neighborFinset_eq_degree]; exact hH2_deg y
          have hxz := Finset.card_le_one.mp hcard x ((H₂.mem_neighborFinset ..).mpr hxy.symm)
            z ((H₂.mem_neighborFinset ..).mpr haz)
          have heq : s(x, y) = e'.1 := by rw [Sym2.eq_swap, hz, hxz]
          exact hnot (heq ▸ e'.2)
  have hdel_eq : (deleteVertsEdges H₂ U₁).edgeFinset = H₂.edgeFinset \ S_del := by
    ext e; simp only [Finset.mem_sdiff]
    constructor
    · intro he; have heH : e ∈ H₂.edgeFinset := by
        induction e using Sym2.ind with | _ x y =>
          exact H₂.mem_edgeFinset.mpr ((deleteVertsEdges H₂ U₁).mem_edgeFinset.mp he).1
      exact ⟨heH, (hdel_iff e heH).mp he⟩
    · rintro ⟨heH, hnot⟩; exact (hdel_iff e heH).mpr hnot
  have he_sum : (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard := by
    rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset,
        ← H₂.coe_edgeFinset, Set.ncard_coe_finset, hdel_eq,
        Finset.card_sdiff_of_subset hSdel_sub, hSdel_card]
    have hc : S_del.card ≤ H₂.edgeFinset.card := Finset.card_le_card hSdel_sub
    omega
  have hbd_eq : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_red = E_bd.card - m_bd := by
    unfold bdryEdgeCount
    have hsub : (deleteVertsEdges H₂ U₁).edgeFinset.filter (fun e => ∃ v ∈ V_red, v ∈ e) = E_bd \ S_bd := by
      rw [hdel_eq]; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, E_bd, S_del, Finset.mem_union]
      constructor
      · rintro ⟨⟨heH, hnot⟩, hv⟩; exact ⟨⟨heH, hv⟩, fun h => hnot (Or.inl h)⟩
      · rintro ⟨⟨heH, hv⟩, hnot⟩
        refine ⟨⟨heH, ?_⟩, hv⟩
        rintro (h1 | h2)
        · exact hnot h1
        · exact (Finset.mem_sdiff.mp (hSout_sub h2)).2 (Finset.mem_filter.mpr ⟨heH, hv⟩)
    rw [hsub, Finset.card_sdiff_of_subset hSbd_sub, hSbd_card]
  exact ⟨U₁, hU₁_card, he_sum, hbd_eq⟩
lemma k_red_bdry_deg2_bound {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {K_red : Finset (Finset (Fin N))}
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let V_red := K_red.biUnion id
    2 * countGe a 2 + excessSum a ≤ V_red.card + bdryEdgeCount H_R V_red := by
  intro V_red
  let I2 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])
  let S_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let H_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hpart_i : ∀ i : Fin a.length, (S_i i).card + (H_i i).card = a[i] := fun i => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change (H_i i).card + (S_i i).card = a[i] at h1; omega
  have hS_in_K : ∀ (i : Fin a.length) (l : Fin a[i]), l ∈ S_i i →
      ∃ K ∈ K_red, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun i l hl => by
    have hnotH : ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := (Finset.mem_filter.mp hl).2
    have hRadj := c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
      simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
    rcases hR_cov _ _ hRadj with hK | hH
    · exact hK
    · exact absurd hH hnotH
  have hHi_le1 : ∀ i : Fin a.length, (H_i i).card ≤ 1 := fun i => by
    have hsub : (H_i i).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      exact (H_R.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
    have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (H_i i) := fun l₁ _ l₂ _ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, H_R.card_neighborFinset_eq_degree] at hc
    exact le_trans hc (hHR_deg _)
  let V_i (i : Fin a.length) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ V_red)
  have hVi_disj : (I2 : Set (Fin a.length)).PairwiseDisjoint V_i := fun i₁ _ i₂ _ hne => by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1 with ⟨j₂, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hsum_Vi : ∑ i ∈ I2, (V_i i).card ≤ V_red.card := by
    rw [← Finset.card_biUnion hVi_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ v hv => (Finset.mem_filter.mp hv).2)
  have hSi_le_Vi : ∀ i ∈ I2, (S_i i).card + 1 ≤ (V_i i).card := fun i hi => by
    have ha2 : 2 ≤ a[i] := (Finset.mem_filter.mp hi).2
    have hSi_pos : 1 ≤ (S_i i).card := by have := hpart_i i; have := hHi_le1 i; omega
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hSi_pos
    obtain ⟨K₀, hK₀, h0K₀, _⟩ := hS_in_K i l₀ hl₀
    have hsub : insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ V_i i := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
          Finset.mem_biUnion.mpr ⟨K₀, hK₀, h0K₀⟩⟩
      · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
        obtain ⟨K, hK, _, hlK⟩ := hS_in_K i l hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
          Finset.mem_biUnion.mpr ⟨K, hK, hlK⟩⟩
    have hnot : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
    have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj] at hc
    exact hc
  have hsum_Hi : ∑ i ∈ I2, (H_i i).card ≤ bdryEdgeCount H_R V_red := by
    let P : Finset (Σ i : Fin a.length, Fin a[i]) :=
      Finset.univ.filter (fun p => p.1 ∈ I2 ∧ H_R.Adj (c ⟨p.1, 0⟩) (c ⟨p.1, p.2.succ⟩))
    have hP_card : P.card = ∑ i ∈ I2, (H_i i).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => p) (fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_sigma.mpr ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩)
        (fun _ _ _ _ h => h) (fun p hp => by
        have h := Finset.mem_sigma.mp hp
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, (Finset.mem_filter.mp h.2).2⟩, rfl⟩)
    unfold bdryEdgeCount
    rw [← hP_card]
    refine Finset.card_le_card_of_injOn (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, p.2.succ⟩)) (fun p hp => by
      have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have ha2 : 2 ≤ a[p.1] := (Finset.mem_filter.mp hp'.1).2
      have hSi_pos : 1 ≤ (S_i p.1).card := by have := hpart_i p.1; have := hHi_le1 p.1; omega
      obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hSi_pos
      obtain ⟨K₀, hK₀, h0K₀, _⟩ := hS_in_K p.1 l₀ hl₀
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨H_R.mem_edgeFinset.mpr hp'.2,
        c ⟨p.1, 0⟩, Finset.mem_biUnion.mpr ⟨K₀, hK₀, h0K₀⟩, Sym2.mem_mk_left ..⟩))
      (fun p₁ _ p₂ _ heq => by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := c.injective h1; have h2' := c.injective h2
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          have hi : i₁ = i₂ := congrArg Sigma.fst h1'; subst hi
          exact congrArg (Sigma.mk i₁) (Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj h2').2))
        · have h1' := c.injective h1
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          have hi : i₁ = i₂ := congrArg Sigma.fst h1'; subst hi
          exact absurd (eq_of_heq (Sigma.mk.inj h1').2).symm (Fin.succ_ne_zero _))
  have hsum_I2 : ∑ i ∈ I2, (a[i] + 1) ≤ V_red.card + bdryEdgeCount H_R V_red := by
    have h1 : ∀ i ∈ I2, a[i] + 1 ≤ (V_i i).card + (H_i i).card := fun i hi => by
      have := hpart_i i; have := hSi_le_Vi i hi; omega
    have h2 := Finset.sum_le_sum h1
    conv_rhs at h2 => rw [Finset.sum_add_distrib]
    linarith only [h2, hsum_Vi, hsum_Hi]
  have hex_eq : 2 * countGe a 2 + excessSum a = ∑ i ∈ I2, (a[i] + 1) := by
    have hper' : ∀ i : Fin a.length, (if 2 ≤ a[i] then a[i] + 1 else 0) =
        (if 2 ≤ a[i] then 2 else 0) + (a[i] - 1) := fun i => by
      have := isValidSeq_pos ha i; split_ifs <;> omega
    have hsum1 : ∑ i ∈ I2, (a[i] + 1) = ∑ i : Fin a.length, (if 2 ≤ a[i] then a[i] + 1 else 0) := by
      rw [← Finset.sum_filter]
    rw [hsum1, Finset.sum_congr rfl (fun i _ => hper' i), Finset.sum_add_distrib]
    have h2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 2 else 0) = 2 * countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h2]; unfold excessSum; rfl
  linarith only [hsum_I2, hex_eq]
end Erdos561
end Mod303
section Mod304
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma kr1_split_K0_red_copy {N D : ℕ} {G : SimpleGraph (Fin N)}
    {a_top b_top : List ℕ} (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (_hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {K₀ : Finset (Fin N)} (hK₀_mem : K₀ ∈ Ks)
    {W_out t_need : ℕ}
    (hW_out : W_out = ∑ K ∈ Ks.toFinset.erase K₀, K.card / 2)
    (htneed_eq : t_need = b_top.length - (W_out + X.card))
    (htneed_pos : 1 ≤ t_need) (htneed_lt : t_need ≤ K₀.card / 2 - 1) :
    ∃ Z' : Finset (Fin N), Z' ⊆ K₀ ∧ Z'.card = 2 * (K₀.card / 2 - (t_need - 1)) ∧
      ∃ R : SimpleGraph (Fin N),
        (∀ x y, R.Adj x y →
          (x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨
          (deleteVertsEdges (delIntEdgesList G Ks) X).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R) := by
  have hK₀_odd := oddDegDComp_card_eq (hcomp K₀ hK₀_mem)
  have hY_le : 2 * (t_need - 1) + 1 ≤ K₀.card := by omega
  obtain ⟨Y', hY'K, hY'card⟩ := Finset.exists_subset_card_eq hY_le
  set Z' := K₀ \ Y'
  have hZ'sub : Z' ⊆ K₀ := Finset.sdiff_subset
  have hZ'card : Z'.card = 2 * (K₀.card / 2 - (t_need - 1)) := by
    rw [Finset.card_sdiff_of_subset hY'K, hY'card]; omega
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨ H.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨hx, hy, hZ⟩ | hH
        · exact Or.inl ⟨hy, hx, hZ.symm⟩
        · exact Or.inr hH.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr_ab R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exact ⟨Z', hZ'sub, hZ'card, R, fun _ _ h => h.2, ⟨cA⟩⟩
  · exfalso
    set K_out := Ks.toFinset.erase K₀
    have hY'_not : Y' ∉ K_out := by
      intro hmem
      have hK_in : Y' ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hmem)
      have hne : Y' ≠ K₀ := (Finset.mem_erase.mp hmem).1
      have hd : Disjoint Y' K₀ := hdisj.forall hK_in hK₀_mem hne
      have hYne : Y'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hYne
      exact Finset.disjoint_left.mp hd hv (hY'K hv)
    have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ insert Y' K_out, x ∈ K ∧ y ∈ K) ∨
        x ∈ X ∨ y ∈ X ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
        (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hEq : K = K₀
        · subst hEq
          have hxY : x ∈ Y' := by
            by_contra hxnot
            exact hnotR ⟨hGxy, Or.inl ⟨hxK, hyK, Or.inl (Finset.mem_sdiff.mpr ⟨hxK, hxnot⟩)⟩⟩
          have hyY : y ∈ Y' := by
            by_contra hynot
            exact hnotR ⟨hGxy, Or.inl ⟨hxK, hyK, Or.inr (Finset.mem_sdiff.mpr ⟨hyK, hynot⟩)⟩⟩
          exact Or.inl ⟨Y', Finset.mem_insert_self Y' K_out, hxY, hyY⟩
        · exact Or.inl ⟨K, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩), hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y :=
          (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        exact absurd ⟨hGxy, Or.inr ⟨hGrem, hxX, hyX⟩⟩ hnotR
    have hle := blue_starForest_le_starCover (Ks₂ := insert Y' K_out) (X := X) (U₂ := ∅) (H₂ := ⊥)
      hb_v hB_cov cB
    rw [Finset.sum_insert hY'_not, hY'card] at hle
    simp only [Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
    have hdiv : (2 * (t_need - 1) + 1) / 2 = t_need - 1 := by omega
    rw [hdiv, ← hW_out] at hle
    omega
lemma kr1_countGe_le_Z_add_Uh {N : ℕ} {H R : SimpleGraph (Fin N)}
    {K₀ Z' U_h : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (hdeg_h : ∀ v : Fin N, (deleteVertsEdges H U_h).degree v ≤ h - 1)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨ H.Adj x y)
    {a_top : List ℕ} (cA : (starForestL a_top).Copy R) :
    countGe a_top h ≤ Z'.card + U_h.card := by
  set I_h := Finset.univ.filter (fun i : Fin a_top.length => h ≤ a_top[i])
  have htouch : ∀ i ∈ I_h, ∃ j : Fin (a_top[i] + 1), cA ⟨i, j⟩ ∈ Z' ∪ U_h := fun i hi => by
    by_contra hnot; push Not at hnot
    have hai : h ≤ a_top[i] := (Finset.mem_filter.mp hi).2
    have hsub : (Finset.univ : Finset (Fin a_top[i])).image (fun l => cA ⟨i, l.succ⟩) ⊆
        (deleteVertsEdges H U_h).neighborFinset (cA ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := cA.toHom.map_rel (by
        simp only [starForestL, starForest_adj]
        exact ⟨fun h0 => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h0).2); simp at this,
          trivial, Or.inl rfl⟩)
      have h0_not := hnot 0
      have hl_not := hnot l.succ
      rw [Finset.mem_union, not_or] at h0_not hl_not
      rcases hR_cov _ _ hadj with ⟨_, _, hz | hz⟩ | hH
      · exact absurd hz h0_not.1
      · exact absurd hz hl_not.1
      · exact (mem_neighborFinset ..).mpr ⟨hH, h0_not.2, hl_not.2⟩
    have hinj : Function.Injective (fun l : Fin a_top[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ heq => by
      have h2 := eq_of_heq (Sigma.mk.inj (cA.injective heq)).2
      exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        (deleteVertsEdges H U_h).card_neighborFinset_eq_degree] at hc
    have := hdeg_h (cA ⟨i, 0⟩); omega
  have hle_touch : I_h.card ≤ (Z' ∪ U_h).card := by
    choose fj hfj using fun i : {i // i ∈ I_h} => htouch i.1 i.2
    have hginj : Function.Injective (fun i : {i // i ∈ I_h} => cA ⟨i.1, fj i⟩) := fun _ _ heq =>
      Subtype.ext (congrArg Sigma.fst (cA.injective heq))
    calc I_h.card = Fintype.card {i // i ∈ I_h} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun i : {i // i ∈ I_h} => cA ⟨i.1, fj i⟩)).card := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ (Z' ∪ U_h).card := Finset.card_le_card fun _ hu => by
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfj i
  rw [countGe_eq_card_fin]
  exact le_trans hle_touch (Finset.card_union_le Z' U_h)
lemma kr1_EA_le_Z_add_EUB {N D : ℕ} {H R : SimpleGraph (Fin N)}
    {K₀ Z' U_B : Finset (Fin N)}
    (hH₂_deg : ∀ v : Fin N, (deleteVertsEdges H U_B).degree v ≤ 1)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨ H.Adj x y)
    {a_top : List ℕ} (cA : (starForestL a_top).Copy R)
    {A_set : Finset ℕ} (hA_sub : A_set ⊆ Finset.Icc 2 D) (hA_ne : A_set.Nonempty) :
    ∑ h ∈ A_set, countGe a_top h ≤
      A_set.card * Z'.card + (H.edgeSet.ncard - (deleteVertsEdges H U_B).edgeSet.ncard) := by
  set H₂ := deleteVertsEdges H U_B
  have hA_ge1 : 1 ≤ A_set.card := Finset.card_pos.mpr hA_ne
  have hsum_swap : ∑ h ∈ A_set, countGe a_top h =
      ∑ i : Fin a_top.length, (A_set.filter (fun h => h ≤ a_top[i])).card := by
    simp_rw [countGe_eq_card_fin, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hsum_swap]
  set I_in := Finset.univ.filter (fun i : Fin a_top.length => cA ⟨i, 0⟩ ∈ Z')
  set I_out := Finset.univ.filter (fun i : Fin a_top.length => cA ⟨i, 0⟩ ∉ Z')
  have hsplit : ∑ i : Fin a_top.length, (A_set.filter (fun h => h ≤ a_top[i])).card =
      (∑ i ∈ I_in, (A_set.filter (fun h => h ≤ a_top[i])).card) +
      (∑ i ∈ I_out, (A_set.filter (fun h => h ≤ a_top[i])).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin a_top.length => cA ⟨i, 0⟩ ∈ Z')]
  rw [hsplit]
  have hin_ub : ∑ i ∈ I_in, (A_set.filter (fun h => h ≤ a_top[i])).card ≤ A_set.card * I_in.card := by
    calc ∑ i ∈ I_in, (A_set.filter (fun h => h ≤ a_top[i])).card
        ≤ ∑ _i ∈ I_in, A_set.card := Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset ..)
      _ = A_set.card * I_in.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let L_Z (i : Fin a_top.length) : Finset (Fin N) :=
    (Finset.univ.image (fun l : Fin a_top[i] => cA ⟨i, l.succ⟩)).filter (· ∈ Z')
  let E_H_i (i : Fin a_top.length) : Finset (Sym2 (Fin N)) :=
    ((Finset.univ : Finset (Fin a_top[i])).filter (fun l =>
      cA ⟨i, l.succ⟩ ∉ Z' ∧ (cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B))).image
      (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
  have hout_per : ∀ i ∈ I_out,
      (A_set.filter (fun h => h ≤ a_top[i])).card ≤ (L_Z i).card + (E_H_i i).card := by
    intro i hi
    have h0_notZ : cA ⟨i, 0⟩ ∉ Z' := (Finset.mem_filter.mp hi).2
    by_cases ha2 : a_top[i] ≤ 1
    · have hemp : A_set.filter (fun h => h ≤ a_top[i]) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh; have := (Finset.mem_Icc.mp (hA_sub hh)).1; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · push Not at ha2
      have hcard_le : (A_set.filter (fun h => h ≤ a_top[i])).card ≤ a_top[i] - 1 := by
        have hsub : A_set.filter (fun h => h ≤ a_top[i]) ⊆ Finset.Icc 2 a_top[i] := fun h hh => by
          have hf := Finset.mem_filter.mp hh
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub hf.1)).1, hf.2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      let S_Z := (Finset.univ : Finset (Fin a_top[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ Z')
      let S_UB := (Finset.univ : Finset (Fin a_top[i])).filter (fun l =>
        cA ⟨i, l.succ⟩ ∉ Z' ∧ (cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B))
      let S_H2 := (Finset.univ : Finset (Fin a_top[i])).filter (fun l =>
        cA ⟨i, l.succ⟩ ∉ Z' ∧ ¬ (cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B))
      have hpart : a_top[i] ≤ S_Z.card + S_UB.card + S_H2.card := by
        have hsub : (Finset.univ : Finset (Fin a_top[i])) ⊆ S_Z ∪ (S_UB ∪ S_H2) := fun l _ => by
          simp only [S_Z, S_UB, S_H2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : cA ⟨i, l.succ⟩ ∈ Z'
          · exact Or.inl h1
          · by_cases h2 : cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at h1
        have h2 := Finset.card_union_le S_Z (S_UB ∪ S_H2)
        have h3 := Finset.card_union_le S_UB S_H2
        omega
      have hinj_l : Function.Injective (fun l : Fin a_top[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ heq => by
        have h2 := eq_of_heq (Sigma.mk.inj (cA.injective heq)).2
        exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
      have hSZ_eq : S_Z.card = (L_Z i).card := by
        have h1 : L_Z i = S_Z.image (fun l => cA ⟨i, l.succ⟩) := by
          ext v; simp only [L_Z, S_Z, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨l, rfl⟩, hv⟩; exact ⟨l, hv, rfl⟩
          · rintro ⟨l, hv, rfl⟩; exact ⟨⟨l, rfl⟩, hv⟩
        rw [h1, Finset.card_image_of_injective _ hinj_l]
      have hSUB_eq : S_UB.card = (E_H_i i).card := by
        have hinj_e : Function.Injective (fun l : Fin a_top[i] => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩)) :=
          fun l₁ l₂ heq => by
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hinj_l h2
            · exfalso; have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (cA.injective h1)).2); simp at h2
        exact (Finset.card_image_of_injective S_UB hinj_e).symm
      have hSH2_le : S_H2.card ≤ 1 := by
        have hsub : S_H2.image (fun l => cA ⟨i, l.succ⟩) ⊆ H₂.neighborFinset (cA ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          have hlf := (Finset.mem_filter.mp hl).2
          have hadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := cA.toHom.map_rel (by
            simp only [starForestL, starForest_adj]
            exact ⟨fun h0 => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h0).2); simp at this,
              trivial, Or.inl rfl⟩)
          rcases hR_cov _ _ hadj with ⟨_, _, hz | hz⟩ | hH
          · exact absurd hz h0_notZ
          · exact absurd hz hlf.1
          · rw [not_or] at hlf
            exact (mem_neighborFinset ..).mpr ⟨hH, hlf.2.1, hlf.2.2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj_l, H₂.card_neighborFinset_eq_degree] at hc
        exact le_trans hc (hH₂_deg _)
      omega
  have hZ_sum : I_in.card + ∑ i ∈ I_out, (L_Z i).card ≤ Z'.card := by
    have hdisj_L : (I_out : Set (Fin a_top.length)).PairwiseDisjoint L_Z := fun i₁ _ i₂ _ hne => by
      change Disjoint (L_Z i₁) (L_Z i₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cA.injective heq)).symm
    have hdisj_in_L : Disjoint (I_in.image (fun i => cA ⟨i, 0⟩)) (I_out.biUnion L_Z) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_biUnion.mp hv2 with ⟨i₂, hi₂, hv2'⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv2').1 with ⟨l₂, _, heq⟩
      have h0 : i₁ = i₂ := (congrArg Sigma.fst (cA.injective heq)).symm
      subst h0
      exact (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp hi₁).2
    have hsub_Z : I_in.image (fun i => cA ⟨i, 0⟩) ∪ I_out.biUnion L_Z ⊆ Z' := by
      refine Finset.union_subset ?_ ?_
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
      · intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact (Finset.mem_filter.mp hvi).2
    have hcen_inj : Function.Injective (fun i : Fin a_top.length => cA ⟨i, 0⟩) := fun i₁ i₂ heq =>
      congrArg Sigma.fst (cA.injective heq)
    have hc := Finset.card_le_card hsub_Z
    rw [Finset.card_union_of_disjoint hdisj_in_L, Finset.card_image_of_injective _ hcen_inj,
        Finset.card_biUnion hdisj_L] at hc
    exact hc
  have hE_sum : ∑ i ∈ I_out, (E_H_i i).card ≤ H.edgeSet.ncard - H₂.edgeSet.ncard := by
    have hdisj_E : (I_out : Set (Fin a_top.length)).PairwiseDisjoint E_H_i := fun i₁ _ i₂ _ hne => by
      change Disjoint (E_H_i i₁) (E_H_i i₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨l₂, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (congrArg Sigma.fst (cA.injective h1)).symm
      · exact hne (congrArg Sigma.fst (cA.injective h1)).symm
    have hsub_E : I_out.biUnion E_H_i ⊆ H.edgeFinset \ H₂.edgeFinset := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
      rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
      have h0_notZ : cA ⟨i, 0⟩ ∉ Z' := (Finset.mem_filter.mp hi).2
      have hlf := (Finset.mem_filter.mp hl).2
      have hadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := cA.toHom.map_rel (by
        simp only [starForestL, starForest_adj]
        exact ⟨fun h0 => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h0).2); simp at this,
          trivial, Or.inl rfl⟩)
      have hH_adj : H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := by
        rcases hR_cov _ _ hadj with ⟨_, _, hz | hz⟩ | hH
        · exact absurd hz h0_notZ
        · exact absurd hz hlf.1
        · exact hH
      refine Finset.mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr hH_adj, ?_⟩
      intro hmem2
      have hH2_adj := H₂.mem_edgeFinset.mp hmem2
      rcases hlf.2 with h0U | hlU
      · exact hH2_adj.2.1 h0U
      · exact hH2_adj.2.2 hlU
    have hsub_H : H₂.edgeFinset ⊆ H.edgeFinset := fun e he =>
      H.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (deleteVertsEdges_le H U_B) (H₂.mem_edgeFinset.mp he))
    have hc := Finset.card_le_card hsub_E
    rw [Finset.card_biUnion hdisj_E, Finset.card_sdiff_of_subset hsub_H] at hc
    have hH_nc : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    have hH2_nc : H₂.edgeSet.ncard = H₂.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    omega
  have hout_tot : ∑ i ∈ I_out, (A_set.filter (fun h => h ≤ a_top[i])).card ≤
      (∑ i ∈ I_out, (L_Z i).card) + ∑ i ∈ I_out, (E_H_i i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hout_per
  have hmul : A_set.card * I_in.card + ∑ i ∈ I_out, (L_Z i).card ≤ A_set.card * Z'.card := by
    have h1 : 1 * ∑ i ∈ I_out, (L_Z i).card ≤ A_set.card * ∑ i ∈ I_out, (L_Z i).card :=
      Nat.mul_le_mul_right _ hA_ge1
    have h2 : A_set.card * (I_in.card + ∑ i ∈ I_out, (L_Z i).card) ≤ A_set.card * Z'.card :=
      Nat.mul_le_mul_left A_set.card hZ_sum
    rw [Nat.mul_add] at h2; omega
  omega
lemma chit_brA_kr1_big_close {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)}
    {a_top b_top : List ℕ} (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)}
    {W e_const w_tot Δ S_Us E_err W_red W_out t_need k₁ k₂ eHR : ℕ}
    (hW2 : 2 ≤ W) (hW_ec : 2 * W - 1 + E_err ≤ e_const)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W)
    (hG_lb : D * Δ + e_const + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hCne : C.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ C, layerW F h ≤ countGe a_top h + b_top.length - 1)
    {K_red : Finset (Finset (Fin N))} (hKred_sub : K_red ⊆ Ks.toFinset) (hKr1 : K_red.card = 1)
    (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (hW_split : W_out + W_red = w_tot)
    (hw_tot_eq : w_tot = ∑ K ∈ Ks.toFinset, K.card / 2)
    (htneed_eq : t_need = b_top.length - (W_out + X.card))
    (htneed_pos : 1 ≤ t_need) (htneed_lt_Wred : t_need ≤ W_red - 1)
    (hk₂_eq : k₂ = U_B.card) (hk_eq : k₁ + k₂ = t_need - 1) (hk_le_Wred : k₁ + k₂ ≤ W_red)
    (hUB_e : 2 * U_B.card + S_Us + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hH₂_deg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).degree v ≤ 1)
    (hU₁_e : eHR + k₁ = (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard)
    (hbd1' : 2 * a_top.length + (∑ h ∈ Finset.Icc 2 D \ C, countGe a_top h) + C.card ≤
      2 * W_red + 1 + 2 * eHR)
    (hsum_exact : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C, countGe a_top h) + (D - C.card) * (b_top.length - 1) +
        C.card * Δ + (S_Us + E_err))
    (heH_use : 2 * k₂ + k₁ + S_Us + eHR ≤ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hD_C_t : (D - C.card) * (b_top.length - 1) + (D - C.card) * (W_red - (k₁ + k₂)) = (D - C.card) * Δ)
    (hD_C_Δ : (D - C.card) * Δ + C.card * Δ = D * Δ)
    (hS_Us_split : S_Us = 0 ∨
      ∃ (Us_c : ℕ → Finset (Fin N)) (S_C : ℕ),
        (∀ h ∈ Finset.Icc 2 D, ∀ v,
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1) ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (S_C + E_err) ∧
        S_C ≤ S_Us ∧
        (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + S_C ≤ U_B.card + S_Us) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set A_set := Finset.Icc 2 D \ C
  set E_A := ∑ h ∈ A_set, countGe a_top h
  set r := D - C.card
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_card_le : C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at h1; omega
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hcard_A : A_set.card = r - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
    rw [Nat.card_Icc] at h1; dsimp only [A_set, r] at h1 ⊢; omega
  obtain ⟨K₀, hK₀_eq⟩ := Finset.card_eq_one.mp hKr1
  have hK₀_tf : K₀ ∈ Ks.toFinset := hKred_sub (hK₀_eq ▸ Finset.mem_singleton_self K₀)
  have hK₀_mem : K₀ ∈ Ks := List.mem_toFinset.mp hK₀_tf
  have hWred_K₀ : W_red = K₀.card / 2 := by rw [hWred_eq, hK₀_eq, Finset.sum_singleton]
  have hWout_K₀ : W_out = ∑ K ∈ Ks.toFinset.erase K₀, K.card / 2 := by
    have her := Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) hK₀_tf
    omega
  obtain ⟨Z', _, hZ'card, R_z, hRz_cov, ⟨cA_z⟩⟩ :=
    kr1_split_K0_red_copy hb_v hArr_ab hnd hdisj hcomp hK₀_mem hWout_K₀ htneed_eq htneed_pos
      (by rw [← hWred_K₀]; exact htneed_lt_Wred)
  have hZ'_eq : Z'.card = 2 * (W_red - (k₁ + k₂)) := by rw [hZ'card, hWred_K₀, hk_eq]
  have hWE1 : W + E_err + 1 ≤ e_const := by omega
  have hA_sub2D : A_set ⊆ Finset.Icc 2 D := Finset.sdiff_subset
  have hA_ne : A_set.Nonempty := Finset.card_pos.mp (by omega)
  have hr_id : 2 * W_red + 2 * (r - 1) * (W_red - (k₁ + k₂)) =
      2 * r * (W_red - (k₁ + k₂)) + 2 * (k₁ + k₂) := by
    have hr1 : 1 ≤ r := by omega
    zify [hk_le_Wred, hr1]; ring
  rcases hS_Us_split with hS0 | ⟨Us_c, S_C, hUc_deg, hC_tot_SC, hSC_le, hSA_SC⟩
  · have hEA_ub := kr1_EA_le_Z_add_EUB hH₂_deg hRz_cov cA_z hA_sub2D hA_ne
    change E_A ≤ A_set.card * Z'.card + (H.edgeSet.ncard - H₂.edgeSet.ncard) at hEA_ub
    rw [hcard_A, hZ'_eq] at hEA_ub
    have hH_split : H.edgeSet.ncard = (H.edgeSet.ncard - H₂.edgeSet.ncard) + k₁ + eHR := by
      have h1 : H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by linarith only [hUB_e]
      omega
    have h2k2_le : 2 * k₂ ≤ H.edgeSet.ncard - H₂.edgeSet.ncard := by
      dsimp only [H₂, H] at hUB_e ⊢; omega
    have hmul_EA : (r - 1) * (2 * (W_red - (k₁ + k₂))) = 2 * (r - 1) * (W_red - (k₁ + k₂)) := by ring
    have h2goal : 2 * (a_top.length + E_A + (W + E_err)) ≤
        2 * (r * (W_red - (k₁ + k₂)) + e_const + H.edgeSet.ncard) := by
      linarith only [hbd1', hEA_ub, hmul_EA, hr_id, hH_split, h2k2_le, hWE1, hC_pos]
    have hgoal : a_top.length + E_A + (W + E_err) ≤
        r * (W_red - (k₁ + k₂)) + e_const + H.edgeSet.ncard := by omega
    rw [hS0, zero_add] at hsum_exact
    linarith only [hLF_sum, hsum_exact, hgoal, hD_C_t, hD_C_Δ, hG_lb]
  · have hEA_ub : E_A ≤ 2 * (r - 1) * (W_red - (k₁ + k₂)) + ∑ h ∈ A_set, (Us_c h).card := by
      calc E_A ≤ ∑ h ∈ A_set, (Z'.card + (Us_c h).card) := Finset.sum_le_sum fun h hh => by
              have hhI := Finset.mem_Icc.mp (hA_sub2D hh)
              exact kr1_countGe_le_Z_add_Uh hhI.1 (hUc_deg h (hA_sub2D hh)) hRz_cov cA_z
        _ = A_set.card * Z'.card + ∑ h ∈ A_set, (Us_c h).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = 2 * (r - 1) * (W_red - (k₁ + k₂)) + ∑ h ∈ A_set, (Us_c h).card := by
              rw [hcard_A, hZ'_eq]; ring
    have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
    have hsum_SC : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
        a_top.length + E_A + r * (b_top.length - 1) + C.card * Δ + (S_C + E_err) := by
      have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
      have h1_not : 1 ∉ Finset.Icc 2 D := by simp
      have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
          (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
      have hsum_A : ∑ h ∈ A_set, layerW F h ≤ E_A + A_set.card * (b_top.length - 1) := by
        calc ∑ h ∈ A_set, layerW F h
            ≤ ∑ h ∈ A_set, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
                have := hWh_A h hh; omega
          _ = E_A + A_set.card * (b_top.length - 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hmul_t : r * (b_top.length - 1) = (b_top.length - 1) + A_set.card * (b_top.length - 1) := by
        have : r = 1 + A_set.card := by omega
        rw [this, Nat.add_mul, one_mul]
      have hst1 : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) :=
        Nat.add_sub_assoc ht_pos a_top.length
      rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hsplit_2D]
      linarith only [hsum_A, hC_tot_SC, hmul_t, hst1]
    have h2goal : 2 * (a_top.length + E_A + S_C + (W + E_err)) ≤
        2 * (r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR)) := by
      dsimp only [A_set] at hEA_ub hSA_SC ⊢
      linarith only [hbd1', hEA_ub, hr_id, hWE1, hC_pos, hSC_le, hSA_SC, hk₂_eq]
    have hgoal : a_top.length + E_A + S_C + (W + E_err) ≤
        r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR) := by omega
    linarith only [hLF_sum, hsum_SC, hgoal, heH_use, hD_C_t, hD_C_Δ, hG_lb]
end Erdos561
end Mod304
