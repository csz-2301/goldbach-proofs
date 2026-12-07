import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M48
import Conjectures.Erdos.P561.M49
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod313
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma sub_ub_lb {wm der us la cb : ℕ} (hla : la ≤ der + us)
    (h : wm + der + us + 1 ≤ la + cb - 1) :
    wm + 1 ≤ cb - (der + us + 1 - la) := by omega
private lemma ha_gt_of_h1_m313 {lw wm der us la cb : ℕ}
    (hgt : wm + der + us < lw) (hw : lw ≤ la + cb - 1) (hcb : cb ≤ wm - 1) :
    der + us + 1 ≤ la := by omega
lemma brA_exists_C_small_pos_of_AB_ub {D W Δ e_er : ℕ}
    (heer : 2 * W - 1 ≤ e_er)
    {lw err_er : ℕ → ℕ} {C C_big : Finset ℕ}
    (hCbig_eq : C_big = C.filter (fun h => Δ < lw h))
    (hAB_W : (∑ h ∈ ((Finset.Icc 1 D).filter (fun h => lw h < Δ)) \ C, err_er h) + 1 ≤ W)
    (hnot : e_er + 1 ≤ (∑ h ∈ (Finset.Icc 1 D).filter (fun h => lw h < Δ), err_er h) + W) :
    e_er + 2 - 2 * W ≤ ∑ h ∈ C \ C_big, err_er h ∧
    1 ≤ ∑ h ∈ C \ C_big, err_er h ∧
    ∃ h_st ∈ C \ C_big, 0 < err_er h_st := by
  set J_lt := (Finset.Icc 1 D).filter (fun h => lw h < Δ)
  have hJ_split : ∑ h ∈ J_lt, err_er h = (∑ h ∈ J_lt \ C, err_er h) + ∑ h ∈ J_lt ∩ C, err_er h := by
    have h1 := Finset.sum_sdiff (Finset.inter_subset_left : J_lt ∩ C ⊆ J_lt) (f := err_er)
    have h2 : J_lt \ (J_lt ∩ C) = J_lt \ C := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [h2] at h1; exact h1.symm
  have hJC_sub : J_lt ∩ C ⊆ C \ C_big := fun h hh => by
    rcases Finset.mem_inter.mp hh with ⟨hhJ, hhC⟩
    have hlt : lw h < Δ := (Finset.mem_filter.mp hhJ).2
    refine Finset.mem_sdiff.mpr ⟨hhC, fun hbig => ?_⟩
    rw [hCbig_eq] at hbig
    have hgt : Δ < lw h := (Finset.mem_filter.mp hbig).2
    omega
  have hJC_le : ∑ h ∈ J_lt ∩ C, err_er h ≤ ∑ h ∈ C \ C_big, err_er h :=
    Finset.sum_le_sum_of_subset hJC_sub
  have hlb1 : e_er + 2 - 2 * W ≤ ∑ h ∈ C \ C_big, err_er h := by omega
  have hlb2 : 1 ≤ ∑ h ∈ C \ C_big, err_er h := by omega
  refine ⟨hlb1, hlb2, ?_⟩
  by_contra hall0; push Not at hall0
  have hz : ∑ h ∈ C \ C_big, err_er h = 0 := Finset.sum_eq_zero fun h hh => by
    have := hall0 h hh; omega
  omega
lemma brA_Csh_err_zero_of_Cbr_pos {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUanti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us v ⊆ Us u)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hCbr_ne : ((C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + (Us h).card <
        layerW (shiftFam n m d S 0) h)).Nonempty) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = 0 := by
  intro F Δ C_sh
  set C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
    (fun h => Δ + (Us h).card < layerW F h)
  have hCbr_sub_big : C_br_pos ⊆ C_big :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
  have hu1_wit : ∀ h ∈ C_big, ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
      1 ≤ countGe (m.drop (d - x)) h ∧
      layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh => by
    have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh)
    obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
      chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
    have hu1 : u = 1 := by
      by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
    have hv_eq : v = h := by omega
    subst u v
    rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
    exact ⟨x, hxS, hpx, hcv, hWh_le⟩
  have hIu1_spec : ∀ h ∈ C_br_pos,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2, hu1_wit h (hCbr_sub_big hh)⟩
  set h₁ := C_br_pos.min' hCbr_ne
  have hh₁_mem : h₁ ∈ C_br_pos := Finset.min'_mem C_br_pos hCbr_ne
  have hh₁_I : h₁ ∈ Finset.Icc 3 (D - 1) := hCbr_sub hh₁_mem
  have hh₁_gt : Δ + (Us h₁).card < layerW F h₁ := (Finset.mem_filter.mp hh₁_mem).2
  obtain ⟨x₁, hx₁S, hpx₁, hcb₁_pos, hWh₁_le⟩ := (hIu1_spec h₁ hh₁_mem).2
  have hKm_c := hcomp K_max hKm
  have hKm_odd := oddDegDComp_card_eq hKm_c
  have hKm_D := oddDegDComp_two_mul_w_ge_D hKm_c
  have hKm_hb := hKm_c.hb_le
  have hperm := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hperm
  have hKm_div : (K_max.card - 1) / 2 = K_max.card / 2 := by omega
  rw [hKm_div] at hperm
  refine Finset.sum_eq_zero fun v hv => ?_
  have hv_big : v ∈ C_big := (Finset.mem_filter.mp hv).1
  have hv_sh : ChitHu1BigAt D G n m d S Ks X Us K_max v := (Finset.mem_filter.mp hv).2
  have hv_I := Finset.mem_Icc.mp (hCbig_sub hv_big)
  by_cases hge : h₁ ≤ v
  · exact chit_Ibig_err_zero_of_ge_u1 (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hh₁_I hx₁S hpx₁ hcb₁_pos hWh₁_le (hIu1_spec h₁ hh₁_mem).1 hge hv_sh
  · push Not at hge
    by_contra hpos
    have herr_pos : Δ + (Us v).card + 1 ≤ layerW F v := by omega
    rcases hv_sh with hle_false_v | ⟨x_v, hx_v_S, _, hpx_v, hcb_v_pos, hWv_le, hbig_cb_v, _, _, _⟩
    · dsimp only [F, Δ] at herr_pos hle_false_v; omega
    obtain ⟨x_all, hx_all_S, hle_xv, hpx_all, hprops, _⟩ :=
      chit_Iu1_with_extra_x_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
        hCbr_sub hCbr_ne hIu1_spec hx_v_S hpx_v
    have hF_val := isValidFam_shiftFam hn hm d S 0
    have ha_v_seq : IsValidSeq (n.drop x_v) := (hF_val _ hpx_v).1
    have hb_v_seq : IsValidSeq (m.drop (d - x_v)) := (hF_val _ hpx_v).2
    have ha_all : IsValidSeq (n.drop x_all) := (hF_val _ hpx_all).1
    have hb_all : IsValidSeq (m.drop (d - x_all)) := (hF_val _ hpx_all).2
    have hx_v_d := hS x_v hx_v_S
    have hx_all_d := hS x_all hx_all_S
    have hla_xv : (n.drop x_v).length ≤
        ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + (Us v).card := by
      have hsub_Km : ({K_max} : Finset (Finset (Fin N))) ⊆ Ks.toFinset :=
        Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)
      have hcov := (red_star_and_deg2_cover_of_deg_v_pack (K_blue := {K_max})
        (by omega : 2 ≤ v) hnd hdisj hcomp (hUdeg v (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        ha_v_seq hb_v_seq (hG _ hpx_v) hsub_Km (by simpa using hbig_cb_v)).1
      have hsdiff := Finset.sum_sdiff hsub_Km (f := fun K : Finset (Fin N) => K.card / 2)
      rw [Finset.sum_singleton, List.sum_toFinset _ hnd] at hsdiff
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        congr 1; exact List.map_congr_left fun K hK => by
          have := oddDegDComp_card_eq (hcomp K hK); omega
      rw [hw_eq, hperm] at hsdiff
      have her_eq : ∑ K ∈ Ks.toFinset \ {K_max}, K.card / 2 =
          ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum := by omega
      rw [her_eq] at hcov; exact hcov
    have hdrop_b : (m.drop (d - x_all)).drop (x_all - x_v) = m.drop (d - x_v) := by
      rw [List.drop_drop, show (d - x_all) + (x_all - x_v) = d - x_v by omega]
    have hcb_eq : countGe (m.drop (d - x_v)) v =
        countGe (m.drop (d - x_all)) v - (x_all - x_v) := by
      rw [← hdrop_b]; exact ns_countGe_drop_antitone hb_all.2.2 (x_all - x_v) v
    have ha_len_all : (n.drop x_all).length = n.length - x_all := List.length_drop
    have ha_len_v : (n.drop x_v).length = n.length - x_v := List.length_drop
    have ha_pos_all : 1 ≤ (n.drop x_all).length := isValidSeq_length_pos ha_all
    have hla_all : (n.drop x_all).length ≤
        ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + (Us v).card := by
      have : (n.drop x_all).length ≤ (n.drop x_v).length := by omega
      exact le_trans this hla_xv
    have hp1 := hprops h₁ hh₁_mem
    have h5cb1 : 5 * countGe (m.drop (d - x_all)) h₁ ≤ K_max.card + bdryDef G D K_max := by
      have h5 : 5 * countGe (m.drop (d - x_all)) h₁ ≤ (h₁ + 1) * countGe (m.drop (d - x_all)) h₁ :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans h5 hp1.2.2
    have hcb1_lt : countGe (m.drop (d - x_all)) h₁ ≤ K_max.card / 2 - 1 := by omega
    set Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    have hΔ_eq_v : Δ = K_max.card / 2 + Δ_er := by dsimp only [Δ, Δ_er]; linarith only [hperm]
    have ha_gt : Δ_er + (Us h₁).card + 1 ≤ (n.drop x_all).length :=
      ha_gt_of_h1_m313 (by rw [← hΔ_eq_v]; exact hh₁_gt) hp1.2.1 hcb1_lt
    have hUs_sub : Us h₁ ⊆ Us v := hUanti v h₁ hv_I.1 (by omega) (Finset.mem_Icc.mp hh₁_I).2
    have hsplit_bud := chit_vD_lt_h1_split_Us_budget hnd hcomp hKm hUdeg hCbr_sub hCbr_ne
      hv_I.1 hge hUs_sub ha_all (hG _ hpx_all) ha_gt
    set ub := Δ_er + (Us v).card + 1 - (n.drop x_all).length
    change (v + 1) * (countGe (m.drop (d - x_all)) v - ub) +
      ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤ K_max.card + bdryDef G D K_max at hsplit_bud
    have hsum_xv_all : (n.drop x_v).length + countGe (m.drop (d - x_v)) v =
        (n.drop x_all).length + countGe (m.drop (d - x_all)) v := by omega
    have hWv_all : K_max.card / 2 + Δ_er + (Us v).card + 1 ≤
        (n.drop x_all).length + countGe (m.drop (d - x_all)) v - 1 := by
      have h1 : layerW F v ≤ (n.drop x_all).length + countGe (m.drop (d - x_all)) v - 1 := by
        rw [← hsum_xv_all]; exact hWv_le
      rw [← hΔ_eq_v]; exact le_trans herr_pos h1
    have hdiff_ge : K_max.card / 2 + 1 ≤ countGe (m.drop (d - x_all)) v - ub :=
      sub_ub_lb hla_all hWv_all
    have h4 : 4 * (K_max.card / 2 + 1) ≤ (v + 1) * (countGe (m.drop (d - x_all)) v - ub) :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ v + 1)) (Nat.mul_le_mul_left _ hdiff_ge)
    have h0 := Nat.zero_le (∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h)
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have hb_le_D : bdryDef G D K_max + 1 ≤ D := by omega
    linarith only [h4, hsplit_bud, h0, hKm_card, hb_le_D, hKm_D]
end Erdos561
end Mod313
section Mod314
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma sub_ub_un_lb {wm der us la cb un : ℕ} (hla : la ≤ der + us) (hcb : 1 ≤ cb)
    (h : wm + der + us ≤ la + cb - 1 + un) :
    wm ≤ un + (cb - (der + us + 1 - la)) := by omega
private lemma sub_ub_ufree_lb {wm N ub ufree δ : ℕ}
    (hub : ub ≤ ufree) (hw : wm + 1 ≤ δ + N) :
    4 * wm + 4 ≤ 4 * δ + 4 * (N - ub) + 4 * ufree := by omega
private lemma frac_err_mul2_le {lw Δ us la cb : ℕ} (hla : 1 ≤ la) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 * ((lw - Δ) - us) ≤ cb := by omega
private lemma frac_cb_ge2 {lw Δ us la cb : ℕ} (hgt : Δ + us < lw) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 ≤ cb := by omega
private lemma ha_gt_of_h1_m314 {lw wm der us la cb : ℕ}
    (hgt : wm + der + us < lw) (hw : lw ≤ la + cb - 1) (hcb : cb ≤ wm - 1) :
    der + us + 1 ≤ la := by omega
private lemma bal_to_ub_m314 {S δ un CΔ U ufree eb : ℕ}
    (hbal : S + δ + un = CΔ + U + eb) :
    S ≤ CΔ + U + ufree + (eb - (δ + un + ufree)) := by omega
lemma brA_bmax_add_two_sub_le_D {D b_max ec eer : ℕ}
    (hle : b_max ≤ D) (hpar : (D - b_max) % 2 = 0) (he : ec = (D - b_max) / 2 + eer) :
    b_max + 2 * (ec - eer) ≤ D := by omega
lemma brA_err_br_contradiction {D W e_const e_er b_max δ_tot err_br : ℕ}
    (hD : 5 ≤ D) (hW : 2 ≤ W)
    (hDW : D * W ≤ 2 * e_const)
    (he_ge : e_er ≤ e_const)
    (hb_ub : b_max + 2 * (e_const - e_er) ≤ D)
    (herr : 2 * err_br + 3 ≤ 2 * δ_tot + b_max)
    (hle_false : e_const + δ_tot < 2 * W - 1 + err_br) : False := by
  have h5 : 5 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right (W - 1) hD
  have hDW_split : D * (W - 1) + D = D * W := by zify [show 1 ≤ W by omega]; ring
  have h1 : 4 * W + D ≤ D * W + 5 := by omega
  have h2 : b_max + 2 * e_const ≤ D + 2 * e_er := by omega
  have h3 : 2 * e_const + 2 * δ_tot + 4 ≤ 4 * W + 2 * err_br := by omega
  linarith only [hDW, he_ge, herr, h1, h2, h3]
lemma brA_C_bound_of_C_small_pos {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUanti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us v ⊆ Us u)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hex_st : ∃ h_st ∈ C \ C_big, 0 < layerW (shiftFam n m d S 0) h_st -
      ((((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m
          (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h_st)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (∃ v_st ∈ Finset.Icc 3 (D - 1) \ C, Δ < layerW F v_st ∧
      ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + (Us v_st).card + E_err) := by
  intro F Δ e_const
  rcases brA_C_bound_or_deficit hD hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hKm hKmax hca2_Δ hW2 hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond with
    hdone | ⟨hCbr_ne, hforb, _, hle_false, _, hbal⟩
  · exact Or.inl hdone
  · have herr_sh0 := brA_Csh_err_zero_of_Cbr_pos hD hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hUanti hKm hKmax hca2_Δ hC_sub hCbig_eq hCbig_sub hChit_cond hCbr_ne
    set C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    set C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    set δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    set un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    set err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    change ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = 0 at herr_sh0
    change e_const + δ_lo + un_big <
      2 * W - 1 + (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + err_br at hle_false
    change (∑ h ∈ C, layerW F h) + δ_lo + un_big =
      C.card * Δ + (∑ h ∈ C_big, (Us h).card) +
        (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + err_br at hbal
    rw [herr_sh0, add_zero] at hle_false hbal
    obtain ⟨h_st, hh_st_sdiff, herr_st_pos⟩ := hex_st
    have hh_st_C : h_st ∈ C := (Finset.mem_sdiff.mp hh_st_sdiff).1
    have hh_st_nbig : h_st ∉ C_big := (Finset.mem_sdiff.mp hh_st_sdiff).2
    have hh_st_le_Δ : layerW F h_st ≤ Δ := by
      by_contra hgt; exact hh_st_nbig (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hh_st_C, not_le.mp hgt⟩)
    obtain ⟨_, x_st, hx_st_S, u_st, v_st, _, hv3, huv_eq, hpx_st, _, hcu_le_er, hcv2,
        hWh_st_le, _, hst_id⟩ :=
      brA_C_small_err_er_props hD hn hm hS hmem haD hb2 hnd hcomp hKm hforb
        (hC_sub hh_st_C) (hChit_cond h_st hh_st_C) hh_st_le_Δ herr_st_pos
    set Ks_er := Ks.erase K_max
    set Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    set e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    set b_max := bdryDef G D K_max
    have hδ_st_le : Δ - layerW F h_st ≤ δ_lo :=
      Finset.single_le_sum (f := fun h => Δ - layerW F h) (fun _ _ => Nat.zero_le _) hh_st_sdiff
    have hv_I : v_st ∈ Finset.Icc 3 (D - 1) := by
      have := (Finset.mem_Icc.mp (hC_sub hh_st_C)).2; exact Finset.mem_Icc.mpr ⟨hv3, by omega⟩
    have hu1_wit : ∀ h ∈ C_big, ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh => by
      have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh)
      obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
        chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
          hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
      have hu1 : u = 1 := by
        by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
      have hv_eq : v = h := by omega
      subst u v
      rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
      exact ⟨x, hxS, hpx, hcv, hWh_le⟩
    have hCbr_sub_big : C_br_pos ⊆ C_big :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
    have hIu1_spec : ∀ h ∈ C_br_pos,
        ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
        ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
          1 ≤ countGe (m.drop (d - x)) h ∧
          layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2, hu1_wit h (hCbr_sub_big hh)⟩
    have hex_extra : ∃ x_ex ∈ S, x_st ≤ x_ex ∧ (n.drop x_ex, m.drop (d - x_ex)) ∈ F ∧
        (v_st ∈ C_big → layerW F v_st ≤ (n.drop x_ex).length + countGe (m.drop (d - x_ex)) v_st - 1) := by
      by_cases hv_big : v_st ∈ C_big
      · obtain ⟨x_v, hx_v_S, hpx_v, _, hWv_le⟩ := hu1_wit v_st hv_big
        by_cases hle : x_v ≤ x_st
        · refine ⟨x_st, hx_st_S, le_rfl, hpx_st, fun _ => ?_⟩
          have hb_st : IsValidSeq (m.drop (d - x_st)) := (isValidFam_shiftFam hn hm d S 0 _ hpx_st).2
          have ha_st : IsValidSeq (n.drop x_st) := (isValidFam_shiftFam hn hm d S 0 _ hpx_st).1
          have hx1 := hS x_v hx_v_S; have hx2 := hS x_st hx_st_S
          have hdrop : (m.drop (d - x_st)).drop (x_st - x_v) = m.drop (d - x_v) := by
            rw [List.drop_drop, show (d - x_st) + (x_st - x_v) = d - x_v by omega]
          have hcb_eq : countGe (m.drop (d - x_v)) v_st =
              countGe (m.drop (d - x_st)) v_st - (x_st - x_v) := by
            rw [← hdrop]; exact ns_countGe_drop_antitone hb_st.2.2 (x_st - x_v) v_st
          have ha1 : (n.drop x_v).length = n.length - x_v := List.length_drop
          have ha2 : (n.drop x_st).length = n.length - x_st := List.length_drop
          have hap : 1 ≤ (n.drop x_st).length := isValidSeq_length_pos ha_st
          omega
        · exact ⟨x_v, hx_v_S, by omega, hpx_v, fun _ => hWv_le⟩
      · exact ⟨x_st, hx_st_S, le_rfl, hpx_st, fun h => absurd h hv_big⟩
    obtain ⟨x_ex, hx_ex_S, hst_le_ex, hpx_ex, hv_at_ex⟩ := hex_extra
    obtain ⟨x_all, hx_all_S, hex_le_all, hpx_all, hprops, hbud_all⟩ :=
      chit_Iu1_with_extra_x_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
        hCbr_sub hCbr_ne hIu1_spec hx_ex_S hpx_ex
    have hst_le_all : x_st ≤ x_all := le_trans hst_le_ex hex_le_all
    have hF_val := isValidFam_shiftFam hn hm d S 0
    have ha_all : IsValidSeq (n.drop x_all) := (hF_val _ hpx_all).1
    have hb_all : IsValidSeq (m.drop (d - x_all)) := (hF_val _ hpx_all).2
    have ha_pos_all : 1 ≤ (n.drop x_all).length := isValidSeq_length_pos ha_all
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have herr_2_ub : 2 * err_br ≤ ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h := by
      dsimp only [err_br]
      have hpt : ∀ h ∈ C_br_pos, 2 * ((layerW F h - Δ) - (Us h).card) ≤
          countGe (m.drop (d - x_all)) h := fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCbr_sub hh)
        obtain ⟨hcb_pos, hWh_le, hcb_bud⟩ := hprops h hh
        have hcb_le_card : countGe (m.drop (d - x_all)) h ≤ K_max.card := by
          have h4 : 4 * countGe (m.drop (d - x_all)) h ≤ (h + 1) * countGe (m.drop (d - x_all)) h :=
            Nat.mul_le_mul_right _ (by omega)
          change (h + 1) * countGe (m.drop (d - x_all)) h ≤ K_max.card + b_max at hcb_bud
          have := hKm_c.hb_le; have := oddDegDComp_two_mul_w_ge_D hKm_c; omega
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h) hnd hdisj hcomp hKm
          (hUdeg h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_all hb_all (hG _ hpx_all) hcb_pos hcb_le_card
        change (n.drop x_all).length ≤ Δ + (Us h).card - (countGe (m.drop (d - x_all)) h - 1) / 2 at hfrac
        exact frac_err_mul2_le ha_pos_all hcb_pos hWh_le hfrac
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    set N_st := countGe (m.drop (d - x_all)) v_st
    have hNst_ge_st : countGe (m.drop (d - x_st)) v_st ≤ N_st := by
      have hx1 := hS x_st hx_st_S; have hx2 := hS x_all hx_all_S
      have hdrop : (m.drop (d - x_all)).drop (x_all - x_st) = m.drop (d - x_st) := by
        rw [List.drop_drop, show (d - x_all) + (x_all - x_st) = d - x_st by omega]
      dsimp only [N_st]; rw [← hdrop]
      rw [ns_countGe_drop_antitone hb_all.2.2 (x_all - x_st) v_st]; omega
    have hNst_ge2 : 2 ≤ N_st := le_trans hcv2 hNst_ge_st
    have hw_le_δN : K_max.card / 2 + 1 ≤ δ_lo + N_st := by
      have h1 : layerW F h_st - Δ_er ≤ N_st - 1 := by
        change layerW F h_st ≤ countGe (n.drop x_st) u_st + countGe (m.drop (d - x_st)) v_st - 1 at hWh_st_le
        change countGe (n.drop x_st) u_st ≤ Δ_er at hcu_le_er
        omega
      change (layerW F h_st - Δ_er) + (Δ - layerW F h_st) = K_max.card / 2 at hst_id
      omega
    set h₁ := C_br_pos.min' hCbr_ne
    have hh₁_mem : h₁ ∈ C_br_pos := Finset.min'_mem C_br_pos hCbr_ne
    have hh₁_I := Finset.mem_Icc.mp (hCbr_sub hh₁_mem)
    have hh₁_gt : Δ + (Us h₁).card < layerW F h₁ := (Finset.mem_filter.mp hh₁_mem).2
    have hsum_e : e_const = (D - b_max) / 2 + e_er := by
      simpa [e_const, e_er, b_max, Ks_er, List.map_cons, List.sum_cons] using
        (((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq)
    have he_ge : e_er ≤ e_const := by omega
    have hb_ub : b_max + 2 * (e_const - e_er) ≤ D :=
      brA_bmax_add_two_sub_le_D (by have := hKm_c.hb_le; omega) hKm_c.hb_par hsum_e
    have hclose_of : 2 * err_br + 3 ≤ 2 * (δ_lo + un_big) + b_max → False := fun herr =>
      brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr (by omega)
    by_cases hge : h₁ ≤ v_st
    · exfalso; refine hclose_of ?_
      have hN_le_h1 : N_st ≤ countGe (m.drop (d - x_all)) h₁ := ns_countGe_antitone _ hge
      have h3N : 3 * N_st ≤ h₁ * countGe (m.drop (d - x_all)) h₁ :=
        le_trans (Nat.mul_le_mul_right _ hh₁_I.1) (Nat.mul_le_mul_left h₁ hN_le_h1)
      have h0u := Nat.zero_le un_big
      change h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
        K_max.card + b_max at hbud_all
      linarith only [h3N, herr_2_ub, hbud_all, hKm_card, hw_le_δN, hNst_ge2, h0u]
    · push Not at hge
      have hh1_ge4 : 4 ≤ h₁ := by omega
      have hcb1_ge2 : 2 ≤ countGe (m.drop (d - x_all)) h₁ := by
        have hp1 := hprops h₁ hh₁_mem
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h₁) hnd hdisj hcomp hKm
          (hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_all hb_all (hG _ hpx_all) hp1.1
          (by
            have h4 : 4 * countGe (m.drop (d - x_all)) h₁ ≤ (h₁ + 1) * countGe (m.drop (d - x_all)) h₁ :=
              Nat.mul_le_mul_right _ (by omega)
            have hb1 := hp1.2.2; change (h₁ + 1) * _ ≤ K_max.card + b_max at hb1
            have := oddDegDComp_two_mul_w_ge_D hKm_c; omega)
        change (n.drop x_all).length ≤ Δ + (Us h₁).card - (countGe (m.drop (d - x_all)) h₁ - 1) / 2 at hfrac
        exact frac_cb_ge2 hh₁_gt hp1.1 hp1.2.1 hfrac
      have h8_bud : 8 + 2 * err_br ≤ 2 * (K_max.card / 2) + 1 + b_max := by
        have h8 : 8 ≤ h₁ * countGe (m.drop (d - x_all)) h₁ :=
          le_trans (by omega : 8 ≤ 4 * 2) (Nat.mul_le_mul hh1_ge4 hcb1_ge2)
        change h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
          K_max.card + b_max at hbud_all
        linarith only [h8, herr_2_ub, hbud_all, hKm_card]
      have hp1 := hprops h₁ hh₁_mem
      have h5cb1 : 5 * countGe (m.drop (d - x_all)) h₁ ≤ K_max.card + bdryDef G D K_max :=
        le_trans (Nat.mul_le_mul_right _ (by omega : 5 ≤ h₁ + 1)) hp1.2.2
      have hcb1_lt : countGe (m.drop (d - x_all)) h₁ ≤ K_max.card / 2 - 1 := by
        have := oddDegDComp_two_mul_w_ge_D hKm_c; omega
      have hperm := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
      rw [List.map_cons, List.sum_cons] at hperm
      have hΔ_eq : Δ = K_max.card / 2 + Δ_er := by
        have hdiv : (K_max.card - 1) / 2 = K_max.card / 2 := by omega
        rw [hdiv] at hperm; dsimp only [Δ, Δ_er, Ks_er]; linarith only [hperm]
      have ha_gt : Δ_er + (Us h₁).card + 1 ≤ (n.drop x_all).length :=
        ha_gt_of_h1_m314 (by rw [← hΔ_eq]; exact hh₁_gt) hp1.2.1 hcb1_lt
      have hUs_sub : Us h₁ ⊆ Us v_st := hUanti v_st h₁ hv3 (by omega) hh₁_I.2
      have hsplit_bud := chit_vD_lt_h1_split_Us_budget hnd hcomp hKm hUdeg hCbr_sub hCbr_ne
        hv3 hge hUs_sub ha_all (hG _ hpx_all) ha_gt
      set ub := Δ_er + (Us v_st).card + 1 - (n.drop x_all).length
      change (v_st + 1) * (N_st - ub) + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
        K_max.card + b_max at hsplit_bud
      have h4_split : 4 * (N_st - ub) + 2 * err_br ≤ 2 * (K_max.card / 2) + 1 + b_max := by
        have h4 : 4 * (N_st - ub) ≤ (v_st + 1) * (N_st - ub) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith only [h4, hsplit_bud, herr_2_ub, hKm_card]
      by_cases hv_big : v_st ∈ C_big
      · exfalso; refine hclose_of ?_
        by_cases hub0 : Δ_er + (Us v_st).card + 1 ≤ (n.drop x_all).length
        · have hub_eq0 : ub = 0 := by dsimp only [ub]; omega
          rw [hub_eq0, Nat.sub_zero] at h4_split
          have h0u := Nat.zero_le un_big
          linarith only [h4_split, hw_le_δN, hNst_ge2, h0u]
        · have hla_le : (n.drop x_all).length ≤ Δ_er + (Us v_st).card := by omega
          have hWv_all : layerW F v_st ≤ (n.drop x_all).length + N_st - 1 := by
            have hWv_ex := hv_at_ex hv_big
            have hx1 := hS x_ex hx_ex_S; have hx2 := hS x_all hx_all_S
            have hb_ex : IsValidSeq (m.drop (d - x_ex)) := (hF_val _ hpx_ex).2
            have hdrop : (m.drop (d - x_all)).drop (x_all - x_ex) = m.drop (d - x_ex) := by
              rw [List.drop_drop, show (d - x_all) + (x_all - x_ex) = d - x_ex by omega]
            have hcb_pos_ex : 1 ≤ countGe (m.drop (d - x_ex)) v_st := by
              have hdrop2 : (m.drop (d - x_ex)).drop (x_ex - x_st) = m.drop (d - x_st) := by
                rw [List.drop_drop, show (d - x_ex) + (x_ex - x_st) = d - x_st by omega]
              rw [← hdrop2] at hcv2
              rw [ns_countGe_drop_antitone hb_ex.2.2 (x_ex - x_st) v_st] at hcv2; omega
            have hcb_eq : countGe (m.drop (d - x_ex)) v_st = N_st - (x_all - x_ex) := by
              dsimp only [N_st]; rw [← hdrop]; exact ns_countGe_drop_antitone hb_all.2.2 (x_all - x_ex) v_st
            have ha1 : (n.drop x_ex).length = n.length - x_ex := List.length_drop
            have ha2 : (n.drop x_all).length = n.length - x_all := List.length_drop
            omega
          set un_v := (Δ + (Us v_st).card) - layerW F v_st
          have hun_le : un_v ≤ un_big :=
            Finset.single_le_sum (f := fun h => (Δ + (Us h).card) - layerW F h)
              (fun _ _ => Nat.zero_le _) hv_big
          have hv_le_ΔU : layerW F v_st ≤ Δ + (Us v_st).card := by
            by_contra hgt; push Not at hgt
            by_cases hsh : ChitHu1BigAt D G n m d S Ks X Us K_max v_st
            · have hv_sh : v_st ∈ C_sh := Finset.mem_filter.mpr ⟨hv_big, hsh⟩
              have hle0 := Finset.single_le_sum (f := fun h => (layerW F h - Δ) - (Us h).card)
                (fun _ _ => Nat.zero_le _) hv_sh
              omega
            · have hv_br : v_st ∈ C_br_pos :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv_big, hsh⟩, hgt⟩
              have := Finset.min'_le C_br_pos v_st hv_br
              omega
          have hun_id : K_max.card / 2 + Δ_er + (Us v_st).card ≤
              (n.drop x_all).length + N_st - 1 + un_v := by
            have : layerW F v_st + un_v = Δ + (Us v_st).card := by dsimp only [un_v]; omega
            linarith only [hWv_all, this, hΔ_eq]
          have hsub_lb : K_max.card / 2 ≤ un_v + (N_st - ub) :=
            sub_ub_un_lb hla_le (by omega : 1 ≤ N_st) hun_id
          have h0d := Nat.zero_le δ_lo
          linarith only [h8_bud, hsub_lb, h4_split, hun_le, h0d]
      · by_cases hv_le_Δ : layerW F v_st ≤ Δ
        · exfalso; refine hclose_of ?_
          have hall_le_Wv : (n.drop x_all).length + N_st - 1 ≤ layerW F v_st := by
            have h1 : 1 ≤ countGe (n.drop x_all) 1 := by
              rw [ns_countGe_one_eq_length ha_all]; exact ha_pos_all
            have hsing := layerW_singleton_ge_of_countGe ha_all hb_all (u := 1) (v := v_st)
              h1 (by dsimp only [N_st] at hNst_ge2; omega)
            rw [show 1 + v_st - 1 = v_st by omega, ns_countGe_one_eq_length ha_all] at hsing
            rw [layerW_eq_sup_singleton hF_val v_st (by omega)]
            exact le_trans hsing (Finset.le_sup
              (f := fun q : List ℕ × List ℕ => layerW ({q} : Finset (List ℕ × List ℕ)) v_st) hpx_all)
          have hN_lt_cb1 : N_st + 1 ≤ countGe (m.drop (d - x_all)) h₁ := by
            have h12 := hp1.2.1
            have : (n.drop x_all).length + N_st - 1 + 1 < (n.drop x_all).length + countGe (m.drop (d - x_all)) h₁ - 1 + 1 := by
              linarith only [hall_le_Wv, hv_le_Δ, hh₁_gt, h12]
            omega
          have h4N : 4 * N_st + 4 ≤ h₁ * countGe (m.drop (d - x_all)) h₁ :=
            le_trans (by omega : 4 * N_st + 4 ≤ 4 * (N_st + 1))
              (le_trans (Nat.mul_le_mul_left 4 hN_lt_cb1) (Nat.mul_le_mul_right _ hh1_ge4))
          have h0u := Nat.zero_le un_big
          change h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
            K_max.card + b_max at hbud_all
          linarith only [h4N, herr_2_ub, hbud_all, hKm_card, hw_le_δN, hNst_ge2, h0u]
        · right; push Not at hv_le_Δ
          have hv_notC : v_st ∉ C := fun hvC =>
            hv_big (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hvC, hv_le_Δ⟩)
          refine ⟨v_st, Finset.mem_sdiff.mpr ⟨hv_I, hv_notC⟩, hv_le_Δ,
            err_br - (δ_lo + un_big + (Us v_st).card), ?_, bal_to_ub_m314 hbal⟩
          by_contra hgt; push Not at hgt
          have hub_le : ub ≤ (Us v_st).card := by
            have hla_ge := hforb x_all hx_all_S hpx_all
            change Δ_er + 1 ≤ (n.drop x_all).length at hla_ge
            dsimp only [ub]; omega
          have huf := sub_ub_ufree_lb hub_le hw_le_δN
          have h0u := Nat.zero_le un_big
          have herr' : 2 * err_br + 3 ≤ 2 * (δ_lo + un_big + (Us v_st).card) + b_max := by
            linarith only [h8_bud, h4_split, huf, h0u]
          exact brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr' (by omega)
end Erdos561
end Mod314
section Mod315
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma frac_err_mul2_le' {lw Δ us la cb : ℕ} (hla : 1 ≤ la) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 * ((lw - Δ) - us) ≤ cb := by omega
private lemma frac_cb_ge2' {lw Δ us la cb : ℕ} (hgt : Δ + us < lw) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 ≤ cb := by omega
private lemma bal_to_ub0 {S δ un CΔ U eb : ℕ}
    (hbal : S + δ + un = CΔ + U + eb) :
    S ≤ CΔ + U + (eb - (δ + un)) := by omega
private lemma cb2_sub1_add1_le_W {caD cb2 W : ℕ} (hW : 2 ≤ W) (h1 : 1 ≤ caD) (h2 : caD + cb2 - 1 ≤ W) :
    (cb2 - 1) + 1 ≤ W := by omega
private lemma cb2_sub2_add1_le_W {caD cb2 W : ℕ} (hW : 2 ≤ W) (h1 : 1 ≤ caD) (h2 : caD + cb2 - 1 ≤ W) :
    (cb2 - 2) + 1 ≤ W := by omega
private lemma slack_from_gt_er {wm wer x t δ cA slack : ℕ}
    (hδ : wer + x + 1 ≤ δ)
    (ht : t ≤ 2 * wer - 1) (hw_pos : 1 ≤ wer)
    (hcA : 1 ≤ cA)
    (hsl : cA * (wm + wer + x - (t - 1)) ≤ slack) :
    wm + 1 ≤ slack + δ := by
  have h1 : wm + x + 2 ≤ (wm + wer + x - (t - 1)) + wer := by omega
  have h2 : wm + wer + x - (t - 1) ≤ cA * (wm + wer + x - (t - 1)) :=
    Nat.le_mul_of_pos_left _ hcA
  linarith only [hδ, h1, h2, hsl]
lemma brA_unified_C_bound_of_not_close_er {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUanti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us v ⊆ Us u)
    {K_max K₂ K_star : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {B C C_big : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C),
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hnot_close_er : ¬ (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m
              (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let slack := (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
      (B.card - 1) * (Δ - (countGe b_top 2 - 1))
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + slack ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (∃ v_st, B = {v_st} ∧ v_st ∈ Finset.Icc 3 (D - 1) \ C ∧
      ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + (Us v_st).card + E_err) := by
  intro F Δ e_const slack
  rcases brA_C_bound_or_deficit hD hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hKm hKmax hca2_Δ hW2 hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond with
    ⟨E_err, hec, hC_sum⟩ | ⟨hCbr_ne, hforb, _, _, _, hbal⟩
  · exact Or.inl ⟨E_err, by omega, hC_sum⟩
  · have herr_sh0 := brA_Csh_err_zero_of_Cbr_pos hD hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hUanti hKm hKmax hca2_Δ hC_sub hCbig_eq hCbig_sub hChit_cond hCbr_ne
    set C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    set C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    set δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    set un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    set err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    change ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = 0 at herr_sh0
    change (∑ h ∈ C, layerW F h) + δ_lo + un_big =
      C.card * Δ + (∑ h ∈ C_big, (Us h).card) +
        (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + err_br at hbal
    rw [herr_sh0, add_zero] at hbal
    set Ks_er := Ks.erase K_max
    set w_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum
    set Δ_er := w_er + X.card
    set e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    set b_max := bdryDef G D K_max
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have hperm_w := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
    rw [List.map_cons, List.sum_cons] at hperm_w
    have hΔ_eq : Δ = K_max.card / 2 + w_er + X.card := by
      have hdiv : (K_max.card - 1) / 2 = K_max.card / 2 := by omega
      rw [hdiv] at hperm_w; dsimp only [Δ, w_er, Ks_er]; linarith only [hperm_w]
    have hsum_e : e_const = (D - b_max) / 2 + e_er := by
      simpa [e_const, e_er, b_max, Ks_er, List.map_cons, List.sum_cons] using
        (((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq)
    have he_ge : e_er ≤ e_const := by omega
    have hb_ub : b_max + 2 * (e_const - e_er) ≤ D :=
      brA_bmax_add_two_sub_le_D (by have := hKm_c.hb_le; omega) hKm_c.hb_par hsum_e
    have herr_br_bud : 2 * err_br + 5 ≤ 2 * (K_max.card / 2) + b_max := by
      have hCbr_sub_big : C_br_pos ⊆ C_big :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
      have hIu1_spec : ∀ h ∈ C_br_pos,
          ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
          ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
            1 ≤ countGe (m.drop (d - x)) h ∧
            layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh => by
        have hf := Finset.mem_filter.mp (hCbig_eq ▸ hCbr_sub_big hh)
        obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
          chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
            hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
        have hu1 : u = 1 := by
          by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
        have hv_eq : v = h := by omega
        subst u v
        rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2, x, hxS, hpx, hcv, hWh_le⟩
      obtain ⟨x_m, _, hpx_m, hprops_m, hbud_m⟩ :=
        chit_Iu1_vertex_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
          hCbr_sub hCbr_ne hIu1_spec
      have hF_val := isValidFam_shiftFam hn hm d S 0
      have ha_m : IsValidSeq (n.drop x_m) := (hF_val _ hpx_m).1
      have hb_m : IsValidSeq (m.drop (d - x_m)) := (hF_val _ hpx_m).2
      have ha_pos_m : 1 ≤ (n.drop x_m).length := isValidSeq_length_pos ha_m
      have h2_ub : 2 * err_br ≤ ∑ h ∈ C_br_pos, countGe (m.drop (d - x_m)) h := by
        dsimp only [err_br]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h hh => ?_
        obtain ⟨hcb_pos, hWh_le, hcb_bud⟩ := hprops_m h hh
        have hhI := Finset.mem_Icc.mp (hCbr_sub hh)
        have hcb_le_card : countGe (m.drop (d - x_m)) h ≤ K_max.card := by
          have h4 : 4 * countGe (m.drop (d - x_m)) h ≤ (h + 1) * countGe (m.drop (d - x_m)) h :=
            Nat.mul_le_mul_right _ (by omega)
          change (h + 1) * countGe (m.drop (d - x_m)) h ≤ K_max.card + b_max at hcb_bud
          have := oddDegDComp_two_mul_w_ge_D hKm_c; omega
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h) hnd hdisj hcomp hKm
          (hUdeg h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_m hb_m (hG _ hpx_m) hcb_pos hcb_le_card
        change (n.drop x_m).length ≤ Δ + (Us h).card - (countGe (m.drop (d - x_m)) h - 1) / 2 at hfrac
        exact frac_err_mul2_le' ha_pos_m hcb_pos hWh_le hfrac
      set h₁ := C_br_pos.min' hCbr_ne
      have hh₁_mem : h₁ ∈ C_br_pos := Finset.min'_mem C_br_pos hCbr_ne
      have hh₁_I := Finset.mem_Icc.mp (hCbr_sub hh₁_mem)
      have hh₁_gt : Δ + (Us h₁).card < layerW F h₁ := (Finset.mem_filter.mp hh₁_mem).2
      have hcb1_ge2 : 2 ≤ countGe (m.drop (d - x_m)) h₁ := by
        have hp1 := hprops_m h₁ hh₁_mem
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h₁) hnd hdisj hcomp hKm
          (hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_m hb_m (hG _ hpx_m) hp1.1
          (by
            have h4 : 4 * countGe (m.drop (d - x_m)) h₁ ≤ (h₁ + 1) * countGe (m.drop (d - x_m)) h₁ :=
              Nat.mul_le_mul_right _ (by omega)
            have hb1 := hp1.2.2; change (h₁ + 1) * _ ≤ K_max.card + b_max at hb1
            have := oddDegDComp_two_mul_w_ge_D hKm_c; omega)
        change (n.drop x_m).length ≤ Δ + (Us h₁).card - (countGe (m.drop (d - x_m)) h₁ - 1) / 2 at hfrac
        exact frac_cb_ge2' hh₁_gt hp1.1 hp1.2.1 hfrac
      have h6 : 6 ≤ h₁ * countGe (m.drop (d - x_m)) h₁ :=
        le_trans (by omega : 6 ≤ 3 * 2) (Nat.mul_le_mul hh₁_I.1 hcb1_ge2)
      change h₁ * countGe (m.drop (d - x_m)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_m)) h ≤
        K_max.card + b_max at hbud_m
      linarith only [h6, h2_ub, hbud_m, hKm_card]
    have hleft_of_slack : K_max.card / 2 + 1 ≤ slack + δ_lo + un_big →
        ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + slack ∧
          ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err := fun hsl => by
      refine ⟨err_br - (δ_lo + un_big), ?_, bal_to_ub0 hbal⟩
      by_contra hgt; push Not at hgt
      have herr' : 2 * err_br + 3 ≤ 2 * (slack + δ_lo + un_big) + b_max := by
        linarith only [herr_br_bud, hsl]
      exact brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr' (by omega)
    have heer : 2 * W - 1 ≤ e_er := brA_ks_er_ebudget_ge_two_W_sub_one hD hW2 hKm hWtop_2e
    have h2_gt_Δ : Δ < layerW F 2 := by dsimp only [F, Δ] at h2_trap ⊢; omega
    have hnot_er : e_er + 1 ≤
        (∑ h ∈ (Finset.Icc 1 D).filter (fun h => layerW F h < Δ),
          (layerW F h - (Δ_er + layerW (shiftFam n m (d + Δ_er)
            (finsetAdd S (achievableSet Ks_er X)) 0) h))) + W :=
      Nat.succ_le_of_lt (Nat.not_le.mp hnot_close_er)
    have hJ_sub := (brA_Jlt_not_close_er_lb hD hn hm hS hmem hnd hcomp hKm hK_mem hKs₁_sub hs_gt
      hW2r_lt hW1_eq h2_gt_Δ hW2 hWtop_2e hnot_close_er).2.1
    change (Finset.Icc 1 D).filter (fun h => layerW F h < Δ) ⊆ Finset.Icc 3 D at hJ_sub
    by_cases hgt_t : Δ_er < b_top.length
    · have hca2_wm : countGe a_top 2 ≤ K_max.card / 2 :=
        brA_gt_er_ca2_le_wmax hn hm hS hmem hnd hcomp hKm hW2_val h2_trap hgt_t
      have hAB_ub := brA_AB_err_sum_le_of_gt_er hD hn hm hS hmem haD hb2 hnd hcomp hKm
        hJ_sub hWh_A hWh_B hgt_t
      have hAB_W : (∑ h ∈ ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C,
          (layerW F h - (Δ_er + layerW (shiftFam n m (d + Δ_er)
            (finsetAdd S (achievableSet Ks_er X)) 0) h))) + 1 ≤ W :=
        le_trans (Nat.add_le_add_right hAB_ub 1) (cb2_sub2_add1_le_W hW2 hcaD_pos hWtop_ge)
      have hex_st := (brA_exists_C_small_pos_of_AB_ub heer hCbig_eq hAB_W hnot_er).2.2
      rcases brA_C_bound_of_C_small_pos hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
          hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond hex_st with
        ⟨E_err, hec, hC_sum⟩ | ⟨v_st, hv_sdiff, hv_gt_Δ, _⟩
      · exact Or.inl ⟨E_err, by omega, hC_sum⟩
      · left; refine hleft_of_slack ?_
        have hv_I3 : v_st ∈ Finset.Icc 3 D := by
          have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hv_sdiff).1
          exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
        have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
        have heer_le_wer : e_er ≤ w_er := (brA_e_er_lb hD hW2 hcomp hKm hWtop_2e).2
        have hv_notB : v_st ∉ B := fun hvB => by
          have hWB := hWh_B v_st hvB
          have hca_v : countGe a_top (v_st - 1) ≤ K_max.card / 2 :=
            le_trans (ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hv_I3).1; omega)) hca2_wm
          have hcb2_wer : countGe b_top 2 ≤ w_er := by omega
          have h0x := Nat.zero_le X.card
          have : layerW F v_st ≤ K_max.card / 2 + w_er + X.card := by
            have h1 : countGe a_top (v_st - 1) + countGe b_top 2 - 1 ≤
                countGe a_top (v_st - 1) + countGe b_top 2 := Nat.sub_le _ _
            change layerW F v_st ≤ countGe a_top (v_st - 1) + countGe b_top 2 - 1 at hWB
            linarith only [hWB, h1, hca_v, hcb2_wer, h0x]
          rw [← hΔ_eq] at this; omega
        have hcA_pos : 1 ≤ D - 2 - B.card - C.card := by
          have hsub : insert v_st (B ∪ C) ⊆ Finset.Icc 3 D :=
            Finset.insert_subset_iff.mpr ⟨hv_I3, Finset.union_subset hB_sub hC_sub⟩
          have hv_notBC : v_st ∉ B ∪ C := fun h => (Finset.mem_union.mp h).elim hv_notB hv_notC
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_notBC, Finset.card_union_of_disjoint hBC_disj,
              Nat.card_Icc] at hc
          omega
        obtain ⟨h_st, hh_st_sdiff, herr_st_pos⟩ := hex_st
        have hh_st_C : h_st ∈ C := (Finset.mem_sdiff.mp hh_st_sdiff).1
        have hh_st_le_Δ : layerW F h_st ≤ Δ := by
          by_contra hgt
          exact (Finset.mem_sdiff.mp hh_st_sdiff).2 (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hh_st_C, not_le.mp hgt⟩)
        obtain ⟨_, _, _, u_st, _, hu2, _, _, _, _, _, _, _, hWh_ca, _⟩ :=
          brA_C_small_err_er_props hD hn hm hS hmem haD hb2 hnd hcomp hKm hforb
            (hC_sub hh_st_C) (hChit_cond h_st hh_st_C) hh_st_le_Δ herr_st_pos
        have hδ_lb : w_er + X.card + 1 ≤ δ_lo := by
          have hca_u : countGe a_top u_st ≤ K_max.card / 2 :=
            le_trans (ns_countGe_antitone a_top hu2) hca2_wm
          have h1 : w_er + X.card + 1 ≤ Δ - layerW F h_st := by
            change layerW F h_st ≤ countGe a_top u_st - 1 at hWh_ca
            have hpos_ca : 1 ≤ countGe a_top u_st := by
              have hcaD := hcaD_pos
              have hu_le_D : u_st ≤ D := by
                have := (Finset.mem_Icc.mp (hC_sub hh_st_C)).2; omega
              exact le_trans hcaD (ns_countGe_antitone a_top hu_le_D)
            rw [hΔ_eq]; omega
          exact le_trans h1 (Finset.single_le_sum (f := fun h => Δ - layerW F h)
            (fun _ _ => Nat.zero_le _) hh_st_sdiff)
        have hK2_le_wer : K₂.card / 2 ≤ w_er := by
          have hK2_c := hcomp K₂ (List.mem_of_mem_erase hK₂_mem)
          have h1 : K₂.card / 2 = (K₂.card - 1) / 2 := by
            have := oddDegDComp_card_eq hK2_c; omega
          rw [h1]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨K₂, hK₂_mem, rfl⟩)
        have hwer_pos : 1 ≤ w_er := by
          have := oddDegDComp_two_mul_w_ge_D (hcomp K₂ (List.mem_of_mem_erase hK₂_mem)); omega
        have ht_2wer : b_top.length ≤ 2 * w_er - 1 := by
          have h1 : b_top.length ≤ layerW F D := ht_le_WD
          have h2 : layerW F D ≤ w_er + K₂.card / 2 - 1 := hWD_le_Kmax
          have h3 : w_er + K₂.card / 2 - 1 ≤ 2 * w_er - 1 :=
            Nat.sub_le_sub_right (by linarith only [hK2_le_wer]) 1
          exact le_trans h1 (le_trans h2 h3)
        have hsl_part : (D - 2 - B.card - C.card) * (K_max.card / 2 + w_er + X.card - (b_top.length - 1)) ≤ slack := by
          rw [← hΔ_eq]; dsimp only [slack]; omega
        have h0u := Nat.zero_le un_big
        have hmain := slack_from_gt_er hδ_lb ht_2wer hwer_pos hcA_pos hsl_part
        linarith only [hmain, h0u]
    · push Not at hgt_t
      by_cases hsl_cases : 1 ≤ D - 2 - B.card - C.card ∨ 2 ≤ B.card
      · left; refine hleft_of_slack ?_
        have hcb2_le_t : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
        have hwm_t : K_max.card / 2 + 1 ≤ Δ - (b_top.length - 1) := by
          have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2
          rw [hΔ_eq]; dsimp only [Δ_er] at hgt_t; omega
        have hwm_b : K_max.card / 2 + 1 ≤ Δ - (countGe b_top 2 - 1) := by
          have hcb2_pos : 1 ≤ countGe b_top 2 :=
            Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe
              (isValidFam_shiftFam hn hm d S 0 _ hmem).2.2.2
              (isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) 2).mp (le_of_eq hb2.symm))
          rw [hΔ_eq]; dsimp only [Δ_er] at hgt_t; omega
        rcases hsl_cases with hcA | hcB
        · have h1 := le_trans hwm_t (Nat.le_mul_of_pos_left _ hcA)
          dsimp only [slack]; omega
        · have h1 := le_trans hwm_b (Nat.le_mul_of_pos_left _ (show 1 ≤ B.card - 1 by omega))
          dsimp only [slack]; omega
      · push Not at hsl_cases
        have hBC_card : (B ∪ C).card = (Finset.Icc 3 D).card := by
          have hsub : B ∪ C ⊆ Finset.Icc 3 D := Finset.union_subset hB_sub hC_sub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at hle ⊢
          omega
        have hBC_eq : B ∪ C = Finset.Icc 3 D :=
          Finset.eq_of_subset_of_card_le (Finset.union_subset hB_sub hC_sub) (by omega)
        have hJC_sub_B : ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C ⊆ B ∩ Finset.Icc 3 D :=
          fun h hh => by
            rcases Finset.mem_sdiff.mp hh with ⟨hhJ, hhC⟩
            have hhI3 := hJ_sub hhJ
            have hhBC : h ∈ B ∪ C := hBC_eq.symm ▸ hhI3
            exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hhBC).resolve_right hhC, hhI3⟩
        have hAB_B := (brA_Jlt_AB_err_ub hD hn hm hS hmem haD hb2 hnd hcomp hKm (X := X) hWh_A hWh_B).2
        set err_er := fun h => layerW F h - (Δ_er + layerW (shiftFam n m (d + Δ_er)
          (finsetAdd S (achievableSet Ks_er X)) 0) h)
        have hsum_AB : (∑ h ∈ ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C, err_er h) + 1 ≤ W := by
          have h1 : ∑ h ∈ ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C, err_er h ≤
              ∑ h ∈ B ∩ Finset.Icc 3 D, err_er h := Finset.sum_le_sum_of_subset hJC_sub_B
          have h2 : ∑ h ∈ B ∩ Finset.Icc 3 D, err_er h ≤
              ∑ _h ∈ B ∩ Finset.Icc 3 D, (countGe b_top 2 - 1) :=
            Finset.sum_le_sum fun h hh => (hAB_B h hh).1
          rw [Finset.sum_const, smul_eq_mul] at h2
          have hcard_le1 : (B ∩ Finset.Icc 3 D).card ≤ 1 :=
            le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
          have hmul_le : (B ∩ Finset.Icc 3 D).card * (countGe b_top 2 - 1) ≤ countGe b_top 2 - 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1'
            · rw [h0, zero_mul]; exact Nat.zero_le _
            · rw [h1', one_mul]
          have hcb_W := cb2_sub1_add1_le_W hW2 hcaD_pos hWtop_ge
          linarith only [h1, h2, hmul_le, hcb_W]
        have hex_st := (brA_exists_C_small_pos_of_AB_ub heer hCbig_eq hsum_AB hnot_er).2.2
        rcases brA_C_bound_of_C_small_pos hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
            hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond hex_st with
          ⟨E_err, hec, hC_sum⟩ | ⟨v_st, hv_sdiff, _, E_err, hec, hC_sum⟩
        · exact Or.inl ⟨E_err, by omega, hC_sum⟩
        · right
          have hv_I3 : v_st ∈ Finset.Icc 3 D := by
            have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hv_sdiff).1
            exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
          have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
          have hv_B : v_st ∈ B := (Finset.mem_union.mp (hBC_eq.symm ▸ hv_I3)).resolve_right hv_notC
          have hB_eq : B = {v_st} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv_B, fun y hy => by
            have hcard1 : B.card ≤ 1 := by omega
            exact Finset.card_le_one.mp hcard1 y hy v_st hv_B⟩
          exact ⟨v_st, hB_eq, hv_sdiff, E_err, hec, hC_sum⟩
end Erdos561
end Mod315
section Mod316
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma brA_driver_sum_1D_Csat {D : ℕ} (hD : 5 ≤ D)
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ}
    (_ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    {B C C_sat : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCsat_C : C_sat ⊆ C)
    (hCsat_I : C_sat ⊆ Finset.Icc 3 (D - 1)) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      (if B = ∅ then 0 else countGe a_top 2 - countGe a_top D) +
      (D - B.card - C.card) * (b_top.length - 1) +
      B.card * (countGe b_top 2 - 1) +
      ∑ h ∈ C, layerW F h := by
  set A := Finset.Icc 2 D \ (B ∪ C)
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hBC_sub2 : B ∪ C ⊆ Finset.Icc 2 D := fun h hh => by
    have hI3 := (Finset.union_subset hB_sub hC_sub) hh
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI3).1; omega, (Finset.mem_Icc.mp hI3).2⟩
  have hcard_A : A.card + B.card + C.card = D - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hBC_sub2
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1
    dsimp only [A]; omega
  have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
  have h1_not : 1 ∉ Finset.Icc 2 D := by simp
  have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
      (∑ h ∈ A, layerW F h) + (∑ h ∈ B, layerW F h) + ∑ h ∈ C, layerW F h := by
    rw [← Finset.sum_sdiff hBC_sub2, Finset.sum_union hBC_disj, add_assoc]
  have hsum_A : ∑ h ∈ A, layerW F h ≤ (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
    calc ∑ h ∈ A, layerW F h
        ≤ ∑ h ∈ A, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
            have := hWh_A h hh; omega
      _ = (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_B : ∑ h ∈ B, layerW F h ≤ (∑ h ∈ B, countGe a_top (h - 1)) + B.card * (countGe b_top 2 - 1) := by
    calc ∑ h ∈ B, layerW F h
        ≤ ∑ h ∈ B, (countGe a_top (h - 1) + (countGe b_top 2 - 1)) := Finset.sum_le_sum fun h hh => by
            have := hWh_B h hh; omega
      _ = (∑ h ∈ B, countGe a_top (h - 1)) + B.card * (countGe b_top 2 - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hCsat_sub2 : C_sat ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hCsat_I hh); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have htele := antitone_ABC_sum_le (by omega : 3 ≤ D) (fun h => countGe a_top h)
    (fun u v _ huv _ => ns_countGe_antitone a_top huv) hB_sub hC_sub hBC_disj
  have hsplit_sat : (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      (∑ h ∈ C_sat, countGe a_top h) = ∑ h ∈ Finset.Icc 2 D, countGe a_top h :=
    Finset.sum_sdiff hCsat_sub2
  have hsat_le_C : ∑ h ∈ C_sat, countGe a_top h ≤ ∑ h ∈ C, countGe a_top h :=
    Finset.sum_le_sum_of_subset hCsat_C
  have hca_bound : (∑ h ∈ A, countGe a_top h) + (∑ h ∈ B, countGe a_top (h - 1)) ≤
      (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      (if B = ∅ then 0 else countGe a_top 2 - countGe a_top D) := by
    dsimp only [A] at htele ⊢
    linarith only [htele, hsplit_sat, hsat_le_C]
  have hmul_t : (D - B.card - C.card) * (b_top.length - 1) =
      (b_top.length - 1) + A.card * (b_top.length - 1) := by
    have : D - B.card - C.card = 1 + A.card := by omega
    rw [this, Nat.add_mul, one_mul]
  have hst : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) := by omega
  rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hst, hsplit_2D]
  linarith only [hsum_A, hsum_B, hca_bound, hmul_t]
lemma brA_driver_sum_1D_Bsing {D v_st : ℕ} (hD : 5 ≤ D)
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ}
    (hb_v : IsValidSeq b_top)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    {B C C_sat : Finset ℕ} (hBeq : B = {v_st})
    (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCsat_ins : C_sat ⊆ insert v_st C) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      countGe a_top 2 +
      (D - 1 - C.card) * (b_top.length - 1) +
      (countGe b_top 2 - 1) +
      ∑ h ∈ C, layerW F h := by
  set A := Finset.Icc 2 D \ (B ∪ C)
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hBC_sub2 : B ∪ C ⊆ Finset.Icc 2 D := fun h hh => by
    have hI3 := (Finset.union_subset hB_sub hC_sub) hh
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI3).1; omega, (Finset.mem_Icc.mp hI3).2⟩
  have hB_card : B.card = 1 := by rw [hBeq, Finset.card_singleton]
  have hcard_A : A.card + 1 + C.card = D - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hBC_sub2
    rw [Finset.card_union_of_disjoint hBC_disj, hB_card, Nat.card_Icc] at h1
    dsimp only [A]; omega
  have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
  have h1_not : 1 ∉ Finset.Icc 2 D := by simp
  have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
      (∑ h ∈ A, layerW F h) + (∑ h ∈ B, layerW F h) + ∑ h ∈ C, layerW F h := by
    rw [← Finset.sum_sdiff hBC_sub2, Finset.sum_union hBC_disj, add_assoc]
  have hsum_A : ∑ h ∈ A, layerW F h ≤ (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
    calc ∑ h ∈ A, layerW F h
        ≤ ∑ h ∈ A, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
            have := hWh_A h hh; omega
      _ = (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hv_mem : v_st ∈ B := hBeq ▸ Finset.mem_singleton_self v_st
  have hv_ge3 := (Finset.mem_Icc.mp (hB_sub hv_mem)).1
  have hsum_B : ∑ h ∈ B, layerW F h ≤ countGe a_top 2 + (countGe b_top 2 - 1) := by
    rw [hBeq, Finset.sum_singleton]
    have h1 := hWh_B v_st hv_mem
    have h2 : countGe a_top (v_st - 1) ≤ countGe a_top 2 := ns_countGe_antitone a_top (by omega)
    omega
  have hA_sub_sat : A ⊆ Finset.Icc 2 D \ C_sat := fun h hh => by
    rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotBC⟩
    refine Finset.mem_sdiff.mpr ⟨hhI, fun hsat => hnotBC ?_⟩
    rw [hBeq]
    rcases Finset.mem_insert.mp (hCsat_ins hsat) with rfl | hhC
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ hhC
  have hca_A : ∑ h ∈ A, countGe a_top h ≤ ∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h :=
    Finset.sum_le_sum_of_subset hA_sub_sat
  have hmul_t : (D - 1 - C.card) * (b_top.length - 1) =
      (b_top.length - 1) + A.card * (b_top.length - 1) := by
    have : D - 1 - C.card = 1 + A.card := by omega
    rw [this, Nat.add_mul, one_mul]
  have hst : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) := by omega
  rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hst, hsplit_2D]
  linarith only [hsum_A, hsum_B, hca_A, hmul_t]
lemma brA_driver_eq_cap_close {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (_hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {K_max K₂ K_star : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (ht_lt_Δ : b_top.length < (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hG_lb0 : D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {B C C_big : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C),
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hnot_close_er : ¬ (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m
              (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum))
    {W_red t_need : ℕ} (htneed_pos : 1 ≤ t_need)
    (hWt_eq : (b_top.length - 1) + (W_red - (t_need - 1)) =
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {Us_unc Us_c V_unc : ℕ → Finset (Fin N)}
    (hUdeg_unc : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_unc v)).degree w ≤ v - 1)
    (_hUc_top : Us_c D = ∅)
    (hUc_mono : ∀ v ∈ Finset.Icc 2 (D - 1), Us_c (v + 1) ⊆ Us_c v)
    (hUc_leM_all : ∀ v ∈ Finset.Icc 2 D, (Us_c v).card ≤ t_need - 1)
    (hUc_deg : ∀ h ∈ Finset.Icc 2 D,
      (Us_c h).card = t_need - 1 ∨
      ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1)
    (hU2_eq : (Us_c 2).card = t_need - 1)
    (hUB_e' : 2 * (t_need - 1) + (∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hVunc_anti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → V_unc v ⊆ V_unc u)
    (hVunc_deg : ∀ v ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) ((Us_c 2) ∪ V_unc v)).degree w ≤ v - 1)
    (hVunc_bd : ∀ C_sat ⊆ Finset.Icc 3 (D - 1),
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (∑ h ∈ C_sat, (V_unc h).card) ≤
      2 * W_red + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set U := Us_c 2
  set H₂ := deleteVertsEdges H U
  set S_Us := ∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hcb2_pos : 1 ≤ countGe b_top 2 := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨List.getElem_mem (isValidSeq_length_pos hb_v), by simp [hb2]⟩)
  have hW_cb2 : W + (countGe b_top 2 - 1) ≤ 2 * W - 1 := by
    have h1 := Nat.add_le_add_right hcaD_pos (countGe b_top 2 - 1)
    have h2 := (Nat.add_sub_assoc hcb2_pos (countGe a_top D)).symm
    exact Nat.le_sub_one_of_lt (by linarith only [h1, h2, hWtop_ge])
  have hW_le_2W1 : W ≤ 2 * W - 1 := le_trans (Nat.le_add_right W _) hW_cb2
  have hLF : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := hLF_sum
  have hG_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb0
  have hUB_e : 2 * (t_need - 1) + S_Us + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := hUB_e'
  have hUc_sub : ∀ u v, 2 ≤ u → u ≤ v → v ≤ D → Us_c v ⊆ Us_c u := fun u v hu huv hv => by
    have hstep : ∀ k, u + k ≤ D → Us_c (u + k) ⊆ Us_c u := by
      intro k; induction k with
      | zero => intro _; exact Finset.Subset.rfl
      | succ k ih =>
        intro hk
        exact Finset.Subset.trans (hUc_mono (u + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (ih (by omega))
    have := hstep (v - u) (by omega)
    rwa [show u + (v - u) = v by omega] at this
  let Us_eff : ℕ → Finset (Fin N) := fun v =>
    if v ≤ 2 then Us_unc 2 else if (Us_c v).card < t_need - 1 then Us_c v else U ∪ V_unc v
  have hUdeg_eff : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges H (Us_eff v)).degree w ≤ v - 1 := fun v hv w => by
    have hvI := Finset.mem_Icc.mp hv
    by_cases hv2 : v = 2
    · subst hv2
      have hUv : Us_eff 2 = Us_unc 2 := by dsimp only [Us_eff]; exact if_pos le_rfl
      exact hUv ▸ hUdeg_unc 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) w
    · by_cases hltM : (Us_c v).card < t_need - 1
      · have hUv : Us_eff v = Us_c v := by
          dsimp only [Us_eff]; rw [if_neg (by omega), if_pos hltM]
        rcases hUc_deg v hv with hEq | hdegv
        · omega
        · exact hUv ▸ hdegv w
      · have hUv : Us_eff v = U ∪ V_unc v := by
          dsimp only [Us_eff]; rw [if_neg (by omega), if_neg hltM]
        exact hUv ▸ hVunc_deg v (Finset.mem_Icc.mpr ⟨by omega, hvI.2⟩) w
  have hUanti_eff : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us_eff v ⊆ Us_eff u :=
    fun u v hu huv hv => by
      have hv2 : ¬ v ≤ 2 := by omega
      have hu2 : ¬ u ≤ 2 := by omega
      dsimp only [Us_eff]
      rw [if_neg hv2, if_neg hu2]
      have hsub_uv : Us_c v ⊆ Us_c u := hUc_sub u v (by omega) huv (by omega)
      by_cases hlt_u : (Us_c u).card < t_need - 1
      · have hlt_v : (Us_c v).card < t_need - 1 := lt_of_le_of_lt (Finset.card_le_card hsub_uv) hlt_u
        rw [if_pos hlt_v, if_pos hlt_u]; exact hsub_uv
      · rw [if_neg hlt_u]
        by_cases hlt_v : (Us_c v).card < t_need - 1
        · rw [if_pos hlt_v]
          exact Finset.Subset.trans (hUc_sub 2 v le_rfl (by omega) (by omega)) Finset.subset_union_left
        · rw [if_neg hlt_v]
          exact Finset.union_subset_union Finset.Subset.rfl (hVunc_anti u v hu huv hv)
  have hBC_card_le : B.card + C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub hC_sub)
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have h2Wred : 2 * W_red = 2 * (t_need - 1) + 2 * (Δ - (b_top.length - 1)) := by
    omega
  rcases brA_unified_C_bound_of_not_close_er hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg_eff hUanti_eff hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD hK_mem hKs₁_sub hs_gt hW2r_lt
      hWtop_2e hW1_eq hW2_val h2_trap hca2_Δ hcaD_pos hWtop_ge hB_sub hC_sub hBC_disj
      hWh_A hWh_B hCbig_eq hCbig_sub hChit_cond hnot_close_er with
    ⟨E_err, hsl_ec, hC_sum⟩ | ⟨v_st, hBeq, hv_sdiff, E_err, hec, hC_sum⟩
  · set C_sat := C_big.filter (fun h => ¬ (Us_c h).card < t_need - 1)
    have hCsat_I : C_sat ⊆ Finset.Icc 3 (D - 1) := (Finset.filter_subset _ _).trans hCbig_sub
    have hCsat_C : C_sat ⊆ C := (Finset.filter_subset _ _).trans (hCbig_eq ▸ Finset.filter_subset _ _)
    have hUs_sum : ∑ h ∈ C_big, (Us_eff h).card ≤ S_Us + ∑ h ∈ C_sat, (V_unc h).card := by
      have hpt : ∀ h ∈ C_big, (Us_eff h).card ≤
          (Us_c h).card + (if h ∈ C_sat then (V_unc h).card else 0) := fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCbig_sub hh)
        dsimp only [Us_eff]; rw [if_neg (by omega)]
        by_cases hltM : (Us_c h).card < t_need - 1
        · rw [if_pos hltM]; simp only [C_sat, Finset.mem_filter, hltM, not_true_eq_false, and_false, ↓reduceIte, add_zero]; exact le_rfl
        · rw [if_neg hltM, if_pos (Finset.mem_filter.mpr ⟨hh, hltM⟩)]
          have hEqM : (Us_c h).card = t_need - 1 := by
            have := hUc_leM_all h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
          exact le_trans (Finset.card_union_le U (V_unc h)) (by rw [show U = Us_c 2 from rfl, hU2_eq, hEqM])
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
          show C_big.filter (· ∈ C_sat) = C_sat by ext h; simp only [Finset.mem_filter, C_sat]; tauto] at h1
      have h2 : ∑ h ∈ C_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCbig_sub
      linarith only [h1, h2]
    have hsum1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
        a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (if B = ∅ then 0 else countGe a_top 2 - countGe a_top D) +
        (D - B.card - C.card) * (b_top.length - 1) + B.card * (countGe b_top 2 - 1) +
        ∑ h ∈ C, layerW F h :=
      brA_driver_sum_1D_Csat hD ha_v hb_v hW1_eq hB_sub hC_sub hBC_disj hWh_A hWh_B hCsat_C hCsat_I
    have hvbd : a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (∑ h ∈ C_sat, (V_unc h).card) ≤ 2 * W_red + H₂.edgeSet.ncard := hVunc_bd C_sat hCsat_I
    have hsl_ec' : 2 * W - 1 + E_err ≤ e_const + ((D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
        (B.card - 1) * (Δ - (countGe b_top 2 - 1))) := hsl_ec
    have hC_sum' : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + E_err := hC_sum
    by_cases hB0 : B = ∅
    · subst hB0
      simp only [Finset.card_empty, Nat.sub_zero, Nat.zero_sub, zero_mul, add_zero, zero_add, ↓reduceIte]
        at hsum1D hsl_ec' hBC_card_le
      have hmul_id : (D - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
          (D - 2 - C.card) * (Δ - (b_top.length - 1)) = (D - C.card) * Δ := by
        have hs : D - C.card = 2 + (D - 2 - C.card) := by omega
        have htΔ : (b_top.length - 1) + (Δ - (b_top.length - 1)) = Δ := by
          omega
        calc (D - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) + (D - 2 - C.card) * (Δ - (b_top.length - 1))
            = (2 + (D - 2 - C.card)) * ((b_top.length - 1) + (Δ - (b_top.length - 1))) := by rw [hs]; ring
          _ = (D - C.card) * Δ := by rw [← hs, htΔ]
      have hDC_eq : (D - C.card) * Δ + C.card * Δ = D * Δ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hW_sl : W + E_err ≤ e_const + (D - 2 - C.card) * (Δ - (b_top.length - 1)) := by
        linarith only [hW_le_2W1, hsl_ec']
      linarith only [hLF, hsum1D, hC_sum', hUs_sum, hvbd, hUB_e, h2Wred, hmul_id, hDC_eq, hW_sl, hG_lb]
    · rw [if_neg hB0] at hsum1D
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0)
      have hca_sub_Δ : countGe a_top 2 - countGe a_top D ≤ Δ :=
        le_trans (Nat.sub_le _ _) hca2_Δ
      have hcb2_Δ : countGe b_top 2 - 1 ≤ Δ := by
        have h1 : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
        omega
      have hmul_id : (D - B.card - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
          (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) = (D - B.card - C.card) * Δ := by
        have hs : D - B.card - C.card = 2 + (D - 2 - B.card - C.card) := by omega
        have htΔ : (b_top.length - 1) + (Δ - (b_top.length - 1)) = Δ := by
          omega
        calc (D - B.card - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
            (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1))
            = (2 + (D - 2 - B.card - C.card)) * ((b_top.length - 1) + (Δ - (b_top.length - 1))) := by rw [hs]; ring
          _ = (D - B.card - C.card) * Δ := by rw [← hs, htΔ]
      have hB_id : (B.card - 1) * (countGe b_top 2 - 1) + (B.card - 1) * (Δ - (countGe b_top 2 - 1)) =
          (B.card - 1) * Δ := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hcb2_Δ]
      have hB_split : B.card * (countGe b_top 2 - 1) =
          (countGe b_top 2 - 1) + (B.card - 1) * (countGe b_top 2 - 1) := by
        conv_lhs => rw [show B.card = 1 + (B.card - 1) by omega, Nat.add_mul, one_mul]
      have hDC_eq : (D - B.card - C.card) * Δ + Δ + (B.card - 1) * Δ + C.card * Δ = D * Δ := by
        calc (D - B.card - C.card) * Δ + Δ + (B.card - 1) * Δ + C.card * Δ
            = (D - B.card - C.card + 1 + (B.card - 1) + C.card) * Δ := by ring
          _ = D * Δ := by rw [show D - B.card - C.card + 1 + (B.card - 1) + C.card = D by omega]
      have hW_sl : W + (countGe b_top 2 - 1) + E_err ≤
          e_const + ((D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
            (B.card - 1) * (Δ - (countGe b_top 2 - 1))) := by
        linarith only [hW_cb2, hsl_ec']
      linarith only [hLF, hsum1D, hC_sum', hUs_sum, hvbd, hUB_e, h2Wred, hmul_id, hB_id, hB_split,
        hDC_eq, hW_sl, hca_sub_Δ, hG_lb]
  · set C_ext_big := insert v_st C_big
    have hv_I3 : v_st ∈ Finset.Icc 3 (D - 1) := (Finset.mem_sdiff.mp hv_sdiff).1
    have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
    have hv_nbig : v_st ∉ C_big := fun hb => hv_notC (Finset.mem_filter.mp (hCbig_eq ▸ hb)).1
    have hCext_sub : C_ext_big ⊆ Finset.Icc 3 (D - 1) :=
      Finset.insert_subset_iff.mpr ⟨hv_I3, hCbig_sub⟩
    set C_sat := C_ext_big.filter (fun h => ¬ (Us_c h).card < t_need - 1)
    have hCsat_I : C_sat ⊆ Finset.Icc 3 (D - 1) :=
      Finset.Subset.trans (Finset.filter_subset _ _) hCext_sub
    have hCsat_ins : C_sat ⊆ insert v_st C :=
      Finset.Subset.trans (Finset.filter_subset _ _)
        (Finset.insert_subset_insert v_st (hCbig_eq ▸ Finset.filter_subset _ _))
    have hUs_sum : (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card ≤
        S_Us + ∑ h ∈ C_sat, (V_unc h).card := by
      have hins_eq : (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card =
          ∑ h ∈ C_ext_big, (Us_eff h).card := by
        dsimp only [C_ext_big]; rw [Finset.sum_insert hv_nbig, add_comm]
      rw [hins_eq]
      have hpt : ∀ h ∈ C_ext_big, (Us_eff h).card ≤
          (Us_c h).card + (if h ∈ C_sat then (V_unc h).card else 0) := fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCext_sub hh)
        dsimp only [Us_eff]; rw [if_neg (by omega)]
        by_cases hltM : (Us_c h).card < t_need - 1
        · rw [if_pos hltM]; simp only [C_sat, Finset.mem_filter, hltM, not_true_eq_false, and_false, ↓reduceIte, add_zero]; exact le_rfl
        · have hhs : h ∈ C_sat := Finset.mem_filter.mpr ⟨hh, hltM⟩
          rw [if_neg hltM, if_pos hhs]
          have hEqM : (Us_c h).card = t_need - 1 := by
            have := hUc_leM_all h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
          have hUcard : U.card = (Us_c h).card := by rw [show U = Us_c 2 from rfl, hU2_eq, hEqM]
          exact le_trans (Finset.card_union_le U (V_unc h)) (by rw [hUcard])
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h1
      have h2 : ∑ h ∈ C_ext_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCext_sub
      have h3 : C_ext_big.filter (fun h => h ∈ C_sat) = C_sat := by
        ext h; simp only [Finset.mem_filter, C_sat]; tauto
      rw [h3] at h1; linarith only [h1, h2]
    have hsum1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
        a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        countGe a_top 2 +
        (D - 1 - C.card) * (b_top.length - 1) +
        (countGe b_top 2 - 1) +
        ∑ h ∈ C, layerW F h :=
      brA_driver_sum_1D_Bsing hD hb_v hW1_eq hBeq hB_sub hC_sub hBC_disj
        hWh_A hWh_B hCsat_ins
    have hvbd : a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (∑ h ∈ C_sat, (V_unc h).card) ≤ 2 * W_red + H₂.edgeSet.ncard :=
      hVunc_bd C_sat hCsat_I
    have hec' : 2 * W - 1 + E_err ≤ e_const := hec
    have hC_sum' : ∑ h ∈ C, layerW F h ≤
        C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card + E_err := hC_sum
    have hca2_Δ' : countGe a_top 2 ≤ Δ := hca2_Δ
    have hB_card : B.card = 1 := by rw [hBeq, Finset.card_singleton]
    have hmul_le : (D - 1 - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) ≤
        (D - 1 - C.card) * Δ := by
      have h2le : 2 ≤ D - 1 - C.card := by omega
      have h1 : 2 * (Δ - (b_top.length - 1)) ≤ (D - 1 - C.card) * (Δ - (b_top.length - 1)) :=
        Nat.mul_le_mul_right _ h2le
      have htΔ : (b_top.length - 1) + (Δ - (b_top.length - 1)) = Δ := by
        omega
      have h2 : (D - 1 - C.card) * (b_top.length - 1) + (D - 1 - C.card) * (Δ - (b_top.length - 1)) =
          (D - 1 - C.card) * Δ := by
        rw [← Nat.mul_add, htΔ]
      linarith only [h1, h2]
    have hDC_eq : (D - 1 - C.card) * Δ + Δ + C.card * Δ = D * Δ := by
      calc (D - 1 - C.card) * Δ + Δ + C.card * Δ
          = (D - 1 - C.card + 1 + C.card) * Δ := by ring
        _ = D * Δ := by rw [show D - 1 - C.card + 1 + C.card = D by omega]
    have hW_ec : W + (countGe b_top 2 - 1) + E_err ≤ e_const := by
      linarith only [hW_cb2, hec']
    linarith only [hLF, hsum1D, hC_sum', hUs_sum, hvbd, hUB_e, h2Wred, hmul_le, hDC_eq,
      hca2_Δ', hW_ec, hG_lb]
end Erdos561
end Mod316
section Mod317
open SimpleGraph
namespace Erdos561
open scoped Classical
lemma brA_vst_Us_sum_bound {N D v_st : ℕ} (hD : 5 ≤ D)
    {Us_c : ℕ → Finset (Fin N)} (hUc_top : Us_c D = ∅)
    (hUc_mono : ∀ v ∈ Finset.Icc 2 (D - 1), Us_c (v + 1) ⊆ Us_c v)
    {C C_big : Finset ℕ} (hCbig_sub_C : C_big ⊆ C) (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hv_sdiff : v_st ∈ Finset.Icc 3 (D - 1) \ C) :
    let S_Us := ∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card
    let S_C := (∑ h ∈ C_big, (Us_c h).card) + (Us_c v_st).card
    S_C ≤ S_Us ∧
    (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + 2 * S_C ≤ 2 * (Us_c 2).card + 2 * S_Us := by
  intro S_Us S_C
  have hv_I3 : v_st ∈ Finset.Icc 3 (D - 1) := (Finset.mem_sdiff.mp hv_sdiff).1
  have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
  have hv_nbig : v_st ∉ C_big := fun hb => hv_notC (hCbig_sub_C hb)
  have hSC_ins : S_C = ∑ h ∈ insert v_st C_big, (Us_c h).card := by
    dsimp only [S_C]; rw [Finset.sum_insert hv_nbig, add_comm]
  have hins_sub : insert v_st C_big ⊆ Finset.Icc 3 (D - 1) :=
    Finset.insert_subset_iff.mpr ⟨hv_I3, hCbig_sub⟩
  have hSC_le : S_C ≤ S_Us := by
    rw [hSC_ins]; exact Finset.sum_le_sum_of_subset hins_sub
  have hv_le_2 : (Us_c v_st).card ≤ (Us_c 2).card := by
    have hstep : ∀ k, 2 + k ≤ D → Us_c (2 + k) ⊆ Us_c 2 := by
      intro k; induction k with
      | zero => intro _; exact Finset.Subset.rfl
      | succ k ih =>
        intro hk
        exact (hUc_mono (2 + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (ih (by omega))
    have hvI := Finset.mem_Icc.mp hv_I3
    have hsub := hstep (v_st - 2) (by omega)
    rw [show 2 + (v_st - 2) = v_st by omega] at hsub
    exact Finset.card_le_card hsub
  have hsum_AC : (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + (∑ h ∈ C_big, (Us_c h).card) ≤
      (Us_c 2).card + S_Us := by
    have hdisj : Disjoint (Finset.Icc 2 D \ C) C_big :=
      Finset.disjoint_left.mpr fun h h1 h2 => (Finset.mem_sdiff.mp h1).2 (hCbig_sub_C h2)
    rw [← Finset.sum_union hdisj]
    have hsub_2D : (Finset.Icc 2 D \ C) ∪ C_big ⊆ Finset.Icc 2 D :=
      Finset.union_subset Finset.sdiff_subset (fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCbig_sub hh)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsum_2D : ∑ h ∈ Finset.Icc 2 D, (Us_c h).card = (Us_c 2).card + S_Us := by
      have hI1 : Finset.Icc 2 D = insert D (Finset.Icc 2 (D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 2 (D - 1) = insert 2 (Finset.Icc 3 (D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1, Finset.sum_insert (by simp; omega), hUc_top, Finset.card_empty, zero_add,
          hI2, Finset.sum_insert (by simp)]
    exact le_trans (Finset.sum_le_sum_of_subset hsub_2D) (le_of_eq hsum_2D)
  refine ⟨hSC_le, ?_⟩
  dsimp only [S_C] at hSC_le ⊢
  linarith only [hsum_AC, hSC_le, hv_le_2]
lemma brA_kr1_two_SC_close {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)}
    {a_top b_top : List ℕ} (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)}
    {W e_const w_tot Δ S_Us S_C E_err W_red W_out t_need k₁ k₂ eHR : ℕ}
    (_hW2 : 2 ≤ W) (hW_ec : 2 * W - 1 + E_err ≤ e_const)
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
    (hbd1' : 2 * a_top.length + (∑ h ∈ Finset.Icc 2 D \ C, countGe a_top h) + C.card ≤
      2 * W_red + 1 + 2 * eHR)
    (heH_use : 2 * k₂ + k₁ + S_Us + eHR ≤ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hD_C_t : (D - C.card) * (b_top.length - 1) + (D - C.card) * (W_red - (k₁ + k₂)) = (D - C.card) * Δ)
    (hD_C_Δ : (D - C.card) * Δ + C.card * Δ = D * Δ)
    {Us_c : ℕ → Finset (Fin N)}
    (hUc_deg : ∀ h ∈ Finset.Icc 2 D, ∀ v,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1)
    (hC_tot_SC : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (S_C + E_err))
    (h2SA_SC : (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + 2 * S_C ≤ 2 * U_B.card + 2 * S_Us) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set A_set := Finset.Icc 2 D \ C
  set E_A := ∑ h ∈ A_set, countGe a_top h
  set r := D - C.card
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_card_le : C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at h1; omega
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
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
  have hr_id : 2 * W_red + 2 * (r - 1) * (W_red - (k₁ + k₂)) =
      2 * r * (W_red - (k₁ + k₂)) + 2 * (k₁ + k₂) := by
    zify [hk_le_Wred, hr1]; ring
  have hEA_ub : E_A ≤ 2 * (r - 1) * (W_red - (k₁ + k₂)) + ∑ h ∈ A_set, (Us_c h).card := by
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
  have h2SA_SC' : (∑ h ∈ A_set, (Us_c h).card) + 2 * S_C ≤ 2 * k₂ + 2 * S_Us := by
    rw [hk₂_eq]; exact h2SA_SC
  have hbd1'' : 2 * a_top.length + E_A + C.card ≤ 2 * W_red + 1 + 2 * eHR := hbd1'
  have h2goal : 2 * (a_top.length + E_A + S_C + (W + E_err)) ≤
      2 * (r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR)) := by
    linarith only [hbd1'', hEA_ub, hr_id, hWE1, hC_pos, h2SA_SC']
  have hgoal : a_top.length + E_A + S_C + (W + E_err) ≤
      r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR) :=
    Nat.le_of_mul_le_mul_left h2goal (by positivity)
  have heH_use' : 2 * k₂ + k₁ + S_Us + eHR ≤ H.edgeSet.ncard := heH_use
  have hG_lb' : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb
  have hD_C_t' : r * (b_top.length - 1) + r * (W_red - (k₁ + k₂)) = r * Δ := hD_C_t
  have hD_C_Δ' : r * Δ + C.card * Δ = D * Δ := hD_C_Δ
  linarith only [hLF_sum, hsum_SC, hgoal, heH_use', hD_C_t', hD_C_Δ', hG_lb']
lemma brA_driver_lt_cap_Bne_close {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {K_max K₂ K_star : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (ht_lt_Δ : b_top.length < (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hG_lb0 : D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {B C C_big : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C) (hBne : B.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C),
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hnot_close_er : ¬ (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m
              (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum))
    {K_red : Finset (Finset (Fin N))}
    (hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd_Kred : ∀ K ∈ K_red, Odd K.card)
    {W_red t_need : ℕ} (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (htneed_le_t : t_need ≤ b_top.length)
    (hKred_card_le : K_red.card ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card - b_top.length)
    (hWt_eq : (b_top.length - 1) + (W_red - (t_need - 1)) =
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hred_of : ∀ U : Finset (Fin N), U.card ≤ t_need - 1 →
      ∃ R, (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R))
    {Us_unc Us_c : ℕ → Finset (Fin N)}
    (hUdeg_unc : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_unc v)).degree w ≤ v - 1)
    (hUc_top : Us_c D = ∅)
    (hUc_mono : ∀ v ∈ Finset.Icc 2 (D - 1), Us_c (v + 1) ⊆ Us_c v)
    (hUc_deg : ∀ h ∈ Finset.Icc 2 D,
      (Us_c h).card = t_need - 1 ∨
      ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1)
    (hU2_lt : (Us_c 2).card < t_need - 1)
    (hUB_e' : 2 * (Us_c 2).card + (∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hk1_le : (t_need - 1) - (Us_c 2).card ≤
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H (Us_c 2)
  set S_Us := ∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card
  set k₂ := (Us_c 2).card
  set k₁ := (t_need - 1) - k₂
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hcb2_pos : 1 ≤ countGe b_top 2 := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨List.getElem_mem ht_pos, by simp [hb2]⟩)
  have hW_cb2 : W + (countGe b_top 2 - 1) ≤ 2 * W - 1 := by
    have h1 := Nat.add_le_add_right hcaD_pos (countGe b_top 2 - 1)
    have h2 := (Nat.add_sub_assoc hcb2_pos (countGe a_top D)).symm
    exact Nat.le_sub_one_of_lt (by linarith only [h1, h2, hWtop_ge])
  have hUc_sub : ∀ u v, 2 ≤ u → u ≤ v → v ≤ D → Us_c v ⊆ Us_c u := fun u v hu huv hv => by
    have hstep : ∀ k, u + k ≤ D → Us_c (u + k) ⊆ Us_c u := by
      intro k; induction k with
      | zero => intro _; exact Finset.Subset.rfl
      | succ k ih =>
        intro hk
        exact (hUc_mono (u + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (ih (by omega))
    have := hstep (v - u) (by omega)
    rwa [show u + (v - u) = v by omega] at this
  let Us_eff : ℕ → Finset (Fin N) := fun v => if v ≤ 2 then Us_unc 2 else Us_c v
  have hUdeg_eff : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges H (Us_eff v)).degree w ≤ v - 1 := fun v hv w => by
    have hvI := Finset.mem_Icc.mp hv
    by_cases hv2 : v = 2
    · subst hv2
      have hUv : Us_eff 2 = Us_unc 2 := by dsimp only [Us_eff]; exact if_pos le_rfl
      exact hUv ▸ hUdeg_unc 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) w
    · have hUv : Us_eff v = Us_c v := by dsimp only [Us_eff]; exact if_neg (by omega)
      by_cases hvD : v = D
      · subst v
        have hdegD : (deleteVertsEdges H (Us_c D)).degree w ≤ D - 1 := by
          rw [hUc_top, deleteVertsEdges_empty]; exact hHdeg w
        exact hUv ▸ hdegD
      · have hltM : (Us_c v).card < t_need - 1 :=
          lt_of_le_of_lt (Finset.card_le_card (hUc_sub 2 v le_rfl hvI.1 hvI.2)) hU2_lt
        rcases hUc_deg v hv with hEq | hdegv
        · omega
        · exact hUv ▸ hdegv w
  have hUanti_eff : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us_eff v ⊆ Us_eff u :=
    fun u v hu huv hv => by
      dsimp only [Us_eff]; rw [if_neg (by omega), if_neg (by omega)]
      exact hUc_sub u v (by omega) huv (by omega)
  have hdeg1 : ∀ v, H₂.degree v ≤ 1 := by
    rcases hUc_deg 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) with hEq | hdegv
    · omega
    · exact hdegv
  obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
    peel_bdry_first_from_H2 H₂ hdeg1 (K_red.biUnion id) (k₁ := k₁) hk1_le
  set H_R := deleteVertsEdges H₂ U₁
  have hHR_deg : ∀ v : Fin N, H_R.degree v ≤ 1 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H₂ U₁)) (hdeg1 v)
  have hUc_card : (Us_c 2 ∪ U₁).card ≤ t_need - 1 := by
    have h1 := Finset.card_union_le (Us_c 2) U₁
    rw [hU₁_eq] at h1; dsimp only [k₁, k₂] at h1; omega
  obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (Us_c 2 ∪ U₁) hUc_card
  have hRsub' : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y :=
    fun x y hxy => (hRsub x y hxy).imp_right fun hadj => by
      dsimp only [H_R, H₂]; rwa [deleteVertsEdges_union]
  have hVred_card : (K_red.biUnion id).card = 2 * W_red + K_red.card := by
    rw [Finset.card_biUnion hdisj_Kred]; simp only [id_eq]
    have h1 : ∀ K ∈ K_red, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
      rcases hodd_Kred K hK with ⟨q, hq⟩; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.mul_sum, ← hWred_eq]
  have hbd22 : countGe a_top 2 + a_top.length + excessSum a_top ≤
      2 * W_red + K_red.card + H_R.edgeSet.ncard := by
    have h := (uncond_Vin_vertex_edge_bounds hdisj_Kred hodd_Kred hRsub' ha_v cA).2.2 hHR_deg
    rwa [hVred_card] at h
  have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a_top h = excessSum a_top := by
    have hsum_all := sum_countGe_eq_excessSum_add_len ha_v ha_le_D
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    rw [hIcc_split, Finset.sum_insert (by simp), ns_countGe_one_eq_length ha_v] at hsum_all
    omega
  have hsum1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + excessSum a_top + countGe a_top 2 +
      (D - B.card - C.card) * (b_top.length - 1) + B.card * (countGe b_top 2 - 1) +
      ∑ h ∈ C, layerW F h := by
    have h0 := brA_driver_sum_1D_Csat hD ha_v hb_v hW1_eq hB_sub hC_sub hBC_disj
      hWh_A hWh_B (Finset.empty_subset C) (Finset.empty_subset (Finset.Icc 3 (D - 1)))
    rw [Finset.sdiff_empty, hsum2D, if_neg (Finset.nonempty_iff_ne_empty.mp hBne)] at h0
    have hsub2 : countGe a_top 2 - countGe a_top D ≤ countGe a_top 2 := Nat.sub_le _ _
    linarith only [h0, hsub2]
  have hsl_unified : ∃ E_err : ℕ,
      2 * W - 1 + E_err ≤ e_const + ((D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
        (B.card - 1) * (Δ - (countGe b_top 2 - 1))) ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + S_Us + E_err := by
    rcases brA_unified_C_bound_of_not_close_er hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg_eff hUanti_eff hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD hK_mem hKs₁_sub hs_gt hW2r_lt
        hWtop_2e hW1_eq hW2_val h2_trap hca2_Δ hcaD_pos hWtop_ge hB_sub hC_sub hBC_disj
        hWh_A hWh_B hCbig_eq hCbig_sub hChit_cond hnot_close_er with
      ⟨E_err, hsl_ec, hC_sum⟩ | ⟨v_st, _, hv_sdiff, E_err, hec, hC_sum⟩
    · refine ⟨E_err, hsl_ec, ?_⟩
      have h1 : ∑ h ∈ C_big, (Us_eff h).card = ∑ h ∈ C_big, (Us_c h).card :=
        Finset.sum_congr rfl fun h hh => by
          have := (Finset.mem_Icc.mp (hCbig_sub hh)).1
          dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ h ≤ 2 by omega))
      have h2 : ∑ h ∈ C_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCbig_sub
      have hC_sum' : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + E_err := hC_sum
      rw [h1] at hC_sum'; linarith only [hC_sum', h2]
    · refine ⟨E_err, le_trans hec (Nat.le_add_right _ _), ?_⟩
      have hv_I3 : v_st ∈ Finset.Icc 3 (D - 1) := (Finset.mem_sdiff.mp hv_sdiff).1
      have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
      have hv_nbig : v_st ∉ C_big := fun hb => hv_notC (Finset.mem_filter.mp (hCbig_eq ▸ hb)).1
      have h1 : (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card =
          ∑ h ∈ insert v_st C_big, (Us_c h).card := by
        have hsum_eq : ∑ h ∈ C_big, (Us_eff h).card = ∑ h ∈ C_big, (Us_c h).card :=
          Finset.sum_congr rfl fun h hh => by
            have := (Finset.mem_Icc.mp (hCbig_sub hh)).1
            dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ h ≤ 2 by omega))
        have hv_eq : (Us_eff v_st).card = (Us_c v_st).card := by
          have := (Finset.mem_Icc.mp hv_I3).1
          dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ v_st ≤ 2 by omega))
        rw [Finset.sum_insert hv_nbig, add_comm, hsum_eq, hv_eq]
      have h2 : ∑ h ∈ insert v_st C_big, (Us_c h).card ≤ S_Us :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨hv_I3, hCbig_sub⟩)
      have hC_sum' : ∑ h ∈ C, layerW F h ≤
          C.card * Δ + ((∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card) + E_err := by
        have hc0 : ∑ h ∈ C, layerW F h ≤
            C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card + E_err := hC_sum
        linarith only [hc0]
      rw [h1] at hC_sum'; linarith only [hC_sum', h2]
  obtain ⟨E_err, hsl_ec, hC_sum⟩ := hsl_unified
  have hBC_card_le : B.card + C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub hC_sub)
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hk_sum : k₁ + k₂ = t_need - 1 := by dsimp only [k₁, k₂]; omega
  have h2Wred : 2 * W_red = 2 * (k₁ + k₂) + 2 * (Δ - (b_top.length - 1)) := by
    omega
  have heH_use : 2 * k₂ + k₁ + S_Us + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
    have hUB : 2 * k₂ + S_Us + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := hUB_e'
    have hU1 : H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard := hU₁_e
    linarith only [hUB, hU1]
  have hk1_Kr_le_Δ : k₁ + K_red.card ≤ Δ := by
    have hk1_t : k₁ ≤ b_top.length - 1 := by omega
    omega
  have hcb2_Δ : countGe b_top 2 - 1 ≤ Δ := by
    have h1 : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
    omega
  have hmul_id : (D - B.card - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
      (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) = (D - B.card - C.card) * Δ := by
    have hs : D - B.card - C.card = 2 + (D - 2 - B.card - C.card) := by omega
    have htΔ : (b_top.length - 1) + (Δ - (b_top.length - 1)) = Δ := by
      omega
    calc (D - B.card - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
        (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1))
        = (2 + (D - 2 - B.card - C.card)) * ((b_top.length - 1) + (Δ - (b_top.length - 1))) := by rw [hs]; ring
      _ = (D - B.card - C.card) * Δ := by rw [← hs, htΔ]
  have hB_id : (B.card - 1) * (countGe b_top 2 - 1) + (B.card - 1) * (Δ - (countGe b_top 2 - 1)) =
      (B.card - 1) * Δ := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hcb2_Δ]
  have hB_split : B.card * (countGe b_top 2 - 1) =
      (countGe b_top 2 - 1) + (B.card - 1) * (countGe b_top 2 - 1) := by
    conv_lhs => rw [show B.card = 1 + (B.card - 1) by omega, Nat.add_mul, one_mul]
  have hDC_eq : (D - B.card - C.card) * Δ + Δ + (B.card - 1) * Δ + C.card * Δ = D * Δ := by
    calc (D - B.card - C.card) * Δ + Δ + (B.card - 1) * Δ + C.card * Δ
        = (D - B.card - C.card + 1 + (B.card - 1) + C.card) * Δ := by ring
      _ = D * Δ := by rw [show D - B.card - C.card + 1 + (B.card - 1) + C.card = D by omega]
  have hW_sl : W + (countGe b_top 2 - 1) + E_err ≤
      e_const + ((D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
        (B.card - 1) * (Δ - (countGe b_top 2 - 1))) := by
    linarith only [hW_cb2, hsl_ec]
  have hLF : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := hLF_sum
  have hG_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb0
  linarith only [hLF, hsum1D, hC_sum, hbd22, h2Wred, heH_use, hk1_Kr_le_Δ,
    hmul_id, hB_id, hB_split, hDC_eq, hW_sl, hG_lb]
end Erdos561
end Mod317
section Mod318
open SimpleGraph
namespace Erdos561
open scoped Classical
private lemma bal_to_ub_m318 {S L δ u e : ℕ} (hbal : S + δ + u = L + e) : S ≤ L + (e - (δ + u)) := by omega
private lemma frac_err_mul2_le_d3 {w Δ u la cb : ℕ} (hla : 1 ≤ la) (hcb : 1 ≤ cb)
    (hw : w ≤ la + cb - 1) (ha : la ≤ Δ + u - (cb - 1) / 2) : 2 * ((w - Δ) - u) ≤ cb := by omega
private lemma frac_cb_ge2_d3 {w la cb u : ℕ} (hgt : u < w) (hcb : 1 ≤ cb)
    (hw : w ≤ la + cb - 1) (ha : la ≤ u - (cb - 1) / 2) : 2 ≤ cb := by omega
private lemma cb2_sub2_add1_le_W_d3 {ca cb W : ℕ} (hW : 2 ≤ W) (hca : 1 ≤ ca)
    (hle : ca + cb - 1 ≤ W) : (cb - 2) + 1 ≤ W := by omega
lemma brA_C_bound_or_wmax_deficit {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUanti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us v ⊆ Us u)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + K_max.card / 2 ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err := by
  intro F Δ e_const
  rcases brA_C_bound_or_deficit hD hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hKm hKmax hca2_Δ hW2 hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond with
    ⟨E_err, hec, hC_sum⟩ | ⟨hCbr_ne, _, _, _, _, hbal⟩
  · exact ⟨E_err, le_trans hec (Nat.le_add_right _ _), hC_sum⟩
  · have herr_sh0 := brA_Csh_err_zero_of_Cbr_pos hD hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hUanti hKm hKmax hca2_Δ hC_sub hCbig_eq hCbig_sub hChit_cond hCbr_ne
    set C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    set C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    set δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    set un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    set err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    change ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = 0 at herr_sh0
    change (∑ h ∈ C, layerW F h) + δ_lo + un_big =
      C.card * Δ + (∑ h ∈ C_big, (Us h).card) +
        (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + err_br at hbal
    rw [herr_sh0, add_zero] at hbal
    set e_er := ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum
    set b_max := bdryDef G D K_max
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have hsum_e : e_const = (D - b_max) / 2 + e_er := by
      simpa [e_const, e_er, b_max, List.map_cons, List.sum_cons] using
        (((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq)
    have he_ge : e_er ≤ e_const := by omega
    have hb_ub : b_max + 2 * (e_const - e_er) ≤ D :=
      brA_bmax_add_two_sub_le_D (by have := hKm_c.hb_le; omega) hKm_c.hb_par hsum_e
    have herr_br_bud : 2 * err_br + 5 ≤ 2 * (K_max.card / 2) + b_max := by
      have hCbr_sub_big : C_br_pos ⊆ C_big :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := hCbr_sub_big.trans hCbig_sub
      have hIu1_spec : ∀ h ∈ C_br_pos,
          ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
          ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
            1 ≤ countGe (m.drop (d - x)) h ∧
            layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh => by
        have hf := Finset.mem_filter.mp (hCbig_eq ▸ hCbr_sub_big hh)
        obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
          chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
            hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
        have hu1 : u = 1 := by
          by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
        have hv_eq : v = h := by omega
        subst u v
        rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2, x, hxS, hpx, hcv, hWh_le⟩
      obtain ⟨x_m, _, hpx_m, hprops_m, hbud_m⟩ :=
        chit_Iu1_vertex_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
          hCbr_sub hCbr_ne hIu1_spec
      have hF_val := isValidFam_shiftFam hn hm d S 0
      have ha_m : IsValidSeq (n.drop x_m) := (hF_val _ hpx_m).1
      have hb_m : IsValidSeq (m.drop (d - x_m)) := (hF_val _ hpx_m).2
      have ha_pos_m : 1 ≤ (n.drop x_m).length := isValidSeq_length_pos ha_m
      have h2_ub : 2 * err_br ≤ ∑ h ∈ C_br_pos, countGe (m.drop (d - x_m)) h := by
        dsimp only [err_br]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h hh => ?_
        obtain ⟨hcb_pos, hWh_le, hcb_bud⟩ := hprops_m h hh
        have hhI := Finset.mem_Icc.mp (hCbr_sub hh)
        have hcb_le_card : countGe (m.drop (d - x_m)) h ≤ K_max.card := by
          have h4 : 4 * countGe (m.drop (d - x_m)) h ≤ (h + 1) * countGe (m.drop (d - x_m)) h :=
            Nat.mul_le_mul_right _ (by omega)
          change (h + 1) * countGe (m.drop (d - x_m)) h ≤ K_max.card + b_max at hcb_bud
          have := oddDegDComp_two_mul_w_ge_D hKm_c; omega
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h) hnd hdisj hcomp hKm
          (hUdeg h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_m hb_m (hG _ hpx_m) hcb_pos hcb_le_card
        change (n.drop x_m).length ≤ Δ + (Us h).card - (countGe (m.drop (d - x_m)) h - 1) / 2 at hfrac
        exact frac_err_mul2_le_d3 ha_pos_m hcb_pos hWh_le hfrac
      set h₁ := C_br_pos.min' hCbr_ne
      have hh₁_mem : h₁ ∈ C_br_pos := Finset.min'_mem C_br_pos hCbr_ne
      have hh₁_I := Finset.mem_Icc.mp (hCbr_sub hh₁_mem)
      have hh₁_gt : Δ + (Us h₁).card < layerW F h₁ := (Finset.mem_filter.mp hh₁_mem).2
      have hcb1_ge2 : 2 ≤ countGe (m.drop (d - x_m)) h₁ := by
        have hp1 := hprops_m h₁ hh₁_mem
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h₁) hnd hdisj hcomp hKm
          (hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_m hb_m (hG _ hpx_m) hp1.1
          (by
            have h4 : 4 * countGe (m.drop (d - x_m)) h₁ ≤ (h₁ + 1) * countGe (m.drop (d - x_m)) h₁ :=
              Nat.mul_le_mul_right _ (by omega)
            have hb1 := hp1.2.2; change (h₁ + 1) * _ ≤ K_max.card + b_max at hb1
            have := oddDegDComp_two_mul_w_ge_D hKm_c; omega)
        change (n.drop x_m).length ≤ Δ + (Us h₁).card - (countGe (m.drop (d - x_m)) h₁ - 1) / 2 at hfrac
        exact frac_cb_ge2_d3 hh₁_gt hp1.1 hp1.2.1 hfrac
      have h6 : 6 ≤ h₁ * countGe (m.drop (d - x_m)) h₁ :=
        le_trans (by omega : 6 ≤ 3 * 2) (Nat.mul_le_mul hh₁_I.1 hcb1_ge2)
      change h₁ * countGe (m.drop (d - x_m)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_m)) h ≤
        K_max.card + b_max at hbud_m
      linarith only [h6, h2_ub, hbud_m, hKm_card]
    refine ⟨err_br - (δ_lo + un_big), ?_, bal_to_ub_m318 hbal⟩
    by_contra hgt; push Not at hgt
    have h0 : 0 ≤ δ_lo + un_big := Nat.zero_le _
    have herr' : 2 * err_br + 3 ≤ 2 * (K_max.card / 2 + δ_lo + un_big) + b_max := by
      linarith only [herr_br_bud, h0]
    exact brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr' (by omega)
lemma brA_B0_not_close_er_C_cases {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUanti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us v ⊆ Us u)
    {K_max K₂ K_star : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hWh_A0 : ∀ h ∈ Finset.Icc 2 D \ C,
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hnot_close_er : ¬ (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m
              (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (∃ v_st ∈ Finset.Icc 3 (D - 1) \ C, ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + ((∑ h ∈ C_big, (Us h).card) + (Us v_st).card) + E_err) ∨
    (b_top.length ≤ Δ_er ∧ 3 ≤ D - C.card ∧
      ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + K_max.card / 2 ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) := by
  intro F Δ Δ_er e_const
  have hWh_A_emp : ∀ h ∈ Finset.Icc 2 D \ (∅ ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1 := by
    simpa only [Finset.empty_union] using hWh_A0
  have hWh_B_emp : ∀ h ∈ (∅ : Finset ℕ), layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 :=
    fun _ hh => absurd hh (Finset.notMem_empty _)
  by_cases hr3 : 3 ≤ D - C.card
  · by_cases hgt_t : Δ_er < b_top.length
    · have heer : 2 * W - 1 ≤ ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum :=
        brA_ks_er_ebudget_ge_two_W_sub_one hD hW2 hKm hWtop_2e
      have h2_gt_Δ : Δ < layerW F 2 := by dsimp only [F, Δ] at h2_trap ⊢; omega
      have hnot_er := Nat.succ_le_of_lt (Nat.not_le.mp hnot_close_er)
      have hJ_sub := (brA_Jlt_not_close_er_lb hD hn hm hS hmem hnd hcomp hKm hK_mem hKs₁_sub hs_gt
        hW2r_lt hW1_eq h2_gt_Δ hW2 hWtop_2e hnot_close_er).2.1
      have hAB_ub := brA_AB_err_sum_le_of_gt_er hD hn hm hS hmem haD hb2 hnd hcomp hKm
        hJ_sub hWh_A_emp hWh_B_emp hgt_t
      have hAB_W := le_trans (Nat.add_le_add_right hAB_ub 1) (cb2_sub2_add1_le_W_d3 hW2 hcaD_pos hWtop_ge)
      have hex_st := (brA_exists_C_small_pos_of_AB_ub heer hCbig_eq hAB_W hnot_er).2.2
      rcases brA_C_bound_of_C_small_pos hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
          hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond hex_st with
        ⟨E_err, hec, hC_sum⟩ | ⟨v_st, hv_sdiff, _, E_err, hec, hC_sum⟩
      · exact Or.inl ⟨E_err, hec, hC_sum⟩
      · have hC_sum' : ∑ h ∈ C, layerW F h ≤
            C.card * Δ + (∑ h ∈ C_big, (Us h).card) + (Us v_st).card + E_err := hC_sum
        exact Or.inr (Or.inl ⟨v_st, hv_sdiff, E_err, hec, by linarith only [hC_sum']⟩)
    · refine Or.inr (Or.inr ⟨not_lt.mp hgt_t, hr3, ?_⟩)
      exact brA_C_bound_or_wmax_deficit hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond
  · rcases brA_unified_C_bound_of_not_close_er hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg hUanti hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD hK_mem hKs₁_sub hs_gt hW2r_lt
        hWtop_2e hW1_eq hW2_val h2_trap hca2_Δ hcaD_pos hWtop_ge
        (Finset.empty_subset _) hC_sub (Finset.disjoint_empty_left C)
        hWh_A_emp hWh_B_emp hCbig_eq hCbig_sub hChit_cond hnot_close_er with
      ⟨E_err, hsl_ec, hC_sum⟩ | ⟨v_st, hBeq, _⟩
    · left; refine ⟨E_err, ?_, hC_sum⟩
      have hsl_ec' : 2 * W - 1 + E_err ≤ e_const + ((D - 2 - 0 - C.card) * (Δ - (b_top.length - 1)) +
        (0 - 1) * (Δ - (countGe b_top 2 - 1))) := by simpa only [Finset.card_empty] using hsl_ec
      have hsub0 : D - 2 - 0 - C.card = 0 := by omega
      simpa only [hsub0, Nat.zero_sub, zero_mul, add_zero] using hsl_ec'
    · exact absurd hBeq.symm (Finset.singleton_ne_empty v_st)
private lemma mul_Wred_add_3m_le {m W_red g : ℕ} (hm2 : 2 ≤ m) (h3m : 3 * m ≤ W_red)
    (hmW : (m - 1) * W_red ≤ m * g) :
    2 * W_red + 3 * m ≤ 4 * g + 9 := by
  by_cases hm3 : m ≤ 3
  · rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
    · simp only [Nat.reduceSub, one_mul] at hmW; linarith only [hmW]
    · simp only [Nat.reduceSub] at hmW; linarith only [hmW]
  ·
    have h1 : 2 * ((m - 1) * W_red) ≤ 2 * (m * g) := Nat.mul_le_mul_left 2 hmW
    have h2 : (m - 1) * (3 * m) ≤ m * g := le_trans (Nat.mul_le_mul_left (m - 1) h3m) hmW
    have h3 : (m - 1) * (2 * W_red + 3 * m) ≤ 3 * m * g := by
      calc (m - 1) * (2 * W_red + 3 * m)
          = 2 * ((m - 1) * W_red) + (m - 1) * (3 * m) := by ring
        _ ≤ 2 * (m * g) + m * g := Nat.add_le_add h1 h2
        _ = 3 * m * g := by ring
    have h4 : 3 * m * g ≤ (m - 1) * (4 * g) := by
      have : 3 * m ≤ (m - 1) * 4 := by omega
      calc 3 * m * g ≤ ((m - 1) * 4) * g := Nat.mul_le_mul_right g this
        _ = (m - 1) * (4 * g) := by ring
    have h5 : 2 * W_red + 3 * m ≤ 4 * g :=
      Nat.le_of_mul_le_mul_left (le_trans h3 h4) (by omega)
    linarith only [h5]
lemma brA_driver_lt_cap_B0_deficit_close {N D W Δ e_const S_Us E_err W_red t_need : ℕ}
    (hD : 5 ≤ D) (hW2 : 2 ≤ W) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ}
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    (hcaD_pos : 1 ≤ countGe a_top D)
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)}
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hr3 : 3 ≤ D - C.card)
    (hWh_A0 : ∀ h ∈ Finset.Icc 2 D \ C, layerW F h ≤ countGe a_top h + b_top.length - 1)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W)
    (hG_lb : D * Δ + e_const + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (ht_lt_Δ : b_top.length < Δ)
    {w_max : ℕ} (hKmax_le : ∀ K ∈ Ks, K.card / 2 ≤ w_max)
    (hw_max_le_g : w_max ≤ Δ - b_top.length)
    (hdef_ec : 2 * W - 1 + E_err ≤ e_const + w_max)
    (hC_tot : ∑ h ∈ C, layerW F h ≤ C.card * Δ + S_Us + E_err)
    {K_red : Finset (Finset (Fin N))} (hKred_sub : K_red ⊆ Ks.toFinset)
    (hKred_ne : K_red.Nonempty)
    (hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd_Kred : ∀ K ∈ K_red, Odd K.card)
    (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (hKred_prop : (∀ K ∈ K_red, W_red - K.card / 2 ≤ Δ - b_top.length) ∨
      (K_red.card = 1 ∧ ∃ K₀ ∈ Ks.toFinset, K_red = {K₀} ∧ Δ - b_top.length < K₀.card / 2 ∧
        ∀ K ∈ Ks.toFinset, K.card / 2 ≤ Δ - b_top.length ∨ K₀.card / 2 ≤ K.card / 2))
    (hWt_eq : (b_top.length - 1) + (W_red - (t_need - 1)) = Δ)
    (hred_of : ∀ U : Finset (Fin N), U.card ≤ t_need - 1 →
      ∃ R, (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R))
    (hU2_lt : U_B.card < t_need - 1)
    (hUB_e : 2 * U_B.card + S_Us +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hH₂_deg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).degree v ≤ 1)
    (hk1_le : (t_need - 1) - U_B.card ≤
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set k₂ := U_B.card
  set k₁ := (t_need - 1) - k₂
  set g := Δ - b_top.length
  set r := D - C.card
  set A_set := Finset.Icc 2 D \ C
  set E_A := ∑ h ∈ A_set, countGe a_top h
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hk_sum : k₁ + k₂ = t_need - 1 := by dsimp only [k₁, k₂]; omega
  have hWred_split : W_red = k₁ + k₂ + g + 1 := by
    dsimp only [g]; omega
  have hW_E_le : W + E_err ≤ e_const + g := by
    have h1 : W + 1 ≤ 2 * W - 1 := by omega
    have h2 : w_max ≤ g := hw_max_le_g
    linarith only [h1, h2, hdef_ec]
  have hmin_er : ∀ K ∈ K_red, W_red - K.card / 2 ≤ g := by
    rcases hKred_prop with hmin | ⟨_, K₀, hK₀_tf, _, hK₀_gt, _⟩
    · exact hmin
    · exfalso
      linarith only [hKmax_le K₀ (List.mem_toFinset.mp hK₀_tf), hw_max_le_g, hK₀_gt]
  have hm2 : 2 ≤ K_red.card := by
    by_contra hlt
    obtain ⟨K₀, hK₀_eq⟩ := Finset.card_eq_one.mp (show K_red.card = 1 by have := hKred_ne.card_pos; omega)
    have hK₀_mem : K₀ ∈ K_red := hK₀_eq ▸ Finset.mem_singleton_self K₀
    have hW0 : W_red = K₀.card / 2 := by rw [hWred_eq, hK₀_eq, Finset.sum_singleton]
    linarith only [hW0, hKmax_le K₀ (List.mem_toFinset.mp (hKred_sub hK₀_mem)), hw_max_le_g, hWred_split]
  have hmW : (K_red.card - 1) * W_red ≤ K_red.card * g := by
    have hsum : ∑ _K ∈ K_red, W_red ≤ ∑ K ∈ K_red, (g + K.card / 2) :=
      Finset.sum_le_sum fun K hK => by have := hmin_er K hK; omega
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← hWred_eq] at hsum
    have hsplit : K_red.card * W_red = (K_red.card - 1) * W_red + W_red := by
      conv_lhs => rw [show K_red.card = (K_red.card - 1) + 1 by omega, Nat.add_mul, one_mul]
    linarith only [hsum, hsplit]
  have h3m : 3 * K_red.card ≤ W_red := by
    calc 3 * K_red.card = ∑ _K ∈ K_red, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ K_red, K.card / 2 := Finset.sum_le_sum fun K hK => by
          have := oddDegDComp_two_mul_w_ge_D (hcomp K (List.mem_toFinset.mp (hKred_sub hK)))
          omega
      _ = W_red := hWred_eq.symm
  have h2W_3m := mul_Wred_add_3m_le hm2 h3m hmW
  obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
    peel_bdry_first_from_H2 H₂ hH₂_deg (K_red.biUnion id) (k₁ := k₁) hk1_le
  set H_R := deleteVertsEdges H₂ U₁
  have hHR_deg : ∀ v : Fin N, H_R.degree v ≤ 1 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H₂ U₁)) (hH₂_deg v)
  have hUc_card : (U_B ∪ U₁).card ≤ t_need - 1 := by
    have h1 := Finset.card_union_le U_B U₁
    rw [hU₁_eq] at h1; dsimp only [k₁, k₂] at h1; omega
  obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc_card
  have hRsub' : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y :=
    fun x y hxy => (hRsub x y hxy).imp_right fun hadj => by
      dsimp only [H_R, H₂]; rwa [deleteVertsEdges_union]
  have hVred_card : (K_red.biUnion id).card = 2 * W_red + K_red.card := by
    rw [Finset.card_biUnion hdisj_Kred]; simp only [id_eq]
    have h1 : ∀ K ∈ K_red, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
      rcases hodd_Kred K hK with ⟨q, hq⟩; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.mul_sum, ← hWred_eq]
  have hbounds := uncond_Vin_vertex_edge_bounds hdisj_Kred hodd_Kred hRsub' ha_v cA
  have hbd1 : a_top.length + excessSum a_top ≤ 2 * W_red + H_R.edgeSet.ncard := by
    rw [← hWred_eq] at hbounds; exact hbounds.1
  have hbd21 : 2 * a_top.length + excessSum a_top ≤ 2 * W_red + K_red.card + 2 * H_R.edgeSet.ncard := by
    have h := hbounds.2.1; rwa [hVred_card] at h
  have hbd22 : countGe a_top 2 + a_top.length + excessSum a_top ≤
      2 * W_red + K_red.card + H_R.edgeSet.ncard := by
    have h := hbounds.2.2 hHR_deg; rwa [hVred_card] at h
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a_top h = excessSum a_top := by
    have hsum_all := sum_countGe_eq_excessSum_add_len ha_v ha_le_D
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    rw [hIcc_split, Finset.sum_insert (by simp), ns_countGe_one_eq_length ha_v] at hsum_all
    omega
  have hex_split : excessSum a_top = E_A + ∑ h ∈ C, countGe a_top h := by
    rw [← hsum2D]; exact (Finset.sum_sdiff hC_sub2).symm
  have hC_le_caC : C.card ≤ ∑ h ∈ C, countGe a_top h := by
    calc C.card = ∑ _h ∈ C, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ h ∈ C, countGe a_top h := Finset.sum_le_sum fun h hh =>
          le_trans hcaD_pos (ns_countGe_antitone a_top (Finset.mem_Icc.mp (hC_sub hh)).2)
  have hcard_A : A_set.card + C.card = D - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
    rw [Nat.card_Icc] at h1; exact h1
  have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + E_A + r * (b_top.length - 1) + C.card * Δ + S_Us + E_err := by
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
        (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
    have hsum_A : ∑ h ∈ A_set, layerW F h ≤ E_A + A_set.card * (b_top.length - 1) := by
      calc ∑ h ∈ A_set, layerW F h
          ≤ ∑ h ∈ A_set, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
              have := hWh_A0 h hh; omega
        _ = E_A + A_set.card * (b_top.length - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hmul_t : r * (b_top.length - 1) = (b_top.length - 1) + A_set.card * (b_top.length - 1) := by
      have : r = 1 + A_set.card := by dsimp only [r]; omega
      rw [this, Nat.add_mul, one_mul]
    have hst1 : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) :=
      Nat.add_sub_assoc ht_pos a_top.length
    rw [hIcc_split, Finset.sum_insert (by simp), hW1_eq, hsplit_2D]
    linarith only [hsum_A, hC_tot, hmul_t, hst1]
  have heH_use : 2 * k₂ + k₁ + S_Us + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
    have hUB : 2 * k₂ + S_Us + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := hUB_e
    have hU1 : H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard := hU₁_e
    linarith only [hUB, hU1]
  have hr_t_id : r * (b_top.length - 1) + r * (g + 1) = r * Δ := by
    rw [← Nat.mul_add, show (b_top.length - 1) + (g + 1) = Δ by
      dsimp only [g]; omega]
  have hr_C_Δ : r * Δ + C.card * Δ = D * Δ := by
    rw [← Nat.add_mul, show r + C.card = D by
      have hc := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at hc; dsimp only [r]; omega]
  have hG_lb' : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb
  by_cases hr4 : 4 ≤ r
  · have h4g : 4 * (g + 1) ≤ r * (g + 1) := Nat.mul_le_mul_right (g + 1) hr4
    have hk1_g : k₁ ≤ g := by linarith only [h2W_3m, hWred_split, hm2]
    have hEA_ex : E_A ≤ excessSum a_top := by linarith only [hex_split, hC_le_caC]
    linarith only [hLF_sum, hsum_1D, hbd1, hEA_ex, hWred_split, hk1_g, hW_E_le,
      heH_use, h4g, hr_t_id, hr_C_Δ, hG_lb']
  · have hr_eq3 : r = 3 := by omega
    have hC_ge2 : 2 ≤ C.card := by
      have hc := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at hc; dsimp only [r] at hr_eq3; omega
    have hA_card2 : A_set.card = 2 := by dsimp only [r] at hr_eq3; omega
    have hEA_2ca2 : E_A ≤ 2 * countGe a_top 2 := by
      calc E_A ≤ ∑ _h ∈ A_set, countGe a_top 2 := Finset.sum_le_sum fun h hh =>
            ns_countGe_antitone a_top (Finset.mem_Icc.mp (Finset.sdiff_subset hh)).1
        _ = 2 * countGe a_top 2 := by rw [Finset.sum_const, smul_eq_mul, hA_card2]
    have h4goal : 4 * (a_top.length + E_A + S_Us + W + E_err) ≤
        4 * (H.edgeSet.ncard + e_const + r * (g + 1)) := by
      rw [hr_eq3]
      linarith only [hbd22, hbd21, hex_split, hC_le_caC, hEA_2ca2, hC_ge2,
        hWred_split, h2W_3m, hW_E_le, heH_use]
    have hgoal : a_top.length + E_A + S_Us + W + E_err ≤
        H.edgeSet.ncard + e_const + r * (g + 1) :=
      Nat.le_of_mul_le_mul_left h4goal (by positivity)
    linarith only [hLF_sum, hsum_1D, hgoal, hr_t_id, hr_C_Δ, hG_lb']
end Erdos561
end Mod318
