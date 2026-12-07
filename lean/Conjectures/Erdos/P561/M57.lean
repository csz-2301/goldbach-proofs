import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M40
import Conjectures.Erdos.P561.M41
import Conjectures.Erdos.P561.M48
import Conjectures.Erdos.P561.M51
import Conjectures.Erdos.P561.M53
import Conjectures.Erdos.P561.M54
import Conjectures.Erdos.P561.M55
import Conjectures.Erdos.P561.M56
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod372
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma singleton_of_erase_ef_eq_zero {N D : ℕ} (hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks_min : List (Finset (Fin N))} (hnd : Ks_min.Nodup) (hne : Ks_min ≠ [])
    (hcomp : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (her0 : ∀ K ∈ Ks_min, ((Ks_min.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ≤ 0) :
    ∃ K_star, Ks_min = [K_star] := by
  cases Ks_min with
  | nil => exact absurd rfl hne
  | cons K_star L =>
    cases L with
    | nil => exact ⟨K_star, rfl⟩
    | cons K₂ L' =>
      exfalso
      have hne_K : K₂ ≠ K_star := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      have hK₂_er : K₂ ∈ (K_star :: K₂ :: L').erase K_star :=
        (List.mem_erase_of_ne hne_K).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hb₂ := (hcomp K₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).hb_le
      have hef_pos : 1 ≤ (D - bdryDef G D K₂) / 2 := by omega
      have hle_sum : (D - bdryDef G D K₂) / 2 ≤
          (((K_star :: K₂ :: L').erase K_star).map (fun K' => (D - bdryDef G D K') / 2)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hK₂_er)
      have h0 := her0 K_star (List.mem_cons_self ..)
      omega
lemma close_w1_single_K_bdry0
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW_eq1 : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (K_star X_min : Finset (Fin N)) (hK : OddDegDComp G D K_star)
    (hb0 : bdryDef G D K_star = 0)
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).degree v ≤ D - 1)
    (he_del_min : G.edgeSet.ncard = D * ((K_star.card - 1) / 2) +
      (D - bdryDef G D K_star) / 2 + (delIntEdgesList G [K_star]).edgeSet.ncard)
    (he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).edgeSet.ncard ≤
      (delIntEdgesList G [K_star]).edgeSet.ncard)
    (h1_untrap : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X_min.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X_min.card))
        (finsetAdd S (achievableSet [K_star] X_min)) 0) 1)
    (hT_ne : ∃ h ∈ Finset.Icc 1 D,
      (K_star.card / 2 + X_min.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X_min.card))
          (finsetAdd S (achievableSet [K_star] X_min)) 0) h <
        layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hD6 : 6 ≤ D := by have hpar := hK.hb_par; rw [hb0, Nat.sub_zero] at hpar; omega
  have hw_eq : (K_star.card - 1) / 2 = K_star.card / 2 := by have := oddDegDComp_card_eq hK; omega
  have hF_val : IsValidFam (shiftFam n m d S 0) := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  let c2 : CaseIICtx :=
    { N := N, D := D, L_bound := targetLFam (shiftFam n m d S 0), α := D - 2, β := 2, need := 1,
      hD5 := hD, hα3 := by omega, hβ2 := le_rfl, hsum := by omega,
      G := G, hdegG := hdeg, n := n, m := m, hn := hn, hm := hm, d := d, k := 0,
      S := S, hS := hS, hG := hG, hIH := hIH,
      Ks := [K_star], hnd := List.nodup_singleton _, hdisj := List.pairwise_singleton ..,
      hne := List.cons_ne_nil _ _,
      hcomp := fun K hKm => by
        rw [List.mem_singleton] at hKm; subst hKm
        exact { toOddDegDComp := hK, hab_lt := by rw [hb0]; omega },
      X := X_min, hdegH := hdegH,
      he_tot := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [← hw_eq]
        have hmul : D * ((K_star.card - 1) / 2 + X_min.card) =
            D * ((K_star.card - 1) / 2) + D * X_min.card := Nat.mul_add ..
        omega,
      hF'_lt := by
        have hlt := targetLFam_shiftFam_extract_lt (D := D) (by omega) hn hm hS hell
          (Ks_sub := [K_star]) (List.nodup_singleton _)
          (fun K hKm => by rw [List.mem_singleton] at hKm; subst hKm; exact hK)
          (X := X_min) (by
            have := hK.hge
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega)
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] using hlt,
      hFsub_lt := fun F_sub hFs hle hArr =>
        targetLFam_lt_of_deg_lt_ell (by omega) hdegH hF_val hFs hArr hell hle,
      hneed_bdry := by simp [hb0],
      hWD1 := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hb0,
          max_eq_left (Nat.zero_le 1)]
        exact le_of_eq hW_eq1,
      h1_untrapped := by
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h1_untrap,
      hT_ne := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rcases hT_ne with ⟨h, hhI, hhlt⟩
        have hh1 := (Finset.mem_Icc.mp hhI).1
        have hhD := (Finset.mem_Icc.mp hhI).2
        have hne1 : h ≠ 1 := fun heq => by subst heq; omega
        exact ⟨h, mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhD⟩, hhlt⟩⟩ }
  have htop : CaseIITopData c2 :=
    { hk0 := rfl, hell := hell, hnu := hnu, hL_eq := rfl,
      hneed_eq := hW_eq1.symm,
      hb_pos_Ks2 := fun h => by
        simp only [c2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb0] at h; omega,
      hbdry_bonus := fun K hK => by
        have hEq : K = K_star := List.mem_singleton.mp hK
        rw [hEq, hb0]
        exact Nat.zero_le _,
      hbdry3 := fun K hKm => by
        have hEq : K = K_star := List.mem_singleton.mp hKm
        rw [hEq, hb0]; omega,
      hbdry7 := fun K hKm _ => by
        have hEq : K = K_star := List.mem_singleton.mp hKm
        rw [hEq, hb0]; omega,
      hfive_pair := fun _ three _ => by simp [c2] at three,
      hneed_count := fun _ _ => Or.inl (by simp [c2]),
      hneed_omit := fun _ _ two => by simp [c2] at two,
      hsum_bd := by
        dsimp only [CaseIICtx.E_const, c2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
          List.length_nil, hb0, max_eq_left (Nat.zero_le 1), Nat.sub_zero, add_zero]
        omega,
      hex_top := by
        refine ⟨a_top, b_top, hmem, ?_, ?_, ?_, ?_⟩
        · change 2 ≤ a_top[0]'(isValidSeq_length_pos ha_v); rw [haD]; omega
        · change 2 ≤ b_top[0]'(isValidSeq_length_pos hb_v); rw [hb2]
        · change a_top[0]'(isValidSeq_length_pos ha_v) + b_top[0]'(isValidSeq_length_pos hb_v) = D + 2
          rw [haD, hb2]
        · change 1 ≤ tauAB G (a_top[0]'(isValidSeq_length_pos ha_v) - 1)
            (b_top[0]'(isValidSeq_length_pos hb_v) - 1)
          rw [haD, hb2]
          have hcaD : 1 ≤ countGe a_top D :=
            (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm)
          have hcb2 : 1 ≤ countGe b_top 2 :=
            (getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (le_of_eq hb2.symm)
          have htau := tauAB_ge_of_arrows (hG _ hmem) (by omega : 1 ≤ D) (by omega : 1 ≤ 2) hcaD hcb2
          dsimp only at htau; omega }
  have hgoal := gap2_caseII_close c2 htop
  change (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + 1 ≤ G.edgeSet.ncard at hgoal
  have hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + layerW (shiftFam n m d S 0) (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  linarith only [hgoal, hLF_sum, hW_eq1]
section
variable
    {N D : ℕ} (_hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (_hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (_hn : IsValidSeq n) (_hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (_hS : ∀ x ∈ S, x ≤ d)
    (_hG : ArrowsFam G (shiftFam n m d S 0)) (_hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (_hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (_hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (_haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam _hn _hm d S 0 _ hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam _hn _hm d S 0 _ hmem).2) = 2)
    (_hW_eq1 : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (_hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (K_star X_min : Finset (Fin N)) (_hK : OddDegDComp G D K_star)
    (_hnuK_star : matchingNum (inducedOn G K_star) = (K_star.card - 1) / 2)
    (_hb_pos : 1 ≤ bdryDef G D K_star)
    (_hr_pos : 1 ≤ X_min.card)
    (_hr_lt_w : X_min.card + 2 ≤ K_star.card / 2)
    (_hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).degree v ≤ D - 1)
    (_hX_deg : ∀ v ∈ X_min, D ≤ (delIntEdgesList G [K_star]).degree v)
    (_he_del_min : G.edgeSet.ncard = D * ((K_star.card - 1) / 2) +
      (D - bdryDef G D K_star) / 2 + (delIntEdgesList G [K_star]).edgeSet.ncard)
    (_he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).edgeSet.ncard ≤
      (delIntEdgesList G [K_star]).edgeSet.ncard)
    (_h1_hit_min : ∃ y ∈ achievableSet [K_star] X_min, y < a_top.length ∧
      (K_star.card / 2 + X_min.card) - y < b_top.length)
    (_hT_ne : ∃ h ∈ Finset.Icc 2 D,
      (K_star.card / 2 + X_min.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X_min.card))
          (finsetAdd S (achievableSet [K_star] X_min)) 0) h <
        layerW (shiftFam n m d S 0) h)
include _hD _hdeg _hn _hm _hS _hG _hell _hnu _hIH hmem _haD _hb2 _hW_eq1 _hChit
  _hK _hnuK_star _hb_pos _hr_pos _hr_lt_w _hdegH _hX_deg _he_del_min _he_X_min _h1_hit_min _hT_ne
omit _hb_pos _hr_lt_w _hX_deg _h1_hit_min _hT_ne in
theorem gap3_leaf3_w1_posBdry_small_red
    (hsmall : countGe a_top 2 ≤ K_star.card / 2 + X_min.card) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hw : (K_star.card - 1) / 2 = K_star.card / 2 := by
    have := oddDegDComp_card_eq _hK
    omega
  have hcredit : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2 := by
    have := _hK.hb_le
    omega
  refine singleton_small_red_independent_certificate (by omega) _hdeg _hn _hm _hS _hG _hell
    _hnu _hIH a_top b_top hmem _haD _hb2 K_star X_min _hK (by rwa [← hw]) _hdegH ?_
    hcredit _hW_eq1.le hsmall ?_ _hr_pos
  · rw [Nat.mul_add, ← hw, _he_del_min]
    change D * ((K_star.card - 1) / 2) + D * X_min.card + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).edgeSet.ncard ≤ _
    omega
  · obtain ⟨h, hh, hhit⟩ := _hChit
    have hb := (isValidFam_shiftFam _hn _hm d S 0 _ hmem).2
    have hblue : 1 ≤ countGe b_top 2 :=
      (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp _hb2.ge
    refine ⟨h, hh, lt_of_le_of_lt (max_le_max_left _ ?_) hhit⟩
    omega
omit _hK _hnuK_star _hb_pos _hr_pos _hr_lt_w _hdegH _hX_deg _he_del_min _he_X_min
    _h1_hit_min _hT_ne in
private theorem w1_close_large_component
    {K L : Finset (Fin N)} (hk : OddDegDComp G D K) (hl : OddDegDComp G D L)
    (hkl : Disjoint K L) (hmatch : matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hbig : countGe a_top 2 ≤ K.card / 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  obtain ⟨X, hdegX, _, heX⟩ := greedy_deg_extract (delIntEdges G K) D (by omega)
  have hX : 0 < X.card := by
    by_contra! hempty
    have hem : X = ∅ := card_eq_zero.mp (by omega)
    rw [hem, deleteVertsEdges_empty] at hdegX
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < L.card by have := hl.hge; omega)
    have hvK : v ∉ K := fun hm => (Finset.disjoint_left.mp hkl hm hv)
    have hN : G.neighborFinset v ⊆ (delIntEdges G K).neighborFinset v := by
      intro u hu
      exact (mem_neighborFinset ..).mpr ⟨(mem_neighborFinset ..).mp hu, fun h => hvK h.1⟩
    have hC := Finset.card_le_card hN
    rw [G.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hl.hdeg_G v hv] at hC
    have := hdegX v
    omega
  have hw : (K.card - 1) / 2 = K.card / 2 := by have := oddDegDComp_card_eq hk; omega
  have hsum := delIntEdges_edges G K
  rw [oddDegDComp_edges hk, hw] at hsum
  refine singleton_small_red_independent_certificate (by omega) _hdeg _hn _hm _hS _hG _hell
    _hnu _hIH a_top b_top hmem _haD _hb2 K X hk (hmatch.trans hw) hdegX ?_ ?_ _hW_eq1.le
    (by omega) ?_ hX
  · rw [Nat.mul_add]; omega
  · have := hk.hb_le; omega
  · obtain ⟨h, hh, hu⟩ := _hChit
    have hb := (isValidFam_shiftFam _hn _hm d S 0 _ hmem).2
    have hc : 1 ≤ countGe b_top 2 :=
      (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp _hb2.ge
    exact ⟨h, hh, lt_of_le_of_lt (max_le_max_left _ (by omega)) hu⟩
omit _hnuK_star _hb_pos _hr_pos _hr_lt_w _hX_deg _h1_hit_min _hT_ne in
theorem gap3_leaf3_w1_large_red_of_two_components
    (hlarge_red : K_star.card / 2 + X_min.card < countGe a_top 2)
    {K L : Finset (Fin N)} (hk : OddDegDComp G D K) (hl : OddDegDComp G D L)
    (hkl : Disjoint K L)
    (hnK : matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hnL : matchingNum (inducedOn G L) = (L.card - 1) / 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  by_cases hbigK : countGe a_top 2 ≤ K.card / 2
  · exact w1_close_large_component _hD _hdeg _hn _hm _hS _hG _hell _hnu _hIH
      a_top b_top hmem _haD _hb2 _hW_eq1 _hChit hk hl hkl hnK hbigK
  by_cases hbigL : countGe a_top 2 ≤ L.card / 2
  · exact w1_close_large_component _hD _hdeg _hn _hm _hS _hG _hell _hnu _hIH
      a_top b_top hmem _haD _hb2 _hW_eq1 _hChit hl hk hkl.symm hnL hbigL
  let H := deleteVertsEdges (delIntEdges G K_star) X_min
  obtain ⟨U, hUD, _, _, hdegU, heU, _⟩ := greedy_peel_downwards_lovasz_exact H
    (h_min := 3) (d_hi := D - 1) le_rfl (by omega) _hdegH
  rw [show D - 1 + 1 = D by omega] at hUD hdegU heU
  rcases w1_large_red_transition _hD _hdeg _hn _hm _hS _hG _hell _hnu a_top b_top hmem
    _haD _hb2 _hW_eq1 _hChit K_star X_min _hK _hdegH _he_del_min _he_X_min hlarge_red
    U hUD hdegU (heU 3 (mem_Icc.mpr ⟨le_rfl, by omega⟩)) with hgoal | hremaining
  · exact hgoal
  · obtain ⟨x₀, hx₀, hax, hbx, g, hg, _, _, _, htrans⟩ := hremaining
    have hf := isValidFam_shiftFam _hn _hm d S 0 _ hmem
    have ht := sub2_t_le_Delta (G := G) (K_star := K_star) (X := X_min) _hdegH hf.1 hf.2 _haD (_hG _ hmem)
    obtain ⟨x, _, _, hmix, hlen, hp, hq, hwg, hlo, hhi, hlast⟩ :=
      w1_transition_rows (by omega) _hdeg _hn _hm _hS hx₀ hax hbx hmem _haD _hb2
        _hW_eq1 _hG _hnu ht hlarge_red (mem_Icc.mp hg).1 htrans
    have close {C E : Finset (Fin N)} (hc : OddDegDComp G D C) (he : OddDegDComp G D E)
        (hce : Disjoint C E) (hord : C.card / 2 ≤ E.card / 2)
        (hsum : C.card / 2 + E.card / 2 < (n.drop x).length) :=
      w1_two_component_frontier_close (by omega : 3 ≤ D) _hn _hm _hS _hG _hell _hIH _hW_eq1
        hmem hmix hc he hce hord hsum (mem_Icc.mp hg).1 (mem_Icc.mp hg).2 hp hq hwg.le
        (fun j hj => ⟨(hlo j hj).1, (hlo j hj).2.le⟩)
        (fun j hj => ⟨(hhi j hj).1, (hhi j hj).2.2.le, (hhi j hj).2.1⟩)
        (fun h => (hlast h).le)
    rcases le_total (K.card / 2) (L.card / 2) with h | h
    · exact close hk hl hkl h (by omega)
    · exact close hl hk hkl.symm h (by omega)
end
theorem gap3_leaf3_chit_w1_close
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW_le1 : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hcaD : 1 ≤ countGe a_top D :=
    (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm)
  have hcb2 : 1 ≤ countGe b_top 2 :=
    (getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (le_of_eq hb2.symm)
  have hWtop_ge := (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2).2.2.2
  have hW1 : 1 ≤ layerW (shiftFam n m d S 0) (D + 1) := by omega
  have hW_eq1 : layerW (shiftFam n m d S 0) (D + 1) = 1 := by omega
  refine chit_reduce_to_Ks_min (by omega) hn hm hS hG hell hIH Ks hnd hdisj hK2 hcomp hW1 hWtop_2e ?_
  intro Ks_min X_min hsub_min hnd_min hdisj_min hne_min _hlen_lt hW_le_min her_min hr_ge
    hdegH _hX_deg he_X_min he_del_min _hnot_shift _hT_ne
  have hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K := fun K hK => hcomp K (hsub_min.subset hK)
  have hnuK_min : ∀ K ∈ Ks_min, matchingNum (inducedOn G K) = (K.card - 1) / 2 :=
    fun K hK => hnuK K (hsub_min.subset hK)
  by_cases h1_hit_min : ∃ y ∈ achievableSet Ks_min X_min, y < a_top.length ∧
      ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) - y < b_top.length
  · have her0 : ∀ K ∈ Ks_min, ((Ks_min.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ≤ 0 := by
      intro K hK; have := her_min K hK; omega
    obtain ⟨K_star, rfl⟩ := singleton_of_erase_ef_eq_zero (by omega) hnd_min hne_min hcomp_min her0
    have hK : OddDegDComp G D K_star := hcomp_min K_star (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he_del_min
    have hr_pos : 1 ≤ X_min.card := by simp only [List.length_singleton] at hr_ge; omega
    by_cases hsmall : countGe a_top 2 ≤ K_star.card / 2 + X_min.card
    · exact gap3_leaf3_w1_posBdry_small_red hD hdeg hn hm hS hG hell hnu hIH
        a_top b_top hmem haD hb2 hW_eq1 hChit K_star X_min hK
        (hnuK_min K_star (List.mem_singleton_self _)) hr_pos hdegH he_del_min he_X_min hsmall
    · have hpairs : ∃ A ∈ Ks, ∃ B ∈ Ks, Disjoint A B := by
        match Ks with
        | A :: B :: tail =>
          exact ⟨A, by simp, B, by simp, (List.pairwise_cons.mp hdisj).1 _ (by simp)⟩
        | [] | [_] => simp_all
      obtain ⟨A, hA, B, hB, hd⟩ := hpairs
      exact gap3_leaf3_w1_large_red_of_two_components hD hdeg hn hm hS hG hell hnu hIH
        a_top b_top hmem haD hb2 hW_eq1 hChit K_star X_min hK hdegH he_del_min he_X_min
        (by omega) (hcomp A hA) (hcomp B hB) hd (hnuK A hA) (hnuK B hB)
  · push Not at h1_hit_min
    exact gap3_leaf3_minK_case1_close (by omega) hn hm hS hG hell hnu a_top b_top hmem haD hb2
      hChit Ks hnd hWtop_2e Ks_min X_min hsub_min hnd_min hdisj_min hcomp_min hnuK_min
      hW_le_min hr_ge he_del_min he_X_min (fun y hy hya hyb => not_lt_of_ge (h1_hit_min y hy hya) hyb)
end Erdos561
end Mod372
section Mod373
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma sub2_arrows_right_len_ge_two {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    2 ≤ b.length := by
  have hcA : starForestL a ⊑ G := by
    rcases hArr G le_rfl with hred | ⟨⟨cB⟩⟩
    · exact hred
    · exfalso
      have hpos := isValidSeq_pos hb ⟨0, isValidSeq_length_pos hb⟩
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r])
        ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hpos⟩)
      exact hadj.2 hadj.1
  have hle : a.length ≤ matchingNum G := by
    by_contra hlt; push Not at hlt
    exact not_copy_starForest_of_matchingNum_lt ha hlt hcA
  have ha_pos := isValidSeq_length_pos ha
  have hb_pos := isValidSeq_length_pos hb
  omega
private lemma sub2_layerW_2_not_T {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {K_star X : Finset (Fin N)}
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_val : IsValidSeq a_top) (hb_val : IsValidSeq b_top)
    (hcb2 : countGe b_top 2 = 1)
    (hW2_eq : layerW (shiftFam n m d S 0) 2 = max (countGe a_top 2 + b_top.length - 1) a_top.length)
    (hbig_c2 : K_star.card / 2 + X.card + 1 ≤ countGe a_top 2) :
    let Δ := K_star.card / 2 + X.card
    layerW (shiftFam n m d S 0) 2 ≤
      Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0) 2 := by
  intro Δ
  set F := shiftFam n m d S 0
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  by_contra hgt; push Not at hgt
  have hle_s : countGe a_top 2 ≤ a_top.length := List.length_filter_le ..
  have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
  have hc1a : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
  have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
  rw [hW2_eq] at hgt
  by_cases hmx : a_top.length ≤ countGe a_top 2 + b_top.length - 1
  · rw [max_eq_left hmx] at hgt
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X)
      (A := countGe a_top 2) (B := b_top.length) (by omega) hb_pos (by omega)
      (fun y hyA hya hyb => by
        have hd := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 2) (v := 1)
          (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
        rw [hc1b] at hd
        change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hd
        omega)
    omega
  · rw [max_eq_right (le_of_not_ge hmx)] at hgt
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X)
      (A := a_top.length) (B := countGe b_top 2) (by omega) (by omega) (by rw [hcb2]; omega)
      (fun y hyA hya hyb => by
        have hd := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
          (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a]; exact hya) hyb
        rw [hc1a, hcb2, Nat.add_sub_cancel] at hd
        change a_top.length ≤ Δ + layerW F' 2 at hd
        omega)
    omega
theorem singleton_extraction_edges {N D : ℕ} {G : SimpleGraph (Fin N)} {K X : Finset (Fin N)}
    (hK : OddDegDComp G D K)
    (hG_lb : D * (K.card / 2 + X.card) + (D - bdryDef G D K) / 2 +
      (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard = D * ((K.card-1)/2) + (D - bdryDef G D K)/2 +
      (delIntEdgesList G [K]).edgeSet.ncard ∧
    D * X.card + (deleteVertsEdges (delIntEdgesList G [K]) X).edgeSet.ncard ≤
      (delIntEdgesList G [K]).edgeSet.ncard := by
  have heq := delIntEdgesList_edges_oddDegD G [K] (List.pairwise_singleton ..)
    (fun C hC => (List.mem_singleton.mp hC) ▸ hK)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
  have hw : (K.card-1)/2 = K.card/2 := by have := oddDegDComp_card_eq hK; omega
  refine ⟨heq, ?_⟩
  rw [Nat.mul_add] at hG_lb
  rw [hw] at heq
  change D * X.card + (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ _
  linarith only [heq, hG_lb]
theorem singleton_zero_boundary_high_degree {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D+1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0)-1) (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1)=D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2)=2)
    {K X : Finset (Fin N)} (hK : OddDegDComp G D K) (hb : bdryDef G D K = 0)
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K) X).degree v ≤ D-1)
    (hG_lb : D*(K.card/2+X.card) + (D-bdryDef G D K)/2 +
      (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW : layerW (shiftFam n m d S 0) (D+1) ≤ 1)
    (h1 : let Δ := K.card/2+X.card
      layerW (shiftFam n m d S 0) 1 ≤ Δ +
      layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K] X)) 0) 1)
    (hT : let Δ := K.card/2+X.card
      ¬ ∀ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h ≤ Δ +
        layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hvalid := isValidFam_shiftFam hn hm d S 0 _ hab
  have hca : 1 ≤ countGe a D :=
    (getElem_ge_iff_lt_countGe hvalid.1.2.2 (isValidSeq_length_pos hvalid.1) D).mp haD.ge
  have hcb : 1 ≤ countGe b 2 :=
    (getElem_ge_iff_lt_countGe hvalid.2.2.2 (isValidSeq_length_pos hvalid.2) 2).mp hb2.ge
  have hcap := (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hab haD hb2).2.2.2
  obtain ⟨heq, heX⟩ := singleton_extraction_edges hK hG_lb
  apply close_w1_single_K_bdry0 hD hdeg hn hm hS hG hell hnu hIH a b hab haD hb2 (by omega)
    K X hK hb hdegH heq heX h1
  push Not at hT
  exact hT
theorem gap3_leaf2_sub2_four_close
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (K_star X : Finset (Fin N)) (hK : OddDegDComp G D K_star)
    (hb0 : bdryDef G D K_star = 0) (hfour : D = 4)
    (hr_lt_w : X.card + 2 ≤ K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (_hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h)
    (h1_notT : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
        (finsetAdd S (achievableSet [K_star] X)) 0) 1)
    (hbig_c2 : (K_star.card / 2 + X.card) + 1 ≤ countGe a_top 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := K_star.card / 2 + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_leaf2_T_empty hD hn hm hS hG hell hIH hK hG_lb hWtop hT0
  · have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
    have ha_val := (hF_val _ hmem).1
    have hb_val := (hF_val _ hmem).2
    obtain ⟨x₀, hx₀S, ha_eq, hb_eq⟩ : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
      rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
      have hc₀z : c₀ = 0 := by omega
      subst hc₀z
      rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
      rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
      exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
    have hlayers := shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2
    have hW1_eq : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
    have hWtop_lb0 : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hlayers.2.2.2
    have hcaD_ge1 : 1 ≤ countGe a_top D :=
      (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp (le_of_eq haD.symm)
    have hcb2_ge1 : 1 ≤ countGe b_top 2 :=
      (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp (le_of_eq hb2.symm)
    have hcaD1 : countGe a_top D = 1 := by omega
    have hcb2 : countGe b_top 2 = 1 := by omega
    have hW2_eq : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) a_top.length := by
      have h2 := hlayers.2.1; rw [hcb2, Nat.add_sub_cancel] at h2; exact h2
    have hWtop_lb : 1 ≤ layerW F (D + 1) := by omega
    have hlen_eq : lenFam F = a_top.length + b_top.length - 1 := by
      have hge : a_top.length + b_top.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
      have hle : lenFam F ≤ a_top.length + b_top.length - 1 := by
        refine Finset.sup_le (fun p hp => ?_)
        rcases mem_shiftFam_iff.mp hp with ⟨_, xp, hxpS, cp, hcp, hp1, hp2⟩
        have hcpz : cp = 0 := by omega
        subst hcpz
        rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hp1
        rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hp2
        have hxp_le := hS xp hxpS; have hx₀_le := hS x₀ hx₀S
        have h1p : 1 ≤ p.1.length := isValidSeq_length_pos (hF_val p hp).1
        have h2p : 1 ≤ p.2.length := isValidSeq_length_pos (hF_val p hp).2
        rw [hp1, List.length_drop] at h1p ⊢; rw [hp2, List.length_drop] at h2p ⊢
        have h1a : a_top.length = n.length - x₀ := by rw [ha_eq, List.length_drop]
        have h2a : b_top.length = m.length - (d - x₀) := by rw [hb_eq, List.length_drop]
        omega
      omega
    have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by
      have := isValidSeq_length_pos ha_val; have := isValidSeq_length_pos hb_val
      rw [hlen_eq] at hnu; omega
    have hbt_ge2 : 2 ≤ b_top.length := sub2_arrows_right_len_ge_two ha_val hb_val (hG _ hmem) hnu_ab
    have h2_notT : layerW F 2 ≤ Δ + layerW F' 2 :=
      sub2_layerW_2_not_T hn hm hS hmem ha_val hb_val hcb2 hW2_eq hbig_c2
    let ctx : Sub2Ctx :=
      { N := N, D := D, G := G, hdeg := hdeg,
        n := n, m := m, hn := hn, hm := hm, d := d, S := S, hS := hS,
        hG := hG, hell := hell, a_top := a_top, b_top := b_top,
        x₀ := x₀, hx₀S := hx₀S, hmem := hmem, ha_eq := ha_eq, hb_eq := hb_eq,
        ha_val := ha_val, hb_val := hb_val, haD := haD, hb2 := hb2,
        hcaD1 := hcaD1, hcb2 := hcb2, hbt_ge2 := hbt_ge2,
        K_star := K_star, X := X, hK := hK, hHdeg := hHdeg,
        hWtop_lb := hWtop_lb, hW1_eq := hW1_eq, hW2_eq := hW2_eq,
        hTne := hT0, h1T := h1_notT, hbig_c2 := hbig_c2 }
    exact sub2_degree_four_by_width ctx hfour hb0 hr_lt_w hIH hG_lb hW1' h2_notT _hChit
end Erdos561
end Mod373
section Mod374
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
alias leaf2_layerW_drop_of_achievable_split := sub3_layerW_drop_of_achievable
lemma leaf2_delta_mem_achievable {N : ℕ} (K_star X : Finset (Fin N)) :
    K_star.card / 2 + X.card ∈ achievableSet [K_star] X := by
  unfold achievableSet
  refine Finset.mem_biUnion.mpr ⟨K_star.card / 2, ?_,
    Finset.mem_image.mpr ⟨X.card, Finset.mem_range.mpr (by omega), rfl⟩⟩
  exact Finset.mem_image.mpr ⟨{K_star}, Finset.mem_powerset.mpr (fun K hK => by simpa using hK), by simp⟩
theorem singleton_d4_small_red_chit {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ 4)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top,b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G 4 K_star) (hb0 : bdryDef G 4 K_star = 0)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ 3)
    (hex : 4 * X.card + (deleteVertsEdges (delIntEdgesList G [K_star]) X).edgeSet.ncard ≤
      (delIntEdgesList G [K_star]).edgeSet.ncard)
    (hW5 : layerW (shiftFam n m d S 0) 5 = 1)
    (hChit : ∃ h ∈ Finset.Icc 3 4,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h)
    (hbig_c2 : countGe a_top 2 ≤ K_star.card/2 + X.card)
    (h1T : let Δ := K_star.card/2 + X.card
      layerW (shiftFam n m d S 0) 1 ≤ Δ +
        layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K_star] X)) 0) 1)
    (hT0 : let Δ := K_star.card/2 + X.card
      ¬ ∀ h ∈ Icc 1 4, layerW (shiftFam n m d S 0) h ≤ Δ +
        layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K_star] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let w_star := K_star.card/2
  let r := X.card
  let Δ := w_star+r
  let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  change layerW F 5 = 1 at hW5
  change countGe a_top 2 ≤ Δ at hbig_c2
  change layerW F 1 ≤ Δ + layerW F' 1 at h1T
  change ¬ ∀ h ∈ Icc 1 4, layerW F h ≤ Δ + layerW F' h at hT0
  let hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hw_eq : (K_star.card-1)/2 = K_star.card/2 := by have := oddDegDComp_card_eq hK; omega
  have hlayers := shiftFam_layerW_upper_k0 (by decide : 3 ≤ 4) hn hm hS hmem haD hb2
  have hW2_eq := hlayers.2.1
  change layerW F 2 = _ at hW2_eq
  have htwo := hlayers.2.2.2
  change countGe a_top 4 + countGe b_top 2 - 1 ≤ layerW F 5 at htwo
  have hca := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) 4).mp haD.ge
  have hcb := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp hb2.ge
  change 0 < countGe a_top 4 at hca
  change 0 < countGe b_top 2 at hcb
  have hcaD1 : countGe a_top 4 = 1 := by omega
  have hcb2 : countGe b_top 2 = 1 := by omega
  let Ks := [K_star]
  have hnKs : Ks.Nodup := List.nodup_singleton _
  have hdKs : Ks.Pairwise Disjoint := List.pairwise_singleton ..
  have hcKs : ∀ K ∈ Ks, OddDegDComp G 4 K := by
    intro K h
    exact List.mem_singleton.mp h ▸ hK
  have hmKs : (Ks.map (fun K => (K.card - 1)/2)).sum + X.card = Δ := by
    simp only [Ks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hw_eq,Δ,r,w_star]
  have hdel := delIntEdgesList_edges_oddDegD G Ks hdKs hcKs
  have hs : (Ks.map (fun K => (4 - bdryDef G 4 K)/2)).sum = (4 - bdryDef G 4 K_star)/2 := by
    simp [Ks]
  have ht := sub2_t_le_Delta hHdeg ha_val hb_val haD (hG _ hmem)
  have hw4 : layerW F 4 ≤ Δ := by
    by_contra! hhi
    have hm3 := ns_countGe_antitone a_top (show 2 ≤ 4-1 by decide)
    have hstrict : max (countGe a_top 4 + b_top.length - 1)
        (countGe a_top (4-1) + countGe b_top 2 - 1) < layerW F 4 := by
      change b_top.length ≤ Δ at ht
      omega
    obtain ⟨_,_,_,_,x,hx,u,v,_,hp,hu,_,huv,_,hcv,hW,_,_,_,hred,_⟩ :=
      chit_achiever_props (by decide : 3 ≤ 4) hn hm hS hmem haD hb2 (by decide : 4 ∈ Icc 3 4) hstrict
    change layerW F 4 ≤ _ at hW
    have hu1 : u = 1 := by
      by_contra hu'
      have hmono := ns_countGe_antitone a_top (show 2 ≤ u by omega)
      omega
    have hv : v = 4 := by omega
    subst u; subst v
    rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0) _ hp).1] at hW
    have hbound := singleton_d4_blue_endpoint_bound hdeg hK hHdeg
      ((isValidFam_shiftFam hn hm d S 0) _ hp).1 (hG _ hp) hcv
    exact (not_lt_of_ge hhi.le) (hW.trans_lt hbound)
  have hcb5 : countGe b_top 2 ≤ layerW F 5 := by omega
  have hcomp_e : 2 * layerW F 5 ≤ (Ks.map (fun K => (4-bdryDef G 4 K)/2)).sum := by
    rw [hs,hb0,hW5]
  have hΔpos : 1 ≤ Δ := by have := hK.hge; dsimp only [Δ,w_star,r]; omega
  have hw4' : layerW F 4 ≤ (Ks.map (fun K => (K.card-1)/2)).sum + X.card := hmKs.symm ▸ hw4
  have h1u : layerW F 1 ≤ ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) +
       layerW (shiftFam n m (d+((Ks.map (fun K => (K.card-1)/2)).sum+X.card))
       (finsetAdd S (achievableSet Ks X)) 0) 1 := by simpa only [hmKs] using h1T
  have h4zo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) F 4 := ⟨0,3,rfl, Or.inl rfl, by omega⟩
  obtain ⟨h,hh,hCh⟩ := hChit
  have hch : max (countGe a_top h+b_top.length-1) (countGe a_top (h-1)+countGe b_top 2-1) < layerW F h := by
    simpa only [hcb2,Nat.add_sub_cancel] using hCh
  have hca2 : 1 ≤ countGe a_top 2 := by have := ns_countGe_antitone a_top (show 2 ≤ 4 by decide); omega
  by_cases h2 : Δ + layerW F' 2 < layerW F 2
  · have hbr : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 := by
      by_contra! hgt
      have hwidth : layerW F 2 = a_top.length := by rw [hW2_eq,hcb2]; omega
      have hspan : Δ ∈ achievableSet [K_star] X := leaf2_delta_mem_achievable K_star X
      have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h:=2) (u:=1) (v:=2)
        (by decide) le_rfl (by decide) (by decide) hspan (by rw [ns_countGe_one_eq_length ha_val]; change Δ < a_top.length; omega)
        (by rw [hcb2]; change Δ-Δ < 1; omega)
      rw [ns_countGe_one_eq_length ha_val] at hdrop
      change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop
      omega
    by_cases hzo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
        ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) F 2
    · refine leaf3_d4_case_2zo hn hm hS hG hell hIH a_top b_top hmem haD hb2 hca2 hcb5
        hW5.ge hh hch Ks hnKs hdKs hcKs hdel hcomp_e X hHdeg hex (hmKs.symm ▸ hΔpos)
        h1u hzo hw4' h4zo (Or.inl ⟨?_,hbr⟩)
      simpa only [hmKs] using h2
    · apply leaf3_d4_case_2notzo hn hm hS hG hell a_top b_top hmem haD hb2 hca2 hcb5
        hW5.ge hh hch Ks hnKs hdKs hcKs hdel hcomp_e X hHdeg hex hw4' hzo _ hbr
      simpa only [hmKs] using h2
  · have h2u := Nat.le_of_not_gt h2
    have h2u' : layerW F 2 ≤ ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) +
       layerW (shiftFam n m (d+((Ks.map (fun K => (K.card-1)/2)).sum+X.card))
       (finsetAdd S (achievableSet Ks X)) 0) 2 := by simpa only [hmKs] using h2u
    have hzo := not_trapped_two_isZO hn hm hS hG (Ks := Ks) hnKs hdKs hcKs (X := X) h2u'
    have h3 : Δ + layerW F' 3 < layerW F 3 := by
      by_contra! hh
      apply hT0
      intro j hj
      have := Finset.mem_Icc.mp hj
      rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl | rfl | rfl | rfl <;> omega
    apply leaf3_d4_case_2zo hn hm hS hG hell hIH a_top b_top hmem haD hb2 hca2 hcb5
      hW5.ge hh hch Ks hnKs hdKs hcKs hdel hcomp_e X hHdeg hex (hmKs.symm ▸ hΔpos)
      h1u hzo hw4' h4zo
    right
    rw [hmKs]
    refine ⟨h2u,3, by decide,h3,?_,?_⟩
    · intro j hj
      have hi := Finset.mem_Icc.mp hj
      rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
      · exact h1T
      · exact h2u
    · change Δ + layerW F 5 ≤ layerW F 3
      omega
theorem gap3_leaf2_d4_single_K_Chit
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (K_star X : Finset (Fin N)) (hK : OddDegDComp G D K_star)
    (hb0 : bdryDef G D K_star = 0) (hD_even2 : 2 * (D / 2) = D)
    (hr_lt_w : X.card + 2 ≤ K_star.card / 2)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hodd := oddDegDComp_card_eq hK
  have hw_eq : (K_star.card - 1) / 2 = w_star := by omega
  have hmem_x0 : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
    rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
    have hc₀z : c₀ = 0 := by omega
    subst hc₀z
    rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
    rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
    exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
  obtain ⟨x₀, hx₀S, ha_eq, hb_eq⟩ := hmem_x0
  have hlayers := shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2
  have hW1_eq : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
  have hW2_eq : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) :=
    hlayers.2.1
  have hWtop_lb : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hlayers.2.2.2
  have hcaD1 : countGe a_top D = 1 := by
    have h1 : 1 ≤ countGe a_top D := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp
      (le_of_eq haD.symm)
    have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp
      (le_of_eq hb2.symm)
    omega
  have hcb2 : countGe b_top 2 = 1 := by
    have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp
      (le_of_eq hb2.symm)
    omega
  have hW2_max : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length := by
    rw [hW2_eq, hcb2]; simp only [Nat.add_sub_cancel]; exact le_rfl
  have hlen_eq : lenFam F = a_top.length + b_top.length - 1 := by
    have hge : a_top.length + b_top.length - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
    have hle : lenFam F ≤ a_top.length + b_top.length - 1 := by
      refine Finset.sup_le (fun p hp => ?_)
      rcases mem_shiftFam_iff.mp hp with ⟨_, xp, hxpS, cp, hcp, hp1, hp2⟩
      have hcpz : cp = 0 := by omega
      subst hcpz
      rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hp1
      rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hp2
      have hxp_le := hS xp hxpS; have hx₀_le := hS x₀ hx₀S
      have h1p : 1 ≤ p.1.length := isValidSeq_length_pos (hF_val p hp).1
      have h2p : 1 ≤ p.2.length := isValidSeq_length_pos (hF_val p hp).2
      rw [hp1, List.length_drop] at h1p ⊢; rw [hp2, List.length_drop] at h2p ⊢
      have h1a : a_top.length = n.length - x₀ := by rw [ha_eq, List.length_drop]
      have h2a : b_top.length = m.length - (d - x₀) := by rw [hb_eq, List.length_drop]
      omega
    omega
  have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by
    have h1 := isValidSeq_length_pos ha_val; have h2 := isValidSeq_length_pos hb_val
    rw [hlen_eq] at hnu; omega
  have hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1))) (a_top.length - 1) := by
    intro h hh
    have hh3 := (Finset.mem_Icc.mp hh).1
    rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 hh3 with h1 | h2 | h3
    · change layerW F h ≤ _ at h1; exact le_trans h1 (le_max_left ..)
    · rcases h2 with ⟨x, hxS, hlt, hmem_x, _, hWle⟩
      change layerW F h ≤ _ at hWle
      have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
        (isValidSeq_length_pos (hF_val _ hmem_x).1)
      have hcb_le := hant.2.1 h hh3
      exact le_trans (show layerW F h ≤ a_top.length - 1 by omega) (le_max_right ..)
    · rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x, _, hv3, _, _, _, hWle⟩
      change layerW F h ≤ _ at hWle
      have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
        (isValidSeq_length_pos (hF_val _ hmem_x).1)
      have hca_le : countGe (n.drop x) u ≤ (n.drop x).length := List.length_filter_le ..
      have hcb_le := hant.2.1 v hv3
      exact le_trans (show layerW F h ≤ a_top.length - 1 by omega) (le_max_right ..)
  by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_leaf2_T_empty hD hn hm hS hG hell hIH hK hG_lb hWtop hT0
  by_cases h1T : Δ + layerW F' 1 < layerW F 1
  · have ha_pos : 1 ≤ a_top.length := isValidSeq_length_pos ha_val
    have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
    have htr1 := single_K_trapped_bounds (K_star := K_star) (X := X)
      ha_pos hb_pos (by omega) (fun y hyA hya hyb => by
        have hc1a : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := 1) (u := 1) (v := 1)
          le_rfl le_rfl le_rfl (by omega) hyA (by rw [hc1a]; exact hya) (by rw [hc1b]; exact hyb)
        rw [hc1a, hc1b] at hdrop
        change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hdrop; omega)
    exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
      htr1.2.1 htr1.2.2.1 htr1.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
  push Not at h1T
  by_cases hd5 : 5 ≤ D
  · exact singleton_zero_boundary_high_degree hd5 hdeg hn hm hS hG hell hnu hIH hmem haD hb2
      hK hb0 hHdeg hG_lb hW1' h1T hT0
  have h4 : D = 4 := by omega
  subst h4
  by_cases hbig_c2 : Δ + 1 ≤ countGe a_top 2
  · exact gap3_leaf2_sub2_four_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
      haD hb2 K_star X hK hb0 rfl hr_lt_w hHdeg hG_lb hWtop hW1' hChit h1T hbig_c2
  push Not at hbig_c2
  have hex := (singleton_extraction_edges hK hG_lb).2
  apply singleton_d4_small_red_chit hdeg hn hm hS hG hell hIH hmem haD hb2
      hK hb0 hHdeg hex (le_antisymm hW1' (by change 1 ≤ layerW F (4+1); omega)) hChit (by change countGe a_top 2 ≤ Δ; omega) h1T hT0
end Erdos561
end Mod374
section Mod375
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem gap3_leaf3_d4_multi_K_Chit
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hT_ne : ∃ h ∈ Finset.Icc 1 D,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (hNoSix : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
      ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
        bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  by_cases h2T : Δ + layerW F' 2 < layerW F 2
  · by_cases hbrB : countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1
    · exact gap3_leaf3_d4_multi_K_2inT_brB_Chit hD hn hm hS hG hell hIH a_top b_top
        hmem haD hb2 hbrB Ks hnd hdisj hK2 hcomp hWtop_2e X he_X h1_hit hWD_bd h2T
    · by_cases hD4 : D = 4
      · subst hD4
        exact leaf3_d4_chit_close hn hm hS hG hell hIH a_top b_top hmem haD hb2 hChit
          Ks hnd hdisj hK2 hcomp he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd (Or.inl ⟨h2T, by omega⟩)
      · have hD5 : 5 ≤ D := by omega
        by_cases hW1 : layerW F (D + 1) ≤ 1
        · exact gap3_leaf3_chit_w1_close hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
            haD hb2 hW1 hChit Ks hnd hdisj hK2 hcomp hnuK hWtop_2e
        · exact gap3_leaf3_chit_brA_close hD5 hdeg hn hm hS hG hell hIH a_top b_top hmem
            haD hb2 (by change 2 ≤ layerW F (D + 1); omega) hChit Ks hnd hdisj hK2 hcomp
            he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd hEr h2T (by omega)
  · have h2_not_T : layerW F 2 ≤ Δ + layerW F' 2 := by omega
    set T_set := (Finset.Icc 1 D).filter (fun h => Δ + layerW F' h < layerW F h)
    have hTne : T_set.Nonempty := by
      rcases hT_ne with ⟨h, hhI, hhlt⟩
      exact ⟨h, Finset.mem_filter.mpr ⟨hhI, hhlt⟩⟩
    set h_min := T_set.min' hTne
    have hhmin_mem : h_min ∈ T_set := Finset.min'_mem T_set hTne
    have hhmin_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hhmin_mem).1
    have hhmin_lt : Δ + layerW F' h_min < layerW F h_min := (Finset.mem_filter.mp hhmin_mem).2
    have h1_not_T : layerW F 1 ≤ Δ + layerW F' 1 :=
      layerW_one_untrapped_of_h1_hit hn hm hS hmem hnd hcomp h1_hit
    have hmin_ge3 : 3 ≤ h_min := by
      by_contra hlt; push Not at hlt
      have : h_min = 1 ∨ h_min = 2 := by omega
      rcases this with h1 | h2
      · rw [h1] at hhmin_lt; omega
      · rw [h2] at hhmin_lt; omega
    have hmin_le : h_min ≤ D - 1 := by
      by_contra hgt; push Not at hgt
      have hD_eq : h_min = D := by omega
      rw [hD_eq] at hhmin_lt; omega
    have hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤ Δ + layerW F' h := fun h hh => by
      by_contra hgt; push Not at hgt
      have hI := Finset.mem_Icc.mp hh
      have hm : h ∈ T_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hgt⟩
      have := Finset.min'_le T_set h hm
      omega
    by_cases hWhmin_small : layerW F h_min ≤ Δ + (layerW F (D + 1) - 1)
    · exact gap3_leaf3_d4_multi_K_small_whmin hD hn hm hS hG hell hIH hmem haD hb2
        hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hmin_ge3 hmin_le hhmin_lt hlo_drop hWhmin_small
    · by_cases hD4 : D = 4
      · subst hD4
        exact leaf3_d4_chit_close hn hm hS hG hell hIH a_top b_top hmem haD hb2 hChit
          Ks hnd hdisj hK2 hcomp he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd
          (Or.inr ⟨h2_not_T, h_min, Finset.mem_Icc.mpr ⟨hmin_ge3, hmin_le⟩,
            hhmin_lt, hlo_drop, by change Δ + layerW F (4 + 1) ≤ layerW F h_min; omega⟩)
      · have hD5 : 5 ≤ D := by omega
        by_cases hW1 : layerW F (D + 1) ≤ 1
        · exact gap3_leaf3_chit_w1_close hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
            haD hb2 hW1 hChit Ks hnd hdisj hK2 hcomp hnuK hWtop_2e
        · exact gap3_leaf3_chit_no2T_close hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
            haD hb2 (by change 2 ≤ layerW F (D + 1); omega) hChit Ks hnd hdisj hK2 hcomp hnuK
            he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd hEr h2_not_T
            (Finset.mem_Icc.mpr ⟨hmin_ge3, hmin_le⟩) hhmin_lt hlo_drop
            (by change Δ + layerW F (D + 1) ≤ layerW F h_min; omega) hNoSix
end Erdos561
end Mod375
section Mod376
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem gap3_leaf3_close
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hnot_no_hit : ¬ ∀ y ∈ achievableSet Ks X, y < a_top.length →
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False)
    (hNoSix : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
      ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
        bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  exact gap3_caseII_multi_K_dispatch hD hn hm hS hG hell hIH Ks hnd hdisj hK2 hcomp X he_X hWtop_2e
    (fun h_trap htm htg hEr =>
      gap3_leaf3_multi_K_dispatch hD hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X he_X ⟨h_trap, htm, htg⟩ hEr
        (fun hno => absurd hno hnot_no_hit)
        (fun hD4 h1_hit hWD_bd hsub => by
          by_cases hChit : ∃ h ∈ Finset.Icc 3 D,
              max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
                layerW F h
          · exact gap3_leaf3_d4_multi_K_Chit hD4 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
              Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd
              ⟨h_trap, htm, htg⟩ hEr hChit hNoSix
          · have hno_Chit : ∀ h ∈ Finset.Icc 3 D, layerW F h ≤
                max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) := by
              intro h hh; by_contra hgt; push Not at hgt; exact hChit ⟨h, hh, hgt⟩
            by_cases h2notT : layerW F 2 ≤
                ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
                  layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
                    (finsetAdd S (achievableSet Ks X)) 0) 2
            · exact gap3_leaf3_d4_multi_K_no2T_noChit hD4 hdeg hn hm hS hG hell hIH hmem haD hb2
                hnd hdisj hK2 hcomp he_del hWtop_2e hHdeg he_X h1_hit hWD_bd ⟨h_trap, htm, htg⟩
                hEr hno_Chit h2notT
            · push Not at h2notT
              rcases hsub with hC | h2n | ⟨hcb2_ge2, hbrB⟩
              · exact absurd hC hChit
              · exact absurd h2n (not_le.mpr h2notT)
              · exact gap3_leaf3_d4_multi_K_2inT_noChit_brB hD4 hn hm hS hG hell hIH a_top b_top
                  hmem haD hb2 hcb2_ge2 hbrB Ks hnd hdisj hK2 hcomp he_del hWtop_2e X he_X
                  h1_hit h2notT hno_Chit))
end Erdos561
end Mod376
section Mod377
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma layerW_one_drop_of_hit {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hW1 : layerW (shiftFam n m d S 0) 1 ≤ a.length + b.length - 1)
    {K_star X : Finset (Fin N)}
    {y : ℕ} (hyA : y ∈ achievableSet [K_star] X)
    (hy_lt_a : y < a.length) (hy_lt_b : (K_star.card / 2 + X.card) - y < b.length) :
    layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
        (finsetAdd S (achievableSet [K_star] X)) 0) 1 := by
  have hF := isValidFam_shiftFam hn hm d S 0
  have hc1 : countGe a 1 = a.length := ns_countGe_one_eq_length (hF _ hmem).1
  have hc2 : countGe b 1 = b.length := ns_countGe_one_eq_length (hF _ hmem).2
  have h := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := 1) (u := 1) (v := 1)
    le_rfl le_rfl le_rfl le_rfl hyA (hc1.symm ▸ hy_lt_a) (hc2.symm ▸ hy_lt_b)
  rw [hc1, hc2] at h; omega
set_option maxHeartbeats 400000 in
theorem gap3_nonshift_k0
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW_cg : layerW (shiftFam n m d S 0) (D + 1) ≤ countGe a_top D + countGe b_top 2 - 1)
    (hW_tau : layerW (shiftFam n m d S 0) (D + 1) ≤ tauAB G 1 (D - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hW_pos : 1 ≤ layerW F (D + 1) := by
    have h1 : 1 ≤ a_top.length := isValidSeq_length_pos (hF_val _ hmem).1
    have h2 : 1 ≤ b_top.length := isValidSeq_length_pos (hF_val _ hmem).2
    have hle : a_top.length + b_top.length - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
    unfold layerW
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  obtain ⟨Ks, hnd, hdisj, hKne, hcomp, hnuK, he_del, _, he_tau, hNoSixTau⟩ :=
    exists_vd_small_comps_nu_no_six hD hdeg (le_trans hW_pos hW_tau)
  obtain ⟨X, hHdeg, _, he_X⟩ := greedy_deg_extract (delIntEdgesList G Ks) D (by omega)
  have hcredit := (Nat.mul_le_mul_left D hW_tau).trans he_tau
  change D * layerW F (D + 1) ≤ 2 * prefixCredit G D Ks at hcredit
  by_cases hbudget : ExtractionTrapBudget G D n m d S Ks X
  · have hw := Nat.mul_le_mul_right (layerW F (D + 1)) (show 2 ≤ D by omega)
    exact extraction_close_of_trap_budget hD hn hm hS hG hell hIH hnd hdisj hcomp he_X he_del
      hW_pos (by change layerW F (D + 1) ≤ prefixCredit G D Ks; omega) hbudget
  by_cases reserve : HasComponentReserve G D (layerW F (D+1)) Ks
  · exact shiftFam_close_of_reserved_components hD hdeg hn hm hS hG hell hIH hnd hdisj hcomp reserve
  obtain ⟨X, hHdeg, _, he_X⟩ := greedy_deg_extract (delIntEdgesList G Ks) D (by omega)
  by_cases hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)
  · exact shiftFam_vd_shift_close_le hD hn hm hS hG hell hIH hW_tau
      Ks hnd hdisj hKne hcomp he_del he_tau X he_X hshift
  ·
    by_cases hno_hit : ∀ y ∈ achievableSet Ks X, y < a_top.length →
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False
    · exact gap3_caseI_k0 hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        hW_cg hW_tau Ks hnd hdisj hcomp hnuK he_del he_tau X he_X hno_hit
    ·
      by_cases hK2 : 2 ≤ Ks.length
      · exact gap3_leaf3_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
          Ks hnd hdisj hK2 hcomp hnuK he_del hcredit X hHdeg he_X hno_hit (by
            rintro ⟨h6,hq,hW,hs⟩
            exact hNoSixTau ⟨h6, hW.ge.trans hW_tau, hq, hs⟩)
      ·
        clear hNoSixTau
        have hlen1 : Ks.length = 1 := by
          cases Ks with
          | nil => exact absurd rfl hKne
          | cons _ t => simp at hK2 ⊢; omega
        obtain ⟨K_star, rfl⟩ := List.length_eq_one_iff.mp hlen1
        have hK : OddDegDComp G D K_star := hcomp K_star (List.mem_cons_self ..)
        have hnuK1 : matchingNum (inducedOn G K_star) = K_star.card / 2 := by
          have h1 := hnuK K_star (List.mem_cons_self ..)
          have hodd := oddDegDComp_card_eq hK; omega
        have hdel1 : delIntEdgesList G [K_star] = delIntEdges G K_star := by simp [delIntEdgesList]
        rw [hdel1] at hHdeg he_X he_del
        have hodd := oddDegDComp_card_eq hK
        have hw_eq : (K_star.card - 1) / 2 = K_star.card / 2 := by omega
        have he_tau1 : D * layerW F (D + 1) ≤ 2 * ((D - bdryDef G D K_star) / 2) := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he_tau
          exact le_trans (Nat.mul_le_mul_left D hW_tau) he_tau
        have hb0 : bdryDef G D K_star = 0 := by
          have hmul : D * 1 ≤ D * layerW F (D + 1) := Nat.mul_le_mul_left D hW_pos
          omega
        have hD_even2 : 2 * (D / 2) = D := by
          have hmul : D * 1 ≤ D * layerW F (D + 1) := Nat.mul_le_mul_left D hW_pos
          omega
        have hr_lt_w : X.card + 2 ≤ K_star.card / 2 := by
          by_contra hle; push Not at hle
          apply hshift
          left; intro K hKm; rw [List.mem_singleton.mp hKm]; omega
        have hD4 : 4 ≤ D := by omega
        have hWtop_le : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2 := by
          have h3 : 3 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD
          omega
        have hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
            (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] at he_del
          have hmul : D * (K_star.card / 2 + X.card) = D * (K_star.card / 2) + D * X.card := Nat.mul_add ..
          omega
        set Δ := K_star.card / 2 + X.card
        set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
        by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
        · exact gap3_case0_close hD hn hm hS hG hell hIH [K_star] hnd hdisj hKne hcomp X
            (by rw [hdel1]; exact he_X)
            (by simpa using hWtop_le)
            (by simpa [List.map_cons, List.map_nil, hw_eq] using hT0)
        ·
          have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hmem haD hb2
          have hW1_eq : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
          have hW2_eq : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) := hlayers.2.1
          have hWh_ub := hlayers.2.2.1
          have hWtop_lb := hlayers.2.2.2
          have h1_drop : layerW F 1 ≤ Δ + layerW F' 1 := by
            push Not at hno_hit
            obtain ⟨y, hyA, hya, hyb⟩ := hno_hit
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] at hyb
            exact layerW_one_drop_of_hit hn hm hS hmem (by omega) hyA hya hyb.1
          have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by
            have hlen : lenFam F ≤ layerW F 1 := by
              refine Finset.sup_le fun ⟨a, b⟩ hab => ?_
              obtain ⟨ha, hb⟩ := hF_val _ hab
              simpa only [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] using
                (layerW_ge_countGe_add_of_mem hF_val hab (h := 1) (u := 1) (v := 1) le_rfl
                  (by rw [ns_countGe_one_eq_length ha]; exact isValidSeq_length_pos ha)
                  (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
            omega
          have hW1' : layerW F (D + 1) ≤ 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he_tau
            by_contra hgt; push Not at hgt
            have hmul := Nat.mul_le_mul_left D hgt; omega
          have hWtop_lb' : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hWtop_lb
          have hcaD1 : countGe a_top D = 1 := by
            have h1 : 1 ≤ countGe a_top D := (getElem_ge_iff_lt_countGe (hF_val _ hmem).1.2.2
              (isValidSeq_length_pos (hF_val _ hmem).1) D).mp (le_of_eq haD.symm)
            have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe (hF_val _ hmem).2.2.2
              (isValidSeq_length_pos (hF_val _ hmem).2) 2).mp (le_of_eq hb2.symm)
            omega
          have hcb2 : countGe b_top 2 = 1 := by
            have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe (hF_val _ hmem).2.2.2
              (isValidSeq_length_pos (hF_val _ hmem).2) 2).mp (le_of_eq hb2.symm)
            omega
          have hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X) F' := by
            have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG [K_star] hnd hdisj X
            simpa [List.map_cons, List.map_nil, hw_eq, hdel1, F', Δ] using h1
          have hmem_x0 : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
            rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
            have hc₀z : c₀ = 0 := by omega
            subst hc₀z
            rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
            rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
            exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
          obtain ⟨x₀, hx₀S, ha_eq, hb_eq⟩ := hmem_x0
          have htrap_pair : ∀ h ∈ Finset.Icc 2 D,
              Δ + layerW F' h < countGe a_top h + b_top.length - 1 →
              X.card < countGe a_top h ∧ countGe a_top h ≤ K_star.card / 2 ∧
              X.card < b_top.length ∧ b_top.length ≤ K_star.card / 2 := fun h hh hgt => by
            have hhI := Finset.mem_Icc.mp hh
            have hca_pos : 1 ≤ countGe a_top h := by
              have := ns_countGe_antitone a_top hhI.2; omega
            have hcb_pos : 1 ≤ b_top.length := isValidSeq_length_pos (hF_val _ hmem).2
            refine single_K_trapped_bounds hca_pos hcb_pos (by omega) (fun y hyA hya hyb => ?_)
            have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := h) (u := h) (v := 1)
              (by omega) (by omega) (by omega) (by omega) hyA hya
              (by rw [ns_countGe_one_eq_length (hF_val _ hmem).2]; exact hyb)
            rw [ns_countGe_one_eq_length (hF_val _ hmem).2] at hdrop
            change countGe a_top h + b_top.length - 1 ≤ Δ + layerW F' h at hdrop
            omega
          have h2_not_trapped :
              layerW F 2 ≤ a_top.length + countGe b_top 2 - 1 → layerW F 2 ≤ Δ + layerW F' 2 := fun hle => by
            by_cases hleΔ : layerW F 2 ≤ Δ
            · omega
            · have hΔ_mem : Δ ∈ achievableSet [K_star] X := leaf2_delta_mem_achievable K_star X
              have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length (hF_val _ hmem).1
              have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := 2) (u := 1) (v := 2)
                (by omega) (by omega) (by omega) (by omega) hΔ_mem
                (by rw [hc1]; omega) (by omega)
              rw [hc1] at hdrop
              change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop
              omega
          have hW1' : layerW F (D + 1) ≤ 1 :=
            Nat.le_of_mul_le_mul_left (show D * layerW F (D + 1) ≤ D * 1 by omega) (by omega)
          by_cases hChit : ∃ h ∈ Finset.Icc 3 D,
              max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h
          · exact gap3_leaf2_d4_single_K_Chit hD4 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
              haD hb2 K_star X hK hb0 hD_even2 hr_lt_w hnuK1 hHdeg hG_lb hWtop_le hW1' hChit
          ·
            push Not at hChit
            have hlong : b_top.length ≤ K_star.card / 2 → K_star.card / 2 < a_top.length := by
              intro hb
              push Not at hno_hit
              obtain ⟨y, hy, ha, ht⟩ := hno_hit
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] at ht
              obtain ⟨ks, hks, t, htX, he⟩ := mem_achievableSet_iff.mp hy
              have hsub : ks ⊆ {K_star} := by simpa using hks
              rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp at he <;> omega
            by_cases h2T : Δ + layerW F' 2 < layerW F 2
            · have hW2_le_ca : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
                by_contra hgt; push Not at hgt
                have h1 := h2_not_trapped (by omega)
                omega
              have htr2 := htrap_pair 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by omega)
              have hs_gt : K_star.card / 2 < a_top.length := hlong htr2.2.2.2
              exact gap3_caseII_k0_single_K_2inT hD4 hn hm hS hell hx₀S ha_eq hb_eq
                (hF_val _ hmem).1 (hF_val _ hmem).2 haD hcb2 hmem hG hnu_ab
                hK hnuK1 hHdeg hWtop_le hG_lb hArr_F' hs_gt htr2.2.2.1 htr2.2.2.2 htr2.2.1
                (by omega) hW2_le_ca (fun h hh => Or.inl (hChit h hh))
            ·
              push Not at h2T
              set T_set := (Finset.Icc 3 D).filter (fun h => Δ + layerW F' h < layerW F h)
              have hTne : T_set.Nonempty := by
                push Not at hT0; obtain ⟨h, hhI, hhgt⟩ := hT0
                rcases Finset.mem_Icc.mp hhI with ⟨h1, hD'⟩
                have h3 : 3 ≤ h := by
                  by_contra hlt; have : h = 1 ∨ h = 2 := by omega
                  rcases this with rfl | rfl <;> omega
                exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hD'⟩, hhgt⟩⟩
              obtain ⟨h₀, hh₀_mem⟩ := hTne
              have hh₀_I := (Finset.mem_filter.mp hh₀_mem).1
              have hh₀_T := (Finset.mem_filter.mp hh₀_mem).2
              have hh₀_ge3 := (Finset.mem_Icc.mp hh₀_I).1
              have hh₀_leD := (Finset.mem_Icc.mp hh₀_I).2
              have hh₀_gt_prev : countGe a_top (h₀ - 1) < countGe a_top h₀ + b_top.length - 1 := by
                by_contra hle; push Not at hle
                have hc := hChit h₀ hh₀_I
                have hle_prev : layerW F h₀ ≤ countGe a_top (h₀ - 1) := by omega
                have hΔ_mem : Δ ∈ achievableSet [K_star] X := leaf2_delta_mem_achievable K_star X
                have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := h₀) (u := h₀ - 1) (v := 2)
                  (by omega) (by omega) (by omega) (by omega) hΔ_mem (by omega) (by omega)
                change countGe a_top (h₀ - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h₀ at hdrop
                omega
              have hh₀_le_ca : layerW F h₀ ≤ countGe a_top h₀ + b_top.length - 1 := by
                have hc := hChit h₀ hh₀_I; omega
              have htr₀ := htrap_pair h₀ (Finset.mem_Icc.mpr ⟨by omega, hh₀_leD⟩) (by omega)
              have hh₀_ltD : h₀ ≤ D - 1 := by
                by_contra hgt; have hEqD : h₀ = D := by omega
                subst hEqD; omega
              have hs_gt : K_star.card / 2 < a_top.length := hlong htr₀.2.2.2
              by_cases h2_sub11 : countGe a_top 2 ≤ K_star.card / 2 ∧
                  max a_top.length Δ < countGe a_top 2 + b_top.length - 1
              · exact gap3_caseII_k0_single_K_2inT hD4 hn hm hS hell hx₀S ha_eq hb_eq
                  (hF_val _ hmem).1 (hF_val _ hmem).2 haD hcb2 hmem hG hnu_ab
                  hK hnuK1 hHdeg hWtop_le hG_lb hArr_F' hs_gt htr₀.2.2.1 htr₀.2.2.2 h2_sub11.1
                  (by omega) (by rw [hW2_eq, hcb2]; omega) (fun h hh => Or.inl (hChit h hh))
              · set C_set := (Finset.Icc 3 (D - 1)).filter (fun h =>
                  countGe a_top h ≤ K_star.card / 2 ∧
                  max (countGe a_top (h - 1)) Δ < countGe a_top h + b_top.length - 1)
                have hCne : C_set.Nonempty :=
                  ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh₀_ge3, hh₀_ltD⟩, htr₀.2.1, by omega⟩⟩
                obtain ⟨h_min, hmin_mem, hmin_le_all⟩ := Finset.exists_min_image C_set id hCne
                have hmin_I := (Finset.mem_filter.mp hmin_mem).1
                have hmin_P := (Finset.mem_filter.mp hmin_mem).2
                have hmin_ge3 := (Finset.mem_Icc.mp hmin_I).1
                have hmin_ltD := (Finset.mem_Icc.mp hmin_I).2
                have hmin_W_lb : countGe a_top h_min + b_top.length - 1 ≤ layerW F h_min := by
                  have hcu : 1 ≤ countGe a_top h_min := by
                    have := ns_countGe_antitone a_top (show h_min ≤ D by omega); omega
                  have hb := (hF_val _ hmem).2
                  simpa only [ns_countGe_one_eq_length hb] using
                    (layerW_ge_countGe_add_of_mem hF_val hmem (h := h_min) (u := h_min) (v := 1)
                      le_rfl hcu (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
                have hmin_le_ca : layerW F h_min ≤ countGe a_top h_min + b_top.length - 1 := by
                  have hc := hChit h_min (Finset.mem_Icc.mpr ⟨hmin_ge3, by omega⟩); omega
                have hWh_lo_untrapped : ∀ h ∈ Finset.Icc 2 (h_min - 1),
                    (countGe a_top h + b_top.length - 1 ≤ max (countGe a_top (h - 1)) Δ ∨
                      K_star.card / 2 < countGe a_top h) := fun h hh => by
                  by_cases hbig : K_star.card / 2 < countGe a_top h
                  · exact Or.inr hbig
                  · left; push Not at hbig
                    have hhI := Finset.mem_Icc.mp hh
                    by_cases h2 : h = 2
                    · subst h2
                      have hc1 := ns_countGe_one_eq_length (hF_val _ hmem).1
                      rw [show (2 : ℕ) - 1 = 1 by rfl, hc1]
                      by_contra hgt; push Not at hgt; exact h2_sub11 ⟨hbig, hgt⟩
                    · by_contra hgt; push Not at hgt
                      have hm' : h ∈ C_set := Finset.mem_filter.mpr
                        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbig, hgt⟩
                      have := hmin_le_all h hm'; dsimp only [id] at this; omega
                exact gap3_caseII_k0_subcase12 hD4 hdeg hF_val hell hIH hmem haD hb2 (hG _ hmem)
                  hK hHdeg hWtop_le hG_lb hs_gt htr₀.2.2.1 htr₀.2.2.2 hcaD1 hcb2
                  hmin_ge3 hmin_ltD hmin_P.1 (by omega) (by omega)
                  (by rw [hW2_eq, hcb2]; simp)
                  (fun h hh => hChit h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
                  hWh_lo_untrapped hmin_le_ca
                  (fun h hh => hChit h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
end Erdos561
end Mod377
